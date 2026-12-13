#!/usr/bin/env python3
"""Full 3-Kernel x 4-Tier Benchmark Matrix + Levia In-Kernel Profiling Suite.

Kernels compared (all on QEMU -M virt,accel=hvf -cpu host):
  1. levia     : bazel-bin/levia_kernel/image/Image (-O2 release)
  2. stock73   : .build/vm/stock-linux-7.3-arm64.Image (Stock Linux 7.3.7 LTS arm64)
  3. android17 : .build/vm/android17-6.18-arm64.Image (Android 17 GKI 6.18.32 + VirtIO .ko)
  (legacy keys stock618 / android15 retained if passed via --kernels)

Tiers:
  Tier 1 (Bare Metal/Initramfs) : bench_workload, bench_extended, bench_deep,
                                   bench_subspan, bench_systems, bench_binder
  Tier 2 (Distro - NixOS Rootfs) : cold boot, idle mem/irqs/csw, distro bench_workload
  Tier 3 (Running Real Apps)     : App A (HTTP+SQLite WAL), App B (Archive+SHA+Grep),
                                   App C (Android memfd+SCM_RIGHTS+epoll+fdatasync)
  Tier 4 (Sustained Load)        : 4A bench_sustained (--secs 15, -smp 4, ext4),
                                   4B 20s sustained distro multi-app churn
Plus dedicated Levia profiling runs (/proc/levia/lockstat, /proc/levia/syscalls,
/proc/levia/wakeups, /proc/levia/pmu, tracefs).
"""

import argparse
import base64
import json
import os
import pty
import re
import select
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from console_health import format_findings, scan_file, scan_text  # noqa: E402
from vm_images import nixos_test_image  # noqa: E402

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
TOOLS_DIR = os.path.join(REPO_ROOT, "tools")

ANDROID15_MOD_ORDER = [
    "virtio_pci_modern_dev.ko",
    "virtio_pci_legacy_dev.ko",
    "virtio_pci.ko",
    "virtio_blk.ko",
    "virtio_dma_buf.ko",
    "virtio-rng.ko",
]

ANDROID17_MOD_ORDER = [
    "virtio_pci_modern_dev.ko",
    "virtio_pci_legacy_dev.ko",
    "virtio_pci.ko",
    "virtio_blk.ko",
    "virtio_dma_buf.ko",
    "virtio-rng.ko",
    "failover.ko",
    "net_failover.ko",
    "virtio_net.ko",
    "system_heap.ko",
    "rust_binder.ko",
]

KERNELS = {
    "levia": {
        "label": "Levia (-O2)",
        # LEVIA_KERNEL_IMAGE benchmarks a saved build without touching bazel-bin.
        "image": os.environ.get("LEVIA_KERNEL_IMAGE")
        or os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image"),
        "append_base": "console=ttyAMA0 earlycon=pl011,0x09000000 rdinit=/init panic=-1 quiet",
        "needs_modules": False,
    },
    "stock73": {
        "label": "Stock Linux 7.3.7",
        "image": os.path.join(VM_OUT, "stock-linux-7.3-arm64.Image"),
        "append_base": "console=ttyAMA0 rdinit=/init panic=-1 quiet",
        "needs_modules": False,
    },
    "android17": {
        "label": "Android 17 GKI 6.18",
        "image": os.path.join(VM_OUT, "android17-6.18-arm64.Image"),
        "append_base": "console=ttyAMA0 earlycon=pl011,0x09000000 rdinit=/init panic=-1 quiet",
        "needs_modules": True,
        "modules_dir": os.path.join(VM_OUT, "android17-modules"),
        "mod_order": ANDROID17_MOD_ORDER,
    },
    "stock618": {
        "label": "Stock Linux 6.18",
        "image": os.path.join(VM_OUT, "stock-linux-6.18-arm64.Image"),
        "append_base": "console=ttyAMA0 rdinit=/init panic=-1 quiet",
        "needs_modules": False,
    },
    "android15": {
        "label": "Android 15 GKI 6.6 (2024)",
        "image": os.path.join(VM_OUT, "android15-6.6-arm64.Image"),
        "append_base": "console=ttyAMA0 earlycon=pl011,0x09000000 rdinit=/init panic=-1 quiet",
        "needs_modules": True,
        "modules_dir": os.path.join(VM_OUT, "android15-modules"),
        "mod_order": ANDROID15_MOD_ORDER,
    },
}

ANSI_RE = re.compile(r"\x1b\[[0-9;?]*[A-Za-z]|\x1b\][^\x07\x1b]*(?:\x07|\x1b\\)|\r")
MKE2FS = "/opt/homebrew/opt/e2fsprogs/sbin/mke2fs"


def clean_text(raw: str) -> str:
    return ANSI_RE.sub("", raw)


def find_mke2fs() -> str:
    if os.path.isfile(MKE2FS):
        return MKE2FS
    return shutil.which("mke2fs") or "mke2fs"


def compile_binaries(bin_dir: str) -> dict[str, str]:
    os.makedirs(bin_dir, exist_ok=True)
    cc = os.path.join(TOOLS_DIR, "aarch64-cc.sh")
    specs = [
        ("bench_workload", os.path.join(TOOLS_DIR, "bench_workload.c"), ["-O2"]),
        ("bench_extended", os.path.join(TOOLS_DIR, "bench_extended.c"), ["-O2"]),
        ("bench_deep", os.path.join(TOOLS_DIR, "bench_deep.c"), ["-O2", "-pthread"]),
        ("bench_subspan", os.path.join(TOOLS_DIR, "bench_subspan.c"), ["-O2", "-pthread"]),
        ("bench_systems", os.path.join(TOOLS_DIR, "bench_systems.c"), ["-O2", "-pthread"]),
        ("bench_sustained", os.path.join(TOOLS_DIR, "bench_sustained.c"), ["-O2", "-pthread"]),
        ("bench_binder", os.path.join(TOOLS_DIR, "bench_binder.c"), ["-O2"]),
        ("bench_app_android", os.path.join(TOOLS_DIR, "bench_app_android.c"), ["-O2", "-pthread"]),
    ]
    out = {}
    for name, src, flags in specs:
        dst = os.path.join(bin_dir, name)
        if not os.path.isfile(dst) or os.path.getmtime(src) > os.path.getmtime(dst):
            subprocess.run([cc, *flags, src, "-o", dst], check=True)
        out[name] = dst

    noop_dst = os.path.join(bin_dir, "noop")
    if not os.path.isfile(noop_dst):
        with tempfile.TemporaryDirectory() as ntd:
            noop_src = os.path.join(ntd, "noop.c")
            with open(noop_src, "w", encoding="utf-8") as f:
                f.write("int main(void) { return 0; }\n")
            subprocess.run([cc, "-O2", noop_src, "-o", noop_dst], check=True)
    out["noop"] = noop_dst
    return out


def make_scratch_ext4(path: str, size_mb: int = 256) -> None:
    if os.path.exists(path):
        os.remove(path)
    subprocess.run(["truncate", "-s", f"{size_mb}M", path], check=True)
    subprocess.run([find_mke2fs(), "-t", "ext4", "-F", "-q", "-b", "4096", path], check=True)


def android_init_preamble(kernel_id: str, mount_ext4: bool = True) -> str:
    mod_order = KERNELS[kernel_id].get("mod_order", ANDROID17_MOD_ORDER)
    lines = [
        "if [ ! -e /dev/null ]; then",
        "  mount -t tmpfs tmpfs /dev 2>/dev/null || true",
        "  mknod -m 666 /dev/null c 1 3 2>/dev/null || true",
        "  mknod -m 666 /dev/zero c 1 5 2>/dev/null || true",
        "  mknod -m 666 /dev/urandom c 1 9 2>/dev/null || true",
        "  mknod -m 600 /dev/console c 5 1 2>/dev/null || true",
        "  mknod -m 620 /dev/ttyAMA0 c 204 64 2>/dev/null || true",
        "  mkdir -p /dev/pts /dev/shm",
        "  mount -t devpts devpts /dev/pts 2>/dev/null || true",
        "  mount -t tmpfs -o mode=1777 tmpfs /dev/shm 2>/dev/null || true",
        "fi",
        "for m in " + " ".join(mod_order) + "; do",
        "  if [ -e /lib/modules/$m ]; then /sbin/insmod /lib/modules/$m 2>/dev/null || insmod /lib/modules/$m 2>/dev/null || true; fi",
        "done",
        "/sbin/ip link set lo up 2>/dev/null || true",
        "for vd in vda vdb; do",
        "  if [ -r /sys/block/$vd/dev ] && [ ! -e /dev/$vd ]; then",
        "    DEV=$(cat /sys/block/$vd/dev)",
        "    mknod -m 660 /dev/$vd b ${DEV%:*} ${DEV#*:} 2>/dev/null || true",
        "  fi",
        "done",
    ]
    if mount_ext4:
        lines += [
            "mkdir -p /mnt/ext4",
            "if [ -e /dev/vda ]; then mount -t ext4 /dev/vda /mnt/ext4 2>/dev/null || true; fi",
        ]
    return "\n".join(lines) + "\n"


def build_initrd(
    kernel_id: str,
    bins: dict[str, str],
    include_bins: list[str],
    autorun_body: str,
    out_initrd: str,
) -> None:
    base = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    with tempfile.TemporaryDirectory(prefix="levia_mx_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        for bname in include_bins:
            dst = os.path.join(td, "bin", bname)
            shutil.copy2(bins[bname], dst)
            os.chmod(dst, 0o755)
        if KERNELS[kernel_id]["needs_modules"]:
            mod_dst = os.path.join(td, "lib", "modules")
            os.makedirs(mod_dst, exist_ok=True)
            mod_src = KERNELS[kernel_id]["modules_dir"]
            for fn in KERNELS[kernel_id]["mod_order"]:
                p = os.path.join(mod_src, fn)
                if os.path.isfile(p):
                    shutil.copy2(p, os.path.join(mod_dst, fn))
        pre = "#!/bin/sh\n"
        if KERNELS[kernel_id]["needs_modules"]:
            pre += android_init_preamble(kernel_id, mount_ext4=True)
        else:
            pre += "/sbin/ip link set lo up 2>/dev/null || true\n"
        full_script = pre + autorun_body.lstrip()
        ap = os.path.join(td, "autorun.sh")
        with open(ap, "w", encoding="utf-8") as f:
            f.write(full_script)
        os.chmod(ap, 0o755)
        ovl_gz = os.path.join(td, "ovl.cpio.gz")
        subprocess.run(
            f"(cd '{td}' && find . | cpio -o -H newc --quiet | gzip -1) > '{ovl_gz}'",
            shell=True,
            check=True,
        )
        with open(out_initrd, "wb") as out_f:
            with open(base, "rb") as bf:
                shutil.copyfileobj(bf, out_f)
            with open(ovl_gz, "rb") as of:
                shutil.copyfileobj(of, out_f)


def run_qemu_once(
    kernel_id: str,
    initrd_path: str,
    smp: int,
    mem_mb: int,
    disk_path: str | None = None,
    snapshot: bool = True,
    extra_append: str = "",
    timeout_s: int = 180,
) -> tuple[int, str, float]:
    kinfo = KERNELS[kernel_id]
    append = kinfo["append_base"]
    if extra_append:
        append = f"{append} {extra_append}"
    cmd = [
        "qemu-system-aarch64",
        "-M", "virt,accel=hvf",
        "-cpu", "host",
        "-smp", str(smp),
        "-m", f"{mem_mb}M",
        "-kernel", kinfo["image"],
        "-initrd", initrd_path,
        "-append", append,
        "-nographic",
        "-no-reboot",
    ]
    if disk_path:
        snap = ",snapshot=on" if snapshot else ""
        cmd += [
            "-drive", f"file={disk_path},format=raw,if=none,id=d0{snap}",
            "-device", "virtio-blk-pci,drive=d0",
        ]
    t0 = time.monotonic()
    try:
        p = subprocess.run(cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=timeout_s)
        dt = time.monotonic() - t0
        out = p.stdout + "\n" + p.stderr
        findings = scan_text(out)
        if findings:
            raise RuntimeError(f"bench_full_matrix({kernel_id}): {format_findings(findings)}")
        return p.returncode, out, dt
    except subprocess.TimeoutExpired as exc:
        dt = time.monotonic() - t0
        out = (exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")) + "\n" + \
              (exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or ""))
        findings = scan_text(out)
        if findings:
            raise RuntimeError(f"bench_full_matrix({kernel_id} timeout): {format_findings(findings)}")
        return -99, out, dt


def parse_bench_stats(txt: str) -> dict[str, dict[str, int]]:
    """BENCH_STAT <name> k=v ... lines: counters a benchmark reports so both
    kernels can be shown to run in the same regime (e.g. futex sleeps)."""
    out: dict[str, dict[str, int]] = {}
    for raw in txt.replace("\r", "").splitlines():
        ln = raw.strip()
        if not ln.startswith("BENCH_STAT "):
            continue
        parts = ln.split()
        if len(parts) < 3:
            continue
        kv = {}
        for tok in parts[2:]:
            if "=" in tok:
                k, v = tok.split("=", 1)
                try:
                    kv[k] = int(v)
                except ValueError:
                    pass
        out[parts[1]] = kv
    return out


def parse_bench_lines(txt: str) -> tuple[dict[str, float], dict[str, str], bool]:
    vals: dict[str, float] = {}
    skips: dict[str, str] = {}
    done = False
    for raw in txt.replace("\r", "").splitlines():
        ln = raw.strip()
        if ln.startswith("BENCH "):
            parts = ln.split()
            if len(parts) == 5:
                try:
                    iters = float(parts[2])
                    total_ns = float(parts[3])
                    ns_op = float(parts[4])
                    if iters > 0 and abs((total_ns / iters) - ns_op) <= max(0.05, 0.01 * ns_op):
                        vals[parts[1]] = ns_op
                except ValueError:
                    pass
        elif ln.startswith("BENCH_SKIP "):
            parts = ln.split(None, 2)
            if len(parts) >= 2:
                skips[parts[1]] = parts[2] if len(parts) > 2 else "skip"
        elif ln == "BENCH_DONE":
            done = True
    return vals, skips, done


def parse_sust_lines(txt: str) -> tuple[dict[str, dict[str, float]], bool]:
    out: dict[str, dict[str, float]] = {}
    done = False
    for raw in txt.replace("\r", "").splitlines():
        ln = raw.strip()
        if ln.startswith("SUST "):
            toks = ln.split()
            name = toks[1]
            kv = {}
            for t in toks[2:]:
                k, v = t.split("=", 1)
                kv[k] = float(v)
            out[name] = kv
        elif ln == "SUST_DONE":
            done = True
    return out, done


def parse_binder_line(txt: str) -> dict[str, float] | None:
    for raw in txt.replace("\r", "").splitlines():
        m = re.search(
            r"BINDER_RTT_US\s+median=([0-9.]+)\s+p95=([0-9.]+)\s+p99=([0-9.]+)\s+iters=(\d+)\s+ok=(\d+)",
            raw.strip(),
        )
        if m and m.group(5) == "1":
            return {
                "median_us": float(m.group(1)),
                "p95_us": float(m.group(2)),
                "p99_us": float(m.group(3)),
                "iters": int(m.group(4)),
            }
    return None


def extract_block(txt: str, tag: str) -> str:
    m = re.search(rf"==={tag}_BEGIN===\s*(.*?)\s*==={tag}_END===", txt, re.DOTALL)
    return m.group(1) if m else ""


def parse_lockstat(block: str) -> list[dict]:
    rows = []
    for ln in block.splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("enabled=") or ln.startswith("#"):
            continue
        # Sample format: name acq=... cont=... wait_ns=... hold_ns=... max_wait_ns=...
        toks = ln.split()
        name = toks[0]
        kv: dict[str, object] = {"lock": name}
        for t in toks[1:]:
            if "=" in t:
                k, v = t.split("=", 1)
                try:
                    kv[k] = int(v)
                except ValueError:
                    kv[k] = v
        if len(kv) > 1:
            rows.append(kv)
    rows.sort(key=lambda r: (r.get("wait_ns", 0), r.get("hold_ns", 0), r.get("acq", 0)), reverse=True)
    return rows


def parse_syscalls(block: str) -> list[dict]:
    rows = []
    for ln in block.splitlines():
        ln = ln.strip()
        m = re.search(r"nr=(\d+)\s+count=(\d+)\s+err=(\d+)\s+total_ns=(\d+)", ln)
        if m:
            cnt = int(m.group(2))
            tot = int(m.group(4))
            rows.append({
                "nr": int(m.group(1)),
                "count": cnt,
                "err": int(m.group(3)),
                "total_ns": tot,
                "mean_ns": round(tot / cnt, 1) if cnt else 0.0,
                "raw": ln,
            })
        else:
            # Handle variant without total_ns if present
            m2 = re.search(r"nr=(\d+)\s+count=(\d+)", ln)
            if m2:
                rows.append({"nr": int(m2.group(1)), "count": int(m2.group(2)), "raw": ln})
    rows.sort(key=lambda r: (r.get("total_ns", 0), r.get("count", 0)), reverse=True)
    return rows


def parse_wakeups(block: str) -> dict[str, int]:
    out = {}
    for ln in block.splitlines():
        if ":" in ln:
            k, v = ln.split(":", 1)
            v = v.strip()
            if v.isdigit():
                out[k.strip()] = int(v)
    return out


# -------- Tier 1 --------

def run_tier1(bins: dict[str, str], kernels: list[str], runs_core: int, runs_sub: int, tmp_dir: str) -> dict:
    print("\n================ TIER 1: KERNEL BY ITSELF (BARE INITRAMFS, -smp 4 -m 1024M) ================")
    suites = [
        ("bench_workload", runs_core, False, 60),
        ("bench_extended", runs_sub, False, 90),
        ("bench_deep", runs_sub, False, 90),
        ("bench_subspan", runs_sub, False, 120),
        ("bench_systems", runs_sub, True, 180),
        ("bench_binder", runs_core, False, 45),
    ]
    disk = os.path.join(tmp_dir, "tier1_ext4.img")
    make_scratch_ext4(disk, 256)

    res: dict[str, dict] = {k: {"suites": {}, "binder": {}} for k in kernels}
    for sname, nruns, need_disk, tmo in suites:
        print(f"\n[Tier 1] Running {sname} (runs={nruns})...")
        inc = [sname] + (["noop"] if sname == "bench_systems" else [])
        autorun = (
            "export LEVIA_NO_REBOOT=1\n"
            f"/bin/{sname}\n"
        )
        initrds = {}
        for k in kernels:
            initrds[k] = os.path.join(tmp_dir, f"t1_{k}_{sname}.cpio.gz")
            build_initrd(k, bins, inc, autorun, initrds[k])
        if sname == "bench_binder":
            rtts: dict[str, list] = {k: [] for k in kernels}
            last_txt: dict[str, str] = {k: "" for k in kernels}
            for r in range(nruns):
                for k in kernels:
                    rc, txt, _ = run_qemu_once(k, initrds[k], smp=4, mem_mb=1024, disk_path=None, timeout_s=tmo)
                    last_txt[k] = txt
                    b = parse_binder_line(txt)
                    if b:
                        rtts[k].append(b)
            for k in kernels:
                if rtts[k]:
                    med = statistics.median(x["median_us"] for x in rtts[k])
                    p95 = statistics.median(x["p95_us"] for x in rtts[k])
                    p99 = statistics.median(x["p99_us"] for x in rtts[k])
                    res[k]["binder"] = {
                        "median_us": round(med, 2),
                        "p95_us": round(p95, 2),
                        "p99_us": round(p99, 2),
                        "median_us_runs": [x["median_us"] for x in rtts[k]],
                        "p95_us_runs": [x["p95_us"] for x in rtts[k]],
                        "p99_us_runs": [x["p99_us"] for x in rtts[k]],
                        "samples": rtts[k],
                    }
                    print(f"  {k:<10} binder: med={med:.2f}us p95={p95:.2f}us p99={p99:.2f}us (n={len(rtts[k])})")
                else:
                    res[k]["binder"] = {"error": True, "tail": last_txt[k][-800:]}
                    print(f"  {k:<10} binder: FAIL/UNAVAILABLE ({last_txt[k][-200:].strip()})")
            continue

        per_metric: dict[str, dict[str, list[float]]] = {k: {} for k in kernels}
        stats: dict[str, list] = {k: [] for k in kernels}
        skips: dict[str, dict[str, str]] = {k: {} for k in kernels}
        order: dict[str, list[str]] = {k: [] for k in kernels}
        for r in range(nruns):
            for k in kernels:
                rc, txt, dt = run_qemu_once(
                    k, initrds[k], smp=4, mem_mb=1024,
                    disk_path=disk if need_disk else None, snapshot=True, timeout_s=tmo
                )
                vals, sk, done = parse_bench_lines(txt)
                if not done:
                    print(f"  WARNING {k} {sname} run {r+1} rc={rc} did not emit BENCH_DONE")
                    with open(os.path.join(tmp_dir, f"fail_{k}_{sname}_{r+1}.log"), "w") as lf:
                        lf.write(txt)
                for mname, mv in vals.items():
                    if mname not in order[k]:
                        order[k].append(mname)
                    per_metric[k].setdefault(mname, []).append(mv)
                st = parse_bench_stats(txt)
                if st:
                    stats[k].append(st)
                skips[k].update(sk)
        for k in kernels:
            summary = {}
            for mname in order[k]:
                arr = per_metric[k][mname]
                summary[mname] = {
                    "median_ns": round(statistics.median(arr), 2),
                    "runs": arr,
                }
            res[k]["suites"][sname] = {"metrics": summary, "skips": skips[k], "stats": stats[k]}
            print(f"  {k:<10} {sname}: {len(summary)} metrics, {len(skips[k])} skips")
    return res


# -------- Tier 2 & Tier 3 (Distro + Real Apps) --------

def rc_marker_pattern(marker: str, rc: str = r"-?\d+") -> str:
    """Regex for the `<marker>:<rc>` line printed after a guest command.

    Kernel console messages share the serial line, so a printk can follow the
    exit code without a newline (stock 7.3 printed `binder: ... unknown
    command` right after `__MX_RC_...:0`). The code therefore ends at the
    first non-digit, not at a newline.
    """
    return rf"(?:^|\n){re.escape(marker)}:({rc})(?!\d)"


def parse_rc_marker(text: str, marker: str) -> tuple[int, str]:
    """Exit code and output of a guest command, given the console text."""
    m = re.search(rc_marker_pattern(marker), text)
    if not m:
        return -1, text
    return int(m.group(1)), text[:m.start()].strip()


class QemuPTY:
    def __init__(self, cmd: list[str], log_path: str):
        self.master_fd, slave_fd = pty.openpty()
        self.log_path = log_path
        self.log_f = open(log_path, "w", encoding="utf-8", errors="replace")
        self.buf = ""
        self.prompt = "__MX_PROMPT__# "
        self.proc = subprocess.Popen(
            cmd, stdin=slave_fd, stdout=slave_fd, stderr=slave_fd,
            close_fds=True, start_new_session=True,
        )
        os.close(slave_fd)

    def pump(self, timeout: float = 0.2) -> str:
        r, _, _ = select.select([self.master_fd], [], [], timeout)
        if not r:
            return ""
        try:
            data = os.read(self.master_fd, 65536).decode("utf-8", errors="replace")
        except OSError:
            return ""
        if data:
            c = clean_text(data)
            self.log_f.write(c)
            self.log_f.flush()
            self.buf += data
            if len(self.buf) > 1024 * 1024:
                self.buf = self.buf[-512 * 1024:]
        return data

    def wait_for(self, pattern: str, timeout: float = 90.0) -> str:
        rx = re.compile(pattern, re.DOTALL)
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                self.pump(0.05)
                raise RuntimeError(f"QEMU exited early rc={self.proc.returncode}: {clean_text(self.buf)[-400:]}")
            self.pump(0.2)
            cleaned = clean_text(self.buf)
            if rx.search(cleaned):
                return cleaned
        raise TimeoutError(f"Timeout waiting for /{pattern}/; tail={clean_text(self.buf)[-500:]}")

    def send_slow(self, data: bytes) -> None:
        # Chunked write with drain so PL011 RX FIFO doesn't overrun
        for i in range(0, len(data), 16):
            os.write(self.master_fd, data[i:i+16])
            time.sleep(0.02)
            self.pump(0.0)

    def wait_shell(self, timeout: float = 120.0) -> float:
        t0 = time.monotonic()
        deadline = t0 + timeout
        nudged = False
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                self.pump(0.05)
                raise RuntimeError(f"QEMU exited early rc={self.proc.returncode}: {clean_text(self.buf)[-400:]}")
            self.pump(0.2)
            cleaned = clean_text(self.buf)
            if "__FALLBACK_SHELL__#" in cleaned or re.search(r"root@avos[^\n]*#", cleaned):
                boot_s = time.monotonic() - t0
                time.sleep(0.3)
                setup = (
                    "stty -echo 2>/dev/null || true; "
                    "PROMPT_COMMAND=''; PS1='__MX_PROMPT__# '; PS2=''; "
                    "bind 'set enable-bracketed-paste off' 2>/dev/null || true; "
                    "export SYSTEMD_PAGER=cat SYSTEMD_COLORS=0"
                )
                marker = f"__MX_INIT_{int(time.time()*1000)}__"
                self.buf = ""
                self.send_slow(f"{setup}; printf '\\n%s:0\\n' '{marker}'\n".encode())
                self.wait_for(rc_marker_pattern(marker, "0") + rf".*{re.escape(self.prompt)}", timeout=25.0)
                return boot_s
            if not nudged and ("Reached target Graphical Interface" in cleaned or "Reached target Multi-User System" in cleaned):
                os.write(self.master_fd, b"\n")
                nudged = True
        raise TimeoutError("Timed out waiting for distro shell; tail=" + clean_text(self.buf)[-600:])

    def run(self, cmd: str, timeout: float = 90.0) -> tuple[int, str]:
        marker = f"__MX_RC_{int(time.time()*1000)}__"
        self.buf = ""
        c = cmd.strip().rstrip(";")
        payload = f"{{ {c}; }}; _mx_rc=$?; printf '\\n%s:%s\\n' '{marker}' \"$_mx_rc\"\n".encode()
        self.send_slow(payload)
        text = self.wait_for(rc_marker_pattern(marker) + rf".*{re.escape(self.prompt)}", timeout=timeout)
        return parse_rc_marker(text, marker)

    def close(self) -> None:
        try:
            if self.proc.poll() is None:
                try:
                    os.write(self.master_fd, b"poweroff -f\n")
                except OSError:
                    pass
                try:
                    self.proc.wait(timeout=4)
                except subprocess.TimeoutExpired:
                    self.proc.terminate()
                    try:
                        self.proc.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        self.proc.kill()
                        self.proc.wait(timeout=2)
        finally:
            try:
                os.close(self.master_fd)
            except OSError:
                pass
            self.log_f.close()
        findings = scan_file(self.log_path)
        if findings:
            raise RuntimeError(f"bench_full_matrix({self.log_path}): {format_findings(findings)}")


def build_android_distro_initrd(kernel_id: str, out_path: str, try_systemd: bool = True) -> None:
    base = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    mod_src = KERNELS[kernel_id]["modules_dir"]
    mod_order = KERNELS[kernel_id]["mod_order"]
    with tempfile.TemporaryDirectory(prefix=f"levia_{kernel_id}_dist_") as td:
        mod_dst = os.path.join(td, "lib", "modules")
        os.makedirs(mod_dst, exist_ok=True)
        for fn in mod_order:
            p = os.path.join(mod_src, fn)
            if os.path.isfile(p):
                shutil.copy2(p, os.path.join(mod_dst, fn))
        if try_systemd:
            switch_block = (
                "mkdir -p /newroot\n"
                "mount -t ext4 /dev/vda /newroot\n"
                "mount -t tmpfs -o mode=755 tmpfs /newroot/dev\n"
                "cp -a /dev/* /newroot/dev/ 2>/dev/null || true\n"
                "mkdir -p /newroot/dev/pts /newroot/dev/shm\n"
                "mount -t devpts devpts /newroot/dev/pts 2>/dev/null || true\n"
                "mount -t tmpfs -o mode=1777 tmpfs /newroot/dev/shm 2>/dev/null || true\n"
                "exec switch_root /newroot /nix/var/nix/profiles/system/init\n"
            )
        else:
            switch_block = (
                "mkdir -p /newroot\n"
                "mount -t ext4 /dev/vda /newroot\n"
                "mount -t tmpfs -o mode=755 tmpfs /newroot/dev\n"
                "cp -a /dev/* /newroot/dev/ 2>/dev/null || true\n"
                "mkdir -p /newroot/dev/pts /newroot/dev/shm\n"
                "mount -t devpts devpts /newroot/dev/pts 2>/dev/null || true\n"
                "mount -t tmpfs -o mode=1777 tmpfs /newroot/dev/shm 2>/dev/null || true\n"
                "mount -t proc proc /newroot/proc 2>/dev/null || true\n"
                "mount -t sysfs sysfs /newroot/sys 2>/dev/null || true\n"
                "mount -t tmpfs tmpfs /newroot/tmp 2>/dev/null || true\n"
                "mount -t tmpfs tmpfs /newroot/run 2>/dev/null || true\n"
                "mkdir -p /newroot/var/tmp /newroot/run/current-system\n"
                "chmod 1777 /newroot/var/tmp /newroot/tmp\n"
                "exec chroot /newroot /nix/var/nix/profiles/system/sw/bin/sh -c '"
                "export PATH=/nix/var/nix/profiles/system/sw/bin:/nix/var/nix/profiles/system/sw/sbin:/bin:/sbin:/usr/bin:/usr/sbin; "
                "ip link set lo up 2>/dev/null || true; "
                "PS1=\"__FALLBACK_SHELL__# \" exec /nix/var/nix/profiles/system/sw/bin/bash -i'\n"
            )
        ap = os.path.join(td, "autorun.sh")
        with open(ap, "w", encoding="utf-8") as f:
            f.write("#!/bin/sh\n" + android_init_preamble(kernel_id, mount_ext4=False) + switch_block)
        os.chmod(ap, 0o755)
        ovl_gz = os.path.join(td, "ovl.cpio.gz")
        subprocess.run(
            f"(cd '{td}' && find . | cpio -o -H newc --quiet | gzip -1) > '{ovl_gz}'",
            shell=True,
            check=True,
        )
        with open(out_path, "wb") as out_f:
            with open(base, "rb") as bf:
                shutil.copyfileobj(bf, out_f)
            with open(ovl_gz, "rb") as of:
                shutil.copyfileobj(of, out_f)


def build_stage_ext4(bins: dict[str, str], out_img: str) -> None:
    if os.path.exists(out_img):
        os.remove(out_img)
    with tempfile.TemporaryDirectory(prefix="levia_stage_ext4_") as td:
        for bname in ("bench_workload", "bench_app_android", "bench_binder"):
            dst = os.path.join(td, bname)
            shutil.copy2(bins[bname], dst)
            os.chmod(dst, 0o755)
        with open(os.path.join(td, "app_a.py"), "w", encoding="utf-8") as f:
            f.write(APP_A_PY)
        with open(os.path.join(td, "app_b.py"), "w", encoding="utf-8") as f:
            f.write(APP_B_PY)
        sys_lib = os.path.join(VM_OUT, "sysroot-lib")
        if os.path.isdir(sys_lib):
            shutil.copytree(sys_lib, os.path.join(td, "lib"), symlinks=True)
        subprocess.run([find_mke2fs(), "-t", "ext4", "-d", td, "-F", "-q", "-b", "4096", out_img, "32M"], check=True)


def run_guest_bin(name: str, args: str = "") -> str:
    return f"/mnt/bench/lib/ld-linux-aarch64.so.1 --library-path /mnt/bench/lib /mnt/bench/{name} {args}".strip()


APP_A_PY = r'''
import http.server, json, os, socketserver, sqlite3, statistics, threading, time, urllib.request, sys

DB = sys.argv[1]
SECS = float(sys.argv[2])
CONC = int(sys.argv[3]) if len(sys.argv) > 3 else 4
if os.path.exists(DB): os.remove(DB)

init_c = sqlite3.connect(DB)
init_c.execute("PRAGMA journal_mode=WAL")
init_c.execute("PRAGMA synchronous=NORMAL")
init_c.execute("CREATE TABLE items (id INTEGER PRIMARY KEY, val TEXT, cnt INTEGER)")
init_c.executemany("INSERT INTO items VALUES (?, ?, ?)", [(i, f"v{i}", 0) for i in range(1, 201)])
init_c.commit()
init_c.close()

tls = threading.local()
def get_conn():
    c = getattr(tls, "c", None)
    if c is None:
        c = sqlite3.connect(DB, timeout=30.0, isolation_level=None)
        c.execute("PRAGMA journal_mode=WAL")
        c.execute("PRAGMA synchronous=NORMAL")
        tls.c = c
    return c

class H(http.server.BaseHTTPRequestHandler):
    def log_message(self, *a): pass
    def do_GET(self):
        idx = (int(self.path.rsplit("/", 1)[-1]) % 200) + 1
        row = get_conn().execute("SELECT id, val, cnt FROM items WHERE id=?", (idx,)).fetchone()
        body = json.dumps({"id": row[0], "val": row[1], "cnt": row[2]}).encode()
        self.send_response(200); self.send_header("Content-Length", str(len(body))); self.end_headers()
        self.wfile.write(body)
    def do_POST(self):
        idx = (int(self.path.rsplit("/", 1)[-1]) % 200) + 1
        c = get_conn()
        c.execute("BEGIN IMMEDIATE")
        c.execute("UPDATE items SET cnt = cnt + 1 WHERE id=?", (idx,))
        c.execute("COMMIT")
        body = b'{"ok":1}'
        self.send_response(200); self.send_header("Content-Length", str(len(body))); self.end_headers()
        self.wfile.write(body)

class S(socketserver.ThreadingMixIn, http.server.HTTPServer):
    daemon_threads = True
    allow_reuse_address = True

srv = S(("127.0.0.1", 0), H)
port = srv.server_address[1]
threading.Thread(target=srv.serve_forever, daemon=True).start()

early_lat, late_lat = [], []
errs = [0]
lk = threading.Lock()
t0 = time.monotonic()
t_mid = t0 + SECS / 2.0
t_end = t0 + SECS

def client(cid):
    rng = cid * 97 + 1
    while time.monotonic() < t_end:
        rng = (rng * 1103515245 + 12345) & 0x7fffffff
        idx = rng % 200
        req_t0 = time.monotonic()
        try:
            if (rng & 3) == 0:
                req = urllib.request.Request(f"http://127.0.0.1:{port}/item/{idx}", data=b"{}", method="POST")
            else:
                req = urllib.request.Request(f"http://127.0.0.1:{port}/item/{idx}")
            with urllib.request.urlopen(req, timeout=5.0) as resp:
                resp.read()
            dt_ms = (time.monotonic() - req_t0) * 1000.0
            with lk:
                if req_t0 < t_mid: early_lat.append(dt_ms)
                else: late_lat.append(dt_ms)
        except Exception:
            with lk:
                errs[0] += 1

ts = [threading.Thread(target=client, args=(i,)) for i in range(CONC)]
for t in ts: t.start()
for t in ts: t.join()
dur = time.monotonic() - t0
srv.shutdown()
all_lat = sorted(early_lat + late_lat)
n = len(all_lat)
def q(arr, p):
    if not arr: return 0.0
    s = sorted(arr)
    return s[min(len(s)-1, int(len(s)*p))]

res = {
    "ok_reqs": n,
    "errs": errs[0],
    "dur_s": round(dur, 3),
    "req_s": round(n / dur, 2) if dur > 0 else 0.0,
    "p50_ms": round(q(all_lat, 0.50), 3),
    "p95_ms": round(q(all_lat, 0.95), 3),
    "p99_ms": round(q(all_lat, 0.99), 3),
    "early_req_s": round(len(early_lat) / (dur/2), 2) if dur > 0 else 0.0,
    "late_req_s": round(len(late_lat) / (dur/2), 2) if dur > 0 else 0.0,
    "early_p99_ms": round(q(early_lat, 0.99), 3),
    "late_p99_ms": round(q(late_lat, 0.99), 3),
}
print("APP_A_JSON=" + json.dumps(res))
'''


APP_B_PY = r'''
import json, os, shutil, subprocess, time, sys

base = "/var/tmp/pipeb"
shutil.rmtree(base, ignore_errors=True)
src = os.path.join(base, "src")
ext = os.path.join(base, "ext")
os.makedirs(src, exist_ok=True)
os.makedirs(ext, exist_ok=True)

tot = 0
target = 24 * 1024 * 1024
roots = ["/nix/store", "/usr", "/bin"]
for rt in roots:
    if not os.path.isdir(rt) or tot >= target:
        continue
    for r, ds, fs in os.walk(rt):
        if tot >= target:
            break
        for fn in fs:
            p = os.path.join(r, fn)
            if os.path.islink(p) or not os.path.isfile(p):
                continue
            try:
                sz = os.path.getsize(p)
            except OSError:
                continue
            if 1024 <= sz <= 2 * 1024 * 1024:
                try:
                    shutil.copy2(p, os.path.join(src, f"f_{tot}_{fn}"))
                    tot += sz
                except OSError:
                    continue
                if tot >= target:
                    break

t0 = time.monotonic_ns()
arch = os.path.join(base, "arch.tar.gz")
subprocess.run(f"tar -cf - -C '{src}' . | gzip -1 > '{arch}'", shell=True, check=True)
subprocess.run(f"gzip -dc '{arch}' | tar -xf - -C '{ext}'", shell=True, check=True)
subprocess.run(f"find '{ext}' -type f | xargs -P 4 -n 16 sha256sum > '{base}/sha.txt'", shell=True, check=True)
subprocess.run(f"grep -rnE 'root|nixos|system' '{ext}' > /dev/null 2>&1 || true", shell=True)
t1 = time.monotonic_ns()
shutil.rmtree(base, ignore_errors=True)

wall_s = (t1 - t0) / 1e9
mb_s = (tot / (1024 * 1024)) / wall_s if wall_s > 0 else 0.0
print("APP_B_JSON=" + json.dumps({"bytes": tot, "wall_s": round(wall_s, 3), "mb_s": round(mb_s, 2)}))
'''


def boot_distro_vm(kernel_id: str, disk_img: str, stage_img: str, tmp_dir: str) -> tuple[QemuPTY, float, str]:
    kinfo = KERNELS[kernel_id]
    log_path = os.path.join(tmp_dir, f"distro_{kernel_id}.log")
    base_cmd = [
        "qemu-system-aarch64",
        "-L", "/opt/homebrew/share/qemu",
        "-M", "virt,accel=hvf",
        "-cpu", "host",
        "-smp", "4",
        "-m", "2048",
        "-kernel", kinfo["image"],
        "-drive", f"file={disk_img},format=raw,if=none,id=d0,snapshot=on",
        "-device", "virtio-blk-pci,drive=d0",
        "-drive", f"file={stage_img},format=raw,if=none,id=d1,readonly=on",
        "-device", "virtio-blk-pci,drive=d1",
        "-netdev", "user,id=n0",
        "-device", "virtio-net-pci,netdev=n0",
        "-device", "virtio-rng-pci",
        "-device", "virtio-gpu-pci", "-display", "none",
        "-serial", "stdio", "-no-reboot",
    ]
    mount_bench_cmd = (
        "mkdir -p /mnt/bench && "
        "(if [ ! -e /dev/vdb ] && [ -r /sys/block/vdb/dev ]; then DEV=$(cat /sys/block/vdb/dev); mknod -m 660 /dev/vdb b ${DEV%:*} ${DEV#*:}; fi) && "
        "mount -t ext4 -o ro /dev/vdb /mnt/bench"
    )
    if not kinfo["needs_modules"]:
        append = (
            "root=/dev/vda rw rootwait init=/nix/var/nix/profiles/system/init "
            "console=ttyAMA0 earlycon=pl011,0x9000000 loglevel=4"
        )
        con = QemuPTY([*base_cmd, "-append", append], log_path)
        boot_s = con.wait_shell(timeout=150.0)
        con.run(mount_bench_cmd, timeout=20.0)
        return con, boot_s, "systemd"

    # Android GKI: first try full systemd via switch_root initrd; fallback to nixos chroot shell if devtmpfs blocks systemd
    initrd_sysd = os.path.join(tmp_dir, f"{kernel_id}_distro_systemd.cpio.gz")
    build_android_distro_initrd(kernel_id, initrd_sysd, try_systemd=True)
    con = QemuPTY([
        *base_cmd, "-initrd", initrd_sysd,
        "-append", "console=ttyAMA0 earlycon=pl011,0x09000000 rdinit=/init panic=-1",
    ], log_path)
    try:
        boot_s = con.wait_shell(timeout=55.0)
        con.run(mount_bench_cmd, timeout=20.0)
        return con, boot_s, "systemd"
    except Exception as exc:
        print(f"  [{kernel_id}] systemd boot did not reach prompt ({exc}); switching to fallback_nixos_root...")
        con.close()
        initrd_fb = os.path.join(tmp_dir, f"{kernel_id}_distro_fallback.cpio.gz")
        build_android_distro_initrd(kernel_id, initrd_fb, try_systemd=False)
        con = QemuPTY([
            *base_cmd, "-initrd", initrd_fb,
            "-append", "console=ttyAMA0 earlycon=pl011,0x09000000 rdinit=/init panic=-1",
        ], log_path + ".fallback")
        boot_s = con.wait_shell(timeout=45.0)
        con.run(mount_bench_cmd, timeout=20.0)
        return con, boot_s, "fallback_nixos_root"


def _aggregate_runs(runs: list):
    """Merge per-run result dicts: each numeric leaf becomes the median of the
    runs, with the per-run values kept next to it as <key>_runs; errors from any
    run are kept under "run_errors"."""
    runs = [r for r in runs if r is not None]
    if not runs:
        return {}
    if all(isinstance(r, dict) for r in runs):
        out: dict = {}
        keys: list = []
        for r in runs:
            for k in r:
                if k not in keys:
                    keys.append(k)
        errs = [r["error"] for r in runs if "error" in r]
        for k in keys:
            if k == "error":
                continue
            vals = [r[k] for r in runs if k in r]
            if all(isinstance(v, (int, float)) and not isinstance(v, bool) for v in vals):
                out[k] = round(statistics.median(vals), 3)
                out[f"{k}_runs"] = vals
            elif all(isinstance(v, dict) for v in vals):
                out[k] = _aggregate_runs(vals)
            else:
                out[k] = vals[0]
        if errs:
            out["run_errors"] = errs
            if len(errs) == len(runs):
                out["error"] = errs[-1]
        out["n_runs"] = len(runs) - len(errs)
        return out
    return runs[0]


def run_tiers_2_3_4b(bins: dict[str, str], kernels: list[str], stage_img: str, tmp_dir: str, runs: int = 5) -> tuple[dict, dict, dict]:
    """PLAN A9.1: boot every kernel once per run, interleaved A-B-C-A-B-C, and
    report medians with the per-run values."""
    per = {"t2": {k: [] for k in kernels}, "t3": {k: [] for k in kernels}, "t4b": {k: [] for k in kernels}}
    for r in range(runs):
        print(f"\n[Distro] interleaved run {r + 1}/{runs}")
        for k in kernels:
            t2, t3, t4b = _run_tiers_2_3_4b_once(bins, [k], stage_img, tmp_dir)
            per["t2"][k].append(t2.get(k))
            per["t3"][k].append(t3.get(k))
            per["t4b"][k].append(t4b.get(k))
    return (
        {k: _aggregate_runs(per["t2"][k]) for k in kernels},
        {k: _aggregate_runs(per["t3"][k]) for k in kernels},
        {k: _aggregate_runs(per["t4b"][k]) for k in kernels},
    )


def _run_tiers_2_3_4b_once(bins: dict[str, str], kernels: list[str], stage_img: str, tmp_dir: str) -> tuple[dict, dict, dict]:
    print("\n================ TIERS 2, 3 & 4B: DISTRO, REAL APPS & DISTRO SUSTAINED (-smp 4 -m 2048M) ================")
    disk_img = nixos_test_image(VM_OUT, "desktop")
    t2_res, t3_res, t4b_res = {}, {}, {}

    for k in kernels:
        print(f"\n[Distro] Booting {k} on {os.path.basename(disk_img)}...")
        con, boot_s, init_mode = boot_distro_vm(k, disk_img, stage_img, tmp_dir)
        print(f"  {k} booted ({init_mode}) in {boot_s:.2f}s")
        try:
            # Tier 2 measurements
            _, up_out = con.run("cat /proc/uptime")
            _, mem_out = con.run("grep -E 'MemTotal|MemFree|MemAvailable|Slab' /proc/meminfo")
            _, stat_out = con.run("cat /proc/stat | grep -E '^(ctxt|intr) '; sleep 2; cat /proc/stat | grep -E '^(ctxt|intr) '")

            up_s = float(up_out.split()[0]) if up_out.split() else boot_s
            mem_kv = {}
            for ln in mem_out.splitlines():
                if ":" in ln:
                    mk, mv = ln.split(":", 1)
                    mem_kv[mk.strip()] = int(mv.strip().split()[0])
            ctxt_vals, intr_vals = [], []
            for ln in stat_out.splitlines():
                if ln.startswith("ctxt "): ctxt_vals.append(int(ln.split()[1]))
                elif ln.startswith("intr "): intr_vals.append(int(ln.split()[1]))
            idle_ctxt_s = (ctxt_vals[1] - ctxt_vals[0]) / 2.0 if len(ctxt_vals) >= 2 else 0.0
            idle_intr_s = (intr_vals[1] - intr_vals[0]) / 2.0 if len(intr_vals) >= 2 else 0.0

            # Distro-hosted bench_workload
            rc, bw_out = con.run(f"LEVIA_NO_REBOOT=1 {run_guest_bin('bench_workload')}", timeout=90.0)
            bw_vals, _, _ = parse_bench_lines(bw_out)

            t2_res[k] = {
                "init_mode": init_mode,
                "boot_wall_s": round(boot_s, 2),
                "guest_uptime_s": round(up_s, 2),
                "meminfo_kb": mem_kv,
                "idle_ctxt_per_s": round(idle_ctxt_s, 1),
                "idle_intr_per_s": round(idle_intr_s, 1),
                "distro_bench_workload_ns": bw_vals,
            }
            print(f"  [Tier 2 {k}] uptime={up_s:.2f}s mem_free={mem_kv.get('MemFree')}KB idle_ctxt={idle_ctxt_s:.0f}/s idle_intr={idle_intr_s:.0f}/s")

            # Tier 3 App A: HTTP + SQLite WAL (10s)
            rc, out_a = con.run("python3 /mnt/bench/app_a.py /var/tmp/app_a.db 10 4", timeout=60.0)
            m_a = re.search(r"APP_A_JSON=(\{.*\})", out_a)
            app_a = json.loads(m_a.group(1)) if m_a else {"error": out_a[-300:]}
            print(f"  [Tier 3 App A {k}] {app_a}")

            # Tier 3 App B: Build/Archive/SHA256/Grep pipeline (~24 MiB ext4 scratch)
            rc, out_b = con.run("python3 /mnt/bench/app_b.py", timeout=90.0)
            m_b = re.search(r"APP_B_JSON=(\{.*\})", out_b)
            app_b = json.loads(m_b.group(1)) if m_b else {"error": out_b[-300:]}
            print(f"  [Tier 3 App B {k}] {app_b}")

            # Tier 3 App C: Android-style service/client + Binder inside distro
            rc, out_c = con.run(f"{run_guest_bin('bench_app_android', '/var/tmp 400')}; {run_guest_bin('bench_binder')} || true", timeout=60.0)
            m_c = re.search(r"APP_C_RESULT\s+frames=(\d+)\s+ops_s=([0-9.]+)\s+p50_us=([0-9.]+)\s+p95_us=([0-9.]+)\s+p99_us=([0-9.]+)\s+total_ms=([0-9.]+)\s+ok=(\d+)", out_c)
            app_c = {}
            if m_c:
                app_c = {
                    "frames": int(m_c.group(1)),
                    "ops_s": float(m_c.group(2)),
                    "p50_us": float(m_c.group(3)),
                    "p95_us": float(m_c.group(4)),
                    "p99_us": float(m_c.group(5)),
                    "total_ms": float(m_c.group(6)),
                }
            else:
                app_c = {"error": out_c[-300:]}
            b_dist = parse_binder_line(out_c)
            if b_dist:
                app_c["binder"] = b_dist
            print(f"  [Tier 3 App C {k}] {app_c}")
            t3_res[k] = {"app_a": app_a, "app_b": app_b, "app_c": app_c}

            # Tier 4B: 20s sustained multi-app distro load (App A + background CPU & ext4 file churn)
            sust_distro_cmd = (
                "M0=$(awk '/MemFree:/{print $2}' /proc/meminfo); "
                "(python3 -c 'import os,time; end=time.monotonic()+20; os.makedirs(\"/var/tmp/churn\",exist_ok=True); "
                "b=b\"X\"*8192; i=0\n"
                "while time.monotonic()<end:\n"
                " p=f\"/var/tmp/churn/c{i&15}\"\n"
                " fd=os.open(p, os.O_CREAT|os.O_RDWR|os.O_TRUNC, 0o644)\n"
                " os.write(fd, b)\n"
                " if (i&7)==0: os.fsync(fd)\n"
                " os.close(fd); i+=1' &) ; CH1=$!; "
                "python3 /mnt/bench/app_a.py /var/tmp/app_sust.db 20 4; "
                "wait $CH1 2>/dev/null || true; rm -rf /var/tmp/churn /var/tmp/app_sust.db*; sync; "
                "M1=$(awk '/MemFree:/{print $2}' /proc/meminfo); "
                "echo \"DISTRO_SUST_MEM m0=$M0 m1=$M1 drop=$((M0>M1?M0-M1:0))\""
            )
            rc, out_4b = con.run(sust_distro_cmd, timeout=90.0)
            m_4a = re.search(r"APP_A_JSON=(\{.*\})", out_4b)
            m_4m = re.search(r"DISTRO_SUST_MEM\s+m0=(\d+)\s+m1=(\d+)\s+drop=(\d+)", out_4b)
            t4b = json.loads(m_4a.group(1)) if m_4a else {"error": out_4b[-300:]}
            if m_4m:
                t4b["mem_start_kb"] = int(m_4m.group(1))
                t4b["mem_end_kb"] = int(m_4m.group(2))
                t4b["mem_drop_kb"] = int(m_4m.group(3))
            t4b_res[k] = t4b
            print(f"  [Tier 4B {k}] {t4b}")
        finally:
            con.close()

    return t2_res, t3_res, t4b_res


# -------- Tier 4A (bench_sustained) --------

def run_tier4a(bins: dict[str, str], kernels: list[str], secs: int, tmp_dir: str, runs: int = 5) -> dict:
    per: dict[str, list] = {k: [] for k in kernels}
    for r in range(runs):
        print(f"\n[Tier 4A] interleaved run {r + 1}/{runs}")
        for k in kernels:
            per[k].append(_run_tier4a_once(bins, [k], secs, tmp_dir).get(k))
    return {k: _aggregate_runs(per[k]) for k in kernels}


def _run_tier4a_once(bins: dict[str, str], kernels: list[str], secs: int, tmp_dir: str) -> dict:
    print(f"\n================ TIER 4A: SUSTAINED LOAD (bench_sustained --secs {secs}, -smp 4 -m 1024M) ================")
    disk = os.path.join(tmp_dir, "tier4_ext4.img")
    make_scratch_ext4(disk, 256)
    res = {}
    for k in kernels:
        initrd = os.path.join(tmp_dir, f"t4_{k}.cpio.gz")
        autorun = (
            "export LEVIA_NO_REBOOT=1\n"
            "/bin/bench_sustained\n"
        )
        build_initrd(k, bins, ["bench_sustained"], autorun, initrd)
        rc, txt, dt = run_qemu_once(
            k, initrd, smp=4, mem_mb=1024, disk_path=disk, snapshot=True,
            extra_append=f"sust_secs={secs}", timeout_s=secs * 6 + 90
        )
        parsed, done = parse_sust_lines(txt)
        res[k] = {"done": done, "wall_s": round(dt, 2), "workloads": parsed}
        print(f"  {k:<10} done={done} workloads={list(parsed.keys())} ({dt:.1f}s)")
    return res


# -------- Dedicated Levia Profiling --------

def run_levia_profiling(bins: dict[str, str], sust_secs: int, stage_img: str, tmp_dir: str) -> dict:
    print("\n================ LEVIA IN-KERNEL PROFILING (/proc/levia/* + tracefs) ================")
    disk = os.path.join(tmp_dir, "prof_ext4.img")
    make_scratch_ext4(disk, 256)
    prof = {}

    # 1. Profile bare benchmarks (bench_workload, bench_systems, bench_sustained)
    jobs = [
        ("bench_workload", False, "", 90),
        ("bench_systems", True, "", 180),
        ("bench_sustained", True, f"sust_secs={sust_secs}", sust_secs * 6 + 90),
    ]
    for sname, need_disk, extra_ap, tmo in jobs:
        inc = [sname] + (["noop"] if sname == "bench_systems" else [])
        trace_cmd = ""
        if sname == "bench_sustained":
            trace_cmd = (
                "echo 1 > /sys/kernel/tracing/tracing_on 2>/dev/null || true\n"
            )
        trace_dump = ""
        if sname == "bench_sustained":
            trace_dump = (
                "echo 0 > /sys/kernel/tracing/tracing_on 2>/dev/null || true\n"
                "echo '===LEVIA_TRACE_BEGIN==='\n"
                "head -n 120 /sys/kernel/tracing/trace 2>/dev/null || true\n"
                "echo '===LEVIA_TRACE_END==='\n"
            )
        autorun = (
            "export LEVIA_NO_REBOOT=1\n"
            "echo reset > /proc/levia/lockstat 2>/dev/null || true\n"
            "echo reset > /proc/levia/syscalls 2>/dev/null || true\n"
            "cat /proc/levia/wakeups > /tmp/w0 2>/dev/null || true\n"
            "echo 1 > /proc/levia/lockstat 2>/dev/null || true\n"
            "echo 1 > /proc/levia/syscalls 2>/dev/null || true\n"
            + trace_cmd +
            f"/bin/{sname} >/dev/null 2>&1 || true\n"
            "echo 0 > /proc/levia/lockstat 2>/dev/null || true\n"
            "echo 0 > /proc/levia/syscalls 2>/dev/null || true\n"
            "echo '===LEVIA_LOCKSTAT_BEGIN==='\n"
            "cat /proc/levia/lockstat 2>/dev/null || true\n"
            "echo '===LEVIA_LOCKSTAT_END==='\n"
            "echo '===LEVIA_SYSCALLS_BEGIN==='\n"
            "cat /proc/levia/syscalls 2>/dev/null || true\n"
            "echo '===LEVIA_SYSCALLS_END==='\n"
            "echo '===LEVIA_WAKE0_BEGIN==='\n"
            "cat /tmp/w0 2>/dev/null || true\n"
            "echo '===LEVIA_WAKE0_END==='\n"
            "echo '===LEVIA_WAKE1_BEGIN==='\n"
            "cat /proc/levia/wakeups 2>/dev/null || true\n"
            "echo '===LEVIA_WAKE1_END==='\n"
            "echo '===LEVIA_PMU_BEGIN==='\n"
            "cat /proc/levia/pmu 2>/dev/null || true\n"
            "echo '===LEVIA_PMU_END==='\n"
            + trace_dump
        )
        initrd = os.path.join(tmp_dir, f"prof_{sname}.cpio.gz")
        build_initrd("levia", bins, inc, autorun, initrd)
        rc, txt, _ = run_qemu_once(
            "levia", initrd, smp=4, mem_mb=1024,
            disk_path=disk if need_disk else None, snapshot=True,
            extra_append=extra_ap, timeout_s=tmo,
        )
        locks = parse_lockstat(extract_block(txt, "LEVIA_LOCKSTAT"))
        syss = parse_syscalls(extract_block(txt, "LEVIA_SYSCALLS"))
        w0 = parse_wakeups(extract_block(txt, "LEVIA_WAKE0"))
        w1 = parse_wakeups(extract_block(txt, "LEVIA_WAKE1"))
        wdelta = {wk: w1[wk] - w0.get(wk, 0) for wk in w1}
        prof[sname] = {
            "top_locks": locks[:15],
            "top_syscalls": syss[:20],
            "wakeup_deltas": wdelta,
            "pmu": extract_block(txt, "LEVIA_PMU").strip(),
            "lockstat_raw_sample": extract_block(txt, "LEVIA_LOCKSTAT")[:1500],
            "syscalls_raw_sample": extract_block(txt, "LEVIA_SYSCALLS")[:1500],
        }
        if sname == "bench_sustained":
            prof[sname]["trace_sample"] = extract_block(txt, "LEVIA_TRACE")
        print(f"  [Prof {sname}] locks={len(locks)} syscalls={len(syss)} wakes={wdelta}")

    # 2. Profile Tier 3 App A & App C inside booted NixOS distro on Levia
    disk_img = nixos_test_image(VM_OUT, "desktop")
    con, _, _ = boot_distro_vm("levia", disk_img, stage_img, tmp_dir)
    try:
        for pname, cmd in [
            ("distro_app_a", "python3 /mnt/bench/app_a.py /var/tmp/prof_a.db 8 4 >/dev/null"),
            ("distro_app_c", f"{run_guest_bin('bench_app_android', '/var/tmp 400')} >/dev/null"),
        ]:
            _, out = con.run(
                "echo reset > /proc/levia/lockstat; echo reset > /proc/levia/syscalls; "
                "cat /proc/levia/wakeups > /tmp/w0; "
                "echo 1 > /proc/levia/lockstat; echo 1 > /proc/levia/syscalls; "
                f"{cmd}; "
                "echo 0 > /proc/levia/lockstat; echo 0 > /proc/levia/syscalls; "
                "echo '===LEVIA_LOCKSTAT_BEGIN==='; cat /proc/levia/lockstat; echo '===LEVIA_LOCKSTAT_END==='; "
                "echo '===LEVIA_SYSCALLS_BEGIN==='; cat /proc/levia/syscalls; echo '===LEVIA_SYSCALLS_END==='; "
                "echo '===LEVIA_WAKE0_BEGIN==='; cat /tmp/w0; echo '===LEVIA_WAKE0_END==='; "
                "echo '===LEVIA_WAKE1_BEGIN==='; cat /proc/levia/wakeups; echo '===LEVIA_WAKE1_END==='",
                timeout=90.0,
            )
            locks = parse_lockstat(extract_block(out, "LEVIA_LOCKSTAT"))
            syss = parse_syscalls(extract_block(out, "LEVIA_SYSCALLS"))
            w0 = parse_wakeups(extract_block(out, "LEVIA_WAKE0"))
            w1 = parse_wakeups(extract_block(out, "LEVIA_WAKE1"))
            wdelta = {wk: w1[wk] - w0.get(wk, 0) for wk in w1}
            prof[pname] = {
                "top_locks": locks[:15],
                "top_syscalls": syss[:20],
                "wakeup_deltas": wdelta,
                "lockstat_raw_sample": extract_block(out, "LEVIA_LOCKSTAT")[:1500],
                "syscalls_raw_sample": extract_block(out, "LEVIA_SYSCALLS")[:1500],
            }
            print(f"  [Prof {pname}] locks={len(locks)} syscalls={len(syss)} wakes={wdelta}")
    finally:
        con.close()

    return prof


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernels", default="levia,stock73,android17", help="Comma-separated kernels")
    # PLAN A9.1: >= 5 interleaved runs per tier.
    ap.add_argument("--tier1-core-runs", type=int, default=5)
    ap.add_argument("--tier1-sub-runs", type=int, default=5)
    ap.add_argument("--sust-secs", type=int, default=15)
    ap.add_argument("--distro-runs", type=int, default=5, help="interleaved runs for Tiers 2, 3, 4a and 4b")
    ap.add_argument("--skip-profile", action="store_true")
    ap.add_argument("--results-json", default=os.path.join(VM_OUT, "bench_results.json"))
    ap.add_argument("--profile-json", default=os.path.join(VM_OUT, "bench_profile.json"))
    args = ap.parse_args()

    kernels = [k.strip() for k in args.kernels.split(",") if k.strip()]
    for k in kernels:
        if k not in KERNELS or not os.path.isfile(KERNELS[k]["image"]):
            sys.exit(f"Missing kernel image for {k}: {KERNELS.get(k, {}).get('image')}")

    with tempfile.TemporaryDirectory(prefix="levia_matrix_") as tmp_dir:
        bin_dir = os.path.join(VM_OUT, "matrix_bins")
        bins = compile_binaries(bin_dir)
        stage_img = os.path.join(tmp_dir, "bins.ext4")
        build_stage_ext4(bins, stage_img)

        results = {"kernels": kernels}
        results["tier1"] = run_tier1(bins, kernels, args.tier1_core_runs, args.tier1_sub_runs, tmp_dir)
        results["protocol"] = {
            "interleaved": True,
            "tier1_core_runs": args.tier1_core_runs,
            "tier1_sub_runs": args.tier1_sub_runs,
            "distro_runs": args.distro_runs,
            "kernel_images": {k: KERNELS[k]["image"] for k in kernels},
        }
        t2, t3, t4b = run_tiers_2_3_4b(bins, kernels, stage_img, tmp_dir, args.distro_runs)
        results["tier2"] = t2
        results["tier3"] = t3
        results["tier4a"] = run_tier4a(bins, kernels, args.sust_secs, tmp_dir, args.distro_runs)
        results["tier4b"] = t4b

        with open(args.results_json, "w", encoding="utf-8") as f:
            json.dump(results, f, indent=2)
        print(f"\n[bench_full_matrix] Wrote results to {args.results_json}")

        if not args.skip_profile and "levia" in kernels:
            prof = run_levia_profiling(bins, args.sust_secs, stage_img, tmp_dir)
            with open(args.profile_json, "w", encoding="utf-8") as f:
                json.dump(prof, f, indent=2)
            print(f"[bench_full_matrix] Wrote profile to {args.profile_json}")

    return 0


if __name__ == "__main__":
    sys.exit(main())
