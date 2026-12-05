#!/usr/bin/env python3
"""Phase 2 Deep Kernel Observability & Profiling verification suite."""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
DANGER_RE = re.compile(
    r"Kernel panic|Oops:|Internal error:|Unable to handle kernel|BUG:|avos-rust: PANIC|"
    r"CircularDependency|possible circular locking|RecursiveLocking|SleepingInAtomic|BadUnlock"
)
CASE_RE = re.compile(r"^OBS_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")

EXPECTED_CASES = [
    "pmu_proc",
    "pmu_hw_cycles",
    "pmu_raw_inst",
    "pmu_callchain_sample",
    "lockstat",
    "syscall_hist",
    "rusage_self",
    "rusage_wait4_child",
    "proc_sched_io",
    "trace_formats",
    "sysfs_idle_freq",
    "proc_wakeups",
    "cgroup_energy",
    "trace_events_live",
]


def decode_varint(buf, pos):
    res = 0
    shift = 0
    while pos < len(buf) and shift < 64:
        b = buf[pos]
        pos += 1
        res |= (b & 0x7F) << shift
        if (b & 0x80) == 0:
            return res, pos
        shift += 7
    raise ValueError("truncated varint")


def scan_pb_fields(buf):
    pos = 0
    out = []
    while pos < len(buf):
        tag, pos = decode_varint(buf, pos)
        fnum = tag >> 3
        wire = tag & 7
        if wire == 0:
            val, pos = decode_varint(buf, pos)
            out.append((fnum, wire, b"", val))
        elif wire == 1:
            if pos + 8 > len(buf):
                raise ValueError("truncated fixed64")
            out.append((fnum, wire, buf[pos : pos + 8], 0))
            pos += 8
        elif wire == 2:
            ln, pos = decode_varint(buf, pos)
            if pos + ln > len(buf):
                raise ValueError("truncated len field")
            out.append((fnum, wire, buf[pos : pos + ln], ln))
            pos += ln
        else:
            raise ValueError(f"unexpected wire type {wire}")
    return out


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_obs_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "obs_probe"))
        os.chmod(os.path.join(td, "bin", "obs_probe"), 0o755)
        ap = os.path.join(td, "autorun.sh")
        with open(ap, "w", encoding="utf-8") as f:
            f.write(autorun_script)
        os.chmod(ap, 0o755)
        ovl_gz = os.path.join(td, "ovl.cpio.gz")
        subprocess.run(
            f"(cd '{td}' && find bin autorun.sh | cpio -o -H newc --quiet | gzip -1) > '{ovl_gz}'",
            shell=True,
            check=True,
        )
        with open(out_initrd, "wb") as out_f:
            with open(base_initrd, "rb") as bf:
                shutil.copyfileobj(bf, out_f)
            with open(ovl_gz, "rb") as of:
                shutil.copyfileobj(of, out_f)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--hvf", action="store_true", help="Use HVF -cpu host instead of TCG -cpu max")
    ap.add_argument("--timeout", type=int, default=45)
    args = ap.parse_args()

    os.makedirs(VM_OUT, exist_ok=True)
    kernel_img = os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image")
    base_initrd = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    if not os.path.isfile(kernel_img):
        sys.exit(f"Missing kernel image: {kernel_img}")
    if not os.path.isfile(base_initrd):
        sys.exit(f"Missing base initrd: {base_initrd} (run tools/prepare-vm-assets.sh)")

    probe_bin = os.path.join(VM_OUT, "obs_probe")
    subprocess.run(
        [
            os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh"),
            "-O2",
            "-Wall",
            "-Wextra",
            "-pthread",
            os.path.join(REPO_ROOT, "tools", "obs_probe.c"),
            "-o",
            probe_bin,
        ],
        check=True,
    )

    initrd = os.path.join(VM_OUT, "phase2-obs.cpio.gz")
    autorun = "#!/bin/sh\n/bin/obs_probe\necho __OBS_DONE__\npoweroff -f\n"
    make_overlay_initrd(base_initrd, probe_bin, autorun, initrd)

    log_path = os.path.join(VM_OUT, "phase2_obs.log")
    mach = "virt,accel=hvf,gic-version=3" if args.hvf else "virt,accel=tcg,gic-version=3"
    cpu = "host" if args.hvf else "max"
    cmd = [
        "qemu-system-aarch64",
        "-M", mach,
        "-cpu", cpu,
        "-smp", "2",
        "-m", "512",
        "-kernel", kernel_img,
        "-initrd", initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1",
        "-nographic",
        "-no-reboot",
    ]
    with open(log_path, "wb") as lf:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT)
        try:
            rc = p.wait(timeout=args.timeout)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            rc = -99

    with open(log_path, "r", encoding="utf-8", errors="replace") as lf:
        log_txt = lf.read()

    danger = DANGER_RE.findall(log_txt)
    if danger:
        print(f"FAIL: dangerous kernel messages detected: {danger}")
        sys.exit(1)
    if rc != 0 or "__OBS_DONE__" not in log_txt or "OBS_PROBE_DONE" not in log_txt:
        print(f"FAIL: guest did not complete cleanly (rc={rc})")
        print(log_txt[-2000:])
        sys.exit(1)

    cases = {}
    for line in log_txt.replace("\r", "").splitlines():
        m = CASE_RE.match(line.strip())
        if m:
            cases[m.group(1)] = (m.group(2), m.group(3))

    failed = []
    for name in EXPECTED_CASES:
        res = cases.get(name)
        if not res:
            failed.append(f"{name}=MISSING")
        else:
            st, det = res
            print(f"  [{st}] {name}: {det}")
            if st != "PASS":
                failed.append(f"{name}({det})")

    if failed:
        print("PHASE 2 PROBE FAILED:", ", ".join(failed))
        sys.exit(1)

    # Extract guest ftrace and test levia-trace Perfetto exporter
    m_tr = re.search(r"===TRACE_BEGIN===\r?\n(.*?)\r?\n===TRACE_END===", log_txt, re.S)
    if not m_tr or not m_tr.group(1).strip():
        sys.exit("FAIL: missing captured trace block from guest")

    ft_path = os.path.join(VM_OUT, "phase2_ftrace.txt")
    met_path = os.path.join(VM_OUT, "phase2_metrics.txt")
    pf_path = os.path.join(VM_OUT, "phase2.pftrace")
    with open(ft_path, "w", encoding="utf-8") as f:
        f.write(m_tr.group(1).replace("\r", "") + "\n")
    with open(met_path, "w", encoding="utf-8") as f:
        f.write("cgroup.cpu.energy_uj=1000\ncpu0.freq_khz=1800000\n")

    subprocess.run(
        [
            "cargo", "run", "--quiet",
            "--manifest-path", os.path.join(REPO_ROOT, "levia_os", "daemons", "Cargo.toml"),
            "--bin", "levia-trace",
            "--",
            "--from-ftrace", ft_path,
            "--metrics", met_path,
            "--out", pf_path,
        ],
        check=True,
    )

    with open(pf_path, "rb") as f:
        blob = f.read()
    top = scan_pb_fields(blob)
    if not top or any(fn != 1 or wt != 2 for fn, wt, _, _ in top):
        sys.exit("FAIL: invalid top-level Perfetto Trace protobuf framing")

    seen_pkt_fields = set()
    ftrace_events_count = 0
    for _, _, pkt_bytes, _ in top:
        pfields = scan_pb_fields(pkt_bytes)
        for fn, _, pval, _ in pfields:
            seen_pkt_fields.add(fn)
            if fn == 1:  # ftrace_events bundle
                bfields = scan_pb_fields(pval)
                ftrace_events_count += sum(1 for bfn, _, _, _ in bfields if bfn == 2)

    if not ({1, 6, 11, 60} <= seen_pkt_fields) or ftrace_events_count < 3:
        sys.exit(
            f"FAIL: incomplete Perfetto export fields={seen_pkt_fields}, ftrace_events={ftrace_events_count}"
        )

    print(
        f"PHASE 2 VERIFICATION PASS: {len(EXPECTED_CASES)}/{len(EXPECTED_CASES)} probe cases PASS, "
        f"pftrace={len(blob)}B ({len(top)} packets, {ftrace_events_count} ftrace events), 0 panics/lockdep warnings."
    )


if __name__ == "__main__":
    main()
