#!/usr/bin/env python3
"""Standalone differential filesystem runner (stock-linux-6.18-arm64.Image vs levia_kernel).

Runs identical fsdiff_probe binaries across tmpfs, ext4, and overlayfs on both kernels,
plus bidirectional cross-kernel ext4 disk verification with host e2fsck -fn checks.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
sys.path.insert(0, os.path.join(REPO_ROOT, "tools"))
from console_health import DANGER_RE, format_findings, scan_text  # noqa: E402
CASE_RE = re.compile(r"^FSDIFF_CASE\s+(\S+)\s+(PASS|FAIL|SKIP)\s+rc=(-?\d+)\s+errno=(-?\d+)\s+detail=(.*)$")


def find_e2fs_tool(name):
    for cand in (f"/opt/homebrew/opt/e2fsprogs/sbin/{name}", shutil.which(name) or ""):
        if cand and os.path.exists(cand):
            return cand
    raise FileNotFoundError(f"Missing {name} (install e2fsprogs)")


def build_probe(out_bin):
    src = os.path.join(REPO_ROOT, "tools", "fsdiff_probe.c")
    cc = os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh")
    subprocess.run([cc, "-O2", "-Wall", "-Wextra", src, "-o", out_bin], check=True)


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_fd_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "fsdiff_probe"))
        os.chmod(os.path.join(td, "bin", "fsdiff_probe"), 0o755)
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


def parse_cases(log_text):
    cases = {}
    for raw_line in log_text.replace("\r", "").splitlines():
        m = CASE_RE.match(raw_line.strip())
        if m:
            cases[m.group(1)] = {
                "status": m.group(2),
                "rc": int(m.group(3)),
                "errno": int(m.group(4)),
                "detail": m.group(5).strip(),
            }
    return cases


def run_vm(kernel_img, initrd, disk_img, timeout_s, log_path):
    cmd = [
        "qemu-system-aarch64",
        "-M", "virt,accel=hvf",
        "-cpu", "host",
        "-smp", "2",
        "-m", "512",
        "-kernel", kernel_img,
        "-initrd", initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1",
        "-drive", f"file={disk_img},format=raw,if=none,id=d0",
        "-device", "virtio-blk-pci,drive=d0",
        "-nographic",
        "-no-reboot",
    ]
    with open(log_path, "wb") as lf:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT)
        try:
            rc = p.wait(timeout=timeout_s)
        except subprocess.TimeoutExpired:
            p.kill()
            p.wait()
            rc = -99
    txt = open(log_path, encoding="utf-8", errors="replace").read()
    return rc, bool(DANGER_RE.search(txt)), parse_cases(txt)


SUITE_AUTORUN = """#!/bin/sh
set -u
mkdir -p /tmp/t_tmpfs /mnt/ext4 /tmp/ovl_low /tmp/ovl_up /tmp/ovl_work /tmp/ovl_mnt

/bin/fsdiff_probe --mode suite --root /tmp/t_tmpfs --fstype tmpfs

mount -t ext4 /dev/vda /mnt/ext4
/bin/fsdiff_probe --mode suite --root /mnt/ext4 --fstype ext4
umount /mnt/ext4

echo -n "LOWDATA" > /tmp/ovl_low/lower.txt
echo -n "GONE" > /tmp/ovl_low/rm_me.txt
grep -q overlay /proc/filesystems || { KVER=$(uname -r | cut -d. -f1,2); [ -f "/lib/modules/$KVER/overlay.ko" ] && /sbin/insmod "/lib/modules/$KVER/overlay.ko" || { [ -f /lib/modules/overlay.ko ] && /sbin/insmod /lib/modules/overlay.ko; }; } || true
if mount -t overlay overlay -o lowerdir=/tmp/ovl_low,upperdir=/tmp/ovl_up,workdir=/tmp/ovl_work /tmp/ovl_mnt; then
  /bin/fsdiff_probe --mode suite --root /tmp/ovl_mnt --fstype overlayfs --lower /tmp/ovl_low
  umount /tmp/ovl_mnt
fi
"""


def run_e2fsck(e2fsck_bin, disk_path):
    p = subprocess.run([e2fsck_bin, "-fn", disk_path], capture_output=True, text=True)
    return p.returncode == 0, (p.stdout + p.stderr).strip()


def main():
    ap = argparse.ArgumentParser(description="Differential filesystem runner (stock vs levia)")
    _def_73 = os.path.join(VM_OUT, "stock-linux-7.3-arm64.Image")
    _def_618 = os.path.join(VM_OUT, "stock-linux-6.18-arm64.Image")
    ap.add_argument("--stock-image", default=_def_73 if os.path.exists(_def_73) else _def_618)
    ap.add_argument("--rust-image", default=os.path.join(REPO_ROOT, "bazel-bin/levia_kernel/image/Image"))
    ap.add_argument("--initrd", default=os.path.join(VM_OUT, "test-initramfs.cpio.gz"))
    ap.add_argument("--out-dir", default=os.path.join(VM_OUT, "fsdiff"))
    ap.add_argument("--timeout", type=int, default=90)
    args = ap.parse_args()

    for p in (args.stock_image, args.rust_image, args.initrd):
        if not os.path.exists(p):
            print(f"ERROR: missing required file: {p}", file=sys.stderr)
            return 2

    mke2fs = find_e2fs_tool("mke2fs")
    e2fsck = find_e2fs_tool("e2fsck")
    os.makedirs(args.out_dir, exist_ok=True)
    probe_bin = os.path.join(args.out_dir, "fsdiff_probe")
    print("[fsdiff] Compiling fsdiff_probe via tools/aarch64-cc.sh...")
    build_probe(probe_bin)

    suite_initrd = os.path.join(args.out_dir, "suite.cpio.gz")
    make_overlay_initrd(args.initrd, probe_bin, SUITE_AUTORUN, suite_initrd)

    def new_ext4(path):
        if os.path.exists(path):
            os.unlink(path)
        subprocess.run([mke2fs, "-q", "-t", "ext4", "-b", "4096", "-O", "^orphan_file", path, "16384"], check=True)

    stock_disk = os.path.join(args.out_dir, "stock.ext4")
    levia_disk = os.path.join(args.out_dir, "levia.ext4")
    new_ext4(stock_disk)
    new_ext4(levia_disk)

    print(f"[fsdiff] Running tmpfs/ext4/overlayfs suite on {os.path.basename(args.stock_image)}...")
    s_rc, s_panic, s_cases = run_vm(
        args.stock_image, suite_initrd, stock_disk, args.timeout, os.path.join(args.out_dir, "suite_stock.log")
    )
    print("[fsdiff] Running tmpfs/ext4/overlayfs suite on levia_kernel...")
    l_rc, l_panic, l_cases = run_vm(
        args.rust_image, suite_initrd, levia_disk, args.timeout, os.path.join(args.out_dir, "suite_levia.log")
    )
    l_fsck_ok, l_fsck_msg = run_e2fsck(e2fsck, levia_disk)

    all_names = sorted(set(s_cases) | set(l_cases))
    regressions = []
    print("\n=== Differential Filesystem Suite Results ===")
    print(f"{'Case':<40} {'Stock':<8} {'Levia':<8} {'Detail'}")
    print("-" * 92)
    for name in all_names:
        sc = s_cases.get(name, {"status": "MISSING", "detail": "-"})
        lc = l_cases.get(name, {"status": "MISSING", "detail": "-"})
        mark = ""
        if sc["status"] == "PASS" and lc["status"] != "PASS":
            regressions.append(name)
            mark = "  <-- REGRESSION"
        print(f"{name:<40} {sc['status']:<8} {lc['status']:<8} stock={sc['detail']} levia={lc['detail']}{mark}")

    # Bidirectional cross-kernel ext4 checks
    write_initrd = os.path.join(args.out_dir, "write_cross.cpio.gz")
    verify_initrd = os.path.join(args.out_dir, "verify_cross.cpio.gz")
    make_overlay_initrd(
        args.initrd,
        probe_bin,
        "#!/bin/sh\nmount -t ext4 /dev/vda /mnt/disk\n/bin/fsdiff_probe --mode write-cross --root /mnt/disk\numount /mnt/disk\n",
        write_initrd,
    )
    make_overlay_initrd(
        args.initrd,
        probe_bin,
        "#!/bin/sh\nmount -t ext4 /dev/vda /mnt/disk\n/bin/fsdiff_probe --mode verify-cross --root /mnt/disk\numount /mnt/disk\n",
        verify_initrd,
    )

    cross_l2s = os.path.join(args.out_dir, "cross_levia_to_stock.ext4")
    cross_s2l = os.path.join(args.out_dir, "cross_stock_to_levia.ext4")
    new_ext4(cross_l2s)
    new_ext4(cross_s2l)

    print("\n=== Cross-Kernel Ext4 Interoperability ===")
    _, p1, _ = run_vm(args.rust_image, write_initrd, cross_l2s, args.timeout, os.path.join(args.out_dir, "cross_l_w.log"))
    fsck_l2s_ok, fsck_l2s_msg = run_e2fsck(e2fsck, cross_l2s)
    _, p2, c_l2s = run_vm(args.stock_image, verify_initrd, cross_l2s, args.timeout, os.path.join(args.out_dir, "cross_s_r.log"))
    l2s_pass = c_l2s.get("ext4_cross:verify_cross", {}).get("status") == "PASS"

    _, p3, _ = run_vm(args.stock_image, write_initrd, cross_s2l, args.timeout, os.path.join(args.out_dir, "cross_s_w.log"))
    _, p4, c_s2l = run_vm(args.rust_image, verify_initrd, cross_s2l, args.timeout, os.path.join(args.out_dir, "cross_l_r.log"))
    fsck_s2l_ok, _ = run_e2fsck(e2fsck, cross_s2l)
    s2l_pass = c_s2l.get("ext4_cross:verify_cross", {}).get("status") == "PASS"

    print(f"  suite e2fsck(levia.ext4):  clean={l_fsck_ok}")
    print(f"  levia->stock ext4 cross:   e2fsck={fsck_l2s_ok} verify={l2s_pass} detail={c_l2s.get('ext4_cross:verify_cross', {}).get('detail', '-')}")
    print(f"  stock->levia ext4 cross:   e2fsck={fsck_s2l_ok} verify={s2l_pass} detail={c_s2l.get('ext4_cross:verify_cross', {}).get('detail', '-')}")

    any_panic = s_panic or l_panic or p1 or p2 or p3 or p4
    if not l_fsck_ok:
        regressions.append(f"e2fsck_suite:{l_fsck_msg}")
    if not (fsck_l2s_ok and l2s_pass):
        regressions.append("cross_levia_to_stock")
    if not (fsck_s2l_ok and s2l_pass):
        regressions.append("cross_stock_to_levia")

    report = {
        "stock": s_cases,
        "levia": l_cases,
        "suite_e2fsck_levia": l_fsck_ok,
        "cross_levia_to_stock": {"e2fsck": fsck_l2s_ok, "verify": c_l2s},
        "cross_stock_to_levia": {"e2fsck": fsck_s2l_ok, "verify": c_s2l},
        "panic": any_panic,
        "regressions": regressions,
    }
    rep_path = os.path.join(args.out_dir, "fsdiff-report.json")
    with open(rep_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"\n[fsdiff] Report written to {rep_path}")
    if any_panic or regressions or not all_names:
        print(f"FSDIFF: FAIL (regressions={regressions}, panic={any_panic})")
        return 1
    print(f"FSDIFF: PASS ({len(all_names)}/{len(all_names)} cases + bidirectional ext4 cross-check)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
