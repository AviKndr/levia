#!/usr/bin/env python3
"""Milestone M3 (Phase A4 + A5) FS integrity, net security & hang regression harness."""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
sys.path.insert(0, os.path.join(REPO_ROOT, "tools"))
from console_health import format_findings, scan_text  # noqa: E402
CASE_RE = re.compile(r"^M3_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")

EXPECTED_CASES = [
    "a4_rename_cycle",
    "a4_mount_ebusy_and_openat2_magic",
    "a4_ext4_efbig_and_loop_blkroset",
    "a51_sysctl_redirects_and_reuseport_euid",
    "a51_unix_scm_rights_deep_chain_and_bridge_loop",
    "a52_uffd_sigkill_and_rlimit_nproc",
    "a52_drm_gem_scoping_and_lock_order",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_m3_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "test_m3_fs_net_hangs"))
        os.chmod(os.path.join(td, "bin", "test_m3_fs_net_hangs"), 0o755)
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
    ap.add_argument("--tcg", action="store_true", help="Use TCG -cpu max instead of HVF -cpu host")
    ap.add_argument("--timeout", type=int, default=90)
    args = ap.parse_args()

    os.makedirs(VM_OUT, exist_ok=True)
    # LEVIA_KERNEL_IMAGE tests another image (e.g. a saved build) without touching bazel-bin.
    kernel_img = os.environ.get("LEVIA_KERNEL_IMAGE") or os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image")
    base_initrd = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    ext4_fixture = os.path.join(REPO_ROOT, "levia_kernel", "crates", "ext4", "testdata", "small.ext4")
    if not os.path.isfile(kernel_img):
        sys.exit(f"Missing kernel image: {kernel_img}")
    if not os.path.isfile(base_initrd):
        sys.exit(f"Missing base initrd: {base_initrd}")
    if not os.path.isfile(ext4_fixture):
        sys.exit(f"Missing ext4 fixture: {ext4_fixture}")

    src = os.path.join(REPO_ROOT, "tools", "test_m3_fs_net_hangs.c")
    bin_path = os.path.join(VM_OUT, "test_m3_fs_net_hangs")
    subprocess.run(
        [
            os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh"),
            src,
            "-O2",
            "-pthread",
            "-Wall",
            "-Wextra",
            "-o",
            bin_path,
        ],
        check=True,
    )

    disk_copy = os.path.join(VM_OUT, "m3-test.ext4")
    shutil.copy2(ext4_fixture, disk_copy)

    autorun = (
        "#!/bin/sh\n"
        "mkdir -p /mnt_ext4\n"
        "mount -t ext4 /dev/vda /mnt_ext4 || echo EXT4_MOUNT_FAIL\n"
        "/bin/test_m3_fs_net_hangs\n"
        "echo M3_RC=$?\n"
        "umount /mnt_ext4 2>/dev/null || true\n"
        "poweroff -f\n"
    )
    initrd_path = os.path.join(VM_OUT, "m3-initramfs.cpio.gz")
    make_overlay_initrd(base_initrd, bin_path, autorun, initrd_path)

    accel = ["-accel", "tcg", "-cpu", "max"] if args.tcg else ["-accel", "hvf", "-cpu", "host"]
    qemu_cmd = [
        "qemu-system-aarch64",
        "-M",
        "virt",
        *accel,
        "-smp",
        "4",
        "-m",
        "4096",
        "-nographic",
        "-kernel",
        kernel_img,
        "-initrd",
        initrd_path,
        "-drive",
        f"file={disk_copy},format=raw,if=none,id=d0",
        "-device",
        "virtio-blk-pci,drive=d0",
        "-device",
        "virtio-gpu-pci",
        "-append",
        "console=ttyAMA0 quiet root=/dev/ram0 rw rdinit=/init",
    ]
    try:
        proc = subprocess.run(qemu_cmd, capture_output=True, text=True, timeout=args.timeout)
        out = proc.stdout + "\n" + proc.stderr
    except subprocess.TimeoutExpired as exc:
        out_s = exc.stdout.decode(errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
        err_s = exc.stderr.decode(errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
        print(f"FAIL: QEMU timed out after {args.timeout}s\n--- STDOUT ---\n{out_s}\n--- STDERR ---\n{err_s}")
        sys.exit(124)

    findings = scan_text(out)
    if findings:
        print(out)
        sys.exit(f"FAIL: {format_findings(findings, label='verify_m3_fs_net_hangs')}")

    results = {}
    for line in out.splitlines():
        m = CASE_RE.match(line.strip())
        if m:
            results[m.group(1)] = (m.group(2), m.group(3))

    failed = False
    for name in EXPECTED_CASES:
        if name not in results:
            print(f"MISSING {name}")
            failed = True
        else:
            st, det = results[name]
            print(f"{st:4s} {name}: {det}")
            if st != "PASS":
                failed = True

    if failed:
        print("\n--- VM OUTPUT ---")
        print(out)
        sys.exit(1)
    print(f"\nMilestone M3 verification PASSED ({len(EXPECTED_CASES)}/{len(EXPECTED_CASES)})")


if __name__ == "__main__":
    main()
