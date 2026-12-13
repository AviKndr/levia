#!/usr/bin/env python3
"""Milestone M1 (Phase A0 + A1) privilege-boundary & security regression harness."""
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
CASE_RE = re.compile(r"^M1_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")

EXPECTED_CASES = [
    "a0_userns_priv_blocked",
    "a0_userns_seccomp_landlock_allowed",
    "a0_aio_creds",
    "a0_iouring_shared_checks",
    "a1_setuid_clears_dumpable",
    "a1_write_kills_suid",
    "a0_aio_worker_kills_suid",
    "a0_iouring_async_worker_creds",
    "a0_iouring_sqpoll_creds",
    "a1_xattr_inode_perm",
    "a1_coredump_no_symlink_trunc",
    "a1_mounts_lock_and_nodev",
    "a1_tracefs_debugfs_devtmpfs_perms",
    "a1_ptrace_daif_and_suspend_seccomp",
    "a1_proc_mem_vdso_ro_shared_cow",
    "a1_tty_tiocspgrp_and_fsetown",
    "a1_binder_context_mgr_and_selinux_attr",
    "a1_procfs_pid1_restricted",
    "a1_cgroup_migration_and_clone3",
    "a1_netlink_xfrm_cap_net_admin",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_m1_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "test_m1_security"))
        os.chmod(os.path.join(td, "bin", "test_m1_security"), 0o755)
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
    ap.add_argument("--timeout", type=int, default=60)
    args = ap.parse_args()

    os.makedirs(VM_OUT, exist_ok=True)
    # LEVIA_KERNEL_IMAGE tests another image (e.g. a saved build) without touching bazel-bin.
    kernel_img = os.environ.get("LEVIA_KERNEL_IMAGE") or os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image")
    base_initrd = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    if not os.path.isfile(kernel_img):
        sys.exit(f"Missing kernel image: {kernel_img}")
    if not os.path.isfile(base_initrd):
        sys.exit(f"Missing base initrd: {base_initrd}")

    src = os.path.join(REPO_ROOT, "tools", "test_m1_security.c")
    bin_path = os.path.join(VM_OUT, "test_m1_security")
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

    autorun = (
        "#!/bin/sh\n"
        "mkdir -p /sys/kernel/tracing /sys/kernel/debug /sys/kernel/security /sys/fs/selinux /sys/fs/cgroup /dev/binderfs\n"
        "mount -t tracefs tracefs /sys/kernel/tracing 2>/dev/null || true\n"
        "mount -t debugfs debugfs /sys/kernel/debug 2>/dev/null || true\n"
        "mount -t securityfs securityfs /sys/kernel/security 2>/dev/null || true\n"
        "mount -t selinuxfs selinuxfs /sys/fs/selinux 2>/dev/null || true\n"
        "mount -t cgroup2 none /sys/fs/cgroup 2>/dev/null || true\n"
        "mount -t binder binder /dev/binderfs 2>/dev/null || true\n"
        "/bin/test_m1_security\n"
        "echo M1_SECURITY_RC=$?\n"
        "poweroff -f\n"
    )
    initrd_path = os.path.join(VM_OUT, "m1-security-initramfs.cpio.gz")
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
        "512M",
        "-nographic",
        "-kernel",
        kernel_img,
        "-initrd",
        initrd_path,
        "-append",
        "console=ttyAMA0 quiet root=/dev/ram0 rw rdinit=/init",
    ]
    proc = subprocess.run(qemu_cmd, capture_output=True, text=True, timeout=args.timeout)
    out = proc.stdout + "\n" + proc.stderr

    findings = scan_text(out)
    if findings:
        print(out)
        sys.exit(f"FAIL: {format_findings(findings, label='verify_m1_security')}")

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
    print(f"\nMilestone M1 security verification PASSED ({len(EXPECTED_CASES)}/{len(EXPECTED_CASES)})")


if __name__ == "__main__":
    main()
