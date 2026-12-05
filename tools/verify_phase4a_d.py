#!/usr/bin/env python3
"""Phase 4A-4D Core Android Kernel Foundations verification suite."""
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
    r"CircularDependency|possible circular locking|possible recursive locking|RecursiveLocking|SleepingInAtomic|BadUnlock"
)
CASE_RE = re.compile(r"^ANDROID_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")

EXPECTED_CASES = [
    "pr_set_vma_anon_name",
    "dma_heap_system_and_sync",
    "ashmem_compat",
    "binderfs_mount_and_ctl_add",
    "binder_servicemanager_ipc_and_fds",
    "binder_death_notification",
    "binder_freeze_and_cgroup",
    "binder_pi_uclamp_inheritance",
    "selinuxfs_and_proc_attr",
    "selinux_unix_peersec_and_enforcing_te",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_android_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "android_core_probe"))
        os.chmod(os.path.join(td, "bin", "android_core_probe"), 0o755)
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
    kernel_img = os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image")
    base_initrd = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    if not os.path.isfile(kernel_img):
        sys.exit(f"Missing kernel image: {kernel_img}")
    if not os.path.isfile(base_initrd):
        sys.exit(f"Missing base initrd: {base_initrd} (run ./tools/verify_phase2.py once to build initrd)")

    probe_src = os.path.join(REPO_ROOT, "tools", "android_core_probe.c")
    probe_bin = os.path.join(VM_OUT, "android_core_probe")
    subprocess.run(
        [
            os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh"),
            probe_src,
            "-O2",
            "-pthread",
            "-Wall",
            "-Wextra",
            "-o",
            probe_bin,
        ],
        check=True,
    )

    autorun = (
        "#!/bin/sh\n"
        "mkdir -p /sys/kernel/security /sys/fs/selinux\n"
        "mount -t securityfs securityfs /sys/kernel/security 2>/dev/null || true\n"
        "mount -t selinuxfs selinuxfs /sys/fs/selinux 2>/dev/null || true\n"
        "/bin/android_core_probe\n"
        "echo ANDROID_PROBE_RC=$?\n"
        "poweroff -f\n"
    )
    initrd_path = os.path.join(VM_OUT, "android-probe-initramfs.cpio.gz")
    make_overlay_initrd(base_initrd, probe_bin, autorun, initrd_path)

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
        "console=ttyAMA0 quiet root=/dev/ram0 rw rdinit=/init levia.topology=biglittle",
    ]
    proc = subprocess.run(qemu_cmd, capture_output=True, text=True, timeout=args.timeout)
    out = proc.stdout + "\n" + proc.stderr

    if DANGER_RE.search(out):
        print(out)
        sys.exit("FAIL: Kernel panic / lockdep / fatal error detected")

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
    print(f"\nPhase 4A-4D verification PASSED ({len(EXPECTED_CASES)}/{len(EXPECTED_CASES)})")


if __name__ == "__main__":
    main()
