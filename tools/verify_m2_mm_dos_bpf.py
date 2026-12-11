#!/usr/bin/env python3
"""Milestone M2 (Phase A2 + A3) MM isolation, DoS bounds & eBPF regression harness."""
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
CASE_RE = re.compile(r"^M2_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")

EXPECTED_CASES = [
    "a21_stack_aslr_and_no_mte",
    "a21_above_4g_ram",
    "a22_ro_mprotect_blocked",
    "a22_mremap_cross_vma",
    "a22_membarrier_global",
    "a22_cgroup_freeze_syscall",
    "a23_dos_caps",
    "a3_ebpf_soundness_and_testrun",
    "a3_ebpf_rejections_errno_and_log",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_m2_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "test_m2_mm_dos_bpf"))
        os.chmod(os.path.join(td, "bin", "test_m2_mm_dos_bpf"), 0o755)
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
    if not os.path.isfile(kernel_img):
        sys.exit(f"Missing kernel image: {kernel_img}")
    if not os.path.isfile(base_initrd):
        sys.exit(f"Missing base initrd: {base_initrd}")

    src = os.path.join(REPO_ROOT, "tools", "test_m2_mm_dos_bpf.c")
    bin_path = os.path.join(VM_OUT, "test_m2_mm_dos_bpf")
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
        "mkdir -p /sys/fs/cgroup\n"
        "mount -t cgroup2 none /sys/fs/cgroup 2>/dev/null || true\n"
        "/bin/test_m2_mm_dos_bpf\n"
        "echo M2_RC=$?\n"
        "poweroff -f\n"
    )
    initrd_path = os.path.join(VM_OUT, "m2-initramfs.cpio.gz")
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
        "8192",
        "-nographic",
        "-kernel",
        kernel_img,
        "-initrd",
        initrd_path,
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
        sys.exit(f"FAIL: {format_findings(findings, label='verify_m2_mm_dos_bpf')}")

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
    print(f"\nMilestone M2 verification PASSED ({len(EXPECTED_CASES)}/{len(EXPECTED_CASES)})")


if __name__ == "__main__":
    main()
