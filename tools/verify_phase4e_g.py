#!/usr/bin/env python3
"""Phase 4E-4G Android Networking, Scoped Storage & Media/Input verification suite."""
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
CASE_RE = re.compile(r"^ANDROID4EG_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")
RTT_RE = re.compile(r"^BINDER_RTT_US\s+median=([0-9.]+)\s+p99=([0-9.]+)\s+ok=(\d+)$")

EXPECTED_CASES = [
    "bpf_lpm_trie_longest_prefix",
    "bpf_cgroup_sock_addr_hooks",
    "fwmark_and_uid_policy_routing",
    "fuse_passthrough_zero_roundtrip",
    "idmapped_mount_uid_gid_shift",
    "virtio_gpu_blob_prime_60fps_pacing",
    "multitouch_abs_mt_type_b",
    "virtio_snd_aaudio_mmap_pcm",
    "android_e2e_apk_lifecycle_and_doze",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_4eg_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "android_4eg_probe"))
        os.chmod(os.path.join(td, "bin", "android_4eg_probe"), 0o755)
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


def parse_rtt(out):
    for line in out.splitlines():
        m = RTT_RE.match(line.strip())
        if m and m.group(3) == "1":
            return float(m.group(1)), float(m.group(2))
    return None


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

    probe_src = os.path.join(REPO_ROOT, "tools", "android_4eg_probe.c")
    probe_bin = os.path.join(VM_OUT, "android_4eg_probe")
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
        "mkdir -p /sys/kernel/security /sys/fs/selinux /sys/fs/cgroup\n"
        "mount -t securityfs securityfs /sys/kernel/security 2>/dev/null || true\n"
        "mount -t selinuxfs selinuxfs /sys/fs/selinux 2>/dev/null || true\n"
        "mount -t cgroup2 none /sys/fs/cgroup 2>/dev/null || true\n"
        "/bin/android_4eg_probe\n"
        "echo ANDROID4EG_PROBE_RC=$?\n"
        "poweroff -f\n"
    )
    initrd_path = os.path.join(VM_OUT, "android-4eg-initramfs.cpio.gz")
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
        "1024M",
        "-nographic",
        "-device",
        "virtio-gpu-pci",
        "-display",
        "none",
        "-device",
        "virtio-multitouch-pci",
        "-audiodev",
        "none,id=snd0",
        "-device",
        "virtio-sound-pci,audiodev=snd0",
        "-kernel",
        kernel_img,
        "-initrd",
        initrd_path,
        "-append",
        "console=ttyAMA0 quiet root=/dev/ram0 rw rdinit=/init levia.topology=biglittle",
    ]
    try:
        proc = subprocess.run(qemu_cmd, capture_output=True, text=True, timeout=args.timeout)
        out = proc.stdout + "\n" + proc.stderr
    except subprocess.TimeoutExpired as exc:
        out = (exc.stdout.decode("utf-8", "replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")) + "\n" + \
              (exc.stderr.decode("utf-8", "replace") if isinstance(exc.stderr, bytes) else (exc.stderr or ""))
        sys.stderr.write(f"TIMEOUT after {args.timeout}s:\n" + out[-8192:] + "\n")
        sys.exit(1)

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

    levia_rtt = parse_rtt(out)
    stock_img = os.path.join(VM_OUT, "stock-linux-7.3-arm64.Image")
    if not os.path.isfile(stock_img):
        stock_img = os.path.join(VM_OUT, "stock-linux-6.18-arm64.Image")
    if os.path.isfile(stock_img) and levia_rtt is not None:
        stock_autorun = (
            "#!/bin/sh\n"
            "/bin/android_4eg_probe --binder-bench-only\n"
            "poweroff -f\n"
        )
        stock_initrd = os.path.join(VM_OUT, "stock-4eg-binder.cpio.gz")
        make_overlay_initrd(base_initrd, probe_bin, stock_autorun, stock_initrd)
        stock_cmd = [
            "qemu-system-aarch64",
            "-M",
            "virt",
            *accel,
            "-smp",
            "4",
            "-m",
            "1024M",
            "-nographic",
            "-no-reboot",
            "-kernel",
            stock_img,
            "-initrd",
            stock_initrd,
            "-append",
            "console=ttyAMA0 quiet rdinit=/init panic=-1",
        ]
        try:
            sp = subprocess.run(stock_cmd, stdin=subprocess.DEVNULL, capture_output=True, text=True, timeout=20)
            sout = sp.stdout + "\n" + sp.stderr
            stock_rtt = parse_rtt(sout)
            if stock_rtt is not None:
                print(
                    f"BINDER_RTT_COMPARE levia_med={levia_rtt[0]:.2f}us (p99={levia_rtt[1]:.2f}us) "
                    f"stock_med={stock_rtt[0]:.2f}us (p99={stock_rtt[1]:.2f}us)"
                )
            else:
                print(f"BINDER_RTT_LEVIA median={levia_rtt[0]:.2f}us p99={levia_rtt[1]:.2f}us (stock 6.18 image binder unavailable)")
        except subprocess.TimeoutExpired:
            print(f"BINDER_RTT_LEVIA median={levia_rtt[0]:.2f}us p99={levia_rtt[1]:.2f}us (stock check timed out)")

    if failed:
        print("\n--- VM OUTPUT ---")
        print(out)
        sys.exit(1)
    print(f"\nPhase 4E-4G verification PASSED ({len(EXPECTED_CASES)}/{len(EXPECTED_CASES)})")


if __name__ == "__main__":
    main()
