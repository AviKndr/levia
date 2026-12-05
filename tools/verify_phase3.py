#!/usr/bin/env python3
"""Phase 3 Real Heterogeneous Scheduling (PELT + uclamp + EAS + schedutil + ADPF) verification suite."""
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
CASE_RE = re.compile(r"^EAS_CASE\s+(\S+)\s+(PASS|FAIL)\s+detail=(.*)$")

EXPECTED_CASES = [
    "topology_sysfs",
    "pelt_util_tracking",
    "vruntime_no_uclamp_hack",
    "eas_high_uclamp_big_core",
    "eas_low_uclamp_little_core",
    "eas_cgroup_uclamp_steer",
    "schedutil_freq_scaling",
    "adpf_renderthread_boost",
    "sched_deadline_ui_pacing",
    "tier0_p99_wakeup_lt_1ms",
]


def make_overlay_initrd(base_initrd, probe_bin, autorun_script, out_initrd):
    with tempfile.TemporaryDirectory(prefix="levia_eas_ovl_") as td:
        os.makedirs(os.path.join(td, "bin"), exist_ok=True)
        shutil.copy2(probe_bin, os.path.join(td, "bin", "sched_eas_probe"))
        os.chmod(os.path.join(td, "bin", "sched_eas_probe"), 0o755)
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
    ap.add_argument("--timeout", type=int, default=45)
    args = ap.parse_args()

    os.makedirs(VM_OUT, exist_ok=True)
    kernel_img = os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image")
    base_initrd = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    if not os.path.isfile(kernel_img):
        sys.exit(f"Missing kernel image: {kernel_img}")
    if not os.path.isfile(base_initrd):
        sys.exit(f"Missing base initrd: {base_initrd}")

    probe_bin = os.path.join(VM_OUT, "sched_eas_probe")
    subprocess.run(
        [
            os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh"),
            "-O2",
            "-Wall",
            "-Wextra",
            "-pthread",
            os.path.join(REPO_ROOT, "tools", "sched_eas_probe.c"),
            "-o",
            probe_bin,
        ],
        check=True,
    )

    initrd = os.path.join(VM_OUT, "phase3-eas.cpio.gz")
    autorun = "#!/bin/sh\n/bin/sched_eas_probe\necho __EAS_DONE__\npoweroff -f\n"
    make_overlay_initrd(base_initrd, probe_bin, autorun, initrd)

    log_path = os.path.join(VM_OUT, "phase3_eas.log")
    mach = "virt,accel=tcg" if args.tcg else "virt,accel=hvf"
    cpu = "max" if args.tcg else "host"
    cmd = [
        "qemu-system-aarch64",
        "-M", mach,
        "-cpu", cpu,
        "-smp", "4",
        "-m", "512",
        "-kernel", kernel_img,
        "-initrd", initrd,
        "-append", "console=ttyAMA0 rdinit=/init panic=-1 levia.topology=biglittle",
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
    if rc != 0 or "__EAS_DONE__" not in log_txt or "EAS_PROBE_DONE" not in log_txt:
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
        print("PHASE 3 PROBE FAILED:", ", ".join(failed))
        sys.exit(1)

    m_tr = re.search(r"===P3_TRACE_BEGIN===\r?\n(.*?)\r?\n===P3_TRACE_END===", log_txt, re.S)
    if not m_tr:
        sys.exit("FAIL: missing captured Phase 3 ftrace block")
    tr_txt = m_tr.group(1)
    for ev in ("sched_pelt_se:", "sched_util_clamp:", "cpu_frequency:"):
        if ev not in tr_txt:
            sys.exit(f"FAIL: missing {ev} in captured Phase 3 tracefs output")

    print(
        f"PHASE 3 VERIFICATION PASS: {len(EXPECTED_CASES)}/{len(EXPECTED_CASES)} cases PASS "
        f"(big.LITTLE EAS + PELT + schedutil + ADPF + Tier-0 p99 < 1 ms), tracefs OK, 0 panics/lockdep warnings."
    )


if __name__ == "__main__":
    main()
