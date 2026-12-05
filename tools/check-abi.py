#!/usr/bin/env python3
"""Verify Linux ABI vDSO and /proc + /sys registrations for levia_kernel."""
import argparse
import base64
import gzip
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

REQUIRED_TOP_PROC = {
    "/proc/buddyinfo", "/proc/cgroups", "/proc/cmdline", "/proc/config.gz",
    "/proc/consoles", "/proc/cpuinfo", "/proc/crypto", "/proc/devices",
    "/proc/diskstats", "/proc/execdomains", "/proc/filesystems", "/proc/interrupts",
    "/proc/iomem", "/proc/ioports", "/proc/kallsyms", "/proc/key-users",
    "/proc/keys", "/proc/kmsg", "/proc/kpagecgroup", "/proc/kpagecount",
    "/proc/kpageflags", "/proc/loadavg", "/proc/lockdep", "/proc/lockdep_stats",
    "/proc/locks", "/proc/meminfo", "/proc/misc", "/proc/modules",
    "/proc/pagetypeinfo", "/proc/partitions", "/proc/slabinfo", "/proc/softirqs",
    "/proc/stat", "/proc/swaps", "/proc/sysrq-trigger", "/proc/timer_list",
    "/proc/uptime", "/proc/version", "/proc/vmallocinfo", "/proc/vmstat",
    "/proc/zoneinfo",
}

REQUIRED_SYS_TREES = (
    "/sys/bus/clocksource/",
    "/sys/bus/pci/",
    "/sys/bus/platform/",
    "/sys/bus/virtio/",
    "/sys/class/drm/",
    "/sys/class/zram-control/",
    "/sys/devices/pci0000:00/",
    "/sys/devices/system/cpu/",
    "/sys/devices/system/clocksource/",
    "/sys/devices/virtual/",
    "/sys/firmware/devicetree/",
    "/sys/firmware/fdt",
    "/sys/firmware/qemu_fw_cfg/",
    "/sys/fs/cgroup/",
    "/sys/kernel/mm/",
    "/sys/kernel/reboot/",
    "/sys/kernel/security/",
    "/sys/kernel/tracing/",
)


def decode_procsys(log_path):
    txt = open(log_path, encoding="utf-8", errors="replace").read()
    m = None
    for m in re.finditer(r"^AVOS_PROCSYS_B64=(\S+)", txt, re.M):
        pass
    if not m:
        return None
    return sorted(set(gzip.decompress(base64.b64decode(m.group(1))).decode("utf-8", errors="replace").splitlines()))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--log", help="Boot serial log containing AVOS_PROCSYS_B64")
    args = ap.parse_args()

    vdso_rs = open(os.path.join(ROOT, "levia_kernel/vdso/src/lib.rs"), encoding="utf-8").read()
    for sym in (
        "__kernel_rt_sigreturn",
        "__kernel_clock_gettime",
        "__kernel_gettimeofday",
        "__kernel_clock_getres",
        "__kernel_getrandom",
    ):
        if sym not in vdso_rs:
            print(f"FAIL - vDSO symbol {sym} missing from levia_kernel/vdso/src/lib.rs")
            return 1

    storage_rs = open(os.path.join(ROOT, "levia_kernel/image/src/storage.rs"), encoding="utf-8").read()
    for p in sorted(REQUIRED_TOP_PROC):
        leaf = p[len("/proc/"):]
        if f'"{leaf}"' not in storage_rs:
            print(f"FAIL - {p} not registered in levia_kernel/image/src/storage.rs")
            return 1

    if args.log:
        live = decode_procsys(args.log)
        if live is None:
            print(f"FAIL - no AVOS_PROCSYS_B64 line found in {args.log}")
            return 1
        paths = set(live)
        missing_proc = sorted(p for p in REQUIRED_TOP_PROC if p not in paths)
        missing_sys = sorted(t for t in REQUIRED_SYS_TREES if not any(x == t or x.startswith(t) for x in paths))
        if missing_proc or missing_sys:
            print(f"FAIL - guest /proc or /sys ABI paths missing in {args.log}:")
            for x in missing_proc + missing_sys:
                print(f"  missing: {x}")
            return 1
        print(
            f"CLEAN - 5/5 pure-Rust vDSO symbols + {len(REQUIRED_TOP_PROC)}/{len(REQUIRED_TOP_PROC)} /proc "
            f"+ {len(REQUIRED_SYS_TREES)}/{len(REQUIRED_SYS_TREES)} /sys trees verified across {len(paths)} live files"
        )
        return 0

    print(
        f"CLEAN - 5/5 pure-Rust vDSO symbols + {len(REQUIRED_TOP_PROC)}/{len(REQUIRED_TOP_PROC)} "
        f"/proc registrations verified statically"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
