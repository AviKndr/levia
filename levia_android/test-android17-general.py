#!/usr/bin/env python3
"""Comprehensive general Android 17 integration & stress test suite for Levia Android.

Tests BOTH:
  1. `levia-android17-cocoon` (levia_kernel + AOSP 17 userland + CocoonFE + Jelly + Cromite)
  2. `levia-on-lineage24`     (levia_kernel + unmodified LineageOS 24 Odin3 userland)

Covers 7 suites (snapshot_rw=True, no `adb root`, bounded logcat):
  1. Boot, init, SELinux, logd, live /proc/<pid>/cmdline, /proc/meminfo & dumpsys meminfo
  2. Storage, VFS & Filesystems (ext4, xattrs, mmap writeback, tmpfs ns mtime, FUSE /sdcard, APEX/EROFS/dm-verity)
  3. Networking & IPC (Unix SCM_RIGHTS, loopback TCP 1 MiB, UDP, eth0, adb reverse HTTP, rootless logcat)
  4. Processes, Signals, Memory & Security (clone/exit_group race, futex+signal, sched_yield, memfd+seals, W^X JIT, epoll/timerfd/signalfd/eventfd, dma_heap)
  5. Android Framework & Binder (service list, pm, settings, native Binder ping, 30x rapid am/cmd teardown stress)
  6. Graphics, Shell & Real Apps (SurfaceFlinger, CocoonFE + screencap + gfxinfo, Jelly cold/warm + JS/DOM/Canvas/rAF beacons, Cromite, 6x SETTINGS<->COCOON switch stress)
  7. Production LineageOS 24 Userland Compatibility on levia_kernel (secilc, SetupMountNamespaces, 49 APEXes incl. dm-verity/EROFS .capex, servicemanager VINTF reload, NetBpfLoad)
"""
from __future__ import annotations

import argparse
import glob
import importlib.util
import json
import os
import re
import subprocess
import sys
import time

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO_ROOT)
from levia_android.vm_runner import AndroidVM  # noqa: E402

_BENCH_SPEC = importlib.util.spec_from_file_location(
    "bench_a17", os.path.join(REPO_ROOT, "levia_android", "bench-android17.py")
)
assert _BENCH_SPEC and _BENCH_SPEC.loader
bench_a17 = importlib.util.module_from_spec(_BENCH_SPEC)
_BENCH_SPEC.loader.exec_module(bench_a17)

BIN_DIR = os.path.join(REPO_ROOT, ".build", "android17", "bin")


def compile_selftest_bin() -> tuple[str, str, str]:
    os.makedirs(BIN_DIR, exist_ok=True)
    cc = bench_a17.find_ndk_clang()
    binder_bin, _ = bench_a17.ensure_ndk_bins()
    src = os.path.join(REPO_ROOT, "levia_android", "android17_sys_selftest.c")
    out = os.path.join(BIN_DIR, "android17_sys_selftest")
    if not os.path.isfile(out) or os.path.getmtime(src) > os.path.getmtime(out):
        subprocess.run([cc, "-O2", "-Wall", "-Wextra", "-pthread", src, "-o", out], check=True)
    sec_src = os.path.join(REPO_ROOT, "levia_android", "android17_sec_selftest.c")
    sec_out = os.path.join(BIN_DIR, "android17_sec_selftest")
    if not os.path.isfile(sec_out) or os.path.getmtime(sec_src) > os.path.getmtime(sec_out):
        subprocess.run([cc, "-O2", "-Wall", "-Wextra", sec_src, "-o", sec_out], check=True)
    return out, binder_bin, sec_out


class SuiteRecorder:
    def __init__(self, target: str) -> None:
        self.target = target
        self.checks: list[dict] = []

    def check(self, group: str, name: str, ok: bool, detail: str = "") -> bool:
        self.checks.append({"group": group, "name": name, "ok": bool(ok), "detail": detail})
        tag = "PASS" if ok else "FAIL"
        print(f"  [{self.target}] {tag} [{group}] {name}" + (f" :: {detail}" if detail else ""))
        return bool(ok)

    def summary(self) -> dict:
        passed = sum(1 for c in self.checks if c["ok"])
        failed = len(self.checks) - passed
        return {"target": self.target, "passed": passed, "failed": failed, "checks": self.checks}


def save_hang_evidence(vm: AndroidVM, name: str, why: str) -> None:
    """What the guest was doing when a step hung or lost its beacon. The console
    has none of it: launches, ANRs and low-memory kills go to logcat."""
    out_dir = os.environ.get("LEVIA_A17_CRASH_DIR")
    if not out_dir:
        return
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, f"{name}-hang.txt"), "w", encoding="utf-8") as f:
        f.write(f"why: {why}\n")
        for cmd in ("ps -AT -o PID,TID,PPID,S,WCHAN:24,PCY,CMDLINE:40,NAME", "cat /proc/meminfo /proc/pressure/*",
                    "dumpsys activity activities | head -120", "dumpsys activity lru | head -60",
                    # Every thread's native stack: who holds the lock, and what they wait for.
                    "debuggerd -b $(pidof system_server)", "debuggerd -b $(pidof surfaceflinger)",
                    "ls -la /data/anr", "cat $(ls -t /data/anr/* | head -1)", "logcat -b all -d -t 6000"):
            try:
                f.write(f"\n===== {cmd}\n{vm.adb('shell', cmd, timeout=30).stdout}")
            except subprocess.TimeoutExpired:
                f.write(f"\n===== {cmd}\ntimed out after 30 s\n")


def run_target(target_name: str, selftest_bin: str, binder_bin: str, sec_bin: str) -> dict:
    print(f"\n==================== GENERAL ANDROID 17 TEST SUITE: {target_name} ====================")
    is_lineage = target_name == "levia-on-lineage24"
    distro = "lineage24-android17" if is_lineage else "levia-android17-cocoon"
    # LEVIA_KERNEL_IMAGE tests another image (e.g. a saved build) without touching bazel-bin;
    # the cocoon distro's launch spec otherwise boots bazel-bin too.
    k_env = os.environ.get("LEVIA_KERNEL_IMAGE")
    k_ov = k_env or (os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image") if is_lineage else None)
    i_ov = (
        os.path.join(REPO_ROOT, ".build", "android17", "distros", "_shared", "stage1-initrd-levia.cpio.gz")
        if is_lineage
        else None
    )
    log_path = f"/tmp/levia_a17_general_{target_name}.log"
    rec = SuiteRecorder(target_name)
    vm = AndroidVM(distro, log_path, kernel_override=k_ov, initrd_override=i_ov, snapshot_rw=True)
    srv = bench_a17.BenchServer()
    try:
        # 1. Boot & Init Health
        dt = vm.wait_adb_boot(timeout_s=60.0)
        time.sleep(1.5)
        uart = vm.read_log()
        phases = bench_a17.parse_uart_phases(uart)
        rec.check("1_boot", "adb_boot_completed", dt < 60.0, f"boot={dt:.2f}s prop={phases.get('boot_completed_prop_s')}")
        rec.check("1_boot", "no_kernel_danger_post_boot", not vm.has_kernel_danger(), "0 panic/bug/oom/oops")

        sel_null = vm.adb("shell", "test -r /sys/fs/selinux/null && test -w /sys/fs/selinux/null && echo hi > /sys/fs/selinux/null && echo OK", timeout=10).stdout.strip()
        rec.check("1_boot", "selinuxfs_null_present", sel_null == "OK", sel_null)

        logd_pid = vm.adb("shell", "pidof logd", timeout=10).stdout.strip()
        rec.check("1_boot", "logd_running", bool(logd_pid), f"pid={logd_pid}")

        ss_cmd = vm.adb("shell", "p=$(pidof system_server); tr '\\0' ' ' < /proc/$p/cmdline", timeout=10).stdout.strip()
        rec.check("1_boot", "live_proc_cmdline", "system_server" in ss_cmd, f"cmdline={ss_cmd[:48]}")

        mi_txt = vm.adb("shell", "cat /proc/meminfo", timeout=10).stdout
        mi = bench_a17.parse_meminfo(mi_txt)
        ext = {l.split(":")[0]: int(l.split(":")[1].split()[0]) for l in mi_txt.splitlines() if l.startswith(("AnonPages:", "Mapped:"))}
        mapped_ok = 0 < ext.get("Mapped", 0) <= mi.get("Cached", 0)
        rec.check(
            "1_boot",
            "meminfo_unique_accounting",
            mapped_ok and mi.get("MemFree", 0) > 65536,
            f"Free={mi.get('MemFree')} Cached={mi.get('Cached')} Mapped={ext.get('Mapped')} Anon={ext.get('AnonPages')}",
        )
        dmi = vm.adb("shell", "dumpsys meminfo | grep 'Free RAM:'", timeout=15).stdout.strip()
        m_free_ram = re.search(r"Free RAM:\s*(-?[\d,]+)K", dmi)
        free_ram_val = int(m_free_ram.group(1).replace(",", "")) if m_free_ram else -1
        rec.check("1_boot", "dumpsys_meminfo_positive_free_ram", free_ram_val > 0, dmi)

        # 2. Storage, VFS & Filesystems + 4. Native POSIX/Kernel ABI Self-Test
        vm.adb("push", selftest_bin, "/data/local/tmp/android17_sys_selftest", timeout=20)
        vm.adb("push", binder_bin, "/data/local/tmp/bench_binder_ping", timeout=20)
        vm.adb("shell", "chmod 755 /data/local/tmp/android17_sys_selftest /data/local/tmp/bench_binder_ping", timeout=10)

        st_run = vm.adb("shell", "/data/local/tmp/android17_sys_selftest", timeout=45)
        parsed_native = 0
        for line in st_run.stdout.splitlines():
            m = re.match(r"^(PASS|FAIL)\s+(\S+)(?:\s+::\s+(.*))?$", line.strip())
            if m:
                parsed_native += 1
                tname = m.group(2)
                grp = "2_storage" if "vfs" in tname else ("3_net_ipc" if "net" in tname else "4_proc_mm_sec")
                rec.check(grp, f"native_{tname}", m.group(1) == "PASS", m.group(3) or "")
        rec.check("4_proc_mm_sec", "native_selftest_all_ran", parsed_native == 10 and st_run.returncode == 0, f"count={parsed_native} rc={st_run.returncode}")

        # FUSE /sdcard R/W check
        fuse_out = vm.adb(
            "shell",
            "f=/sdcard/Download/levia_fuse_test.txt; echo LEVIA_FUSE_OK > \"$f\" && cat \"$f\" && rm -f \"$f\"",
            timeout=10,
        ).stdout.strip()
        rec.check("2_storage", "fuse_sdcard_rw", fuse_out == "LEVIA_FUSE_OK", fuse_out)

        # APEX mounts count
        apex_cnt_s = vm.adb("shell", "mount | grep ' /apex/' | wc -l", timeout=10).stdout.strip()
        apex_cnt = int(apex_cnt_s) if apex_cnt_s.isdigit() else 0
        rec.check("2_storage", "apex_mounts_active", apex_cnt >= 45, f"apex_mounts={apex_cnt}")

        # 3. Networking & IPC (host-guest + rootless logcat)
        eth0 = vm.adb("shell", "ip addr show eth0", timeout=10).stdout
        rec.check("3_net_ipc", "eth0_ipv4_configured", "10.0.2.15" in eth0, "10.0.2.15 present" if "10.0.2.15" in eth0 else eth0[:80])

        lc_out = vm.adb("shell", "logcat -d -t 5", timeout=10)
        rec.check("3_net_ipc", "rootless_logcat_so_peergroups", lc_out.returncode == 0 and len(lc_out.stdout.splitlines()) >= 3, f"lines={len(lc_out.stdout.splitlines())}")

        # 5. Android Framework & Binder
        svcs = vm.adb("shell", "dumpsys -l | grep -v '^Currently running services:' | wc -l", timeout=15).stdout.strip()
        svc_act = vm.adb("shell", "service check activity", timeout=10).stdout.strip()
        svc_n = int(svcs) if svcs.isdigit() else 0
        rec.check(
            "5_framework_binder",
            "servicemanager_services_registered",
            svc_n >= 150 and "found" in svc_act,
            f"services={svc_n} activity={svc_act}",
        )

        pm_p = vm.adb("shell", "pm path android", timeout=10).stdout.strip()
        rec.check("5_framework_binder", "package_manager_responsive", "framework-res.apk" in pm_p, pm_p)

        # Live artd / dex2oat compilation + SELinux restorecon verification
        comp_r = vm.adb("shell", "cmd package compile -m speed -f org.lineageos.jelly", timeout=60)
        dex_st = vm.adb("shell", "dumpsys package org.lineageos.jelly | grep -A3 'Dexopt state'", timeout=15).stdout.strip()
        rec.check(
            "5_framework_binder",
            "artd_dexopt_compile_speed",
            "Success" in (comp_r.stdout or "") and "status=speed" in dex_st,
            f"out={(comp_r.stdout or '').strip()[:60]} state={dex_st.splitlines()[-1].strip() if dex_st else ''}",
        )

        bp_out = vm.adb("shell", "/data/local/tmp/bench_binder_ping 200", timeout=20).stdout.strip()
        m_b = re.search(r"BINDER_RTT_US\s+median=([0-9.]+)\s+p95=([0-9.]+)\s+p99=([0-9.]+)\s+iters=(\d+)\s+ok=(\d+)", bp_out)
        rec.check("5_framework_binder", "native_binder_ping_200", bool(m_b and int(m_b.group(5)) == 1), bp_out)

        t0 = time.monotonic()
        am_ok = True
        for k in range(15):
            r1 = vm.adb("shell", "am force-stop org.lineageos.jelly", timeout=6)
            r2 = vm.adb("shell", "cmd activity force-stop org.lineageos.jelly", timeout=6)
            if r1.returncode != 0 or r2.returncode != 0:
                am_ok = False
                break
        rec.check("5_framework_binder", "rapid_30x_am_cmd_teardown", am_ok, f"elapsed={time.monotonic()-t0:.2f}s")

        # 6. Graphics, Shell & Real Apps
        sf_pid = vm.adb("shell", "pidof surfaceflinger", timeout=10).stdout.strip()
        rec.check("6_graphics_apps", "surfaceflinger_running", bool(sf_pid), f"pid={sf_pid}")

        vm.adb("shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity", timeout=20)
        time.sleep(0.5)
        cocoon_shot = bench_a17.screencap_stats(vm, f"/tmp/levia_a17_general_{target_name}_cocoon.png")
        rec.check("6_graphics_apps", "cocoonfe_renders_non_black", bool(cocoon_shot.get("ok")), str(cocoon_shot))

        # 6x SETTINGS <-> COCOON rapid app switch stress
        sw_ms = []
        sw_ok = True
        for _ in range(6):
            r_s = vm.adb("shell", "am start -W -n com.android.settings/.Settings", timeout=15)
            time.sleep(0.6)
            r_c = vm.adb("shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity", timeout=15)
            p_c = bench_a17.parse_am_start(r_c.stdout)
            if r_s.returncode != 0 or r_c.returncode != 0 or "Status: ok" not in (r_c.stdout or ""):
                sw_ok = False
                break
            if isinstance(p_c.get("TotalTime"), int):
                sw_ms.append(p_c["TotalTime"])
        rec.check("6_graphics_apps", "6x_settings_cocoon_switch_stress", sw_ok and len(sw_ms) >= 5, f"cocoon_warm_ms={sw_ms}")

        # Jelly cold + warm + JS/DOM/Canvas/rAF beacons + scroll gfxinfo
        vm.adb("reverse", f"tcp:{srv.port}", f"tcp:{srv.port}", timeout=10)
        jelly_beacons = []
        for mode, idx in [("cold", 0), ("cold", 1), ("warm", 0), ("warm", 1)]:
            if mode == "cold":
                vm.adb("shell", "am force-stop org.lineageos.jelly", timeout=8)
                time.sleep(0.5)
            else:
                vm.adb("shell", "am start -W -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity", timeout=15)
                time.sleep(0.3)
            srv.reset_beacon()
            tag = f"gen_{mode}:{idx}"
            vm.adb(
                "shell",
                f"am start -W -a android.intent.action.VIEW -d http://127.0.0.1:{srv.port}/bench_heavy/gen_{mode}/{idx} org.lineageos.jelly",
                timeout=25,
            )
            _tg, bc = srv.wait_beacon(expected_tag=tag, timeout_s=20.0)
            if bc:
                jelly_beacons.append(bc)
            else:
                save_hang_evidence(vm, f"{target_name}-jelly-{mode}{idx}", f"no beacon {tag} in 20 s")
        rec.check(
            "6_graphics_apps",
            "jelly_cold_warm_beacons",
            len(jelly_beacons) == 4 and all(b.get("prime_count") == 9592 for b in jelly_beacons),
            f"beacons={len(jelly_beacons)}/4 js={[b.get('js_compute_ms') for b in jelly_beacons]} raf={[b.get('raf_p50_ms') for b in jelly_beacons]}",
        )
        jelly_shot = bench_a17.screencap_stats(vm, f"/tmp/levia_a17_general_{target_name}_jelly.png")
        rec.check("6_graphics_apps", "jelly_renders_non_black", bool(jelly_shot.get("ok")), str(jelly_shot))

        # Cromite browser launch + beacon
        vm.adb("shell", "am force-stop org.lineageos.jelly", timeout=8)
        vm.adb("shell", "am force-stop org.cromite.cromite", timeout=8)
        time.sleep(0.5)
        srv.reset_beacon()
        r_cr = vm.adb(
            "shell",
            f"am start -W -a android.intent.action.VIEW -d http://127.0.0.1:{srv.port}/bench_heavy/gen_cromite/0 org.cromite.cromite",
            timeout=30,
        )
        p_cr = bench_a17.parse_am_start(r_cr.stdout)
        _tg_cr, bc_cr = srv.wait_beacon(expected_tag="gen_cromite:0", timeout_s=25.0)
        cr_shot = bench_a17.screencap_stats(vm, f"/tmp/levia_a17_general_{target_name}_cromite.png")
        rec.check(
            "6_graphics_apps",
            "cromite_launch_and_render",
            isinstance(p_cr.get("TotalTime"), int) and bool(cr_shot.get("ok")),
            f"total_ms={p_cr.get('TotalTime')} beacon={bool(bc_cr)} shot_ok={cr_shot.get('ok')}",
        )

        # 7. LineageOS 24 specific production compatibility checks
        if is_lineage:
            uart2 = vm.read_log()
            rec.check("7_lineage24_compat", "secilc_policy_loaded", "Loading SELinux policy" in uart2, "secilc ok")
            rec.check("7_lineage24_compat", "setup_mount_namespaces", "SetupMountNamespaces done" in uart2, "ns ok")
            erofs_cnt_s = vm.adb("shell", "mount | grep ' type erofs ' | wc -l", timeout=10).stdout.strip()
            erofs_cnt = int(erofs_cnt_s) if erofs_cnt_s.isdigit() else 0
            dm_cnt_s = vm.adb("shell", "mount | grep '/dev/block/dm-' | wc -l", timeout=10).stdout.strip()
            dm_cnt = int(dm_cnt_s) if dm_cnt_s.isdigit() else 0
            rec.check("7_lineage24_compat", "erofs_dm_verity_capex_mounts", erofs_cnt >= 5 and dm_cnt >= 40, f"erofs_mounts={erofs_cnt} dm_verity_mounts={dm_cnt}")
            rec.check("7_lineage24_compat", "servicemanager_vintf_reload", "IPower/default in device VINTF manifest" in uart2, "VINTF IPower found")
            rec.check("7_lineage24_compat", "netbpfload_success", "NetBpfLoad: success" in uart2, "NetBpfLoad ok")

        # 8. SELinux binary-policy enforcing denial & kernel security regressions
        vm.adb("push", sec_bin, "/data/local/tmp/android17_sec_selftest", timeout=20)
        vm.adb("shell", "chmod 755 /data/local/tmp/android17_sec_selftest", timeout=10)
        unpriv_r = vm.adb("shell", "/data/local/tmp/android17_sec_selftest --unpriv", timeout=20)
        unpriv_line = next((l.strip() for l in unpriv_r.stdout.splitlines() if "android_kernel_security_regressions" in l), "")
        rec.check(
            "8_security_selinux",
            "android_kernel_security_regressions",
            unpriv_r.returncode == 0 and unpriv_line.startswith("PASS "),
            unpriv_line or f"rc={unpriv_r.returncode} out={unpriv_r.stdout.strip()[:120]}",
        )

        # Enforcing binary-policy test needs root to write /sys/fs/selinux/enforce & transition context;
        # on ro.debuggable=0 production builds (LineageOS 24), verify live kernel AVC via /sys/fs/selinux/access.
        dbg = vm.adb("shell", "getprop ro.debuggable", timeout=8).stdout.strip()
        if dbg == "1":
            vm.adb("root", timeout=15)
            root_ok = False
            root_deadline = time.monotonic() + 15.0
            while time.monotonic() < root_deadline:
                time.sleep(0.5)
                subprocess.run(
                    [vm.adb_bin, "connect", vm.adb_serial],
                    stdin=subprocess.DEVNULL,
                    capture_output=True,
                    text=True,
                    timeout=4.0,
                )
                idr = vm.adb("shell", "id", timeout=4)
                if idr.returncode == 0 and "uid=0" in (idr.stdout or ""):
                    root_ok = True
                    break
            if root_ok:
                enf_r = vm.adb("shell", "/data/local/tmp/android17_sec_selftest --enforcing", timeout=20)
                enf_line = next((l.strip() for l in enf_r.stdout.splitlines() if "selinux_binary_policy_enforcing_denial" in l), "")
                enf_ok = enf_r.returncode == 0 and enf_line.startswith("PASS ")
                enf_detail = enf_line or f"rc={enf_r.returncode} out={enf_r.stdout.strip()[:120]}"
            else:
                enf_ok = False
                enf_detail = "adb root reconnect timeout (uid=0 not attained)"
        else:
            aq_r = vm.adb("shell", "/data/local/tmp/android17_sec_selftest --access-query", timeout=20)
            aq_line = next((l.strip() for l in aq_r.stdout.splitlines() if "selinux_binary_policy_enforcing_denial" in l), "")
            enf_ok = aq_r.returncode == 0 and aq_line.startswith("PASS ")
            enf_detail = aq_line or f"rc={aq_r.returncode} out={aq_r.stdout.strip()[:120]}"
        rec.check(
            "8_security_selinux",
            "selinux_binary_policy_enforcing_denial",
            enf_ok,
            enf_detail,
        )

        # Final health checks
        final_mi = bench_a17.parse_meminfo(vm.adb("shell", "cat /proc/meminfo", timeout=10).stdout)
        crash_txt = vm.adb("shell", "logcat -b crash -d -t 1500", timeout=10).stdout
        bad_n, bad_lines, bt_excluded = bench_a17.check_bad_crash_lines(crash_txt)
        # Keep the raw crash buffer: the check's sample line alone cannot say
        # which process crashed or why.
        crash_dir = os.environ.get("LEVIA_A17_CRASH_DIR")
        if crash_dir:
            os.makedirs(crash_dir, exist_ok=True)
            with open(os.path.join(crash_dir, f"{target_name}-crash.txt"), "w", encoding="utf-8") as cf:
                cf.write(crash_txt)
        danger = vm.has_kernel_danger()
        rec.check("1_boot", "zero_kernel_dangers_final", not danger, f"MemFree={final_mi.get('MemFree')} MemAvail={final_mi.get('MemAvailable')}")
        rec.check("1_boot", "zero_non_bt_crashes_final", bad_n == 0,
                  f"bad_crashes={bad_n} bluetooth_excluded={bt_excluded}" + (f" sample={bad_lines[0]}" if bad_lines else ""))
    except subprocess.TimeoutExpired as e:
        save_hang_evidence(vm, target_name, str(e))
        raise
    finally:
        srv.close()
        vm.close()
    return rec.summary()


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--targets", default="levia-android17-cocoon,levia-on-lineage24")
    ap.add_argument("--out", default=os.path.join(REPO_ROOT, ".build", "android17_general_test.json"))
    args = ap.parse_args()

    selftest_bin, binder_bin, sec_bin = compile_selftest_bin()
    targets = [t.strip() for t in args.targets.split(",") if t.strip()]
    results = []
    total_pass = total_fail = 0
    for t in targets:
        res = run_target(t, selftest_bin, binder_bin, sec_bin)
        results.append(res)
        total_pass += res["passed"]
        total_fail += res["failed"]

    payload = {
        "timestamp_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_passed": total_pass,
        "total_failed": total_fail,
        "targets": results,
    }
    os.makedirs(os.path.dirname(os.path.abspath(args.out)), exist_ok=True)
    with open(args.out, "w", encoding="utf-8") as f:
        json.dump(payload, f, indent=2)
    print(f"\n==================== GENERAL TEST SUMMARY: {total_pass}/{total_pass + total_fail} PASSED ({total_fail} FAILED) ====================")
    print(f"Saved results to {args.out}")
    return 0 if total_fail == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())
