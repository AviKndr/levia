#!/usr/bin/env python3
"""Track B Validation & Track C D6 Oracle Suite.

Runs against stock arm64 Linux 6.18.66 (`--kernel stock`) or pure-Rust Lane B
(`--kernel rust`), validating:
  - B1: avos-lifecycled (5-tier cgroups, standby buckets, Tier-2 leases, 0-wakeup freeze)
  - B2: avos-dozed (Light/Deep Doze, eBPF cgroup/skb net gate, maint windows, UnifiedPush,
                    CLOCK_BOOTTIME_ALARM, EPOLLWAKEUP, wakeup_count + s2idle suspend/resume)
  - B3: avos-memd (PSI monitor, process_madvise MADV_PAGEOUT -> zram, non-destructive checkpoint/restore + CRIU)
  - B4: Upstream EROFS + fs-verity + dm-verity + composefs oracle capture
  - B1-GUI (--graphics): Niri + Wayland foot freeze survival + eager clipboard snatch
"""

import argparse
import base64
import importlib.util
import json
import os
import shutil
import subprocess
import sys
import time

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_DEFAULT_VM_DIR = os.path.join(REPO, ".build", "vm")
_LEGACY_VM_DIR = "/Users/avikndr/avos/build/distro-nix"
OUT_DIR = os.environ.get(
    "LEVIA_OUT_DIR",
    _DEFAULT_VM_DIR if (os.path.isdir(_DEFAULT_VM_DIR) or not os.path.isdir(_LEGACY_VM_DIR)) else _LEGACY_VM_DIR,
)
_STOCK_73 = os.path.join(OUT_DIR, "stock-linux-7.3-arm64.Image")
STOCK_KERNEL = _STOCK_73 if os.path.isfile(_STOCK_73) else os.path.join(OUT_DIR, "stock-linux-6.18-arm64.Image")
# LEVIA_KERNEL_IMAGE tests another image (e.g. a saved build) without touching bazel-bin.
RUST_KERNEL = os.environ.get("LEVIA_KERNEL_IMAGE") or os.path.join(REPO, "bazel-bin/levia_kernel/image/Image")
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from vm_images import nixos_test_image  # noqa: E402
DISK_IMG = nixos_test_image(OUT_DIR, "desktop")

spec = importlib.util.spec_from_file_location(
    "vp", os.path.join(REPO, "levia_os/verify-phase.py")
)
vp = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vp)

sys.path.insert(0, os.path.join(REPO, "tools"))
import console_health  # noqa: E402


GUEST_HEADLESS_TEST = r'''#!/usr/bin/env python3
import ctypes
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time

results = {}

def req_sock(path, cmd):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(15.0)
    s.connect(path)
    s.sendall((cmd.strip() + "\n").encode())
    buf = b""
    while not buf.endswith(b"\n"):
        ch = s.recv(4096)
        if not ch:
            break
        buf += ch
    s.close()
    line = buf.decode(errors="replace").strip()
    try:
        return json.loads(line)
    except Exception:
        return {"ok": False, "raw": line}

def read_f(p):
    return open(p, "r").read().strip()

def check(name, fn):
    t0 = time.monotonic()
    try:
        info = fn()
        results[name] = {"pass": True, "elapsed_s": round(time.monotonic() - t0, 3), **info}
        print(f"PASS {name}: {json.dumps(info)}", flush=True)
    except Exception as e:
        results[name] = {"pass": False, "elapsed_s": round(time.monotonic() - t0, 3), "error": str(e)}
        print(f"FAIL {name}: {e}", flush=True)

# 0. Systemd services check
def test_services():
    for unit in ("avos-lifecycled", "avos-dozed", "avos-memd"):
        r = subprocess.run(["systemctl", "is-active", unit], capture_output=True, text=True)
        assert r.stdout.strip() == "active", f"{unit} not active: {r.stdout} {r.stderr}"
    lc = req_sock("/run/avos/lifecycled.sock", "status")
    dz = req_sock("/run/avos/dozed.sock", "status")
    mm = req_sock("/run/avos/memd.sock", "status")
    assert lc.get("ok") and dz.get("ok") and mm.get("ok"), (lc, dz, mm)
    return {"lc": True, "dozed_bpf": dz.get("bpf_attached"), "zram_ready": mm.get("zram_ready"), "psi_supported": mm.get("psi_supported")}

# 1. B1: 5 tiers, Standby Bucket decay, Tier-2 lease protection, 0-wakeup freeze
def test_b1_tiers_buckets():
    cnt_file = "/tmp/b1_cnt.txt"
    if os.path.exists(cnt_file):
        os.unlink(cnt_file)
    w1 = subprocess.Popen([
        "python3", "-c",
        "import os, time\ni=0\nwhile True:\n i+=1\n open('/tmp/b1_cnt.tmp','w').write(str(i))\n os.replace('/tmp/b1_cnt.tmp','/tmp/b1_cnt.txt')\n time.sleep(0.02)\n"
    ])
    w2 = subprocess.Popen(["python3", "-c", "import time\nwhile True: time.sleep(0.2)\n"])
    try:
        time.sleep(0.15)
        r = req_sock("/run/avos/lifecycled.sock", f"register app_bg {w1.pid} 1")
        assert r["ok"], r
        scope_t1 = r["scope"]
        assert os.path.exists(f"{scope_t1}/cgroup.procs")

        r2 = req_sock("/run/avos/lifecycled.sock", f"register ssh_sim {w2.pid} 2")
        assert r2["ok"], r2
        rl = req_sock("/run/avos/lifecycled.sock", "acquire_lease ssh_sim ssh")
        assert rl["ok"], rl

        # Fast bucket decay test
        req_sock("/run/avos/lifecycled.sock", "set_bucket_thresholds 100 200 300 400")
        req_sock("/run/avos/lifecycled.sock", "demote app_bg 3")
        time.sleep(0.55)
        req_sock("/run/avos/lifecycled.sock", "tick_decay")
        st = req_sock("/run/avos/lifecycled.sock", "status")
        app_bg = [a for a in st["apps"] if a["name"] == "app_bg"][0]
        assert app_bg["bucket"] == "restricted", f"expected restricted bucket, got {app_bg}"
        slack = int(read_f(f"/proc/{w1.pid}/timerslack_ns"))
        assert slack >= 200_000_000, f"timerslack={slack}"
        scope_t3 = "/sys/fs/cgroup/avos.slice/tier-3/app-app_bg"
        cpu_wt = read_f(f"{scope_t3}/cpu.weight") if os.path.exists(f"{scope_t3}/cpu.weight") else "N/A"
        uclamp_max = read_f(f"{scope_t3}/cpu.uclamp.max") if os.path.exists(f"{scope_t3}/cpu.uclamp.max") else "N/A"

        # Tier-2 lease protects ssh_sim from freeze
        fr_lease = req_sock("/run/avos/lifecycled.sock", "freeze ssh_sim")
        assert not fr_lease["ok"], f"leased app should refuse freeze: {fr_lease}"

        # Freeze app_bg -> verify 0 activity while frozen for 1.5s
        fr = req_sock("/run/avos/lifecycled.sock", "freeze app_bg")
        assert fr["ok"] and fr["frozen"], fr
        c0 = int(read_f(cnt_file))
        time.sleep(1.5)
        c1 = int(read_f(cnt_file))
        assert c1 == c0, f"frozen worker ticked: {c0} -> {c1}"
        assert "frozen 1" in read_f("/sys/fs/cgroup/avos.slice/tier-4/app-app_bg/cgroup.events")

        # Focus thaws back to Tier-1 & resumes
        t_thaw0 = time.monotonic()
        th = req_sock("/run/avos/lifecycled.sock", "focus app_bg")
        assert th["ok"], th
        deadline = time.monotonic() + 2.0
        c2 = c1
        while time.monotonic() < deadline:
            c2 = int(read_f(cnt_file))
            if c2 > c1:
                break
            time.sleep(0.01)
        thaw_ms = round((time.monotonic() - t_thaw0) * 1000.0, 2)
        assert c2 > c1, f"app did not resume after focus thaw: c1={c1} c2={c2}"
        return {
            "bucket": app_bg["bucket"],
            "timerslack_ns": slack,
            "cpu_weight": cpu_wt,
            "uclamp_max": uclamp_max,
            "frozen_delta": c1 - c0,
            "resume_thaw_ms": thaw_ms,
        }
    finally:
        req_sock("/run/avos/lifecycled.sock", "unregister app_bg")
        req_sock("/run/avos/lifecycled.sock", "unregister ssh_sim")
        w1.kill(); w2.kill()
        w1.wait(); w2.wait()

# 2. B2a: Light Doze eBPF cgroup/skb gate + Maint Window + UnifiedPush wake
def test_b2_light_doze_netgate():
    dz = req_sock("/run/avos/dozed.sock", "status")
    assert dz.get("bpf_attached"), f"BPF cgroup gate not attached: {dz}"

    # Start UDP echo server on 127.0.0.1 in Tier-0
    srv = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    srv.bind(("127.0.0.1", 0))
    port = srv.getsockname()[1]
    srv.settimeout(0.2)
    stop_srv = False
    rx_log = []
    import threading
    def srv_loop():
        while not stop_srv:
            try:
                data, addr = srv.recvfrom(1024)
                rx_log.append(data.decode(errors="replace"))
                srv.sendto(b"ACK:" + data, addr)
            except socket.timeout:
                pass
    th = threading.Thread(target=srv_loop, daemon=True)
    th.start()

    # Probe helper: bind/join target cgroup and try N UDP roundtrips
    def probe_udp(cg_dir, tag, count=5):
        code = f"""
import os, socket, sys
open({cg_dir + '/cgroup.procs'!r}, 'w').write(str(os.getpid()) + '\\n')
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
s.settimeout(0.15)
ok = 0
for i in range({count}):
    try:
        s.sendto(f'{tag}-{{i}}'.encode(), ('127.0.0.1', {port}))
        d, _ = s.recvfrom(256)
        if d.startswith(b'ACK:'):
            ok += 1
    except Exception:
        pass
print(ok)
"""
        os.makedirs(cg_dir, exist_ok=True)
        r = subprocess.run(["python3", "-c", code], capture_output=True, text=True, check=True)
        return int(r.stdout.strip())

    try:
        # Clean gate off first
        req_sock("/run/avos/dozed.sock", "exit_doze")
        pre_t3 = probe_udp("/sys/fs/cgroup/avos.slice/tier-3/netprobe-t3", "pre3")
        pre_t2 = probe_udp("/sys/fs/cgroup/avos.slice/tier-2/netprobe-t2", "pre2")
        assert pre_t3 == 5 and pre_t2 == 5, (pre_t3, pre_t2)

        # Turn eBPF net_gate ON
        g_on = req_sock("/run/avos/dozed.sock", "net_gate on")
        assert g_on["ok"] and g_on["net_blocked"], g_on
        blk_t3 = probe_udp("/sys/fs/cgroup/avos.slice/tier-3/netprobe-t3", "blk3")
        blk_t2 = probe_udp("/sys/fs/cgroup/avos.slice/tier-2/netprobe-t2", "blk2")
        assert blk_t3 == 0, f"expected Tier-3 packets dropped under eBPF gate, got {blk_t3}/5"
        assert blk_t2 == 5, f"expected Tier-2 packets unaffected, got {blk_t2}/5"

        # Maintenance window temporarily opens & re-closes gate
        def open_win():
            return req_sock("/run/avos/dozed.sock", "maint_window 600")
        mw_res = {}
        def run_mw():
            mw_res["r"] = open_win()
        t_mw = threading.Thread(target=run_mw)
        t_mw.start()
        time.sleep(0.15)
        during_t3 = probe_udp("/sys/fs/cgroup/avos.slice/tier-3/netprobe-t3", "mw3", 3)
        t_mw.join()
        after_t3 = probe_udp("/sys/fs/cgroup/avos.slice/tier-3/netprobe-t3", "post3", 3)
        assert during_t3 == 3, f"expected maint window allow, got {during_t3}/3"
        assert after_t3 == 0, f"expected re-blocked after maint window, got {after_t3}/3"

        # UnifiedPush wakes frozen Tier-4 app via /run/avos/push.sock -> Tier-2 -> unblocked
        bg = subprocess.Popen(["python3", "-c", "import time\nwhile True: time.sleep(0.2)\n"])
        try:
            req_sock("/run/avos/lifecycled.sock", f"register push_app {bg.pid} 3")
            req_sock("/run/avos/dozed.sock", "enter_light")
            st1 = req_sock("/run/avos/lifecycled.sock", "status")
            pa1 = [a for a in st1["apps"] if a["name"] == "push_app"][0]
            assert pa1["frozen"] and pa1["tier"] == 4, pa1

            t_p0 = time.monotonic()
            pr = req_sock("/run/avos/push.sock", "push_app new_msg")
            push_ms = round((time.monotonic() - t_p0) * 1000.0, 2)
            assert pr["ok"], pr
            st2 = req_sock("/run/avos/lifecycled.sock", "status")
            pa2 = [a for a in st2["apps"] if a["name"] == "push_app"][0]
            assert not pa2["frozen"] and pa2["tier"] == 2, pa2
        finally:
            req_sock("/run/avos/lifecycled.sock", "unregister push_app")
            bg.kill(); bg.wait()
            req_sock("/run/avos/dozed.sock", "exit_doze")

        return {
            "pre_t3": pre_t3, "pre_t2": pre_t2,
            "blocked_t3": blk_t3, "allowed_t2": blk_t2,
            "maint_during_t3": during_t3, "maint_after_t3": after_t3,
            "push_wake_ms": push_ms,
        }
    finally:
        stop_srv = True
        srv.close()

# 3. B2b: Deep Doze SystemSuspend (CLOCK_BOOTTIME_ALARM CAP_WAKE_ALARM + EPOLLWAKEUP + s2idle)
def test_b2_deep_doze_suspend():
    # Unprivileged CLOCK_BOOTTIME_ALARM must return EPERM
    unpriv = subprocess.run([
        "su", "-s", "/bin/sh", "avos", "-c",
        "python3 -c 'import ctypes; l=ctypes.CDLL(\"libc.so.6\", use_errno=True); fd=l.timerfd_create(9, 0); print(fd, ctypes.get_errno())'"
    ], capture_output=True, text=True, check=True)
    fd_s, err_s = unpriv.stdout.strip().split()
    assert int(fd_s) == -1 and int(err_s) == 1, f"expected (-1, EPERM=1), got {unpriv.stdout}"

    # Privileged timerfd(CLOCK_BOOTTIME_ALARM) + epoll(EPOLLWAKEUP) in avos-dozed
    arm = req_sock("/run/avos/dozed.sock", "arm_boottime_alarm 150")
    assert arm["ok"] and arm["fired"] >= 1, arm

    # Suspend lease aborts suspend
    req_sock("/run/avos/dozed.sock", "acquire_suspend_lease test_audio")
    ab1 = req_sock("/run/avos/dozed.sock", "suspend_once 2000 freeze")
    req_sock("/run/avos/dozed.sock", "release_suspend_lease test_audio")
    assert not ab1["ok"], f"suspend should abort while lease held: {ab1}"

    # Unread EPOLLWAKEUP pipe aborts suspend until drained
    req_sock("/run/avos/dozed.sock", "trigger_wake_event")
    ab2 = req_sock("/run/avos/dozed.sock", "suspend_once 2000 freeze")
    req_sock("/run/avos/dozed.sock", "clear_wake_event")
    assert not ab2["ok"], f"suspend should abort with unread EPOLLWAKEUP fd: {ab2}"

    # Real SystemSuspend -> s2idle -> wake via PL031 RTC alarm
    req_sock("/run/avos/dozed.sock", "enter_deep")
    susp = req_sock("/run/avos/dozed.sock", "suspend_once 2000 freeze")
    req_sock("/run/avos/dozed.sock", "exit_doze")
    assert susp["ok"], f"s2idle suspend failed: {susp}"
    assert susp["elapsed_ms"] >= 900, f"s2idle returned too early: {susp}"
    return {
        "unpriv_boottime_alarm_errno": int(err_s),
        "alarm_epoll_ms": arm["elapsed_ms"],
        "s2idle_elapsed_ms": susp["elapsed_ms"],
        "wc_before": susp["wc_before"],
        "wc_after": susp["wc_after"],
    }

# 4. B3a: PSI + process_madvise(MADV_PAGEOUT) -> zram + <50ms focus thaw
def test_b3_psi_pageout_zram():
    psi0 = open("/proc/pressure/memory").read().strip()
    assert "some " in psi0 and "full " in psi0, psi0

    # Target process dirtying 32 MiB anonymous buffer with deterministic hash
    ready_file = "/tmp/zram_ready"
    verify_file = "/tmp/zram_verify"
    for p in (ready_file, verify_file):
        if os.path.exists(p):
            os.unlink(p)
    tgt = subprocess.Popen([
        "python3", "-c",
        """import hashlib, os, signal, time
buf = bytearray(32 * 1024 * 1024)
for off in range(0, len(buf), 4096):
    buf[off] = (off >> 12) & 0xff
    buf[off+1] = 0xA5
expected = hashlib.sha256(buf).hexdigest()
open('/tmp/zram_ready.tmp', 'w').write(expected)
os.replace('/tmp/zram_ready.tmp', '/tmp/zram_ready')
while not os.path.exists('/tmp/zram_verify_go'):
    time.sleep(0.01)
got = hashlib.sha256(buf).hexdigest()
open('/tmp/zram_verify.tmp', 'w').write('OK:' + got if got == expected else 'BAD:' + got)
os.replace('/tmp/zram_verify.tmp', '/tmp/zram_verify')
"""
    ])
    try:
        go_flag = "/tmp/zram_verify_go"
        if os.path.exists(go_flag):
            os.unlink(go_flag)
        deadline = time.monotonic() + 10.0
        while not os.path.exists(ready_file) and time.monotonic() < deadline:
            time.sleep(0.02)
        assert os.path.exists(ready_file), "zram test target didn't allocate in time"
        time.sleep(0.1)

        req_sock("/run/avos/lifecycled.sock", f"register mem_app {tgt.pid} 1")
        req_sock("/run/avos/lifecycled.sock", "freeze mem_app")
        po = req_sock("/run/avos/memd.sock", f"pageout {tgt.pid}")
        assert po["ok"], po
        assert po["rss_after_kb"] < po["rss_before_kb"] - 16384, po
        assert po["swap_after_kb"] >= 16384, po

        # Measure focus thaw + 32 MiB zram refault verify
        t0 = time.monotonic()
        open(go_flag, "w").write("1")
        th = req_sock("/run/avos/lifecycled.sock", "focus mem_app")
        assert th["ok"], th
        deadline = time.monotonic() + 10.0
        while not os.path.exists(verify_file) and time.monotonic() < deadline:
            time.sleep(0.005)
        thaw_verify_ms = round((time.monotonic() - t0) * 1000.0, 2)
        vres = read_f(verify_file)
        assert vres.startswith("OK:"), vres
        return {
            "rss_before_kb": po["rss_before_kb"],
            "rss_after_kb": po["rss_after_kb"],
            "swap_after_kb": po["swap_after_kb"],
            "thaw_and_verify_32m_ms": thaw_verify_ms,
        }
    finally:
        req_sock("/run/avos/lifecycled.sock", "unregister mem_app")
        if os.path.exists("/tmp/zram_verify_go"):
            os.unlink("/tmp/zram_verify_go")
        tgt.kill(); tgt.wait()

# 5. B3b: Non-destructive Snapshot / Resume (Native ptrace/VMA engine + upstream CRIU smoke)
def test_b3_snapshot_resume():
    # Spawn stateful non-ASLR process (so dynamic loader + heap + stack restore 1:1 reliably on native)
    # Wait: test BOTH native (with setarch -R) AND upstream CRIU (with full ASLR) on stock Linux!
    log_file = "/tmp/snap_ticks.log"
    if os.path.exists(log_file):
        os.unlink(log_file)
    script = """import hashlib, os, sys, time
f = open('/tmp/snap_ticks.log', 'a', buffering=1)
buf = bytearray(2 * 1024 * 1024)
for i in range(0, len(buf), 4096):
    buf[i] = (i // 4096) & 0xff
secret = hashlib.sha256(buf).hexdigest()[:16]
tick = 0
while tick < 80:
    tick += 1
    f.write(f'tick={tick} secret={secret} pid={os.getpid()}\\n')
    time.sleep(0.05)
"""
    # Part A: Native avos-memd checkpoint/restore
    p = subprocess.Popen(["setarch", "aarch64", "-R", "python3", "-c", script])
    try:
        time.sleep(0.28)
        ck = req_sock("/run/avos/memd.sock", f"checkpoint snap_py {p.pid}")
        assert ck["ok"] and ck["rss_reclaimed_kb"] > 0, ck
        # Reap zombie from our Popen parent and confirm /proc/{p.pid} is completely gone
        p.wait(timeout=3.0)
        assert not os.path.exists(f"/proc/{p.pid}"), f"original pid {p.pid} still alive after checkpoint"
        lines_before = open(log_file).read().splitlines()
        last_before = lines_before[-1]

        rs = req_sock("/run/avos/memd.sock", "restore snap_py")
        assert rs["ok"], rs
        restored_pid = rs["pid"]
        time.sleep(0.25)
        lines_after = open(log_file).read().splitlines()
        os.kill(restored_pid, 9)
        assert len(lines_after) > len(lines_before), f"restored process didn't advance: {lines_before} -> {lines_after}"
        # Check same secret preserved cleanly!
        assert lines_after[-1].split()[1] == last_before.split()[1], (last_before, lines_after)
        native_ms = rs["restore_ms"]
    finally:
        try: p.kill(); p.wait()
        except Exception: pass

    # Part B: Upstream CRIU dump/restore oracle (on stock Linux)
    criu_log = "/tmp/criu_ticks.log"
    if os.path.exists(criu_log):
        os.unlink(criu_log)
    c_script = """import os, time
f = open('/tmp/criu_ticks.log', 'a', buffering=1)
for i in range(1, 200):
    f.write(f'criu={i} pid={os.getpid()}\\n')
    time.sleep(0.05)
"""
    criu_ok = False
    criu_ms = -1
    criu_err = None
    assert shutil.which("criu"), "criu is not installed in the test image (desktop.nix ships it); the CRIU half of B3 cannot run"
    cp = subprocess.Popen(["setsid", "python3", "-c", c_script], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    time.sleep(0.25)
    c_ck = req_sock("/run/avos/memd.sock", f"checkpoint_criu criu_py {cp.pid}")
    if c_ck.get("ok"):
        cp.wait()
        n0 = len(open(criu_log).read().splitlines())
        c_rs = req_sock("/run/avos/memd.sock", "restore_criu criu_py")
        if c_rs.get("ok"):
            criu_ms = c_rs["restore_ms"]
            time.sleep(0.25)
            n1 = len(open(criu_log).read().splitlines())
            criu_ok = n1 > n0
            if not criu_ok:
                criu_err = f"restored CRIU process did not advance ({n0} -> {n1} lines)"
        else:
            criu_err = f"restore_criu: {c_rs}"
        try:
            subprocess.run(["pkill", "-f", "criu_ticks.log"], stderr=subprocess.DEVNULL)
        except Exception:
            pass
    else:
        cp.kill(); cp.wait()
        criu_ms = c_ck.get("err", "failed")
        criu_err = f"checkpoint_criu: {c_ck}"

    # The CRIU dump/restore half is part of the B3 gate: a failed or skipped
    # CRIU round trip fails the check instead of being reported as criu_ok=false.
    assert criu_ok, criu_err or "CRIU round trip failed"
    return {
        "native_reclaimed_kb": ck["rss_reclaimed_kb"],
        "native_restore_ms": native_ms,
        "native_lines_before": len(lines_before),
        "native_lines_after": len(lines_after),
        "criu_ok": criu_ok,
        "criu_restore_ms": criu_ms,
    }

_MEMD_UNPRIV = """
import json, socket
out = {}
try:
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(10.0)
    s.connect("/run/avos/memd.sock")
    s.sendall(b"status\\n")
    buf = b""
    while not buf.endswith(b"\\n"):
        ch = s.recv(4096)
        if not ch:
            break
        buf += ch
    out["reply"] = buf.decode(errors="replace").strip()
except OSError as e:
    out["errno"] = e.errno
print(json.dumps(out))
"""

def test_b0_memd_access():
    # A0/A1 memd hardening: a non-root client gets nothing from the control
    # socket, and snapshot ids that could escape SNAP_DIR are rejected.
    r = subprocess.run(["su", "-", "avos", "-c", "python3 -"], input=_MEMD_UNPRIV,
                       capture_output=True, text=True, timeout=30)
    assert r.returncode == 0, f"unpriv client failed to run: rc={r.returncode} {r.stderr}"
    un = json.loads(r.stdout.strip().splitlines()[-1])
    refused = un.get("errno") in (1, 13) or "permission denied" in un.get("reply", "")
    assert refused, f"non-root client was served by memd: {un}"
    rejected = {}
    for cmd in ("restore ../../etc/shadow", "restore a/b", "restore " + "x" * 65,
                "checkpoint ../escape 1", "restore_criu ../x", "checkpoint_criu ..%2f 1"):
        resp = req_sock("/run/avos/memd.sock", cmd)
        assert not resp.get("ok") and "snapshot id" in resp.get("err", ""), f"{cmd!r} not rejected: {resp}"
        rejected[cmd.split()[0] + ":" + cmd.split()[1][:12]] = resp.get("err")
    return {"unpriv": un, "rejected": rejected}

# 6. B4: Upstream EROFS + fs-verity + dm-verity + composefs Oracle
def test_b4_erofs_verity_composefs_oracle():
    work = tempfile.mkdtemp(prefix="avos_oracle_")
    src = os.path.join(work, "src")
    os.makedirs(os.path.join(src, "dir/sub"))
    payload = os.urandom(256 * 1024)
    p_sha = hashlib.sha256(payload).hexdigest()
    open(os.path.join(src, "dir/sub/blob.bin"), "wb").write(payload)
    open(os.path.join(src, "hello.txt"), "w").write("AVOS_EROFS_ORACLE\n")
    os.symlink("hello.txt", os.path.join(src, "hello.lnk"))
    os.setxattr(os.path.join(src, "hello.txt"), b"user.avos", b"verified-v1")

    # EROFS flat + LZ4
    erofs_flat = os.path.join(work, "flat.erofs")
    erofs_lz4 = os.path.join(work, "lz4.erofs")
    subprocess.run(["mkfs.erofs", erofs_flat, src], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    subprocess.run(["mkfs.erofs", "-zlz4", erofs_lz4, src], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    mnt_flat = os.path.join(work, "mnt_flat")
    mnt_lz4 = os.path.join(work, "mnt_lz4")
    os.makedirs(mnt_flat); os.makedirs(mnt_lz4)
    subprocess.run(["mount", "-t", "erofs", "-o", "loop,ro", erofs_flat, mnt_flat], check=True)
    subprocess.run(["mount", "-t", "erofs", "-o", "loop,ro", erofs_lz4, mnt_lz4], check=True)
    try:
        for m in (mnt_flat, mnt_lz4):
            assert hashlib.sha256(open(os.path.join(m, "dir/sub/blob.bin"), "rb").read()).hexdigest() == p_sha
            assert open(os.path.join(m, "hello.lnk")).read().strip() == "AVOS_EROFS_ORACLE"
            assert os.getxattr(os.path.join(m, "hello.txt"), b"user.avos") == b"verified-v1"
    finally:
        subprocess.run(["umount", mnt_flat])
        subprocess.run(["umount", mnt_lz4])

    # fs-verity (note: root ext4 created with default NixOS features; test if verity feature enabled, else create temp ext4 -O verity!)
    fv_img = os.path.join(work, "fv.ext4")
    fv_mnt = os.path.join(work, "fv_mnt")
    os.makedirs(fv_mnt)
    subprocess.run(["truncate", "-s", "32M", fv_img], check=True)
    subprocess.run(["mke2fs", "-t", "ext4", "-O", "verity", "-b", "4096", "-F", fv_img], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    subprocess.run(["mount", "-o", "loop", fv_img, fv_mnt], check=True)
    fv_digest = ""
    fv_wr_errno = 0
    try:
        fv_file = os.path.join(fv_mnt, "vfile.bin")
        open(fv_file, "wb").write(payload)
        subprocess.run(["fsverity", "enable", fv_file], check=True)
        mout = subprocess.run(["fsverity", "measure", fv_file], capture_output=True, text=True, check=True)
        fv_digest = mout.stdout.strip()
        assert hashlib.sha256(open(fv_file, "rb").read()).hexdigest() == p_sha
        try:
            open(fv_file, "r+b")
        except OSError as e:
            fv_wr_errno = e.errno
        assert fv_wr_errno != 0, "expected O_RDWR on fs-verity file to fail"
    finally:
        subprocess.run(["umount", fv_mnt])

    # dm-verity tamper -> EIO
    dm_data = os.path.join(work, "dm_data.img")
    dm_hash = os.path.join(work, "dm_hash.img")
    subprocess.run(["truncate", "-s", "1M", dm_data], check=True)
    with open(dm_data, "r+b") as df:
        df.write(payload)
    fmt = subprocess.run(["veritysetup", "format", dm_data, dm_hash], capture_output=True, text=True, check=True)
    root_hash = ""
    for line in fmt.stdout.splitlines():
        if "Root hash:" in line:
            root_hash = line.split(":", 1)[1].strip()
    assert len(root_hash) == 64, fmt.stdout
    subprocess.run(["veritysetup", "open", dm_data, "avos_dm_test", dm_hash, root_hash], check=True)
    dm_tamper_errno = 0
    try:
        with open("/dev/mapper/avos_dm_test", "rb") as dv:
            assert hashlib.sha256(dv.read(len(payload))).hexdigest() == p_sha
        # Flip 1 byte in underlying data image at block 0 and drop caches
        with open(dm_data, "r+b") as df:
            b0 = df.read(1)
            df.seek(0)
            df.write(bytes([b0[0] ^ 0x01]))
        open("/proc/sys/vm/drop_caches", "w").write("3\n")
        try:
            with open("/dev/mapper/avos_dm_test", "rb") as dv:
                dv.read(4096)
        except OSError as e:
            dm_tamper_errno = e.errno
        assert dm_tamper_errno == 5, f"expected EIO(5) on dm-verity tamper, got {dm_tamper_errno}"
    finally:
        subprocess.run(["veritysetup", "close", "avos_dm_test"])

    # composefs oracle
    cfs_dir = os.path.join(work, "cfs_objs")
    cfs_img = os.path.join(work, "cfs.img")
    cfs_mnt = os.path.join(work, "cfs_mnt")
    os.makedirs(cfs_dir); os.makedirs(cfs_mnt)
    subprocess.run(["mkcomposefs", "--digest-store=" + cfs_dir, src, cfs_img], check=True)
    # Stock Linux composefs mounts via erofs + overlay lowerdir=/mnt_meta::/cfs_objs or mount.composefs
    mc = subprocess.run(["mount.composefs", "-o", f"basedir={cfs_dir}", cfs_img, cfs_mnt], capture_output=True, text=True)
    composefs_ok = False
    if mc.returncode == 0:
        try:
            assert hashlib.sha256(open(os.path.join(cfs_mnt, "dir/sub/blob.bin"), "rb").read()).hexdigest() == p_sha
            composefs_ok = True
        finally:
            subprocess.run(["umount", cfs_mnt])

    shutil.rmtree(work, ignore_errors=True)
    return {
        "erofs_flat_lz4_ok": True,
        "fsverity_digest": fv_digest,
        "fsverity_write_errno": fv_wr_errno,
        "dm_verity_root_hash": root_hash,
        "dm_verity_tamper_errno": dm_tamper_errno,
        "composefs_mount_ok": composefs_ok,
    }

check("services", test_services)
check("b0_memd_access", test_b0_memd_access)
check("b1_tiers_buckets", test_b1_tiers_buckets)
check("b2_light_doze_netgate", test_b2_light_doze_netgate)
check("b2_deep_doze_suspend", test_b2_deep_doze_suspend)
check("b3_psi_pageout_zram", test_b3_psi_pageout_zram)
check("b3_snapshot_resume", test_b3_snapshot_resume)
check("b4_erofs_verity_composefs_oracle", test_b4_erofs_verity_composefs_oracle)

open("/tmp/track_b_results.json", "w").write(json.dumps(results, indent=2))
fails = [k for k, v in results.items() if not v.get("pass")]
print(f"TRACK_B_SUMMARY passed={len(results)-len(fails)}/{len(results)} fails={fails}", flush=True)
sys.exit(1 if fails else 0)
'''


GUEST_GUI_TEST = r'''#!/usr/bin/env python3
import json, os, socket, subprocess, sys, time

def req_sock(path, cmd):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(15.0)
    s.connect(path)
    s.sendall((cmd.strip() + "\n").encode())
    buf = b""
    while not buf.endswith(b"\n"):
        ch = s.recv(4096)
        if not ch: break
        buf += ch
    s.close()
    return json.loads(buf.decode().strip())

# Start Niri session cleanly as avos user
subprocess.run(["systemctl", "stop", "greetd.service"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
time.sleep(1.0)
subprocess.run([
    "systemd-run", "--unit=avos-desktop-session", "--property=User=avos",
    "--property=PAMName=login", "--property=TTYPath=/dev/tty1",
    "--property=StandardInput=tty", "--property=StandardOutput=journal",
    "--property=StandardError=journal", "--setenv=XDG_SESSION_TYPE=wayland",
    "--setenv=XDG_CURRENT_DESKTOP=niri", "/run/current-system/sw/bin/niri-session"
], check=True)

niri_sock = ""
wdisp = ""
for _ in range(40):
    try:
        files = os.listdir("/run/user/1000")
        ns = [f for f in files if f.startswith("niri.") and f.endswith(".sock")]
        ws = [f for f in files if f.startswith("wayland-") and not f.endswith(".lock")]
        if ns and ws:
            niri_sock = "/run/user/1000/" + ns[0]
            wdisp = ws[0]
            break
    except FileNotFoundError:
        pass
    time.sleep(0.5)

assert niri_sock and wdisp, f"Niri didn't come up: sock={niri_sock} wd={wdisp}"
time.sleep(2.0)

env_prefix = f"export XDG_RUNTIME_DIR=/run/user/1000 WAYLAND_DISPLAY={wdisp} NIRI_SOCKET={niri_sock}; "
# Launch foot and set Wayland clipboard from user session
p = subprocess.Popen([
    "su", "-", "avos", "-c",
    env_prefix + "wl-copy AVOS_CLIP_OK; exec foot sh -c 'while true; do sleep 1; done'"
])
time.sleep(2.5)
# Find actual foot PID
ps = subprocess.run(["pgrep", "-u", "avos", "-x", "foot"], capture_output=True, text=True, check=True)
foot_pid = int(ps.stdout.strip().splitlines()[0])

wins0 = subprocess.run(["su", "-", "avos", "-c", env_prefix + "niri msg windows"], capture_output=True, text=True).stdout
assert "foot" in wins0.lower() or len(wins0.strip()) > 0, f"no niri window for foot: {wins0}"

# Register foot & freeze (triggers eager clipboard snatch!)
r = req_sock("/run/avos/lifecycled.sock", f"register foot_app {foot_pid} 1 /run/user/1000 {wdisp}")
assert r["ok"], r
fr = req_sock("/run/avos/lifecycled.sock", "freeze foot_app")
assert fr["ok"] and fr["frozen"], fr

# Paste clipboard WHILE foot/avos user might own clipboard -> Tier-0 snatch serves immediately!
t0 = time.monotonic()
cp = subprocess.run(["su", "-", "avos", "-c", env_prefix + "timeout 3 wl-paste --no-newline"], capture_output=True, text=True)
paste_ms = round((time.monotonic() - t0) * 1000.0, 2)
assert cp.returncode == 0 and cp.stdout.strip() == "AVOS_CLIP_OK", (cp.returncode, cp.stdout, cp.stderr)

# Hold frozen 15s and confirm Niri never disconnects frozen client (no EPIPE!)
time.sleep(15.0)
st = req_sock("/run/avos/lifecycled.sock", "status")
fa = [a for a in st["apps"] if a["name"] == "foot_app"][0]
assert fa["cgroup_events_frozen"], fa
wins1 = subprocess.run(["su", "-", "avos", "-c", env_prefix + "niri msg windows"], capture_output=True, text=True).stdout
assert wins1.strip() != "", f"Niri lost frozen client window! before={wins0!r} after={wins1!r}"

# Focus thaw
t1 = time.monotonic()
th = req_sock("/run/avos/lifecycled.sock", "focus foot_app")
thaw_ms = round((time.monotonic() - t1) * 1000.0, 2)
assert th["ok"], th
time.sleep(0.3)
ps2 = subprocess.run(["pgrep", "-u", "avos", "-x", "foot"], capture_output=True, text=True)
assert ps2.returncode == 0, "foot died after thaw!"

req_sock("/run/avos/lifecycled.sock", "unregister foot_app")
p.terminate()
print(json.dumps({"pass": True, "foot_pid": foot_pid, "clip_paste_ms": paste_ms, "snatches": st["clipboard_snatches"], "thaw_ms": thaw_ms}), flush=True)
'''


import zlib

def upload_and_run(con, py_code, remote_path, timeout=180.0):
    comp = zlib.compress(py_code.encode(), level=9)
    b64 = base64.b64encode(comp).decode()
    con.run_cmd(f"rm -f {remote_path}.b64 {remote_path}", 15.0)
    for i in range(0, len(b64), 450):
        chunk = b64[i : i + 450]
        con.run_cmd(f"printf '%s' '{chunk}' >> {remote_path}.b64", 20.0)
    con.run_cmd(
        f"python3 -c 'import base64,zlib; open(\"{remote_path}\",\"wb\").write(zlib.decompress(base64.b64decode(open(\"{remote_path}.b64\").read())))'",
        20.0,
    )
    return con.run_cmd(f"python3 -u {remote_path}", timeout=timeout)


def run_one(kind, graphics):
    kpath = STOCK_KERNEL if kind == "stock" else RUST_KERNEL
    qemu = vp.QEMU_DEFAULT if os.path.exists(vp.QEMU_DEFAULT) else shutil.which("qemu-system-aarch64")
    cmd = [
        qemu, "-L", "/opt/homebrew/share/qemu",
        "-M", "virt,accel=hvf", "-cpu", "host", "-smp", "4", "-m", "2048",
        "-kernel", kpath,
        "-append", "root=/dev/vda rw rootwait init=/nix/var/nix/profiles/system/init console=ttyAMA0 earlycon=pl011,0x9000000 loglevel=4",
        "-drive", f"file={DISK_IMG},format=raw,if=none,id=d0,snapshot=on",
        "-device", "virtio-blk-pci,drive=d0",
        "-netdev", "user,id=n0", "-device", "virtio-net-pci,netdev=n0",
        "-device", "virtio-rng-pci", "-device", "virtio-keyboard-pci", "-device", "virtio-tablet-pci",
        "-serial", "stdio",
    ]
    if graphics:
        probe = subprocess.run([qemu, "-audiodev", "help"], capture_output=True, text=True)
        audiodev = "coreaudio,id=snd0" if "coreaudio" in probe.stdout else "none,id=snd0"
        cmd += [
            "-device", "virtio-gpu-gl-pci,xres=1920,yres=1200",
            "-display", "cocoa,gl=es,immersive=off",
            "-audiodev", audiodev, "-device", "virtio-sound-pci,audiodev=snd0",
        ]
    else:
        cmd += ["-device", "virtio-gpu-pci", "-display", "none"]

    logp = f"/tmp/verify_track_b_{kind}_{'gui' if graphics else 'headless'}.log"
    con = vp.QemuConsole(cmd, logp)
    rc = 1
    try:
        con.wait_prompt(timeout=150.0)
        if graphics:
            rc, out = upload_and_run(con, GUEST_GUI_TEST, "/tmp/tb_gui.py", timeout=180.0)
        else:
            rc, out = upload_and_run(con, GUEST_HEADLESS_TEST, "/tmp/tb_headless.py", timeout=180.0)
        print(f"=== Track B ({kind}, graphics={graphics}) rc={rc} ===\n{out}", flush=True)
    finally:
        con.close()
        findings = console_health.scan_file(logp)
        if findings:
            print(console_health.format_findings(findings, label=logp), file=sys.stderr, flush=True)
            rc = 1
    return rc


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernel", choices=["stock", "rust", "both"], default="stock")
    ap.add_argument("--mode", choices=["headless", "graphics", "all"], default="all")
    args = ap.parse_args()

    kernels = ["stock", "rust"] if args.kernel == "both" else [args.kernel]
    modes = [False, True] if args.mode == "all" else ([True] if args.mode == "graphics" else [False])
    fail = 0
    for k in kernels:
        for g in modes:
            if run_one(k, g) != 0:
                fail = 1
    sys.exit(fail)


if __name__ == "__main__":
    main()
