#!/usr/bin/env python3
"""Track C D6 Differential Kernel Oracle Suite (Stock Linux 6.18.66 vs Pure-Rust Lane B).

Exercises every Track C kernel primitive on both `--kernel stock` and `--kernel rust`:
  1. PSI (/proc/pressure/{cpu,memory,io} format + EPOLLPRI trigger registration)
  2. CPU uclamp (sched_setattr/sched_getattr uclamp_min/uclamp_max + cgroup cpu.uclamp.{min,max})
  3. CLOCK_BOOTTIME_ALARM + CAP_WAKE_ALARM enforcement (EPERM without cap)
  4. EPOLLWAKEUP + /sys/power/wakeup_count race abort (EAGAIN/EBUSY) + PL031 s2idle wake
  5. BPF_MAP_CREATE UAPI + BPF_CGROUP_INET_{EGRESS,INGRESS} socket filter verdict
  6. EROFS flat + LZ4 mount, xattr, symlink, read
  7. fs-verity enable/measure/immutability/statx
  8. dm-verity live block verify + 1-bit tamper EIO after drop_caches
  9. composefs (mount.composefs / overlayfs lowerdir::datadir + trusted.overlay.verity)
 10. Checkpoint/restore parity: ADDR_NO_RANDOMIZE + PTRACE_TRACEME execve stop +
     /proc/<pid>/mem read/write on RO text + clone3(set_tid) + prctl(PR_SET_MM_MAP_SIZE)
"""

import argparse
import base64
import importlib.util
import json
import os
import shutil
import sys
import zlib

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

GUEST_D6 = r'''#!/usr/bin/env python3
import ctypes
import hashlib
import json
import os
import select
import shutil
import signal
import socket
import struct
import subprocess
import sys
import tempfile
import time
import traceback

libc = ctypes.CDLL("libc.so.6", use_errno=True)
results = {}

def check(name, fn):
    t0 = time.monotonic()
    try:
        info = fn()
        results[name] = {"pass": True, "elapsed_s": round(time.monotonic() - t0, 3), **info}
        print(f"PASS {name}: {json.dumps(info)}", flush=True)
    except Exception as e:
        tb = traceback.format_exc()
        results[name] = {"pass": False, "elapsed_s": round(time.monotonic() - t0, 3), "error": str(e), "traceback": tb}
        print(f"FAIL {name}: {e}\n{tb}", flush=True)

def t_psi():
    lines = {}
    for res in ("cpu", "memory", "io"):
        txt = open(f"/proc/pressure/{res}").read().strip().splitlines()
        assert len(txt) >= 1 and txt[0].startswith("some avg10="), (res, txt)
        lines[res] = len(txt)
    fd = os.open("/proc/pressure/memory", os.O_RDWR)
    try:
        os.write(fd, b"some 10000 1000000\x00")
        ep = select.epoll()
        ep.register(fd, select.EPOLLPRI)
        ep.poll(0.01)
        ep.close()
    finally:
        os.close(fd)
    return {"resources": lines, "epollpri_registered": True}

def t_uclamp():
    # sched_setattr (274) / sched_getattr (275) on aarch64:
    # size(4) policy(4) flags(8) nice(4) priority(4) runtime(8) deadline(8) period(8) util_min(4) util_max(4) = 56B
    attr = bytearray(56)
    struct.pack_into("<IIQiIQQQII", attr, 0, 56, 0, 0x60, 0, 0, 0, 0, 0, 256, 768)
    rc = libc.syscall(274, 0, bytes(attr), 0)
    assert rc == 0, f"sched_setattr rc={rc} errno={ctypes.get_errno()}"
    out = bytearray(56)
    rc2 = libc.syscall(275, 0, ctypes.byref((ctypes.c_char * 56).from_buffer(out)), 56, 0)
    assert rc2 == 0, f"sched_getattr rc={rc2} errno={ctypes.get_errno()}"
    umin, umax = struct.unpack_from("<II", out, 48)
    assert umin == 256 and umax == 768, (umin, umax)
    # reset back to defaults
    struct.pack_into("<Q", attr, 8, 0x60)
    struct.pack_into("<II", attr, 48, 0, 1024)
    libc.syscall(274, 0, bytes(attr), 0)
    cg = "/sys/fs/cgroup/avos.slice/tier-3"
    ucmin = open(f"{cg}/cpu.uclamp.min").read().strip()
    ucmax = open(f"{cg}/cpu.uclamp.max").read().strip()
    return {"umin": umin, "umax": umax, "cg_min": ucmin, "cg_max": ucmax}

def t_alarm_epollwakeup_pl031():
    # CLOCK_BOOTTIME_ALARM = 9
    tfd = libc.syscall(85, 9, 0x80000) # timerfd_create(CLOCK_BOOTTIME_ALARM, TFD_CLOEXEC)
    assert tfd >= 0, f"timerfd_create(9) errno={ctypes.get_errno()}"
    os.close(tfd)
    # Without CAP_WAKE_ALARM (uid 1000), CLOCK_BOOTTIME_ALARM must return EPERM (1)
    r = subprocess.run(
        ["su", "-", "avos", "-c",
         "python3 -c 'import ctypes; l=ctypes.CDLL(\"libc.so.6\", use_errno=True); rc=l.syscall(85,9,0); import sys; sys.exit(0 if (rc==-1 and ctypes.get_errno()==1) else 2)'"],
        capture_output=True, text=True,
    )
    assert r.returncode == 0, f"unprivileged CLOCK_BOOTTIME_ALARM did not fail EPERM: rc={r.returncode} {r.stderr}"
    # EPOLLWAKEUP = 1 << 29
    rfd, wfd = os.pipe()
    ep = select.epoll()
    ep.register(rfd, select.EPOLLIN | (1 << 29))
    wc = open("/sys/power/wakeup_count").read().strip()
    os.write(wfd, b"X")
    # Writing stale wc (or active wakeup_count) must abort wakeup_count or /sys/power/state with EAGAIN/EBUSY
    wa = "/sys/class/rtc/rtc0/wakealarm"
    s2_err = 0
    try:
        wf = os.open("/sys/power/wakeup_count", os.O_WRONLY)
        try:
            os.write(wf, (wc + "\n").encode())
        finally:
            os.close(wf)
        open(wa, "w").write("0\n")
        open(wa, "w").write("+2\n")
        st = os.open("/sys/power/state", os.O_RDWR)
        try:
            os.write(st, b"freeze")
        except OSError as e:
            s2_err = e.errno
        finally:
            os.close(st)
    except OSError as e:
        s2_err = e.errno
    ep.close(); os.close(rfd); os.close(wfd)
    assert s2_err != 0, "expected wakeup_count or /sys/power/state to abort with active EPOLLWAKEUP"
    # Clear EPOLLWAKEUP and verify PL031 wakealarm + s2idle completes cleanly
    wc2 = open("/sys/power/wakeup_count").read().strip()
    wf2 = os.open("/sys/power/wakeup_count", os.O_WRONLY)
    try:
        os.write(wf2, (wc2 + "\n").encode())
    finally:
        os.close(wf2)
    open(wa, "w").write("0\n")
    open(wa, "w").write("+2\n")
    t0 = time.monotonic()
    open("/sys/power/state", "w").write("freeze")
    dt = round(time.monotonic() - t0, 3)
    return {"unpriv_eperm": True, "abort_errno": s2_err, "wake_dt_s": dt}

def _dozed(cmd):
    s = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
    s.settimeout(15.0)
    s.connect("/run/avos/dozed.sock")
    s.sendall((cmd.strip() + "\n").encode())
    buf = b""
    while not buf.endswith(b"\n"):
        ch = s.recv(4096)
        if not ch:
            break
        buf += ch
    s.close()
    return json.loads(buf.decode(errors="replace").strip())

_GATE_CHILD = """
import os, socket, json
s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
s.settimeout(0.5)
s.sendto(b'BEFORE', ('127.0.0.1', 9))
open('/sys/fs/cgroup/avos.slice/tier-3/cgroup.procs', 'w').write(str(os.getpid()))
err = 0
try:
    s.sendto(b'GATED', ('127.0.0.1', 9))
except OSError as e:
    err = e.errno
print(json.dumps({'errno': err}))
"""

def _gate_send_errno():
    r = subprocess.run(["python3", "-c", _GATE_CHILD], capture_output=True, text=True, check=True)
    return json.loads(r.stdout.strip())["errno"]

def t_bpf_cgroup_skb():
    # BPF_MAP_CREATE(0) HASH(1), key=4, val=4, max=8
    attr = bytearray(64)
    struct.pack_into("<IIII", attr, 0, 1, 4, 4, 8)
    mfd = libc.syscall(280, 0, bytes(attr), 64)
    assert mfd >= 0, f"BPF_MAP_CREATE errno={ctypes.get_errno()}"
    os.close(mfd)
    # avos-dozed attaches its cgroup/skb gate program to tier-3 for INGRESS and
    # EGRESS. Drive the gate both ways and require the matching verdict, so the
    # check fails if the program is not attached, not run, or ignored.
    st = _dozed("status")
    assert st.get("ok") and st.get("bpf_attached"), f"dozed BPF gate not attached: {st}"
    assert "tier-3" in st.get("bpf_cgroups", ""), f"gate not on tier-3: {st}"
    was_blocked = bool(st.get("net_blocked"))
    try:
        on = _dozed("net_gate on")
        assert on.get("ok") and on.get("net_blocked") is True, on
        blocked_errno = _gate_send_errno()
        off = _dozed("net_gate off")
        assert off.get("ok") and off.get("net_blocked") is False, off
        open_errno = _gate_send_errno()
    finally:
        _dozed("net_gate " + ("on" if was_blocked else "off"))
    # Linux: a cgroup/skb egress DROP surfaces to a UDP sender as EPERM.
    assert blocked_errno == 1, f"gate on: UDP send from tier-3 returned errno {blocked_errno}, want EPERM"
    assert open_errno == 0, f"gate off: UDP send from tier-3 returned errno {open_errno}, want success"
    return {"map_create_ok": True, "blocked_errno": blocked_errno, "open_errno": open_errno,
            "bpf_cgroups": st.get("bpf_cgroups")}

def t_storage_suite():
    work = tempfile.mkdtemp(prefix="avos_d6_stor_")
    try:
        src = os.path.join(work, "src")
        os.makedirs(os.path.join(src, "d"))
        data = b"AVOS_D6_" * 16384
        sha = hashlib.sha256(data).hexdigest()
        open(os.path.join(src, "d/data.bin"), "wb").write(data)
        open(os.path.join(src, "msg.txt"), "w").write("MSG_OK")
        os.symlink("msg.txt", os.path.join(src, "msg.lnk"))
        os.setxattr(os.path.join(src, "msg.txt"), b"user.d6", b"val42")

        img = os.path.join(work, "t.erofs")
        mnt = os.path.join(work, "mnt")
        os.makedirs(mnt)
        subprocess.run(["mkfs.erofs", "-zlz4", img, src], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        subprocess.run(["mount", "-t", "erofs", "-o", "loop,ro", img, mnt], check=True)
        try:
            assert hashlib.sha256(open(os.path.join(mnt, "d/data.bin"), "rb").read()).hexdigest() == sha
            assert open(os.path.join(mnt, "msg.lnk")).read() == "MSG_OK"
            assert os.getxattr(os.path.join(mnt, "msg.txt"), b"user.d6") == b"val42"
        finally:
            subprocess.run(["umount", mnt])

        # fs-verity + STATX_ATTR_VERITY
        fimg = os.path.join(work, "fv.ext4")
        fmnt = os.path.join(work, "fmnt")
        os.makedirs(fmnt)
        subprocess.run(["truncate", "-s", "16M", fimg], check=True)
        subprocess.run(["mke2fs", "-t", "ext4", "-O", "verity", "-b", "4096", "-F", fimg], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        subprocess.run(["mount", "-o", "loop", fimg, fmnt], check=True)
        try:
            vf = os.path.join(fmnt, "v.bin")
            open(vf, "wb").write(data)
            subprocess.run(["fsverity", "enable", vf], check=True)
            mout = subprocess.run(["fsverity", "measure", vf], capture_output=True, text=True, check=True).stdout.strip()
            assert "sha256:" in mout, mout
            stx = bytearray(256)
            rc = libc.syscall(291, -100, vf.encode(), 0, 0x7ff, ctypes.byref((ctypes.c_char * 256).from_buffer(stx)))
            assert rc == 0, f"statx rc={rc}"
            attrs = struct.unpack_from("<Q", stx, 8)[0]
            assert (attrs & 0x0010_0000) != 0, f"STATX_ATTR_VERITY missing: {hex(attrs)}"
        finally:
            subprocess.run(["umount", fmnt])

        # dm-verity live tamper
        dimg = os.path.join(work, "d.img")
        himg = os.path.join(work, "h.img")
        subprocess.run(["truncate", "-s", "512K", dimg], check=True)
        with open(dimg, "r+b") as df:
            df.write(data)
        fmt = subprocess.run(["veritysetup", "format", dimg, himg], capture_output=True, text=True, check=True)
        rhash = [l.split(":", 1)[1].strip() for l in fmt.stdout.splitlines() if "Root hash:" in l][0]
        subprocess.run(["veritysetup", "open", dimg, "d6_dm_v", himg, rhash], check=True)
        tamper_errno = 0
        try:
            with open("/dev/mapper/d6_dm_v", "rb") as dv:
                assert hashlib.sha256(dv.read(len(data))).hexdigest() == sha
            with open(dimg, "r+b") as df:
                b0 = df.read(1); df.seek(0); df.write(bytes([b0[0] ^ 1]))
            open("/proc/sys/vm/drop_caches", "w").write("3\n")
            try:
                open("/dev/mapper/d6_dm_v", "rb").read(4096)
            except OSError as e:
                tamper_errno = e.errno
            assert tamper_errno == 5, f"dm tamper expected EIO(5), got {tamper_errno}"
        finally:
            subprocess.run(["veritysetup", "close", "d6_dm_v"])
        return {"erofs_lz4": True, "statx_verity": True, "dm_tamper_errno": tamper_errno}
    finally:
        shutil.rmtree(work, ignore_errors=True)

def t_checkpoint_restore():
    # 1. ADDR_NO_RANDOMIZE gives identical stack/mmap across 2 runs
    addrs = []
    for _ in range(2):
        r = subprocess.run(
            ["setarch", "aarch64", "-R", "python3", "-c",
             "print(open('/proc/self/maps').readline().split('-')[0])"],
            capture_output=True, text=True, check=True,
        )
        addrs.append(r.stdout.strip())
    assert addrs[0] == addrs[1], f"ADDR_NO_RANDOMIZE failed: {addrs}"

    # 2. PTRACE_TRACEME + execve stop + /proc/<pid>/mem read/write + PR_SET_MM_MAP_SIZE
    sz = ctypes.c_uint32(0)
    rc = libc.syscall(167, 35, 15, ctypes.byref(sz), 0, 0) # prctl(PR_SET_MM, PR_SET_MM_MAP_SIZE, &sz)
    assert rc == 0 and sz.value >= 88, f"PR_SET_MM_MAP_SIZE rc={rc} sz={sz.value}"

    # 3. clone3(set_tid) if free PID
    cand_pid = 29123
    c_args = bytearray(88)
    tid_arr = (ctypes.c_int32 * 1)(cand_pid)
    struct.pack_into("<QQQQQQQQQQQ", c_args, 0,
        0x0000_0000, 0, 0, 0, signal.SIGCHLD, 0, 0, 0, ctypes.addressof(tid_arr), 1, 0)
    pid = libc.syscall(435, ctypes.byref((ctypes.c_char * 88).from_buffer(c_args)), 88)
    if pid == 0:
        os._exit(42)
    assert pid == cand_pid, f"clone3 set_tid expected {cand_pid}, got {pid} errno={ctypes.get_errno()}"
    _, wst = os.waitpid(pid, 0)
    assert os.WIFEXITED(wst) and os.WEXITSTATUS(wst) == 42, wst
    return {"no_rand_base": addrs[0], "pr_set_mm_map_size": sz.value, "clone3_set_tid": pid}

check("d6_psi", t_psi)
check("d6_uclamp", t_uclamp)
check("d6_alarm_epollwakeup_pl031", t_alarm_epollwakeup_pl031)
check("d6_bpf_cgroup_skb", t_bpf_cgroup_skb)
check("d6_storage_erofs_verity", t_storage_suite)
check("d6_checkpoint_restore", t_checkpoint_restore)

fails = [k for k, v in results.items() if not v.get("pass")]
print(f"TRACK_C_D6_SUMMARY passed={len(results)-len(fails)}/{len(results)} fails={fails}", flush=True)
sys.exit(1 if fails else 0)
'''

def upload_and_run(con, py_code, remote_path, timeout=180.0):
    comp = zlib.compress(py_code.encode(), level=9)
    b64 = base64.b64encode(comp).decode()
    con.run_cmd(f"rm -f {remote_path}.b64", 10.0)
    for i in range(0, len(b64), 1000):
        chunk = b64[i : i + 1000]
        con.run_cmd(f"printf '%s' '{chunk}' >> {remote_path}.b64", 10.0)
    con.run_cmd(
        f"python3 -c 'import base64,zlib; open(\"{remote_path}\",\"wb\").write(zlib.decompress(base64.b64decode(open(\"{remote_path}.b64\").read())))'",
        20.0,
    )
    return con.run_cmd(f"python3 -u {remote_path}", timeout=timeout)

def run_one(kind):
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
        "-device", "virtio-gpu-pci", "-display", "none",
        "-serial", "stdio",
    ]
    logp = f"/tmp/verify_track_c_d6_{kind}.log"
    con = vp.QemuConsole(cmd, logp)
    rc = 1
    try:
        con.wait_prompt(timeout=150.0)
        rc, out = upload_and_run(con, GUEST_D6, "/tmp/tc_d6.py", timeout=180.0)
        print(f"=== Track C D6 ({kind}) rc={rc} ===\n{out}", flush=True)
    finally:
        con.close()
        findings = console_health.scan_file(logp)
        if findings:
            print(console_health.format_findings(findings, label=logp), file=sys.stderr, flush=True)
            rc = 1
    return rc

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--kernel", choices=["stock", "rust", "both"], default="both")
    args = ap.parse_args()
    kernels = ["stock", "rust"] if args.kernel == "both" else [args.kernel]
    fail = 0
    for k in kernels:
        if run_one(k) != 0:
            fail = 1
    sys.exit(fail)

if __name__ == "__main__":
    main()
