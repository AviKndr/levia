#!/usr/bin/env python3
"""Parallel zero-copy -snapshot QEMU LTP runner (functional correctness suites).

Runs multiple isolated QEMU -snapshot VMs concurrently (default --jobs 2, up to 3
on a 16 GiB / 10-core Apple Silicon host) using a lightweight /lt-par.sh initramfs
that mirrors avos/vm/init.sh's exact LTP environment, module loading, networking,
cgroup2/devpts/mqueue/securityfs mounts, and AVOS_LTP_RESULT output format —
without touching frozen avos/vm/{init,run,run-uefi}.sh or copying multi-GB disks.

Guardrail: timing/perf/high-RAM/TCG suites (sched, cpuhotplug, tracing) default to
--jobs 1 unless --force-parallel is explicitly passed.

Examples:
  # Run a batch of runtest files on both C and Lane B in parallel (2-3 VMs)
  tools/ltp-parallel.sh \\
      --c-image .../c_Image --rust-image .../laneb_Image --sha 01f892a810f1 \\
      --runtests dio,fcntl-locktests,fs_bind,fs_perms_simple,hugetlb,capability,pty \\
      --out-dir /Users/avikndr/avos/vm/baselines/01f892a810f1/batch4b --jobs 3

  # Run a single runtest sharded into N chunks (e.g., mm or fs or syscalls)
  tools/ltp-parallel.sh \\
      --c-image .../c_Image --rust-image .../laneb_Image --sha 01f892a810f1 \\
      --runtest-sharded fs --shards 3 --out-dir /tmp/fs-par --jobs 3

  # Run all 1,518 syscalls sharded across 3 concurrent VMs (~8-10 min instead of 40 min)
  tools/ltp-parallel.sh \\
      --c-image .../c_Image --rust-image .../laneb_Image --sha 01f892a810f1 \\
      --syscalls --shards 3 --out-dir /tmp/sys-par --jobs 3
"""
import argparse
import concurrent.futures
import gzip
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

KTREE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_DIR = os.environ.get("VM_DIR") or os.environ.get("LEVIA_OUT_DIR") or os.path.join(KTREE, ".build", "vm")
VERIFY_PY = os.path.join(KTREE, "tools", "verify-baseline-log.py")
sys.path.insert(0, os.path.join(KTREE, "tools"))
from console_health import format_findings, scan_file  # noqa: E402

# Suites sensitive to CPU contention, timing jitter, network-ns concurrency, or TCG/OOM pressure.
SERIAL_ONLY_SUITES = {"sched", "cpuhotplug", "tracing", "net.features", "net.ipv6", "kernel_misc"}
SERIAL_ONLY_PREFIXES = ("containers:netns_",)

# Known slow syscall tests pinned to distinct shards so they execute in parallel.
SLOW_TESTS = [
    "setsockopt11",
    "setsockopt06",
    "bind06",
    "fork13",
    "pty06",
    "clock_nanosleep01",
    "clock_nanosleep02",
    "nanosleep01",
    "poll02",
    "select04",
    "epoll_wait02",
    "futex_wait05",
    "timer_settime01",
    "alarm05",
    "signal06",
    "splice02",
]

LT_PAR_SH = r"""#!/bin/sh
export PATH=/bin:/sbin:/usr/bin:/usr/sbin
/bin/busybox --install -s /bin 2>/dev/null

mkdir -p /proc /sys /dev /tmp /run /mnt/ltp /mnt/scratch
mount -t proc proc /proc 2>/dev/null
mount -t sysfs sysfs /sys 2>/dev/null
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mount -t tmpfs tmpfs /tmp 2>/dev/null
mkdir -p /dev/shm && mount -t tmpfs -o mode=1777 tmpfs /dev/shm 2>/dev/null
mkdir -p /dev/pts && mount -t devpts devpts /dev/pts 2>/dev/null
mkdir -p /dev/mqueue && mount -t mqueue mqueue /dev/mqueue 2>/dev/null
mount -t securityfs securityfs /sys/kernel/security 2>/dev/null
mkdir -p /sys/fs/cgroup && mount -t cgroup2 cgroup2 /sys/fs/cgroup 2>/dev/null
mount -t tracefs tracefs /sys/kernel/tracing 2>/dev/null || true

# Load in-tree modules in dependency order (mirrors init.sh so C oracle matches 32/32).
if [ -d /lib/modules/intree ] && [ -r /lib/modules/intree/load-order ]; then
  N=$(ls /lib/modules/intree/*.ko 2>/dev/null | wc -l | tr -d ' ')
  LOADED=0
  while read -r b; do
    ko="/lib/modules/intree/$b"
    [ -e "$ko" ] || continue
    insmod "$ko" 2>/dev/null && LOADED=$((LOADED+1))
  done < /lib/modules/intree/load-order
  echo "[PASS] in-tree modules loaded: $LOADED of $N"
fi

mount -t ext4 -o ro /dev/vdb /mnt/ltp 2>/dev/null || { echo "FAIL: mount /dev/vdb"; poweroff -f; }
mount -t ext4 /dev/vdc /mnt/scratch 2>/dev/null || { echo "FAIL: mount /dev/vdc"; poweroff -f; }
chmod 1777 /mnt/scratch 2>/dev/null

hostname avos-test 2>/dev/null
ip link set lo up 2>/dev/null
ip addr add 127.0.0.1/8 dev lo 2>/dev/null
ip link set eth0 up 2>/dev/null
ip addr add 10.0.2.15/24 dev eth0 2>/dev/null
ip route add default via 10.0.2.2 2>/dev/null

export TMPDIR=/mnt/scratch
export LTP_IPC_PATH=/mnt/scratch/ltp_ipc
export LTP_VIRT_OVERRIDE=kvm
export LTPROOT=/mnt/ltp/opt/ltp
export LD_LIBRARY_PATH="/mnt/ltp/lib:/lib"

# Run tests inside a child shell so OOM tests (e.g. overcommit_memory01) never kill PID 1.
sh /lt-worker.sh
rc=$?
# Reset overcommit_memory via builtin redirection before poweroff (overcommit_memory02 leaves it at 2).
echo 0 > /proc/sys/vm/overcommit_memory 2>/dev/null || true
echo "AVOS_WORKER_RC=$rc"
cd /
umount /mnt/scratch 2>/dev/null
umount /mnt/ltp 2>/dev/null
exec poweroff -f
"""

LT_WORKER_SH = r"""#!/bin/sh
LTP_CANNOT_RUN="test_ioctl ioctl02 ulimit01"
LTP_RT_CANNOT_RUN="rwtest01 rwtest02 rwtest03 rwtest04 rwtest05 iogen01 fs_racer"
LTP_RT_CANNOT_RUN="$LTP_RT_CANNOT_RUN traceroute01 traceroute601 tracepath01 tracepath601"
TO="${AVOS_TO:-300}"
MODE="${AVOS_MODE:-runtest}"
SHARD_IDX="${AVOS_SHARD_IDX:-0}"
SHARD_TOT="${AVOS_SHARD_TOT:-1}"

LP=0; LF=0; LC=0
mkdir -p "$TMPDIR/ltp-run" && cd "$TMPDIR/ltp-run"

if [ "$MODE" = "runtest" ]; then
  export PATH="/sbin:/usr/sbin:/bin:/usr/bin:/mnt/ltp/opt/ltp/testcases/bin"
  KMOD=/lib/modules/$(uname -r)
  if [ -r /lib/modules/intree/modules.dep ]; then
    mkdir -p "$KMOD" && ln -sfn /lib/modules/intree "$KMOD/intree"
    cp /lib/modules/intree/modules.dep /lib/modules/intree/modules.builtin "$KMOD/"
  fi
  RTL=/tmp/ltp-runtest.list
  : > "$RTL"
  for rt in $(echo "$AVOS_RT" | tr ',' ' '); do
    f=${rt%%:*}; pre=
    case $rt in *:*) pre=${rt#*:} ;; esac
    if [ -r "$LTPROOT/runtest/$f" ]; then
      awk -v rt="$rt" -v pre="$pre" '!/^[ \t]*#/ && NF && (pre == "" || index($1, pre) == 1) {print rt, $0}' \
        "$LTPROOT/runtest/$f" >> "$RTL"
    else
      echo "AVOS_LTP_MISSING_RUNTEST: $f"
    fi
  done
  IDX=0
  while read -r rt tag cmd; do
    if [ "$SHARD_TOT" -gt 1 ]; then
      MOD=$((IDX % SHARD_TOT))
      IDX=$((IDX + 1))
      [ "$MOD" -ne "$SHARD_IDX" ] && continue
    fi
    k=$(echo "$rt" | tr -c 'A-Za-z0-9_\n' '_')
    case " $LTP_RT_CANNOT_RUN " in
      *" $tag "*) LC=$((LC+1)); eval "RTC_$k=\$((\${RTC_$k:-0}+1))"
                  echo "AVOS_LTP_CONF: $tag |excluded: cannot run here, see init.sh"
                  echo "AVOS_LTP_RESULT: $rt $tag conf rc=- t=0"
                  continue ;;
    esac
    mkdir -p "$TMPDIR/ltp-run" && cd "$TMPDIR/ltp-run"
    rm -f "$TMPDIR/ltp-timedout"
    o="$TMPDIR/ltp-out"
    t0=$(date +%s)
    setsid sh -c "$cmd" > "$o" 2>&1 < /dev/null &
    pid=$!
    ( trap 'kill $s 2>/dev/null; exit 0' TERM
      sleep "$TO" & s=$!; wait $s
      : > "$TMPDIR/ltp-timedout"; kill -TERM -$pid
      sleep 2; kill -KILL -$pid ) < /dev/null > /dev/null 2>&1 &
    wd=$!
    wait $pid; rc=$?
    kill $wd 2>/dev/null; wait $wd 2>/dev/null
    kill -KILL -$pid 2>/dev/null
    t1=$(date +%s)
    case $rc in
      0)  LP=$((LP+1)); eval "RTP_$k=\$((\${RTP_$k:-0}+1))"; v=pass ;;
      32) LC=$((LC+1)); eval "RTC_$k=\$((\${RTC_$k:-0}+1))"; v=conf
          echo "AVOS_LTP_CONF: $tag |$(grep -m1 'TCONF' "$o" | sed 's/^.*TCONF[: ]*//' | cut -c1-110)" ;;
      *)  LF=$((LF+1)); eval "RTF_$k=\$((\${RTF_$k:-0}+1))"; v=fail
          echo "AVOS_LTP_FAIL: $tag rc=$rc"
          why=$(grep -E 'TFAIL|TBROK|TCONF' "$o" | head -2 | tr '\n' ' ' | cut -c1-160)
          [ -n "$why" ] || why=$(tail -2 "$o" | tr '\n' ' ' | cut -c1-160)
          echo "AVOS_LTP_WHY: $tag |$why" ;;
    esac
    [ -e "$TMPDIR/ltp-timedout" ] && echo "AVOS_LTP_TIMEOUT: $tag killed at ${TO}s"
    echo "AVOS_LTP_RESULT: $rt $tag $v rc=$rc t=$((t1-t0))"
  done < "$RTL"
  for rt in $(echo "$AVOS_RT" | tr ',' ' '); do
    k=$(echo "$rt" | tr -c 'A-Za-z0-9_\n' '_')
    eval "p=\${RTP_$k:-0} f=\${RTF_$k:-0} c=\${RTC_$k:-0}"
    echo "AVOS_LTP_RUNTEST: $rt total=$((p+f+c)) pass=$p fail=$f conf=$c"
  done
  echo "AVOS_LTP: total=$((LP+LF+LC)) pass=$LP fail=$LF conf=$LC"
else
  export PATH="/bin:/sbin:/usr/bin:/usr/sbin:/mnt/ltp/opt/ltp/testcases/bin"
  LIST="/shard_${SHARD_IDX}.list"
  if [ ! -r "$LIST" ]; then
    LIST=/tmp/sys.list
    : > "$LIST"
    IDX=0
    if [ -r /mnt/ltp/opt/ltp/avos-syscall-tests.txt ]; then
      for b in $(cat /mnt/ltp/opt/ltp/avos-syscall-tests.txt); do
        [ -n "$b" ] || continue
        MOD=$((IDX % SHARD_TOT))
        IDX=$((IDX + 1))
        [ "$MOD" -eq "$SHARD_IDX" ] && echo "$b" >> "$LIST"
      done
    else
      for f in /mnt/ltp/opt/ltp/testcases/bin/*; do
        [ -x "$f" ] && [ -f "$f" ] || continue
        b=$(basename "$f")
        case "$b" in *_child|*_helper|*_exec|*.sh|*.py) continue ;; esac
        MOD=$((IDX % SHARD_TOT))
        IDX=$((IDX + 1))
        [ "$MOD" -eq "$SHARD_IDX" ] && echo "$b" >> "$LIST"
      done
    fi
  fi
  while read -r b; do
    [ -n "$b" ] || continue
    t="/mnt/ltp/opt/ltp/testcases/bin/$b"
    [ -x "$t" ] || continue
    case " $LTP_CANNOT_RUN " in
      *" $b "*) LC=$((LC+1))
                echo "AVOS_LTP_CONF: $b |excluded: cannot run in any environment, see init.sh"
                echo "AVOS_LTP_RESULT: syscalls $b conf rc=- t=0"
                continue ;;
    esac
    mkdir -p "$TMPDIR/ltp-run" && cd "$TMPDIR/ltp-run"
    o="$TMPDIR/ltp-out"
    t0=$(date +%s)
    timeout -k 2 "$TO" "$t" > "$o" 2>&1; rc=$?
    t1=$(date +%s)
    case $rc in
      0)  LP=$((LP+1)); v=pass ;;
      32) LC=$((LC+1)); v=conf
          echo "AVOS_LTP_CONF: $b |$(grep -m1 'TCONF' "$o" | sed 's/^.*TCONF[: ]*//' | cut -c1-110)" ;;
      *)  LF=$((LF+1)); v=fail
          echo "AVOS_LTP_FAIL: $b rc=$rc"
          echo "AVOS_LTP_WHY: $b |$(grep -E 'TFAIL|TBROK|TCONF' "$o" | head -2 | tr '\n' ' ' | cut -c1-160)" ;;
    esac
    echo "AVOS_LTP_RESULT: syscalls $b $v rc=$rc t=$((t1-t0))"
  done < "$LIST"
  echo "AVOS_LTP: total=$((LP+LF+LC)) pass=$LP fail=$LF conf=$LC"
fi
"""


def build_initramfs(work_dir, shard_lists=None):
    ovl = os.path.join(work_dir, "initramfs_ovl")
    if os.path.exists(ovl):
        shutil.rmtree(ovl)
    os.makedirs(ovl)
    base_cpio = os.path.join(VM_DIR, "test-initramfs.cpio.gz")
    if not os.path.isfile(base_cpio):
        raise RuntimeError(f"missing {base_cpio} (run tools/prepare-vm-assets.sh)")
    for name, content in (("lt-par.sh", LT_PAR_SH), ("lt-worker.sh", LT_WORKER_SH)):
        p = os.path.join(ovl, name)
        with open(p, "w", encoding="utf-8") as f:
            f.write(content)
        os.chmod(p, 0o755)
    if shard_lists:
        for idx, tests in enumerate(shard_lists):
            with open(os.path.join(ovl, f"shard_{idx}.list"), "w", encoding="utf-8") as f:
                f.write("\n".join(tests) + ("\n" if tests else ""))
    ovl_cpio = os.path.join(work_dir, "ovl.cpio.gz")
    out_cpio = os.path.join(work_dir, "lt-par.cpio.gz")
    p1 = subprocess.Popen(["find", "."], cwd=ovl, stdout=subprocess.PIPE)
    p2 = subprocess.Popen(["cpio", "-o", "-H", "newc", "--quiet"], cwd=ovl, stdin=p1.stdout, stdout=subprocess.PIPE)
    p1.stdout.close()
    with gzip.open(ovl_cpio, "wb", compresslevel=1) as gz_f:
        shutil.copyfileobj(p2.stdout, gz_f)
    p2.stdout.close()
    rc = p2.wait()
    p1.wait()
    if rc != 0:
        raise RuntimeError(f"cpio pack failed rc={rc}")
    with open(out_cpio, "wb") as out_f:
        with open(base_cpio, "rb") as bf:
            shutil.copyfileobj(bf, out_f)
        with open(ovl_cpio, "rb") as of:
            shutil.copyfileobj(of, out_f)
    return out_cpio


def shard_test_list(tests, n_shards):
    shards = [[] for _ in range(n_shards)]
    slow_set = set(SLOW_TESTS)
    slow = [t for t in SLOW_TESTS if t in set(tests)]
    rest = [t for t in tests if t not in slow_set]
    for i, t in enumerate(slow):
        shards[i % n_shards].append(t)
    for i, t in enumerate(rest):
        shards[i % n_shards].append(t)
    return shards


def run_one_vm(label, kind, image, initrd, append_extra, log_path, timeout_s, smp, mem, accel, sha, allow_dirty=False, disk_img=None, scratch_img=None):
    cpu = "max,pauth-impdef=on" if accel == "tcg" else "host"
    disk_img = disk_img or os.path.join(VM_DIR, "disk.ext4")
    scratch_img = scratch_img or os.path.join(VM_DIR, "scratch.ext4")
    cmd = [
        "qemu-system-aarch64",
        "-M", f"virt,accel={accel}",
        "-cpu", cpu,
        "-smp", str(smp),
        "-m", str(mem),
        "-kernel", image,
        "-initrd", initrd,
        "-append", f"console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/lt-par.sh panic=-1 loglevel=7 {append_extra}",
        "-drive", f"file={disk_img},format=raw,if=none,id=d0", "-device", "virtio-blk-pci,drive=d0",
        "-drive", f"file={VM_DIR}/ltp.ext4,format=raw,readonly=on,if=none,id=d1", "-device", "virtio-blk-pci,drive=d1",
        "-drive", f"file={scratch_img},format=raw,if=none,id=d2", "-device", "virtio-blk-pci,drive=d2",
        "-netdev", "user,id=n0", "-device", "virtio-net-pci,netdev=n0",
        "-device", "virtio-rng-pci",
        "-device", "virtio-balloon-pci",
        "-chardev", "null,id=vcon", "-device", "virtio-serial-pci", "-device", "virtconsole,chardev=vcon",
        "-nographic", "-no-reboot", "-snapshot",
    ]
    t0 = time.monotonic()
    rc = 0
    with open(log_path, "wb") as lf:
        try:
            p = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=lf, stderr=subprocess.STDOUT, timeout=timeout_s)
            rc = p.returncode
        except subprocess.TimeoutExpired:
            rc = 124
    with open(log_path, "a", encoding="utf-8") as lf:
        lf.write(f"\nQEMU_EXIT={rc}\n")
    dt = time.monotonic() - t0

    v_cmd = [
        sys.executable,
        VERIFY_PY,
        "--check-c" if kind == "c" else "--check-laneb",
        log_path,
        "--allow-no-boot",
        "--qemu-exit", str(rc),
    ]
    if sha:
        v_cmd.extend(["--sha", sha])
    if allow_dirty:
        v_cmd.append("--allow-dirty")
    vp = subprocess.run(v_cmd, capture_output=True, text=True)
    ch_findings = scan_file(log_path)
    ok = (vp.returncode == 0) and (not ch_findings)
    verify_out = (vp.stdout + vp.stderr).strip()
    if ch_findings:
        verify_out = (verify_out + "\n" if verify_out else "") + format_findings(ch_findings, label=label)
    summary_line = ""
    txt = open(log_path, encoding="utf-8", errors="replace").read()
    m = re.findall(r"AVOS_LTP(?:_RUNTEST)?:[^\r\n]+", txt)
    if m:
        summary_line = " | ".join(m[-2:])
    return {
        "label": label,
        "kind": kind,
        "log": log_path,
        "rc": rc,
        "elapsed_s": dt,
        "valid": ok,
        "verify_out": verify_out,
        "summary": summary_line,
    }


def load_syscall_list_from_ltp_ext4():
    dbg = shutil.which("debugfs") or "/opt/homebrew/opt/e2fsprogs/sbin/debugfs"
    img = os.path.join(VM_DIR, "ltp.ext4")
    if not os.path.isfile(img) or not (os.path.isfile(dbg) and os.access(dbg, os.X_OK)):
        return []
    p = subprocess.run([dbg, "-R", "cat /opt/ltp/avos-syscall-tests.txt", img], capture_output=True, text=True)
    if p.returncode != 0:
        return []
    return [tok.strip() for tok in p.stdout.split() if tok.strip() and not tok.startswith("#")]


def main():
    ap = argparse.ArgumentParser(description="Parallel zero-copy -snapshot QEMU LTP runner")
    ap.add_argument("--c-image", help="Path to C kernel Image")
    ap.add_argument("--rust-image", help="Path to Lane B Rust kernel Image")
    ap.add_argument("--sha", default="", help="Expected short HEAD commit hash for banner validation")
    ap.add_argument("--runtests", "--suite", dest="runtests", help="Comma-separated runtest suites; each suite runs in its own -snapshot VM")
    ap.add_argument("--runtest-sharded", help="Single runtest suite to shard across --shards VMs (e.g. mm, fs, controllers)")
    ap.add_argument("--syscalls", action="store_true", help="Shard the full syscall binary list across --shards VMs")
    ap.add_argument("--list", help="File with test binary names (one per line) to shard across --shards VMs")
    ap.add_argument("--only", help="Comma-separated test binary names to run directly (e.g. prctl07,hugemmap37)")
    ap.add_argument("--shards", type=int, default=3, help="Number of shards for --runtest-sharded / --syscalls / --list / --only")
    ap.add_argument("--jobs", type=int, default=2, help="Concurrent QEMU VMs (1-3 recommended on 16 GiB Mac)")
    ap.add_argument("--smp", type=int, default=None, help="vCPUs per VM (default: 4 if jobs==1 else 2)")
    ap.add_argument("--mem", type=int, default=None, help="RAM MiB per VM (default: 2048 if jobs==1 else 1536)")
    ap.add_argument("--accel", default="hvf", choices=("hvf", "tcg"))
    ap.add_argument("--test-timeout", type=int, default=300, help="Per-test watchdog timeout seconds")
    ap.add_argument("--vm-timeout", type=int, default=1200, help="Whole-VM wall timeout seconds")
    ap.add_argument("--out-dir", required=True, help="Directory to store per-suite/shard logs and D6 diffs")
    ap.add_argument("--dev", action="store_true", help="Dev inner-loop mode: allow -dirty kernel banner (incompatible with --sha)")
    ap.add_argument("--force-parallel", action="store_true", help="Allow --jobs > 1 even for timing/TCG suites")
    ap.add_argument("--no-preflight-qemu-check", action="store_true", help="Skip checking for pre-existing QEMU processes")
    args = ap.parse_args()

    if not args.c_image and not args.rust_image:
        ap.error("specify at least one of --c-image or --rust-image")
    if args.dev and args.sha:
        ap.error("--dev cannot be combined with --sha (official baselines require clean HEAD)")
    mode_count = sum(bool(x) for x in (args.runtests, args.runtest_sharded, args.syscalls, args.list, args.only))
    if mode_count != 1:
        ap.error("specify exactly one of --runtests, --runtest-sharded, --syscalls, --list, or --only")

    if not args.no_preflight_qemu_check:
        p = subprocess.run(["pgrep", "-a", "qemu"], capture_output=True, text=True)
        if p.returncode == 0 and p.stdout.strip():
            print("ERROR: stray qemu process already running; wait for it to finish:\n" + p.stdout.strip(), file=sys.stderr)
            return 1

    suites = []
    if args.runtests:
        suites = [s.strip() for s in args.runtests.split(",") if s.strip()]
    elif args.runtest_sharded:
        suites = [args.runtest_sharded.strip()]

    jobs = max(1, args.jobs)
    if jobs > 1 and not args.force_parallel:
        bad_serial = [
            s
            for s in suites
            if s.split(":", 1)[0] in SERIAL_ONLY_SUITES or any(s.startswith(pfx) for pfx in SERIAL_ONLY_PREFIXES)
        ]
        if bad_serial or args.accel == "tcg":
            print(
                f"GUARDRAIL: clamping --jobs from {jobs} to 1 for serial-only/TCG workload "
                f"(suites={bad_serial}, accel={args.accel}; pass --force-parallel to override)",
                file=sys.stderr,
            )
            jobs = 1

    smp = args.smp if args.smp is not None else (4 if jobs == 1 else 2)
    mem = args.mem if args.mem is not None else (2048 if jobs == 1 else 1536)
    os.makedirs(args.out_dir, exist_ok=True)

    work_dir = tempfile.mkdtemp(prefix="avos_ltppar_")
    try:
        ltp_img = os.path.join(VM_DIR, "ltp.ext4")
        if not os.path.isfile(ltp_img):
            subprocess.run([os.path.join(KTREE, "tools", "build-ltp-disk.sh")], check=True)
        mke2fs = shutil.which("mke2fs") or "/opt/homebrew/opt/e2fsprogs/sbin/mke2fs"
        if not os.path.isfile(mke2fs) and os.path.isfile("/opt/homebrew/bin/mke2fs"):
            mke2fs = "/opt/homebrew/bin/mke2fs"
        disk_img = os.path.join(VM_DIR, "disk.ext4")
        if not os.path.isfile(disk_img):
            disk_img = os.path.join(work_dir, "disk.ext4")
            subprocess.run([mke2fs, "-q", "-t", "ext4", "-O", "^orphan_file", disk_img, "16M"], check=True)
        scratch_img = os.path.join(VM_DIR, "scratch.ext4")
        if not os.path.isfile(scratch_img):
            scratch_img = os.path.join(work_dir, "scratch.ext4")
            subprocess.run([mke2fs, "-q", "-t", "ext4", "-O", "^orphan_file", scratch_img, "128M"], check=True)
        shard_lists = None
        eff_shards = max(1, args.shards)
        if args.syscalls:
            tests = load_syscall_list_from_ltp_ext4()
            if tests:
                eff_shards = min(len(tests), eff_shards)
                shard_lists = shard_test_list(tests, eff_shards)
        elif args.list:
            tests = [ln.strip() for ln in open(args.list, encoding="utf-8") if ln.strip() and not ln.strip().startswith("#")]
            eff_shards = min(len(tests), eff_shards) if tests else 1
            shard_lists = shard_test_list(tests, eff_shards)
        elif args.only:
            tests = [t.strip() for t in args.only.split(",") if t.strip()]
            eff_shards = 1 if len(tests) <= 4 else min(len(tests), eff_shards)
            shard_lists = shard_test_list(tests, eff_shards)
        initrd = build_initramfs(work_dir, shard_lists=shard_lists)

        tasks = []
        kernels = []
        if args.c_image:
            kernels.append(("c", args.c_image))
        if args.rust_image:
            kernels.append(("laneb", args.rust_image))

        if args.runtests:
            for rt in suites:
                safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", rt)
                for kind, img in kernels:
                    logp = os.path.join(args.out_dir, f"{kind}_{safe}.log")
                    append = f"AVOS_MODE=runtest AVOS_RT={rt} AVOS_TO={args.test_timeout}"
                    tasks.append((f"{safe}:{kind}", kind, img, append, logp, safe))
        elif args.runtest_sharded:
            rt = args.runtest_sharded.strip()
            safe = re.sub(r"[^A-Za-z0-9_.-]+", "_", rt)
            nsh = max(1, args.shards)
            for idx in range(nsh):
                for kind, img in kernels:
                    logp = os.path.join(args.out_dir, f"{kind}_{safe}_s{idx}.log")
                    append = f"AVOS_MODE=runtest AVOS_RT={rt} AVOS_TO={args.test_timeout} AVOS_SHARD_IDX={idx} AVOS_SHARD_TOT={nsh}"
                    tasks.append((f"{safe}[s{idx}/{nsh}]:{kind}", kind, img, append, logp, safe))
        else:
            if args.syscalls:
                tag = "syscalls"
            elif args.only:
                tag = "only"
            else:
                tag = os.path.splitext(os.path.basename(args.list))[0]
            nsh = eff_shards
            for idx in range(nsh):
                for kind, img in kernels:
                    logp = os.path.join(args.out_dir, f"{kind}_{tag}_s{idx}.log")
                    append = f"AVOS_MODE=syscalls AVOS_TO={args.test_timeout} AVOS_SHARD_IDX={idx} AVOS_SHARD_TOT={nsh}"
                    tasks.append((f"{tag}[s{idx}/{nsh}]:{kind}", kind, img, append, logp, tag))

        print(f"ltp-parallel: {len(tasks)} VM boot(s), jobs={jobs}, smp={smp}, mem={mem}M, accel={args.accel}, out={args.out_dir}")
        t_all = time.monotonic()
        results = []
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futs = [
                pool.submit(
                    run_one_vm, lbl, kind, img, initrd, append, logp, args.vm_timeout, smp, mem, args.accel, args.sha, args.dev, disk_img, scratch_img
                )
                for (lbl, kind, img, append, logp, _) in tasks
            ]
            for fut in concurrent.futures.as_completed(futs):
                r = fut.result()
                results.append(r)
                status = "OK" if r["valid"] else "INVALID"
                print(f"  [{status}] {r['label']:28s} {r['elapsed_s']:6.1f}s rc={r['rc']} {r['summary']}", flush=True)
                if not r["valid"]:
                    print("    " + r["verify_out"].replace("\n", "\n    "), flush=True)

        # Merge sharded logs and compute D6 diffs when both C and Lane B ran
        groups = sorted({g for (*_, g) in tasks})
        for g in groups:
            if args.runtest_sharded or args.syscalls or args.list or args.only:
                for kind, _ in kernels:
                    merged = os.path.join(args.out_dir, f"{kind}_{g}.log")
                    with open(merged, "wb") as out_f:
                        for idx in range(eff_shards):
                            part = os.path.join(args.out_dir, f"{kind}_{g}_s{idx}.log")
                            if os.path.isfile(part):
                                out_f.write(open(part, "rb").read())
            if args.c_image and args.rust_image:
                c_log = os.path.join(args.out_dir, f"c_{g}.log")
                r_log = os.path.join(args.out_dir, f"laneb_{g}.log")
                diff_f = os.path.join(args.out_dir, f"diff_{g}.txt")
                p = subprocess.run([sys.executable, VERIFY_PY, "--diff-ltp", c_log, r_log], capture_output=True, text=True)
                with open(diff_f, "w", encoding="utf-8") as df:
                    df.write(p.stdout)
                print(f"\n=== D6 DIFF: {g} ===")
                print(p.stdout.strip())

        bad = [r for r in results if not r["valid"]]
        print(f"\nltp-parallel DONE in {time.monotonic() - t_all:.1f}s ({len(results) - len(bad)}/{len(results)} valid VMs)")
        return 1 if bad else 0
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
