#!/bin/bash
# M6/M7: run LTP tests on the Rust image and on the C kernel with the SAME
# runner, initramfs, devices, network setup and per-test time limit, then
# compare the verdicts test by test. "Matches the C kernel" is only a claim
# about two kernels when nothing else differs between the two runs.
#
#   tools/ltp-compare.sh LIST [RUST_IMAGE] [C_IMAGE]
#
# LIST is a file of test names, one per line; they run CHUNK to a boot.
# Environment: TO, the per-test limit in seconds (450: tests with a
# .runtime, like setsockopt11's 300 s, need more than the runtime);
# CHUNK (22); ACCEL (hvf); OUT, where the logs go (a temporary directory).
#
# The runner is the harness's initramfs plus /lt.sh, which mounts the LTP
# image and a scratch disk, brings up lo and eth0 as init.sh does (with a
# default route: a multicast join needs one), and runs each test under
# `timeout`, printing "=== name" and "=== name rc=N" around its output.
set -eu
KTREE="$(cd "$(dirname "$0")/.." && pwd)"
VM="$KTREE/../vm"
LIST="$1"
RUST_IMAGE="${2:-$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null)/levia_kernel/image/Image}"
C_IMAGE="${3:-$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null)/arch/arm64/boot/Image}"
TO="${TO:-450}"; CHUNK="${CHUNK:-22}"; ACCEL="${ACCEL:-hvf}"
JOBS="${JOBS:-1}"; SMP="${SMP:-4}"; MEM="${MEM:-2048}"
if [ "$JOBS" -gt 1 ] && [ "${SMP_EXPLICIT:-0}" = 0 ]; then
  SMP="${SMP_PAR:-2}"
  MEM="${MEM_PAR:-1536}"
fi
CPU=host; [ "$ACCEL" = tcg ] && CPU=max,pauth-impdef=on
OUT="${OUT:-$(mktemp -d)}"; mkdir -p "$OUT"
echo "logs in $OUT (JOBS=$JOBS SMP=$SMP MEM=$MEM)"

# the runner's initramfs
ROOT="$OUT/initramfs"; rm -rf "$ROOT"; mkdir -p "$ROOT"
# (its device nodes cannot be made without root; devtmpfs replaces /dev at boot)
( cd "$ROOT" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true )
cat > "$ROOT/lt.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc; mount -t sysfs sysfs /sys; mount -t tmpfs tmpfs /tmp
mount -t devtmpfs devtmpfs /dev; mkdir -p /dev/shm && mount -t tmpfs -o mode=1777 tmpfs /dev/shm
mkdir -p /dev/pts && mount -t devpts devpts /dev/pts 2>/dev/null
mkdir -p /dev/mqueue && mount -t mqueue mqueue /dev/mqueue 2>/dev/null
mkdir -p /sys/fs/cgroup && mount -t cgroup2 cgroup2 /sys/fs/cgroup 2>/dev/null
mount -t securityfs securityfs /sys/kernel/security 2>/dev/null
if [ -d /lib/modules/intree ] && [ -r /lib/modules/intree/load-order ]; then
  N=$(ls /lib/modules/intree/*.ko 2>/dev/null | wc -l)
  LOADED=0
  while read -r b; do
    [ -e "/lib/modules/intree/$b" ] || continue
    insmod "/lib/modules/intree/$b" 2>/dev/null && LOADED=$((LOADED+1))
  done < /lib/modules/intree/load-order
  echo "[PASS] in-tree modules loaded: $LOADED of $N"
fi
mkdir -p /mnt/ltp /mnt/scratch; mount -t ext4 -o ro /dev/vdb /mnt/ltp; mount -t ext4 /dev/vdc /mnt/scratch; chmod 1777 /mnt/scratch
export TMPDIR=/mnt/scratch LTP_IPC_PATH=/mnt/scratch/ltp_ipc LTP_VIRT_OVERRIDE=kvm LTPROOT=/mnt/ltp/opt/ltp PATH="$PATH:/mnt/ltp/opt/ltp/testcases/bin"
hostname avos-test; ip link set lo up; ip addr add 127.0.0.1/8 dev lo 2>/dev/null; ip link set eth0 up; ip addr add 10.0.2.15/24 dev eth0; ip route add default via 10.0.2.2
mkdir -p /mnt/scratch/ltp-run && cd /mnt/scratch/ltp-run
sh -c 'for t in $(echo "$T" | tr , " "); do echo "=== $t"; timeout -k 2 ${TO:-60} /mnt/ltp/opt/ltp/testcases/bin/$t 2>&1 | tail -${N:-40}; echo "=== $t rc=$?"; done'
cd /; umount /mnt/scratch 2>/dev/null; poweroff -f
EOF
chmod +x "$ROOT/lt.sh"
( cd "$ROOT" && find . | cpio -o -H newc --quiet | gzip -1 ) > "$OUT/lt.cpio.gz"

# one boot: zero-copy -snapshot (safe for concurrent VMs, never mutates VM/*.ext4)
boot() {  # kernel log tests
  local rc=0
  timeout $((TO * CHUNK + 600)) qemu-system-aarch64 -M virt,accel=$ACCEL -cpu $CPU -smp "$SMP" -m "$MEM" \
    -kernel "$1" -initrd "$OUT/lt.cpio.gz" -append "console=ttyAMA0 rdinit=/lt.sh T=$3 N=40 TO=$TO" \
    -drive file="$VM/disk.ext4",format=raw,if=none,id=d0 -device virtio-blk-pci,drive=d0 \
    -drive file="$VM/ltp.ext4",format=raw,readonly=on,if=none,id=d1 -device virtio-blk-pci,drive=d1 \
    -drive file="$VM/scratch.ext4",format=raw,if=none,id=d2 -device virtio-blk-pci,drive=d2 \
    -netdev user,id=n0 -device virtio-net-pci,netdev=n0 -device virtio-rng-pci -device virtio-balloon-pci \
    -chardev null,id=vcon -device virtio-serial-pci -device virtconsole,chardev=vcon \
    -nographic -no-reboot -snapshot </dev/null > "$2" 2>&1 || rc=$?
  echo "QEMU_EXIT=$rc" >> "$2"
}

split -l "$CHUNK" "$LIST" "$OUT/chunk_"
if [ "$JOBS" -le 1 ]; then
  for c in "$OUT"/chunk_*; do
    n=$(basename "$c"); tests=$(tr '\n' ',' < "$c" | sed 's/,$//')
    echo "== $n: $(wc -l < "$c" | tr -d ' ') tests"
    boot "$RUST_IMAGE" "$OUT/rust_$n.log" "$tests"
    boot "$C_IMAGE" "$OUT/c_$n.log" "$tests"
  done
else
  active=0
  for c in "$OUT"/chunk_*; do
    n=$(basename "$c"); tests=$(tr '\n' ',' < "$c" | sed 's/,$//')
    echo "== launch $n: $(wc -l < "$c" | tr -d ' ') tests (rust + c)"
    boot "$RUST_IMAGE" "$OUT/rust_$n.log" "$tests" &
    active=$((active + 1))
    if [ "$active" -ge "$JOBS" ]; then wait -n 2>/dev/null || wait; active=$((active - 1)); fi
    boot "$C_IMAGE" "$OUT/c_$n.log" "$tests" &
    active=$((active + 1))
    if [ "$active" -ge "$JOBS" ]; then wait -n 2>/dev/null || wait; active=$((active - 1)); fi
  done
  wait
fi

python3 - "$OUT" <<'EOF'
import glob, re, sys
from collections import Counter
def verdicts(prefix):
    res = {}
    for f in sorted(glob.glob(prefix + '_chunk_*.log')):
        cur, body = None, []
        for line in open(f, errors='replace'):
            m = re.match(r'^=== ([A-Za-z0-9_]+)( rc=\d+)?', line.strip())
            if m:
                if m.group(2): res[m.group(1)] = judge(body); cur = None
                else: cur, body = m.group(1), []
                continue
            if cur: body.append(line)
    return res
def judge(b):
    t = ''.join(b)
    if "can't execute" in t: return ('NOBIN', '')
    n = lambda k: int((re.search(r'^%s\s+(\d+)' % k, t, re.M) or [0, 0])[1])
    if re.search(r'TFAIL|TBROK|SIGSEGV', t) or n('failed') or n('broken'):
        return ('FAIL', next((l.strip()[:110] for l in b if re.search('TFAIL|TBROK', l)), ''))
    if n('passed') or 'TPASS' in t: return ('PASS', '')
    if n('skipped') or 'TCONF' in t: return ('CONF', '')
    return ('?', '')
out = sys.argv[1]
r, c = verdicts(out + '/rust'), verdicts(out + '/c')
print('Rust', dict(Counter(v[0] for v in r.values())))
print('C   ', dict(Counter(v[0] for v in c.values())))
diff = [t for t in sorted(set(r) | set(c)) if r.get(t, ('-',))[0] != c.get(t, ('-',))[0]]
for t in diff: print('  %-20s rust=%-5s c=%-5s %s' % (t, r.get(t, ('-',))[0], c.get(t, ('-',))[0], r.get(t, ('', ''))[1] or c.get(t, ('', ''))[1]))
print('IDENTICAL' if not diff else '%d differ' % len(diff))
EOF
