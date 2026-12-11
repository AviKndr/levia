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
STRICT=1
ARGS=()
for arg in "$@"; do
  case "$arg" in
    --no-strict) STRICT=0 ;;
    *) ARGS+=("$arg") ;;
  esac
done
set -- "${ARGS[@]}"

HERE="$(cd "$(dirname "$0")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM="${VM_DIR:-${LEVIA_OUT_DIR:-$KTREE/.build/vm}}"
LIST="${1:?usage: tools/ltp-compare.sh [--no-strict] LIST [RUST_IMAGE] [C_IMAGE]}"
BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
RUST_IMAGE="${2:-$BB/levia_kernel/image/Image}"
C_IMAGE="${3:-$([ -f "$VM/stock-linux-7.3-arm64.Image" ] && echo "$VM/stock-linux-7.3-arm64.Image" || echo "$VM/stock-linux-6.18-arm64.Image")}"
TO="${TO:-450}"; CHUNK="${CHUNK:-22}"; ACCEL="${ACCEL:-hvf}"
JOBS="${JOBS:-1}"; SMP="${SMP:-4}"; MEM="${MEM:-2048}"
if [ "$JOBS" -gt 1 ] && [ "${SMP_EXPLICIT:-0}" = 0 ]; then
  SMP="${SMP_PAR:-2}"
  MEM="${MEM_PAR:-1536}"
fi
CPU=host; [ "$ACCEL" = tcg ] && CPU=max,pauth-impdef=on
OUT="${OUT:-$(mktemp -d)}"; mkdir -p "$OUT"
echo "logs in $OUT (JOBS=$JOBS SMP=$SMP MEM=$MEM STRICT=$STRICT)"

if [ ! -f "$VM/ltp.ext4" ]; then
  "$HERE/build-ltp-disk.sh"
fi

MKE2FS="${MKE2FS:-$(command -v mke2fs || echo /opt/homebrew/opt/e2fsprogs/sbin/mke2fs)}"
[ ! -x "$MKE2FS" ] && [ -x /opt/homebrew/bin/mke2fs ] && MKE2FS=/opt/homebrew/bin/mke2fs
DISK_IMG="$VM/disk.ext4"
if [ ! -f "$DISK_IMG" ]; then
  DISK_IMG="$OUT/disk.ext4"
  "$MKE2FS" -q -t ext4 -O ^orphan_file "$DISK_IMG" 16M
fi
SCRATCH_IMG="$VM/scratch.ext4"
if [ ! -f "$SCRATCH_IMG" ]; then
  SCRATCH_IMG="$OUT/scratch.ext4"
  "$MKE2FS" -q -t ext4 -O ^orphan_file "$SCRATCH_IMG" 128M
fi

# Overlay /autorun.sh + /lt.sh on top of test-initramfs.cpio.gz
ROOT="$OUT/initramfs_ovl"; rm -rf "$ROOT"; mkdir -p "$ROOT"
cat > "$ROOT/lt.sh" <<'EOF'
#!/bin/sh
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mount -t securityfs securityfs /sys/kernel/security 2>/dev/null || true
mkdir -p /mnt/ltp /mnt/scratch
mount -t ext4 -o ro /dev/vdb /mnt/ltp
mount -t ext4 /dev/vdc /mnt/scratch
chmod 1777 /mnt/scratch
export TMPDIR=/mnt/scratch LTP_IPC_PATH=/mnt/scratch/ltp_ipc LTP_VIRT_OVERRIDE=kvm LTPROOT=/mnt/ltp/opt/ltp
export LD_LIBRARY_PATH="/mnt/ltp/lib:/lib"
export PATH="$PATH:/mnt/ltp/opt/ltp/testcases/bin"
hostname avos-test 2>/dev/null || true
ip link set lo up 2>/dev/null || true
ip addr add 127.0.0.1/8 dev lo 2>/dev/null || true
ip link set eth0 up 2>/dev/null || true
ip addr add 10.0.2.15/24 dev eth0 2>/dev/null || true
ip route add default via 10.0.2.2 2>/dev/null || true
TVAL=$(sed -n 's/.* T=\([^ ]*\).*/\1/p' /proc/cmdline)
TOVAL=$(sed -n 's/.* TO=\([^ ]*\).*/\1/p' /proc/cmdline)
[ -n "$TVAL" ] || TVAL="$T"
[ -n "$TOVAL" ] || TOVAL="${TO:-60}"
mkdir -p /mnt/scratch/ltp-run && cd /mnt/scratch/ltp-run
for t in $(echo "$TVAL" | tr , " "); do
  echo "=== $t"
  if [ ! -x "/mnt/ltp/opt/ltp/testcases/bin/$t" ]; then
    echo "LTP_NOBIN"
    echo "=== $t rc=127"
  else
    timeout -k 2 "$TOVAL" /mnt/ltp/opt/ltp/testcases/bin/$t 2>&1 | tail -n 40
    echo "=== $t rc=$?"
  fi
done
cd /
umount /mnt/scratch 2>/dev/null || true
umount /mnt/ltp 2>/dev/null || true
exit 0
EOF
cp "$ROOT/lt.sh" "$ROOT/autorun.sh"
chmod +x "$ROOT/lt.sh" "$ROOT/autorun.sh"
( cd "$ROOT" && find autorun.sh lt.sh | cpio -o -H newc --quiet | gzip -1 ) > "$OUT/ovl.cpio.gz"
cat "$VM/test-initramfs.cpio.gz" "$OUT/ovl.cpio.gz" > "$OUT/lt.cpio.gz"

# one boot: zero-copy -snapshot (safe for concurrent VMs, never mutates VM/*.ext4)
boot() {  # kernel log tests
  local rc=0
  timeout $((TO * CHUNK + 600)) qemu-system-aarch64 -M virt,accel=$ACCEL -cpu $CPU -smp "$SMP" -m "$MEM" \
    -kernel "$1" -initrd "$OUT/lt.cpio.gz" -append "console=ttyAMA0 rdinit=/init T=$3 TO=$TO panic=-1" \
    -drive file="$DISK_IMG",format=raw,if=none,id=d0 -device virtio-blk-pci,drive=d0 \
    -drive file="$VM/ltp.ext4",format=raw,readonly=on,if=none,id=d1 -device virtio-blk-pci,drive=d1 \
    -drive file="$SCRATCH_IMG",format=raw,if=none,id=d2 -device virtio-blk-pci,drive=d2 \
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

for lg in "$OUT"/rust_chunk_*.log "$OUT"/c_chunk_*.log; do
  [ -f "$lg" ] || continue
  python3 "$HERE/console_health.py" "$lg"
done

python3 - "$OUT" "$STRICT" <<'EOF'
import glob, re, sys
from collections import Counter
def verdicts(prefix):
    res = {}
    for f in sorted(glob.glob(prefix + '_chunk_*.log')):
        cur, body = None, []
        for line in open(f, errors='replace'):
            m = re.match(r'^=== ([A-Za-z0-9_.-]+)(?: rc=(\d+))?', line.strip())
            if m:
                if m.group(2): res[m.group(1)] = judge(int(m.group(2)), body); cur = None
                else: cur, body = m.group(1), []
                continue
            if cur: body.append(line)
    return res
def judge(rc, b):
    t = ''.join(b)
    if "LTP_NOBIN" in t or "can't execute" in t: return ('NOBIN', '')
    n = lambda k: int((re.search(r'^%s\s+(\d+)' % k, t, re.M) or [0, 0])[1])
    if re.search(r'TFAIL|TBROK|SIGSEGV', t) or n('failed') or n('broken'):
        return ('FAIL', next((l.strip()[:110] for l in b if re.search('TFAIL|TBROK', l)), ''))
    if rc == 32 or ((n('skipped') or 'TCONF' in t) and not (n('passed') or 'TPASS' in t)):
        return ('CONF', '')
    if n('passed') or 'TPASS' in t or rc == 0:
        return ('PASS', '')
    return ('FAIL' if rc != 0 else '?', '')
out = sys.argv[1]
strict = int(sys.argv[2])
r, c = verdicts(out + '/rust'), verdicts(out + '/c')
print('Levia', dict(Counter(v[0] for v in r.values())))
print('Stock', dict(Counter(v[0] for v in c.values())))
diff = [t for t in sorted(set(r) | set(c)) if r.get(t, ('-',))[0] != c.get(t, ('-',))[0]]
reg = [t for t in diff if c.get(t, ('-',))[0] == 'PASS' and r.get(t, ('-',))[0] != 'PASS']
for t in diff: print('  %-20s levia=%-5s stock=%-5s %s' % (t, r.get(t, ('-',))[0], c.get(t, ('-',))[0], r.get(t, ('', ''))[1] or c.get(t, ('', ''))[1]))
print('IDENTICAL' if not diff else '%d differ (%d stock-PASS regressions)' % (len(diff), len(reg)))
if strict and reg:
    sys.exit(1)
EOF
