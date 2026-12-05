#!/bin/bash
# Reusable two-guest deterministic lossy/delayed TCP stress harness (PLAN.md Track 0 / Track 6).
# Uses a Python UDP datagram relay inserting fixed drop rate & one-way delay between paired
# QEMU guests running 192.0.2.1 (server) <-> 192.0.2.2 (client) over -netdev dgram.
# Usage: [IMG_A=...] [IMG_B=...] [DROP_PCT=2] [DELAY_MS=25] [BYTES_KB=512] stress-net-lossy.sh
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM="${VM_DIR:-$KTREE/../vm}"
BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
IMG_A="${IMG_A:-$BB/levia_kernel/image/Image}"
IMG_B="${IMG_B:-$BB/levia_kernel/image/Image}"
DROP_PCT="${DROP_PCT:-2}"
DELAY_MS="${DELAY_MS:-25}"
BYTES_KB="${BYTES_KB:-512}"
TIMEOUT_S="${TIMEOUT:-180}"
OUT="${OUT_DIR:-$(mktemp -d /tmp/avos_stress_lossy.XXXXXX)}"
CC_MUSL="$KTREE/avos/tools/aarch64-linux-musl-gcc"

if pgrep -a qemu >/dev/null 2>&1; then
  echo "stress-net-lossy: ERROR: stray qemu process running:" >&2
  pgrep -a qemu >&2
  exit 1
fi

WORK="$OUT/initrd"
mkdir -p "$WORK"
if [ -f "$VM/initramfs.cpio" ]; then
  (cd "$WORK" && cpio -id --quiet < "$VM/initramfs.cpio" 2>/dev/null || true)
elif [ -f "$VM/initramfs.cpio.gz" ]; then
  (cd "$WORK" && gzip -dc "$VM/initramfs.cpio.gz" | cpio -id --quiet 2>/dev/null || true)
else
  echo "stress-net-lossy: ERROR: neither $VM/initramfs.cpio nor $VM/initramfs.cpio.gz found" >&2
  exit 1
fi

cat > "$OUT/lossy_xfer.c" <<'EOF'
#include <arpa/inet.h>
#include <netinet/in.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <sys/time.h>
#include <unistd.h>

static double now_ms(void) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return tv.tv_sec * 1000.0 + tv.tv_usec / 1000.0;
}

int main(int argc, char **argv) {
    const char *mode = argv[1];
    int bytes = atoi(argv[2]) * 1024;
    if (!strcmp(mode, "server")) {
        int s = socket(AF_INET, SOCK_STREAM, 0), one = 1;
        setsockopt(s, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
        struct sockaddr_in sa = {.sin_family = AF_INET, .sin_port = htons(5001), .sin_addr.s_addr = INADDR_ANY};
        if (bind(s, (struct sockaddr *)&sa, sizeof(sa)) < 0 || listen(s, 4) < 0) { perror("listen"); return 1; }
        printf("LOSSY_SERVER_READY\n"); fflush(stdout);
        int c = accept(s, NULL, NULL);
        if (c < 0) { perror("accept"); return 1; }
        char buf[16384]; int got = 0; unsigned int sum = 0;
        while (got < bytes) {
            ssize_t r = read(c, buf, sizeof(buf));
            if (r <= 0) break;
            for (ssize_t i = 0; i < r; i++) sum += (unsigned char)buf[i];
            got += (int)r;
        }
        write(c, &sum, sizeof(sum));
        close(c); close(s);
        printf("LOSSY_SERVER_DONE got=%d sum=%u\n", got, sum);
        return got == bytes ? 0 : 1;
    } else {
        int s = socket(AF_INET, SOCK_STREAM, 0);
        struct sockaddr_in sa = {.sin_family = AF_INET, .sin_port = htons(5001)};
        inet_pton(AF_INET, "192.0.2.1", &sa.sin_addr);
        for (int i = 0; i < 40; i++) {
            if (connect(s, (struct sockaddr *)&sa, sizeof(sa)) == 0) break;
            usleep(100000);
            if (i == 39) { perror("connect"); return 1; }
        }
        double t0 = now_ms();
        char buf[16384]; unsigned int want = 0;
        for (int i = 0; i < (int)sizeof(buf); i++) buf[i] = (char)(i & 0xff);
        int left = bytes;
        while (left > 0) {
            int n = left > (int)sizeof(buf) ? (int)sizeof(buf) : left;
            ssize_t w = write(s, buf, n);
            if (w <= 0) { perror("write"); return 1; }
            for (ssize_t i = 0; i < w; i++) want += (unsigned char)buf[i];
            left -= (int)w;
        }
        unsigned int got_sum = 0;
        if (read(s, &got_sum, sizeof(got_sum)) != sizeof(got_sum)) { perror("ack"); return 1; }
        double dt = now_ms() - t0;
        close(s);
        printf("LOSSY_CLIENT_DONE bytes=%d dt_ms=%.1f sum_ok=%d\n", bytes, dt, got_sum == want);
        return got_sum == want ? 0 : 1;
    }
}
EOF
"$CC_MUSL" -O2 -static -o "$WORK/bin/lossy_xfer" "$OUT/lossy_xfer.c"

cat > "$WORK/lossy.sh" <<'EOF'
#!/bin/sh
/bin/busybox --install -s /bin 2>/dev/null
mount -t proc proc /proc; mount -t sysfs sysfs /sys; mount -t tmpfs tmpfs /tmp
role=a; kb=512
for w in $(cat /proc/cmdline); do
  case "$w" in
    lossy.role=*) role=${w#lossy.role=} ;;
    lossy.kb=*)   kb=${w#lossy.kb=} ;;
  esac
done
ip link set lo up; ip link set eth0 up
if [ "$role" = "a" ]; then
  ip addr add 192.0.2.1/24 dev eth0
  /bin/lossy_xfer server "$kb"
else
  ip addr add 192.0.2.2/24 dev eth0
  /bin/lossy_xfer client "$kb"
fi
rc=$?
echo "LOSSY_EXIT role=$role rc=$rc"
dmesg | grep -E "Panic|Oops|BUG:|WARNING:" || echo "LOSSY_DMESG_CLEAN"
sync
poweroff -f
EOF
chmod +x "$WORK/lossy.sh"
(cd "$WORK" && find . | cpio -o -H newc --quiet | gzip -9) > "$OUT/lossy.cpio.gz"

read -r PA PXA PB PXB < <(python3 - <<'PY'
import socket
ps = []
for _ in range(4):
    s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    s.bind(("127.0.0.1", 0))
    ps.append(s)
print(" ".join(str(s.getsockname()[1]) for s in ps))
PY
)

python3 - "$PA" "$PXA" "$PB" "$PXB" "$DROP_PCT" "$DELAY_MS" > "$OUT/relay.log" 2>&1 <<'PY' &
import heapq, random, select, socket, sys, time
pa, pxa, pb, pxb = map(int, sys.argv[1:5])
drop_pct = float(sys.argv[5]) / 100.0
delay_s = float(sys.argv[6]) / 1000.0
rng = random.Random(20261124)
sa = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); sa.bind(("127.0.0.1", pxa))
sb = socket.socket(socket.AF_INET, socket.SOCK_DGRAM); sb.bind(("127.0.0.1", pxb))
q = []; seq = 0; drops = 0; fwd = 0
try:
    while True:
        now = time.monotonic()
        tmo = max(0.001, q[0][0] - now) if q else 0.05
        r, _, _ = select.select([sa, sb], [], [], tmo)
        now = time.monotonic()
        for s in r:
            data, _ = s.recvfrom(65536)
            dst_s, dst_p = (sb, pb) if s is sa else (sa, pa)
            if rng.random() < drop_pct:
                drops += 1
                continue
            seq += 1
            heapq.heappush(q, (now + delay_s, seq, dst_s, dst_p, data))
        while q and q[0][0] <= now:
            _, _, dst_s, dst_p, data = heapq.heappop(q)
            dst_s.sendto(data, ("127.0.0.1", dst_p))
            fwd += 1
except KeyboardInterrupt:
    pass
print(f"RELAY_STATS fwd={fwd} drops={drops}")
PY
RELAY_PID=$!
trap 'kill $RELAY_PID 2>/dev/null || true' EXIT

echo "=== stress-net-lossy: drop=${DROP_PCT}% delay=${DELAY_MS}ms payload=${BYTES_KB}KiB ==="
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M virt,accel=hvf -cpu host -smp 2 -m 1024 \
  -kernel "$IMG_A" -initrd "$OUT/lossy.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/lossy.sh lossy.role=a lossy.kb=$BYTES_KB panic=-1" \
  -netdev "dgram,id=n0,local.type=inet,local.host=127.0.0.1,local.port=$PA,remote.type=inet,remote.host=127.0.0.1,remote.port=$PXA" \
  -device virtio-net-pci,netdev=n0,mac=02:00:00:00:04:01 \
  -nographic -no-reboot </dev/null > "$OUT/guest_a.log" 2>&1 &
PA_PID=$!

for _ in $(seq 1 120); do
  grep -a -q "LOSSY_SERVER_READY" "$OUT/guest_a.log" 2>/dev/null && break
  kill -0 "$PA_PID" 2>/dev/null || break
  sleep 0.5
done

rc_b=0
timeout "$TIMEOUT_S" qemu-system-aarch64 \
  -M virt,accel=hvf -cpu host -smp 2 -m 1024 \
  -kernel "$IMG_B" -initrd "$OUT/lossy.cpio.gz" \
  -append "console=ttyAMA0 earlycon=pl011,0x9000000 rdinit=/lossy.sh lossy.role=b lossy.kb=$BYTES_KB panic=-1" \
  -netdev "dgram,id=n0,local.type=inet,local.host=127.0.0.1,local.port=$PB,remote.type=inet,remote.host=127.0.0.1,remote.port=$PXB" \
  -device virtio-net-pci,netdev=n0,mac=02:00:00:00:04:02 \
  -nographic -no-reboot </dev/null > "$OUT/guest_b.log" 2>&1 || rc_b=$?

rc_a=0
wait "$PA_PID" || rc_a=$?
kill -TERM "$RELAY_PID" 2>/dev/null || true
wait "$RELAY_PID" 2>/dev/null || true

grep -a -E "LOSSY_|RELAY_STATS" "$OUT/guest_a.log" "$OUT/guest_b.log" "$OUT/relay.log" || true
if [ "$rc_a" -ne 0 ] || [ "$rc_b" -ne 0 ] \
   || ! grep -a -q "LOSSY_EXIT role=a rc=0" "$OUT/guest_a.log" \
   || ! grep -a -q "LOSSY_EXIT role=b rc=0" "$OUT/guest_b.log"; then
  echo "FAIL - stress-net-lossy failed (rc_a=$rc_a rc_b=$rc_b, logs in $OUT)" >&2
  exit 1
fi
echo "STRESS_NET_LOSSY_CLEAN"
