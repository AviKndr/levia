#!/bin/bash
# M5, Lane B's exit, end to end: the Rust image mounts a copy of the
# harness's disk.ext4, reads /mnt/disk/HELLO, writes and syncs; then e2fsck
# judges the image on the host, and the C kernel boots on the SAME image,
# mounts it and checksums what the Rust kernel wrote. The expected checksum
# is computed here, independently, from the pattern's definition.
#
#   tools/m5-verify.sh [RUST_IMAGE] [C_IMAGE] [C_INITRD]
set -eu
HERE="$(cd "$(dirname "$0")" && pwd)"
KTREE="$(cd "$HERE/.." && pwd)"
VM="${VM_DIR:-${LEVIA_OUT_DIR:-$KTREE/.build/vm}}"
BB="$(cd "$KTREE" && bazel info bazel-bin 2>/dev/null || echo "$KTREE/bazel-bin")"
RUST_IMAGE="${1:-$BB/levia_kernel/image/Image}"
C_IMAGE="${2:-$([ -f "$VM/stock-linux-7.3-arm64.Image" ] && echo "$VM/stock-linux-7.3-arm64.Image" || echo "$VM/stock-linux-6.18-arm64.Image")}"
C_INITRD="${3:-$VM/test-initramfs.cpio.gz}"
E2FSCK="${E2FSCK:-$(command -v e2fsck || echo /opt/homebrew/opt/e2fsprogs/sbin/e2fsck)}"
MKE2FS="${MKE2FS:-$(command -v mke2fs || echo /opt/homebrew/opt/e2fsprogs/sbin/mke2fs)}"
[ ! -x "$E2FSCK" ] && [ -x /opt/homebrew/bin/e2fsck ] && E2FSCK=/opt/homebrew/bin/e2fsck
[ ! -x "$MKE2FS" ] && [ -x /opt/homebrew/bin/mke2fs ] && MKE2FS=/opt/homebrew/bin/mke2fs
ACCEL="${ACCEL:-hvf}"; CPU=host; [ "$ACCEL" = tcg ] && CPU=max,pauth-impdef=on
WORK="$(mktemp -d)"; trap 'rm -rf "$WORK"' EXIT

mkdir -p "$WORK/seed"
printf 'hello-from-ext4-on-virtio-blk\n' > "$WORK/seed/HELLO"
"$MKE2FS" -q -t ext4 -d "$WORK/seed" -O ^orphan_file "$WORK/disk.ext4" 32M

echo "== 1. the Rust kernel writes ($ACCEL)"
timeout 300 qemu-system-aarch64 -M virt,accel=$ACCEL -cpu $CPU -smp 4 -m 2048 -kernel "$RUST_IMAGE" \
  -drive file="$WORK/disk.ext4",format=raw,if=none,id=d0 \
  -device virtio-blk-pci,drive=d0 -nographic -no-reboot </dev/null > "$WORK/rust.log" 2>&1 || true
grep -E 'HELLO|wrote a|remount|^PASS=' "$WORK/rust.log" | sed 's/^/   /'
python3 - "$HERE" "$WORK/rust.log" <<'PY'
import pathlib, sys
sys.path.insert(0, sys.argv[1])
import console_health

lines = pathlib.Path(sys.argv[2]).read_text(errors="replace").splitlines()
if "[PASS] lockdep: the inverted pair B -> A was caught" not in "\n".join(lines) or \
   "[PASS] lockdep: sleeping under a spinlock reported" not in "\n".join(lines):
    print("FAIL: expected deliberate lockdep selftest PASS lines missing", file=sys.stderr)
    sys.exit(1)

circ_skipped = 0
sleep_skipped = 0
filtered = []
for i, line in enumerate(lines):
    nxt = lines[i + 1] if i + 1 < len(lines) else ""
    tail = "\n".join(lines[i : i + 6])
    if (
        circ_skipped == 0
        and "WARNING: possible circular locking dependency detected" in line
        and ("lock class m4_lock_a" in nxt or "lock class m4_lock_b" in nxt)
    ):
        circ_skipped += 1
        continue
    if (
        sleep_skipped == 0
        and "BUG: sleeping function called from invalid context: msleep " in line
        and "[PASS] lockdep: sleeping under a spinlock reported" in tail
    ):
        sleep_skipped += 1
        continue
    if line.strip().startswith("[PASS] lockdep: "):
        continue
    filtered.append(line)

hits = console_health.scan_text("\n".join(filtered))
if hits:
    print(console_health.format_findings(hits, sys.argv[2]), file=sys.stderr)
    sys.exit(1)
PY
grep -q 'AVOS_M4_TEST_RESULT: ALL PASS' "$WORK/rust.log" || { echo "FAIL: the Rust kernel's own checks did not all pass"; exit 1; }

echo "== 2. e2fsck -fn on the image the Rust kernel left"
if "$E2FSCK" -fn "$WORK/disk.ext4" > "$WORK/fsck.log" 2>&1; then
  echo "   clean: $(tail -1 "$WORK/fsck.log")"
else
  echo "FAIL: e2fsck found problems:"; sed 's/^/   /' "$WORK/fsck.log"; exit 1
fi

echo "== 3. the C kernel mounts the same image"
want=$(python3 -c "import hashlib; print(hashlib.md5(bytes(((31*i+7)&0xff) for i in range(200000))).hexdigest())")
mkdir -p "$WORK/c_ovl"
cat > "$WORK/c_ovl/autorun.sh" <<'CMDS'
#!/bin/sh
mkdir -p /mnt/disk
mount -t ext4 /dev/vda /mnt/disk && echo C_MOUNT_OK
echo "C_MD5 $(md5sum /mnt/disk/RUST-M5 | cut -d' ' -f1)"
echo "C_NOTE $(cat /mnt/disk/RUST-M5.txt)"
echo "C_FILES $(ls /mnt/disk/rust-m5 | wc -l) $(cat /mnt/disk/rust-m5/f07)"
echo "C_HELLO $(cat /mnt/disk/HELLO)"
dmesg | grep -iE 'ext4|checksum|corrupt' | sed 's/^/C_DMESG /'
umount /mnt/disk && echo C_UMOUNT_OK
exit 0
CMDS
chmod +x "$WORK/c_ovl/autorun.sh"
( cd "$WORK/c_ovl" && find autorun.sh | cpio -o -H newc --quiet | gzip -1 ) > "$WORK/c_ovl.cpio.gz"
cat "$C_INITRD" "$WORK/c_ovl.cpio.gz" > "$WORK/c_initrd.cpio.gz"
timeout 120 qemu-system-aarch64 -M virt,accel=$ACCEL -cpu $CPU -smp 2 -m 2048 -kernel "$C_IMAGE" \
  -initrd "$WORK/c_initrd.cpio.gz" -append "console=ttyAMA0 rdinit=/init panic=-1" \
  -drive file="$WORK/disk.ext4",format=raw,if=none,id=d0 -device virtio-blk-pci,drive=d0 \
  -nographic -no-reboot </dev/null > "$WORK/c.log" 2>&1 || true
python3 "$HERE/console_health.py" "$WORK/c.log"
tr -d '\r' < "$WORK/c.log" | grep -E '^(C_|\[.*EXT4)' | sed 's/^/   /'
got=$(tr -d '\r' < "$WORK/c.log" | sed -n 's/^C_MD5 //p' | head -1)
bad=0
grep -q '^C_MOUNT_OK' <(tr -d '\r' < "$WORK/c.log") || { echo "FAIL: the C kernel did not mount it"; bad=1; }
[ "$got" = "$want" ] && echo "   md5 matches the pattern's: $want" || { echo "FAIL: md5 $got, expected $want"; bad=1; }
grep -q '^C_FILES 50 file 7' <(tr -d '\r' < "$WORK/c.log") || { echo "FAIL: the 50-file directory"; bad=1; }
grep -qiE 'C_DMESG.*(checksum|corrupt|error)' <(tr -d '\r' < "$WORK/c.log") && { echo "FAIL: the C kernel complained"; bad=1; }
"$E2FSCK" -fn "$WORK/disk.ext4" > /dev/null 2>&1 && echo "   e2fsck still clean after the C kernel's mount" || { echo "FAIL: e2fsck after the C mount"; bad=1; }
[ $bad = 0 ] && echo "M5-LANE-B: PASS" || { echo "M5-LANE-B: FAIL"; exit 1; }
