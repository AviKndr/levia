#!/usr/bin/env bash
# Prepare standalone VM oracle assets in .build/vm (or $LEVIA_OUT_DIR) with zero
# dependency on external sibling repositories:
#   - stock-linux-7.3-arm64.Image  (Stock Linux 7.3 LTS differential oracle kernel)
#   - android17-6.18-arm64.Image   (Android 17 GKI 6.18 kernel + android17-modules/)
#   - test-initramfs.cpio.gz       (compact arm64 busybox + glibc + iproute2 + e2fsprogs initrd)
#   - sysroot-lib/                 (matching glibc/libstdc++/libgcc runtime libraries)
#   - avos-nixos-desktop.ext4      (copied from Nix builder cache if present and not --minimal)
#
# Usage:
#   tools/prepare-vm-assets.sh [--minimal] [--force-initrd]
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
OUT_DIR="${LEVIA_OUT_DIR:-$REPO_ROOT/.build/vm}"
MINIMAL=0
FORCE_INITRD=0

while [ $# -gt 0 ]; do
  case "$1" in
    --minimal) MINIMAL=1 ;;
    --force-initrd) FORCE_INITRD=1 ;;
    -h|--help)
      sed -n '2,12p' "$0"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 1
      ;;
  esac
  shift
done

mkdir -p "$OUT_DIR"

ensure_builder() {
  if ! docker info >/dev/null 2>&1; then
    docker context use colima >/dev/null 2>&1 || true
    if ! docker info >/dev/null 2>&1; then
      colima start >/dev/null
      docker context use colima >/dev/null 2>&1 || true
    fi
  fi

  local cand="${LEVIA_NIX_BUILDER:-}"
  if [ -n "$cand" ]; then
    if [ "$(docker inspect -f '{{.State.Running}}' "$cand" 2>/dev/null || true)" != "true" ]; then
      docker start "$cand" >/dev/null 2>&1 || true
    fi
    echo "$cand"
    return 0
  fi

  for name in avos-nix-builder levia-nix-builder; do
    if docker ps -a --format '{{.Names}}' | grep -qx "$name"; then
      if [ "$(docker inspect -f '{{.State.Running}}' "$name" 2>/dev/null || true)" != "true" ]; then
        docker start "$name" >/dev/null
      fi
      echo "$name"
      return 0
    fi
  done

  docker run -d \
    --name levia-nix-builder \
    docker.io/nixos/nix:latest \
    sleep infinity >/dev/null
  echo "levia-nix-builder"
}

BUILDER="$(ensure_builder)"
echo "[prepare-vm-assets] Using Nix builder container: $BUILDER -> $OUT_DIR"

# 1. Stock Linux 7.3 arm64 kernel Image (plus optional legacy 6.18 if present)
STOCK73_OUT="$OUT_DIR/stock-linux-7.3-arm64.Image"
if [ ! -s "$STOCK73_OUT" ]; then
  STOCK73_STORE_PATH="$(docker exec "$BUILDER" sh -c 'ls -1 /nix/store/*-linux-7.3.*/Image 2>/dev/null | head -n 1' || true)"
  if [ -z "$STOCK73_STORE_PATH" ]; then
    echo "[prepare-vm-assets] Building/fetching nixpkgs#linux_7_3 in $BUILDER..."
    STOCK73_STORE_PATH="$(docker exec "$BUILDER" sh -eu -c '
      nix --extra-experimental-features "nix-command flakes" build --no-link --print-out-paths nixpkgs#linux_7_3
    ' | head -n 1)/Image"
  fi
  echo "[prepare-vm-assets] Copying stock 7.3 oracle kernel from $STOCK73_STORE_PATH"
  docker cp "$BUILDER:$STOCK73_STORE_PATH" "$STOCK73_OUT.tmp"
  chmod 0644 "$STOCK73_OUT.tmp"
  mv -f "$STOCK73_OUT.tmp" "$STOCK73_OUT"
fi
# Ensure linux_7_3 modules are also realized in the Nix builder store for overlay.ko
docker exec "$BUILDER" sh -c 'ls -d /nix/store/*-linux-7.3.*-modules >/dev/null 2>&1 || nix --extra-experimental-features "nix-command flakes" build --no-link nixpkgs#linux_7_3.modules' >/dev/null 2>&1 || true

# 1b. Android 17 GKI 6.18 arm64 kernel Image + VirtIO/Android .ko modules
A17_IMG="$OUT_DIR/android17-6.18-arm64.Image"
A17_MOD_DIR="$OUT_DIR/android17-modules"
A17_REF="refs/heads/android17-qpr2-release"
if [ ! -s "$A17_IMG" ]; then
  echo "[prepare-vm-assets] Fetching Android 17 GKI kernel-6.18-gz ($A17_REF)..."
  curl -fsSL "https://android.googlesource.com/kernel/prebuilts/6.18/arm64/+/${A17_REF}/kernel-6.18-gz?format=TEXT" \
    | base64 -d | gzip -dc > "$A17_IMG.tmp"
  chmod 0644 "$A17_IMG.tmp"
  mv -f "$A17_IMG.tmp" "$A17_IMG"
fi
mkdir -p "$A17_MOD_DIR"
A17_CORE_MODS="virtio_pci_modern_dev.ko virtio_pci_legacy_dev.ko virtio_pci.ko virtio_blk.ko virtio_console.ko virtio_balloon.ko vmw_vsock_virtio_transport.ko rust_binder.ko zsmalloc.ko zram.ko"
for m in $A17_CORE_MODS; do
  if [ ! -s "$A17_MOD_DIR/$m" ]; then
    curl -fsSL "https://android.googlesource.com/kernel/prebuilts/6.18/arm64/+/${A17_REF}/$m?format=TEXT" \
      | base64 -d > "$A17_MOD_DIR/$m.tmp"
    mv -f "$A17_MOD_DIR/$m.tmp" "$A17_MOD_DIR/$m"
  fi
done
A17_VDEV_MODS="virtio_dma_buf.ko virtio-rng.ko virtio_mmio.ko virtio_net.ko virtio-gpu.ko virtio_input.ko virtio_snd.ko nd_virtio.ko failover.ko net_failover.ko drm_dma_helper.ko system_heap.ko goldfish_pipe.ko goldfish_address_space.ko goldfish_sync.ko goldfish_battery.ko"
for m in $A17_VDEV_MODS; do
  if [ ! -s "$A17_MOD_DIR/$m" ]; then
    curl -fsSL "https://android.googlesource.com/kernel/prebuilts/common-modules/virtual-device/6.18/arm64/+/${A17_REF}/$m?format=TEXT" \
      | base64 -d > "$A17_MOD_DIR/$m.tmp"
    mv -f "$A17_MOD_DIR/$m.tmp" "$A17_MOD_DIR/$m"
  fi
done

# 2. Optional NixOS desktop rootfs (if already built inside builder)
if [ "$MINIMAL" -eq 0 ] && [ ! -s "$OUT_DIR/avos-nixos-desktop.ext4" ]; then
  if docker exec "$BUILDER" sh -c 'test -e /tmp/result-desktop'; then
    echo "[prepare-vm-assets] Copying cached avos-nixos-desktop.ext4..."
    docker cp -L "$BUILDER:/tmp/result-desktop" "$OUT_DIR/avos-nixos-desktop.ext4.tmp"
    chmod 0644 "$OUT_DIR/avos-nixos-desktop.ext4.tmp"
    mv -f "$OUT_DIR/avos-nixos-desktop.ext4.tmp" "$OUT_DIR/avos-nixos-desktop.ext4"
  fi
fi

# 3. Compact arm64 test-initramfs.cpio.gz + sysroot-lib/
INITRD_OUT="$OUT_DIR/test-initramfs.cpio.gz"
SYSROOT_LIB="$OUT_DIR/sysroot-lib"
if [ "$FORCE_INITRD" -eq 1 ] || [ ! -s "$INITRD_OUT" ] || [ ! -d "$SYSROOT_LIB" ]; then
  echo "[prepare-vm-assets] Building test-initramfs.cpio.gz and sysroot-lib/..."
  docker exec -i "$BUILDER" sh -eu <<'EOS'
WORK="/tmp/levia-initrd-build"
rm -rf "$WORK"
mkdir -p "$WORK/root"/{bin,sbin,lib,etc,proc,sys,dev,tmp,run,mnt/suites,mnt/disk,mnt/scratch,root}
chmod 1777 "$WORK/root/tmp"

BUSYBOX=$(ls -1 /nix/store/*-busybox-1.37.*/bin/busybox /nix/store/*-busybox-*/bin/busybox 2>/dev/null | head -n 1)
COREUTILS_DIR=$(ls -1d /nix/store/*-coreutils-9.*/bin /nix/store/*-coreutils-full-9.*/bin 2>/dev/null | head -n 1)
MOUNT_BIN=$(ls -1 /nix/store/*-util-linux-*-mount/bin/mount 2>/dev/null | head -n 1 || true)
UMOUNT_BIN=$(ls -1 /nix/store/*-util-linux-*-mount/bin/umount 2>/dev/null | head -n 1 || true)
DMESG_BIN=$(ls -1 /nix/store/*-util-linux-*-bin/bin/dmesg 2>/dev/null | head -n 1 || true)
UNSHARE_BIN=$(ls -1 /nix/store/*-util-linux-*-bin/bin/unshare 2>/dev/null | head -n 1 || true)
SETSID_BIN=$(ls -1 /nix/store/*-util-linux-*-bin/bin/setsid 2>/dev/null | head -n 1 || true)
GREP_BIN=$(ls -1 /nix/store/*-gnugrep-*/bin/grep 2>/dev/null | head -n 1 || true)
SED_BIN=$(ls -1 /nix/store/*-gnused-*/bin/sed 2>/dev/null | head -n 1 || true)
IP_BIN=$(ls -1 /nix/store/*-iproute2-*/bin/ip 2>/dev/null | head -n 1 || true)
MKE2FS_BIN=$(ls -1 /nix/store/*-e2fsprogs-*-bin/bin/mke2fs 2>/dev/null | head -n 1 || true)
E2FSCK_BIN=$(ls -1 /nix/store/*-e2fsprogs-*-bin/bin/e2fsck 2>/dev/null | head -n 1 || true)
GCC_WRAP=$(ls -1d /nix/store/*-gcc-wrapper-16.*/bin /nix/store/*-gcc-wrapper-*/bin 2>/dev/null | head -n 1)
PATCHELF=$(ls -1 /nix/store/*-patchelf-*/bin/patchelf 2>/dev/null | head -n 1)
GLIBC_DIR=$(ls -1d /nix/store/*-glibc-2.*/lib 2>/dev/null | head -n 1)
GCC_LIB_DIR=$(ls -1d /nix/store/*-gcc-*-lib/lib 2>/dev/null | head -n 1 || true)
CPIO_BIN=$(ls -1 /nix/store/*-cpio-*/bin/cpio 2>/dev/null | head -n 1 || command -v cpio)
GZIP_BIN=$(ls -1 /nix/store/*-gzip-*/bin/gzip 2>/dev/null | head -n 1 || command -v gzip)
LDD_BIN=$(ls -1 /nix/store/*-glibc-2.*-bin/bin/ldd 2>/dev/null | head -n 1)
FIND_BIN=$(ls -1 /nix/store/*-findutils-*/bin/find 2>/dev/null | head -n 1 || command -v find)

cp -L "$BUSYBOX" "$WORK/root/bin/busybox"
chmod 0755 "$WORK/root/bin/busybox"
ln -sf busybox "$WORK/root/bin/sh"

# Copy runtime libs needed by glibc/C++ binaries and tools
mkdir -p "$WORK/sysroot-lib"
copy_lib_dir() {
  local src="$1"
  [ -d "$src" ] || return 0
  for f in ld-linux-aarch64.so.1 libc.so.6 libm.so.6 libpthread.so.0 librt.so.1 \
           libdl.so.2 libresolv.so.2 libnss_files.so.2 libnss_dns.so.2 \
           libstdc++.so.6 libgcc_s.so.1 libatomic.so.1; do
    if [ -e "$src/$f" ]; then
      cp -fL "$src/$f" "$WORK/root/lib/$f"
      chmod 0755 "$WORK/root/lib/$f"
    fi
  done
}
copy_lib_dir "$GLIBC_DIR"
copy_lib_dir "$GCC_LIB_DIR"

collect_deps() {
  local bin="$1"
  [ -x "$bin" ] || return 0
  "$LDD_BIN" "$bin" 2>/dev/null | while read -r col1 col2 col3 _rest; do
    local dep=""
    if [ "$col2" = "=>" ]; then
      case "$col3" in /*) dep="$col3" ;; esac
    else
      case "$col1" in /*) dep="$col1" ;; esac
    fi
    [ -n "$dep" ] && [ -e "$dep" ] || continue
    local bname
    bname="$(basename "$dep")"
    if [ ! -e "$WORK/root/lib/$bname" ]; then
      cp -fL "$dep" "$WORK/root/lib/$bname"
      chmod 0755 "$WORK/root/lib/$bname"
    fi
  done
}

# Install multicall coreutils + symlinks
if [ -n "$COREUTILS_DIR" ] && [ -x "$COREUTILS_DIR/coreutils" ]; then
  cp -fL "$COREUTILS_DIR/coreutils" "$WORK/root/bin/coreutils"
  chmod 0755 "$WORK/root/bin/coreutils"
  collect_deps "$COREUTILS_DIR/coreutils"
  "$PATCHELF" --set-interpreter /lib/ld-linux-aarch64.so.1 --set-rpath /lib "$WORK/root/bin/coreutils"
  for link in "$COREUTILS_DIR"/*; do
    lname="$(basename "$link")"
    case "$lname" in
      coreutils|sh|busybox) ;;
      *) ln -sf coreutils "$WORK/root/bin/$lname" ;;
    esac
  done
fi

install_bin() {
  local dst="$1"
  local src="$2"
  [ -n "$src" ] && [ -x "$src" ] || return 0
  cp -fL "$src" "$dst"
  chmod 0755 "$dst"
  collect_deps "$src"
  "$PATCHELF" --set-interpreter /lib/ld-linux-aarch64.so.1 --set-rpath /lib "$dst"
}

install_bin "$WORK/root/bin/mount" "$MOUNT_BIN"
install_bin "$WORK/root/bin/umount" "$UMOUNT_BIN"
install_bin "$WORK/root/bin/dmesg" "$DMESG_BIN"
install_bin "$WORK/root/bin/unshare" "$UNSHARE_BIN"
install_bin "$WORK/root/bin/setsid" "$SETSID_BIN"
install_bin "$WORK/root/bin/grep" "$GREP_BIN"
install_bin "$WORK/root/bin/sed" "$SED_BIN"
install_bin "$WORK/root/sbin/ip" "$IP_BIN"
install_bin "$WORK/root/sbin/mke2fs" "$MKE2FS_BIN"
install_bin "$WORK/root/sbin/e2fsck" "$E2FSCK_BIN"

KMOD_BIN=$(ls -1 /nix/store/*-kmod-*/bin/kmod 2>/dev/null | head -n 1 || true)
if [ -n "$KMOD_BIN" ] && [ -x "$KMOD_BIN" ]; then
  install_bin "$WORK/root/sbin/kmod" "$KMOD_BIN"
  ln -sf kmod "$WORK/root/sbin/insmod"
fi
OVL73_KO=$(ls -1 /nix/store/*-linux-7.3.*-modules/lib/modules/*/kernel/fs/overlayfs/overlay.ko* 2>/dev/null | head -n 1 || true)
OVL618_KO=$(ls -1 /nix/store/*-linux-6.18.*-modules/lib/modules/*/kernel/fs/overlayfs/overlay.ko* 2>/dev/null | head -n 1 || true)
extract_ko() {
  local src="$1"
  local dst="$2"
  [ -n "$src" ] && [ -e "$src" ] || return 0
  mkdir -p "$(dirname "$dst")"
  case "$src" in
    *.xz) nix --extra-experimental-features "nix-command flakes" shell nixpkgs#xz -c xz -dc "$src" > "$dst" ;;
    *.zst) nix --extra-experimental-features "nix-command flakes" shell nixpkgs#zstd -c zstd -dc "$src" > "$dst" ;;
    *) cp -fL "$src" "$dst" ;;
  esac
}
extract_ko "$OVL73_KO" "$WORK/root/lib/modules/7.3/overlay.ko"
extract_ko "$OVL618_KO" "$WORK/root/lib/modules/6.18/overlay.ko"
if [ -s "$WORK/root/lib/modules/7.3/overlay.ko" ]; then
  cp -f "$WORK/root/lib/modules/7.3/overlay.ko" "$WORK/root/lib/modules/overlay.ko"
elif [ -s "$WORK/root/lib/modules/6.18/overlay.ko" ]; then
  cp -f "$WORK/root/lib/modules/6.18/overlay.ko" "$WORK/root/lib/modules/overlay.ko"
fi

# Tiny native poweroff helper so `poweroff -f` never depends on busybox applets
cat > "$WORK/poweroff.c" <<'EOF'
#include <sys/reboot.h>
#include <unistd.h>
int main(void) {
    sync();
    reboot(RB_POWER_OFF);
    return 1;
}
EOF
"$GCC_WRAP/gcc" -O2 "$WORK/poweroff.c" -o "$WORK/root/sbin/poweroff"
"$PATCHELF" --set-interpreter /lib/ld-linux-aarch64.so.1 --set-rpath /lib "$WORK/root/sbin/poweroff"
chmod 0755 "$WORK/root/sbin/poweroff"

for so in "$WORK/root/lib"/*.so*; do
  [ -e "$so" ] || continue
  case "$(basename "$so")" in
    ld-linux-aarch64.so.1) ;;
    *) "$PATCHELF" --set-rpath /lib "$so" 2>/dev/null || true ;;
  esac
done

cp -a "$WORK/root/lib/." "$WORK/sysroot-lib/"

cat > "$WORK/root/etc/passwd" <<'EOF'
root:x:0:0:root:/root:/bin/sh
nobody:x:65534:65534:nobody:/tmp:/bin/sh
EOF
cat > "$WORK/root/etc/group" <<'EOF'
root:x:0:
nogroup:x:65534:
EOF
cat > "$WORK/root/etc/hosts" <<'EOF'
127.0.0.1 localhost
::1 localhost
EOF
cat > "$WORK/root/etc/nsswitch.conf" <<'EOF'
hosts: files dns
EOF

cat > "$WORK/root/init" <<'EOF'
#!/bin/sh
export PATH=/bin:/sbin:/usr/bin:/usr/sbin
mkdir -p /proc /sys /dev /tmp /run /mnt/suites /mnt/disk /mnt/scratch
mount -t proc proc /proc 2>/dev/null || true
mount -t sysfs sysfs /sys 2>/dev/null || true
mount -t devtmpfs devtmpfs /dev 2>/dev/null || true
mount -t tmpfs tmpfs /tmp 2>/dev/null || true
mkdir -p /dev/shm && mount -t tmpfs -o mode=1777 tmpfs /dev/shm 2>/dev/null || true
mkdir -p /dev/pts && mount -t devpts devpts /dev/pts 2>/dev/null || true
mkdir -p /dev/mqueue && mount -t mqueue mqueue /dev/mqueue 2>/dev/null || true
mkdir -p /sys/fs/cgroup && mount -t cgroup2 cgroup2 /sys/fs/cgroup 2>/dev/null || true
mount -t tracefs tracefs /sys/kernel/tracing 2>/dev/null || true

if [ -e /autorun.sh ]; then
  sh /autorun.sh
  rc=$?
  echo "LEVIA_AUTORUN_RC=$rc"
  sync
  /sbin/poweroff -f
fi

echo "LEVIA_TEST_INITRD_READY"
if grep -q "levia.poweroff=1" /proc/cmdline 2>/dev/null; then
  /sbin/poweroff -f
fi
exec /bin/sh
EOF
chmod 0755 "$WORK/root/init"

(cd "$WORK/root" && "$FIND_BIN" . | "$CPIO_BIN" -o -H newc --quiet | "$GZIP_BIN" -1) > "$WORK/test-initramfs.cpio.gz"
EOS

  docker cp "$BUILDER:/tmp/levia-initrd-build/test-initramfs.cpio.gz" "$INITRD_OUT.tmp"
  mv -f "$INITRD_OUT.tmp" "$INITRD_OUT"
  rm -rf "$SYSROOT_LIB.tmp"
  docker cp "$BUILDER:/tmp/levia-initrd-build/sysroot-lib" "$SYSROOT_LIB.tmp"
  rm -rf "$SYSROOT_LIB"
  mv -f "$SYSROOT_LIB.tmp" "$SYSROOT_LIB"
  docker exec "$BUILDER" rm -rf /tmp/levia-initrd-build
fi

ls -lh "$STOCK73_OUT" "$A17_IMG" "$INITRD_OUT"
ls -ld "$SYSROOT_LIB" "$A17_MOD_DIR"
