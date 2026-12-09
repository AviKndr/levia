#!/usr/bin/env python3
"""Build reproducible QEMU virt ARM64 Android 17 distros:
  1. levia-android17-cocoon : Android 17 userland + CocoonFE Home + Cromite (for levia_kernel)
  2. lineage24-android17    : LineageOS 24 (odin3) userland + identical pure-VirtIO vendor/apps (for Android 17 GKI 6.18)

Creates writable ext4 overlays, userdata (with pre-staged APKs), metadata, and
stage-1 switch_root initrds under .build/android17/distros/<name>/.
"""
from __future__ import annotations

import argparse
import json
import os
import shutil
import subprocess
import sys
import tempfile

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
VM_OUT = os.environ.get("LEVIA_OUT_DIR", os.path.join(REPO_ROOT, ".build", "vm"))
A17_BUILD = os.path.join(REPO_ROOT, ".build", "android17")
MKE2FS = "/opt/homebrew/opt/e2fsprogs/sbin/mke2fs"
E2FSCK = "/opt/homebrew/opt/e2fsprogs/sbin/e2fsck"
RESIZE2FS = "/opt/homebrew/opt/e2fsprogs/sbin/resize2fs"
DEBUGFS = "/opt/homebrew/opt/e2fsprogs/sbin/debugfs"

A17_MOD_ORDER = [
    "virtio_pci_modern_dev.ko",
    "virtio_pci_legacy_dev.ko",
    "virtio_pci.ko",
    "virtio_blk.ko",
    "virtio_console.ko",
    "virtio_dma_buf.ko",
    "virtio-rng.ko",
    "failover.ko",
    "net_failover.ko",
    "virtio_net.ko",
    "drm_dma_helper.ko",
    "virtio-gpu.ko",
    "virtio_input.ko",
    "virtio_snd.ko",
    "system_heap.ko",
    "rust_binder.ko",
    "zsmalloc.ko",
    "zram.ko",
]

FSTAB_RANCHU_OVERRIDE = """# Levia / QEMU virt Android 17 fstab (system/vendor/product/system_ext pre-mounted in stage1)
/dev/block/vdf  /data      ext4  noatime,nosuid,nodev,errors=panic wait
/dev/block/vde  /metadata  ext4  noatime,nosuid,nodev              wait
/dev/block/zram0 none      swap  defaults                         zramsize=536870912
"""

INIT_RANCHU_OVERRIDE = """# Pure-VirtIO QEMU init configuration (zero Goldfish Pipe dependency)

on early-fs
    start vold

on fs
    mount_all /vendor/etc/fstab.ranchu --early

on late-fs
    mount_all /vendor/etc/fstab.ranchu --late

on early-init
    mount proc proc /proc remount hidepid=2,gid=3009

    setprop ro.config.low_ram ${ro.boot.config.low_ram:-false}
    setprop ro.hardware.gralloc ${ro.boot.hardware.gralloc:-minigbm}
    setprop ro.vendor.hwcomposer.mode ${ro.boot.hwc.mode:-guest}
    setprop ro.vendor.hwcomposer.display_finder_mode ${ro.boot.hwc.finder:-drm}
    setprop ro.hardware.vulkan ${ro.boot.hardware.vulkan:-pastel}
    setprop ro.hardware.egl ${ro.boot.hardwareegl:-angle}
    setprop debug.hwui.renderer ${ro.boot.debug.hwui.renderer:-skiagl}
    setprop debug.renderengine.backend ${ro.boot.debug.renderengine.backend:-skiaglthreaded}
    setprop debug.stagefright.ccodec ${ro.boot.debug.stagefright.ccodec:-4}
    setprop debug.sf.nobootanimation ${ro.boot.debug.sf.nobootanimation:-1}
    setprop debug.sf.disable_hwc_vds 1
    setprop dalvik.vm.heapsize ${ro.boot.dalvik.vm.heapsize:-256m}
    setprop vendor.qemu.dev.bootcomplete 0

    setprop service.adb.tcp.port 5555
    setprop persist.adb.tcp.port 5555
    setprop ro.adb.secure 0
    setprop persist.sys.usb.config adb

    write /sys/module/firmware_class/parameters/path /vendor/firmware

on init
    write /proc/sys/vm/page-cluster 0
    start hwservicemanager
    mkdir /dev/cpuctl/foreground
    mkdir /dev/cpuctl/background
    mkdir /dev/cpuctl/top-app
    mkdir /dev/cpuctl/rt
    chown system system /dev/cpuctl
    chown system system /dev/cpuctl/foreground
    chown system system /dev/cpuctl/background
    chown system system /dev/cpuctl/top-app
    chown system system /dev/cpuctl/rt

on post-fs-data
    mkdir /data/vendor/var 0755 root root
    mkdir /data/vendor/var/run 0755 root root
    mkdir /data/vendor/wifi 0771 wifi wifi
    mkdir /data/vendor/wifi/wpa 0770 wifi wifi
    mkdir /data/vendor/wifi/wpa/sockets 0770 wifi wifi
    mkdir /data/misc/adb 02750 system shell
    copy /vendor/etc/adb_keys /data/misc/adb/adb_keys
    chown system shell /data/misc/adb/adb_keys
    chmod 0640 /data/misc/adb/adb_keys

on boot
    chown root system /sys/power/wake_lock
    chown root system /sys/power/wake_unlock
    start levia-net
    restart adbd
    start levia-diag

on property:init.svc.netd=running
    start levia-net

on property:sys.boot_completed=1
    start levia-net
    start levia-provision

service vendor.graphics.allocator.ranchu /vendor/bin/hw/android.hardware.graphics.allocator-service.ranchu
    override
    disabled

service vendor.graphics.allocator /vendor/bin/hw/android.hardware.graphics.allocator-service.minigbm
    override
    class hal animation
    user system
    group graphics drmrpc
    capabilities SYS_NICE
    onrestart restart surfaceflinger
    task_profiles ServiceCapacityLow
    disabled

on property:ro.hardware.gralloc=minigbm
    stop vendor.graphics.allocator.ranchu
    start vendor.graphics.allocator

service levia-net /system/bin/sh /vendor/bin/levia-init.sh net
    class main
    user root
    group root inet net_admin net_raw
    seclabel u:r:su:s0
    oneshot

service levia-diag /system/bin/sh /vendor/bin/levia-init.sh diag
    class main
    user root
    group root system shell inet net_admin net_raw readproc
    seclabel u:r:su:s0
    oneshot

service levia-provision /system/bin/sh /vendor/bin/levia-init.sh provision
    class main
    user root
    group root system shell
    seclabel u:r:su:s0
    disabled
    oneshot
"""

LEVIA_INIT_SH = """#!/system/bin/sh
MODE="${1:-net}"

if [ "$MODE" = "net" ]; then
  /system/bin/ip link set lo up >/dev/null 2>&1 || true
  if /system/bin/ip link show eth0 >/dev/null 2>&1; then
    /system/bin/ip link set eth0 up >/dev/null 2>&1 || true
    /system/bin/ip addr replace 10.0.2.15/24 dev eth0 >/dev/null 2>&1 || true
    /system/bin/ip route replace default via 10.0.2.2 dev eth0 >/dev/null 2>&1 || true
    /system/bin/ip rule show | grep -q '^500:' || /system/bin/ip rule add pref 500 lookup main >/dev/null 2>&1 || true
  fi
  setprop net.dns1 10.0.2.3
  setprop levia.net.ready 1
  exit 0
fi

if [ "$MODE" = "diag" ]; then
  exit 0
fi

if [ "$MODE" = "provision" ]; then
  if [ -f /data/.levia_provisioned ]; then
    exit 0
  fi
  # Wait for PackageManager to answer cleanly
  i=0
  while [ $i -lt 90 ]; do
    if pm path android >/dev/null 2>&1; then
      break
    fi
    sleep 1
    i=$((i + 1))
  done

  mkdir -p /sdcard/Cocoon /sdcard/Download 2>/dev/null || true

  settings put global device_provisioned 1 >/dev/null 2>&1 || true
  settings put secure user_setup_complete 1 >/dev/null 2>&1 || true
  settings put global stay_on_while_plugged_in 7 >/dev/null 2>&1 || true
  locksettings set-disabled true >/dev/null 2>&1 || true
  wm dismiss-keyguard >/dev/null 2>&1 || true
  pm disable-user --user 0 org.lineageos.setupwizard >/dev/null 2>&1 || true
  pm disable-user --user 0 com.android.provision >/dev/null 2>&1 || true
  pm disable-user --user 0 com.android.emulator.multidisplay >/dev/null 2>&1 || true

  if [ -f /data/local/preinstall/cocoon-312.apk ]; then
    pm install -r -g /data/local/preinstall/cocoon-312.apk >/dev/kmsg 2>&1 || true
    appops set rip.moth.cocoonshell MANAGE_EXTERNAL_STORAGE allow >/dev/null 2>&1 || true
    appops set rip.moth.cocoonshell GET_USAGE_STATS allow >/dev/null 2>&1 || true
    appops set rip.moth.cocoonshell SYSTEM_ALERT_WINDOW allow >/dev/null 2>&1 || true
  fi

  if [ -f /data/local/preinstall/ChromePublic-arm64.apk ]; then
    pm install -r -g /data/local/preinstall/ChromePublic-arm64.apk >/dev/kmsg 2>&1 || true
  fi

  if [ -f /data/local/preinstall/Jelly.apk ]; then
    pm install -r -g /data/local/preinstall/Jelly.apk >/dev/kmsg 2>&1 || true
  fi

  rm -rf /data/local/preinstall >/dev/null 2>&1 || true

  # Set CocoonFE as default HOME shell and disable stock Quickstep/Launcher3
  cmd package set-home-activity rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity >/dev/null 2>&1 || true
  cmd role add-role-holder android.app.role.HOME rip.moth.cocoonshell >/dev/null 2>&1 || true
  pm disable-user --user 0 com.android.launcher3 >/dev/null 2>&1 || true
  pm disable-user --user 0 com.android.launcher3.overlay >/dev/null 2>&1 || true
  am start -a android.intent.action.MAIN -c android.intent.category.HOME -n rip.moth.cocoonshell/rip.moth.cocoonshell.MainActivity >/dev/null 2>&1 || true

  # Pre-compile core userland apps + system WebView (matches prebuilt OATs on stock ROMs)
  for pkg in com.android.webview org.lineageos.jelly rip.moth.cocoonshell org.cromite.cromite; do
    if pm path "$pkg" >/dev/null 2>&1; then
      cmd package compile -m speed -f "$pkg" >/dev/kmsg 2>&1 || true
    fi
  done

  touch /data/.levia_provisioned
  setprop levia.provision.done 1
  echo "LEVIA_ANDROID_PROVISIONED" > /dev/kmsg 2>/dev/null || true
fi
"""

INIT_STAGE1_TEMPLATE = """#!/bin/sh
export PATH=/bin:/sbin:/usr/bin:/usr/sbin
set +e

mkdir -p /proc /sys /dev /tmp /run
mount -t proc proc /proc 2>/dev/null || true
mount -t sysfs sysfs /sys 2>/dev/null || true
mount -t devtmpfs devtmpfs /dev 2>/dev/null || {
  mount -t tmpfs -o mode=755 tmpfs /dev 2>/dev/null || true
}
[ -e /dev/null ] || mknod -m 666 /dev/null c 1 3 2>/dev/null || true
[ -e /dev/zero ] || mknod -m 666 /dev/zero c 1 5 2>/dev/null || true
[ -e /dev/urandom ] || mknod -m 666 /dev/urandom c 1 9 2>/dev/null || true
[ -e /dev/kmsg ] || mknod -m 622 /dev/kmsg c 1 11 2>/dev/null || true
[ -e /dev/console ] || mknod -m 600 /dev/console c 5 1 2>/dev/null || true
[ -e /dev/ptmx ] || mknod -m 666 /dev/ptmx c 5 2 2>/dev/null || true
mount -t tmpfs tmpfs /tmp 2>/dev/null || true
mkdir -p /dev/shm && mount -t tmpfs -o mode=1777 tmpfs /dev/shm 2>/dev/null || true
mkdir -p /dev/pts && mount -t devpts -o mode=0620,ptmxmode=0666 devpts /dev/pts 2>/dev/null || true

if [ -d /lib/modules/android17 ]; then
  for m in __MOD_ORDER__; do
    if [ -e "/lib/modules/android17/$m" ]; then
      /sbin/insmod "/lib/modules/android17/$m" 2>/dev/null || insmod "/lib/modules/android17/$m" 2>/dev/null || true
    fi
  done
fi

grep -q overlay /proc/filesystems || {
  KVER=$(uname -r | cut -d. -f1,2)
  [ -f "/lib/modules/$KVER/overlay.ko" ] && /sbin/insmod "/lib/modules/$KVER/overlay.ko" 2>/dev/null || true
}

mkdir -p -m 0755 /dev/block /dev/binderfs /dev/pts /dev/shm /dev/socket /sys/fs/selinux /sys/kernel/security /sys/fs/cgroup /sys/fs/bpf
mount -t selinuxfs selinuxfs /sys/fs/selinux 2>/dev/null || true
mount -t securityfs securityfs /sys/kernel/security 2>/dev/null || true

for vd in vda vdb vdc vdd vde vdf vdg; do
  if [ -r "/sys/block/$vd/dev" ]; then
    DEV=$(cat "/sys/block/$vd/dev")
    MAJ=${DEV%%:*}
    MIN=${DEV##*:}
    [ -e "/dev/$vd" ] || mknod -m 660 "/dev/$vd" b "$MAJ" "$MIN" 2>/dev/null || true
    [ -e "/dev/block/$vd" ] || ln -sf "../$vd" "/dev/block/$vd" 2>/dev/null || true
  fi
done

mkdir -p /newroot
mount -t ext4 -o ro /dev/vda /newroot || { echo "FATAL: mount system /dev/vda failed"; exec /bin/sh; }
mount -t ext4 -o ro /dev/vdb /newroot/vendor || { echo "FATAL: mount vendor /dev/vdb failed"; exec /bin/sh; }
mount -t ext4 -o ro /dev/vdc /newroot/system_ext || { echo "FATAL: mount system_ext /dev/vdc failed"; exec /bin/sh; }
mount -t ext4 -o ro /dev/vdd /newroot/product || { echo "FATAL: mount product /dev/vdd failed"; exec /bin/sh; }
[ -e /dev/vdg ] && { mount -t erofs -o ro /dev/vdg /newroot/system_dlkm 2>/dev/null || true; }
mount -t tmpfs -o mode=755 tmpfs /newroot/second_stage_resources 2>/dev/null || true
mount -t tmpfs -o mode=0755,uid=0,gid=1000,noexec,nosuid,nodev tmpfs /newroot/mnt 2>/dev/null || true
mount -t tmpfs -o mode=0755 tmpfs /newroot/debug_ramdisk 2>/dev/null || true

mount --move /dev /newroot/dev 2>/dev/null || mount -o bind /dev /newroot/dev
mount --move /proc /newroot/proc 2>/dev/null || mount -o bind /proc /newroot/proc
mount --move /sys /newroot/sys 2>/dev/null || mount -o bind /sys /newroot/sys

echo "LEVIA_ANDROID_STAGE1_SWITCH"
exec /sbin/switch_root /newroot /system/bin/init selinux_setup
"""


def find_mke2fs() -> str:
    if os.path.isfile(MKE2FS):
        return MKE2FS
    return shutil.which("mke2fs") or "mke2fs"


def make_ext4_from_dir(src_dir: str, out_img: str, size_mb: int) -> None:
    if os.path.exists(out_img):
        os.remove(out_img)
    subprocess.run(
        [find_mke2fs(), "-t", "ext4", "-d", src_dir, "-F", "-q", "-b", "4096", out_img, f"{size_mb}M"],
        check=True,
    )


def make_empty_ext4(out_img: str, size_mb: int) -> None:
    with tempfile.TemporaryDirectory() as empty_td:
        make_ext4_from_dir(empty_td, out_img, size_mb)


def compile_switch_root(out_bin: str) -> None:
    src = os.path.join(REPO_ROOT, "levia_android", "stage1_switch_root.c")
    if not os.path.isfile(out_bin) or os.path.getmtime(src) > os.path.getmtime(out_bin):
        cc = os.path.join(REPO_ROOT, "tools", "aarch64-cc.sh")
        subprocess.run([cc, "-O2", "-Wall", "-Wextra", src, "-o", out_bin], check=True)


def build_stage1_initrd(out_path: str, with_a17_modules: bool, switch_root_bin: str) -> None:
    base = os.path.join(VM_OUT, "test-initramfs.cpio.gz")
    with tempfile.TemporaryDirectory(prefix="levia_a17_initrd_") as td:
        sbin_d = os.path.join(td, "sbin")
        os.makedirs(sbin_d, exist_ok=True)
        shutil.copy2(switch_root_bin, os.path.join(sbin_d, "switch_root"))
        os.chmod(os.path.join(sbin_d, "switch_root"), 0o755)
        if with_a17_modules:
            mod_dst = os.path.join(td, "lib", "modules", "android17")
            os.makedirs(mod_dst, exist_ok=True)
            mod_src = os.path.join(VM_OUT, "android17-modules")
            for m in A17_MOD_ORDER:
                src = os.path.join(mod_src, m)
                if os.path.isfile(src):
                    shutil.copy2(src, os.path.join(mod_dst, m))
        script = INIT_STAGE1_TEMPLATE.replace("__MOD_ORDER__", " ".join(A17_MOD_ORDER))
        ip = os.path.join(td, "init")
        with open(ip, "w", encoding="utf-8") as f:
            f.write(script)
        os.chmod(ip, 0o755)
        ovl_gz = os.path.join(td, "ovl.cpio.gz")
        subprocess.run(
            f"(cd '{td}' && find . | cpio -o -H newc --quiet | gzip -1) > '{ovl_gz}'",
            shell=True,
            check=True,
        )
        with open(out_path, "wb") as out_f:
            with open(base, "rb") as bf:
                shutil.copyfileobj(bf, out_f)
            with open(ovl_gz, "rb") as of:
                shutil.copyfileobj(of, out_f)


def run_debugfs_cmds(img: str, cmds: list[str], rw: bool = True) -> None:
    with tempfile.NamedTemporaryFile("w", suffix=".dbg", delete=False) as tf:
        tf.write("\n".join(cmds) + "\n")
        cmd_file = tf.name
    try:
        args = [DEBUGFS] + (["-w"] if rw else []) + ["-f", cmd_file, img]
        r = subprocess.run(args, capture_output=True, text=True, check=True)
        if rw and "filesystem is read-only" in r.stderr.lower():
            raise RuntimeError(r.stderr)
    finally:
        os.remove(cmd_file)


def build_vendor_virt(base_vendor_img: str, out_img: str, pastel_so: str) -> None:
    tmp_img = out_img + ".tmp"
    shutil.copyfile(base_vendor_img, tmp_img)
    os.chmod(tmp_img, 0o644)
    subprocess.run([RESIZE2FS, "-f", tmp_img, "160M"], check=True, capture_output=True)
    # e2fsck -E unshare_blocks returns 0 or 1 (filesystem modified)
    p = subprocess.run([E2FSCK, "-f", "-y", "-E", "unshare_blocks", tmp_img], capture_output=True, text=True)
    if p.returncode > 1:
        raise RuntimeError(f"e2fsck unshare_blocks failed rc={p.returncode}:\n{p.stdout}\n{p.stderr}")

    with tempfile.TemporaryDirectory(prefix="levia_vnd_patch_") as td:
        fstab_p = os.path.join(td, "fstab.ranchu")
        init_rc_p = os.path.join(td, "init.ranchu.rc")
        lev_sh_p = os.path.join(td, "levia-init.sh")
        with open(fstab_p, "w", encoding="utf-8") as f:
            f.write(FSTAB_RANCHU_OVERRIDE)
        with open(init_rc_p, "w", encoding="utf-8") as f:
            f.write(INIT_RANCHU_OVERRIDE)
        with open(lev_sh_p, "w", encoding="utf-8") as f:
            f.write(LEVIA_INIT_SH)

        cmds = [
            "rm /apex/com.android.hardware.uwb.apex",
            "rm /etc/init/android.hardware.graphics.allocator-service.ranchu.rc",
            "rm /etc/init/android.hardware.sensors-service-multihal.rc",
            "rm /etc/init/android.hardware.radio.ranchu.rc",
            "rm /etc/init/android.hardware.gnss-service.ranchu.rc",
            "rm /etc/init/android.hardware.biometrics.fingerprint-service.ranchu.rc",
            "rm /etc/init/android.hardware.camera.provider.ranchu.rc",
            "rm /etc/init/android.hardware.camera.provider.ranchu_minigbm.rc",
            "rm /etc/init/android.hardware.media.c2-service-goldfish.rc",
            "rm /etc/vintf/manifest/mapper.ranchu.xml",
            "rm /etc/vintf/manifest/android.hardware.sensors-multihal.xml",
            "rm /etc/vintf/manifest/android.hardware.radio.ranchu.xml",
            "rm /etc/vintf/manifest/android.hardware.gnss-service.ranchu.xml",
            "rm /etc/vintf/manifest/android.hardware.biometrics.fingerprint-service.ranchu.xml",
            "rm /etc/vintf/manifest/android.hardware.camera.provider.ranchu.xml",
            "rm /etc/vintf/manifest/android.hardware.media.c2-service-goldfish.xml",
            "rm /etc/fstab.ranchu",
            f"write {fstab_p} /etc/fstab.ranchu",
            "sif /etc/fstab.ranchu mode 0100644",
            "sif /etc/fstab.ranchu uid 0",
            "sif /etc/fstab.ranchu gid 0",
            "ea_set -f /etc/fstab.ranchu security.selinux u:object_r:vendor_configs_file:s0\\000",
            "rm /etc/init/hw/init.ranchu.rc",
            f"write {init_rc_p} /etc/init/hw/init.ranchu.rc",
            "sif /etc/init/hw/init.ranchu.rc mode 0100644",
            "sif /etc/init/hw/init.ranchu.rc uid 0",
            "sif /etc/init/hw/init.ranchu.rc gid 0",
            "ea_set -f /etc/init/hw/init.ranchu.rc security.selinux u:object_r:vendor_configs_file:s0\\000",
            "rm /bin/levia-init.sh",
            f"write {lev_sh_p} /bin/levia-init.sh",
            "sif /bin/levia-init.sh mode 0100755",
            "sif /bin/levia-init.sh uid 0",
            "sif /bin/levia-init.sh gid 2000",
            "ea_set -f /bin/levia-init.sh security.selinux u:object_r:vendor_file:s0\\000",
        ]
        if os.path.isfile(pastel_so):
            cmds += [
                "rm /lib64/hw/vulkan.pastel.so",
                f"write {pastel_so} /lib64/hw/vulkan.pastel.so",
                "sif /lib64/hw/vulkan.pastel.so mode 0100644",
                "sif /lib64/hw/vulkan.pastel.so uid 0",
                "sif /lib64/hw/vulkan.pastel.so gid 0",
                "ea_set -f /lib64/hw/vulkan.pastel.so security.selinux u:object_r:same_process_hal_file:s0\\000",
            ]
        adb_pub = os.path.expanduser("~/.android/adbkey.pub")
        if os.path.isfile(adb_pub):
            cmds += [
                "rm /etc/adb_keys",
                f"write {adb_pub} /etc/adb_keys",
                "sif /etc/adb_keys mode 0100644",
                "sif /etc/adb_keys uid 0",
                "sif /etc/adb_keys gid 0",
                "ea_set -f /etc/adb_keys security.selinux u:object_r:vendor_configs_file:s0\\000",
            ]
        run_debugfs_cmds(tmp_img, cmds)

    p2 = subprocess.run([E2FSCK, "-fn", tmp_img], capture_output=True, text=True)
    if p2.returncode != 0:
        raise RuntimeError(f"vendor_virt e2fsck -fn failed:\n{p2.stdout}\n{p2.stderr}")
    os.replace(tmp_img, out_img)


def build_lineage_sysext_virt(base_img: str, out_img: str, aosp_sysext_img: str) -> None:
    tmp_img = out_img + ".tmp"
    shutil.copyfile(base_img, tmp_img)
    os.chmod(tmp_img, 0o644)
    new_mb = os.path.getsize(tmp_img) // (1024 * 1024) + 8
    subprocess.run([RESIZE2FS, "-f", tmp_img, f"{new_mb}M"], check=True, capture_output=True)
    p = subprocess.run([E2FSCK, "-f", "-y", tmp_img], capture_output=True, text=True)
    if p.returncode > 1:
        raise RuntimeError(f"sysext e2fsck failed rc={p.returncode}:\n{p.stdout}\n{p.stderr}")
    with tempfile.TemporaryDirectory(prefix="levia_sysext_") as td:
        hwsm_bin = os.path.join(td, "hwservicemanager")
        hwsm_rc = os.path.join(td, "hwservicemanager.rc")
        run_debugfs_cmds(
            aosp_sysext_img,
            [
                f"dump /bin/hwservicemanager {hwsm_bin}",
                f"dump /etc/init/hwservicemanager.rc {hwsm_rc}",
            ],
            rw=False,
        )
        cmds = []
        for name in (
            "qtiaudiohalvendorextn.rc",
            "wfdservice.rc",
            "vendor.qti.qccsyshal_aidl-service.rc",
        ):
            cmds.append(f"rm /etc/init/{name}")
        cmds += [
            "rm /bin/hwservicemanager",
            f"write {hwsm_bin} /bin/hwservicemanager",
            "sif /bin/hwservicemanager mode 0100755",
            "sif /bin/hwservicemanager uid 0",
            "sif /bin/hwservicemanager gid 2000",
            "ea_set -f /bin/hwservicemanager security.selinux u:object_r:hwservicemanager_exec:s0\\000",
            "rm /etc/init/hwservicemanager.rc",
            f"write {hwsm_rc} /etc/init/hwservicemanager.rc",
            "sif /etc/init/hwservicemanager.rc mode 0100644",
            "sif /etc/init/hwservicemanager.rc uid 0",
            "sif /etc/init/hwservicemanager.rc gid 0",
            "ea_set -f /etc/init/hwservicemanager.rc security.selinux u:object_r:system_file:s0\\000",
        ]
        run_debugfs_cmds(tmp_img, cmds)
    p2 = subprocess.run([E2FSCK, "-fn", tmp_img], capture_output=True, text=True)
    if p2.returncode != 0:
        raise RuntimeError(f"sysext e2fsck -fn failed:\n{p2.stdout}\n{p2.stderr}")
    os.replace(tmp_img, out_img)


def build_userdata(out_img: str, size_mb: int = 4096) -> None:
    with tempfile.TemporaryDirectory(prefix="levia_udata_") as td:
        pre = os.path.join(td, "local", "preinstall")
        os.makedirs(pre, exist_ok=True)
        for apk in ("cocoon-312.apk", "ChromePublic-arm64.apk", "Jelly.apk"):
            src = os.path.join(A17_BUILD, "apks", apk)
            if os.path.isfile(src):
                shutil.copy2(src, os.path.join(pre, apk))
                os.chmod(os.path.join(pre, apk), 0o644)
        make_ext4_from_dir(td, out_img, size_mb)


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--distros", default="levia-android17-cocoon,lineage24-android17")
    ap.add_argument("--userdata-mb", type=int, default=4096)
    ap.add_argument("--skip-userdata", action="store_true")
    args = ap.parse_args()

    pastel_so = os.path.join(A17_BUILD, "vendor_overlay", "lib64", "hw", "vulkan.pastel.so")
    if not os.path.isfile(pastel_so):
        print(f"WARNING: {pastel_so} not found; building overlay without vulkan.pastel.so", file=sys.stderr)

    shared_dir = os.path.join(A17_BUILD, "distros", "_shared")
    os.makedirs(shared_dir, exist_ok=True)
    vendor_virt_img = os.path.join(shared_dir, "vendor_virt.ext4")
    sysext_virt_img = os.path.join(shared_dir, "lineage24_system_ext_virt.ext4")
    initrd_levia = os.path.join(shared_dir, "stage1-initrd-levia.cpio.gz")
    initrd_a17 = os.path.join(shared_dir, "stage1-initrd-a17.cpio.gz")

    print("[build-distro] Building patched vendor_virt.ext4, lineage sysext, and stage-1 initrds...")
    sr_bin = os.path.join(shared_dir, "switch_root")
    compile_switch_root(sr_bin)
    build_vendor_virt(os.path.join(A17_BUILD, "aosp17", "vendor.img"), vendor_virt_img, pastel_so)
    build_lineage_sysext_virt(
        os.path.join(A17_BUILD, "lineage24", "system_ext.img"),
        sysext_virt_img,
        os.path.join(A17_BUILD, "aosp17", "system_ext.img"),
    )
    build_stage1_initrd(initrd_levia, with_a17_modules=False, switch_root_bin=sr_bin)
    build_stage1_initrd(initrd_a17, with_a17_modules=True, switch_root_bin=sr_bin)

    specs = {
        "levia-android17-cocoon": {
            "kernel": os.path.join(REPO_ROOT, "bazel-bin", "levia_kernel", "image", "Image"),
            "initrd": initrd_levia,
            "system": os.path.join(A17_BUILD, "aosp17", "system.img"),
            "system_ext": os.path.join(A17_BUILD, "aosp17", "system_ext.img"),
            "product": os.path.join(A17_BUILD, "aosp17", "product.img"),
            "dlkm": os.path.join(A17_BUILD, "aosp17", "system_dlkm.img"),
        },
        "lineage24-android17": {
            "kernel": os.path.join(VM_OUT, "android17-6.18-arm64.Image"),
            "initrd": initrd_a17,
            "system": os.path.join(A17_BUILD, "lineage24", "system.img"),
            "system_ext": sysext_virt_img,
            "product": os.path.join(A17_BUILD, "lineage24", "product.img"),
            "dlkm": os.path.join(A17_BUILD, "aosp17", "system_dlkm.img"),
        },
    }

    for name in [x.strip() for x in args.distros.split(",") if x.strip()]:
        cfg = specs[name]
        ddir = os.path.join(A17_BUILD, "distros", name)
        os.makedirs(ddir, exist_ok=True)
        meta_img = os.path.join(ddir, "metadata.img")
        udata_img = os.path.join(ddir, "userdata.img")
        if not args.skip_userdata or not os.path.isfile(meta_img) or not os.path.isfile(udata_img):
            print(f"[build-distro] Building {name} userdata ({args.userdata_mb}M) + metadata (32M)...")
            make_empty_ext4(meta_img, 32)
            build_userdata(udata_img, args.userdata_mb)
        else:
            print(f"[build-distro] Reusing existing {name} userdata & metadata")

        launch = {
            "name": name,
            "kernel": cfg["kernel"],
            "initrd": cfg["initrd"],
            "append": (
                "console=ttyAMA0 earlycon=pl011,0x09000000 rdinit=/init loglevel=7 printk.devkmsg=on panic=-1 "
                "androidboot.console=ttyAMA0 androidboot.hardware=ranchu androidboot.selinux=permissive "
                "androidboot.hardware.gralloc=minigbm androidboot.hwc.mode=guest "
                "androidboot.hwc.finder=drm androidboot.hardware.vulkan=pastel "
                "androidboot.hardwareegl=angle androidboot.debug.sf.nobootanimation=1"
            ),
            "drives": [
                {"id": "vda", "file": cfg["system"], "ro": True},
                {"id": "vdb", "file": vendor_virt_img, "ro": True},
                {"id": "vdc", "file": cfg["system_ext"], "ro": True},
                {"id": "vdd", "file": cfg["product"], "ro": True},
                {"id": "vde", "file": meta_img, "ro": False},
                {"id": "vdf", "file": udata_img, "ro": False},
                {"id": "vdg", "file": cfg["dlkm"], "ro": True},
            ],
        }
        with open(os.path.join(ddir, "launch_spec.json"), "w", encoding="utf-8") as f:
            json.dump(launch, f, indent=2)
        print(f"[build-distro] Wrote {ddir}/launch_spec.json")
    return 0


if __name__ == "__main__":
    sys.exit(main())
