# Levia Android 17 + Cocoon Shell Distro (`levia_android/`)

This directory builds and benchmarks a separate, standalone **Android 17 (API 37) + Cocoon Shell (`CocoonFE`)** distro running natively on `levia_kernel`, alongside an apples-to-apples **LineageOS 24.0 (`odin3`, Android 17)** baseline running on the upstream **Android 17 GKI 6.18** kernel (`android17-6.18-arm64.Image`).

## Architecture (Pure QEMU `virt` + VirtIO)
- **Userspace partitions**:
  - `levia-android17-cocoon`: AOSP Android 17 (`CE2A`, API 37) `system`, `system_ext`, `product`, `system_dlkm`, paired with a pure-VirtIO `vendor` overlay (`minigbm` gralloc/mapper + `composer3` in Guest DRM mode via `/dev/dri/card0` + `ANGLE` + NDK-compiled Android arm64 SwiftShader **`vulkan.pastel.so`**).
  - `lineage24-android17`: Official **LineageOS 24.0 (`odin3`, Android 17)** `system`, `system_ext`, `product` paired with the identical pure-VirtIO `vendor` overlay on `android17-6.18-arm64.Image`.
- **Preinstalled Real Apps**:
  - **Cocoon Shell (`rip.moth.cocoonshell`, `cocoon-312.apk`)**: configured as the default Android `HOME` / launcher shell with storage & runtime permissions pre-granted and curated platform metadata.
  - **Cromite / Chromium (`org.cromite.cromite`, `v153.0.8010.37` arm64)**: full multi-process Blink/V8 Chrome-family browser.
- **VM Configuration (Identical Across Both Distros)**:
  - `qemu-system-aarch64 -M virt,accel=hvf -cpu host -smp 4 -m 4096M`
  - VirtIO-blk (`vda`..`vdh`), VirtIO-net (`user,hostfwd=tcp::<adb_port>-:5555`), VirtIO-GPU (`virtio-gpu-pci`), VirtIO-input (`virtio-keyboard-pci`, `virtio-multitouch-pci`), VirtIO-snd (`virtio-sound-pci`), VirtIO-rng (`virtio-rng-pci`).

## Scripts
- [`extract_super.py`](extract_super.py): extracts `system`, `system_ext`, `product`, `system_dlkm`, and `vendor` partitions from the Android 37 SDK system image.
- [`extract_payload.py`](extract_payload.py): pure-Python Android OTA `payload.bin` extractor for LineageOS 24 (`odin3`).
- [`build-distro.py`](build-distro.py): builds writable `userdata`/`metadata` images, pure-VirtIO `vendor_overlay` (including `vulkan.pastel.so` + `fstab.ranchu` + `init.levia.rc`), and stage-1 boot initrds for both distros under `.build/android17/distros/`.
- [`vm_runner.py`](vm_runner.py): shared QEMU virt ARM64 runner and ADB controller for both distros.
- [`test-android17-general.py`](test-android17-general.py): the integration suite (boot/init/SELinux, storage and filesystems, networking and IPC, processes/signals/memory/security, Binder and framework, graphics and real apps, LineageOS 24 userland compatibility) on `levia-android17-cocoon` and on `levia-on-lineage24` (unmodified LineageOS 24 userland on `levia_kernel`).
- [`bench-android17.py`](bench-android17.py): Track 2 benchmark and profiling harness comparing `levia-android17-cocoon` with `lineage24-android17` (boot, memory footprint, Binder/BufferQueue, CocoonFE, Cromite, sustained multi-app cycles).
