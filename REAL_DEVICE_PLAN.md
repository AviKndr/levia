# Levia Real ARM64 Device Bring-Up & Distro Completeness Plan

> [!NOTE]
> **Current Baseline:** `levia_kernel` (`Image` `9.29 MiB`, pure-Rust, `18/18` Verus-clean) already boots and outperforms stock Linux 7.3 LTS (`318/319`) and Android 17 GKI 6.18 (`22/27` on both `levia-android17-cocoon` and `levia-on-lineage24`, `75/75` general Android tests) on **pure QEMU `virt` + VirtIO** (`virtio_blk`, `virtio_net`, `virtio_gpu`, `virtio_snd`, `virtio_input`, software SwiftShader `vulkan.pastel.so`).
>
> This plan specifies everything required to move Levia (both **Levia Android 17 + CocoonFE** and **Levia Linux / NixOS + Niri + DMS**) from VirtIO VMs onto **real `>= 16 GiB` ARM64 consumer hardware** (handhelds such as Snapdragon 8 Gen 3 / 8 Elite devices like the Ayn Odin 3, modern ARM64 phones/tablets, and ARM64 laptops/SBCs).

---

## 1. Target Hardware Profiles

| Profile | Representative Silicon | Boot Interface | Primary Gaps Beyond VirtIO |
| :--- | :--- | :--- | :--- |
| **Tier 1: Flagship Mobile / Handheld** | Qualcomm Snapdragon 8 Gen 3 / 8 Elite (e.g., Ayn Odin 3), Dimensity 9300/9400 | Android Boot Image (`boot.img` / `init_boot`) + DTB (`FDT`) | UFS 4.0, Adreno GPU/DSI display, Qualcomm RPMh/SCMI DVFS & thermal, PSCI deep idle, USB-C `DWC3` DRD, Wi-Fi/BT, audio DSP, gamepad/touch/IMU, F2FS + `fscrypt`/KeyMint. |
| **Tier 2: ARM64 Laptops & SBCs** | Snapdragon X Elite, Rockchip RK3588, Apple Silicon (m1n1), Orange Pi / Radxa | UEFI + ACPI/DTB | NVMe PCIe, Mali (`panthor`) / Adreno GPU + DisplayPort/HDMI KMS, `xHCI` USB host, PCIe Wi-Fi, PMIC/battery/USB-PD, `NetworkManager`/`iwd` + LUKS. |

---

## 2. Architecture Rule for Real-Device Drivers

To preserve Levia's verification guarantees and low TCB (`18/18` Verus crates, `0` C in `//levia_kernel/image`, strict `unsafe` budget):
- **Pure Rust only** — zero C driver blobs in the kernel.
- **Tight MMIO/DMA boundary** — all hardware register reads/writes and DMA descriptor rings stay encapsulated behind audited safe abstractions (`image_arch` / dedicated driver crates) so protocol/state-machine logic remains Verus-verified.
- **Board/SoC modularity** — keep VirtIO targets intact so QEMU regression gates (`bench_full_matrix.py`, `bench-android17.py`, `test-android17-general.py`) remain 100% green on every commit.

---

## 3. Phased Bring-Up & Distro Roadmap

### Phase D0 — Boot Chain, SoC Core Infrastructure & Hardware Diagnostics
- **Goal:** Boot `levia_kernel` reliably on real silicon to an interactive serial/USB/framebuffer shell with full crash visibility.
- **Work items:**
  1. **Bootloader & Firmware Handoff (`crates/image_arch/{efi,acpi,platform_fw}.rs`, `crates/dt/`):**
     - Support real Android `boot.img` (v3/v4) + DTB overlays (`DTBO`), kernel command line `androidboot.*` parsing, and UEFI GOP / simplefb handoff.
     - Extend FDT parser for multi-cluster CPU topology (`cpu-map`, `capacity-dmips-mhz`, `operating-points-v2`), reserved memory regions (`reserved-memory`, `no-map` carving for TZ/DSP/modem/framebuffer), and `phandle` cross-references.
  2. **Interrupts, Clocks, Resets, Regulators & IOMMU (`crates/image_arch/{gic,clock}.rs`, `platform_devs.rs`):**
     - Complete GICv3 **ITS / LPI / MSI-X** support for PCIe (NVMe/Wi-Fi) and SoC peripherals.
     - Implement **ARM SMMUv3 / Qcom ARM-SMMU** driver (required for safe GPU/UFS/VPU/Wi-Fi DMA and Android hardware buffer isolation).
     - Add generic **Clock (`clk`), Reset (`reset`), Power-Domain (`genpd`), Regulator, and PinCtrl** frameworks plus SoC backends (starting with SCMI + Qualcomm RPMh/GCC/DISPCC).
  3. **Hardware Crash & Bring-Up Diagnostics (`pstore_quota.rs`, `uart.rs`):**
     - Wire real **`ramoops` / `pstore`** over reserved DRAM so panics survive watchdog resets, plus real SoC UART drivers (Qualcomm GENI UART, DesignWare 8250, PL011) and `simpledrm` early splash framebuffer.

### Phase D1 — Real Power, Deep C-States, DVFS & Thermal Loop *(Highest Impact on Battery & Thermals)*
- **Goal:** Make Levia's existing EAS/uclamp scheduler ([`sched.rs`](levia_kernel/image/src/sched.rs)) and NOHZ tickless idle actually scale hardware voltage/frequency and power down idle clusters.
- **Work items:**
  1. **PSCI Deep Idle (`crates/image_arch/psci.rs`, `sched.rs`, `time.rs`):**
     - Wire `PSCI_CPU_SUSPEND_64` (already encoded & unit-tested in `psci.rs`) into the idle loop using DT `idle-states` (entry latency + min-residency governor) to enter true core retention and cluster power-down states instead of `WFI`-only.
     - Full S2Idle / suspend-to-RAM wake-source plumbing in [`kexec_pm.rs`](levia_kernel/image/src/kexec_pm.rs) (RTC alarm, power button, touch/controller wake, Wi-Fi WoW).
  2. **CPU Frequency Scaling (`cpufreq` + `schedutil`):**
     - Implement ARM **SCMI Performance** + Qualcomm **EPSS/cpufreq-hw** drivers exposing `/sys/devices/system/cpu/cpufreq/*`.
     - Feed `sched.rs` per-cluster PELT utilization + `uclamp_min`/`uclamp_max` directly into `schedutil` frequency selection so EAS placement and DVFS operate as a single closed loop.
  3. **Thermal Framework & Intelligent Power Allocation (IPA):**
     - Implement real thermal sensor drivers (TSENS / SCMI thermal / ACPI thermal) exposing `/sys/class/thermal/thermal_zone*` and cooling devices (CPU/GPU frequency caps, fan PWM for active-cooled handhelds like Odin 3).
     - Implement a PID / IPA thermal governor to cap sustained wattage smoothly before hitting hard skin-temperature trips.
  4. **PMIC, Battery Fuel Gauge & USB-PD (`power_supply`):**
     - Expose accurate `/sys/class/power_supply/{battery,usb}/` telemetry (voltage, current µA, capacity %, temperature, charging status, charge-limit / bypass-charging support for docked gaming).

### Phase D2 — Real Block Storage, Flash Filesystems & Inline Hardware Crypto
- **Goal:** Fast, low-write-amplification persistent storage with hardware-accelerated encryption.
- **Work items:**
  1. **Real Storage Host Drivers:**
     - **NVMe over PCIe** (multi-queue submission/completion rings, MSI-X, APST autonomous power states).
     - **UFS 3.1/4.0 (`ufshcd`)** host controller + SCSI command layer (mandatory for modern Android phones/handhelds), including WriteBooster and deep-sleep link hibernation (`hibern8`).
     - **SDHCI / eMMC** driver for microSD slots and SBCs.
  2. **Native `F2FS` Filesystem Crate (`levia_kernel/crates/f2fs/`):**
     - Implement log-structured `F2FS` for Android `/data` (lower flash write amplification, faster SQLite/fsync bursts, native discard/TRIM, and casefolding/project-quota support expected by Android 17).
  3. **Hardware Crypto & Storage Encryption (`dm.rs`, `crypto.rs`, `ext4`, `f2fs`):**
     - Add **`dm-crypt`** + **`fscrypt` (Android File-Based Encryption v2)** with **UFS Inline Crypto Engine (ICE)** / ARMv8 CE AES-XTS hardware acceleration so `/data` encryption has near-zero CPU overhead.

### Phase D3 — Hardware GPU, Display Pipeline & Hardware Video Codecs *(Biggest Real-World Wattage Reduction)*
- **Goal:** Replace software SwiftShader (`vulkan.pastel.so`) and `media.swcodec` with real hardware GPU + display + video acceleration.
- **Work items:**
  1. **Real Display Controller & KMS (`drm.rs`):**
     - Hardware DRM/KMS atomic modesetting backend for **MIPI-DSI panels** (with variable refresh rate / 60–120 Hz switching, backlight PWM/DCS, panel idle self-refresh PSR) and **DisplayPort Alt-Mode / HDMI** external monitors.
     - Zero-copy `dmabuf` + `sync_file` implicit/explicit fencing between GPU, SurfaceFlinger (`composer3` / HWC), and Wayland (`niri`).
  2. **Hardware 3D GPU Driver:**
     - **Path A (Qualcomm handhelds/phones):** Pure-Rust Adreno DRM driver (`msm` / `kgsl`-compatible ioctl surface) paired with open-source **Mesa Freedreno / Turnip Vulkan** + ANGLE (eliminates proprietary GPU blob dependency and unlocks native Vulkan 1.3/1.4 on both Linux and Android).
     - **Path B (ARM Mali devices):** Pure-Rust **`panthor` / CSF** DRM driver paired with Mesa PanVK.
  3. **Hardware Video Decode / Encode:**
     - Implement `V4L2` `mem2mem` video codec framework + SoC backend (e.g., Qualcomm Venus/Iris or Rockchip RKVDEC) wired to Android **`Codec2` (`media.c2`) HAL** and Linux VAAPI/Vulkan Video so 4K H.264/HEVC/AV1 playback runs at `< 1 W` instead of burning CPU cores in `media.swcodec`.

### Phase D4 — USB Host/Gadget, Touchscreen, Gamepads, Haptics & Sensors
- **Goal:** Full physical I/O parity for handhelds, phones, and laptops.
- **Work items:**
  1. **USB-C DRD Stack (`xHCI` + `DWC3` + Type-C PD / Alt-Mode):**
     - USB Host (`xHCI` + HID/mass-storage/audio/ethernet class drivers) + USB Gadget (`DWC3` + `ConfigFS` + **`FunctionFS`** for real USB ADB, MTP, and USB tethering).
  2. **Input, Touch, Gamepad & Haptics (`input.rs`):**
     - I2C/SPI multi-touch digitizer drivers (Goodix, FocalTech, Novatek, HID-over-I2C).
     - Native **gamepad/controller `evdev` + `hidraw`** mapping (Hall-effect sticks, analog triggers, gyro aim) + **`ff-memless` haptic/rumble** + Android `IVibrator` HAL.
  3. **Sensors (`IIO` subsystem):**
     - Accelerometer/gyroscope/magnetometer/ambient-light IIO drivers wired to Android's **Sensors MultiHAL** (currently removed in [`build-distro.py`](levia_android/build-distro.py#L413)) and Linux `iio-sensor-proxy`.

### Phase D5 — Wireless Networking (Wi-Fi, Bluetooth) & Real Hardware Audio
- **Goal:** Cut the tether—reliable wireless and low-power audio.
- **Work items:**
  1. **Wi-Fi Stack:**
     - Kernel `cfg80211`/`nl80211` (+ `mac80211` or FullMAC interface) + initial real WLAN driver (e.g., Qualcomm `ath11k`/`ath12k` over PCIe or Broadcom/Intel PCIe for laptops) with firmware loading (`platform_devs::request_firmware`).
     - Userland: **`wpa_supplicant` + Android Wi-Fi HAL** (`levia_android`) and **`iwd` + `NetworkManager` + `nftables` + WireGuard** (`levia_os`).
  2. **Bluetooth Stack (Fixes the Current Virtual-BT Exclusion):**
     - Real UART/USB/IPC Bluetooth HCI transport (`HCI_CHANNEL_USER` / `AF_BLUETOOTH` sockets) wired to Android's **Bluetooth HCI HAL** (eliminating the only known crash currently excluded in `test-android17-general.py`) and **BlueZ** in `levia_os`, supporting A2DP, LE Audio, and Bluetooth gamepads/keyboards.
  3. **Hardware Audio Pipeline:**
     - Real SoC audio driver (SoundWire / I2S / ASoC / Qualcomm LPASS or USB-Audio) with ALSA UCM profiles, low-power audio offload, and PipeWire/WirePlumber (`levia_os`) + Android Audio HAL (`levia_android`).

### Phase D6 — Distro-Packaged Userland Completeness (Android 17 & Linux)
- **Levia Android 17 (`levia_android/`):**
  1. **Restore & Wire Real HALs** (currently stripped in [`build-distro.py`](levia_android/build-distro.py#L412-L426)):
     - **`IPower` (ADPF Hint Sessions)** + **`IThermal` HAL** wired directly to Levia's `sched.rs` + thermal zones so Chromium, games, and CocoonFE scale smoothly.
     - **`KeyMint` + `Gatekeeper` HALs** backed by hardware TEE/RPMB (or isolated software fallback for dev boards) so Android Keystore, screen lock, passkeys, and `fscrypt` FBE work end-to-end.
     - **Camera HAL (`V4L2` / ISP)** for phones/tablets/webcams where needed.
  2. **Real-World App Ecosystem Layer (Optional Profile):**
     - Pre-integrated **microG** (signature spoofing + UnifiedPush/FCM + location backend), **F-Droid / Aurora Store**, and curated WebView/Cromite update channel.
     - Evaluate 32-bit `armeabi-v7a` binary translation (e.g., Tango) only if targeting legacy 32-bit Android games on 64-bit-only ARMv9 cores.
  3. **Atomic OTA Updates:**
     - Wire Android A/B slots (`bootctl`, `update_engine`, `dm-verity` AVB2 verified boot) with automatic rollback on boot failure.
- **Levia Linux (`levia_os/`):**
  1. **Daily-Driver Networking & Security:** `NetworkManager` + `iwd`, `nftables` firewall, `WireGuard` kernel/userland support, `BlueZ` + Blueman/DMS Bluetooth applet, LUKS `dm-crypt` root + `systemd-homed`/keychain.
  2. **Desktop & Handheld Ergonomics:** `upower` + DMS battery/charging-limit/fan-curve widgets, `fwupd` firmware updates, `xdg-desktop-portal` screencast/file-picker polish, DP Alt-Mode multi-display layout persistence in `niri`, and atomic NixOS generations with `kexec`/UEFI rollback.

---

## 4. Real-Device Qualification Gates

A hardware port is considered **daily-driver ready** only when it passes:
1. **Verus & Purity Gates:** `18+/18+` crates CLEAN, `0` C in kernel, `unsafe` budget bounded to audited MMIO/DMA wrappers.
2. **Power & Thermal Gates (Measured on Hardware):**
   - Screen-off idle (Wi-Fi connected, deep C-states + suspend): **`< 15–30 mW`** average system drain.
   - 1080p/4K hardware video playback: **`< 1.5 W`** SoC power, `0%` dropped frames.
   - 30-minute sustained GPU+CPU load: stable thermal equilibrium with zero kernel panics, zero abrupt thermal shutdowns, and predictable clock scaling.
3. **Reliability Gates:** `100` consecutive suspend/resume cycles (`0` lost peripherals or wakelock leaks), `75/75+` Android general checks with **`0` Bluetooth or HAL crashes** (removing the BT exclusion), and verified A/B rollback on simulated failed boot.
