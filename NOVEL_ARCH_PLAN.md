# Levia Next-Generation OS Architecture Plan (Beyond Legacy Linux & Android)

> [!IMPORTANT]
> **Why Levia Can Do What Upstream Linux and Android Cannot:**
> Upstream Linux carries 35 years of C memory-safety debt and POSIX lock-in; upstream Android bolts 10+ userland daemons, SELinux policy bloat, FUSE storage indirection, and nested VMs (AVF/pKVM) on top of Linux to work around those limits.
>
> Levia already has **complete, battle-tested Linux and Android 17 ABIs** inside a **single `~9.3 MiB`, pure-Rust, Verus-verified (`18/18` crates, `71` contracts, `4,049` `ensures`) monolithic kernel**.
> That means we do **not** have to break app compatibility to innovate: we keep the existing POSIX + Android 17 ABIs as a rock-solid compatibility surface while building a **clean-sheet, cutting-edge Levia-native OS architecture** directly underneath and alongside them.

---

## 1. Strategic Architecture Principles

1. **Dual-Track Compatibility:** Every unmodified Linux (NixOS/Wayland) and Android 17 APK continues working via the existing ABI. New capabilities are exposed via clean Levia-native primitives and adopted progressively by Levia shells (CocoonFE, DMS/Niri), runtime daemons, and Android/Linux bridge layers.
2. **Formally Verified Core Invariants:** Security boundaries, scheduler deadline math, capability transfer, and ring-buffer memory safety are proved in Verus—never bolted on as best-effort heuristics.
3. **Zero Duplicate Tax:** Eliminate double kernels, double page caches, user-space FUSE hops, redundant serialization, and unnecessary EL0↔EL1 privilege traps.

---

## 2. Seven Radical Architectural Pillars

### Pillar N1 — One-Kernel, Dual-Personality Convergence (Native Android + Linux Side-by-Side, Zero VM)
- **The Legacy Problem:** Running Android and Linux apps together today means either **AVF/pKVM** (two kernels, double page caches, virtio GPU serialization, gigabytes of wasted RAM) or **Waydroid** (fragile LXC container + out-of-tree kernel patches + separate display stack).
- **The Levia Departure:** Because `levia_kernel` natively hosts both **Wayland/DRM/PipeWire (`levia_os`)** and **Binder/ASHMEM/DMABUF/ART/SELinux (`levia_android`)** in the exact same kernel:
  - Run Android apps and Linux Wayland apps as **first-class peer windows inside a single unified compositor (`niri` or CocoonFE)** with a lightweight Android Window/SurfaceFlinger bridge presenting Android layers directly as Wayland subsurfaces via **zero-copy kernel `dmabuf` handles**.
  - Share **one unified page cache**, **one PipeWire audio graph**, **one network stack**, **one clipboard (capability-gated)**, and **one scheduler**.
- **Impact:** Native desktop + mobile app convergence at `0%` VM overhead, sharing GPU buffers and RAM seamlessly.

### Pillar N2 — Frame-Deadline & Energy-Budget Co-Scheduling ("Race-to-Deadline")
- **The Legacy Problem:** Linux's EEVDF scheduler has no concept of a display VSync or audio deadline. Android piles on `uclamp`, `ADPF` hint sessions, `PowerHAL`, and vendor perf daemons that guess at demand and fight each other—often running cores at peak frequency ("race-to-idle"), which wastes energy because dynamic power scales nonlinearly ($P \propto V^2 f \approx f^3$).
- **The Levia Departure:** Elevate **pipelines, frame deadlines, and Watt budgets to first-class kernel scheduling primitives** inside [`sched.rs`](levia_kernel/image/src/sched.rs):
  - An interactive pipeline (UI thread + RenderThread + GPU submit + SurfaceFlinger/compositor, or an audio callback chain) registers a **deadline group** linked directly to the DRM VSync / `Present` fence (e.g., `8.33 ms` at 120 Hz or `16.67 ms` at 60 Hz) and a **power/thermal envelope**.
  - The kernel tracks end-to-end critical-path slack across Binder/IPC hops and GPU fences automatically (extending Levia's existing Binder PI/uclamp inheritance) and selects the **minimum core cluster + DVFS voltage/frequency** that finishes *just before* the deadline—trading wasted peak-voltage bursts for lower sustained watts and cooler thermals.
  - Background/non-deadline work is packed strictly onto efficiency cores and coalesced into aligned wakeup windows.

### Pillar N3 — CoW Memory-Snapshot App Execution (Killing Cold Start Forever)
- **The Legacy Problem:** Launching a modern app (Android APK/ART or Linux Electron/Browser/Qt) still replays decades-old boot rituals every single time: `fork`/`exec`, dynamic linking, ZIP/APK parsing, class/module initialization, UI inflation, and JIT warmup—burning 300–1,500 ms and a massive battery spike.
- **The Levia Departure:** Build directly on Levia's CoW MM ([`usermm.rs`](levia_kernel/image/src/usermm.rs)) and the snapshot plumbing started in `avos-memd` to make **immutable, content-addressed Copy-on-Write memory snapshots** a first-class OS primitive:
  - Initialize an app/runtime (ART zygote, WebView/Cromite renderer, CocoonFE, common Linux apps) **once** after install or update, quiesce deterministic state (open pure-data mappings, pre-compiled code/JIT/V8 heap, pre-inflated resources), and seal its memory image into an immutable snapshot object.
  - "Launching" the app maps the CoW snapshot into a fresh process + rebinds dynamic handles (display surface, network capability, user data dir) in **`< 10 ms`**, cutting launch CPU cycles and battery spikes by an order of magnitude.

### Pillar N4 — Verus-Verified Capability Security Model (Replacing SELinux + POSIX Root Soup)
- **The Legacy Problem:** Linux stacks 5 overlapping, leaky security mechanisms (POSIX UID/GID, Capabilities, Seccomp-BPF, Landlock, LSM); Android compiles ~100,000 opaque SELinux rules (`secilc`) that slow boot, confuse developers, and still allow ambient-authority mistakes.
- **The Levia Departure:** Introduce a **kernel-native capability handle model** (inspired by seL4, Fuchsia Zircon, and Capsicum) rooted in [`levia_kernel/crates/image_sec/`](levia_kernel/crates/image_sec/):
  - Every sensitive resource—directory subtree, IPC service endpoint, `dmabuf` GPU surface, camera stream, microphone, clipboard, network destination, USB device—is an **unforgeable, attenuatable kernel capability handle** (explicit delegation, zero ambient authority, instant revocation when an app loses focus or permission).
  - Prove core **non-interference, monotonicity (rights can only attenuate, never escalate), and revocation completeness invariants in Verus**.
  - Keep SELinux, POSIX UIDs, and Landlock solely as thin translation layers mapping legacy Android/Linux apps onto capability domains automatically.

### Pillar N5 — Ring-Buffer-First Native ABI (Zero-Trap Batching + Direct Zero-Copy IPC)
- **The Legacy Problem:** Both POSIX syscalls (`read`/`write`/`stat`/`poll`) and Android Binder (`ioctl` + kernel-mediated copies + threadpool wakeups) were architected for single-core CPUs. Frequent `SVC` EL0↔EL1 transitions flush pipelines, pollute branch predictors, and waste energy on modern wide out-of-order ARM64 cores.
- **The Levia Departure:** Unify and extend Levia's existing [`io_uring.rs`](levia_kernel/image/src/io_uring.rs) (`SQPOLL`, registered buffers/files) and fast direct-dispatch [`binder.rs`](levia_kernel/image/src/binder.rs) into a **single shared-memory Submission/Completion Ring ABI** (`levia_ring`):
  - Batch filesystem, network, timer, input, graphics fence, and cross-process IPC operations in shared memory with **zero syscalls on the hot path** when active, and single-wakeup sleeping when idle.
  - Provide **zero-copy, fixed-buffer IPC channels** with direct thread-handoff scheduling between Levia-native daemons (CocoonFE, DMS, compositor, audio server, input router), cutting IPC latency and trap overhead even further below Levia's already ~3–5 µs Binder RTT.

### Pillar N6 — Unified Content-Addressed Verified Storage & Kernel-Native Scoped Storage
- **The Legacy Problem:** Modern Android runs **~98 separate loopback + `dm-verity` + EROFS APEX mounts** plus overlayfs plus **user-space FUSE (`/sdcard`)**, forcing every media/app file read and write to bounce repeatedly between kernel and user-space `MediaProvider`. Meanwhile Linux distros duplicate packages and lack per-block cryptographic integrity by default.
- **The Levia Departure:**
  1. **Single Content-Addressed Merkle Store in VFS:** Unify Nix store packages and Android immutable system/APEX trees into one **kernel-native content-addressed, Merkle-verified immutable store** (EROFS/`composefs`-style object tree directly in VFS—eliminating 98 loopback block devices and mount-namespace bloat).
  2. **Kill FUSE `/sdcard` with Kernel Capability Views:** Replace Android's FUSE user-space proxy with **direct kernel-enforced, capability-scoped VFS views** backed by the real filesystem (filtering allowed MIME/path scopes and updating media index asynchronously via kernel fanotify/ring events). Zero FUSE context switches, full native flash speed, and dramatically lower I/O wattage.

### Pillar N7 — Verus-Verified Pluggable Policies & Fault-Isolated Rust Driver Domains
- **The Legacy Problem:** Linux invented eBPF and `sched_ext` because C kernel extensions crash the OS, forcing developers through a restrictive bytecode verifier. Traditional microkernels isolate drivers in separate address spaces, paying heavy IPC costs on every syscall.
- **The Levia Departure (Hybrid Monolithic-Speed + Microkernel-Resilience):**
  1. **Safe Pluggable Policies (Beyond eBPF Gymnastics):** Expose clean, Verus-bounded Rust/Wasm policy hooks for **scheduling profiles** (e.g., `Handheld-Gaming 120 Hz`, `Max-Battery Reader`, `Desktop Throughput`) and **memory reclaim/prefetch strategies** without compromising kernel safety or rebooting.
  2. **Fault-Isolated, Restartable Peripheral Driver Domains:** Keep core MM, VFS, IPC, and scheduler monolithic and ultra-fast, while isolating complex/flaky peripheral stacks (GPU shader/command parser, Wi-Fi firmware state machine, camera ISP, Bluetooth stack) in **restricted Rust/MMU fault domains** (or user-space VFIO/SMMU-isolated Rust processes using `levia_ring`) so a hung GPU or Wi-Fi firmware glitch cleanly restarts that single driver in milliseconds without panicking the kernel or losing user sessions.

---

## 3. Prioritized Prototype & Implementation Roadmap

Each pillar can be prototyped incrementally **in QEMU first** (and validated against all existing regression suites) before or alongside real hardware bring-up:

| Stage | Prototype Deliverable | Why First / Value Unlocked | Measurable Gate |
| :--- | :--- | :--- | :--- |
| **Stage 1 (High ROI, Low Risk)** | **Pillar N6b — Kernel-Native Scoped `/sdcard` (FUSE Bypass)** | Eliminates Android's slowest I/O bottleneck without changing any app API. | `>= 3–10×` faster `/sdcard` throughput & zero `MediaProvider` FUSE context switches; `75/75` Android tests pass. |
| **Stage 2 (High ROI, Unique Showcase)** | **Pillar N1 — Dual-Personality Single-Kernel Convergence** | Runs Android 17 apps (CocoonFE, Jelly, Cromite) directly inside Levia's `niri`/Wayland desktop via shared `dmabuf` with zero VM. | Live Linux + Android windows side-by-side on one compositor, shared page cache, `0` extra kernel memory. |
| **Stage 3 (Huge UX & Battery Win)** | **Pillar N3 — CoW App Snapshot Launch (`levia_snapshot`)** | Turns 350–450 ms Jelly/Cromite/CocoonFE cold starts into `< 20 ms` instant launches. | Cold launch latency `< 20 ms`, `> 80%` reduction in launch page faults and CPU cycles. |
| **Stage 4 (Core Differentiator)** | **Pillar N2 — Frame-Deadline & Energy Co-Scheduler** | Ties DRM VSync + Binder/IPC chains + EAS/DVFS into one mathematically principled race-to-deadline scheduler. | `0%` jank at lower clock/utilization than stock EEVDF/uclamp; Verus proofs of deadline monotonicity and starvation freedom. |
| **Stage 5 (Security & Ecosystem)** | **Pillar N4 + N5 — Verus Capability Handles & `levia_ring` Native ABI** | Gives Levia-native daemons/shells trap-free batching and formally verified least-privilege confinement. | Verus non-interference & attenuation proofs CLEAN; `>= 2×` lower syscall/IPC CPU overhead on native daemons. |
| **Stage 6 (Long-Term Resilience)** | **Pillar N6a + N7 — Content-Addressed VFS Store + Isolated Driver Domains** | Replaces 98 APEX loopback mounts and isolates complex hardware drivers (paired with `REAL_DEVICE_PLAN.md` D3/D5). | Simulated GPU/Wi-Fi driver fault recovers cleanly in `< 200 ms` with `0` kernel panic and zero app loss. |
