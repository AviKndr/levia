# Levia Roadmap & Execution Plan

This document tracks Levia's post-split engineering roadmap across **differential testing**, **kernel observability (`{performance, energy, scheduling}`)**, **heterogeneous scheduling (`PELT + uclamp + EAS + schedutil`)**, and **full 64-bit Android app runtime support** (at parity with or faster than stock Android on modern ARMv8.4+ hardware).

Every new kernel subsystem follows the same invariant discipline enforced across `levia_kernel/`:
- Pure Rust inside `verus!`, **zero C** in `//levia_kernel/image` (`tools/check-no-c-in-image.py --strict`), acyclic crate layering (`levia_kernel/crate-graph.policy`).
- **0 Verus errors**, **0 `assume`/`admit`**, **0 verification debt**, and explicit TCB auditing (`levia_kernel/verus/tcb-manifest.policy`, `levia_kernel/unsafe-budget.policy`).
- **Differential verification** against a prebuilt stock arm64 Linux oracle image (`stock-linux-6.18-arm64.Image`) running identical userspace binaries and kselftests under HVF-accelerated QEMU.

---

## Phase 0 — Completed Foundation (Baseline)

- **Standalone Repository Split**: `levia_kernel/` + `levia_os/` + `tools/` extracted from the Linux rewrite tree under a single **Apache-2.0** license (`LICENSE`), with zero Linux C source dependencies.
- **Unsafe & TCB Hardening**: Dead `crates/mm/{kmem_cache,nolock}` and legacy C `.ko` shims removed; `raw_val_op<T: Copy>` replaced with Verus-verified `UserBytes` (`image` at `3` unsafe blocks / `0` `unsafe fn`); `vdso` hardened with `deny(unsafe_op_in_unsafe_fn)`; `uaccess_op` and `psci_smc_hvc` strengthened with `requires` preconditions; `14/14` permanent TCB `#[verifier::external_body]` primitives (`21,839` verified Verus items across all 18 crates, `0` errors).
- **Track B & Track C D6 Green**: Event-driven 0-wakeup `cgroup.freeze`, PSI + `EPOLLPRI`, `zram` + `process_madvise(MADV_PAGEOUT)`, `NO_HZ_IDLE`, `CLOCK_BOOTTIME_ALARM` + `EPOLLWAKEUP` + `/sys/power/wakeup_count` + `s2idle`, `EROFS` (flat + LZ4), `fs-verity`, `dm-verity`, `composefs`, `BPF_CGROUP_INET_{EGRESS,INGRESS}`, and the `avos-{lifecycled,dozed,memd}` NixOS/Wayland stack all passing (`verify_track_c_d6.py` 6/6, `verify_track_b.py` 7/7).

---

## Phase 1 — Behavioral & Differential Testing Hardening

### Why HVF QEMU + Stock Oracle Beats Classic UML
Classic User-Mode Linux (`arch/um`) relies on Linux host `PTRACE_SYSEMU`, `clone()`, and `/proc/mm`, which do not exist on macOS / Apple Silicon, limiting UML to in-kernel C KUnit tests rather than real Linux userspace execution. By contrast, HVF-accelerated QEMU boots an arm64 kernel in ~2–4 s and runs **identical unmodified userspace binaries** against both `levia_kernel` and a prebuilt stock arm64 Linux `Image` (`stock-linux-6.18-arm64.Image`) as the differential oracle — with zero Linux C source tree in this repo.

### Existing Suites Already Carried Into `levia`
- **Syscall & POSIX matrix**: `tools/ltp-parallel.sh` (sharded parallel `-snapshot` VMs across LTP syscalls + `mm`, `fs`, `dio`, `ipc`, `pty`, `sched`, `hugetlb`, `containers` comparing `stock` vs `levia_kernel`).
- **Stress & endurance**: `tools/stress-net-lossy.sh`, `tools/test-track4-storage.sh`, `tools/stress-mm-oom.sh`, `tools/soak-endurance.sh`.
- **Subsystem, distro & D6 suites**: `tools/m12a-smoke.sh`, `tools/m12b-smoke.sh`, `tools/debug-smoke.sh`, `levia_os/verify-phase.py`, `tools/verify_track_b.py`, `tools/verify_track_c_d6.py`.
- **Unit tests & formal proofs**: `./tools/bhost` (18 host test suites) + `python3 tools/check-verus.py --contract-report`.

### Planned Additions
1. **Upstream gVisor Syscall Suite + Full Arm64 Linux `kselftest` Tarball**:
   - Bake both suites into a compact reproducible test disk/initramfs and run side-by-side (`stock-linux-6.18-arm64.Image` vs `levia_kernel`) in CI.
   - gVisor's syscall suite is explicitly designed to catch subtle Linux ABI corner cases across clean-room kernel implementations.
2. **Standalone Differential `netdiff` & `fsdiff` Runners**:
   - Bring over clean, stock-image-only differential networking (`netdiff`) and filesystem (`fsdiff`) harnesses under `tools/` without any dependency on a local Linux source build.
3. **Deterministic Host-Side Syscall Harness (`levia-host-sim`)**:
   - Optional host-compiled simulation harness for sub-second iteration on VFS, MM, scheduler, and networking logic without booting QEMU, while keeping HVF QEMU + `stock-linux-6.18` as the final ABI truth oracle.

---

## Phase 2 — Deep Kernel Observability & Profiling (`{Performance, Energy, Scheduling}`)

Build observability **before** major scheduler/Android work so every optimization and feature is measured from day one.

### Current Baseline & Gaps
The kernel already provides `ftrace` function/function_graph + per-CPU ring buffers (`levia_kernel/image/src/trace.rs`), `perf_event_open` (`levia_kernel/image/src/anon.rs`), PSI (`levia_kernel/image/src/psi.rs`), and eBPF ringbuf/kprobe/tracepoint hooks (`levia_kernel/image/src/bpf.rs`), **but four critical measurement primitives are currently missing or stubbed**:
1. **Hardware PMU counters are stubbed**: `perf_cur_raw` (`levia_kernel/image/src/anon.rs`) only reads `PMCCNTR_EL0` (approximating `INSTRUCTIONS = cyc / 2`) — it does not program ARMv8 `PMEVTYPER<n>_EL0` / `PMEVCNTR<n>_EL0` or handle PMU overflow interrupts (PMI) for PC/call-stack sampling.
2. **Task & `rusage` accounting gaps**: `/proc/<pid>/status` hardcodes `voluntary_ctxt_switches: 0` / `nonvoluntary_ctxt_switches: 0` (`levia_kernel/image/src/procfs.rs`), and `sys_getrusage` (`levia_kernel/image/src/syscall.rs`) leaves `ru_minflt`, `ru_majflt`, `ru_nvcsw`, `ru_nivcsw`, `ru_inblock`, and `ru_oublock` at `0`.
3. **No wakeup / idle / energy attribution**: No per-source wakeup counter (timer vs IRQ vs futex vs pipe/socket vs binder), no per-CPU idle-state (`WFI` / cluster-off) residency time, and no DVFS/energy-model tracepoints.
4. **Limited tracepoint coverage**: `levia_kernel/image/src/trace.rs` covers `sched_switch`, `sched_wakeup`, `sched_process_{fork,exit}`, `signal_*`, `page_fault_*`, and `kmalloc`, but lacks `sched_waking`, `sched_migrate_task`, `sched_stat_runtime`, `sched_blocked_reason`, `irq_handler_{entry,exit}`, `hrtimer_expire_entry`, `cpu_idle`, `cpu_frequency`, `power/wakeup_source_{activate,deactivate}`, `mm_vmscan_*`, and `binder_*`.

### Target Architecture
All instrumentation sits behind **zero-cost-when-off static switches (`AtomicBool` / branch-predicted fast paths)** feeding **one unified binary ring buffer** compatible with **Perfetto / `tracefs` + `perf` + eBPF `BPF_MAP_TYPE_RINGBUF`**, enabling both live Perfetto UI inspection and automated CI regression gates.

#### 2A. Performance (CPU, Microarchitecture, Lock & Syscall Latency)
- **ARMv8 PMUv3 Driver (`pmu.rs`)**: Program `PMCR_EL0`, `PMCNTENSET_EL0`, and `PMEVTYPER0..5_EL0` / `PMEVCNTR0..5_EL0` for true hardware `cycles`, `instructions`, `L1D_CACHE_REFILL`, `L2D_CACHE_REFILL`, `BR_MIS_PRED`, `STALL_FRONTEND`, and `STALL_BACKEND`, context-switched per task (with `PMUSERENR_EL0` opt-in for low-overhead userspace reads).
- **PMI + Timer Stack Sampler (`perf record`)**: Capture EL0 + EL1 frame-pointer (`x29`) callchains on PMI or `hrtimer` sample period into `perf_event` mmap ring buffers (`PERF_SAMPLE_IP | TID | TIME | CPU | CALLCHAIN | PERIOD`) for combined kernel+userspace flamegraphs.
- **Lock Contention & Syscall Histograms**: Optional per-`LockClass` hold-time & wait-time counters in `sync::spin::SpinLock` and `sync::mutex::Mutex` (`/proc/levia/lockstat` + `lock_acquire`/`lock_contended` tracepoints) and per-CPU log2 syscall latency histograms.
- **Complete `rusage` & `/proc/<pid>/{status,sched,schedstat,io}`**: Populate real `nvcsw`, `nivcsw`, `minflt`, `majflt`, `run_delay_ns` (runqueue wait latency), `inblock`/`oublock`, and `zram` refault latency per process and per cgroup.

#### 2B. Scheduling (Wakeup Chains, Frame Jitter, Heterogeneity)
- **Critical-Path & Wakeup-Latency Tracepoints**: Add `sched_waking` (waker PID + target CPU), `sched_wakeup`, `sched_switch` (`prev_state` + `run_delay_ns`), `sched_migrate_task`, `sched_blocked_reason` (caller PC of `wait_until`), `sched_util_clamp`, and `sched_pelt_se`.
- **Per-Task & Per-Cgroup `schedstat`**: Track `run_ns`, `wait_on_rq_ns` (runnable-but-not-running latency), `sleep_ns`, `iowait_ns`, `nr_migrations`, and effective `uclamp_{min,max}` — proving Tier-0 foreground tasks (compositor, audio, input) stay `< 1 ms` p99 wakeup latency under background load.
- **IPC Causal Tracing (Unix/Wayland + Binder)**: Propagate an optional 64-bit trace correlation ID / waker attribution across `UnixStream`, `futex`, and `binder` transactions so Perfetto renders end-to-end causal flows (input IRQ → compositor → app → GPU submit → pageflip).

#### 2C. Energy & Idle Efficiency (Wakeups, Residency, Cgroup Power Attribution)
- **Wakeup-Attribution Engine (`/proc/levia/wakeups` + `power/wakeup_event`)**: Record *why* each CPU exits `WFI` (`idle_loop`): specific IRQ (PL011, virtio-net, virtio-gpu, PL031, GIC IPI), `hrtimer` owner PID + callsite + timerslack coalescing stats, or `EPOLLWAKEUP` FD/process — directly pinpointing idle blockers even in QEMU.
- **Per-CPU C-State & P-State Residency**: Expose `/sys/devices/system/cpu/cpuN/cpuidle/` and `cpufreq/stats` tracking active vs `WFI` (`NO_HZ_IDLE` tick-stopped duration histograms) vs `s2idle` (`suspend_stats`), backed by synthetic OPP/energy-model accounting in QEMU and real SCMI/PMIC/thermal counters on Snapdragon 8 Elite.
- **Per-Cgroup Energy & Efficiency Counters**: Expose `cpu.energy_uj`, `memory.zram_refaults`, and `wakeup.count` computed from `(runtime_ns × OPP_power(cpu, freq)) + wakeup_penalty`, giving `avos-lifecycled` / `avos-dozed` closed-loop feedback to demote noisy/battery-draining workloads automatically.
- **Perfetto Exporter (`levia-trace` in `levia_os/`)**: Lightweight userspace collector reading the kernel binary ring buffer + `/proc/levia/*` + DRM `drm_vblank_event` timestamps to emit `.pftrace` timelines on every benchmark and CI run.

---

## Phase 3 — Real Heterogeneous Scheduling (`PELT + uclamp + EAS + schedutil`)

### Current Limitation to Fix
In `levia_kernel/image/src/sched.rs`, `uclamp_min` / `uclamp_max` currently scale `vruntime` (`dv0 * 1024 / eff_u`). That does not match Linux `uclamp` semantics (and advances `vruntime` *faster* whenever `uclamp_min < 1024`).

### Deliverables
1. **PELT (Per-Entity Load Tracking)**: Verus-verified exponentially decayed per-task and per-rq `util_avg` / `util_est` tracking.
2. **CPU Capacity & OPP Energy Model**:
   - Emulated asymmetric big.LITTLE CPU capacity + OPP tables in QEMU (via DT/cmdline test profile) so EAS and `uclamp` steering are observable and regression-tested in CI without physical hardware.
   - Real SCMI / OPP binding for Snapdragon 8 Elite bare-metal bring-up.
3. **Energy-Aware Scheduling (EAS) Placement**: Pick the lowest-energy CPU whose capacity satisfies `capacity >= clamp(util, uclamp_min, uclamp_max)` instead of mutating `vruntime`.
4. **`schedutil` Frequency Governor**: Drive per-cluster frequency requests directly from `rq.uclamp_min` / `rq.uclamp_max` + PELT utilization.
5. **ADPF / Frame-Hint Integration**: Support RenderThread `uclamp_min` boosts and `SCHED_DEADLINE` / RT ceilings for jitter-free 60–120 fps UI rendering.

---

## Phase 4 — General 64-Bit Android App Support (Parity or Better)

Target: modern 64-bit-only (`arm64-v8a`) Android runtimes (Waydroid / AOSP / ART + SurfaceFlinger), matching Snapdragon 8 Gen 3 / 8 Elite and modern Play Store requirements (no legacy `compat32`).

### Kernel Primitives Already Present
- **ART runtime**: `userfaultfd` including `UFFDIO_MOVE` (`levia_kernel/image/src/uffd.rs`), `memfd_create`, `membarrier`, `mremap`, `seccomp` + `SECCOMP_RET_USER_NOTIF` (`levia_kernel/image/src/seccomp.rs`), `FUTEX_LOCK_PI`/`PI2` (`levia_kernel/image/src/futex.rs`), `io_uring`, `pidfd`, `eventfd`/`timerfd`/`signalfd`.
- **Doze, memory & verified storage**: `PSI` + `EPOLLPRI`, `zram` + `process_madvise(MADV_PAGEOUT)`, `NO_HZ_IDLE` (`levia_kernel/image/src/time.rs`), `CLOCK_BOOTTIME_ALARM` + `CAP_WAKE_ALARM`, `EPOLLWAKEUP` + `wakeup_count` + `s2idle`, `EROFS` (flat + LZ4), `fs-verity`, `dm-verity`, `overlayfs`/`composefs`, `BPF_CGROUP_INET_{EGRESS,INGRESS}`, `SO_MARK`, `AF_VSOCK`, `/dev/net/tun` (`levia_kernel/image/src/devices.rs`).
- **Graphics sync foundation**: `dma_buf` (`DMA_BUF_IOCTL_SYNC`, `EXPORT_SYNC_FILE`, `IMPORT_SYNC_FILE`), `sync_file` (`levia_kernel/image/src/drm.rs`), `drm_syncobj`, and virtio-gpu blob/context-init/UUID command declarations (`levia_kernel/image/src/virtio_gpu.rs`).

### Missing Primitives — Ordered by Criticality

#### 4A. `PR_SET_VMA` (`PR_SET_VMA_ANON_NAME`, `0x53564d41`)
- Add optional anonymous VMA naming on `Vma` (`levia_kernel/image/src/usermm.rs`), wire `sys_prctl`, and emit `[anon:<name>]` in `/proc/<pid>/{maps,smaps}` for Bionic, Scudo, ART, and `libmeminfo`.

#### 4B. DMA-BUF Heaps (`/dev/dma_heap/system` + `DMA_HEAP_IOCTL_ALLOC`)
- Build `/dev/dma_heap/system` (and optional `ashmem`-over-`memfd` compat shim for older APKs) directly atop existing `drm.rs` `dma_buf` + `sync_file` objects for zero-copy Gralloc / SurfaceFlinger / Camera / Codec2 buffers.

#### 4C. Binder IPC (`binderfs`, `/dev/{binder,hwbinder,vndbinder}`) — Mandatory Blocker
- Implement `binderfs` mount, `BINDER_WRITE_READ`, `BC_TRANSACTION`/`BC_REPLY`/`BC_TRANSACTION_SG`, object/FD translation (`BINDER_TYPE_{BINDER,HANDLE,FD,FDA,PTR}`), per-process 1-copy mmap ring buffer, death notifications, and `BINDER_FREEZE` / `BINDER_GET_FROZEN_INFO` integrated directly with Track B's zero-wakeup freezer.
- **Performance advantage over stock Linux**: bake **Verus-verified priority + `uclamp` inheritance** directly into Binder transactions from day one and use fine-grained per-process locking to beat stock Linux's contended `binder_proc` lock.

#### 4D. SELinux (`selinuxfs`, `security.selinux` xattrs, `SO_PEERSEC`, `SCM_SECURITY`, `/proc/<pid>/attr/*`) — Mandatory Blocker
- **Stage 1 (Waydroid / AOSP container bring-up)**: Minimal `selinuxfs` (`/sys/fs/selinux/{enforce,status,policy,access,create,context}`), `security.selinux` xattr persistence, `/proc/<pid>/attr/{current,exec,fscreate,sockcreate}`, and `SO_PEERSEC`/`SCM_SECURITY` on Unix sockets in permissive mode so `init`, `servicemanager`, `zygote`, and `libprocessgroup` boot unmodified.
- **Stage 2 (Enforcing security parity)**: Real TE/MLS policy engine (or capability/Landlock-backed MAC bridge).

#### 4E. Android Networking (`netd` / VPN / Per-App Routing)
- Building on existing `/dev/net/tun` (`levia_kernel/image/src/devices.rs`), add:
  - `BPF_PROG_TYPE_CGROUP_SOCK_ADDR` (`connect`/`bind`/`sendmsg`/`recvmsg`) and `BPF_MAP_TYPE_LPM_TRIE`,
  - `fwmark`-based policy routing (`ip rule` / multiple FIB tables in `levia_kernel/image/src/net/ip.rs`),
  - `nftables` support (or an eBPF-native `netd` replacement in `levia_os/`).

#### 4F. Scoped Storage & Encryption
- **FUSE passthrough** (`FUSE_DEV_IOC_BACKING_OPEN`) so Android 11+ scoped storage avoids 2x context switches per read/write.
- **`idmapped` mounts** for multi-user / app UID storage views.
- **`fscrypt`** for File-Based Encryption on bare-metal hardware (deferred past container/Waydroid bring-up).

#### 4G. 60–120 fps Graphics, Input & Audio
- **Virtio-GPU Venus (Vulkan) + Cross-Domain** for zero-copy Wayland/Vulkan presentation in QEMU / VM-on-M1; native GPU driver (`msm`/`freedreno` equivalent) for bare-metal Snapdragon 8 Elite.
- **Multitouch (`ABS_MT_*`)** in `levia_kernel/image/src/input.rs`.
- **Low-latency MMAP PCM** in `levia_kernel/image/src/virtio_snd.rs` for AAudio.

---

## Execution Order & Exit Gates

| Phase | Scope | Differential Oracle & Key Verification Gate |
| --- | --- | --- |
| **0 (Done)** | Repo split, zero-C isolation, unsafe/TCB cleanup (`14/14`), Track B & C D6 | `bimg`, `bhost` 18/18, `check-verus.py` 0 err, `verify_track_c_d6.py` 6/6, `verify_track_b.py` 7/7 |
| **1** | gVisor syscall suite + arm64 `kselftest`, standalone `netdiff`/`fsdiff`, optional `levia-host-sim` | Side-by-side pass parity against `stock-linux-6.18-arm64.Image` in HVF QEMU CI |
| **2** | PMUv3 + PMI stack sampling, lock/syscall histograms, real `rusage`/`schedstat`, wakeup/idle/energy attribution, `levia-trace` Perfetto exporter | Non-zero verified `rusage`/ctxt counters, `perf record` flamegraphs, `< 0.5%` overhead when tracing disabled, valid `.pftrace` output |
| **3** | Real PELT + `uclamp` + EAS + `schedutil` + ADPF hints (removing `vruntime` `uclamp` hack) | Asymmetric big.LITTLE QEMU topology test proves high-`uclamp_min` tasks steer to big cores & low-`uclamp_max` tasks stay on little cores; Tier-0 p99 wakeup `< 1 ms` |
| **4A–4D** | `PR_SET_VMA`, `/dev/dma_heap/system`, `binderfs`/Binder (with PI+`uclamp` inheritance + freeze), minimal `selinuxfs` | Linux `kselftest` (`binder`, `dmabuf`, `uffd`) parity vs stock 6.18 + AOSP `servicemanager`/`zygote`/Waydroid boot |
| **4E–4G** | `BPF_CGROUP_SOCK_ADDR` + LPM + `fwmark` FIB tables, FUSE passthrough + `idmapped` mounts, Venus/Cross-Domain + `ABS_MT_*` + MMAP PCM | End-to-end 64-bit Android APK launch, Binder latency <= stock Linux, 60 fps Venus frame pacing, and zero-wakeup Doze freeze with `BINDER_FREEZE` |
