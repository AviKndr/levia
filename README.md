# Levia

Levia (*Leviation*) is a clean-room pure-Rust ARM64 Linux-ABI-compliant (as of Linux 7.2) kernel (`levia_kernel/`) paired with a principled distribution** (`levia_os/`), plus formal verification, policy, testing, and benchmarking harnesses (`tools/`).

Levia combines modern Linux binary & ABI compatibility with Android-inspired kernel and userland primitives for a future facing OS that is structurally
a close-cousin of Linux, but targeted at modern ARMv8.4+ systems, modern power/energy efficiency/management, formal verification of ABI contracts, written in memory-safe Rust, and designed for easier iterative (AI-driven black-box) performance optimization.

---

## Highlights

- **Zero-C AArch64 Kernel (`levia_kernel/`)**: ~339K lines across `256` Rust source files structured into `16` subsystem library crates, a pure-Rust `vdso`, a Verus ghost-erasure proc-macro (`verus/erase`), and the standalone freestanding `image`. Build-graph, link-map, and archive audits enforce **zero C sources or C objects** inside the kernel image (`tools/check-no-c-in-image.py --strict`).
- **Verus Formal Verification**: All **18 kernel crates** verify with **0 errors**:
  - `21,839` verified items (`9,607` `exec` functions, `398` `proof` functions, `1,131` `spec` functions, `4,247` constants)
  - `3,882` `ensures` clauses, `3,001` `requires` clauses, and `71` named security/ABI/correctness/speed contracts
  - `0` `assume`/`admit`, `0` `exec` functions outside `verus!`, `0` verification debt, and `14/14` explicitly audited TCB `#[verifier::external_body]` primitives
- **Strict Unsafe Surface**: `46` unsafe blocks (`25` in the kernel, `21` scoped inside `vdso`), `24` unsafe functions (`17` in the kernel, `7` in `vdso`), and `9` unsafe impls across the entire 18-crate workspace (`11` of `18` crates contain zero unsafe code), ratcheted by `tools/check-unsafe-budget.py`.
- **Modern Linux AArch64 ABI & Runtime Parity**:
  - **Core & Arch**: SMP bring-up, 4-level AArch64 MMU/VMA/CoW/mremap/memfd/userfaultfd/hugepages/THP, GICv2/v3/v2m, PL011 UART, PL031 RTC, PSCI, PCIe ECAM + MSI, and VirtIO (`blk`, `net`, `gpu` + virgl, `snd`, `input`, `rng`, `fs`, `console`, `balloon`)
  - **Storage & Integrity**: verified `ext4` + `jbd2` journaling, `overlayfs`, `EROFS` (flat & LZ4), `fs-verity`, `dm-verity`, `composefs`, and `zram`
  - **Security & Networking**: Sans-IO IPv4/IPv6/TCP/UDP/Unix/Netlink/Packet/Raw/vsock/XFRM stack, `seccomp` (`SECCOMP_RET_USER_NOTIF`), Landlock, namespaces/cgroups, and eBPF verifier + AArch64 JIT (`BPF_CGROUP_INET_{EGRESS,INGRESS}`, BTF, ringbuf)
  - **Power, Scheduling & Checkpoint/Restore**: event-driven 0-wakeup `cgroup.freeze`, PSI (`/proc/pressure/{cpu,memory,io}` + `EPOLLPRI`), `cpu.uclamp.{min,max}`, `CLOCK_BOOTTIME_ALARM` + `EPOLLWAKEUP` + `/sys/power/wakeup_count` + `s2idle`, pure-Rust 5-symbol vDSO, and CRIU checkpoint/restore support
- **Power- & Lifecycle-First Distro (`levia_os/`)**: Declarative NixOS + Home Manager + Niri + Dux paired with three Rust system daemons:
  - **`avos-lifecycled`** — 5-tier cgroup placement, standby bucket decay, Tier-2 leases, zero-wakeup freeze, and Wayland clipboard guard
  - **`avos-dozed`** — Light/Deep Doze state machine, maintenance windows, eBPF cgroup socket gating, UnifiedPush wakes, and `wakeup_count` / `s2idle` suspend
  - **`avos-memd`** — PSI pressure monitoring, `process_madvise(MADV_PAGEOUT)` to `zram`, and non-destructive process snapshot/restore

---

## Repository Layout

```text
levia/
├── LICENSE                 # Apache License, Version 2.0
├── PLAN.md                 # Post-split roadmap (testing, observability, EAS, Android)
├── MODULE.bazel            # Hermetic Bazel module definition (LLVM 20.1.0 + Rust 1.90.0)
├── BUILD.bazel             # Freestanding aarch64_freestanding toolchain & platform
├── .bazelrc                # Build configs (aarch64_freestanding default, host, fast)
├── .bazelversion           # Pinned Bazel version (9.2.0)
├── bazel/                  # Starlark Rust & LLVM cc_toolchain rules
├── levia_kernel/           # Pure-Rust AArch64 Linux-ABI kernel
│   ├── crates/             # 16 modular kernel subsystem crates
│   ├── image/              # Standalone freestanding kernel image + linker script
│   ├── vdso/               # Pure-Rust AArch64 userspace vDSO (vdso.so)
│   ├── verus/              # Ghost erasure proc-macro & Verus policies
│   ├── crate-graph.policy  # Acyclic crate dependency allowlist
│   └── unsafe-budget.policy# Per-crate unsafe ceilings
├── levia_os/               # Declarative NixOS + Niri + DMS + Rust power/lifecycle daemons
│   ├── flake.nix           # System & Home Manager configurations + ext4 builders
│   ├── daemons/            # avos-lifecycled, avos-dozed, avos-memd
│   ├── nixos/              # Base, Niri, desktop, virt hardware, power & image modules
│   ├── home/               # Home Manager profiles
│   ├── build-image.sh      # Docker/Colima Nix ext4 image builder
│   ├── run.sh              # QEMU launcher (headless or Cocoa/virgl GUI)
│   └── verify-phase.py     # Boot-to-shell/desktop phase verifier
└── tools/                  # Build, Verus, policy, QEMU, LTP, and benchmark harnesses
```

### Kernel Crate Architecture (`levia_kernel/`)

All internal dependencies are strictly acyclic and checked against `levia_kernel/crate-graph.policy`:

| Crate | Purpose | Production `unsafe` Ceiling (`blk / fn / impl`) |
| --- | --- | --- |
| `crates/collections` | Formally verified `VerifiedArena` and `VerifiedMap` primitives | `0 / 0 / 0` |
| `crates/uapi` | `#[repr(C)]` Linux/arm64 userspace ABI structs and signal bitmasks | `0 / 0 / 0` |
| `crates/dt` | Clean-room Flattened Device Tree (FDT) parser | `0 / 0 / 0` |
| `crates/ext4` | Pure-Rust `ext4` + `jbd2` journal implementation | `1 / 0 / 0` |
| `crates/mm` | Buddy & slab allocators, page frames, and page-table descriptors | `10 / 15 / 0` |
| `crates/sync` | Spinlocks, mutexes, rwsems, semaphores, lockdep, and RCU | `2 / 0 / 6` |
| `crates/vfs` | Mount namespaces, `synthfs`, `ramfs`, CPIO/gzip, and `ext4` VFS adapter | `0 / 0 / 0` |
| `crates/image_arch` | AArch64 sysregs, MMU, GIC, timers, PSCI, EFI, PCIe, and VirtIO base | `5 / 2 / 3` |
| `crates/image_bpf` | eBPF verifier, BTF validator, interpreter, and AArch64 JIT | `0 / 0 / 0` |
| `crates/image_fs` | `overlayfs`, file locks, ELF64 loader, and module verification cores | `0 / 0 / 0` |
| `crates/image_io` | Block/zram/storage, `io_uring`, `aio`, `fuse`, `fanotify`, `uffd`, DRM cores | `0 / 0 / 0` |
| `crates/image_mm_sched` | Verified VMA, scheduler state, and cgroup v2 cores | `4 / 0 / 0` |
| `crates/image_net` | Sans-IO IPv4/IPv6/TCP/UDP/Unix/Netlink/Packet/Raw/vsock stack | `0 / 0 / 0` |
| `crates/image_proc` | Process/task state, signals, `ptrace`, `nsproxy`, IPC, `mqueue`, `futex` | `0 / 0 / 0` |
| `crates/image_sec` | DAC/capabilities, `seccomp`, `Landlock`, eBPF security, keyrings | `0 / 0 / 0` |
| `crates/image_tty` | Device routing, `termios`, and TTY line-discipline cores | `0 / 0 / 0` |
| `vdso` | Pure-Rust AArch64 userspace `vdso.so` (`LINUX_2.6.39` symbols, `deny(unsafe_op_in_unsafe_fn)`) | `21 / 7 / 0` |
| `image` | Standalone freestanding kernel image (`exceptions`, syscalls, VirtIO drivers) | `3 / 0 / 0` |

---

## Prerequisites

- **Bazel `9.2.0`** (automatically fetches pinned LLVM `20.1.0` and Rust `1.90.0` with `aarch64-unknown-none-softfloat` via `MODULE.bazel` + `MODULE.bazel.lock`)
- **QEMU** (`qemu-system-aarch64`, with HVF acceleration on Apple Silicon; optional virgl-capable build for `--graphics`)
- **Verus** (for `tools/check-verus.py`, expected at `~/.local/verus/verus-arm64-macos/verus` or via `VERUS_BIN`)
- **Docker / Colima** (optional, for rebuilding `levia_os/` NixOS `ext4` rootfs images via `./levia_os/build-image.sh`)

---

## Quickstart

### 1. Build the Kernel Image & vDSO

```sh
# Build standalone AArch64 Image and vdso.so (-O2 release build, stamped git release)
./tools/bimg

# Fast inner-loop dev build (-Copt-level=1, multi-CGU, unstamped)
./tools/bimg --fast
```

Outputs land in `bazel-bin/levia_kernel/image/Image` and `bazel-bin/levia_kernel/vdso/vdso.so`.

### 2. Run Host Unit Tests

```sh
# Runs all 18 host-platform Rust test suites in an isolated --output_base
./tools/bhost
```

### 3. Run Verus Verification & Structural Invariants

```sh
# Verify all 18 crates with Verus and print contract coverage breakdown
python3 tools/check-verus.py --contract-report

# Structural, safety, and ABI policy checks
python3 tools/check-unsafe-budget.py
python3 tools/check-crate-graph.py
python3 tools/check-no-c-in-image.py --strict
python3 tools/check-abi.py
```

### 4. Build & Boot `levia_os`

```sh
# Build the NixOS rootfs image (base | niri | desktop)
./levia_os/build-image.sh desktop

# Boot in QEMU (headless or with virtio-gpu-gl graphics)
./levia_os/run.sh --rust
./levia_os/run.sh --rust --graphics
```

### 5. End-to-End & Differential Test Suites

```sh
# Verify NixOS boot phases (n1=base, n2=niri, n3=desktop, n4=audio)
python3 levia_os/verify-phase.py --phase n4 --rust

# Track B lifecycle/doze/memory/storage validation
python3 tools/verify_track_b.py --kernel rust

# Track C D6 kernel primitive validation (PSI, uclamp, alarms, eBPF, EROFS/verity, CRIU)
python3 tools/verify_track_c_d6.py --kernel rust

# Additional smoke, parallel LTP, soak, and benchmark suites
./tools/m12a-smoke.sh
./tools/m12b-smoke.sh
./tools/debug-smoke.sh
./tools/ltp-parallel.sh --help
```

---

## License

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE)).
