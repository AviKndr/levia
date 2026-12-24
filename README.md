# Levia

Levia (*Leviation*) is a pure-Rust ARM64 kernel that targets the Linux 7.3 ABI (`levia_kernel/`; not yet fully compatible: see [Known gaps](#known-gaps)) paired with a principled distribution** (`levia_os/`), plus formal verification, policy, testing, and benchmarking harnesses (`tools/`).

Levia combines modern Linux binary & ABI compatibility with Android-inspired kernel and userland primitives for a future facing OS that is structurally
a close-cousin of Linux, but targeted at modern ARMv8.4+ systems, modern power/energy efficiency/management, formal verification of ABI contracts, written in memory-safe Rust, and designed for easier iterative (AI-driven black-box) performance optimization.

---

## Highlights

- **Zero-C AArch64 Kernel (`levia_kernel/`)**: Rust sources structured into `16` subsystem library crates, a pure-Rust `vdso`, a Verus ghost-erasure proc-macro (`verus/erase`), and the standalone freestanding `image` (sizes: [Tree numbers](#tree-numbers)). Build-graph, link-map, and archive audits enforce **zero C sources or C objects** inside the kernel image (`tools/check-no-c-in-image.py --strict`).
- **Verus Formal Verification**: the 18 kernel crates verify with `0` errors (`tools/check-verus.py --no-cache`). What that covers, measured in [Tree numbers](#tree-numbers):
  - every `exec` function inside `verus!` is checked for arithmetic overflow, bounds, termination and its callees' preconditions; about two thirds of them have no `ensures`, so nothing is proved about their results. That count is ratcheted and may only fall;
  - code under `cfg(not(verus_keep_ghost))` is compiled into the kernel but never seen by Verus; those sites are counted and ratcheted too;
  - `0` `assume`/`admit`; every `#[verifier::external_body]` primitive (the trusted base) is listed in `verus/` and audited; the named security/ABI contracts are listed in `verus/contracts.policy`.
- **Ratcheted Unsafe Surface**: per-crate ceilings on unsafe blocks, `unsafe fn` and `unsafe impl` (table below; `11` of `18` crates allow none), enforced by `tools/check-unsafe-budget.py`. Block counts understate the surface, so the lines inside unsafe blocks and the `asm!`/`global_asm!` lines are reported too ([Tree numbers](#tree-numbers)).
- **Linux AArch64 ABI & Runtime Coverage**:
  - **Core & Arch**: SMP bring-up, 4-level AArch64 MMU/VMA/CoW/mremap/memfd/userfaultfd/hugepages/THP, GICv2/v3/v2m, PL011 UART, PL031 RTC, PSCI, PCIe ECAM + MSI, and VirtIO (`blk`, `net`, `gpu` + virgl, `snd`, `input`, `rng`, `fs`, `console`, `balloon`)
  - **Storage & Integrity**: verified `ext4` + `jbd2` journaling, `overlayfs`, `EROFS` (flat & LZ4), `fs-verity`, `dm-verity`, `composefs`, and `zram`
  - **Security & Networking**: Sans-IO IPv4/IPv6/TCP/UDP/Unix/Netlink/Packet/Raw/vsock/XFRM stack, `seccomp` (`SECCOMP_RET_USER_NOTIF`), Landlock, namespaces/cgroups, and eBPF verifier + AArch64 JIT (`BPF_CGROUP_INET_{EGRESS,INGRESS}`, BTF, ringbuf)
  - **Power, Scheduling & Checkpoint/Restore**: event-driven 0-wakeup `cgroup.freeze`, PSI (`/proc/pressure/{cpu,memory,io}` + `EPOLLPRI`), `cpu.uclamp.{min,max}`, `CLOCK_BOOTTIME_ALARM` + `EPOLLWAKEUP` + `/sys/power/wakeup_count` + `s2idle`, pure-Rust 5-symbol vDSO, and the CRIU kernel primitives (`PR_SET_MM_MAP`, `clone3` `set_tid`); `criu dump` and `restore` work on a test process, with warnings (see [Known gaps](#known-gaps))
- **Power- & Lifecycle-First Distro (`levia_os/`)**: Declarative NixOS + Home Manager + Niri + Dux paired with three Rust system daemons:
  - **`avos-lifecycled`** — 5-tier cgroup placement, standby bucket decay, Tier-2 leases, zero-wakeup freeze, and Wayland clipboard guard
  - **`avos-dozed`** — Light/Deep Doze state machine, maintenance windows, eBPF cgroup socket gating, UnifiedPush wakes, and `wakeup_count` / `s2idle` suspend
  - **`avos-memd`** — PSI pressure monitoring, `process_madvise(MADV_PAGEOUT)` to `zram`, and non-destructive process snapshot/restore

---

## Repository Layout

```text
levia/
├── LICENSE                 # Apache License, Version 2.0
├── PLAN.md                 # Security/integrity remediation plan (A0-A9) with status markers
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
| `vdso` | Pure-Rust AArch64 userspace `vdso.so` (`LINUX_2.6.39` symbols, `deny(unsafe_op_in_unsafe_fn)`) | `18 / 7 / 0` |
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
# Runs all 20 host-platform Rust test targets in an isolated --output_base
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

# README's tree numbers are generated; CI fails if they are stale
python3 tools/check-doc-claims.py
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

# Track C D6 kernel primitive validation (PSI, uclamp, alarms, eBPF, EROFS/verity, CRIU primitives)
python3 tools/verify_track_c_d6.py --kernel rust

# Additional smoke, parallel LTP, soak, and benchmark suites
./tools/m12a-smoke.sh
./tools/m12b-smoke.sh
./tools/debug-smoke.sh
./tools/ltp-parallel.sh --help

# Differential suites (gVisor syscall tests + kselftests) against stock Linux 7.3,
# then group and triage the regressions
python3 tools/diff-suites.py --jobs 2
python3 tools/triage-diff-suites.py --root-causes docs/diff-suites-root-causes.json --out docs/diff-suites-triage.md

# Remediation regression probes (also runnable on the stock kernel as an oracle)
python3 tools/verify_remediation.py
python3 tools/verify_remediation.py --oracle --kernel .build/vm/stock-linux-7.3-arm64.Image
```

---

## Tree Numbers

Measured from the tree by `tools/check-doc-claims.py`; CI fails when this table is stale.

<!-- tree-stats:begin -->
<!-- generated by tools/check-doc-claims.py --write; CI fails if stale -->
| Measure | Value |
|---|---|
| Rust source files under `levia_kernel/` | 270 (250 non-test) |
| Lines in them | 403,024 |
| Subsystem crate directories (`levia_kernel/crates/`) | 16 |
| Bazel `rust_library` / `rust_test` targets | 20 / 20 |
| Crates the Verus gate covers | 18 |
| `exec` functions in `verus!` | 10,828 |
| …of which have no `ensures` | 7,146 (ratchet: may only fall) |
| `ensures` clauses | 4,276 |
| `proof` / `spec` functions | 415 / 1,189 |
| Named contracts (`verus/contracts.policy`) | 92 |
| `#[verifier::external_body]` (audited TCB) | 14 |
| Loops/recursion exempt from `decreases` | 217 |
| `cfg(not(verus_keep_ghost))` sites (code Verus never checks) | 588 (ratchet: may only fall) |
| `unsafe` blocks / `unsafe fn` / `unsafe impl` | 43 / 24 / 9 |
| Lines inside `unsafe` blocks | 1,972 |
| `asm!` / `global_asm!` lines | 2,419 |
<!-- tree-stats:end -->

---

## Known Gaps

Measured shortfalls, not roadmap items; [PLAN.md](PLAN.md) has the full list with evidence.

- **ABI parity is incomplete.** On images b93–b96, b98, b99, b101, b102, b104, b111–b113, b118, b120, b122, b123, b125, b128 and b129 the differential suites (gVisor syscall tests and kselftests, about 2,177 cases) found no case that passes on stock Linux 7.3 and fails on Levia in 51 of 53 runs. One on b101 failed four `pidfd_test` cases on a timing check ([`docs/results/2026-12-13/b101.md`](docs/results/2026-12-13/b101.md)), and one on b118 failed a `posix_timers` case, fixed in batch 64 ([`docs/results/2026-12-22/b114-b129.md`](docs/results/2026-12-22/b114-b129.md)). They cover only what those tests exercise, and they compare cases, not exit codes: in all 14 runs from b95 to b101 that reached it, Levia's `pidfd_test` timed out in its eighth test, which stock skips, and none counted it (the logs of earlier runs are gone). The cause, a lost SIGCONT, is fixed in batch 45; on b102 and b104 the test finishes in all three runs, and the whole-second checks it failed once on b101 passed in 20 of 20 runs alone on b104 ([`docs/results/2026-12-13/b104.md`](docs/results/2026-12-13/b104.md)). In LTP's syscalls and socket lists on b98, b104, b111 and b113, the one test that passes on stock and not on Levia is `delete_module02`, which needs loadable modules (b81 had 15 such tests: [`docs/results/2026-12-10/ltp-b81.md`](docs/results/2026-12-10/ltp-b81.md)). Probes have found differences that no suite tests (the items below). Where the suites did disagree, [`docs/diff-suites-triage.md`](docs/diff-suites-triage.md) (b81) groups the cases by root cause.
- **Scheduling differs from Linux under CPU load.** When a waker and the thread it wakes are pinned to one CPU, Levia runs the woken thread before the waker returns from the wakeup, every time; stock Linux 7.3 almost never does when idle, and about a third of the time with busy tasks ([`docs/results/2026-12-13/b95.md`](docs/results/2026-12-13/b95.md)). With 12 CPU-bound tasks on 2 CPUs, kselftest `seccomp_bpf`'s `tsync_vs_dead_thread_leader` failed in 1 of 8 runs on b98 and 2 of 8 on b96 (0 of 5 on stock), and the whole binary took 8.5–9.7 s against stock's 5.1 s ([`docs/results/2026-12-13/b98.md`](docs/results/2026-12-13/b98.md)). On b129 it failed in 7 of 40 runs over 10 boots (7 to 15 of 40 on the images from b111 on). On b113 runs took 8.5–9.5 s in six boots and 4.0–5.0 s in the other four ([`docs/results/2026-12-18/b105-b113.md`](docs/results/2026-12-18/b105-b113.md)). Neither cause is established.
- **Android app launches are slow at times when memory is full.** Levia reclaims memory only in the task that needs it; it has no background reclaim like Linux's `kswapd`. In loops of launches on b129 a few took 3 to 11 s, and on b130, the same code laid out differently, one in ten boots ended at a launch that hit the loop's 20 s limit. In a lighter loop without the Cromite browser, 6 of 1,500 launches took over 2 s on b128 (longest 5.9 s) and none did on Google's kernel. On b128 one long loop ran out of memory and hung ([`docs/results/2026-12-22/b114-b129.md`](docs/results/2026-12-22/b114-b129.md)).
- **A tracer can see a traced process's exit after its parent.** A tracer's `wait()` reports the exit of a task it traces, but the task's real parent can reap the zombie first; Linux holds the zombie for the tracer. A traced leader that exits before its other threads is reported once the whole process has exited.
- **SELinux boots permissive.** The kernel starts with `enforce = 0`, has no `enforcing=` command-line parser, and has no AVC cache; the Android images pass `androidboot.selinux=permissive`. Policy is enforced only after something writes `1` to `/sys/fs/selinux/enforce`.
- **Some per-task state is per process.** Credentials, securebits and seccomp filters are per thread, as in Linux, but ambient capabilities, `no_new_privs` and the parent-death signal are shared by a process's threads.
- **`mremap` does not move a range that spans several mappings.** Linux 6.17+ moves such a range when the call uses `MREMAP_FIXED | MREMAP_MAYMOVE` and keeps the length; Levia returns `EFAULT` for any range that spans mappings, so the caller gets an error, never a partial move.
- **A bind mount reports a different `st_dev` from its source.** On the initramfs root, a directory bound with `mount(MS_BIND)` and a file attached with `open_tree(OPEN_TREE_CLONE)` and `move_mount` show a new `st_dev`; Linux keeps the source's. Levia derives `st_dev` from the mount for filesystems not backed by a block device. A mount of a pidfd is the exception: it reports the pidfd's own `st_dev`.
- **Some paths of moved or removed files differ.** `/proc/<pid>/cwd` and `/proc/<pid>/fd/N` for a removed directory or file read the old path with ` (deleted)`, as on Linux, and an fd follows a rename of the file it was opened by. But a file under a renamed directory keeps its old path; a file opened by a name that was removed while another link remains, an `O_TMPFILE` file and a memfd do not read as on Linux; and a file's rename record is dropped after 256 later renames of other files.
- **CRIU has checkpointed only test processes, with warnings.** On b111, b113, b128 and b129 `criu dump` and `criu restore` of a ticking test process exit 0 and the restored process keeps running, and Track B's memd checkpoint and restore (`b3_snapshot_resume`) passes ([`docs/results/2026-12-18/b105-b113.md`](docs/results/2026-12-18/b105-b113.md)). CRIU warns and goes on where Levia lacks what it asks for: the network namespace of a tun device or socket (`SIOCGSKNS`), opening a unix socket's file (`EFAULT`), `PTRACE_GET_RSEQ_CONFIGURATION`, binfmt_misc, `PAGEMAP_SCAN`'s `PAGE_IS_GUARD` flag, and an inet socket's shutdown state.
- **iptables covers the extensions Android netd and common host firewalls load, not all of them.** `rpfilter`, `quota2`, the `IDLETIMER`, `CT` and `MASQUERADE` targets, and `-m policy` with per-state criteria or `--strict` are refused when the table is loaded (never accepted and ignored). Loading does not check which hooks reach a rule (Linux rejects `-m policy --dir out` reachable from INPUT) and does not reject jump loops; instead a packet that walks more than 1024 rules in one hook is dropped.
- **Keyrings are simplified.** Thread keyrings and session/process bindings are per process (a new thread does not get its own thread keyring), and keyrings and keys are never freed: an unlinked keyring or one whose last holder exited stays allocated until reboot.
- **Some limits differ from Linux.** A process holds at most 64 supplementary groups (`setgroups` with more is `ENOMEM`; Linux allows 65,536). An AF_UNIX datagram socketpair queues 1,657 one-byte datagrams before `EAGAIN` where Linux queues 278 (b101): Levia bounds a datagram sender by the receiver's buffer, Linux by the sender's. Only the 2 MiB huge page size is offered (Linux on arm64 also has 64 KiB, 32 MiB and 1 GiB). `kernel.threads-max` is checked against user tasks only; Linux also counts kernel threads.
- **`SS_AUTODISARM` is accepted but not acted on.** `sigaltstack` takes the flag, but Levia does not disarm the alternate stack while a handler runs on it, does not restore the stack from `uc_stack` at `sigreturn`, and does not report the flag back.
- **There are no loadable modules.** `init_module`, `finit_module` and `delete_module` return `ENOSYS`, as on a Linux kernel built without `CONFIG_MODULES`; LTP's `delete_module02` reports TCONF.
- **Scoped `openat2` lacks Linux's final check.** `RESOLVE_BENEATH`/`RESOLVE_IN_ROOT` refuse `..` with `EAGAIN` while a rename or mount change could move the walk out of scope, but Levia does not repeat Linux's defence-in-depth `complete_walk` `path_is_under` test on the result. A lookup that races a rename can therefore return a file that was inside the scope when it was found and has since moved out, where Linux returns `EXDEV`.
- **MTE tag checking has never run.** The HVF test machine (Apple M1) has no MTE, and the TCG `-cpu max` boot does not enable `virt,mte=on`. Only the tagged-address ABI (`PR_SET_TAGGED_ADDR_CTRL`) is tested.
- **uclamp/EAS placement is untested on asymmetric CPUs.** QEMU's CPUs all have the same capacity, so `cpu.uclamp.*` is checked as an interface (Track C), but capacity-aware placement has only host tests.
- **Writes by a non-root owner to a file with no suid/sgid/caps bits** pay one attribute lookup per write to decide whether to clear them (Linux caches that answer in `S_NOSEC`).
- **Benchmark numbers** come from `tools/bench_full_matrix.py` (5 interleaved runs per tier, scored with a noise margin by `tools/check-bench-victory.py`); see `benchmarks/` for dated summaries with the commit and flags each was measured at. On QEMU/HVF, the latest run ([`benchmarks/2026-12-24-b129/`](benchmarks/2026-12-24-b129/README.md)) had 319 like-for-like comparisons with stock 7.3 and Android GKI: 283 WIN, 22 TIE, 14 LOSS (b113: 272 WIN, 32 TIE, 15 LOSS; b81: 287 WIN, 23 TIE, 9 LOSS). It lists every loss and every metric that moved since b113; b81's caveats ([`benchmarks/2026-12-11-b81/`](benchmarks/2026-12-11-b81/README.md)) list where a win partly measures a syscall-entry shortcut or an unexplained wakeup gap.

---

## License

Licensed under the **Apache License, Version 2.0** ([LICENSE](LICENSE)).
