# Benchmarks: final image b81 (2026-12-11)

| | |
|---|---|
| Kernel source | commit `7ee4239` (batches 1–11), built with `tools/bimg --nostamp` |
| Levia image | `Image.b81`, SHA-256 `221db66c4df057bdcf17c09f554578b9611a3fc9035299c515df9a7b0348c049` |
| Opponents | stock Linux 7.3 (`.build/vm/stock-linux-7.3-arm64.Image`), Android GKI 6.18 (`.build/vm/android17-6.18-arm64.Image`) |
| Harness | `tools/bench_full_matrix.py` at `a036f86`, plus the `check-bench-victory.py` run-count fixes committed with this file. Defaults: 5 core and 5 sub runs in Tier 1, 5 distro runs, 15 s sustained runs |
| Command | `LEVIA_KERNEL_IMAGE=.build/results/remediation/Image.b81 python3 -u tools/bench_full_matrix.py`, then `python3 tools/check-bench-victory.py --levia bench_results.json --json-out victory.json` (default margin 2% and α 0.05) |
| Host | Apple M1 Pro, 10 cores, 16 GiB, macOS, QEMU with HVF. Run 2026-12-11 00:04–00:36 PST. One unrelated QEMU VM (the owner's) was idling at 1–3% CPU throughout |

## Method

All three kernels run in one session, interleaved per run (Levia, stock, Android, then again), 5 runs per tier. A comparison is a WIN or LOSS only when the medians differ by at least 2% **and** a Mann-Whitney U test over the 5+5 runs gives p < 0.05. Everything else is a TIE, never a win. `victory.txt` lists every comparison; `victory.json` has the per-run values; `bench_results.json` has the raw results.

## Results

**319 like-for-like comparisons: 287 WIN, 23 TIE, 9 LOSS.** All have 5 runs per side.

Not counted: 43 Android comparisons from Tiers 2, 3 and 4b. The harness's Android distro initramfs has no `switch_root` (`/autorun.sh: exec: switch_root: not found`), so systemd never started and those tiers ran with a minimal fallback root (`fallback_nixos_root`). This is a harness gap, not an Android limitation. Its boot time, memory and idle-wakeup numbers measure a smaller userspace, not the kernel. They are still printed in `victory.txt`, and `--strict-all-android` would count their losses.

| Tier | WIN | TIE | LOSS |
|---|---|---|---|
| 1: kernel microbenchmarks (bare initramfs) | 200 | 2 | 4 |
| 2: distro boot, idle, memory, syscalls | 10 | 4 | 1 |
| 3: real apps on NixOS | 10 | 9 | 0 |
| 4a: sustained load (bare) | 65 | 1 | 4 |
| 4b: sustained distro load | 2 | 7 | 0 |

| Opponent | WIN | TIE | LOSS |
|---|---|---|---|
| stock73 | 156 | 21 | 4 |
| android17 | 131 | 2 | 5 |

### Every loss

| Metric | vs | Levia | Opponent | Δ | p |
|---|---|---|---|---|---|
| `T1.bench_systems.smp4_futex_uncontended` | stock73 | 81.06 | 37.17 | -118.1% | 0.008 |
| `T1.bench_systems.smp4_pipe_pingpong` | stock73 | 173.35 | 98.63 | -75.8% | 0.008 |
| `T1.bench_systems.smp4_futex_uncontended` | android17 | 81.06 | 38.95 | -108.1% | 0.032 |
| `T1.bench_systems.smp4_pipe_pingpong` | android17 | 173.35 | 107.77 | -60.9% | 0.032 |
| `T2.workload.stat_tmp` | stock73 | 1091.26 | 362.35 | -201.2% | 0.008 |
| `T4a.sust_ext4_mix.p95` | stock73 | 274833.0 | 261750.0 | -5.0% | 0.032 |
| `T4a.sust_ext4_mix.p95` | android17 | 274833.0 | 249125.0 | -10.3% | 0.008 |
| `T4a.sust_ext4_mix.p99` | android17 | 294000.0 | 287167.0 | -2.4% | 0.048 |
| `T4a.sust_ext4_mix.late_p99` | android17 | 296250.0 | 276334.0 | -7.2% | 0.008 |

Units follow each benchmark: ns per operation in Tiers 1 and 2, ns latency percentiles in Tier 4a. Lower is better except for throughput (`ops_s`, `req_s`, `mb_s`) and free memory.

### Ties

| Metric | vs | Levia | Opponent | Δ | p |
|---|---|---|---|---|---|
| `T1.bench_subspan.fork_8mb_fork_call` | android17 | 37148.2 | 45958.32 | +19.2% | 0.056 |
| `T1.bench_systems.proc_meminfo` | android17 | 1390.06 | 1779.5 | +21.9% | 0.095 |
| `T2.meminfo.MemAvailable` | stock73 | 1628558.0 | 1618820.0 | +0.6% | 0.690 |
| `T2.workload.getpid` | stock73 | 143.19 | 242.26 | +40.9% | 0.095 |
| `T2.workload.pipe_pingpong` | stock73 | 412.93 | 492.54 | +16.2% | 0.095 |
| `T2.workload.open_close_tmp` | stock73 | 900.99 | 1155.64 | +22.0% | 0.095 |
| `T3.app_a.p99_ms` | stock73 | 4.77 | 4.965 | +3.9% | 0.421 |
| `T3.app_a.early_p99_ms` | stock73 | 5.043 | 5.12 | +1.5% | 0.690 |
| `T3.app_a.late_p99_ms` | stock73 | 4.649 | 4.87 | +4.5% | 0.222 |
| `T3.app_a.errs` | stock73 | 0.0 | 0.0 | equal | 1.000 |
| `T3.app_b.wall_s` | stock73 | 0.473 | 0.468 | -1.1% | 0.571 |
| `T3.app_b.mb_s` | stock73 | 50.73 | 51.23 | -1.0% | 0.690 |
| `T3.app_c.p99_us` | stock73 | 1389.71 | 691.56 | -101.0% | 0.151 |
| `T3.app_c.binder.median_us` | stock73 | 3.62 | 4.46 | +18.8% | 0.151 |
| `T3.app_c.binder.p95_us` | stock73 | 4.5 | 4.67 | +3.6% | 0.079 |
| `T4a.sust_ext4_mix.late_p99` | stock73 | 296250.0 | 290000.0 | -2.2% | 0.690 |
| `T4b.distro_sust.req_s` | stock73 | 2363.4 | 1655.08 | +42.8% | 0.151 |
| `T4b.distro_sust.early_req_s` | stock73 | 2343.86 | 1652.93 | +41.8% | 0.151 |
| `T4b.distro_sust.late_req_s` | stock73 | 2375.78 | 1657.23 | +43.4% | 0.151 |
| `T4b.distro_sust.p99_ms` | stock73 | 4.794 | 5.576 | +14.0% | 0.095 |
| `T4b.distro_sust.early_p99_ms` | stock73 | 4.777 | 5.64 | +15.3% | 0.056 |
| `T4b.distro_sust.late_p99_ms` | stock73 | 4.845 | 5.46 | +11.3% | 0.056 |
| `T4b.distro_sust.errs` | stock73 | 0.0 | 0.0 | equal | 1.000 |

## Caveats

- These are QEMU guests on one laptop, not hardware. Timings come from inside the guest.
- Runs before `a036f86` sent the wrong binder ref-count acks on every kernel (see that commit). Their binder numbers are not comparable with these.
- Cross-task wakeups on an otherwise idle machine are 10–20× faster on Levia: Tier 1 `bench_binder` (2.7 µs vs about 27 µs on both Linux kernels, 6 of the WINs) and `ctx_switch_pipe` (1.2 µs vs 26 µs). Both kernels block: Levia's binder waits through `schedule()`, and its idle loop executes WFI, so this is not a spin-wait artifact. On the busy NixOS distro (Tier 3 App C), the binder gap is small: Levia 2.8 µs vs stock 3.2–4.0 µs. The cause of the idle-machine gap has not been established.
- Levia answers seven syscalls at syscall entry, before the generic dispatch: `getpid`, 1-byte pipe `read`/`write`, `pread64`/`pwrite64`, `FUTEX_WAKE` and zero-timeout `epoll_pwait`. The `getpid` (+45%), `futex_wake_empty` (+48%) and pread WINs partly measure that shortcut. PLAN.md, open items, explains why they were kept. `smp4_pipe_pingpong` is a LOSS to both Linux kernels anyway.
- The largest loss is Tier 2 `stat_tmp` (`stat()` on a tmpfs path): 3.0× slower than stock 7.3.
