# Benchmarks: final image b113 (2026-12-19)

| | |
|---|---|
| Kernel source | commit `de369c3` (batches 1–56), built with `tools/bimg --nostamp` |
| Levia image | `Image.b113`, SHA-256 `6371699a18d2b343d126e6749002e306a95041377c03d0599964cb9ff1864ea8` |
| Opponents | stock Linux 7.3 (`.build/vm/stock-linux-7.3-arm64.Image`), Android GKI 6.18 (`.build/vm/android17-6.18-arm64.Image`) |
| Harness | `tools/bench_full_matrix.py` and `tools/check-bench-victory.py` as at `de369c3`, unchanged since `60c230f`, b81's benchmark commit. Defaults: 5 core and 5 sub runs in Tier 1, 5 distro runs, 15 s sustained runs |
| Command | `LEVIA_KERNEL_IMAGE=.build/results/remediation/Image.b113 python3 -u tools/bench_full_matrix.py`, then `python3 tools/check-bench-victory.py --levia bench_results.json --json-out victory.json` (default margin 2% and α 0.05) |
| Host | Apple M1 Pro, 10 cores, 16 GiB, macOS, QEMU with HVF. Run 2026-12-19 07:06–07:38 PST. One unrelated QEMU VM (the owner's) used 3.5% CPU before and 4.2% after; 6.6 of 8 GiB of swap was in use before and after |

## Method

As for b81 ([`../2026-12-11-b81/README.md`](../2026-12-11-b81/README.md)): all three kernels run in one session, interleaved per run, 5 runs per tier. A comparison is a WIN or LOSS only when the medians differ by at least 2% **and** a Mann-Whitney U test over the 5+5 runs gives p < 0.05. Everything else is a TIE. `victory.txt` lists every comparison.

## Results

**319 like-for-like comparisons: 272 WIN, 32 TIE, 15 LOSS** (b81: 319, 287 WIN, 23 TIE, 9 LOSS). All have 5 runs per side.

Not counted, as on b81: 43 Android comparisons from Tiers 2, 3 and 4b, which ran on the fallback root because the harness's Android initramfs has no `switch_root`.

| Tier | WIN | TIE | LOSS |
|---|---|---|---|
| 1: kernel microbenchmarks (bare initramfs) | 199 | 3 | 4 |
| 2: distro boot, idle, memory, syscalls | 11 | 3 | 1 |
| 3: real apps on NixOS | 4 | 12 | 3 |
| 4a: sustained load (bare) | 57 | 6 | 7 |
| 4b: sustained distro load | 1 | 8 | 0 |

| Opponent | WIN | TIE | LOSS |
|---|---|---|---|
| stock73 | 145 | 26 | 10 |
| android17 | 127 | 6 | 5 |

### Every loss

| Metric | vs | Levia | Opponent | Δ | p | On b81 |
|---|---|---|---|---|---|---|
| `T1.bench_systems.smp4_futex_uncontended` | stock73 | 52.12 | 36.97 | -41.0% | 0.008 | LOSS |
| `T1.bench_systems.proc_self_stat` | stock73 | 3427.92 | 1626.02 | -110.8% | 0.008 | WIN |
| `T1.bench_systems.smp4_futex_uncontended` | android17 | 52.12 | 38.64 | -34.9% | 0.008 | LOSS |
| `T1.bench_systems.proc_self_stat` | android17 | 3427.92 | 1603.42 | -113.8% | 0.008 | WIN |
| `T2.workload.stat_tmp` | stock73 | 1082.07 | 363.75 | -197.5% | 0.008 | LOSS |
| `T3.app_b.wall_s` | stock73 | 0.48 | 0.463 | -3.7% | 0.040 | TIE |
| `T3.app_b.mb_s` | stock73 | 50.01 | 51.83 | -3.5% | 0.032 | TIE |
| `T3.app_c.p99_us` | stock73 | 1923.17 | 730.67 | -163.2% | 0.008 | TIE |
| `T4a.sust_ext4_mix.ops_s` | stock73 | 12347.5 | 13452.8 | -8.2% | 0.008 | WIN |
| `T4a.sust_ext4_mix.mean_ns` | stock73 | 80945.7 | 74230.3 | -9.0% | 0.008 | WIN |
| `T4a.sust_ext4_mix.p95` | stock73 | 314917 | 263834 | -19.4% | 0.008 | LOSS |
| `T4a.sust_ext4_mix.late_p99` | stock73 | 327500 | 289833 | -13.0% | 0.008 | TIE |
| `T4a.sust_ext4_mix.ops_s` | android17 | 12347.5 | 14043.7 | -12.1% | 0.008 | WIN |
| `T4a.sust_ext4_mix.mean_ns` | android17 | 80945.7 | 71090.7 | -13.9% | 0.008 | WIN |
| `T4a.sust_ext4_mix.p95` | android17 | 314917 | 254083 | -23.9% | 0.008 | LOSS |

Units follow each benchmark: ns per operation in Tiers 1 and 2, ns latency percentiles in Tier 4a. Lower is better except for throughput (`ops_s`, `req_s`, `mb_s`) and free memory.

## Changes since b81

Stock 7.3's median moved by more than 3% between the two runs in 10 of the 45 rows below (`T1.bench_subspan.mmap_ro_mmap_only` -11%, `T1.bench_subspan.mprotect_exact_4k` -11%, `T1.bench_systems.ext4_seq_write_4k` +9%, `T1.bench_systems.smp4_pipe_pingpong` -4%, `T3.app_c.p99_us` +6%, `T3.app_c.binder.p99_us` -36%, `T4a.sust_ext4_mix.early_p99` +6%, `T4a.sust_smp4_server.early_p99` -3%, `T4a.sust_eevdf_interactive.p99` -52%, `T4a.sust_eevdf_interactive.late_p99` -55%); in the other 35 it stayed within 3%, so the host ran about as fast in both sessions. The table lists every like-for-like metric where Levia's median moved by more than 10% against stock, or the verdict against stock changed.

| Metric | Levia b81 | Levia b113 | Change | Stock b81 | Stock b113 | Verdict b81 → b113 |
|---|---|---|---|---|---|---|
| `T1.bench_deep.futex_pingpong` | 146.64 | 226.78 | +55% | 25103.6 | 24471.9 | WIN → WIN |
| `T1.bench_deep.select_16fd` | 278.46 | 346.18 | +24% | 545.05 | 543.37 | WIN → WIN |
| `T1.bench_subspan.fork_8mb_cow_1pg` | 657.14 | 563.93 | -14% | 1239.58 | 1228.65 | WIN → WIN |
| `T1.bench_subspan.mmap_ro_mmap_only` | 309.71 | 354.25 | +14% | 614.78 | 547.07 | WIN → WIN |
| `T1.bench_subspan.mprotect_exact_4k` | 770.48 | 678.84 | -12% | 1479.82 | 1310.73 | WIN → WIN |
| `T1.bench_systems.ext4_seq_write_4k` | 670.73 | 602.46 | -10% | 1114.01 | 1214.84 | WIN → WIN |
| `T1.bench_systems.ext4_write_fsync_4k` | 47266.9 | 25794.3 | -45% | 64786.4 | 66108.7 | WIN → WIN |
| `T1.bench_systems.smp4_futex_uncontended` | 81.06 | 52.12 | -36% | 37.17 | 36.97 | LOSS → LOSS |
| `T1.bench_systems.smp4_pipe_pingpong` | 173.35 | 84.62 | -51% | 98.63 | 94.74 | LOSS → TIE |
| `T1.bench_systems.proc_self_stat` | 1274.5 | 3427.92 | +169% | 1667.92 | 1626.02 | WIN → LOSS |
| `T1.bench_systems.proc_self_maps_64vma` | 3912.29 | 5780.12 | +48% | 8283.62 | 8155.33 | WIN → WIN |
| `T1.bench_systems.madvise_dontneed_64k` | 6691.5 | 5582.25 | -17% | 7486.42 | 7333.17 | WIN → WIN |
| `T2.distro.boot_wall_s` | 3.64 | 3.66 | +1% | 4.33 | 4.34 | WIN → TIE |
| `T2.distro.guest_uptime_s` | 5.3 | 5.39 | +2% | 5.77 | 5.74 | WIN → TIE |
| `T2.workload.getpid` | 143.19 | 143.74 | +0% | 242.26 | 238.49 | TIE → WIN |
| `T2.workload.pipe_pingpong` | 412.93 | 411.02 | -0% | 492.54 | 506.26 | TIE → WIN |
| `T2.workload.open_close_tmp` | 900.99 | 913.4 | +1% | 1155.64 | 1151.72 | TIE → WIN |
| `T3.app_a.req_s` | 2366.28 | 2393.99 | +1% | 2117.64 | 2140.26 | WIN → TIE |
| `T3.app_a.early_req_s` | 2358.34 | 2387.19 | +1% | 2103.53 | 2131.27 | WIN → TIE |
| `T3.app_a.late_req_s` | 2372.18 | 2403.75 | +1% | 2126.14 | 2148.76 | WIN → TIE |
| `T3.app_a.p50_ms` | 1.412 | 1.409 | -0% | 1.603 | 1.6 | WIN → TIE |
| `T3.app_a.p95_ms` | 2.711 | 2.667 | -2% | 3.054 | 3.063 | WIN → TIE |
| `T3.app_b.wall_s` | 0.473 | 0.48 | +1% | 0.468 | 0.463 | TIE → LOSS |
| `T3.app_b.mb_s` | 50.73 | 50.01 | -1% | 51.23 | 51.83 | TIE → LOSS |
| `T3.app_c.p50_us` | 3.25 | 4.08 | +26% | 46.73 | 46.29 | WIN → WIN |
| `T3.app_c.p95_us` | 4.92 | 5.58 | +13% | 91.82 | 92.53 | WIN → WIN |
| `T3.app_c.p99_us` | 1389.71 | 1923.17 | +38% | 691.56 | 730.67 | TIE → LOSS |
| `T3.app_c.binder.median_us` | 3.62 | 4.5 | +24% | 4.46 | 4.41 | TIE → TIE |
| `T3.app_c.binder.p99_us` | 4.54 | 4.58 | +1% | 7.33 | 4.66 | WIN → TIE |
| `T4a.sust_ext4_mix.ops_s` | 14883.5 | 12347.5 | -17% | 13583.6 | 13452.8 | WIN → LOSS |
| `T4a.sust_ext4_mix.mean_ns` | 67149.7 | 80945.7 | +21% | 73508.6 | 74230.3 | WIN → LOSS |
| `T4a.sust_ext4_mix.p95` | 274833 | 314917 | +15% | 261750 | 263834 | LOSS → LOSS |
| `T4a.sust_ext4_mix.p99` | 294000 | 329625 | +12% | 301958 | 302625 | WIN → TIE |
| `T4a.sust_ext4_mix.early_p99` | 291583 | 332500 | +14% | 311875 | 329083 | WIN → TIE |
| `T4a.sust_ext4_mix.late_p99` | 296250 | 327500 | +11% | 290000 | 289833 | TIE → LOSS |
| `T4a.sust_smp4_server.p99` | 7084 | 8167 | +15% | 46125 | 45208 | WIN → WIN |
| `T4a.sust_smp4_server.early_p99` | 7500 | 8625 | +15% | 46125 | 44708 | WIN → WIN |
| `T4a.sust_smp4_server.late_p99` | 6750 | 7958 | +18% | 45875 | 44542 | WIN → WIN |
| `T4a.sust_eevdf_interactive.p99` | 1667 | 1500 | -10% | 4459 | 2125 | WIN → WIN |
| `T4a.sust_eevdf_interactive.late_p99` | 1875 | 1500 | -20% | 4709 | 2125 | WIN → WIN |
| `T4b.distro_sust.req_s` | 2363.4 | 2097.05 | -11% | 1655.08 | 1662.13 | TIE → TIE |
| `T4b.distro_sust.early_req_s` | 2343.86 | 2032.7 | -13% | 1652.93 | 1660.03 | TIE → TIE |
| `T4b.distro_sust.p50_ms` | 1.421 | 1.579 | +11% | 2.115 | 2.103 | WIN → TIE |
| `T4b.distro_sust.p95_ms` | 2.738 | 3.057 | +12% | 3.732 | 3.705 | WIN → TIE |
| `T4b.distro_sust.late_p99_ms` | 4.845 | 4.899 | +1% | 5.46 | 5.466 | TIE → WIN |

## Caveats

- These are QEMU guests on one laptop, not hardware. Timings come from inside the guest.
- b81's caveats about the seven syscall-entry shortcuts and about cross-task wakeups on an idle machine still apply.
- The 45 batches between b81 and b113 fixed correctness and security bugs; none was aimed at a benchmark. Which batch moved which metric was not measured, with one exception. `proc_self_stat` opens, reads and closes `/proc/self/stat`, and a separate probe (`docs/results/2026-12-18/b105-b113.md`) puts the slowdown in opening it: 2,160 ns on b113 against 720 on stock, with b104 no faster, so it came before batch 48.
