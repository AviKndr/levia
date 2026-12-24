# Benchmarks: final image b129 (2026-12-24)

| | |
|---|---|
| Kernel source | commit `632498e` (batches 1–73), built with `tools/bimg --nostamp` |
| Levia image | `Image.b129`, SHA-256 `f1f0f7faa5fb7a2a4bff2976157d0def4351e7235ead85a1c9e04ce6da09736e` |
| Opponents | stock Linux 7.3 (`.build/vm/stock-linux-7.3-arm64.Image`), Android GKI 6.18 (`.build/vm/android17-6.18-arm64.Image`) |
| Harness | `tools/bench_full_matrix.py` and `tools/check-bench-victory.py` as at `632498e`, unchanged since b113's run. Defaults: 5 core and 5 sub runs in Tier 1, 5 distro runs, 15 s sustained runs |
| Command | `LEVIA_KERNEL_IMAGE=.build/results/remediation/Image.b129 python3 -u tools/bench_full_matrix.py`, then `python3 tools/check-bench-victory.py --levia bench_results.json --json-out victory.json` (default margin 2% and α 0.05) |
| Host | Apple M1 Pro, 10 cores, 16 GiB, macOS, QEMU with HVF. Run 2026-12-24 07:55–08:27 PST. One unrelated QEMU VM (the owner's) used 4.4% CPU before and 3.3% after; 6.5 of 8 GiB of swap was in use before and after |

## Method

As for b81 ([`../2026-12-11-b81/README.md`](../2026-12-11-b81/README.md)): all three kernels run in one session, interleaved per run, 5 runs per tier. A comparison is a WIN or LOSS only when the medians differ by at least 2% **and** a Mann-Whitney U test over the 5+5 runs gives p < 0.05. Everything else is a TIE. `victory.txt` lists every comparison.

## Results

**319 like-for-like comparisons: 283 WIN, 22 TIE, 14 LOSS** (b113: 319, 272 WIN, 32 TIE, 15 LOSS; b81: 319, 287 WIN, 23 TIE, 9 LOSS). Comparisons without 5 runs per side: 0.

Not counted, as before: 43 Android comparisons from Tiers 2, 3 and 4b, which ran on the fallback root because the harness's Android initramfs has no `switch_root`.

| Tier | WIN | TIE | LOSS |
|---|---|---|---|
| 1: kernel microbenchmarks (bare initramfs) | 202 | 3 | 1 |
| 2: distro boot, idle, memory, syscalls | 13 | 0 | 2 |
| 3: real apps on NixOS | 8 | 9 | 2 |
| 4a: sustained load (bare) | 57 | 4 | 9 |
| 4b: sustained distro load | 3 | 6 | 0 |

| Opponent | WIN | TIE | LOSS |
|---|---|---|---|
| stock73 | 154 | 19 | 8 |
| android17 | 129 | 3 | 6 |

### Every loss

| Metric | vs | Levia | Opponent | Δ | p | On b113 | On b81 |
|---|---|---|---|---|---|---|---|
| `T1.bench_systems.smp4_futex_uncontended` | stock73 | 52.03 | 36.92 | -40.9% | 0.008 | LOSS | LOSS |
| `T2.meminfo.MemAvailable` | stock73 | 1.38167e+06 | 1.60836e+06 | -14.1% | 0.008 | TIE | TIE |
| `T2.workload.stat_tmp` | stock73 | 1144.45 | 360.95 | -217.1% | 0.008 | LOSS | LOSS |
| `T3.app_b.wall_s` | stock73 | 0.475 | 0.463 | -2.6% | 0.008 | LOSS | TIE |
| `T3.app_b.mb_s` | stock73 | 50.55 | 51.86 | -2.5% | 0.008 | LOSS | TIE |
| `T4a.sust_ext4_mix.ops_s` | stock73 | 12308.6 | 13407.6 | -8.2% | 0.008 | LOSS | WIN |
| `T4a.sust_ext4_mix.mean_ns` | stock73 | 81202.1 | 74480.6 | -9.0% | 0.008 | LOSS | WIN |
| `T4a.sust_ext4_mix.p95` | stock73 | 315625 | 264375 | -19.4% | 0.008 | LOSS | LOSS |
| `T4a.sust_ext4_mix.ops_s` | android17 | 12308.6 | 14064.7 | -12.5% | 0.008 | LOSS | WIN |
| `T4a.sust_ext4_mix.mean_ns` | android17 | 81202.1 | 70981 | -14.4% | 0.008 | LOSS | WIN |
| `T4a.sust_ext4_mix.p95` | android17 | 315625 | 253542 | -24.5% | 0.008 | LOSS | LOSS |
| `T4a.sust_ext4_mix.p99` | android17 | 330041 | 288958 | -14.2% | 0.008 | TIE | LOSS |
| `T4a.sust_ext4_mix.early_p99` | android17 | 331500 | 295875 | -12.0% | 0.008 | TIE | WIN |
| `T4a.sust_ext4_mix.late_p99` | android17 | 329416 | 281459 | -17.0% | 0.008 | TIE | LOSS |

Units follow each benchmark: ns per operation in Tiers 1 and 2, ns latency percentiles in Tier 4a. Lower is better except for throughput (`ops_s`, `req_s`, `mb_s`) and free memory.

## Changes since b113

Every like-for-like metric where Levia's median moved by more than 10% against stock, or the verdict against stock changed. Stock's own median moved by more than 3% between the two sessions in 8 of these 39 rows: `T1.bench_subspan.mmap_ro_mmap_only` +13%, `T1.bench_systems.ext4_seq_write_4k` -7%, `T1.bench_systems.ext4_write_fsync_4k` -25%, `T3.app_c.ops_s` +11%, `T3.app_c.p95_us` -16%, `T3.app_c.p99_us` -14%, `T3.app_c.total_ms` -10%, `T4a.sust_smp4_server.early_p99` +7%.

| Metric | Levia b113 | Levia b129 | Change | Stock b113 | Stock b129 | Verdict b113 → b129 |
|---|---|---|---|---|---|---|
| `T1.bench_workload.mmap_munmap_4k` | 1171.98 | 1299.83 | +11% | 1758.65 | 1733.61 | WIN → WIN |
| `T1.bench_subspan.fork_1mb_total` | 88313.3 | 76041 | -14% | 191534 | 188672 | WIN → WIN |
| `T1.bench_subspan.fork_1mb_fork_call` | 20963.9 | 18595.9 | -11% | 36881.9 | 36639.7 | WIN → WIN |
| `T1.bench_subspan.fork_8mb_total` | 121252 | 91579.9 | -24% | 237940 | 238158 | WIN → WIN |
| `T1.bench_subspan.fork_8mb_fork_call` | 36853.3 | 32418.3 | -12% | 57243.3 | 56718.4 | WIN → WIN |
| `T1.bench_subspan.mmap_ro_mmap_only` | 354.25 | 356 | +0% | 547.07 | 616.23 | WIN → WIN |
| `T1.bench_systems.ext4_seq_write_4k` | 602.46 | 631.51 | +5% | 1214.84 | 1132.49 | WIN → WIN |
| `T1.bench_systems.ext4_write_fsync_4k` | 25794.3 | 23241.5 | -10% | 66108.7 | 49673.8 | WIN → WIN |
| `T1.bench_systems.smp4_pipe_pingpong` | 84.62 | 85.22 | +1% | 94.74 | 94.1 | TIE → WIN |
| `T1.bench_systems.iouring_read_4k_b8` | 3370.97 | 3760.03 | +12% | 29145.1 | 29264.1 | WIN → WIN |
| `T1.bench_systems.tcp6_loopback_rr` | 360.78 | 404.24 | +12% | 1996.97 | 2006.46 | WIN → WIN |
| `T1.bench_systems.proc_self_stat` | 3427.92 | 1671.85 | -51% | 1626.02 | 1621.35 | LOSS → TIE |
| `T1.bench_systems.proc_self_maps_64vma` | 5780.12 | 4021.67 | -30% | 8155.33 | 8183.17 | WIN → WIN |
| `T1.bench_systems.madvise_dontneed_64k` | 5582.25 | 6660.5 | +19% | 7333.17 | 7440.67 | WIN → WIN |
| `T2.distro.boot_wall_s` | 3.66 | 3.68 | +1% | 4.34 | 4.38 | TIE → WIN |
| `T2.distro.guest_uptime_s` | 5.39 | 5.38 | -0% | 5.74 | 5.77 | TIE → WIN |
| `T2.meminfo.MemAvailable` | 1.62809e+06 | 1.38167e+06 | -15% | 1.61667e+06 | 1.60836e+06 | TIE → LOSS |
| `T3.app_a.req_s` | 2393.99 | 2376.2 | -1% | 2140.26 | 2147.79 | TIE → WIN |
| `T3.app_a.late_req_s` | 2403.75 | 2384.4 | -1% | 2148.76 | 2157.8 | TIE → WIN |
| `T3.app_a.p50_ms` | 1.409 | 1.414 | +0% | 1.6 | 1.587 | TIE → WIN |
| `T3.app_a.p95_ms` | 2.667 | 2.683 | +1% | 3.063 | 3.047 | TIE → WIN |
| `T3.app_c.ops_s` | 18366.9 | 17908.8 | -2% | 12740.3 | 14143 | WIN → WIN |
| `T3.app_c.p95_us` | 5.58 | 7 | +25% | 92.53 | 77.7 | WIN → WIN |
| `T3.app_c.p99_us` | 1923.17 | 1936.83 | +1% | 730.67 | 628.75 | LOSS → TIE |
| `T3.app_c.total_ms` | 21.78 | 22.34 | +3% | 31.4 | 28.28 | WIN → WIN |
| `T4a.sust_ext4_mix.late_p99` | 327500 | 329416 | +1% | 289833 | 293292 | LOSS → TIE |
| `T4a.sust_smp4_server.early_p99` | 8625 | 7625 | -12% | 44708 | 47750 | WIN → WIN |
| `T4a.sust_smp4_server.late_p99` | 7958 | 7166 | -10% | 44542 | 44792 | WIN → WIN |
| `T4a.sust_mm_workset.p95` | 29375 | 33000 | +12% | 298125 | 295500 | WIN → WIN |
| `T4a.sust_mm_workset.p99` | 36000 | 46458 | +29% | 387958 | 386083 | WIN → WIN |
| `T4a.sust_mm_workset.early_p99` | 36584 | 47042 | +29% | 385583 | 386917 | WIN → WIN |
| `T4a.sust_mm_workset.late_p99` | 36417 | 46750 | +28% | 390542 | 385291 | WIN → WIN |
| `T4b.distro_sust.req_s` | 2097.05 | 1585.73 | -24% | 1662.13 | 1662.02 | TIE → TIE |
| `T4b.distro_sust.early_req_s` | 2032.7 | 1561.98 | -23% | 1660.03 | 1656.2 | TIE → TIE |
| `T4b.distro_sust.late_req_s` | 2161.4 | 1633.21 | -24% | 1663.08 | 1675.01 | TIE → TIE |
| `T4b.distro_sust.p50_ms` | 1.579 | 1.974 | +25% | 2.103 | 2.104 | TIE → WIN |
| `T4b.distro_sust.p95_ms` | 3.057 | 3.361 | +10% | 3.705 | 3.727 | TIE → WIN |
| `T4b.distro_sust.p99_ms` | 4.973 | 5.4 | +9% | 5.508 | 5.549 | TIE → WIN |
| `T4b.distro_sust.late_p99_ms` | 4.899 | 4.605 | -6% | 5.466 | 5.454 | WIN → TIE |

- **`MemAvailable`** is a new loss because batch 72 stopped counting the reserve that reclaim keeps free. `MemFree` moved by 1% (1,462,976 to 1,445,064 kB) and is still a WIN.
- **`T4b.distro_sust` has two modes on Levia.** Each boot is fast or slow, and the median depends on how many of the five were slow. Stock gives 1,590–1,680 requests a second in every run.

| Image | Requests a second, five runs | Slow boots |
|---|---|---|
| b81 | 2,210, 2,363, 1,451, 2,383, 2,380 | 1 |
| b113 | 2,393, 2,097, 2,398, 1,351, 1,354 | 2 |
| b129 | 2,373, 2,375, 1,549, 1,586, 1,550 | 3 |

  Five boots an image are too few to say that slow boots became more common. The cause is not known.

## Caveats

- These are QEMU guests on one laptop, not hardware. Timings come from inside the guest.
- b81's caveats about the seven syscall-entry shortcuts and about cross-task wakeups on an idle machine still apply.
- The batches between b113 and b129 fixed correctness and security bugs; none was aimed at a benchmark. Which batch moved which metric was not measured.
