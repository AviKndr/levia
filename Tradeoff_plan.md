# Levia Memory vs. CPU / Energy / Thermals Tradeoff Plan (`16+ GiB` RAM Targets)

> [!IMPORTANT]
> **Design Constraint — No Bloat, No RAM Hoarding:**
> On a 16+ GiB device, the OS must **never** statically consume a huge slice of RAM (e.g. 70%) or starve heavy user workloads (games, emulators, large browser sessions, local LLMs, compilers).
> Every optimization in this plan follows a strict two-tier memory discipline:
> 1. **Pinned / unreclaimable OS overhead stays tiny (`<= 256–384 MiB` total, ~1.5–2.5% of 16 GiB).**
> 2. **All larger CPU/energy-saving caches are soft, bounded, and instantaneously reclaimable** under allocation pressure so a foreground app can claim `12–14+ GiB` on demand without swap thrash or OOM.

---

## 1. Why Current `levia_kernel` Defaults Leave Efficiency on the Table

Several kernel memory policies are currently tuned for 2–4 GiB QEMU VMs, causing unnecessary CPU wakeups, flash I/O, decompression, hashing, and TLB walks on `>= 16 GiB` hardware:

| Subsystem | Current Setting in Code | Energy / Thermal Cost on `>= 16 GiB` Hardware |
| :--- | :--- | :--- |
| **ASID allocator** | `ASID_MAX_8` (`255` ASIDs) in [`usermm.rs`](levia_kernel/image/src/usermm.rs#L1052) despite `ASID_MAX = 65535` existing in [`mmu.rs`](levia_kernel/crates/image_arch/mmu.rs#L426) | Frequent global `TLBI` rollovers across all cores when dozens of Android/Linux processes stay warm. |
| **Unified page cache** | Hard-capped at `524,288` pages (`2 GiB`) in `pc_max_pages()` ([`usermm.rs`](levia_kernel/image/src/usermm.rs#L2217-L2237)) | Evicts hot `.so`/`.odex`/`.vdex`/APK/Nix store binaries even when `> 10 GiB` is idle, forcing flash wakeups. |
| **EROFS decompressed cache** | Fixed `64` pclusters / `64` lclusters / `64` dirs / `256` xattrs in [`erofs.rs`](levia_kernel/crates/image_fs/erofs.rs#L415-L419) | Repeated LZ4 decompression + block reads across Android APEX/system partitions. |
| **`dm-verity` verified cache** | `dm_data_cache_max()` capped at `16,384` blocks (`64 MiB`) and `DM_HASH_CACHE_MAX = 1024` (`4 MiB`) in [`dm.rs`](levia_kernel/image/src/dm.rs#L92-L96) | Evicted blocks trigger fresh flash reads + full ARMv8 SHA-256 Merkle tree walks. |
| **TLB reach (page size)** | Single 4 KiB pages on demand; THP defaults to `THP_MADVISE` ([`usermm.rs`](levia_kernel/image/src/usermm.rs#L582)); synchronous per-page zeroing | High dTLB/iTLB miss rates on ART heaps, V8/Cromite PartitionAlloc, and Vulkan buffers burn L2/DRAM energy. |
| **`zram` & KSM reclaim** | Standard mobile swap/KSM pressure curves in [`zram.rs`](levia_kernel/image/src/zram.rs), [`usermm.rs`](levia_kernel/image/src/usermm.rs), and `avos-memd` | Proactive compression/decompression and KSM page scanning waste CPU watts and heat when RAM is plentiful. |
| **Background app lifecycle** | Android `lmkd` kills cached background apps aggressively | Re-launching killed apps causes expensive cold starts (APK parse, ART/V8 JIT warmup, shader recompile). |

---

## 2. Explicit Memory Budget Model (16 GiB Reference Target)

To guarantee high `MemAvailable` and instant headroom for heavy foreground workloads, every RAM-for-energy feature is classified into one of three strictly enforced tiers:

| Memory Tier | 16 GiB Budget Ceiling | Reclaim Behavior Under Pressure | What Lives Here |
| :--- | :--- | :--- | :--- |
| **Tier 1: Hard-Pinned / Unreclaimable** | **`<= 256–384 MiB`** (`~1.5–2.5%`) | Permanent kernel structures | Core kernel + slab, `dm-verity` verified bitmaps (`32 KiB/GiB`), 16-bit ASID state, deeper per-CPU allocator magazines, pre-sized lockless hash tables. |
| **Tier 2: Soft Elastic Read/Write Caches** | **Soft cap `2.5–3.5 GiB`** (`~15–22%`, sysctl-tunable) | **Instant zero-I/O drop** via reclaim hook before swap or app kill | Unified page cache, EROFS decompressed pclusters, `dm-verity` verified blocks, pre-zeroed 64 KiB folio pool (`32–64 MiB`), RAM-backed ephemeral shader/code caches (clean pages dropped immediately; dirty flushed). |
| **Tier 3: Opportunistic Frozen App Residency** | **Only uses *surplus* RAM**, capped so `Free + Tier 2 Reclaimable >= 25–30%` (or user-configured floor) | **LRU-evicted automatically** whenever a foreground app allocates aggressively | `cgroup.freeze = 1` background apps (`avos-lifecycled` / Android cached freezer) with zero CPU/timer wakeups. |
| **User Foreground Headroom** | **`12.5–15.5 GiB` immediately available** | Guaranteed via synchronous Tier 2 drop -> Tier 3 eviction -> only then `zram` | Games, emulators, browsers, IDEs, containers, local ML models. |

---

## 3. Phased Optimization Roadmap

### Phase T1 — Hardware 16-Bit ASIDs (`~0` Extra RAM, High TLB Energy Win)
- **Target files:** [`levia_kernel/crates/image_arch/mmu.rs`](levia_kernel/crates/image_arch/mmu.rs), [`levia_kernel/crates/image_arch/sysreg.rs`](levia_kernel/crates/image_arch/sysreg.rs), [`levia_kernel/image/src/usermm.rs`](levia_kernel/image/src/usermm.rs#L1052).
- **Change:** Probe `ID_AA64MMFR0_EL1.ASIDBits` (`ReadIdAa64Mmfr0El1` already exists in `sysreg.rs`). When 16-bit ASIDs are supported (`bits == 2`), initialize `AsidAllocator::new_with_max(mmu::ASID_MAX)` (`65,535`) instead of `ASID_MAX_8` (`255`) and set `TCR_EL1.AS = 1`.
- **Tradeoff:** Virtually zero RAM cost; eliminates cross-CPU `TLBI VMALLE1IS` rollovers and TLB refill energy during heavy multi-app switching.
- **Verus impact:** Preserve existing `AsidAllocator` uniqueness invariants in `image_arch/mmu.rs`.

### Phase T2 — `dm-verity` Verified-Block Bitmap & Pressure-Elastic EROFS/DM Caches
- **Target files:** [`levia_kernel/image/src/dm.rs`](levia_kernel/image/src/dm.rs), [`levia_kernel/crates/image_fs/erofs.rs`](levia_kernel/crates/image_fs/erofs.rs), [`levia_kernel/image/src/storage.rs`](levia_kernel/image/src/storage.rs).
- **Changes:**
  1. **Verified-once bitmap (`dm.rs`):** Allocate a `1 bit / 4 KiB block` bitmap per read-only `DmVerityTable` (`32 KiB` per `1 GiB` of partition — under `256 KiB` total for all Android partitions). When a block has already passed Merkle verification and is backed by an immutable read-only device/verified cache, skip redundant leaf-to-root SHA-256 walks (with an optional strict mode sysctl for adversarial storage threat models where flash could mutate offline).
  2. **Elastic cache caps (`erofs.rs`, `dm.rs`, `storage.rs`):** Replace the tiny fixed constants (`EROFS_PCLUSTER_CACHE_MAX = 64`, `dm_data_cache_max = 16384`) with RAM-scaled soft caps (e.g., on `>= 16 GiB`: `256 MiB` `dm-verity` cache + `256 MiB` EROFS decompressed pcluster cache + `1024` EROFS dir/lcluster entries) wired directly into `shrink_caches()` so memory pressure drops them immediately to floor sizes (`16–32 MiB`) with zero I/O.
  3. **Eliminate double caching:** Ensure read-only EROFS/dm-verity pages promoted into the unified page cache (`FILE_CACHE_RESIDENT`) are evicted promptly from lower block caches to prevent storing two copies of the same 4 KiB block.
- **Tradeoff:** Up to `~512 MiB` *reclaimable* soft cache (shrinks to `<= 32 MiB` under load) + `< 512 KiB` pinned bitmaps in exchange for eliminating repeated flash wakes, LZ4 decompression, and SHA-256 hashing.

### Phase T3 — Bounded Elastic Unified Page Cache & Dirty Writeback Coalescing
- **Target files:** [`levia_kernel/image/src/usermm.rs`](levia_kernel/image/src/usermm.rs#L2217-L2237), [`levia_kernel/crates/ext4/`](levia_kernel/crates/ext4/), [`levia_kernel/image/src/storage.rs`](levia_kernel/image/src/storage.rs).
- **Changes:**
  1. **Configurable soft page-cache ceiling:** Replace the hardcoded `524,288`-page (`2 GiB`) cap in `pc_max_pages()` with a dynamic, sysctl-tunable soft ceiling (`vm.page_cache_max_pct`, default **25%** = `4 GiB` on 16 GiB RAM, bounded cleanly to `>= 64 MiB` on small VMs). Reclaim hook (`page_cache_reclaim`) trims cleanly down to active working set immediately when user allocations need physical frames.
  2. **Batched dirty writeback coalescing:** Buffer non-`fsync` dirty `ext4`/RW writes in RAM for a longer coalescing window (`30–60 s`, bounded by `vm.dirty_bytes`, e.g., `256–512 MiB`) so small SQLite/config/log updates merge into sequential bursts instead of waking UFS/NVMe storage every few seconds. Flush immediately on explicit `fsync`/`fdatasync`, suspend entry, reboot, or low-battery alert (`< 5%`).
- **Tradeoff:** Uses `2–4 GiB` of *clean, instantly reclaimable* cache only when RAM is otherwise idle; reduces flash active power, write amplification, and heat.

### Phase T4 — ARM64 `64 KiB` `CONT-PTE` Folios & Idle-Core Pre-Zeroed Page Pool
- **Target files:** [`levia_kernel/crates/image_arch/mmu.rs`](levia_kernel/crates/image_arch/mmu.rs), [`levia_kernel/image/src/usermm.rs`](levia_kernel/image/src/usermm.rs), [`levia_kernel/image/src/sched.rs`](levia_kernel/image/src/sched.rs).
- **Changes:**
  1. **`64 KiB` Contiguous PTEs (`PTE_CONT`, bit 52 on ARM64):** For aligned `>= 64 KiB` anonymous allocations (ART heap, V8/Cromite PartitionAlloc, Vulkan/DRM buffers) and sequential file mappings, allocate order-4 (`64 KiB`) contiguous frames and set the ARMv8 `CONT` hint bit across all 16 PTEs. This delivers **16× TLB reach** with a fraction of the internal fragmentation and split overhead of 2 MiB THP.
  2. **Bounded pre-zeroed pool (`32–64 MiB`):** Maintain a small lock-free per-node pool of pre-zeroed 4 KiB and 64 KiB pages, refilled lazily on little/efficiency cores when idle and drained immediately on demand (so it never reduces usable RAM).
- **Tradeoff:** `<= 64 MiB` transient zeroed pool (100% allocatable to user space) + minor `64 KiB` alignment rounding in exchange for dramatic reductions in dTLB misses, page-table walks, and fault traps on hot cores.

### Phase T5 — Pressure-Gated `zram` & KSM Bypass (Zero Steady-State Compression Watts)
- **Target files:** [`levia_kernel/image/src/zram.rs`](levia_kernel/image/src/zram.rs), [`levia_kernel/image/src/usermm.rs`](levia_kernel/image/src/usermm.rs), [`levia_os/daemons/src/bin/avos-memd.rs`](levia_os/daemons/src/bin/avos-memd.rs), [`levia_android/build-distro.py`](levia_android/build-distro.py).
- **Changes:**
  1. **Zero proactive swap on `>= 16 GiB`:** Default `vm.swappiness = 0` (and disable periodic KSM scanning) whenever `free + clean_reclaimable > 15%` of RAM.
  2. **Emergency-only `zram` activation:** Only engage `zram` compression (targeting cold, frozen Tier-3 pages first) if a user workload genuinely pushes physical consumption past `~85%` of RAM, preventing OOM spikes without paying background CPU/thermal compression taxes during normal operation.
  3. **Reclaim ordering contract:** `1) Drop clean Tier-2 caches -> 2) Evict oldest frozen Tier-3 background apps -> 3) Compress cold pages to zram -> 4) Last-resort OOM`.

### Phase T6 — Elastic Freeze-in-RAM App Residency & Ephemeral Cache Tiering
- **Target files:** [`levia_os/daemons/src/bin/avos-lifecycled.rs`](levia_os/daemons/src/bin/avos-lifecycled.rs), [`levia_os/daemons/src/bin/avos-dozed.rs`](levia_os/daemons/src/bin/avos-dozed.rs), [`levia_android/build-distro.py`](levia_android/build-distro.py).
- **Changes:**
  1. **Freeze instead of kill:** Use cgroup v2 freezer (`cgroup.freeze = 1`) to suspend background apps in RAM with **zero CPU and zero timer wakeups**, keeping `lmkd` / `avos-memd` kill thresholds relaxed while surplus RAM exists.
  2. **Strict yield to foreground:** Subscribe to PSI (`memory.pressure`) and kernel watermark events so if a heavy foreground app (game/compiler/browser) allocates rapidly, the oldest frozen background apps are evicted immediately to preserve foreground headroom.
  3. **RAM-backed ephemeral caches (`tmpfs` with size cap):** Place high-churn, non-critical caches (Vulkan/ANGLE/Mesa pipeline shader caches, browser HTTP/V8 bytecode cache, `/tmp`, dex temp dirs) in a bounded `tmpfs` (e.g. `max 512 MiB` on 16 GiB) with async periodic checkpoint-to-disk on idle/shutdown, eliminating constant tiny flash writes.

### Phase T7 — Deeper Per-CPU Magazines & Pre-Sized Lockless Hash Tables
- **Target files:** [`levia_kernel/crates/mm/`](levia_kernel/crates/mm/), [`levia_kernel/image/src/futex.rs`](levia_kernel/image/src/futex.rs), [`levia_kernel/image/src/net/tcp.rs`](levia_kernel/image/src/net/tcp.rs), [`levia_kernel/image/src/binder.rs`](levia_kernel/image/src/binder.rs).
- **Changes:** Scale per-CPU buddy/slab magazines and fixed power-of-2 hash tables (dentry, inode, futex, TCP `CONNS`, Binder handles) based on `total_kb()` (costing `~24–48 MiB` pinned RAM on `>= 16 GiB`) to cut spinlock contention and cross-cluster L3/interconnect cache-line snoop traffic.

---

## 4. Verification & Acceptance Gates

Every phase must pass Levia's existing Verus/policy gates (`check-verus.py`, `check-unsafe-budget.py`, `check-no-c-in-image.py`, `bhost`, `stress-mm-oom.sh`) plus four tradeoff-specific tests:

1. **Instant Foreground Headroom Gate (Anti-Hoarding Check):**
   - Warm up all Tier-2 caches and freeze 15+ background apps on a `16 GiB` (or scaled `4 GiB`) VM, then spawn a foreground workload allocating `80%` of total RAM in one burst.
   - **Pass criterion:** Allocation succeeds with `0` OOM kills, `< 100 ms` total reclaim stall, and `MemAvailable` accurately reflects immediately claimable RAM before the burst.
2. **Small-RAM Regression Gate (`-m 512M` and `-m 2048M`):**
   - `stress-mm-oom.sh` (`-m 512` & `-m 2048`) and Track 1/Track 2 benchmarks remain clean with zero memory regressions on smaller RAM sizes.
3. **CPU / I/O / TLB Savings Verification:**
   - Measure reductions in `pgmajfault_delta`, block read IOPS (`virtio_blk`), `dm-verity` SHA-256 invocations, EROFS LZ4 decompress calls, `AsidAllocator` rollovers, `/proc/levia/lockstat` contention, and idle wakeups (`/proc/levia/wakeups`).
4. **Energy / Thermal Verification (once paired with `REAL_DEVICE_PLAN.md`):**
   - Measure steady-state idle power (mW), app-switch energy (J), web browsing wattage, and 30-minute thermal equilibrium temperature with and without each tier enabled.
