use crate::{cgroup, mm_ext, numa, psi, sched, usermm};

#[test]
fn test_usermm_vma_split_and_frame_checked() {
    assert!(usermm::vma_range_is_wf(0x1000, 0x4000));
    assert!(!usermm::vma_range_is_wf(0x4000, 0x4000));

    let sp = usermm::split_vma_bounds(0x1000, 0x5000, 0x2000, 0x4000);
    assert_eq!(sp.mid_start, 0x2000);
    assert_eq!(sp.mid_end, 0x4000);
    assert!(sp.has_left);
    assert!(sp.has_right);

    let mut page = [0u8; 4096];
    let ptr = page.as_mut_ptr();
    assert!(usermm::frame_write_bytes_checked(ptr, 16, b"avos-mm"));
    let mut out = [0u8; 7];
    assert!(usermm::frame_read_bytes_checked(ptr, 16, &mut out));
    assert_eq!(&out, b"avos-mm");

    assert!(usermm::frame_store_u32_release_checked(ptr, 64, 0xdead_beef));
    assert_eq!(usermm::frame_load_u32_acquire_checked(ptr, 64), Some(0xdead_beef));
}

#[test]
fn test_sched_and_cgroup_helpers() {
    assert_eq!(sched::clamp_nice(-99), -20);
    assert_eq!(sched::clamp_nice(99), 19);
    assert_eq!(sched::nice_quantum(-20), 64);
    assert_eq!(sched::nice_quantum(19), 1);
    assert_eq!(sched::valid_cpu(0), true);
    assert_eq!(sched::valid_cpu(sched::SCHED_MAX_CPUS), false);

    let dir_ino = cgroup::enc_dir(7);
    let file_ino = cgroup::enc_file(7, 3);
    assert_eq!(cgroup::dec_ino(dir_ino), Some((7, 0)));
    assert_eq!(cgroup::dec_ino(file_ino), Some((7, 3)));
    assert!(cgroup::is_valid_cgroup_name(b"grp_0.slice"));
    assert!(!cgroup::is_valid_cgroup_name(b"bad/name"));
    assert_eq!(cgroup::parse_cgroup_max_limit(b"max\n"), Ok(None));
    assert_eq!(cgroup::parse_cgroup_max_limit(b"16384\n"), Ok(Some(16384)));
}

#[test]
fn test_hugetlb_pool_and_fallocate_ranges() {
    assert_eq!(usermm::hugetlb_fallocate_page_range(0, 1), Some((0, 1)));
    assert_eq!(
        usermm::hugetlb_fallocate_page_range(1, usermm::HUGE_PAGE_SIZE),
        Some((0, 2))
    );
    assert_eq!(usermm::hugetlb_punch_hole_page_range(0, 1), (0, 0));
    assert_eq!(
        usermm::hugetlb_punch_hole_page_range(0, 2 * usermm::HUGE_PAGE_SIZE - 1),
        (0, 1)
    );
    assert_eq!(
        usermm::hugetlb_punch_hole_page_range(1, usermm::HUGE_PAGE_SIZE),
        (0, 0)
    );
    assert_eq!(
        usermm::hugetlb_punch_hole_page_range(0, 2 * usermm::HUGE_PAGE_SIZE),
        (0, 2)
    );

    let mut p = usermm::HugetlbPool::new();
    p.set_nr_overcommit(2, 100);
    p.set_nr_hugepages(2, 100);
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 2, 0, 0));

    // Reserve 3 with overcommit=2 -> 1 surplus page added at reservation time.
    assert_eq!(p.reserve(3), Ok(()));
    assert_eq!((p.total, p.free, p.resv, p.surp), (3, 3, 3, 1));

    // MAP_NORESERVE fault must not steal reserved pages when surp reaches overcommit.
    assert_eq!(p.alloc_from_reserve(), Ok(()));
    assert_eq!((p.total, p.free, p.resv, p.surp), (3, 2, 2, 1));
    assert_eq!(p.alloc_from_reserve(), Ok(()));
    assert_eq!(p.alloc_from_reserve(), Ok(()));
    assert_eq!((p.total, p.free, p.resv, p.surp), (3, 0, 0, 1));

    p.free_pages(3);
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 2, 0, 0));

    // Test shrinking below reserved/in-use converts to surplus and releases on unreserve.
    p.set_nr_overcommit(3, 100);
    p.set_nr_hugepages(0, 100);
    assert_eq!(p.reserve(2), Ok(()));
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 2, 2, 2));
    p.set_nr_hugepages(1, 100);
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 2, 2, 1));
    p.set_nr_hugepages(3, 100);
    assert_eq!((p.total, p.free, p.resv, p.surp), (3, 3, 2, 0));
    p.set_nr_hugepages(2, 100);
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 2, 2, 0));
    p.set_nr_hugepages(0, 100);
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 2, 2, 2));
    p.unreserve(2);
    assert_eq!((p.total, p.free, p.resv, p.surp), (0, 0, 0, 0));

    // alloc_no_reserve rejects when only reserved free pages remain and overcommit==0.
    p.set_nr_overcommit(0, 100);
    p.set_nr_hugepages(2, 100);
    assert_eq!(p.reserve(2), Ok(()));
    assert!(p.alloc_no_reserve().is_err());

    // Batch fallocate mix (1 already reserved + 1 unreserved).
    assert_eq!(p.alloc_batch(0, 1), Ok(()));
    assert_eq!((p.total, p.free, p.resv, p.surp), (2, 1, 1, 0));
}

#[test]
fn test_swap_pte_and_overcommit_and_aslr() {
    let pte = usermm::encode_swap_pte(5, 0x1_2345);
    assert_eq!(pte & 1, 0, "swap PTE must have present/VALID bit cleared");
    assert_eq!(pte & 3, usermm::SWAP_PTE_MARKER);
    assert_eq!(usermm::decode_swap_pte(pte), Some((5, 0x1_2345)));
    assert_eq!(usermm::decode_swap_pte(0), None);
    assert_eq!(usermm::decode_swap_pte(0x4000_1001), None);

    assert_eq!(usermm::commit_limit_kb(1024_000, 256_000, 50, 0), 768_000);
    assert_eq!(usermm::commit_limit_kb(1024_000, 256_000, 50, 100_000), 356_000);

    // OVERCOMMIT_GUESS rejects single request > RAM + Swap, accepts <= RAM + Swap
    assert!(usermm::overcommit_allowed(usermm::OVERCOMMIT_GUESS, 200_000, 0, 128_000, 128_000, 50, 0));
    assert!(!usermm::overcommit_allowed(usermm::OVERCOMMIT_GUESS, 300_000, 0, 128_000, 128_000, 50, 0));

    // OVERCOMMIT_ALWAYS permits unlimited commits
    assert!(usermm::overcommit_allowed(usermm::OVERCOMMIT_ALWAYS, 9_000_000, 9_000_000, 128_000, 0, 50, 0));

    // OVERCOMMIT_NEVER enforces strict Committed_AS + add <= CommitLimit
    assert!(usermm::overcommit_allowed(usermm::OVERCOMMIT_NEVER, 64_000, 192_000, 512_000, 0, 50, 0));
    assert!(!usermm::overcommit_allowed(usermm::OVERCOMMIT_NEVER, 65_000, 192_000, 512_000, 0, 50, 0));

    let base_mmap = 0x0000_fff0_0000_0000u64;
    let rand = 0xdead_beef_cafe_1234u64;
    assert_eq!(usermm::aslr_mmap_top(base_mmap, rand, usermm::ADDR_NO_RANDOMIZE), base_mmap);
    let rnd_mmap = usermm::aslr_mmap_top(base_mmap, rand, 0);
    assert!(rnd_mmap < base_mmap);
    assert_eq!(rnd_mmap % 4096, 0);
    assert!(base_mmap - rnd_mmap < (1u64 << 30));

    let base_stack = 0x0000_ffff_ffff_0000u64;
    assert_eq!(usermm::aslr_stack_top(base_stack, rand, usermm::ADDR_NO_RANDOMIZE), base_stack);
    let rnd_stack = usermm::aslr_stack_top(base_stack, rand, 0);
    assert!(rnd_stack < base_stack && rnd_stack % 4096 == 0);
}

#[test]
fn test_oom_badness_vma_merge_thp_and_madvise() {
    assert_eq!(usermm::calc_oom_badness(1, 5000, 0, 10, 0, 10_000), None);
    assert_eq!(usermm::calc_oom_badness(42, 5000, 0, 10, usermm::OOM_SCORE_ADJ_MIN, 10_000), None);
    let s0 = usermm::calc_oom_badness(42, 300, 100, 20, 0, 10_000).unwrap();
    assert_eq!(s0, 420);
    let s_hi = usermm::calc_oom_badness(42, 300, 100, 20, 500, 10_000).unwrap();
    assert_eq!(s_hi, 5420);
    let s_lo = usermm::calc_oom_badness(42, 300, 100, 20, -900, 10_000).unwrap();
    assert_eq!(s_lo, 1);

    assert!(usermm::vmas_can_merge(0x2000, 0x2000, 3, 3, false, false, 0, 0, true, true));
    assert!(!usermm::vmas_can_merge(0x2000, 0x3000, 3, 3, false, false, 0, 0, true, true));
    assert!(!usermm::vmas_can_merge(0x2000, 0x2000, 3, 1, false, false, 0, 0, true, true));
    assert!(!usermm::vmas_can_merge(0x2000, 0x2000, 3, 3, false, true, 0, 0, true, true));
    assert!(!usermm::vmas_can_merge(0x2000, 0x2000, 3, 3, false, false, 0, 0, true, false));

    let hp = usermm::HUGE_PAGE_SIZE;
    assert!(usermm::thp_eligible_vma(usermm::THP_ALWAYS, hp, 2 * hp, hp + 0x1000, false, false, false, false));
    assert!(!usermm::thp_eligible_vma(usermm::THP_MADVISE, hp, 2 * hp, hp, false, false, false, false));
    assert!(usermm::thp_eligible_vma(usermm::THP_MADVISE, hp, 2 * hp, hp, false, true, false, false));
    assert!(!usermm::thp_eligible_vma(usermm::THP_NEVER, hp, 2 * hp, hp, false, true, false, false));
    assert!(!usermm::thp_eligible_vma(usermm::THP_ALWAYS, hp + 0x1000, 2 * hp, hp + 0x2000, false, true, false, false));
    assert!(!usermm::thp_eligible_vma(usermm::THP_ALWAYS, hp, 2 * hp, hp, true, true, false, false));

    for adv in [0u32, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 100, 101, 102, 103] {
        assert!(usermm::madvise_is_known(adv), "advice {adv} should be valid");
    }
    assert!(!usermm::madvise_is_known(99));
}

#[test]
fn test_compressed_zram_roundtrip_and_ksm_hash_cow_lru() {
    extern crate alloc;
    use alloc::collections::VecDeque;
    use alloc::sync::Arc;

    let mut dst = [0u8; 4096];
    let mut restored = [0xAAu8; 4096];

    // 1. All-zero page -> 0-byte representation & clean decompression + KSM zero detection
    let zero = [0u8; 4096];
    assert_eq!(usermm::compress_page_4k(&zero, &mut dst), 0);
    assert!(usermm::decompress_page_4k(&[], &mut restored));
    assert_eq!(restored, zero);
    let (_, hz_zero) = usermm::hash_page_4k(&zero);
    assert!(hz_zero);

    // 2. Repeated 4-byte pattern & byte runs -> high compression ratio & exact lossless roundtrip
    let mut pat = [0u8; 4096];
    for i in 0..1024 {
        pat[i * 4..i * 4 + 4].copy_from_slice(&[0x12, 0x34, 0x56, 0x78]);
    }
    pat[2000..2200].fill(0xFE);
    let clen = usermm::compress_page_4k(&pat, &mut dst);
    assert!(clen > 0 && clen < 256, "expected strong compression, got {clen}");
    restored.fill(0);
    assert!(usermm::decompress_page_4k(&dst[..clen], &mut restored));
    assert_eq!(restored, pat);

    // 3. Incompressible high-entropy page -> raw fallback (4096 bytes) & exact roundtrip
    let mut entropy = [0u8; 4096];
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    for b in &mut entropy {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *b = (x >> 8) as u8;
    }
    let elen = usermm::compress_page_4k(&entropy, &mut dst);
    assert_eq!(elen, 4096);
    restored.fill(0);
    assert!(usermm::decompress_page_4k(&dst[..elen], &mut restored));
    assert_eq!(restored, entropy);
    assert!(!usermm::decompress_page_4k(&[10], &mut restored), "truncated stream must fail");

    // 4. KSM content hashing & Arc CoW refcount sharing/breaking
    let (h1, z1) = usermm::hash_page_4k(&pat);
    let mut pat_diff = pat;
    pat_diff[1337] ^= 0x01;
    let (h2, z2) = usermm::hash_page_4k(&pat_diff);
    assert!(!z1 && !z2 && h1 != h2);

    let p_frame = Arc::new(pat);
    assert_eq!(Arc::strong_count(&p_frame), 1);
    let child_frame = Arc::clone(&p_frame);
    assert_eq!(Arc::strong_count(&p_frame), 2, "fork/KSM shares frame via Arc refcount");
    let mut cow_copy = *child_frame;
    cow_copy[0] ^= 0xff;
    drop(child_frame);
    assert_eq!(Arc::strong_count(&p_frame), 1, "remaining owner reuses sole frame");

    // 5. Active/inactive LRU promotion & second-chance reclaim progression
    let mut lru: VecDeque<(u64, bool, bool)> = VecDeque::from([
        (1, false, true),  // inactive + referenced -> promote to active
        (2, true, true),   // active + referenced -> demote ref
        (3, false, false), // inactive + unreferenced -> evict
    ]);
    let mut evicted = Vec::new();
    for _ in 0..4 {
        if let Some((id, active, referenced)) = lru.pop_front() {
            if referenced {
                lru.push_back((id, true, false));
            } else if active {
                lru.push_back((id, false, false));
            } else {
                evicted.push(id);
            }
        }
    }
    assert_eq!(evicted, vec![3]);
}

// === VR2-mm tests ===

#[test]
fn vr2_mm_frame_oob_rejected_without_abort() {
    let mut page = [0u8; 4096];
    let ptr = page.as_mut_ptr();
    let mut buf = [0u8; 8];
    assert!(!usermm::frame_read_bytes_checked(ptr, 4092, &mut buf));
    assert!(!usermm::frame_write_bytes_checked(ptr, 4092, &[1u8; 8]));
    assert_eq!(usermm::frame_load_u32_acquire_checked(ptr, 4094), None);
    assert_eq!(usermm::frame_load_u32_acquire_checked(ptr, 2), None);
    assert!(!usermm::frame_store_u32_release_checked(ptr, 4096, 42));
}

#[test]
fn vr2_mm_vma_table_and_cow_refcount_pool() {
    use usermm::{CowFramePool, CowWriteAction, VmaSpan, VmaTable, TASK_SIZE};

    let mut vt = VmaTable::new();
    let base = 0x10000u64;
    vt.insert(VmaSpan {
        start: base,
        end: base + 0x4000,
        prot: 0x3,
        locked: false,
        sealed: false,
        hugetlb: false,
        grows_down: false,
    });
    assert!(vt.protect(base + 0x1000, base + 0x3000, 0x1));
    assert_eq!(vt.len(), 3);
    assert!(vt.entries.windows(2).all(|w| w[0].end <= w[1].start));
    assert!(vt.entries.iter().all(|e| e.start < e.end && e.end <= TASK_SIZE));

    vt.set_locked_all(true);
    assert!(vt.entries.iter().all(|e| e.locked));
    assert_eq!(vt.mlock_projected_bytes(base, base + 0x1000), 0x4000);

    let mut pool = CowFramePool::new();
    pool.alloc_pfn(100).unwrap();
    pool.fork_share_pfn(100).unwrap();
    assert_eq!(
        pool.write_fault_cow_step(100, 101).unwrap(),
        CowWriteAction::CopyToNewFrame
    );
    assert_eq!(
        pool.write_fault_cow_step(101, 102).unwrap(),
        CowWriteAction::ReuseInPlace
    );
    assert!(pool.unmap_pfn(100));
    assert!(pool.unmap_pfn(101));
    assert!(pool.entries.is_empty());
}

// === Track7A sched tests ===

#[test]
fn test_track7a_sched_classes_and_preemption() {
    assert_eq!(sched::policy_base(sched::SCHED_FIFO | sched::SCHED_RESET_ON_FORK), sched::SCHED_FIFO);
    assert_eq!(sched::policy_class(sched::SCHED_DEADLINE), sched::SCHED_CLASS_DL);
    assert_eq!(sched::policy_class(sched::SCHED_FIFO), sched::SCHED_CLASS_RT);
    assert_eq!(sched::policy_class(sched::SCHED_RR), sched::SCHED_CLASS_RT);
    assert_eq!(sched::policy_class(sched::SCHED_NORMAL), sched::SCHED_CLASS_FAIR);
    assert_eq!(sched::policy_class(sched::SCHED_BATCH), sched::SCHED_CLASS_FAIR);
    assert_eq!(sched::policy_class(sched::SCHED_IDLE), sched::SCHED_CLASS_IDLE);

    assert_eq!(sched::clamp_rt_prio(0), 1);
    assert_eq!(sched::clamp_rt_prio(150), 99);
    assert_eq!(sched::effective_sched_class(sched::SCHED_NORMAL, 40), sched::SCHED_CLASS_RT);
    assert_eq!(sched::effective_rt_prio(sched::SCHED_FIFO, 30, 50), 50);
    assert_eq!(sched::effective_rt_prio(sched::SCHED_FIFO, 80, 50), 80);

    // sched_football dominance: referee(81) > crazy_fan(50) > defense(30) > offense(15) > FAIR > IDLE
    assert!(sched::task_beats(sched::SCHED_CLASS_DL, 0, 100, 0, sched::SCHED_CLASS_RT, 99, 0, 0));
    assert!(sched::task_beats(sched::SCHED_CLASS_RT, 81, 0, 0, sched::SCHED_CLASS_RT, 50, 0, 0));
    assert!(sched::task_beats(sched::SCHED_CLASS_RT, 50, 0, 0, sched::SCHED_CLASS_RT, 30, 0, 0));
    assert!(sched::task_beats(sched::SCHED_CLASS_RT, 30, 0, 0, sched::SCHED_CLASS_RT, 15, 0, 0));
    assert!(!sched::task_beats(sched::SCHED_CLASS_RT, 30, 0, 0, sched::SCHED_CLASS_RT, 30, 0, 0));
    assert!(sched::task_beats(sched::SCHED_CLASS_RT, 1, 0, 0, sched::SCHED_CLASS_FAIR, 0, 0, 10));
    assert!(sched::task_beats(sched::SCHED_CLASS_FAIR, 0, 0, 10, sched::SCHED_CLASS_FAIR, 0, 0, 20));
    assert!(sched::task_beats(sched::SCHED_CLASS_FAIR, 0, 0, 999, sched::SCHED_CLASS_IDLE, 0, 0, 0));
}

#[test]
fn test_track7a_sched_deadline_edf() {
    assert!(!sched::dl_params_valid(0, 100, 100));
    assert!(!sched::dl_params_valid(200, 100, 200));
    assert!(!sched::dl_params_valid(50, 200, 100));
    assert!(sched::dl_params_valid(1_000_000, 5_000_000, 10_000_000));

    let st0 = sched::dl_init_state(1_000_000, 5_000_000, 10_000_000, 1000);
    assert!(!st0.throttled);
    assert_eq!(st0.rem_runtime_ns, 1_000_000);
    assert_eq!(st0.abs_deadline_ns, 5_001_000);

    let st1 = sched::dl_consume_runtime(st0, 400_000, 2000);
    assert!(!st1.throttled);
    assert_eq!(st1.rem_runtime_ns, 600_000);

    let st2 = sched::dl_consume_runtime(st1, 600_000, 3000);
    assert!(st2.throttled);
    assert_eq!(st2.rem_runtime_ns, 0);

    assert!(sched::dl_edf_precedes(4_000_000, false, 5_000_000, false));
    assert!(sched::dl_edf_precedes(9_000_000, false, 1_000_000, true));
    assert!(!sched::dl_edf_precedes(1_000_000, true, 9_000_000, false));

    let st3 = sched::dl_replenish_if_due(st2, 6_000_000);
    assert!(!st3.throttled);
    assert_eq!(st3.rem_runtime_ns, 1_000_000);
    assert!(st3.abs_deadline_ns > st2.abs_deadline_ns);
}

#[test]
fn test_track7a_autogroup_and_rt_bw() {
    assert_eq!(sched::validate_autogroup_enabled(0), Ok(0));
    assert_eq!(sched::validate_autogroup_enabled(1), Ok(1));
    assert!(sched::validate_autogroup_enabled(2).is_err());
    assert!(sched::validate_autogroup_enabled(-1).is_err());

    assert_eq!(sched::validate_autogroup_nice(-20), Ok(-20));
    assert_eq!(sched::validate_autogroup_nice(19), Ok(19));
    assert!(sched::validate_autogroup_nice(-21).is_err());
    assert!(sched::validate_autogroup_nice(20).is_err());

    let dv_neutral = sched::autogroup_weighted_delta(1_000_000, 0, 0, true, 1);
    let dv_favored_ag = sched::autogroup_weighted_delta(1_000_000, 0, -10, true, 2);
    let dv_penalized_ag = sched::autogroup_weighted_delta(1_000_000, 0, 10, true, 2);
    assert_eq!(dv_neutral, 1_000_000);
    assert!(dv_favored_ag < dv_penalized_ag);

    // proc_sched_rt01 validation rules
    assert_eq!(sched::validate_sched_rt_period(1_000_000, 950_000), Ok(1_000_000));
    assert!(sched::validate_sched_rt_period(0, 950_000).is_err());
    assert!(sched::validate_sched_rt_period(500_000, 950_000).is_err());
    assert_eq!(sched::validate_sched_rt_period(500_000, -1), Ok(500_000));

    assert_eq!(sched::validate_sched_rt_runtime(-1, 1_000_000), Ok(-1));
    assert_eq!(sched::validate_sched_rt_runtime(950_000, 1_000_000), Ok(950_000));
    assert!(sched::validate_sched_rt_runtime(-2, 1_000_000).is_err());
    assert!(sched::validate_sched_rt_runtime(1_000_001, 1_000_000).is_err());

    assert_eq!(sched::normalize_rr_timeslice_ms(-1), sched::DEFAULT_RR_TIMESLICE_MS);
    assert_eq!(sched::normalize_rr_timeslice_ms(0), sched::DEFAULT_RR_TIMESLICE_MS);
    assert_eq!(sched::normalize_rr_timeslice_ms(50), 50);
    assert!(sched::rr_timeslice_ticks(100, 250) >= 25);

    let bw0 = sched::RtBandwidthState { period_start_ns: 0, used_ns: 0, throttled: false };
    let bw1 = sched::rt_bw_update(bw0, 960_000_000, 960_000_000, 1_000_000, 950_000);
    assert!(bw1.throttled);
    let bw2 = sched::rt_bw_update(bw1, 0, 1_100_000_000, 1_000_000, 950_000);
    assert!(!bw2.throttled);
    let bw_unlim = sched::rt_bw_update(bw1, 2_000_000_000, 1_200_000_000, 1_000_000, -1);
    assert!(!bw_unlim.throttled);
}

#[test]
fn test_track7a_scalable_smp_gt8_cpus() {
    // 16 CPUs online in multi-word bitmask, CPU 12 only allowed above CPU 8
    let online = [0xffffu64, 0u64];
    let dying = [0u64, 0u64];
    let allowed_hi = [1u64 << 12, 1u64 << 3]; // CPUs 12 and 67
    assert!(sched::mask_has_cpu(&allowed_hi, 12));
    assert!(sched::mask_has_cpu(&allowed_hi, 67));
    assert!(!sched::mask_has_cpu(&allowed_hi, 0));

    let loads = [2usize; 16];
    let mut classes = [sched::SCHED_CLASS_RT; 16];
    let mut rts = [40i32; 16];
    classes[12] = sched::SCHED_CLASS_RT;
    rts[12] = 15; // lower prio than candidate 30 -> preempt victim on CPU 12
    let picked = sched::select_cpu_scalable(
        &allowed_hi,
        &online,
        &dying,
        &loads,
        &classes,
        &rts,
        sched::SCHED_CLASS_RT,
        30,
        0,
        16,
    );
    assert_eq!(picked, 12);

    // Check RT preemption target among all 16 CPUs when all allowed
    let allowed_all = [u64::MAX, 0];
    rts[9] = 10; // lowest RT prio across 16 CPUs (CPU 12 is 15, others 40)
    let victim_cpu = sched::select_cpu_scalable(
        &allowed_all,
        &online,
        &dying,
        &loads,
        &classes,
        &rts,
        sched::SCHED_CLASS_RT,
        30,
        0,
        16,
    );
    assert_eq!(victim_cpu, 9);

    let mut imbal_loads = [1usize; 16];
    imbal_loads[14] = 5;
    assert_eq!(
        sched::find_busiest_cpu_scalable(&online, &dying, &imbal_loads, 10, 16),
        Some((14, 5))
    );
}

#[test]
fn test_track7a_pi_futex_and_robust_list() {
    let w = 0x8000_0000 | 42;
    assert_eq!(sched::pi_word_owner_tid(w), 42);
    assert!(sched::pi_word_has_waiters(w));
    assert!(!sched::pi_word_owner_died(w));

    assert_eq!(sched::pi_calc_boost(sched::SCHED_CLASS_DL, 0), 99);
    assert_eq!(sched::pi_calc_boost(sched::SCHED_CLASS_RT, 55), 55);
    assert_eq!(sched::pi_calc_boost(sched::SCHED_CLASS_FAIR, 0), 0);
    assert_eq!(sched::pi_top_boost(&[0, 20, 75, 40]), 75);

    assert!(sched::pi_lock_word_acquire(42, 42, false).is_err());
    assert!(sched::pi_lock_word_acquire(42, 99, true).is_err());
    assert_eq!(sched::pi_lock_word_acquire(sched::FUTEX_OWNER_DIED, 77, true), Ok(77 | sched::FUTEX_OWNER_DIED | sched::FUTEX_WAITERS));

    assert!(sched::pi_lock_word_unlock(42, 99, 0, false).is_err());
    assert_eq!(sched::pi_lock_word_unlock(42 | sched::FUTEX_WAITERS, 42, 0, false), Ok(0));
    assert_eq!(sched::pi_lock_word_unlock(42 | sched::FUTEX_WAITERS, 42, 55, true), Ok(55 | sched::FUTEX_WAITERS));

    assert_eq!(sched::robust_decode_ptr(0x1001), (0x1000, true));
    assert_eq!(sched::robust_decode_ptr(0x2000), (0x2000, false));
    assert_eq!(sched::robust_futex_addr(0x4000, -16), Some(0x3ff0));
    assert_eq!(sched::robust_futex_addr(0x4000, 1), None); // unaligned
    assert_eq!(sched::robust_death_word(42 | sched::FUTEX_WAITERS, 42), Some(sched::FUTEX_WAITERS | sched::FUTEX_OWNER_DIED));
    assert_eq!(sched::robust_death_word(99, 42), None);
}

#[test]
fn test_track7a_ntp_slewing_and_watchdogs() {
    let st = sched::NtpState::new();
    assert_eq!(sched::ntp_adjtime_state(&st), sched::TIME_ERROR);
    assert!(sched::ntp_validate_timex(sched::ADJ_OFFSET, 10_000, 0, 0, 0, false).is_err());
    assert!(sched::ntp_validate_timex(sched::ADJ_TICK, 5_000, 0, 0, 0, true).is_err());
    assert!(sched::ntp_validate_timex(sched::ADJ_TICK | sched::ADJ_SETOFFSET, 10_000, 1, 500, 0, true).is_ok());
    // ADJ_FREQUENCY: |freq| <= LLONG_MAX / 65,536,000 (valid-adjtimex).
    assert!(sched::ntp_validate_timex(sched::ADJ_FREQUENCY, 10_000, 0, 0, i64::MAX, true).is_err());
    assert!(sched::ntp_validate_timex(sched::ADJ_FREQUENCY, 10_000, 0, 0, i64::MIN, true).is_err());
    assert!(sched::ntp_validate_timex(sched::ADJ_FREQUENCY, 10_000, 0, 0, 140_737_488_356, true).is_err());
    assert!(sched::ntp_validate_timex(sched::ADJ_FREQUENCY, 10_000, 0, 0, 140_737_488_355, true).is_ok());
    assert!(sched::ntp_validate_timex(sched::ADJ_FREQUENCY, 10_000, 0, 0, -140_737_488_355, true).is_ok());
    assert!(sched::ntp_validate_timex(0, 10_000, 0, 0, i64::MAX, false).is_ok());

    let st2 = sched::ntp_apply_modes(
        st,
        sched::ADJ_OFFSET | sched::ADJ_FREQUENCY | sched::ADJ_STATUS,
        200_000, // 200ms in usec
        65536 * 100, // +100 ppm
        100,
        50,
        sched::STA_PLL,
        2,
        10_000,
        37,
    );
    assert_eq!(sched::ntp_adjtime_state(&st2), sched::TIME_OK);
    let ppb = sched::ntp_freq_to_ppb(st2.freq_scaled, st2.tick);
    assert!(ppb > 90_000);

    let st_subsec = sched::ntp_slew_step(st2, 100_000, 1_000_100_000);
    assert_eq!(st_subsec.offset_ns, st2.offset_ns);
    let mut st_no_pll = st2;
    st_no_pll.status &= !sched::STA_PLL;
    let st_no_pll_after = sched::ntp_slew_step(st_no_pll, 2_000_000_000, 3_000_000_000);
    assert_eq!(st_no_pll_after.offset_ns, st_no_pll.offset_ns);

    let st3 = sched::ntp_slew_step(st2, 1_000_000_000, 2_000_000_000);
    assert!(st3.offset_ns < st2.offset_ns);
    assert!(st3.accum_slew_ns > 0);

    assert_eq!(sched::validate_watchdog_thresh(10), Ok(10));
    assert!(sched::validate_watchdog_thresh(-1).is_err());
    assert_eq!(sched::validate_hung_task_timeout(120), Ok(120));
    assert!(sched::validate_hung_task_timeout(90000).is_err());
    assert!(sched::watchdog_softlockup_expired(25_000_000_000, 1_000_000_000, 10));
    assert!(!sched::watchdog_softlockup_expired(5_000_000_000, 1_000_000_000, 10));
    assert!(sched::watchdog_hardlockup_expired(100, 100));
    assert!(!sched::watchdog_hardlockup_expired(101, 100));
    assert!(sched::hung_task_expired(130_000_000_000, 1_000_000_000, 120));
}

// === Track7B cgroup tests ===

#[test]
fn track7b_userns_and_clone_rules() {
    use vfs::errno::{EAGAIN, EINVAL, EUSERS};

    // userns nesting depth: 0 -> 1 .. 32 -> 33 allowed; > 32 returns -EUSERS
    assert_eq!(cgroup::can_nest_userns(0), Ok(1));
    assert_eq!(cgroup::can_nest_userns(31), Ok(32));
    assert_eq!(cgroup::can_nest_userns(32), Ok(33));
    assert_eq!(cgroup::can_nest_userns(33), Err(EUSERS));
    assert_eq!(cgroup::can_nest_userns(100), Err(EUSERS));

    // Unique non-zero namespace inode numbers >= 0xF000_0000
    let init_ino = cgroup::ns_inum_from_id(0xF000_0003, 0);
    let child1 = cgroup::ns_inum_from_id(0xF000_0003, 1);
    let child2 = cgroup::ns_inum_from_id(0xF000_0003, 2);
    assert!(init_ino >= 0xF000_0000);
    assert!(child1 > 0xF000_0100 && child2 > child1);
    assert_ne!(init_ino, child1);

    // CLONE_NEWUSER clone flag compatibility
    assert_eq!(cgroup::check_clone_userns_flags(cgroup::NS_CLONE_NEWUSER), Ok(()));
    assert_eq!(
        cgroup::check_clone_userns_flags(
            cgroup::NS_CLONE_NEWUSER
                | cgroup::NS_CLONE_NEWNS
                | cgroup::NS_CLONE_NEWCGROUP
                | cgroup::NS_CLONE_NEWNET
                | cgroup::NS_CLONE_NEWPID
        ),
        Ok(())
    );
    assert_eq!(
        cgroup::check_clone_userns_flags(cgroup::NS_CLONE_NEWUSER | cgroup::NS_CLONE_FS),
        Err(EINVAL)
    );
    assert_eq!(
        cgroup::check_clone_userns_flags(cgroup::NS_CLONE_NEWUSER | cgroup::NS_CLONE_SIGHAND),
        Err(EINVAL)
    );
    assert_eq!(
        cgroup::check_clone_userns_flags(cgroup::NS_CLONE_NEWUSER | cgroup::NS_CLONE_THREAD),
        Err(EINVAL)
    );
    assert_eq!(cgroup::check_clone_userns_flags(cgroup::NS_CLONE_THREAD), Ok(()));

    // Unprivileged id_map rules (setgroups=deny required for gid_map)
    assert!(cgroup::can_write_unpriv_id_map(false, true, 1, 1, true, true, false));
    assert!(!cgroup::can_write_unpriv_id_map(false, true, 2, 1, true, true, false));
    assert!(!cgroup::can_write_unpriv_id_map(true, true, 1, 1, true, true, false));
    assert!(cgroup::can_write_unpriv_id_map(true, false, 1, 1, true, true, false));
    assert!(cgroup::can_write_unpriv_id_map(true, true, 6, 10, true, false, true));

    // Pids admission check unused error check
    assert_eq!(cgroup::pids_admit(&[1, 2], &[Some(3), None]), Ok(()));
    assert_eq!(cgroup::pids_admit(&[1, 5], &[Some(3), Some(5)]), Err(EAGAIN));
    assert_eq!(cgroup::pids_admit(&[4, 0], &[Some(3), Some(5)]), Err(EAGAIN));
}

#[test]
fn track7b_cgroup_controllers_and_parsers() {
    use vfs::errno::EINVAL;

    // bool flags
    assert_eq!(cgroup::parse_bool_flag(b"1\n"), Ok(true));
    assert_eq!(cgroup::parse_bool_flag(b" 0 "), Ok(false));
    assert_eq!(cgroup::parse_bool_flag(b"2"), Err(EINVAL));
    assert_eq!(cgroup::parse_bool_flag(b""), Err(EINVAL));

    // cpu.weight & cpu.max & throttling
    assert_eq!(cgroup::parse_cpu_weight(b"100\n"), Ok(100));
    assert_eq!(cgroup::parse_cpu_weight(b"1"), Ok(1));
    assert_eq!(cgroup::parse_cpu_weight(b"10000"), Ok(10000));
    assert_eq!(cgroup::parse_cpu_weight(b"0"), Err(EINVAL));
    assert_eq!(cgroup::parse_cpu_weight(b"10001"), Err(EINVAL));

    assert_eq!(cgroup::parse_cpu_max(b"max 100000\n"), Ok((None, 100_000)));
    assert_eq!(cgroup::parse_cpu_max(b"50000\n"), Ok((Some(50_000), 100_000)));
    assert_eq!(cgroup::parse_cpu_max(b"25000 50000"), Ok((Some(25_000), 50_000)));
    assert_eq!(cgroup::parse_cpu_max(b"0 100000"), Err(EINVAL));
    assert_eq!(cgroup::parse_cpu_max(b"50000 500"), Err(EINVAL));
    assert_eq!(cgroup::parse_cpu_max(b"50000 2000000"), Err(EINVAL));
    assert_eq!(cgroup::parse_cpu_max(b"50000 100000 extra"), Err(EINVAL));

    assert!(!cgroup::cpu_quota_throttle(999_999, None, 100_000));
    assert!(!cgroup::cpu_quota_throttle(49_999_999, Some(50_000), 100_000));
    assert!(cgroup::cpu_quota_throttle(50_000_000, Some(50_000), 100_000));

    // cpuset list parsing & hierarchical affinity intersection
    assert_eq!(cgroup::parse_cpuset_list(b"\n", 7), Ok(0));
    assert_eq!(cgroup::parse_cpuset_list(b"0\n", 7), Ok(0b1));
    assert_eq!(cgroup::parse_cpuset_list(b"0-3,5,7-7\n", 7), Ok(0b1010_1111));
    assert_eq!(cgroup::parse_cpuset_list(b"3-1", 7), Err(EINVAL));
    assert_eq!(cgroup::parse_cpuset_list(b"0,8", 7), Err(EINVAL));
    assert_eq!(cgroup::parse_cpuset_list(b"0,", 7), Err(EINVAL));
    assert_eq!(cgroup::parse_cpuset_list(b"0-", 7), Err(EINVAL));
    assert_eq!(cgroup::cpuset_effective_mask(0b1111, 0), 0b1111);
    assert_eq!(cgroup::cpuset_effective_mask(0b1111, 0b1010), 0b1010);
    assert_eq!(cgroup::cpuset_affinity_intersect(0b1100, 0b0110), 0b0100);
    assert_eq!(cgroup::cpuset_affinity_intersect(0b1000, 0b0011), 0b0011);

    // io.max parsing & memory thresholds & controller names
    assert_eq!(
        cgroup::parse_io_max_line(b"254:0 rbps=1048576 wbps=max riops=500\n"),
        Ok((254, 0, Some(1_048_576), None, Some(500), None))
    );
    assert_eq!(cgroup::parse_io_max_line(b"254:0"), Err(EINVAL));
    assert_eq!(cgroup::parse_io_max_line(b"bad rbps=1"), Err(EINVAL));
    assert_eq!(cgroup::parse_io_max_line(b"8:0 foo=10"), Err(EINVAL));

    assert_eq!(cgroup::check_memory_thresholds(100, Some(50), Some(80), Some(120)), cgroup::MEM_EV_LOW | cgroup::MEM_EV_HIGH);
    assert_eq!(cgroup::check_memory_thresholds(200, Some(50), Some(80), Some(150)), 7);

    assert!(cgroup::is_valid_cgroup_ctrl(b"cpuset", true));
    assert!(cgroup::is_valid_cgroup_ctrl(b"hugetlb", true));
    assert!(!cgroup::is_valid_cgroup_ctrl(b"cpuacct", true));
    assert!(cgroup::is_valid_cgroup_ctrl(b"cpuacct", false));
    assert!(cgroup::is_valid_cgroup_ctrl(b"devices", false));
    assert!(cgroup::is_valid_cgroup_ctrl(b"freezer", false));
    assert!(cgroup::is_valid_cgroup_ctrl(b"perf_event", false));
    assert!(!cgroup::is_valid_cgroup_ctrl(b"unknown_ctrl", false));
}

#[test]
fn vr3_runqueue_ops_and_dominance() {
    let mut rq = sched::RunQueue::new();
    assert!(rq.is_empty());
    assert_eq!(rq.len(), 0);
    assert_eq!(rq.max_rt_score(), 0);

    // Invalid manually constructed entries (non-running state or zero task_id) must be rejected.
    let mut bad = sched::make_run_queue_entry(1, sched::SCHED_NORMAL, 0, 0, 0, 100, u64::MAX, false, 0xff, false);
    bad.state = sched::SLEEPING;
    assert!(!rq.enqueue(bad));
    bad.state = sched::RUNNING;
    bad.task_id = 0;
    assert!(!rq.enqueue(bad));
    assert_eq!(rq.len(), 0);

    // Build tasks across all four scheduling classes + throttled DL.
    let idle = sched::make_run_queue_entry(10, sched::SCHED_IDLE, 0, 0, 0, 0, u64::MAX, false, 0xff, false);
    let fair_hi = sched::make_run_queue_entry(11, sched::SCHED_NORMAL, 0, 0, 5, 50_000_000, u64::MAX, false, 0xff, false);
    let fair_lo = sched::make_run_queue_entry(12, sched::SCHED_BATCH, 0, 0, -5, 10_000_000, u64::MAX, false, 0xff, false);
    let pi_fair = sched::make_run_queue_entry(13, sched::SCHED_NORMAL, 0, 40, 0, 90_000_000, u64::MAX, false, 0xff, false);
    let rt_mid = sched::make_run_queue_entry(14, sched::SCHED_FIFO, 50, 0, 0, 0, u64::MAX, false, 0b11, false);
    let rt_hi = sched::make_run_queue_entry(15, sched::SCHED_RR, 80, 0, 0, 0, u64::MAX, false, 0b01, false);
    let rt_hi_front = sched::make_run_queue_entry(16, sched::SCHED_FIFO, 80, 0, 0, 0, u64::MAX, false, 0b10, false);
    let dl_throttled = sched::make_run_queue_entry(17, sched::SCHED_DEADLINE, 0, 0, 0, 0, 100_000, true, 0xff, false);
    let dl_early = sched::make_run_queue_entry(18, sched::SCHED_DEADLINE, 0, 0, 0, 0, 200_000, false, 0xff, false);
    let dl_late = sched::make_run_queue_entry(19, sched::SCHED_DEADLINE, 0, 0, 0, 0, 500_000, false, 0xff, false);

    assert!(rq.enqueue(idle));
    assert!(rq.enqueue(fair_hi));
    assert!(rq.enqueue(fair_lo));
    assert!(rq.enqueue(pi_fair));
    assert!(rq.enqueue(rt_mid));
    assert!(rq.enqueue(rt_hi));
    assert!(rq.enqueue_front(rt_hi_front));
    assert!(rq.enqueue(dl_throttled));
    assert!(rq.enqueue(dl_late));
    assert!(rq.enqueue(dl_early));

    // No duplicate task IDs allowed via enqueue or enqueue_front.
    assert!(!rq.enqueue(dl_early));
    assert!(!rq.enqueue_front(fair_lo));
    assert_eq!(rq.len(), 10);
    assert!(rq.contains_task_id(18));
    assert_eq!(rq.max_rt_score(), 100);

    // 1) Unthrottled DL beats everything, earliest deadline first.
    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(18));
    // Even if RT is throttled, eligible DL still runs!
    assert_eq!(rq.pick_next(true).map(|e| e.task_id), Some(19));

    // Only throttled DL (17) remains in DL class, so RT (score 80) is now highest advertised.
    assert_eq!(rq.max_rt_score(), 80);

    // If RT bandwidth is throttled, RT tasks (16, 15, 14, 13) and throttled DL (17) are skipped -> FAIR min vruntime (12) wins!
    assert_eq!(rq.pick_next(true).map(|e| e.task_id), Some(12));

    // Unthrottled RT now beats FAIR: FIFO tie-breaking picks 16 (inserted via enqueue_front) before 15.
    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(16));
    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(15));
    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(14));
    // PI-boosted SCHED_NORMAL task (13, pi_prio=40) runs in RT class before normal FAIR task (11).
    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(13));
    assert_eq!(rq.max_rt_score(), 0);

    // Remaining FAIR task advances min_vruntime cleanly before being picked.
    assert_eq!(rq.advance_min_vruntime(), 50_000_000);
    assert_eq!(rq.min_vruntime(), 50_000_000);

    // Enqueue a lagging FAIR task (< min_vruntime - FAIR_WAKE_LAG_NS): vruntime is clamped cleanly to floor (30_000_000).
    let lagging = sched::make_run_queue_entry(20, sched::SCHED_NORMAL, 0, 0, 0, 1_000_000, u64::MAX, false, 0xff, false);
    assert!(rq.enqueue(lagging));
    let picked_lag = rq.pick_next(false).unwrap();
    assert_eq!(picked_lag.task_id, 20);
    assert_eq!(picked_lag.vruntime, 50_000_000 - sched::FAIR_WAKE_LAG_NS);

    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(11));
    assert_eq!(rq.pick_next(false).map(|e| e.task_id), Some(10));

    // Only throttled DL (17) remains: ineligible until replenished.
    assert!(rq.pick_next(false).is_none());
    assert_eq!(rq.len(), 1);
    assert_eq!(rq.dequeue(17).map(|e| e.task_id), Some(17));
    assert!(rq.is_empty());

    // Affinity, refresh_entry, dequeue, rebalance between CPUs.
    let on_cpu_rt = sched::make_run_queue_entry(30, sched::SCHED_FIFO, 90, 0, 0, 0, u64::MAX, false, 0b11, true);
    let pinned_0 = sched::make_run_queue_entry(31, sched::SCHED_RR, 70, 0, 0, 0, u64::MAX, false, 0b01, false);
    let migratable_rt = sched::make_run_queue_entry(32, sched::SCHED_FIFO, 60, 0, 0, 0, u64::MAX, false, 0b11, false);
    let mut dst_rq = sched::RunQueue::new();

    assert!(rq.enqueue(on_cpu_rt));
    assert!(rq.enqueue(pinned_0));
    assert!(rq.enqueue(migratable_rt));

    // CPU 1 skips task 31? No: skip_task_id=30, so 31 is returned as disallowed on CPU 1.
    assert_eq!(rq.first_disallowed(1, 30), Some(31));
    assert_eq!(rq.first_disallowed(0, 0), None);

    // Rebalance to CPU 1: 30 has on_cpu=true (cannot move), 31 lacks CPU 1 bit -> picks 32!
    let moved = rq.rebalance(1, false, 50).unwrap();
    assert_eq!(moved.task_id, 32);
    assert!(!rq.contains_task_id(32));
    assert!(dst_rq.enqueue(moved));
    assert!(dst_rq.contains_task_id(32));

    // If min_rt_score >= 60 or dst_rt_throttled for RT, nothing is eligible to pull.
    assert!(dst_rq.rebalance(0, false, 60).is_none());
    assert!(dst_rq.rebalance(0, true, 0).is_none());

    // refresh_entry updates prio in place and returns false when identical.
    let updated_31 = sched::make_run_queue_entry(31, sched::SCHED_RR, 85, 0, 0, 0, u64::MAX, false, 0b11, false);
    assert!(rq.refresh_entry(updated_31));
    assert!(!rq.refresh_entry(updated_31));
    assert_eq!(rq.max_rt_score(), 90);

    rq.clear();
    assert!(rq.is_empty());
    assert_eq!(rq.min_vruntime(), 50_000_000);
}

#[test]
fn test_track9a_numa_topology_and_mempolicy() {
    use vfs::errno::EINVAL;

    assert_eq!(numa::mask_popcount(0), 0);
    assert_eq!(numa::mask_popcount(0b1011_0101), 5);
    assert_eq!(numa::mask_first_set(0), None);
    assert_eq!(numa::mask_first_set(0b1010_0000), Some(5));
    assert_eq!(numa::mask_nth_set(0b1010_1100, 0), Some(2));
    assert_eq!(numa::mask_nth_set(0b1010_1100, 1), Some(3));
    assert_eq!(numa::mask_nth_set(0b1010_1100, 2), Some(5));
    assert_eq!(numa::mask_nth_set(0b1010_1100, 3), Some(7));
    assert_eq!(numa::mask_nth_set(0b1010_1100, 4), None);

    let t1 = numa::NumaTopology::default_single_node(4, 131_072);
    assert_eq!(t1.nr_nodes, 1);
    assert_eq!(t1.online_mask, 1);
    assert_eq!(t1.cpu_node(0), 0);
    assert_eq!(t1.cpu_node(3), 0);
    assert_eq!(t1.distance(0, 0), numa::LOCAL_DISTANCE);
    assert_eq!(t1.distance(0, 1), numa::REMOTE_DISTANCE);
    assert_eq!(t1.node_mem_pages[0], 131_072);

    let t4 = numa::NumaTopology::from_fdt_hints(4, 0b1111, 8, 1000);
    assert_eq!(t4.nr_nodes, 4);
    assert_eq!(t4.online_mask, 0b1111);
    assert_eq!(t4.cpu_node(0), 0);
    assert_eq!(t4.cpu_node(1), 1);
    assert_eq!(t4.cpu_node(2), 2);
    assert_eq!(t4.cpu_node(3), 3);
    assert_eq!(t4.cpu_node(4), 0);
    assert_eq!(t4.node_mem_pages[0], 250);
    assert_eq!(t4.node_mem_pages[3], 250);

    // Invalid mempolicy cases
    assert_eq!(numa::validate_mempolicy(99, 0, 1, 1), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_DEFAULT, 0, 1, 1), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_DEFAULT, numa::MPOL_F_STATIC_NODES, 0, 1), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_LOCAL, 0, 1, 1), Err(EINVAL));
    assert_eq!(
        numa::validate_mempolicy(
            numa::MPOL_BIND,
            numa::MPOL_F_STATIC_NODES | numa::MPOL_F_RELATIVE_NODES,
            1,
            1
        ),
        Err(EINVAL)
    );
    assert_eq!(
        numa::validate_mempolicy(numa::MPOL_INTERLEAVE, numa::MPOL_F_NUMA_BALANCING, 1, 1),
        Err(EINVAL)
    );
    assert_eq!(numa::validate_mempolicy(numa::MPOL_BIND, 0, 0, 0b11), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_BIND, 0, 0b10, 0b01), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_PREFERRED, 0, 0b10, 0b01), Err(EINVAL));
    // mpol_new(): node flags are EINVAL on MPOL_LOCAL and on MPOL_PREFERRED with no node.
    assert_eq!(numa::validate_mempolicy(numa::MPOL_LOCAL, numa::MPOL_F_STATIC_NODES, 0, 1), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_LOCAL, numa::MPOL_F_RELATIVE_NODES, 0, 1), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_PREFERRED, numa::MPOL_F_STATIC_NODES, 0, 1), Err(EINVAL));
    assert_eq!(numa::validate_mempolicy(numa::MPOL_PREFERRED, numa::MPOL_F_RELATIVE_NODES, 0, 1), Err(EINVAL));
    assert!(numa::validate_mempolicy(numa::MPOL_PREFERRED, numa::MPOL_F_STATIC_NODES, 1, 1).is_ok());

    // Valid mempolicy cases & select_node across all modes
    let p_def = numa::validate_mempolicy(numa::MPOL_DEFAULT, 0, 0, 0b1111).unwrap();
    assert_eq!(numa::select_node(&p_def, 0b1111, 2, 0), 2);
    assert_eq!(numa::select_node(&p_def, 0b1010, 0, 0), 1);

    let p_local = numa::validate_mempolicy(numa::MPOL_LOCAL, 0, 0, 0b1111).unwrap();
    assert_eq!(numa::select_node(&p_local, 0b1111, 3, 0), 3);

    // Since 5.14 MPOL_PREFERRED with no node is MPOL_LOCAL (get_mempolicy() says so).
    let p_pref_empty = numa::validate_mempolicy(numa::MPOL_PREFERRED, 0, 0, 0b1111).unwrap();
    assert_eq!(p_pref_empty.mode, numa::MPOL_LOCAL);
    assert_eq!(p_pref_empty.nodemask, 0);
    assert_eq!(numa::select_node(&p_pref_empty, 0b1111, 2, 0), 2);

    let p_pref = numa::validate_mempolicy(numa::MPOL_PREFERRED, 0, 0b0100, 0b1111).unwrap();
    assert_eq!(numa::select_node(&p_pref, 0b1111, 0, 0), 2);
    // Fallback when preferred node goes offline
    assert_eq!(numa::select_node(&p_pref, 0b1011, 1, 0), 1);

    let mut p_bind = numa::validate_mempolicy(
        numa::MPOL_BIND,
        numa::MPOL_F_NUMA_BALANCING,
        0b1010,
        0b1111,
    )
    .unwrap();
    let n_bind_0 = numa::select_node(&p_bind, 0b1111, 0, 0);
    assert!(n_bind_0 == 1 || n_bind_0 == 3);
    assert_eq!(numa::select_node(&p_bind, 0b1111, 3, 0), 3);
    p_bind.home_node = 1;
    assert_eq!(numa::select_node(&p_bind, 0b1111, 3, 0), 1);

    let p_il = numa::validate_mempolicy(numa::MPOL_INTERLEAVE, 0, 0b1010, 0b1111).unwrap();
    assert_eq!(numa::select_node(&p_il, 0b1111, 0, 0), 1);
    assert_eq!(numa::select_node(&p_il, 0b1111, 0, 1), 3);
    assert_eq!(numa::select_node(&p_il, 0b1111, 0, 2), 1);

    let p_pm = numa::validate_mempolicy(numa::MPOL_PREFERRED_MANY, 0, 0b1100, 0b1111).unwrap();
    assert_eq!(numa::select_node(&p_pm, 0b1111, 0, 0), 2);
    assert_eq!(numa::select_node(&p_pm, 0b1111, 3, 0), 3);

    let mut p_wil = numa::validate_mempolicy(numa::MPOL_WEIGHTED_INTERLEAVE, 0, 0b0111, 0b1111).unwrap();
    p_wil.weights[0] = 1;
    p_wil.weights[1] = 2;
    p_wil.weights[2] = 1;
    assert_eq!(numa::select_node(&p_wil, 0b1111, 0, 0), 0);
    assert_eq!(numa::select_node(&p_wil, 0b1111, 0, 1), 1);
    assert_eq!(numa::select_node(&p_wil, 0b1111, 0, 2), 1);
    assert_eq!(numa::select_node(&p_wil, 0b1111, 0, 3), 2);
}

#[test]
fn test_track9a_pkey_swiotlb_hotplug_hwpoison_mte() {
    use vfs::errno::{EBUSY, EINVAL, ENOSPC};

    // 1. PkeyTable
    let mut pk = mm_ext::PkeyTable::new();
    assert!(pk.wf());
    assert!(pk.is_allocated(0));
    assert_eq!(pk.free(0), Err(EINVAL));
    assert_eq!(pk.alloc(1, 0), Err(EINVAL));
    assert_eq!(pk.alloc(0, 0x10), Err(EINVAL));

    let mut keys = [0i32; 7];
    for idx in 0..7 {
        let k = pk.alloc(0, mm_ext::PKEY_DISABLE_WRITE).unwrap();
        assert!((1..8).contains(&k));
        keys[idx] = k;
        assert!(pk.is_allocated(k));
    }
    assert_eq!(pk.alloc(0, 0), Err(ENOSPC));
    assert!(!pk.check_access(keys[0], true));
    assert!(pk.check_access(keys[0], false));
    let rw_exec = usermm::PROT_READ | usermm::PROT_WRITE | usermm::PROT_EXEC;
    assert_eq!(
        pk.effective_prot(rw_exec, keys[0]),
        usermm::PROT_READ | usermm::PROT_EXEC
    );
    assert_eq!(pk.set_rights(keys[0], mm_ext::PKEY_DISABLE_ACCESS), Ok(()));
    assert_eq!(pk.get_rights(keys[0]), mm_ext::PKEY_DISABLE_ACCESS);
    assert!(!pk.check_access(keys[0], false));
    assert_eq!(pk.effective_prot(rw_exec, keys[0]), 0);
    assert_eq!(pk.free(keys[0]), Ok(()));
    assert!(!pk.is_allocated(keys[0]));
    assert_eq!(pk.free(keys[0]), Err(EINVAL));
    assert_eq!(pk.alloc(0, 0), Ok(keys[0]));

    // 2. SwiotlbPool
    let mut sw = mm_ext::SwiotlbPool::new(16);
    assert_eq!(sw.used_slots(), 0);
    assert_eq!(sw.free_slots_count(), 16);
    assert_eq!(sw.alloc_slots(0), None);
    let s0 = sw.alloc_slots(4).unwrap();
    let s1 = sw.alloc_slots(6).unwrap();
    assert_eq!(s0, 0);
    assert_eq!(s1, 4);
    assert_eq!(sw.used_slots(), 10);
    assert_eq!(sw.free_slots_count(), 6);
    assert_eq!(sw.alloc_slots(7), None);
    sw.free_slots(s0, 4);
    assert_eq!(sw.used_slots(), 6);
    assert_eq!(sw.free_slots_count(), 10);
    // Fragmented: 4 free at [0..4), 6 used at [4..10), 6 free at [10..16) -> 7 fails, 6 succeeds at 10!
    assert_eq!(sw.alloc_slots(7), None);
    assert_eq!(sw.alloc_slots(6), Some(10));
    assert_eq!(sw.alloc_slots(4), Some(0));
    assert_eq!(sw.used_slots(), 16);
    assert_eq!(sw.free_slots_count(), 0);

    // 3. MemHotplugTable
    let mut hp = mm_ext::MemHotplugTable::init(512 * 1024 * 1024);
    assert_eq!(hp.block_count(), 4);
    assert!(!hp.is_removable(0));
    assert!(hp.is_removable(1));
    assert_eq!(hp.state_name(0), "online");
    assert_eq!(hp.online_bytes(), 512 * 1024 * 1024);
    assert_eq!(hp.set_state(0, mm_ext::MemBlockState::Offline), Err(EBUSY));
    assert_eq!(hp.set_state(0, mm_ext::MemBlockState::OnlineMovable), Err(EINVAL));
    assert_eq!(hp.set_state(4, mm_ext::MemBlockState::Offline), Err(EINVAL));
    assert_eq!(hp.set_state(2, mm_ext::MemBlockState::Offline), Ok(()));
    assert_eq!(hp.state_name(2), "offline");
    assert_eq!(hp.online_bytes(), 384 * 1024 * 1024);
    assert_eq!(hp.set_state(2, mm_ext::MemBlockState::OnlineMovable), Ok(()));
    assert_eq!(hp.state_name(2), "online_movable");
    assert_eq!(hp.online_bytes(), 512 * 1024 * 1024);

    // 4. HwpoisonStats
    let mut hw = mm_ext::HwpoisonStats::new();
    hw.record(false, true, false);
    hw.record(false, false, false);
    hw.record(false, false, true);
    hw.record(true, false, false);
    hw.record(true, true, false);
    assert_eq!(hw.total, 5);
    assert_eq!(hw.recovered, 2);
    assert_eq!(hw.failed, 1);
    assert_eq!(hw.delayed, 1);
    assert_eq!(hw.ignored, 1);
    assert_eq!(hw.total, hw.recovered + hw.delayed + hw.failed + hw.ignored);

    // 5. MteCtrl & BtiHelpers
    let valid_ctrl = mm_ext::PR_TAGGED_ADDR_ENABLE
        | mm_ext::PR_MTE_TCF_SYNC
        | (0x00ffu64 << mm_ext::PR_MTE_TAG_SHIFT);
    assert_eq!(mm_ext::validate_tagged_addr_ctrl(valid_ctrl), Ok(valid_ctrl));
    assert_eq!(mm_ext::validate_tagged_addr_ctrl(1u64 << 60), Err(EINVAL));

    let mut mc = mm_ext::MteCtrl::new();
    assert!(mc.wf());
    assert_eq!(mc.set(mm_ext::PR_TAGGED_ADDR_ENABLE, false), Ok(1));
    assert!(mc.is_tagged_addr_enabled());
    assert_eq!(mc.set(valid_ctrl, false), Err(EINVAL));
    assert_eq!(mc.set(valid_ctrl, true), Ok(valid_ctrl));
    assert_eq!(mc.tcf_mode(), mm_ext::PR_MTE_TCF_SYNC);
    assert_eq!(mc.tag_mask(), 0x00ff);

    assert!(mm_ext::BtiHelpers::is_bti_prot(mm_ext::PROT_BTI));
    assert!(mm_ext::BtiHelpers::is_mte_prot(mm_ext::PROT_MTE));
    assert_eq!(mm_ext::vma_pte_bti_mte_flags(mm_ext::PROT_BTI, false), mm_ext::PTE_GP);
    assert_eq!(
        mm_ext::vma_pte_bti_mte_flags(mm_ext::PROT_BTI | mm_ext::PROT_MTE, true),
        mm_ext::PTE_GP | mm_ext::PTE_MTE_NORMAL_TAGGED
    );
}

#[test]
fn test_arm84_asymmetric_capacity_scheduling() {
    // Symmetric / missing DT property -> all 1024, asymmetric = false.
    let (sym_caps, sym_asym) = sched::normalize_cpu_capacities(&[0; 8], 4);
    assert!(!sym_asym);
    assert_eq!(sym_caps, [1024; 8]);
    let (eq_caps, eq_asym) = sched::normalize_cpu_capacities(&[512, 512, 512, 512, 0, 0, 0, 0], 4);
    assert!(!eq_asym);
    assert_eq!(eq_caps, [1024; 8]);

    // Apple M1 4E (384) + 4P (1024): idle task prefers P-cores; tie breaks to `last`.
    let (m1_caps, m1_asym) = sched::normalize_cpu_capacities(&[384, 384, 384, 384, 1024, 1024, 1024, 1024], 8);
    assert!(m1_asym);
    assert_eq!(m1_caps, [384, 384, 384, 384, 1024, 1024, 1024, 1024]);
    let idle_all = [0usize; 8];
    assert_eq!(sched::select_cpu_capacity_aware(0xff, 0xff, 0, 2, &idle_all, &m1_caps), 4);
    assert_eq!(sched::select_cpu_capacity_aware(0xff, 0xff, 0, 6, &idle_all, &m1_caps), 6);
    // Restricted affinity to E-cores only -> respects allowed mask.
    assert_eq!(sched::select_cpu_capacity_aware(0x0f, 0xff, 0, 2, &idle_all, &m1_caps), 2);

    // Snapdragon 8 Elite (6 Perf @ 768 + 2 Prime @ 1024): busy cores use (load << 20)/cap.
    let (s8e_caps, s8e_asym) = sched::normalize_cpu_capacities(&[768, 768, 768, 768, 768, 768, 1024, 1024], 8);
    assert!(s8e_asym);
    assert_eq!(s8e_caps, [768, 768, 768, 768, 768, 768, 1024, 1024]);
    let loads_busy = [2usize, 2, 2, 2, 2, 2, 2, 3];
    assert_eq!(sched::select_cpu_capacity_aware(0xff, 0xff, 0, 0, &loads_busy, &s8e_caps), 6);
    // When all Prime cores are busier (load=2 -> 2048), Perf core with load=1 (1365) wins.
    let loads_spill = [2usize, 1, 2, 2, 2, 2, 2, 2];
    assert_eq!(sched::select_cpu_capacity_aware(0xff, 0xff, 0, 6, &loads_spill, &s8e_caps), 1);

    // Seeded idle tie-breaking rotates across equal-capacity idle cores while preserving `last` affinity.
    let c_s0 = sched::select_cpu_capacity_aware_seeded(0xff, 0xff, 0, 2, &idle_all, &m1_caps, 0);
    let c_s5 = sched::select_cpu_capacity_aware_seeded(0xff, 0xff, 0, 2, &idle_all, &m1_caps, 5);
    assert_eq!(c_s0, 4);
    assert_eq!(c_s5, 5);
    let sym_loads = [1usize, 0, 0, 0, 1, 1, 1, 1];
    assert_eq!(sched::select_cpu_pure_seeded(0xff, 0xff, 0, 0, &sym_loads, 2), 2);
    assert_eq!(sched::select_cpu_pure_seeded(0xff, 0xff, 0, 0, &sym_loads, 3), 3);

    // EEVDF short-slice wakeup lag credit bounds.
    let vr_normal = sched::eevdf_wakeup_vruntime(100_000_000, 100_000_000, false);
    let vr_short = sched::eevdf_wakeup_vruntime(100_000_000, 100_000_000, true);
    assert_eq!(vr_normal, 100_000_000);
    assert_eq!(vr_short, 100_000_000 - sched::FAIR_SHORT_SLICE_LAG_NS);
    assert!(vr_short >= 100_000_000 - sched::FAIR_WAKE_LAG_NS);

    // Moving between CPUs keeps the position relative to the source queue's floor.
    // CPU1's clock 3 s ahead of CPU0's: a task 1 ms past CPU1's floor lands 1 ms
    // past CPU0's floor, not 3 s past it.
    let s = 1_000_000_000u64;
    assert_eq!(sched::fair_migrate_vruntime(4 * s + 1_000_000, 4 * s, s), s + 1_000_000);
    // ... and 2 ms before it lands 2 ms before.
    assert_eq!(sched::fair_migrate_vruntime(4 * s - 2_000_000, 4 * s, s), s - 2_000_000);
    // Far ahead or far behind is bounded by FAIR_WAKE_LAG_NS both ways.
    assert_eq!(sched::fair_migrate_vruntime(9 * s, 4 * s, s), s + sched::FAIR_WAKE_LAG_NS);
    assert_eq!(sched::fair_migrate_vruntime(0, 4 * s, s), s - sched::FAIR_WAKE_LAG_NS);
    // A floor near zero saturates instead of wrapping.
    assert_eq!(sched::fair_migrate_vruntime(0, 4 * s, 5_000_000), 0);
    assert_eq!(sched::fair_migrate_vruntime(u64::MAX, 0, u64::MAX - 1), u64::MAX);
}

#[test]
fn test_smaps_page_classify_relro_and_file_cow() {
    // 1. Relocated PT_GNU_RELRO (`MAP_PRIVATE` file-backed, mprotect'd R/O, private CoW frame):
    //    must report Anonymous + Private_Dirty so dropStartupPages() won't MADV_DONTNEED it.
    assert!(usermm::is_anon_resident_page(false, true, false, false));
    assert_eq!(
        usermm::smaps_page_classify(false, true, false, false, false, 1),
        (true, false, true)
    );

    // 2. Forked PT_GNU_RELRO (private CoW frame shared across parent+child):
    //    still Anonymous, counted in Shared_Dirty.
    assert_eq!(
        usermm::smaps_page_classify(false, true, false, false, false, 2),
        (true, true, true)
    );

    // 3. Clean file-backed .text / .rodata present in page cache (sc=2):
    //    NOT anonymous -> Shared_Clean, Anonymous=0.
    assert!(!usermm::is_anon_resident_page(false, true, false, true));
    assert_eq!(
        usermm::smaps_page_classify(false, true, false, false, true, 2),
        (false, true, false)
    );

    // 4. Clean file-backed .rodata evicted from page cache (sc=1):
    //    NOT anonymous -> Private_Clean, Anonymous=0.
    assert_eq!(
        usermm::smaps_page_classify(false, true, false, false, true, 1),
        (false, false, false)
    );

    // 5. Anonymous read-only VMA: Anonymous + Private_Dirty.
    assert!(usermm::is_anon_resident_page(false, false, false, false));
    assert_eq!(
        usermm::smaps_page_classify(false, false, false, false, false, 1),
        (true, false, true)
    );

    // 6. MAP_SHARED file VMA: not anonymous, shared clean bucket.
    assert!(!usermm::is_anon_resident_page(true, true, false, true));
    assert_eq!(
        usermm::smaps_page_classify(true, true, false, true, true, 1),
        (false, true, false)
    );

    // 7. Special VMA (vDSO/vvar/DMA): not anonymous.
    assert!(!usermm::is_anon_resident_page(false, false, true, false));
    assert_eq!(
        usermm::smaps_page_classify(false, false, true, false, false, 1),
        (false, false, false)
    );
}

#[test]
fn test_psi_ewma_trigger_and_uclamp() {
    // 1. PSI EWMA convergence and formatting
    let a = psi::calc_load_n([0, 0, 0], 100, 1);
    assert!(a[0] > a[1] && a[1] > a[2]);
    let pct0 = psi::fixed_to_centipct(psi::PSI_LOAD_PCT_MAX);
    assert_eq!(pct0, 10_000);
    let txt = psi::format_psi_text(true, [750, 125, 0], 42_000, [50, 0, 0], 1_000);
    assert!(txt.contains("some avg10=7.50 avg60=1.25 avg300=0.00 total=42000\n"));
    assert!(txt.contains("full avg10=0.50 avg60=0.00 avg300=0.00 total=1000\n"));

    // 2. PSI trigger parsing + bounds
    let t = psi::parse_psi_trigger(b"some 150000 1000000\n", true).unwrap();
    assert!(!t.full && t.stall_us == 150_000 && t.window_us == 1_000_000);
    let t2 = psi::parse_psi_trigger(b"full 500000 1000000\0", true).unwrap();
    assert!(t2.full);
    assert!(psi::parse_psi_trigger(b"full 500000 1000000", false).is_err());
    assert!(psi::parse_psi_trigger(b"some 0 1000000", true).is_err());
    assert!(psi::parse_psi_trigger(b"some 1500000 1000000", true).is_err());
    assert!(psi::parse_psi_trigger(b"some 1000 400000", true).is_err());
    assert!(psi::parse_psi_trigger(b"some 1000 11000000", true).is_err());

    // 3. uclamp validation, cgroup parsing/formatting, and effective clamping
    assert!(sched::validate_uclamp_pair(0, 1024).is_ok());
    assert!(sched::validate_uclamp_pair(512, 256).is_err());
    assert!(sched::validate_uclamp_pair(0, 1025).is_err());
    assert_eq!(sched::parse_cgroup_uclamp(b"max\n"), Ok(1024));
    assert_eq!(sched::parse_cgroup_uclamp(b"0\n"), Ok(0));
    assert_eq!(sched::parse_cgroup_uclamp(b"15.00\n"), Ok(154));
    assert_eq!(sched::parse_cgroup_uclamp(b"100.00"), Ok(1024));
    assert!(sched::parse_cgroup_uclamp(b"100.01").is_err());
    assert_eq!(sched::format_cgroup_uclamp(1024), "max\n");
    assert_eq!(sched::format_cgroup_uclamp(512), "50.00\n");
    assert_eq!(sched::effective_uclamp(256, 1024, 128, 300, 1024, 1024), (256, 300));
    assert_eq!(sched::effective_uclamp(800, 1024, 0, 200, 1024, 1024), (200, 200));
}

#[test]
fn test_pelt_decay_convergence_and_util_est() {
    let mut st = sched::PeltState::new();
    let mut now = 1_000_000_000u64;
    st = sched::pelt_update(st, now, true, 1024, 1024);
    assert_eq!(st.util_avg, 0);

    // 100 ms of 100% running on full-capacity core converges high (> 850/1024).
    for _ in 0..100 {
        now += 1_024_000;
        st = sched::pelt_update(st, now, true, 1024, 1024);
    }
    let peak = st.util_avg;
    assert!(peak > 850 && peak <= 1024, "peak util_avg={peak}");

    // util_est rises fast on sleep, then decays gently across low-util sleeps.
    let est1 = sched::pelt_util_est_on_sleep(st.util_est, peak);
    assert_eq!(est1, peak);

    // 64 ms of sleep halves util_avg (~1/4 after 64 ms).
    for _ in 0..64 {
        now += 1_024_000;
        st = sched::pelt_update(st, now, false, 1024, 1024);
    }
    assert!(st.util_avg <= peak / 3, "sleep util_avg={}", st.util_avg);
    let est2 = sched::pelt_util_est_on_sleep(est1, st.util_avg);
    assert!(est2 < est1 && est2 > st.util_avg);
    assert_eq!(sched::pelt_effective_util(st.util_avg, est2, 512, 768), core::cmp::min(est2, 768));
}

#[test]
fn test_eas_big_little_uclamp_placement() {
    // Cluster 0: cpu 0..=1 LITTLE (cap=384); Cluster 1: cpu 2..=3 BIG (cap=1024)
    let mut little = sched::ClusterEm::empty();
    little.cpu_mask = 0x3;
    little.max_cap = 384;
    little.n_opps = 3;
    little.opps[0] = sched::OppPoint { freq_khz: 600_000, power_mw: 80, cap: 160 };
    little.opps[1] = sched::OppPoint { freq_khz: 1_000_000, power_mw: 150, cap: 270 };
    little.opps[2] = sched::OppPoint { freq_khz: 1_400_000, power_mw: 260, cap: 384 };

    let mut big = sched::ClusterEm::empty();
    big.cpu_mask = 0xc;
    big.max_cap = 1024;
    big.n_opps = 3;
    big.opps[0] = sched::OppPoint { freq_khz: 1_200_000, power_mw: 520, cap: 480 };
    big.opps[1] = sched::OppPoint { freq_khz: 1_800_000, power_mw: 980, cap: 768 };
    big.opps[2] = sched::OppPoint { freq_khz: 2_400_000, power_mw: 1800, cap: 1024 };

    let clusters = [little, big, sched::ClusterEm::empty(), sched::ClusterEm::empty()];
    let cluster_of = [0, 0, 1, 1, 0, 0, 0, 0];
    let caps = [384, 384, 1024, 1024, 1024, 1024, 1024, 1024];
    let loads_idle = [0usize; 8];
    let utils_idle = [0u32; 8];

    // Low-uclamp task picks energy-efficient LITTLE core.
    let c_low = sched::select_cpu_eas(0xf, 0xf, 0, 2, &loads_idle, &caps, &utils_idle, &cluster_of, &clusters, 2, 100, 0, 256, 0);
    assert!(c_low <= 1, "low-uclamp task picked cpu{c_low}");

    // Boosted high-uclamp_min task picks BIG core.
    let c_high = sched::select_cpu_eas(0xf, 0xf, 0, 0, &loads_idle, &caps, &utils_idle, &cluster_of, &clusters, 2, 100, 800, 1024, 0);
    assert!(c_high == 2 || c_high == 3, "high-uclamp task picked cpu{c_high}");

    // Misfit check detects boosted task stuck on LITTLE cpu0 or capped task on BIG cpu2.
    assert!(sched::eas_is_misfit(0, 100, 800, 1024, 0xf, 0xf, 0, &caps));
    assert!(sched::eas_is_misfit(2, 100, 0, 256, 0xf, 0xf, 0, &caps));
    assert!(!sched::eas_is_misfit(2, 900, 800, 1024, 0xf, 0xf, 0, &caps));
}

#[test]
fn test_schedutil_and_adpf_controller() {
    let mut big = sched::ClusterEm::empty();
    big.cpu_mask = 0xc;
    big.max_cap = 1024;
    big.n_opps = 3;
    big.opps[0] = sched::OppPoint { freq_khz: 1_200_000, power_mw: 520, cap: 480 };
    big.opps[1] = sched::OppPoint { freq_khz: 1_800_000, power_mw: 980, cap: 768 };
    big.opps[2] = sched::OppPoint { freq_khz: 2_400_000, power_mw: 1800, cap: 1024 };

    assert_eq!(sched::schedutil_target_freq(&big, 100, 0, 1024, false, 1024), 0);
    assert_eq!(sched::schedutil_target_freq(&big, 100, 850, 1024, false, 1024), 2);
    assert_eq!(sched::schedutil_target_freq(&big, 900, 0, 400, false, 1024), 0);
    assert_eq!(sched::schedutil_target_freq(&big, 10, 0, 1024, true, 1024), 2);

    let mut adpf = sched::AdpfHintState::new(8_333_333);
    for _ in 0..5 {
        adpf = sched::adpf_report_actual_duration(adpf, 14_000_000, 8_333_333, 512);
    }
    assert!(adpf.boost_uclamp_min >= 512 && adpf.deadline_misses == 5 && adpf.frames_reported == 5);
    let peak_boost = adpf.boost_uclamp_min;
    for _ in 0..8 {
        adpf = sched::adpf_report_actual_duration(adpf, 3_000_000, 8_333_333, 512);
    }
    assert!(adpf.boost_uclamp_min < peak_boost);

    let (rt, dl, per) = sched::adpf_deadline_params_for_fps(120, 25);
    assert!(sched::dl_params_valid(rt, dl, per));
    assert_eq!(per, 8_333_333);
}

#[test]
fn a63_cgroup_v2_weight_mem_high_and_io_max_helpers() {
    use crate::{cgroup, sched};

    // cpu.weight EEVDF scaling
    assert_eq!(sched::cgroup_weighted_delta(1_000_000, 100), 1_000_000);
    assert_eq!(sched::cgroup_weighted_delta(0, 900), 0);
    assert!(sched::cgroup_weighted_delta(900_000, 900) < sched::cgroup_weighted_delta(900_000, 100));
    assert!(sched::cgroup_weighted_delta(900_000, 50) > sched::cgroup_weighted_delta(900_000, 100));

    // memory.high proportional delay
    assert_eq!(cgroup::mem_high_delay_ns(0, 4096), 0);
    let d_lo = cgroup::mem_high_delay_ns(4096, 1024 * 1024);
    let d_hi = cgroup::mem_high_delay_ns(1024 * 1024, 1024 * 1024);
    assert!(d_lo >= 200_000 && d_hi == 5_000_000 && d_hi >= d_lo);

    // io.max token bucket (1 MB/s limit, 512 KB burst should sleep ~500ms clamped <= 250ms)
    let (tb, ti, _, w0) = cgroup::io_throttle_step(1_048_576, 100, 0, 0, Some(1_048_576), Some(100), 524_288);
    assert_eq!(w0, 0);
    assert_eq!(tb, 524_288);
    assert_eq!(ti, 99);

    let (tb2, _, _, w1) = cgroup::io_throttle_step(0, 10, 1_000_000_000, 1_000_000_000, Some(1_000_000), None, 200_000);
    assert_eq!(tb2, 0);
    assert!(w1 >= 150_000_000 && w1 <= 250_000_000);
}
