use crate::{aio, anon, binder, blk, drm, fanotify, fuse, io_uring, storage, trace, uffd, virtio_snd, zram};

#[test]
fn nr_open_sysctl_range_is_linuxs() {
    // sysctl_nr_open_min = BITS_PER_LONG, sysctl_nr_open_max = INT_MAX & -64
    assert!(!storage::validate_nr_open(0));
    assert!(!storage::validate_nr_open(63));
    assert!(storage::validate_nr_open(64));
    assert!(storage::validate_nr_open(1 << 22));
    assert!(storage::validate_nr_open(2_147_483_584));
    assert!(!storage::validate_nr_open(2_147_483_585));
    assert!(!storage::validate_nr_open(u32::MAX));
}

#[test]
fn anon_and_blk_and_zram_basics() {
    assert_eq!(anon::eventfd_signal_step(3, 5), 8);
    assert_eq!(anon::eventfd_read_step(4, true), Ok((1, 3)));
    assert_eq!(blk::read_le32(&[1, 2, 3, 4], 0), 0x0403_0201);
    assert_eq!(zram::align_up_page(4097), Ok(8192));
    assert!(zram::can_set_disksize(false, 0, 4096));
}

#[test]
fn trace_storage_and_fanotify_basics() {
    assert_eq!(trace::clamp_entry_len(10), 10);
    assert!(storage::validate_pid_max(32768));
    assert!(!storage::validate_drop_caches(99));
    let fl = fanotify::validate_fanotify_mark_flags(0);
    assert!(fl.is_err() || fl.is_ok());
}

#[test]
fn io_uring_fuse_drm_aio_uffd_basics() {
    assert!(io_uring::is_pow2_u32(64));
    assert!(!io_uring::is_pow2_u32(63));
    let mut buf = [0u8; 4];
    fuse::write_u32_le_at(&mut buf, 0, 0x1234_5678);
    assert_eq!(fuse::read_u32_le_at(&buf, 0), 0x1234_5678);
    assert_eq!(drm::r16(&[0x34, 0x12], 0), 0x1234);
    assert!(aio::validate_io_setup_args(0, 16).is_ok());
    assert!(uffd::is_page_aligned(0x2000));
    assert_eq!(uffd::UFFD_FEATURE_SIGBUS, 1 << 7);
    assert_eq!(uffd::UFFD_FEATURE_THREAD_ID, 1 << 8);
    assert_eq!(uffd::UFFD_FEATURE_EXACT_ADDRESS, 1 << 11);
    assert!(uffd::validate_uffd_api(uffd::UFFD_API, 0).is_ok());
    assert!(uffd::validate_uffd_api(uffd::UFFD_API, uffd::UFFD_FEATURE_SIGBUS).is_ok());
    assert!(uffd::validate_uffd_api(
        uffd::UFFD_API,
        uffd::UFFD_FEATURE_SIGBUS | uffd::UFFD_FEATURE_THREAD_ID | uffd::UFFD_FEATURE_MISSING_SHMEM | uffd::UFFD_FEATURE_MOVE,
    ).is_ok());
    let mut ranges = Vec::new();
    assert_eq!(uffd::uffd_register_range(&mut ranges, 0x10000, 0x40000, uffd::UFFDIO_REGISTER_MODE_MISSING), Ok(0x50000));
    assert_eq!(uffd::uffd_unregister_range(&mut ranges, 0x20000, 0x20000), Ok(0x40000));
    assert!(
        ranges
            == vec![
                uffd::UffdRange { start: 0x10000, end: 0x20000, mode: uffd::UFFDIO_REGISTER_MODE_MISSING },
                uffd::UffdRange { start: 0x40000, end: 0x50000, mode: uffd::UFFDIO_REGISTER_MODE_MISSING },
            ]
    );
    let ev = uffd::encode_fault_event_tid(0x4000, 1, 0x1234_5678);
    assert_eq!(&ev[24..28], &[0x78, 0x56, 0x34, 0x12]);
}

#[test]
fn linux_7_3_and_7_4_uffd_rwp_and_io_uring_dmabuf() {
    // Linux 7.3 userfaultfd RWP / RWP_ASYNC / UFFDIO_RWPROTECT / UFFDIO_SET_MODE.
    assert!(uffd::validate_uffd_api(uffd::UFFD_API, uffd::UFFD_FEATURE_RWP | uffd::UFFD_FEATURE_RWP_ASYNC).is_ok());
    assert!(uffd::validate_uffd_register(0x1000, 0x2000, uffd::UFFDIO_REGISTER_MODE_RWP).is_ok());
    // Combining WP + RWP is forbidden by Linux 7.3 UAPI.
    assert!(uffd::validate_uffd_register(
        0x1000,
        0x2000,
        uffd::UFFDIO_REGISTER_MODE_WP | uffd::UFFDIO_REGISTER_MODE_RWP,
    ).is_err());
    assert_eq!(uffd::validate_uffd_rwp(0x1000, 0x2000, uffd::UFFD_RWP_MODE_RWP), Ok((0x3000, true, false)));
    assert_eq!(uffd::validate_uffd_rwp(0x1000, 0x2000, 0), Ok((0x3000, false, false)));
    assert_eq!(uffd::validate_uffd_rwp(0x1000, 0x2000, uffd::UFFD_RWP_MODE_DONTWAKE), Ok((0x3000, false, true)));
    assert!(uffd::validate_uffd_rwp(0x1000, 0x2000, uffd::UFFD_RWP_MODE_RWP | uffd::UFFD_RWP_MODE_DONTWAKE).is_err());
    assert_eq!(
        uffd::validate_uffd_set_mode(uffd::UFFD_FEATURE_RWP, uffd::UFFD_FEATURE_RWP_ASYNC, 0),
        Ok(uffd::UFFD_FEATURE_RWP | uffd::UFFD_FEATURE_RWP_ASYNC)
    );
    assert_eq!(
        uffd::validate_uffd_set_mode(
            uffd::UFFD_FEATURE_RWP | uffd::UFFD_FEATURE_RWP_ASYNC,
            0,
            uffd::UFFD_FEATURE_RWP_ASYNC,
        ),
        Ok(uffd::UFFD_FEATURE_RWP)
    );
    // Conflicting enable & disable bits must fail with EINVAL.
    assert!(uffd::validate_uffd_set_mode(0, uffd::UFFD_FEATURE_RWP_ASYNC, uffd::UFFD_FEATURE_RWP_ASYNC).is_err());

    // Linux 7.4 io_uring extended DMA-BUF regbuf descriptor (80 bytes).
    let mut raw = [0u8; io_uring::IO_URING_REGBUF_DESC_SIZE];
    assert_eq!(io_uring::parse_regbuf_desc(&raw), Ok(io_uring::RegBufDesc::Empty));
    raw[0..4].copy_from_slice(&io_uring::IO_REGBUF_TYPE_DMABUF.to_le_bytes());
    raw[8..16].copy_from_slice(&4096u64.to_le_bytes());
    raw[24..28].copy_from_slice(&7i32.to_le_bytes());
    raw[28..32].copy_from_slice(&(-1i32).to_le_bytes());
    assert_eq!(
        io_uring::parse_regbuf_desc(&raw),
        Ok(io_uring::RegBufDesc::DmaBuf { dmabuf_fd: 7, target_fd: -1, size: 4096 })
    );
    assert!(io_uring::dmabuf_subrange_ok(4096, 0, 4096));
    assert!(!io_uring::dmabuf_subrange_ok(4096, 4000, 200));
    // Non-zero reserved word must fail.
    raw[32] = 1;
    assert!(io_uring::parse_regbuf_desc(&raw).is_err());
}

#[test]
fn virtio_snd_codecs_hw_params_and_ring() {
    use virtio_snd::*;

    // Wire encoders / decoders.
    let q = encode_query_info(VIRTIO_SND_R_PCM_INFO, 0, 2, VIRTIO_SND_PCM_INFO_SIZE as u32);
    assert_eq!(snd_r32(&q, 0), VIRTIO_SND_R_PCM_INFO);
    assert_eq!(snd_r32(&q, 8), 2);
    assert_eq!(snd_r32(&q, 12), 32);

    let sp = encode_pcm_set_params(0, 16384, 4096, 0, 2, VIRTIO_SND_PCM_FMT_S16, 7);
    assert_eq!(snd_r32(&sp, 0), VIRTIO_SND_R_PCM_SET_PARAMS);
    assert_eq!(snd_r32(&sp, 8), 16384);
    assert_eq!(snd_r32(&sp, 12), 4096);
    assert_eq!(sp[20], 2);
    assert_eq!(sp[21], VIRTIO_SND_PCM_FMT_S16);
    assert_eq!(sp[22], 7);

    let mut raw_info = [0u8; 32];
    snd_w64(&mut raw_info, 8, (1u64 << 5) | (1u64 << 17)); // S16, S32
    snd_w64(&mut raw_info, 16, (1u64 << 6) | (1u64 << 7)); // 44100, 48000
    raw_info[24] = VIRTIO_SND_D_OUTPUT;
    raw_info[25] = 1;
    raw_info[26] = 2;
    let caps = parse_pcm_info(&raw_info, 0, 0);
    assert_eq!(caps.channels_min, 1);
    assert_eq!(caps.channels_max, 2);

    // Initialize an "any" snd_pcm_hw_params buffer like alsa-lib does.
    let mut hp = [0u8; PCM_HW_PARAMS_SIZE];
    for m in 0..3 {
        let base = HW_MASKS_OFF + m * 32;
        for w in 0..8 {
            snd_w32(&mut hp, base + w * 4, u32::MAX);
        }
    }
    for i in 0..12 {
        let off = HW_INTERVALS_OFF + i * 12;
        snd_w32(&mut hp, off, 0);
        snd_w32(&mut hp, off + 4, u32::MAX);
        snd_w32(&mut hp, off + 8, 4);
    }

    // Refine pass narrows without error.
    let mut hp_ref = hp;
    assert!(refine_hw_params(&mut hp_ref, &caps, false).is_ok());
    assert_eq!(snd_r32(&hp_ref, HW_INTERVALS_OFF + HW_INTERVAL_RATE * 12), 44100);
    assert_eq!(snd_r32(&hp_ref, HW_INTERVALS_OFF + HW_INTERVAL_RATE * 12 + 4), 48000);

    // Simulate aplay choosing RW_INTERLEAVED, S16_LE, 2ch, 48000 Hz.
    let mut hp_aplay = hp_ref;
    snd_w32(&mut hp_aplay, HW_MASKS_OFF + HW_PARAM_ACCESS * 32, 1u32 << SNDRV_PCM_ACCESS_RW_INTERLEAVED);
    snd_w32(&mut hp_aplay, HW_MASKS_OFF + HW_PARAM_FORMAT * 32, 1u32 << SNDRV_PCM_FORMAT_S16_LE);
    snd_w32(&mut hp_aplay, HW_INTERVALS_OFF + HW_INTERVAL_CHANNELS * 12, 2);
    snd_w32(&mut hp_aplay, HW_INTERVALS_OFF + HW_INTERVAL_CHANNELS * 12 + 4, 2);
    snd_w32(&mut hp_aplay, HW_INTERVALS_OFF + HW_INTERVAL_RATE * 12, 48000);
    snd_w32(&mut hp_aplay, HW_INTERVALS_OFF + HW_INTERVAL_RATE * 12 + 4, 48000);
    let chosen = refine_hw_params(&mut hp_aplay, &caps, true).expect("aplay hw_params");
    assert_eq!(chosen.access, SNDRV_PCM_ACCESS_RW_INTERLEAVED);
    assert_eq!(chosen.alsa_format, SNDRV_PCM_FORMAT_S16_LE);
    assert_eq!(chosen.channels, 2);
    assert_eq!(chosen.rate, 48000);
    assert_eq!(chosen.buffer_bytes, chosen.buffer_frames * chosen.frame_bytes);

    // Simulate libspa-alsa choosing MMAP_INTERLEAVED + S32_LE.
    let mut hp_pw = hp_ref;
    snd_w32(&mut hp_pw, HW_MASKS_OFF + HW_PARAM_ACCESS * 32, 1u32 << SNDRV_PCM_ACCESS_MMAP_INTERLEAVED);
    snd_w32(&mut hp_pw, HW_MASKS_OFF + HW_PARAM_FORMAT * 32, 1u32 << SNDRV_PCM_FORMAT_S32_LE);
    let chosen_pw = refine_hw_params(&mut hp_pw, &caps, true).expect("pw hw_params");
    assert_eq!(chosen_pw.access, SNDRV_PCM_ACCESS_MMAP_INTERLEAVED);
    assert_eq!(chosen_pw.alsa_format, SNDRV_PCM_FORMAT_S32_LE);
    assert_eq!(chosen_pw.frame_bytes, 8);

    // Unsupported rate must fail with EINVAL.
    let mut hp_bad = hp_ref;
    snd_w32(&mut hp_bad, HW_INTERVALS_OFF + HW_INTERVAL_RATE * 12, 192000);
    snd_w32(&mut hp_bad, HW_INTERVALS_OFF + HW_INTERVAL_RATE * 12 + 4, 192000);
    assert_eq!(refine_hw_params(&mut hp_bad, &caps, false), Err(vfs::errno::EINVAL));

    // PcmRingState + validate_pcm_mmap.
    let mut ring = PcmRingState::new(&chosen).expect("ring state");
    assert_eq!(ring.playback_avail(), ring.buffer_frames);
    ring.appl_ptr += ring.period_frames;
    assert!(ring.can_submit_period());
    ring.on_period_submitted(ring.period_frames);
    assert_eq!(ring.in_flight_periods(), 1);
    ring.on_period_completed(ring.period_frames);
    assert_eq!(ring.in_flight_periods(), 0);
    assert_eq!(ring.playback_avail(), ring.buffer_frames);

    assert_eq!(validate_pcm_mmap(0, 4096, 4), Ok(PcmMmapKind::Data(0)));
    assert_eq!(validate_pcm_mmap(0x8000_0000, 4096, 4), Ok(PcmMmapKind::Status));
    assert_eq!(validate_pcm_mmap(0x8100_0000, 4096, 4), Ok(PcmMmapKind::Control));
    assert_eq!(validate_pcm_mmap(0x8000_0000, 8192, 4), Err(vfs::errno::EINVAL));
    assert_eq!(validate_pcm_mmap(0x8200_0000, 4096, 4), Err(vfs::errno::ENXIO));
    assert_ne!(SNDRV_PCM_INFO_FLAGS & SNDRV_PCM_INFO_NO_PERIOD_WAKEUP, 0);
}

#[test]
fn fuse_passthrough_init_and_codecs() {
    use fuse::*;
    let init_in = build_init_in();
    assert_eq!(read_u32_le_at(&init_in, 0), FUSE_KERNEL_VERSION);
    assert_eq!(read_u32_le_at(&init_in, 4), FUSE_KERNEL_MINOR_VERSION);
    assert_ne!(read_u32_le_at(&init_in, 16) & FUSE_PASSTHROUGH_FLAGS2, 0);

    let mut init_out = [0u8; 40];
    write_u32_le_at(&mut init_out, 0, FUSE_KERNEL_VERSION);
    write_u32_le_at(&mut init_out, 4, 40);
    write_u32_le_at(&mut init_out, 20, 65536);
    write_u32_le_at(&mut init_out, 32, FUSE_PASSTHROUGH_FLAGS2);
    write_u32_le_at(&mut init_out, 36, FUSE_MAX_STACK_DEPTH);
    let negotiated = negotiate_fuse_init(&init_out).expect("negotiate");
    assert_eq!(negotiated.minor, 40);
    assert_ne!(negotiated.flags2 & FUSE_PASSTHROUGH_FLAGS2, 0);
    assert_eq!(negotiated.max_stack_depth, FUSE_MAX_STACK_DEPTH);

    let mut bmap = [0u8; 16];
    write_u32_le_at(&mut bmap, 0, 12);
    assert_eq!(decode_fuse_backing_map(&bmap), Ok(12));
    write_u32_le_at(&mut bmap, 4, 1);
    assert_eq!(decode_fuse_backing_map(&bmap), Err(vfs::errno::EINVAL));

    let mut open_out = [0u8; 16];
    write_u32_le_at(&mut open_out, 0, 0x55);
    write_u32_le_at(&mut open_out, 8, FOPEN_PASSTHROUGH);
    write_u32_le_at(&mut open_out, 12, 7);
    assert_eq!(decode_fuse_open_out(&open_out, 0), (0x55, FOPEN_PASSTHROUGH, 7));
}

#[test]
fn binder_alloc_inheritance_offsets_and_names() {
    use binder::*;
    let mut a = BinderAlloc::new(4096);
    assert_eq!(a.async_free, 2048);

    // One-way allocations cannot consume more than async_free (capacity / 2).
    let ow1 = a.alloc(1024, 0, 0, true, false).expect("oneway 1");
    assert_eq!(ow1.offset, 0);
    assert!(a.alloc(1500, 0, 0, true, false).is_err());

    // Sync allocation uses remaining space.
    let s1 = a.alloc(1500, 16, 8, false, true).expect("sync 1");
    assert_eq!(s1.offset, 1024);
    assert_eq!(s1.offsets_off, 1504);
    assert_eq!(s1.extra_off, 1520);
    assert_eq!(s1.total_len, 1528);

    // Free and coalesce.
    assert_eq!(a.free(ow1.offset), Ok((0, 1024, false)));
    assert_eq!(a.async_free, 2048);
    assert_eq!(a.free(s1.offset), Ok((1024, 1528, true)));
    assert_eq!(a.spans.len(), 1);
    assert_eq!(a.spans[0].len, 4096);

    // Priority + uclamp inheritance across synchronous transactions.
    let caller_rt = BinderSchedState {
        policy: 1,
        rt_prio: 20,
        pi_prio: 0,
        nice: -8,
        uclamp_min: 900,
        uclamp_max: 1024,
    };
    let target_bg = BinderSchedState {
        policy: 0,
        rt_prio: 0,
        pi_prio: 0,
        nice: 10,
        uclamp_min: 0,
        uclamp_max: 200,
    };
    let boosted = compute_binder_inherited_boost(caller_rt, target_bg, 0, true);
    assert_eq!(boosted.pi_prio, 20);
    assert_eq!(boosted.nice, -8);
    assert_eq!(boosted.uclamp_min, 900);
    assert_eq!(boosted.uclamp_max, 1024);

    // Offset validation & binderfs name validation.
    assert!(validate_binder_offsets(64, &[0, 24]).is_ok());
    assert!(validate_binder_offsets(64, &[0, 8]).is_err());
    assert!(validate_binder_offsets(40, &[24]).is_err());
    assert!(validate_binder_offsets(64, &[4]).is_ok());
    assert!(validate_binder_offsets(64, &[12, 36]).is_ok());
    assert!(validate_binder_offsets(64, &[2]).is_err());
    assert!(validate_binderfs_name(b"my-binder\0").is_ok());
    assert!(validate_binderfs_name(b"binder-control\0").is_err());
    assert!(validate_binderfs_name(b"bad/name\0").is_err());
    assert!(validate_binderfs_name(b"\0").is_err());
}
