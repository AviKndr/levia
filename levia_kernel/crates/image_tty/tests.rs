use crate::{devices, drm, input, tty};

#[test]
fn test_termios_and_device_routing() {
    let t = devices::Termios {
        iflag: 0x100,
        oflag: 5,
        cflag: 0o277,
        lflag: 0o1050,
        line: 0,
        cc: [0u8; 19],
    };
    let t2: devices::Termios2 = t.into();
    let back: devices::Termios = t2.into();
    assert_eq!(back.iflag, t.iflag);
    assert_eq!(back.cflag, t.cflag);

    assert_eq!(
        devices::route_device(false, 4, 2),
        Some(devices::DeviceRoute::Vt(2))
    );
    assert_eq!(
        devices::route_device(true, 7, 3),
        Some(devices::DeviceRoute::Loop(3))
    );
    let plan = devices::blk_io_plan(8, 3584, 2048).unwrap();
    assert_eq!(plan.n, 512);
}

#[test]
fn test_tty_ring_winsize_and_ldisc() {
    let mut ring = tty::TtyRing::new();
    ring.push_slice(b"hello");
    assert_eq!(ring.len(), 5);
    assert_eq!(ring.pop_front(), Some(b'h'));
    let mut out = [0u8; 4];
    assert_eq!(ring.read_into(&mut out), 4);
    assert_eq!(&out, b"ello");
    assert!(ring.is_empty());

    let clamped = tty::clamp_winsize([0, 200, 0, 0]);
    assert_eq!(clamped[0], 24);
    assert_eq!(clamped[1], 200);

    let mut s2m = tty::TtyRing::new();
    tty::ldisc_slave_write(&mut s2m, b"a\nb", true);
    let mut buf = [0u8; 8];
    let n = s2m.read_into(&mut buf);
    assert_eq!(&buf[..n], b"a\r\nb");
}

#[test]
fn test_vt12_ldisc_signals_canon_ixon_and_pkt_mode() {
    assert_eq!(tty::VT_COUNT, 12);
    assert_eq!(tty::vt_state_mask(), 0xfff);
    assert_eq!(devices::VT_MAX_MINOR, 12);
    for min in 0..=12u32 {
        assert_eq!(devices::route_device(false, 4, min), Some(devices::DeviceRoute::Vt(min)));
    }
    assert_eq!(devices::route_device(false, 4, 13), None);

    assert_eq!(tty::ldisc_setd(0), Ok(0));
    assert_eq!(tty::ldisc_setd(1), Err(22));  // N_SLIP -> EINVAL
    assert_eq!(tty::ldisc_setd(17), Err(22)); // N_SLCAN -> EINVAL
    assert_eq!(tty::ldisc_getd(0), 0);

    let d = devices::default_termios2();
    let cc = &d.cc;
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, cc, 3),
        tty::LdiscAction::Signal(tty::TtySignal::Int)
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, cc, 28),
        tty::LdiscAction::Signal(tty::TtySignal::Quit)
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, cc, 26),
        tty::LdiscAction::Signal(tty::TtySignal::Susp)
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag | tty::TTY_IXON, d.lflag, cc, 19),
        tty::LdiscAction::StopOutput
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag | tty::TTY_IXON, d.lflag, cc, 17),
        tty::LdiscAction::StartOutput
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, cc, 21),
        tty::LdiscAction::Kill { echo_kill: true }
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, cc, 23),
        tty::LdiscAction::Werase { echo_bs: true }
    );
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, cc, 4),
        tty::LdiscAction::CanonEof
    );

    // Disabled cc[i] == 0 must not hijack NUL bytes.
    let mut disabled_cc = *cc;
    disabled_cc[tty::CC_VINTR] = 0;
    assert_eq!(
        tty::ldisc_classify_byte(d.iflag, d.lflag, &disabled_cc, 0),
        tty::LdiscAction::CanonChar { ch: 0, echo_crlf: false, echo_ch: true, flush: false }
    );

    // Line editing: werase & kill & canon EOF
    let mut line = tty::TtyRing::new();
    let mut echo = tty::TtyRing::new();
    let mut m2s = tty::TtyRing::new();
    line.push_slice(b"hello world  ");
    tty::ldisc_werase(&mut line, &mut echo, true);
    assert_eq!(line.len(), 6); // "hello "
    let mut tmp = [0u8; 16];
    let n = line.read_into(&mut tmp);
    assert_eq!(&tmp[..n], b"hello ");

    line.push_slice(b"abc");
    tty::ldisc_kill(&mut line, &mut echo, false);
    assert!(line.is_empty());

    assert!(tty::ldisc_canon_eof(&mut line, &mut m2s));
    line.push_slice(b"hi");
    assert!(!tty::ldisc_canon_eof(&mut line, &mut m2s));
    let n = m2s.read_into(&mut tmp);
    assert_eq!(&tmp[..n], b"hi");

    // Packet mode read & DOSTOP/NOSTOP
    assert_eq!(
        tty::pkt_stop_change_bits(0, 19, 17, tty::TTY_IXON, 19, 17),
        tty::TIOCPKT_DOSTOP
    );
    assert_eq!(
        tty::pkt_stop_change_bits(tty::TTY_IXON, 19, 17, 0, 19, 17),
        tty::TIOCPKT_NOSTOP
    );

    let mut s2m = tty::TtyRing::new();
    s2m.push_slice(b"xy");
    let mut pkt_status = tty::TIOCPKT_STOP;
    let mut out = [0u8; 8];
    assert_eq!(tty::pty_master_read_buf(&mut s2m, true, &mut pkt_status, &mut out), 1);
    assert_eq!(out[0], tty::TIOCPKT_STOP);
    assert_eq!(pkt_status, 0);
    assert_eq!(tty::pty_master_read_buf(&mut s2m, true, &mut pkt_status, &mut out), 3);
    assert_eq!(&out[..3], &[tty::TIOCPKT_DATA, b'x', b'y']);
}

#[test]
fn test_vcs_routing_kmsg_and_entropy() {
    for min in 0..=12u32 {
        assert_eq!(devices::route_device(false, 7, min), Some(devices::DeviceRoute::Vcs(min)));
        assert_eq!(
            devices::route_device(false, 7, 128 + min),
            Some(devices::DeviceRoute::Vcs(128 + min))
        );
    }
    assert_eq!(devices::route_device(false, 7, 13), None);
    assert_eq!(devices::route_device(false, 7, 141), None);

    // kmsg prefix parsing forces facility >= 1 (LOG_USER) when 0 or missing.
    let (pri0, start0) = devices::kmsg_parse_write_prefix(b"<4>hello\n");
    assert_eq!(pri0, (1 << 3) | 4);
    assert_eq!(start0, 3);
    let (pri1, start1) = devices::kmsg_parse_write_prefix(b"<27>warn");
    assert_eq!(pri1, 27);
    assert_eq!(start1, 4);
    let (pri2, start2) = devices::kmsg_parse_write_prefix(b"plain line");
    assert_eq!(pri2, 12);
    assert_eq!(start2, 0);

    let rec = devices::kmsg_format_record(12, 42, 123_456, b"boot ok\n");
    assert_eq!(&rec, b"12,42,123456,-;boot ok\n");

    assert_eq!(devices::kmsg_plan_read(10, 10, 10, 64, 0), devices::KmsgReadPlan::WaitOrAgain);
    assert_eq!(
        devices::kmsg_plan_read(5, 8, 12, 64, 20),
        devices::KmsgReadPlan::OverwritePipe { new_seq: 8 }
    );
    assert_eq!(
        devices::kmsg_plan_read(9, 8, 12, 10, 20),
        devices::KmsgReadPlan::TooSmall { next_seq: 10 }
    );
    assert_eq!(
        devices::kmsg_plan_read(9, 8, 12, 64, 20),
        devices::KmsgReadPlan::Deliver { next_seq: 10, len: 20 }
    );

    // SEEK_END -> SEEK_DATA after syslog clear -> SEEK_SET
    let (s, o, ep) = devices::kmsg_reconcile_seek(devices::KMSG_END_OFF, 0, 0, 0, 1, 50, 1, 1);
    assert_eq!((s, o, ep), (50, devices::KMSG_END_OFF, 0));
    let (s2, o2, ep2) = devices::kmsg_reconcile_seek(0, devices::KMSG_END_OFF, 0, 1, 1, 60, 50, 50);
    assert_eq!((s2, o2, ep2), (50, 0, 1));
    let (s3, _, _) = devices::kmsg_reconcile_seek(0, 25, 1, 1, 3, 60, 50, 10);
    assert_eq!(s3, 3);

    assert_eq!(devices::rnd_validate_add_entropy(128, 32, 4096), Ok((128, 32)));
    assert_eq!(devices::rnd_validate_add_entropy(-1, 8, 4096), Err(22));
    assert_eq!(devices::rnd_apply_entropy_delta(200, 100), Ok(256));
    assert_eq!(devices::rnd_apply_entropy_delta(10, -50), Ok(0));
}

#[test]
fn test_vt_screen_ansi_and_vcs() {
    let mut scr = tty::VtScreen::new(25, 80);
    assert_eq!(scr.vcs_size(false), 25 * 80);
    assert_eq!(scr.vcs_size(true), 4 + 25 * 80 * 2);

    scr.write_bytes(b"AB\x1b[2;3H\x1b[31mZ");
    let mut vcs = [0u8; 25 * 80];
    let n = scr.read_vcs(false, 0, &mut vcs);
    assert_eq!(n, 25 * 80);
    assert_eq!(vcs[0], b'A');
    assert_eq!(vcs[1], b'B');
    assert_eq!(vcs[80 + 2], b'Z'); // row 1 (1-based 2), col 2 (1-based 3)

    let mut vcsa = [0u8; 4 + 25 * 80 * 2];
    let na = scr.read_vcs(true, 0, &mut vcsa);
    assert_eq!(na, vcsa.len());
    assert_eq!(&vcsa[..4], &[25, 80, 3, 1]); // cursor moved to col 3, row 1
    let cell_off = 4 + (80 + 2) * 2;
    assert_eq!(vcsa[cell_off], b'Z');
    assert_eq!(vcsa[cell_off + 1] & 0x07, 1); // SGR 31 red fg

    assert_eq!(scr.resize(0, 80), Err(22));
    assert_eq!(scr.resize(10, 40), Ok(()));
    assert_eq!(scr.vcs_size(false), 400);
    let mut small = [0u8; 4];
    scr.read_vcs(true, 0, &mut small);
    assert_eq!(&small, &[10, 40, 3, 1]);
}

#[test]
fn test_input_keymap_evdev_ring_and_clocks() {
    assert_eq!(input::validate_evdev_clockid(0), Ok(0));
    assert_eq!(input::validate_evdev_clockid(1), Ok(1));
    assert_eq!(input::validate_evdev_clockid(7), Ok(7));
    assert_eq!(input::validate_evdev_clockid(4), Err(22));
    assert_eq!(input::evdev_event_time(1, 2_500_123_999, 9_000_000_000), (2, 500_123));
    assert_eq!(input::evdev_event_time(0, 2_500_123_999, 9_001_000_000), (9, 1_000));

    let mut ring = input::EvdevEventRing::new();
    for i in 0..input::EVDEV_RING_CAP {
        let ov = ring.push(input::EvdevEventItem { sec: 1, usec: i as i64, ty: 1, code: 30, value: 1 });
        assert!(!ov);
    }
    let ov = ring.push(input::EvdevEventItem { sec: 2, usec: 0, ty: 1, code: 30, value: 1 });
    assert!(ov);
    assert!(ring.dropped);
    for _ in 0..(input::EVDEV_RING_CAP - 1) {
        assert!(ring.pop().is_some());
    }
    let last = ring.pop().unwrap();
    assert_eq!((last.ty, last.code), (input::EV_SYN, input::SYN_DROPPED));

    let mut km = input::KeymapState::new();
    let mut out = Vec::new();
    assert_eq!(km.process_key(30, 1, &mut out), input::KeyAction::Bytes); // 'a'
    km.process_key(42, 1, &mut out); // LShift down
    assert_eq!(km.process_key(30, 1, &mut out), input::KeyAction::Bytes); // 'A'
    km.process_key(42, 0, &mut out); // LShift up
    km.process_key(29, 1, &mut out); // LCtrl down
    assert_eq!(km.process_key(46, 1, &mut out), input::KeyAction::Bytes); // Ctrl+C -> 0x03
    km.process_key(29, 0, &mut out);
    assert_eq!(km.process_key(103, 1, &mut out), input::KeyAction::Bytes); // Up -> ESC [ A
    assert_eq!(&out, b"aA\x03\x1b[A");

    km.process_key(56, 1, &mut out); // LAlt down
    assert_eq!(km.process_key(61, 1, &mut out), input::KeyAction::SwitchVt(3)); // Alt+F3
    km.process_key(56, 0, &mut out);

    km.set_entry(0, 30, b'z' as u16).unwrap();
    assert_eq!(km.get_entry(0, 30), Ok(b'z' as u16));
}

#[test]
fn test_drm_multi_scanout_atomic_vblank_lease_and_blob() {
    assert_eq!(drm::conn_id_for(0), 31);
    assert_eq!(drm::crtc_id_for(0), 33);
    assert_eq!(drm::conn_id_for(1), 36);
    assert_eq!(drm::crtc_id_for(15), 108);
    assert_eq!(
        drm::classify_kms_obj(drm::cursor_plane_id_for(2), 4),
        Some(drm::KmsObjClass::Plane { scanout: 2, is_cursor: true })
    );
    assert_eq!(drm::classify_kms_obj(drm::conn_id_for(4), 4), None);

    let old_crtcs = vec![drm::AtomicCrtcState { active: true, mode_id: 201 }];
    let new_crtcs = vec![drm::AtomicCrtcState { active: true, mode_id: 201 }];
    let old_conns = vec![drm::AtomicConnState { connected: true, crtc_id: 33 }];
    let new_conns = vec![drm::AtomicConnState { connected: true, crtc_id: 33 }];
    let fbs = vec![drm::AtomicFbSpec {
        id: 1000,
        width: 1280,
        height: 800,
        fourcc: drm::DRM_FORMAT_XRGB8888,
    }];
    let modes = vec![drm::AtomicModeSpec { id: 201, w: 1280, h: 800 }];

    let ok_planes = vec![drm::AtomicPlaneState {
        scanout: 0,
        is_cursor: false,
        crtc_id: 33,
        fb_id: 1000,
        src_x: 0,
        src_y: 0,
        src_w: 1280 << 16,
        src_h: 800 << 16,
        crtc_x: 0,
        crtc_y: 0,
        crtc_w: 1280,
        crtc_h: 800,
    }];
    assert_eq!(
        drm::atomic_check(0, 1, &old_crtcs, &new_crtcs, &old_conns, &new_conns, &ok_planes, &fbs, &modes),
        Ok(())
    );

    // Reject unsupported scaling
    let mut scaled_planes = ok_planes.clone();
    scaled_planes[0].src_w = 640 << 16;
    assert_eq!(
        drm::atomic_check(0, 1, &old_crtcs, &new_crtcs, &old_conns, &new_conns, &scaled_planes, &fbs, &modes),
        Err(34) // ERANGE
    );

    // Reject out-of-bounds dst rect
    let mut oob_planes = ok_planes.clone();
    oob_planes[0].crtc_x = 100;
    assert_eq!(
        drm::atomic_check(0, 1, &old_crtcs, &new_crtcs, &old_conns, &new_conns, &oob_planes, &fbs, &modes),
        Err(34)
    );

    // Reject modeset change without ALLOW_MODESET
    let mut mode_off = new_crtcs.clone();
    mode_off[0].active = false;
    assert_eq!(
        drm::atomic_check(drm::DRM_MODE_ATOMIC_TEST_ONLY, 1, &old_crtcs, &mode_off, &old_conns, &new_conns, &vec![], &fbs, &modes),
        Err(22)
    );

    assert_eq!(drm::vblank_seq_at(33_333_334), 2);
    assert_eq!(drm::plan_wait_vblank(drm::DRM_VBLANK_RELATIVE | drm::DRM_VBLANK_EVENT, 3, 10, 1), Ok((0, 13, true)));

    let master = vec![31, 32, 33, 34, 35, 36, 37, 38, 39, 40];
    assert_eq!(drm::validate_lease_request(&master, &vec![], &vec![31, 33, 34], 2, true), Ok(()));
    assert_eq!(drm::validate_lease_request(&master, &vec![33], &vec![31, 33, 34], 2, true), Err(16)); // EBUSY
    assert_eq!(drm::validate_lease_request(&master, &vec![], &vec![31, 33], 2, true), Err(22)); // missing plane

    assert_eq!(
        drm::validate_blob_create(drm::VIRTGPU_BLOB_MEM_GUEST, drm::VIRTGPU_BLOB_FLAG_USE_MAPPABLE, 5000, 0, 4096, false),
        Ok(8192)
    );
    assert_eq!(
        drm::validate_blob_create(drm::VIRTGPU_BLOB_MEM_HOST3D, 0, 4096, 0, 4096, false),
        Err(22)
    );
}

#[test]
fn test_pty_output_is_never_dropped() {
    // A full pty used to say it had taken bytes it threw away.
    let data: Vec<u8> = (0..300_000u32).map(|i| if i % 50 == 0 { b'\n' } else { (i % 251) as u8 | 0x80 }).collect();
    for onlcr in [false, true] {
        let mut ring = tty::TtyRing::new();
        let (mut put, mut out) = (0usize, Vec::new());
        let mut buf = vec![0u8; 7001];
        while put < data.len() || ring.len() > 0 {
            let n = tty::ldisc_slave_write(&mut ring, &data[put..], onlcr);
            put += n;
            assert!(ring.len() <= tty::PTY_FLOW_LIMIT + 1);
            assert!(put == data.len() || ring.len() >= tty::PTY_FLOW_LIMIT);
            let r = ring.read_into(&mut buf);
            out.extend_from_slice(&buf[..r]);
        }
        let want: Vec<u8> = if onlcr {
            data.iter().flat_map(|&b| if b == b'\n' { vec![b'\r', b'\n'] } else { vec![b] }).collect()
        } else { data.clone() };
        assert!(out == want, "onlcr={onlcr}");
    }
}
