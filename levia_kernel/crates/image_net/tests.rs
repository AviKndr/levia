use crate::{iface, inet, ip, ipconfig, ipv6, netlink, packet, raw, sock, tcp, udp, unix, vsock, xfrm};

#[test]
fn test_iface_inet_ip_ipv6_helpers() {
    assert_eq!(iface::mask(24), 0xffff_ff00);
    assert_eq!(iface::mcast4_mac(0xe000_0001), [0x01, 0x00, 0x5e, 0x00, 0x00, 0x01]);
    let lo = inet::v4(0x7f00_0001);
    assert!(inet::is_v4(lo));
    assert_eq!(inet::v4_of(lo), 0x7f00_0001);
    let sa = inet::sockaddr(0x7f00_0001, 8080);
    assert_eq!(inet::parse(&sa), Ok((0x7f00_0001, 8080)));

    let data = [0x45u8, 0x00, 0x00, 0x14, 0x00, 0x01, 0x00, 0x00, 64, 17, 0, 0, 127, 0, 0, 1, 127, 0, 0, 1];
    let s = ip::csum_add(0, &data);
    let c = ip::csum_fold(s);
    assert_ne!(c, 0);
    let hdr = ipv6::build_ipv6_fixed_hdr(0, 20, 6, 64, inet::any_for(sock::AF_INET6), lo, 0);
    assert_eq!(hdr.len(), 40);
    assert_eq!(hdr[0] >> 4, 6);
}

#[test]
fn test_tcp_udp_raw_unix_netlink_packet_vsock() {
    assert!(tcp::seq_lt(0xffff_fff0, 10));
    assert!(tcp::seq_between(5, 0xffff_fff0, 10));
    assert_eq!(tcp::tcp_state_num(tcp::St::Established), 1);
    assert!(tcp::need_reset(tcp::St::Established));

    let seg = udp::build_udp_pkt(1234, 80, 12, b"ping");
    assert_eq!(seg.len(), 12);
    assert_eq!(udp::udp_max_payload(true), 65507);

    assert!(sock::validate_sock_type(sock::SOCK_STREAM | sock::SOCK_CLOEXEC).is_ok());
    assert_eq!(sock::align8(9), Some(16));
    assert_eq!(netlink::align4(5), 8);
    assert_eq!(packet::tpacket_hdr_size(0), Some(32));
    assert!(raw::icmp6_filter_blocked(&[0xffff_ffffu32; 8], 128));
    assert!(unix::parse_sockaddr_un_kind(b"\x01\x00/tmp/s").is_ok());

    assert_eq!(vsock::vsock_bind_cid(vsock::VMADDR_CID_ANY), Ok(vsock::VMADDR_CID_LOCAL));
    assert_eq!(vsock::vsock_backlog_clamp(-5), 1);
    assert_eq!(vsock::vsock_backlog_clamp(500), 500);
}

#[test]
fn test_tcp_cubic_and_reno_cong() {
    assert_eq!(tcp::icbrt_u64(0), 0);
    assert_eq!(tcp::icbrt_u64(1), 1);
    assert_eq!(tcp::icbrt_u64(27), 3);
    assert_eq!(tcp::icbrt_u64(1_000_000), 100);
    assert_eq!(tcp::icbrt_u64(1_000_000_000), 1000);

    assert_eq!(tcp::cong_algo_from_bytes(b"cubic\0"), Some(tcp::CongAlgo::Cubic));
    assert_eq!(tcp::cong_algo_from_bytes(b"reno"), Some(tcp::CongAlgo::Reno));
    assert_eq!(tcp::cong_algo_from_bytes(b"bbr"), None);

    // Slow start -> 3-dupACK recovery -> CA progression (CUBIC vs Reno)
    let mss = 1460usize;
    let mut cubic = tcp::TcpCong::new(tcp::CongAlgo::Cubic, mss);
    assert_eq!(cubic.cwnd, 14_600);
    tcp::cong_on_ack(&mut cubic, 1460, mss, 20, 10_000_000, 1000);
    assert_eq!(cubic.cwnd, 14_600 + 1460);
    cubic.cwnd = (mss as u64) * 100; // 146_000
    let pre_loss = cubic.cwnd;
    tcp::cong_on_loss(&mut cubic, mss, 50_000, false);
    assert_eq!(cubic.ca_state, 3);
    assert_eq!(cubic.w_max, pre_loss);
    assert_eq!(cubic.ssthresh, (pre_loss * 717) >> 10);
    assert_eq!(cubic.cwnd, cubic.ssthresh + 3 * (mss as u64));

    // Exit recovery when ack crosses recover_seq, then CUBIC grows above after_exit
    tcp::cong_on_ack(&mut cubic, 1460, mss, 20, 50_000_000, 50_000);
    assert_eq!(cubic.ca_state, 0);
    let after_exit = cubic.cwnd;
    for k in 1..=6u64 {
        tcp::cong_on_ack(&mut cubic, 1460, mss, 40, 100_000_000 + k * 40_000_000, 60_000);
    }
    assert!(cubic.cwnd > after_exit);
    assert!(tcp::cubic_w_target(cubic.origin_point, cubic.k_ms, cubic.k_ms + 2000, mss as u64) >= cubic.origin_point);

    // Fast convergence: second loss while cwnd < w_last_max shrinks w_max by (1024 + beta) / 2048
    assert!(cubic.cwnd < cubic.w_last_max);
    let second_cwnd = cubic.cwnd;
    tcp::cong_on_loss(&mut cubic, mss, 70_000, false);
    assert_eq!(cubic.w_max, (second_cwnd * (1024 + 717)) / 2048);
    assert!(cubic.w_max < pre_loss);

    // Reno halves cwnd on loss and goes to CA_Loss (4) on RTO
    let mut reno = tcp::TcpCong::new(tcp::CongAlgo::Reno, mss);
    reno.cwnd = 29_200;
    tcp::cong_on_loss(&mut reno, mss, 10_000, false);
    assert_eq!(reno.ssthresh, 14_600);
    assert_eq!(reno.ca_state, 3);
    tcp::cong_on_loss(&mut reno, mss, 10_000, true);
    assert_eq!(reno.ca_state, 4);
    assert_eq!(reno.cwnd, mss as u64);
}

#[test]
fn test_tcp_rtt_backoff_options_sack_paws_and_info() {
    let mut est = tcp::RttEst::initial();
    assert_eq!(est.rto_ns, 1_000_000_000);
    tcp::rtt_sample(&mut est, 20_000);
    assert_eq!(est.srtt_us, 20_000);
    assert_eq!(est.rttvar_us, 10_000);
    assert_eq!(est.rto_ns, tcp::RTO_MIN); // max(20 + 4*10 = 60ms, 200ms)
    tcp::rtt_sample(&mut est, 200_000);
    assert!(est.rto_ns > tcp::RTO_MIN);
    assert_eq!(tcp::backoff_rto(40_000_000_000), tcp::RTO_MAX);

    assert!(tcp::paws_check(100, 200));
    assert!(tcp::paws_check(0xffff_fffe, 5));
    assert!(!tcp::paws_check(200, 150));

    let sack_in = [
        tcp::SackBlk { start: 2000, end: 3000 },
        tcp::SackBlk { start: 4000, end: 5000 },
    ];
    let syn_bytes = tcp::build_tcp_seg_full_bytes(
        12345,
        443,
        1000,
        2000,
        tcp::SYN | tcp::ACK,
        65535,
        1460,
        true,
        Some(7),
        Some((123456, 654321)),
        &[],
        &[],
    );
    let parsed_syn = tcp::parse_tcp_hdr(&syn_bytes).expect("parse full syn hdr");
    assert_eq!(parsed_syn.sport, 12345);
    assert_eq!(parsed_syn.dport, 443);
    assert_eq!(parsed_syn.peer_mss, 1460);
    assert_eq!(parsed_syn.peer_wscale, Some(7));
    assert!(parsed_syn.peer_sackok);
    assert_eq!(parsed_syn.peer_ts, Some((123456, 654321)));

    // Non-SYN ACK segment carries SACK blocks + timestamps cleanly
    let ack_bytes = tcp::build_tcp_seg_full_bytes(
        12345,
        443,
        1001,
        2000,
        tcp::ACK,
        65535,
        1460,
        true,
        None,
        Some((123457, 654321)),
        &sack_in,
        &[],
    );
    let parsed = tcp::parse_tcp_hdr(&ack_bytes).expect("parse ack hdr");
    assert_eq!(parsed.peer_ts, Some((123457, 654321)));
    let (sacks_out, cnt) = tcp::parse_tcp_sack_opts(&ack_bytes, parsed.doff);
    assert_eq!(cnt, 2);
    assert_eq!(sacks_out[0], sack_in[0]);
    assert_eq!(sacks_out[1], sack_in[1]);

    // Selective SACK hole skips already-SACKed leading block and pinpoints exact gap
    let s1 = [
        tcp::SackBlk { start: 1000, end: 1500 },
        tcp::SackBlk { start: 2500, end: 4000 },
    ];
    assert_eq!(tcp::sack_first_hole(1000, 4000, 1000, &s1), Some((500, 1000)));
    assert_eq!(tcp::tcp_mss_for_mtu(1500, true), 1460);
    assert_eq!(tcp::tcp_mss_for_mtu(1500, false), 1440);

    let info = tcp::pack_tcp_info(
        1, 0, 2, 1, 7, 0x77, 200_000, 40_000, 1448, 1460, 3, 2,
        10, 20, 30, 40, 1500, 65536, 12_000, 3_000, 20, 10, 1460, 3, 64_240, 5,
    );
    assert_eq!(info.len(), 104);
    assert_eq!(info[0], 1);
    assert_eq!(u32::from_le_bytes(info[8..12].try_into().unwrap()), 200_000);
    assert_eq!(u32::from_le_bytes(info[100..104].try_into().unwrap()), 5);

    assert!(tcp::tcp_parse_sockaddr(&inet::sockaddr(0, 80), sock::AF_INET, false, true)
        .map(|(a, p)| a == inet::v4(iface::LOOP4) && p == 80)
        .unwrap_or(false));
    let v4_mapped_sa = inet::sockaddr6(inet::v4(0x7f00_0001), 9090, 0);
    assert!(tcp::tcp_parse_sockaddr(&v4_mapped_sa, sock::AF_INET6, true, true).is_err());
}

#[test]
fn test_nud_pmtu_igmpv3_mldv2_and_ra() {
    assert!(ip::nud_is_valid(ip::NUD_REACHABLE));
    assert!(!ip::nud_is_valid(ip::NUD_FAILED));
    let (st, _) = ip::nud_on_send(ip::NUD_STALE, 1_000_000_000, 5_000_000_000);
    assert_eq!(st, ip::NUD_DELAY);

    let (st1, tr1, _, act1) = ip::nud_on_timer(ip::NUD_INCOMPLETE, 1, 100, 1000, 5000);
    assert_eq!((st1, tr1, act1), (ip::NUD_INCOMPLETE, 2, 1));
    let (st_fail, _, _, act_fail) = ip::nud_on_timer(ip::NUD_INCOMPLETE, 3, 100, 1000, 5000);
    assert_eq!((st_fail, act_fail), (ip::NUD_FAILED, 2));
    let (st_stale, _, _, _) = ip::nud_on_timer(ip::NUD_REACHABLE, 0, 100, 1000, 5000);
    assert_eq!(st_stale, ip::NUD_STALE);
    let (st_probe, _, _, act_probe) = ip::nud_on_timer(ip::NUD_DELAY, 0, 100, 1000, 5000);
    assert_eq!((st_probe, act_probe), (ip::NUD_PROBE, 1));
    assert_eq!(ip::pmtu_effective(1500, 1280, 576), 1280);
    assert_eq!(ip::pmtu_effective(1500, 400, 576), 576);

    let igmp = ip::build_igmpv3_report(0xe000_0101, 4, &[0x0a00_0001]);
    assert_eq!(igmp[0], 0x22);
    assert_eq!(ip::csum_fold(ip::csum_add(0, &igmp)), 0);
    let mut q = [0x11u8, 100, 0, 0, 0xe0, 0, 0, 1];
    let qc = ip::csum_fold(ip::csum_add(0, &q));
    q[2] = (qc >> 8) as u8;
    q[3] = (qc & 0xff) as u8;
    assert_eq!(ip::parse_igmp_query(&q), Some((0xe000_0001, 125)));

    let grp6 = 0xff02_0000_0000_0000_0000_0000_0000_0099u128;
    let mld = ipv6::build_mldv2_report(grp6, 4, &[]);
    assert_eq!(mld[0], 143);
    assert_eq!(&mld[12..28], &grp6.to_be_bytes());
    let mut mq = [0u8; 24];
    mq[0] = 130;
    mq[8..24].copy_from_slice(&grp6.to_be_bytes());
    assert_eq!(ipv6::parse_mld_query(&mq), Some(grp6));

    let mut ra_hdr = [0u8; 16];
    ra_hdr[0] = 134;
    ra_hdr[4] = 64;
    ra_hdr[6..8].copy_from_slice(&1800u16.to_be_bytes());
    assert_eq!(ipv6::parse_ra_header(&ra_hdr), Some((64, 1800)));
    let mut popt = [0u8; 32];
    popt[0] = 3;
    popt[1] = 4;
    popt[2] = 64;
    popt[3] = 0xc0;
    popt[4..8].copy_from_slice(&3600u32.to_be_bytes());
    popt[8..12].copy_from_slice(&1800u32.to_be_bytes());
    popt[16..24].copy_from_slice(&[0x20, 0x01, 0x0d, 0xb8, 0, 0, 0, 1]);
    let (pl, pfl, vlt, plt, pfx, next) = ipv6::parse_ra_prefix_lifetimes(&popt, 0).expect("ra opt");
    assert_eq!((pl, pfl, vlt, plt, next), (64, 0xc0, 3600, 1800, 32));
    assert_eq!(pfx >> 64, 0x2001_0db8_0000_0001);
}

#[test]
fn test_tunnels_gso_and_gro() {
    let gre = ip::build_gre_hdr(0x1234_5678, 0x2000, 0x0800);
    assert_eq!(ip::parse_gre_hdr(&gre), Some((0x0800, 0x1234_5678, 8)));
    assert_eq!(ipv6::sit_isatap_or_6to4_dst(0, 0x2002_c000_0201_0000_0000_0000_0000_0001), 0xc000_0201);

    // Construct Eth + IPv4 + TCP + 2500B payload and verify GSO segmentation + GRO reassembly
    let payload_len = 2500usize;
    let tcp_hdr = tcp::build_tcp_seg_full_bytes(1111, 80, 1000, 1, tcp::ACK | tcp::PSH, 8192, 0, false, None, None, &[], &[]);
    let mut tcp_full = tcp_hdr.clone();
    tcp_full.extend(vec![0x5au8; payload_len]);
    let ip_pkt = ip::build_ipv4_pkt(0, 42, 0x4000, 64, ip::PROTO_TCP, 0x0a00_0001, 0x0a00_0002, &tcp_full);
    let mut frame = ip::eth_frame_bytes([0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], 0x0800, &ip_pkt);
    assert_eq!(frame.len(), 14 + 20 + tcp_hdr.len() + payload_len);

    let segs = ip::gso_segment_tcp4(&frame, 1000);
    assert_eq!(segs.len(), 3);
    assert_eq!(segs[0].len(), 14 + 20 + tcp_hdr.len() + 1000);
    assert_eq!(segs[2].len(), 14 + 20 + tcp_hdr.len() + 500);
    assert_eq!(ip::csum_fold(ip::csum_add(0, &segs[0][14..34])), 0);

    // Check GRO coalesces segments 0 and 1 cleanly
    let merged = ip::gro_merge_eth(&segs[0], &segs[1], 65535).expect("gro merge");
    assert_eq!(merged.len(), 14 + 20 + tcp_hdr.len() + 2000);

    // IPv6 TCP GSO
    let src6 = 0xfe80_0000_0000_0000_0000_0000_0000_0001u128;
    let dst6 = 0xfe80_0000_0000_0000_0000_0000_0000_0002u128;
    let mut ip6_pkt = ipv6::build_ipv6_fixed_hdr(0, (tcp_hdr.len() + payload_len) as u16, ip::PROTO_TCP, 64, src6, dst6, 0);
    ip6_pkt.extend_from_slice(&tcp_full);
    frame = ip::eth_frame_bytes([0, 1, 2, 3, 4, 5], [6, 7, 8, 9, 10, 11], 0x86dd, &ip6_pkt);
    let segs6 = ip::gso_segment_tcp6(&frame, 1200);
    assert_eq!(segs6.len(), 3);
    assert_eq!(segs6[0].len(), 14 + 40 + tcp_hdr.len() + 1200);
}

#[test]
fn test_cbpf_bridge_tun_and_qdisc() {
    // cBPF program: ld [0], jeq #0x45000014 jt=1 jf=0, ret #0xffff, ret #0
    let insns = [
        sock::CbpfInsn { code: 0x20, jt: 0, jf: 0, k: 0 },
        sock::CbpfInsn { code: 0x15, jt: 0, jf: 1, k: 0x4500_0014 },
        sock::CbpfInsn { code: 0x06, jt: 0, jf: 0, k: 64 },
        sock::CbpfInsn { code: 0x06, jt: 0, jf: 0, k: 0 },
    ];
    let mut raw = Vec::new();
    for i in &insns {
        raw.extend_from_slice(&i.code.to_le_bytes());
        raw.push(i.jt);
        raw.push(i.jf);
        raw.extend_from_slice(&i.k.to_le_bytes());
    }
    let parsed = sock::parse_cbpf_insns(&raw).expect("parse cbpf");
    assert!(sock::validate_cbpf(&parsed));
    let mut pkt = vec![0x45, 0x00, 0x00, 0x14];
    pkt.extend(vec![0u8; 80]);
    let ret = sock::run_cbpf(&parsed, &pkt, 0x0800, 2, 0);
    assert_eq!(sock::sock_filter_verdict(ret, pkt.len()), Some(64));
    pkt[0] = 0x60;
    let ret_drop = sock::run_cbpf(&parsed, &pkt, 0x86dd, 2, 0);
    assert_eq!(sock::sock_filter_verdict(ret_drop, pkt.len()), None);
    // Reject invalid out-of-range jump
    assert!(!sock::validate_cbpf(&[sock::CbpfInsn { code: 0x05, jt: 0, jf: 0, k: 5 }]));

    // Bridge FDB learn / lookup / GC
    let mut fdb = Vec::new();
    iface::fdb_learn(&mut fdb, [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0x01], 3, 1_000_000_000, false, false);
    iface::fdb_learn(&mut fdb, [0xff, 0xff, 0xff, 0xff, 0xff, 0xff], 3, 1_000_000_000, false, false); // ignore mcast/bcast
    assert_eq!(fdb.len(), 1);
    assert_eq!(iface::fdb_lookup(&fdb, [0x02, 0xaa, 0xbb, 0xcc, 0xdd, 0x01], 2_000_000_000, 300_000_000_000), Some(3));
    iface::fdb_gc(&mut fdb, 400_000_000_000, 300_000_000_000);
    assert!(fdb.is_empty());

    // Qdisc pfifo_fast + fq_codel + CoDel
    assert_eq!(iface::pfifo_fast_band(0x10, 0), 0); // IPTOS_LOWDELAY -> interactive band 0
    assert_eq!(iface::pfifo_fast_band(0x00, 0), 1); // best-effort -> band 1
    assert_eq!(iface::pfifo_fast_band(0x08, 0), 2); // IPTOS_THROUGHPUT -> bulk band 2
    let bin = iface::fq_codel_flow_hash(&pkt, 64);
    assert!(bin < 64);
    let mut cst = iface::CodelState::empty();
    assert!(!iface::codel_step(&mut cst, 1_000_000, 10_000_000, 5_000_000, 100_000_000, 4));
    assert!(iface::codel_step(&mut cst, 200_000_000, 10_000_000, 5_000_000, 100_000_000, 4));

    // TUN/TAP framing (IFF_TUN strips 14-byte Ethernet header and prepends 4-byte PI unless IFF_NO_PI)
    let mut eth_ip = vec![0u8; 14];
    eth_ip.extend_from_slice(&[0x45, 0, 0, 20]);
    let pi_pkt = iface::tun_strip_for_user(iface::IFF_TUN, &eth_ip, 0x0800).expect("tun pi");
    assert_eq!(pi_pkt.len(), 8);
    assert_eq!(iface::parse_tun_pi(&pi_pkt), Some((0x0800, 4)));
    let raw_pkt = iface::tun_strip_for_user(iface::IFF_TUN | iface::IFF_NO_PI, &eth_ip, 0x0800).expect("no pi");
    assert_eq!(raw_pkt, vec![0x45, 0, 0, 20]);
    let tap_pkt = iface::tun_strip_for_user(iface::IFF_TAP | iface::IFF_NO_PI, &eth_ip, 0x0800).expect("tap");
    assert_eq!(tap_pkt.len(), 18);
}

#[test]
fn test_packet_fanout_tx_and_netlink_genl() {
    let opt = ((packet::PACKET_FANOUT_LB as u32) << 16) | 42u32;
    assert_eq!(packet::validate_fanout_opt(opt), Some((42, packet::PACKET_FANOUT_LB, 0)));
    assert_eq!(packet::select_fanout_idx(packet::PACKET_FANOUT_LB, 4, 0, 7, 0, 0), 3);
    assert!(packet::validate_fanout_opt(0xffff_0001).is_none());

    // TPACKET_V2 ring validation + TX bounds
    let mut req = [0u8; 16];
    req[0..4].copy_from_slice(&4096u32.to_le_bytes());
    req[4..8].copy_from_slice(&1u32.to_le_bytes());
    req[8..12].copy_from_slice(&2048u32.to_le_bytes());
    req[12..16].copy_from_slice(&2u32.to_le_bytes());
    let (ring, pages) = packet::validate_ring_req(&req, packet::TPACKET_V2, 0, true).unwrap().unwrap();
    assert_eq!(pages, 1);
    assert_eq!(packet::tpacket_tx_bounds(ring, packet::TPACKET_V2, 0, 60, 4096), Some((32, 92)));
    assert_eq!(packet::decode_sockopt_i32(&(-7i32).to_le_bytes(), true), Ok(-7));

    // Netlink NlPkt + genl + validation
    let mut pkt = netlink::NlPkt::new(netlink::RTM_NEWQDISC, netlink::F_REQUEST, 99, 123);
    pkt.put(&[0u8; 20]);
    pkt.attr(1, b"fq_codel\0");
    let wire = pkt.done();
    let (ty, flags, seq, start, end, next) = netlink::parse_nlmsg_hdr(&wire, 0).expect("nlhdr");
    assert_eq!((ty, flags, seq, next), (netlink::RTM_NEWQDISC, netlink::F_REQUEST, 99, wire.len()));
    let (at_ty, vs, ve, _) = netlink::parse_nlattr_step(&wire[start..end], 36).expect("attr");
    assert_eq!(at_ty, 1);
    assert_eq!(&wire[start + vs..start + ve], b"fq_codel\0");

    assert!(netlink::valid_ifname_bytes(b"sit1").is_ok());
    assert!(netlink::valid_ifname_bytes(b"bad/name").is_err());
    assert_eq!(netlink::genl_parse_hdr(&[3, 2, 0, 0]), Some((3, 2)));
    assert_eq!(netlink::genl_family_id_by_name(b"ethtool"), Some(netlink::GENL_ID_ETHTOOL));
    assert_eq!(netlink::genl_family_id_by_name(b"tcp_metrics"), Some(netlink::GENL_ID_TCP_METRICS));
}

#[test]
fn test_tcp_core_live_state_transitions() {
    let any4 = inet::any_for(sock::AF_INET);
    let cli_ip = inet::v4(0x0a00_0002);
    let srv_ip = inet::v4(0x0a00_0001);
    let now = 10_000_000_000u64;

    // 1. Active open + initiator active close:
    // Closed -> SynSent -> Established -> FinWait1 -> FinWait2 -> TimeWait -> Closed
    let mut cli = tcp::TcpCore::new(any4, tcp::CongAlgo::Cubic);
    assert_eq!(cli.st(), tcp::St::Closed);
    assert!(cli.connect_precheck().is_ok());
    cli.on_connect(cli_ip, 40000, srv_ip, 80, 1, 1000, 1460, 1500, true, true, true, 123);
    assert_eq!(cli.st(), tcp::St::SynSent);
    assert_eq!(cli.connect_precheck(), Err(sock::EALREADY));

    let syn_ack_opts = tcp::TcpPeerOpts {
        wscale: Some(7),
        sackok: true,
        ts: Some((500, tcp::tcp_ts_ms(now, 123))),
        allow_ws: true,
        allow_sack: true,
        allow_ts: true,
    };
    let step = cli.on_syn_sent_step(
        9000,
        1001,
        tcp::SYN | tcp::ACK,
        65535,
        1460,
        1500,
        now + 10_000_000,
        now + 10_000_000,
        syn_ack_opts,
    );
    assert_eq!(step, tcp::SynSentStep::Established);
    assert_eq!(cli.st(), tcp::St::Established);
    assert!(cli.was_connected);

    assert_eq!(cli.push_send_data(b"hello", 65536, false), 5);
    assert_eq!(cli.next_output_chunk(false, false), Some((5, 1001, true)));
    cli.record_output_sent(1001, 5, now + 20_000_000);
    assert_eq!(cli.sent(), 5);
    assert_eq!(cli.snd_nxt(), 1006);

    assert_eq!(cli.on_shutdown(1), Ok(tcp::ShutdownOutcome::NeedOutput));
    assert_eq!(cli.plan_fin_send(), Some(1006));
    cli.commit_fin_sent(now + 25_000_000);
    assert_eq!(cli.st(), tcp::St::FinWait1);
    assert_eq!(cli.snd_nxt(), 1007);

    // Ack payload + FIN -> FinWait2, then peer FIN -> TimeWait -> Closed
    let ack_res = cli.on_ack_accepted(
        1007,
        1007,
        1448,
        now + 30_000_000,
        now + 30_000_000,
        None,
        0,
        60,
    );
    assert_eq!(ack_res, Some((true, false, None)));
    assert_eq!(cli.st(), tcp::St::FinWait2);
    assert!(cli.try_accept_peer_fin(tcp::FIN | tcp::ACK, 9001, 0, now + 35_000_000));
    assert_eq!(cli.st(), tcp::St::TimeWait);
    cli.on_timewait_timeout();
    assert_eq!(cli.st(), tcp::St::Closed);

    // 2. Simultaneous close: FinWait1 -> Closing -> TimeWait -> Closed
    let mut sim = tcp::TcpCore::new(any4, tcp::CongAlgo::Reno);
    sim.on_connect(cli_ip, 40001, srv_ip, 80, 1, 2000, 1460, 1500, false, false, false, 1);
    assert_eq!(
        sim.on_syn_sent_step(
            5000,
            2001,
            tcp::SYN | tcp::ACK,
            32768,
            1460,
            1500,
            now,
            now,
            tcp::TcpPeerOpts { wscale: None, sackok: false, ts: None, allow_ws: false, allow_sack: false, allow_ts: false },
        ),
        tcp::SynSentStep::Established
    );
    assert_eq!(sim.on_shutdown(1), Ok(tcp::ShutdownOutcome::NeedOutput));
    assert_eq!(sim.plan_fin_send(), Some(2001));
    sim.commit_fin_sent(now);
    assert_eq!(sim.st(), tcp::St::FinWait1);
    assert!(sim.try_accept_peer_fin(tcp::FIN | tcp::ACK, 5001, 0, now));
    assert_eq!(sim.st(), tcp::St::Closing);
    assert_eq!(sim.on_ack_accepted(2002, 2002, 1460, now + 1000, now + 1000, None, 0, 60), Some((true, false, None)));
    assert_eq!(sim.st(), tcp::St::TimeWait);
    sim.on_timewait_timeout();
    assert_eq!(sim.st(), tcp::St::Closed);

    // 3. Passive open & passive close + TCP_DEFER_ACCEPT:
    // Closed -> SynRcvd -> Established -> CloseWait -> LastAck -> Closed
    let mut srv = tcp::TcpCore::new(any4, tcp::CongAlgo::Cubic);
    srv.on_passive_syn(
        srv_ip, 80, cli_ip, 40002, 7000, 100, 65535, 1460, 1460, 1500, 1, true, now, 99,
        tcp::TcpPeerOpts { wscale: Some(7), sackok: true, ts: None, allow_ws: true, allow_sack: true, allow_ts: false },
    );
    assert_eq!(srv.st(), tcp::St::SynRcvd);
    assert_eq!(srv.on_syn_rcvd_ack(7001, 65535 << 7, false, 2, now), 2);
    assert_eq!(srv.st(), tcp::St::SynRcvd);
    assert_eq!(srv.on_syn_rcvd_timeout(), tcp::SynRcvdTimeout::DeferEstablished);
    assert_eq!(srv.st(), tcp::St::Established);
    assert!(srv.try_accept_peer_fin(tcp::FIN | tcp::ACK, 101, 0, now));
    assert_eq!(srv.st(), tcp::St::CloseWait);
    assert_eq!(srv.on_shutdown(2), Ok(tcp::ShutdownOutcome::NeedOutput));
    assert_eq!(srv.plan_fin_send(), Some(7001));
    srv.commit_fin_sent(now);
    assert_eq!(srv.st(), tcp::St::LastAck);
    assert_eq!(srv.on_ack_accepted(7002, 7002, 1460, now + 1000, now + 1000, None, 0, 60), Some((true, true, None)));
    assert_eq!(srv.st(), tcp::St::Closed);

    // 4. Listen, reset, abort, disconnect, and release transitions
    let mut lst = tcp::TcpCore::new(any4, tcp::CongAlgo::Cubic);
    lst.set_listen_bound(srv_ip, 8080);
    assert_eq!(lst.on_listen(16), Ok(true));
    assert_eq!(lst.st(), tcp::St::Listen);
    assert_eq!(lst.on_listen(32), Ok(false));
    assert_eq!(lst.on_shutdown(0), Ok(tcp::ShutdownOutcome::ListenHandled));
    assert_eq!(lst.st(), tcp::St::Closed);

    let mut d = tcp::TcpCore::new(any4, tcp::CongAlgo::Cubic);
    d.set_bound(cli_ip, 12345, true, false);
    d.on_connect(cli_ip, 12345, srv_ip, 80, 1, 3000, 1460, 1500, false, false, false, 1);
    assert_eq!(
        d.on_syn_sent_step(
            8000, 3001, tcp::SYN | tcp::ACK, 65535, 1460, 1500, now, now,
            tcp::TcpPeerOpts { wscale: None, sackok: false, ts: None, allow_ws: false, allow_sack: false, allow_ts: false },
        ),
        tcp::SynSentStep::Established
    );
    assert_eq!(d.on_listen(8), Err(vfs::errno::EINVAL));
    assert!(d.disconnect_needs_reset());
    assert!(d.on_disconnect(any4));
    assert_eq!(d.st(), tcp::St::Closed);
    assert_eq!(d.lport, 12345);
    assert_eq!(d.lip, cli_ip);

    let mut rel = tcp::TcpCore::new(any4, tcp::CongAlgo::Cubic);
    rel.on_passive_syn(
        srv_ip, 80, cli_ip, 40003, 9000, 200, 65535, 1460, 1460, 1500, 1, false, now, 3,
        tcp::TcpPeerOpts { wscale: None, sackok: false, ts: None, allow_ws: false, allow_sack: false, allow_ts: false },
    );
    match rel.on_release_step(true) {
        tcp::ReleaseAction::ResetAndClose { snd_nxt: 9001, was_syn_rcvd: true } => {}
        other => panic!("unexpected release action: {:?}", other),
    }
    assert_eq!(rel.st(), tcp::St::Closed);

    rel.on_passive_syn(
        srv_ip, 80, cli_ip, 40004, 9100, 300, 65535, 1460, 1460, 1500, 1, false, now, 3,
        tcp::TcpPeerOpts { wscale: None, sackok: false, ts: None, allow_ws: false, allow_sack: false, allow_ts: false },
    );
    rel.on_abort();
    assert_eq!(rel.st(), tcp::St::Closed);
    assert!(rel.sndbuf_is_empty());

    // Direct transition helper edge checks (including 3-way FIN+ACK closing)
    assert_eq!(tcp::on_fin_acked_state(tcp::St::FinWait1), (tcp::St::FinWait2, false));
    assert_eq!(tcp::on_fin_acked_state(tcp::St::Closing), (tcp::St::TimeWait, false));
    assert_eq!(tcp::on_fin_acked_state(tcp::St::LastAck), (tcp::St::Closed, true));
    assert_eq!(tcp::on_peer_fin_state(tcp::St::Established), tcp::St::CloseWait);
    assert_eq!(tcp::on_peer_fin_state(tcp::St::FinWait1), tcp::St::Closing);
    assert_eq!(tcp::on_peer_fin_state(tcp::St::FinWait2), tcp::St::TimeWait);
    assert_eq!(tcp::on_connect_state(tcp::St::Established), tcp::St::Established);
    assert_eq!(tcp::on_timewait_expire_state(tcp::St::Established), tcp::St::Established);
}

#[test]
fn test_tcp_wraparound_sequence_and_window_bounds() {
    // 1. 32-bit modular arithmetic and RST window checks across wraparound
    let base = 0xffff_fff0u32;
    assert_eq!(tcp::seq_add_u32(base, 32), 16);
    assert_eq!(tcp::seq_add_usize(base, 32), 16);
    assert_eq!(tcp::seq_sub_u32(16, base), 32);
    assert!(tcp::seq_lt(base, 16));
    assert!(tcp::seq_le(base, base));
    assert!(tcp::seq_gt(16, base));
    assert!(tcp::seq_ge(16, base));
    assert!(tcp::seq_between(0xffff_ffff, base, 16));
    assert!(!tcp::seq_between(32, base, 16));

    assert_ne!(tcp::tcp_rst_action(0xffff_fffe, 65536, 0x0000_0001), tcp::RstAction::Drop);
    assert_eq!(tcp::tcp_rst_action(0xffff_fffe, 65536, 0x0010_0000), tcp::RstAction::Drop);
    assert_eq!(tcp::rst_reply_ack_seq(0xffff_fffe, 4, tcp::SYN | tcp::FIN), 4);

    // 2. Wraparound ACK acceptance + RX in-order & OOO splicing
    let una = 0xffff_ff00u32;
    let nxt = tcp::seq_add_usize(una, 0x201); // 512 bytes data + FIN
    assert_eq!(tcp::tcp_accept_ack_bounds(una, 0x0000_0100, nxt, 512), Some(512));
    assert_eq!(tcp::tcp_accept_ack_bounds(una, 0x0000_0101, nxt, 512), Some(512));
    assert_eq!(tcp::tcp_accept_ack_bounds(una, una.wrapping_sub(1), nxt, 512), None);
    assert_eq!(tcp::tcp_accept_ack_bounds(una, nxt.wrapping_add(1), nxt, 512), None);

    let mut core = tcp::TcpCore::new(inet::any_for(sock::AF_INET), tcp::CongAlgo::Cubic);
    core.on_passive_syn(
        inet::v4(0x0a00_0001), 80, inet::v4(0x0a00_0002), 50000,
        10, 0xffff_fff7, 65535, 1460, 1460, 1500, 1, false, 1000, 1,
        tcp::TcpPeerOpts { wscale: Some(7), sackok: true, ts: None, allow_ws: true, allow_sack: true, allow_ts: false },
    );
    assert_eq!(core.rcv_nxt, 0xffff_fff8);
    assert_eq!(core.on_syn_rcvd_ack(11, 65535 << 7, false, 0, 2000), 1);

    // Receive overlapping/wrapping slice [0xffff_fff6..0x0000_0004] while rcv_nxt == 0xffff_fff8
    assert!(core.on_recv_data_prefix(0xffff_fff6, b"xxabcdefghij", 4096, 3000));
    assert_eq!(core.rcv_nxt, 0x0000_0002);
    // Splice contiguous OOO segment [0x0000_0000..0x0000_0006]
    assert_eq!(core.push_ooo_segment(0x0000_0000, b"ABCDEF", 4096), Some(false));
    assert_eq!(core.rcv_nxt, 0x0000_0006);
    assert!(core.try_accept_peer_fin(tcp::FIN | tcp::ACK, 0x0000_0006, 0, 4000));
    assert_eq!(core.rcv_nxt, 0x0000_0007);

    let mut rx_out = [0u8; 32];
    let (got, _) = core.recv_take(&mut rx_out, false, 4096);
    assert_eq!(&rx_out[..got], b"abcdefghijCDEF");

    // 3. Scaled & unscaled window bounds
    assert_eq!(tcp::compute_window(128 * 1024, 0), 65535);
    assert_eq!(tcp::compute_window(1024, 2048), 0);
    assert_eq!(tcp::compute_scaled_window(2_000_000_000, 0, true, 14), tcp::MAX_SCALED_WND);
    assert_eq!(tcp::scale_peer_wnd(65535, true, 20), tcp::MAX_SCALED_WND);
    assert_eq!(tcp::compute_advertised_wnd(65536, 0, true, true, 7), (65535, 65535));
    // Zero-window avoidance when buffer is empty but small space > 0 shifts to 0
    assert_eq!(tcp::compute_advertised_wnd(64, 0, false, true, 7), (1, 128));
    assert!(core.window(256 * 1024) <= tcp::MAX_SCALED_WND);
    assert_eq!(core.scale_peer_wnd(65535), 65535 << 7);
}

#[test]
fn test_tcp_sack_rto_cubic_and_checksum_bounds() {
    // 1. RFC 6298 RTT/RTO clamping + exponential backoff
    let mut est = tcp::RttEst::initial();
    assert!(est.rto_ns >= tcp::RTO_MIN && est.rto_ns <= tcp::RTO_MAX);
    tcp::rtt_sample(&mut est, 0);
    assert!(est.rto_ns >= tcp::RTO_MIN && est.rto_ns <= tcp::RTO_MAX);
    tcp::rtt_sample(&mut est, u64::MAX);
    assert_eq!(est.rto_ns, tcp::RTO_MAX);
    assert!(est.srtt_us <= 120_000_000 && est.rttvar_us <= 120_000_000);
    assert_eq!(tcp::backoff_rto(tcp::RTO_MAX), tcp::RTO_MAX);
    assert_eq!(tcp::backoff_rto(500_000_000), 1_000_000_000);

    // 2. CUBIC / Reno bounds
    assert_eq!(tcp::icbrt_u64(1_000_000), 100);
    let mut cong = tcp::TcpCong::new(tcp::CongAlgo::Cubic, 1460);
    assert!(cong.cwnd >= 64);
    tcp::cong_on_ack(&mut cong, 1460, 1460, 20, 1_000_000_000, 100);
    assert!(cong.cwnd >= 14600);
    tcp::cong_on_loss(&mut cong, 1460, 5000, false);
    assert!(cong.ssthresh >= 2 * 1460 && cong.cwnd >= 2 * 1460);
    assert!(tcp::cubic_w_target(cong.cwnd, cong.k_ms, 100, 1460) >= 64);

    // 3. SACK block coalescing, option parsing, and wraparound hole recovery
    let mut sb = Vec::new();
    assert!(!tcp::push_sack_blk(&mut sb, 0xffff_ff00, 512));
    assert!(!tcp::push_sack_blk(&mut sb, 0x0000_0100, 256)); // coalesces!
    assert_eq!(sb.len(), 1);
    assert_eq!(sb[0], tcp::SackBlk { start: 0xffff_ff00, end: 0x0000_0200 });
    assert!(!tcp::push_sack_blk(&mut sb, 0x0000_1000, 100));
    assert!(tcp::push_sack_blk(&mut sb, 0x0000_2000, 100));
    assert_eq!(sb.len(), 3);

    // First un-SACKed hole across u32 wraparound
    let blks = [
        tcp::SackBlk { start: 0xffff_ff00, end: 0x0000_0100 },
        tcp::SackBlk { start: 0x0000_0300, end: 0x0000_0700 },
    ];
    assert_eq!(tcp::sack_first_hole(0xffff_ff00, 0x800, 1000, &blks), Some((0x200, 1000)));

    // 4. End-to-end TcpCore selective FastRetrans + RTO + Keepalive + Checksum + TCP_INFO
    let mut core = tcp::TcpCore::new(inet::any_for(sock::AF_INET), tcp::CongAlgo::Cubic);
    core.on_connect(inet::v4(0x0a00_0002), 50001, inet::v4(0x0a00_0001), 80, 1, 0xffff_ff00, 1460, 1500, true, true, true, 77);
    assert_eq!(
        core.on_syn_sent_step(
            10, 0xffff_ff01, tcp::SYN | tcp::ACK, 65535, 1460, 1500, 1_000_000, 1_000_000,
            tcp::TcpPeerOpts { wscale: Some(7), sackok: true, ts: Some((1, 0)), allow_ws: true, allow_sack: true, allow_ts: true },
        ),
        tcp::SynSentStep::Established
    );
    let payload = [0x41u8; 3000];
    assert_eq!(core.push_send_data(&payload, 65536, false), 3000);
    while let Some((n, seq, _)) = core.next_output_chunk(false, false) {
        core.record_output_sent(seq, n, 2_000_000);
    }
    assert_eq!(core.sent(), 3000);

    // 3rd dupACK triggers SACK-guided FastRetrans
    core.set_peer_sacks(
        [
            tcp::SackBlk { start: 0xffff_ff01u32.wrapping_add(1000), end: 0xffff_ff01u32.wrapping_add(2000) },
            tcp::SackBlk { start: 0, end: 0 },
            tcp::SackBlk { start: 0, end: 0 },
            tcp::SackBlk { start: 0, end: 0 },
        ],
        1,
    );
    assert_eq!(core.on_dup_ack(1000, 3_000_000), tcp::DupAckAction::None);
    assert_eq!(core.on_dup_ack(1000, 3_100_000), tcp::DupAckAction::None);
    assert_eq!(core.on_dup_ack(1000, 3_200_000), tcp::DupAckAction::FastRetrans(0, 1000));
    core.record_rexmit();

    // Build checksummed segment and verify pseudo+payload TCP checksum folds to 0
    let pkt = core.build_and_record_seg(0xffff_ff01, tcp::ACK | tcp::PSH, b"hi", 65536, 4_000_000, &[sb[0]]);
    assert!(pkt.len() >= 20);
    let csum = ip::csum_fold(ip::csum_add(ip::pseudo(core.lip, core.rip, ip::PROTO_TCP, pkt.len()), &pkt));
    assert_eq!(csum, 0);

    // RTO timeout & TCP_INFO & poll events
    match core.on_data_timeout() {
        tcp::DataTimeout::RetransData(take) => assert!(take >= 1 && take <= core.sent()),
        other => panic!("unexpected data timeout: {:?}", other),
    }
    assert_eq!(core.build_tcp_info(5_000_000, 65536).len(), 104);
    assert_eq!(tcp::tcp_listener_hash(1, 2, 3, 4, 5), tcp::tcp_listener_hash(1, 2, 3, 4, 5));
    assert_eq!(tcp::tcp_syn_queue_admit(16, 16, 0), (false, false));
    assert_eq!(tcp::tcp_syn_queue_admit(16, 17, 0), (true, false));
    assert!(tcp::tcp_zc_merges(10, 11));
}

#[test]
fn tcp_core_nagle_single_burst_emits_tail_and_holds_subsequent_small_write() {
    let mut core = tcp::TcpCore::new(inet::any_for(sock::AF_INET), tcp::CongAlgo::Cubic);
    let now = 10_000_000_000u64;
    core.on_connect(
        inet::v4(0x0a00_0002), 50002,
        inet::v4(0x0a00_0001), 80,
        1, 1000, 1460, 1500, true, true, true, 123,
    );
    assert_eq!(
        core.on_syn_sent_step(
            9000, 1001, tcp::SYN | tcp::ACK, 65535, 1460, 1500, now, now,
            tcp::TcpPeerOpts { wscale: Some(7), sackok: true, ts: Some((1, 0)), allow_ws: true, allow_sack: true, allow_ts: true },
        ),
        tcp::SynSentStep::Established
    );
    assert_eq!(core.eff_mss(), 1448);

    // Single burst of 3609 bytes (2 * 1448 + 713) with Nagle enabled (nodelay=false)
    // and sent==0 at entry must emit all 3 chunks including the 713-byte tail.
    let burst = vec![0x5au8; 3609];
    assert_eq!(core.push_send_data(&burst, 65536, false), 3609);
    let nodelay = false;
    let nagle_hold = !nodelay && !core.fin_queued && core.sent() > 0;
    assert!(!nagle_hold);
    let mut chunks = Vec::new();
    while let Some((n, seq, _last)) = core.next_output_chunk(nagle_hold, false) {
        chunks.push(n);
        core.record_output_sent(seq, n, now + 1_000_000);
    }
    assert_eq!(chunks, vec![1448, 1448, 713]);
    assert_eq!(core.sent(), 3609);

    // A subsequent small write (< eff_mss) while unacked data is in flight is held by Nagle.
    let small = vec![0x33u8; 500];
    assert_eq!(core.push_send_data(&small, 65536, false), 500);
    let nagle_hold_next = !nodelay && !core.fin_queued && core.sent() > 0;
    assert!(nagle_hold_next);
    assert_eq!(core.next_output_chunk(nagle_hold_next, false), None);

    // Queuing FIN flushes the held trailing small segment.
    assert_eq!(core.on_shutdown(1), Ok(tcp::ShutdownOutcome::NeedOutput));
    assert!(core.fin_queued);
    let flushed = core.next_output_chunk(nagle_hold_next, false);
    assert_eq!(flushed, Some((500, 1001 + 3609, true)));
}

#[test]
fn test_track8d_tcp_rto_recovery_metrics_and_tfo() {
    // Verify RTO loss recovery resets cwnd to 1*MSS cleanly and paces multi-segment retransmits
    // via next_loss_rexmit rather than stalling 1 packet per RTO while ignoring dup-acks in Loss state.
    let mut core = tcp::TcpCore::new(inet::any_for(sock::AF_INET), tcp::CongAlgo::Cubic);
    let now = 20_000_000_000u64;
    core.on_connect(
        inet::v4(0x0a00_0002), 51000,
        inet::v4(0x0a00_0001), 443,
        1, 5000, 1460, 1500, true, true, true, 777,
    );
    assert_eq!(
        core.on_syn_sent_step(
            8000, 5001, tcp::SYN | tcp::ACK, 65535, 1460, 1500, now, now,
            tcp::TcpPeerOpts { wscale: Some(7), sackok: true, ts: Some((10, 0)), allow_ws: true, allow_sack: true, allow_ts: true },
        ),
        tcp::SynSentStep::Established
    );
    let emss = core.eff_mss();
    let payload = vec![0x42u8; emss * 4];
    assert_eq!(core.push_send_data(&payload, 65536, false), emss * 4);
    for _ in 0..4 {
        let (n, seq, _) = core.next_output_chunk(false, false).unwrap();
        core.record_output_sent(seq, n, now);
    }
    assert_eq!(core.sent(), emss * 4);
    assert_eq!(core.on_data_timeout(), tcp::DataTimeout::RetransData(emss));
    assert_eq!(core.metrics_snapshot().5, 4);
    assert_eq!(core.on_dup_ack(emss, now + 1000), tcp::DupAckAction::None);

    // Partial ACK advances recovery, opens cwnd back up, and permits queued retransmits.
    let ack1 = 5001 + (emss as u32);
    let nxt1 = 5001 + (emss * 4) as u32;
    let acked = core.on_ack_accepted(ack1, nxt1, emss, now + 50_000_000, now + 50_000_000, None, -1, 60);
    assert!(acked.is_some());
    assert!(core.next_loss_rexmit().is_some());

    // TCP_REPAIR basics + TFO key/hash/metrics entry.
    let mut rep = tcp::TcpCore::new(inet::any_for(sock::AF_INET), tcp::CongAlgo::Cubic);
    rep.repair_connect(inet::v4(0x7f00_0001), 1234, inet::v4(0x7f00_0001), 80, 1, 1460);
    assert_eq!(rep.repair_queue_seq(2, Some(10_000)), Ok(10_000));
    assert_eq!(rep.repair_queue_seq(1, Some(20_000)), Ok(20_000));
    assert_eq!(rep.repair_set_opt(2, 1400), Ok(()));
    assert_eq!(rep.repair_set_opt(3, (7 << 16) | 7), Ok(()));
    assert_eq!(rep.repair_set_opt(4, 0), Ok(()));
    assert_eq!(rep.repair_set_opt(8, 0), Ok(()));
    rep.repair_set_snd_wnd(65535);
    assert_eq!(rep.repair_inject_rx(b"hello"), 5);

    let (k1, k2_opt) = tcp::parse_tfo_key_str(b"01020304-05060708-090a0b0c-0d0e0f10").unwrap();
    assert!(k2_opt.is_none());
    let d1 = tcp::tfo_cookie_digest(k1, true, 0x7f00_0001);
    let d2 = tcp::tfo_cookie_digest(k1, true, 0x7f00_0002);
    assert_ne!(d1, d2);
    assert_eq!(tcp::tcpm_parse_hash_entries(b"quiet tcpmhash_entries=512 root=/dev/vda"), Some(512));
    assert!(tcp::tcp_metric_hash_idx(1, 0x0a00_0001, 64, 0x1234) < 64);
    let _ = rep.tcp_metrics_entry();
}

#[test]
fn test_track8d_ipconfig_dhcp_and_pnp() {
    let cmd = ipconfig::parse_ipconfig_cmdline(
        b"console=ttyAMA0 ip=10.0.2.15:10.0.2.2:10.0.2.2:255.255.255.0:avos.example.org:eth0:off:10.0.2.3:8.8.8.8:10.0.2.4 carrier_timeout=5",
    );
    assert!(cmd.has_ip);
    assert_eq!(cmd.mode, ipconfig::IP_MODE_STATIC); // explicit :off with myaddr upgrades to static
    assert_eq!(cmd.myaddr, 0x0a00_020f);
    assert_eq!(cmd.gateway, 0x0a00_0202);
    assert_eq!(cmd.netmask, 0xffff_ff00);
    assert_eq!(cmd.dns0, 0x0a00_0203);
    assert_eq!(cmd.dns1, 0x0808_0808);
    assert_eq!(cmd.ntp0, 0x0a00_0204);
    assert!(cmd.carrier_timeout_valid && cmd.carrier_timeout_sec == 5);
    assert_eq!(&cmd.hostname[..cmd.hostname_len], b"avos");
    assert_eq!(&cmd.domain[..cmd.domain_len], b"example.org");

    let cmd_dhcp = ipconfig::parse_ipconfig_cmdline(b"ip=dhcp,1,mycid dhcpclass=avos-client");
    assert_eq!(cmd_dhcp.mode, ipconfig::IP_MODE_DHCP);
    assert_eq!(cmd_dhcp.client_id_type, 1);
    assert_eq!(&cmd_dhcp.client_id[..cmd_dhcp.client_id_len], b"mycid");
    assert_eq!(&cmd_dhcp.vendor_class[..cmd_dhcp.vendor_class_len], b"avos-client");

    // Static validation rejects broadcast/network/loopback-gateway-mismatch/class-D/E.
    assert_eq!(ipconfig::validate_static_ipcfg(0x0a00_020f, 0, 0x0a00_0201), (0, 0xff00_0000));
    assert!(ipconfig::validate_static_ipcfg(0xe000_0001, 0, 0).0 < 0);
    assert!(ipconfig::validate_static_ipcfg(0x0a00_0200, 0xffff_ff00, 0).0 < 0);
    assert!(ipconfig::validate_static_ipcfg(0x0a00_020f, 0xffff_ff00, 0x0a00_0301).0 < 0);

    // DHCP craft + parse round-trip.
    let mac = [0x52, 0x54, 0x00, 0x12, 0x34, 0x56];
    let xid = 0xdead_beef;
    let req = ipconfig::craft_bootp_dhcp_packet(
        ipconfig::DHCPDISCOVER, xid, &mac, 0, 0, 0, b"avos", 1, &mac, 2, 1500,
    );
    assert!(req.len() >= 300);
    let mut rep_pkt = req.clone();
    rep_pkt[0] = 2; // BOOTREPLY
    rep_pkt[16..20].copy_from_slice(&0x0a00_020fu32.to_be_bytes()); // yiaddr
    let mut o = 240;
    rep_pkt[o..o + 3].copy_from_slice(&[53, 1, ipconfig::DHCPOFFER]); o += 3;
    rep_pkt[o..o + 6].copy_from_slice(&[1, 4, 255, 255, 255, 0]); o += 6;
    rep_pkt[o..o + 6].copy_from_slice(&[3, 4, 10, 0, 2, 2]); o += 6;
    rep_pkt[o..o + 6].copy_from_slice(&[6, 4, 10, 0, 2, 3]); o += 6;
    rep_pkt[o..o + 6].copy_from_slice(&[42, 4, 10, 0, 2, 4]); o += 6;
    rep_pkt[o..o + 6].copy_from_slice(&[54, 4, 10, 0, 2, 2]); o += 6;
    rep_pkt[o] = 255;
    let parsed = ipconfig::parse_bootp_dhcp_reply(&rep_pkt, xid, &mac).unwrap();
    assert_eq!(parsed.msg_type, ipconfig::DHCPOFFER);
    assert_eq!(parsed.yiaddr, 0x0a00_020f);
    assert_eq!(parsed.subnet_mask, 0xffff_ff00);
    assert_eq!(parsed.router, 0x0a00_0202);
    assert_eq!(parsed.dns0, 0x0a00_0203);
    assert_eq!(parsed.ntp0, 0x0a00_0204);
    assert_eq!(ipconfig::parse_bootp_dhcp_reply(&rep_pkt, xid ^ 1, &mac), None);

    let pnp = ipconfig::format_proc_net_pnp(b"dhcp", b"example.org", 0x0a00_0203, 0, 0x0a00_0202);
    let pnp_s = core::str::from_utf8(&pnp).unwrap();
    assert!(pnp_s.contains("#PROTO: dhcp\n"));
    assert!(pnp_s.contains("domain example.org\n"));
    assert!(pnp_s.contains("nameserver 10.0.2.3\n"));
    assert!(pnp_s.contains("bootserver 10.0.2.2\n"));
    assert_eq!(ipconfig::format_proc_net_ntp_servers(0x0a00_0204), b"10.0.2.4\n");
}

#[test]
fn test_track8d_ipv6_gso_mld_ethtool_and_sysctl() {
    // IPv6 address label selection, flowlabel manager, full hex formatting, frag exthdr.
    let a = ipv6::parse_ipv6_ascii(b"2001:db8::1").unwrap();
    assert_eq!(ipv6::parse_ipv6_ascii(b"invalid::g"), None);
    let full = ipv6::format_ipv6_full_hex(a);
    assert_eq!(&full, b"2001:0db8:0000:0000:0000:0000:0000:0001");
    let labels = [(0x2001_0db8u128 << 96, 32u8, 0u32, 7u32), (0u128, 0u8, 0u32, 1u32)];
    assert_eq!(iface::ipv6_addr_label_pick(&labels, a, 2), 7);

    let flm = ipv6::parse_flowlabel_mgr(&[0; 32]).unwrap();
    assert_eq!(flm.1, 0);

    // Bridge MLD snooping check: global source rejected, link-local query accepted.
    let mut query = [0u8; 24];
    query[0] = 130; // MLD Query
    assert_eq!(ip::mld_snoop_validate(a, 0xff02_0000_0000_0000_0000_0000_0000_0001u128, 1, true, &query), -1);
    let ll = 0xfe80_0000_0000_0000_0000_0000_0000_0001u128;
    assert_eq!(ip::mld_snoop_validate(ll, 0xff02_0000_0000_0000_0000_0000_0000_0001u128, 1, true, &query), 1);

    // Software GSO (TCP/IPv4 Ethernet frame & UDP/IPv4) + GRO coalesce.
    let mut eth_tcp = vec![0u8; 54 + 200];
    eth_tcp[12..14].copy_from_slice(&0x0800u16.to_be_bytes());
    eth_tcp[14] = 0x45;
    eth_tcp[14 + 2..14 + 4].copy_from_slice(&(40 + 200u16).to_be_bytes());
    eth_tcp[14 + 8] = 64;
    eth_tcp[14 + 9] = 6;
    eth_tcp[14 + 12..14 + 16].copy_from_slice(&[10, 0, 0, 1]);
    eth_tcp[14 + 16..14 + 20].copy_from_slice(&[10, 0, 0, 2]);
    eth_tcp[34 + 12] = 0x50; // data offset = 5 (20 bytes)
    eth_tcp[34 + 13] = 0x18; // PSH|ACK
    let segs = ip::gso_segment_tcp4(&eth_tcp, 100);
    assert_eq!(segs.len(), 2);
    assert_eq!(segs[0][34 + 13] & 0x09, 0);
    assert_eq!(segs[1][34 + 13] & 0x08, 0x08);
    let merged = ip::gro_merge_eth(&segs[0], &segs[1], 4096).unwrap();
    assert_eq!(merged.len(), eth_tcp.len());

    let mut udp_pkt = vec![0u8; 28 + 150];
    udp_pkt[0] = 0x45;
    udp_pkt[2..4].copy_from_slice(&(28 + 150u16).to_be_bytes());
    udp_pkt[8] = 64;
    udp_pkt[9] = 17;
    let usegs = ip::gso_segment_ipv4_udp(&udp_pkt, 100);
    assert_eq!(usegs.len(), 2);

    // Sysctl validation, port ranges, ping group range, IOAM6 wide parse, ethtool toggle, GENL IDs.
    assert!(iface::sysctl_net_bounds_check(false, b"ip_default_ttl", 256, 0, true).is_err());
    assert_eq!(iface::sysctl_net_bounds_check(false, b"tcp_max_tw_buckets", 1024, 0, true), Ok(1024));
    assert_eq!(iface::sysctl_net_bounds_check(false, b"icmp_echo_enable_probe", 1, 0, false), Ok(1));
    assert_eq!(iface::parse_reserved_ports_spec(b"1024-1030,8080"), Ok(alloc::vec![(1024, 1030), (8080, 8080)]));
    assert_eq!(iface::parse_ping_group_range(b"0\t2147483647"), Some((0, 2147483647)));
    assert_eq!(iface::parse_ioam6_wide(b" 1234\n"), Some(1234));
    assert_eq!(iface::parse_ioam6_wide(b"0x1234"), None);
    assert_eq!(iface::ethtool_feature_toggle(0b0101, 0b0010, true), 0b0111);
    assert_eq!(iface::validate_ifaddr4_scope(&[0, 0], 254), Err(-22));
    assert_eq!(netlink::GENL_ID_IOAM6, 19);
    assert_eq!(netlink::GENL_ID_SEG6, 20);
}

#[test]
fn test_xfrm_replay_window() {
    let mut rw = xfrm::ReplayWindow::new(64);
    assert!(!rw.check_and_update(0));
    assert_eq!(rw.top, 0);
    assert!(rw.check_and_update(1));
    assert_eq!(rw.top, 1);
    assert!(!rw.check_and_update(1));

    assert!(rw.check_and_update(10));
    assert_eq!(rw.top, 10);
    assert!(rw.check_and_update(5));
    assert!(!rw.check_and_update(5));

    assert!(rw.check_and_update(100));
    assert_eq!(rw.top, 100);
    // Stale: 36 + 64 <= 100
    assert!(!rw.check_and_update(36));
    // Boundary: 37 + 64 == 101 > 100 -> accepted once
    assert!(rw.check_and_update(37));
    assert!(!rw.check_and_update(37));
}

#[test]
fn test_xfrm_crypto_kats() {
    let s1 = xfrm::sha1_digest(b"abc");
    assert_eq!(
        s1,
        vec![
            0xa9, 0x99, 0x3e, 0x36, 0x47, 0x06, 0x81, 0x6a, 0xba, 0x3e,
            0x25, 0x71, 0x78, 0x50, 0xc2, 0x6c, 0x9c, 0xd0, 0xd8, 0x9d,
        ]
    );

    let s256 = xfrm::sha256_digest(b"abc");
    assert_eq!(
        s256,
        vec![
            0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
            0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
            0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
            0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad,
        ]
    );

    // RFC 4231 Test Case 1 HMAC-SHA256
    let hm256 = xfrm::hmac_sha256(&[0x0bu8; 20], b"Hi There");
    assert_eq!(
        hm256,
        vec![
            0xb0, 0x34, 0x4c, 0x61, 0xd8, 0xdb, 0x38, 0x53,
            0x5c, 0xa8, 0xaf, 0xce, 0xaf, 0x0b, 0xf1, 0x2b,
            0x88, 0x1d, 0xc2, 0x00, 0xc9, 0x83, 0x3d, 0xa7,
            0x26, 0xe9, 0x37, 0x6c, 0x2e, 0x32, 0xcf, 0xf7,
        ]
    );

    // RFC 2202 Test Case 1 HMAC-SHA1
    let hm1 = xfrm::hmac_sha1(&[0x0bu8; 20], b"Hi There");
    assert_eq!(
        hm1,
        vec![
            0xb6, 0x17, 0x31, 0x86, 0x55, 0x05, 0x72, 0x64, 0xe2, 0x8b,
            0xc0, 0xb6, 0xfb, 0x37, 0x8c, 0x8e, 0xf1, 0x46, 0xbe, 0x00,
        ]
    );

    // FIPS 197 Appendix B AES-128 KAT
    let key = [
        0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6,
        0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c,
    ];
    let pt = [
        0x32, 0x43, 0xf6, 0xa8, 0x88, 0x5a, 0x30, 0x8d,
        0x31, 0x31, 0x98, 0xa2, 0xe0, 0x37, 0x07, 0x34,
    ];
    let (rk, nr) = xfrm::aes_key_expand(&key).unwrap();
    let ct = xfrm::aes_encrypt_block(&rk, nr, &pt);
    assert_eq!(
        ct,
        vec![
            0x39, 0x25, 0x84, 0x1d, 0x02, 0xdc, 0x09, 0xfb,
            0xdc, 0x11, 0x85, 0x97, 0x19, 0x6a, 0x0b, 0x32,
        ]
    );
    let rt = xfrm::aes_decrypt_block(&rk, nr, &ct);
    assert_eq!(rt, pt);

    // AES-GCM roundtrip & AAD tamper detection
    let nonce = [0x01u8; 12];
    let (gct, gtag) = xfrm::aes_gcm_encrypt(&key, &nonce, b"aad", b"secret-gcm", 16).unwrap();
    let gpt = xfrm::aes_gcm_decrypt(&key, &nonce, b"aad", &gct, &gtag).unwrap();
    assert_eq!(gpt, b"secret-gcm");
    assert!(xfrm::aes_gcm_decrypt(&key, &nonce, b"bad", &gct, &gtag).is_none());
}

#[test]
fn test_xfrm_esp_ah_comp_transforms() {
    let s16 = [10, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];
    let d16 = [10, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0];

    // 1. Null cipher ESP
    let mut null_out = xfrm::XfrmState::new(
        xfrm::AF_INET, s16, d16, 0x1111, xfrm::IPPROTO_ESP, xfrm::XFRM_MODE_TRANSPORT, 1,
    );
    null_out.crypt = Some(xfrm::XfrmAlgoSpec::new(b"ecb(cipher_null)", &[], 0));
    let mut null_in = null_out.clone();
    let mut pkt = xfrm::xfrm_esp_encrypt(&mut null_out, xfrm::IPPROTO_UDP, b"hello").unwrap();
    assert_eq!(xfrm::xfrm_esp_decrypt(&mut null_in, &pkt).unwrap(), (xfrm::IPPROTO_UDP, b"hello".to_vec()));
    // Replay rejected
    assert_eq!(xfrm::xfrm_esp_decrypt(&mut null_in, &pkt), Err(-xfrm::EPROTO));
    // Corrupt padding byte in a fresh packet (seq 2)
    let mut bad_pad = xfrm::xfrm_esp_encrypt(&mut null_out, xfrm::IPPROTO_UDP, b"hello").unwrap();
    let last_payload = bad_pad.len() - 2;
    bad_pad[last_payload] = 200; // absurd pad_len
    assert_eq!(xfrm::xfrm_esp_decrypt(&mut null_in, &bad_pad), Err(-xfrm::EINVAL));
    let _ = &mut pkt;

    // 2. AES-CBC + HMAC-SHA256 ESP
    let mut cbc_out = xfrm::XfrmState::new(
        xfrm::AF_INET, s16, d16, 0x2222, xfrm::IPPROTO_ESP, xfrm::XFRM_MODE_TRANSPORT, 2,
    );
    cbc_out.crypt = Some(xfrm::XfrmAlgoSpec::new(b"cbc(aes)", &[0x42u8; 16], 0));
    cbc_out.auth = Some(xfrm::XfrmAlgoSpec::new(b"hmac(sha256)", &[0x24u8; 32], 128));
    let mut cbc_in = cbc_out.clone();
    let mut epkt = xfrm::xfrm_esp_encrypt(&mut cbc_out, xfrm::IPPROTO_TCP, b"aes-cbc-payload").unwrap();
    assert_eq!(xfrm::xfrm_esp_decrypt(&mut cbc_in, &epkt).unwrap(), (xfrm::IPPROTO_TCP, b"aes-cbc-payload".to_vec()));
    let mut bad_epkt = xfrm::xfrm_esp_encrypt(&mut cbc_out, xfrm::IPPROTO_TCP, b"second").unwrap();
    let tail = bad_epkt.len() - 1;
    bad_epkt[tail] ^= 0x01;
    assert_eq!(xfrm::xfrm_esp_decrypt(&mut cbc_in, &bad_epkt), Err(-xfrm::EBADMSG));
    let _ = &mut epkt;

    // 3. RFC4106 AES-GCM ESP (256-bit key + 4B salt = 36B)
    let mut gcm_out = xfrm::XfrmState::new(
        xfrm::AF_INET, s16, d16, 0x3333, xfrm::IPPROTO_ESP, xfrm::XFRM_MODE_TRANSPORT, 3,
    );
    gcm_out.aead = Some(xfrm::XfrmAlgoSpec::new(b"rfc4106(gcm(aes))", &[0x55u8; 36], 128));
    let mut gcm_in = gcm_out.clone();
    let gpkt = xfrm::xfrm_esp_encrypt(&mut gcm_out, xfrm::IPPROTO_UDP, b"aes-256-gcm").unwrap();
    assert_eq!(xfrm::xfrm_esp_decrypt(&mut gcm_in, &gpkt).unwrap(), (xfrm::IPPROTO_UDP, b"aes-256-gcm".to_vec()));

    // 4. AH HMAC-SHA1 IPv6 (8-byte alignment check)
    let v6s = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1];
    let v6d = [0xfd, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2];
    let mut ah_out = xfrm::XfrmState::new(
        xfrm::AF_INET6, v6s, v6d, 0x4444, xfrm::IPPROTO_AH, xfrm::XFRM_MODE_TRANSPORT, 4,
    );
    ah_out.auth = Some(xfrm::XfrmAlgoSpec::new(b"hmac(sha1)", &[0x11u8; 20], 96));
    let mut ah_in = ah_out.clone();
    let imm_hdr = vec![0x60u8; 40];
    let signed = xfrm::xfrm_ah_sign(&mut ah_out, &imm_hdr, xfrm::IPPROTO_UDP, b"ah-v6-test", xfrm::AF_INET6).unwrap();
    let ah_hdr_len = ((signed[1] as usize) + 2) * 4;
    assert_eq!(ah_hdr_len % 8, 0);
    assert_eq!(xfrm::xfrm_ah_verify(&mut ah_in, &imm_hdr, &signed, xfrm::AF_INET6).unwrap(), (xfrm::IPPROTO_UDP, b"ah-v6-test".to_vec()));
    let mut bad_imm = imm_hdr.clone();
    bad_imm[39] ^= 1;
    let signed2 = xfrm::xfrm_ah_sign(&mut ah_out, &imm_hdr, xfrm::IPPROTO_UDP, b"ah-v6-test", xfrm::AF_INET6).unwrap();
    assert_eq!(xfrm::xfrm_ah_verify(&mut ah_in, &bad_imm, &signed2, xfrm::AF_INET6), Err(-xfrm::EBADMSG));

    // 5. IPComp multi-block (>65535 bytes) roundtrip
    let mut comp_out = xfrm::XfrmState::new(
        xfrm::AF_INET, s16, d16, 0x5566, xfrm::IPPROTO_COMP, xfrm::XFRM_MODE_TRANSPORT, 5,
    );
    let mut comp_in = comp_out.clone();
    let big = vec![0x7au8; 70_000];
    let cpkt = xfrm::xfrm_comp_wrap(&mut comp_out, xfrm::IPPROTO_TCP, &big).unwrap();
    assert_eq!(xfrm::xfrm_comp_unwrap(&mut comp_in, &cpkt).unwrap(), (xfrm::IPPROTO_TCP, big));
}

#[test]
fn test_xfrm_netlink_and_engine_v4_v6() {
    let mut eng = xfrm::XfrmEngine::new();
    assert!(eng.is_empty());

    // Build XFRM_MSG_NEWSA payload (224B xfrm_usersa_info + XFRMA_ALG_CRYPT + XFRMA_ALG_AUTH_TRUNC)
    let mut sa_msg = vec![0u8; xfrm::XFRM_USERSA_INFO_LEN];
    // daddr @ 56 = 10.1.0.2
    sa_msg[56..60].copy_from_slice(&[10, 1, 0, 2]);
    // spi @ 72 (BE) = 0x11223344
    sa_msg[72..76].copy_from_slice(&0x1122_3344u32.to_be_bytes());
    // proto @ 76 = IPPROTO_ESP (50)
    sa_msg[76] = xfrm::IPPROTO_ESP;
    // saddr @ 80 = 10.1.0.1
    sa_msg[80..84].copy_from_slice(&[10, 1, 0, 1]);
    // unlimited lft @ 96..160
    sa_msg[96..128].fill(0xff);
    // reqid @ 208 = 42, family @ 212 = AF_INET, mode @ 214 = TUNNEL, replay_window @ 215 = 64
    sa_msg[208..212].copy_from_slice(&42u32.to_le_bytes());
    sa_msg[212..214].copy_from_slice(&xfrm::AF_INET.to_le_bytes());
    sa_msg[214] = xfrm::XFRM_MODE_TUNNEL;
    sa_msg[215] = 64;

    // XFRMA_ALG_CRYPT cbc(aes) 128-bit
    let mut crypt_attr = Vec::new();
    crypt_attr.extend_from_slice(&(4u16 + 68 + 16).to_le_bytes());
    crypt_attr.extend_from_slice(&xfrm::XFRMA_ALG_CRYPT.to_le_bytes());
    let mut cname = [0u8; 64];
    cname[..8].copy_from_slice(b"cbc(aes)");
    crypt_attr.extend_from_slice(&cname);
    crypt_attr.extend_from_slice(&128u32.to_le_bytes());
    crypt_attr.extend_from_slice(&[0x31u8; 16]);
    sa_msg.extend_from_slice(&crypt_attr);

    // XFRMA_ALG_AUTH_TRUNC hmac(sha256) 256-bit key, 128-bit trunc
    let mut auth_attr = Vec::new();
    auth_attr.extend_from_slice(&(4u16 + 72 + 32).to_le_bytes());
    auth_attr.extend_from_slice(&xfrm::XFRMA_ALG_AUTH_TRUNC.to_le_bytes());
    let mut aname = [0u8; 64];
    aname[..12].copy_from_slice(b"hmac(sha256)");
    auth_attr.extend_from_slice(&aname);
    auth_attr.extend_from_slice(&256u32.to_le_bytes());
    auth_attr.extend_from_slice(&128u32.to_le_bytes());
    auth_attr.extend_from_slice(&[0x41u8; 32]);
    sa_msg.extend_from_slice(&auth_attr);

    let (_, rc) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_NEWSA, 0, 1, 100, &sa_msg, [0x11u8; 16]);
    assert_eq!(rc, 0);
    assert!(!eng.is_empty());
    // Duplicate NEWSA without REPLACE -> -EEXIST
    let (_, rc_dup) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_NEWSA, 0, 2, 100, &sa_msg, [0x22u8; 16]);
    assert_eq!(rc_dup, -xfrm::EEXIST);
    // UPDSA succeeds
    let (_, rc_upd) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_UPDSA, 0, 3, 100, &sa_msg, [0x33u8; 16]);
    assert_eq!(rc_upd, 0);

    // GETSA dump
    let (dump, rc_g) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_GETSA, xfrm::NLM_F_DUMP, 4, 100, &[], [0u8; 16]);
    assert_eq!(rc_g, 0);
    assert_eq!(dump.len(), 2); // 1 SA + NLMSG_DONE

    // ALLOCSPI
    let mut spi_info = vec![0u8; xfrm::XFRM_USERSPI_INFO_LEN];
    spi_info[56..60].copy_from_slice(&[10, 1, 0, 9]);
    spi_info[76] = xfrm::IPPROTO_ESP;
    spi_info[212..214].copy_from_slice(&xfrm::AF_INET.to_le_bytes());
    spi_info[224..228].copy_from_slice(&0x5000u32.to_le_bytes());
    spi_info[228..232].copy_from_slice(&0x5100u32.to_le_bytes());
    let (alloc_rep, rc_aspi) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_ALLOCSPI, 0, 5, 100, &spi_info, [0x44u8; 16]);
    assert_eq!(rc_aspi, 0);
    assert_eq!(alloc_rep.len(), 1);

    // Build XFRM_MSG_NEWPOLICY OUT + IN with XFRMA_TMPL
    for dir in [xfrm::XFRM_POLICY_OUT, xfrm::XFRM_POLICY_IN] {
        let mut pol = vec![0u8; xfrm::XFRM_USERPOLICY_INFO_LEN];
        // selector: family = AF_INET @ 40, prefixlen_d=0, prefixlen_s=0
        pol[40..42].copy_from_slice(&xfrm::AF_INET.to_le_bytes());
        pol[56..120].fill(0xff);
        pol[152..156].copy_from_slice(&100u32.to_le_bytes()); // priority
        pol[160] = dir;
        pol[161] = xfrm::XFRM_POLICY_ALLOW;

        let mut tmpl_attr = Vec::new();
        tmpl_attr.extend_from_slice(&(4u16 + 64).to_le_bytes());
        tmpl_attr.extend_from_slice(&xfrm::XFRMA_TMPL.to_le_bytes());
        let mut tmpl = vec![0u8; 64];
        tmpl[0..4].copy_from_slice(&[10, 1, 0, 2]);
        tmpl[16..20].copy_from_slice(&0x1122_3344u32.to_be_bytes());
        tmpl[20] = xfrm::IPPROTO_ESP;
        tmpl[24..26].copy_from_slice(&xfrm::AF_INET.to_le_bytes());
        tmpl[28..32].copy_from_slice(&[10, 1, 0, 1]);
        tmpl[44..48].copy_from_slice(&42u32.to_le_bytes());
        tmpl[48] = xfrm::XFRM_MODE_TUNNEL;
        tmpl_attr.extend_from_slice(&tmpl);
        pol.extend_from_slice(&tmpl_attr);

        let (_, prc) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_NEWPOLICY, 0, 6, 100, &pol, [0u8; 16]);
        assert_eq!(prc, 0);
    }

    // Tunnel output & input roundtrip (inner 192.168.1.1 -> 192.168.1.2 over 10.1.0.1 -> 10.1.0.2)
    let inner_src = [192, 168, 1, 1];
    let inner_dst = [192, 168, 1, 2];
    let udp_data = [0x1f, 0x90, 0x00, 0x50, 0, 12, 0, 0, b'p', b'i', b'n', b'g'];
    let (oproto, osrc, odst, epkt) = eng.xfrm4_output_pkt(inner_src, inner_dst, xfrm::IPPROTO_UDP, &udp_data).unwrap().unwrap();
    assert_eq!(oproto, xfrm::IPPROTO_ESP);
    assert_eq!(osrc, [10, 1, 0, 1]);
    assert_eq!(odst, [10, 1, 0, 2]);

    let (iproto, isrc, idst, dec) = eng.xfrm4_input_pkt(osrc, odst, oproto, &epkt).unwrap().unwrap();
    assert_eq!(iproto, xfrm::IPPROTO_UDP);
    assert_eq!(isrc, inner_src);
    assert_eq!(idst, inner_dst);
    assert_eq!(dec, udp_data);

    // Replay triggers XfrmInStateSeqError
    assert_eq!(eng.xfrm4_input_pkt(osrc, odst, oproto, &epkt), Err(-xfrm::EPROTO));
    assert!(eng.stats.xfrm_in_state_seq_error >= 1);

    let proc_txt = eng.stats.format_proc_stat();
    assert!(proc_txt.contains("XfrmInStateSeqError     \t1\n"));
    assert!(proc_txt.contains("XfrmOutPolBlock"));

    // Flush everything
    let (_, f1) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_FLUSHSA, 0, 7, 100, &[0], [0u8; 16]);
    let (_, f2) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_FLUSHPOLICY, 0, 8, 100, &[], [0u8; 16]);
    assert_eq!(f1, 0);
    assert_eq!(f2, 0);
    assert!(eng.is_empty());

    // UAPI netlink enum alignment checks against <linux/xfrm.h>
    assert_eq!(xfrm::XFRM_MSG_POLEXPIRE, 27);
    assert_eq!(xfrm::XFRM_MSG_FLUSHSA, 28);
    assert_eq!(xfrm::XFRM_MSG_FLUSHPOLICY, 29);
    assert_eq!(xfrm::XFRM_MSG_NEWAE, 30);
    assert_eq!(xfrm::XFRM_MSG_GETAE, 31);
    assert_eq!(xfrm::XFRMA_POLICY_TYPE, 16);
    assert_eq!(xfrm::XFRMA_MIGRATE, 17);
    assert_eq!(xfrm::XFRMA_ALG_AEAD, 18);
    assert_eq!(xfrm::XFRMA_KMADDRESS, 19);
    assert_eq!(xfrm::XFRMA_ALG_AUTH_TRUNC, 20);
    assert_eq!(xfrm::XFRMA_MARK, 21);
    assert_eq!(xfrm::XFRMA_TFCPAD, 22);
    assert_eq!(xfrm::XFRMA_REPLAY_ESN_VAL, 23);
}


#[test]
fn fib_policy_routing_and_multi_table_selection() {
    use crate::iface::{
        default_fib_rules, fib_rule_matches, insert_fib_rule_sorted, select_best_route4_table,
        FibRule, Route, FR_ACT_TO_TBL, RT_TABLE_MAIN,
    };

    let routes = [
        Route { dst: 0, prefix: 0, gw: 0x0a00_0001, ifindex: 2, metric: 10, proto: 4, scope: 0, prefsrc: 0, mtu: 0, rtype: 1, table: RT_TABLE_MAIN },
        Route { dst: 0, prefix: 0, gw: 0x0a0a_0001, ifindex: 3, metric: 5, proto: 4, scope: 0, prefsrc: 0, mtu: 0, rtype: 1, table: 100 },
        Route { dst: 0x0a14_0000, prefix: 16, gw: 0, ifindex: 4, metric: 1, proto: 4, scope: 253, prefsrc: 0, mtu: 0, rtype: 1, table: 200 },
    ];
    assert_eq!(select_best_route4_table(&routes, 0x0808_0808, 0, RT_TABLE_MAIN).unwrap().ifindex, 2);
    assert_eq!(select_best_route4_table(&routes, 0x0808_0808, 0, 100).unwrap().ifindex, 3);
    assert_eq!(select_best_route4_table(&routes, 0x0a14_0102, 0, 200).unwrap().ifindex, 4);
    assert!(select_best_route4_table(&routes, 0x0808_0808, 0, 200).is_none());

    let mut rules = default_fib_rules();
    assert_eq!(rules.len(), 6);
    let r_mark = FibRule {
        family: 2,
        priority: 100,
        table: 100,
        action: FR_ACT_TO_TBL,
        fwmark: 0x10,
        fwmask: 0xff,
        dst_prefix: 0,
        src_prefix: 0,
        dst4: 0,
        src4: 0,
        dst6: 0,
        src6: 0,
        uid_start: 1000,
        uid_end: 2000,
        has_uid_range: true,
        invert: false,
        oif_idx: 0,
        suppress_prefixlen: -1,
        permanent: false,
    };
    insert_fib_rule_sorted(&mut rules, r_mark);
    assert_eq!(rules[2].priority, 100);
    assert!(fib_rule_matches(&r_mark, 2, 0x0808_0808, 0, 0x110, 1500, 0));
    assert!(!fib_rule_matches(&r_mark, 2, 0x0808_0808, 0, 0x110, 2500, 0));
    assert!(!fib_rule_matches(&r_mark, 2, 0x0808_0808, 0, 0x001, 1500, 0));
}

#[test]
fn m3_net_redirects_tcp_windows_and_xfrm_iv_esn_fwd() {
    use crate::{iface, tcp, xfrm};

    assert_eq!(iface::default_conf4_bytes(b"accept_redirects"), 0);
    assert_eq!(iface::default_conf6_bytes(b"accept_redirects"), 0);

    // RFC 5961 RST & ACK checks
    assert_eq!(tcp::tcp_rst_action(1000, 4096, 1000), tcp::RstAction::Reset);
    assert_eq!(tcp::tcp_rst_action(1000, 4096, 1500), tcp::RstAction::ChallengeAck);
    assert_eq!(tcp::tcp_rst_action(1000, 4096, 999), tcp::RstAction::Drop);
    assert_eq!(tcp::tcp_rst_action(1000, 4096, 5096), tcp::RstAction::Drop);
    assert!(!tcp::tcp_seg_acceptable(1000, 4096, 5096, 10));
    assert!(tcp::tcp_seg_acceptable(1000, 4096, 990, 20));
    assert_eq!(tcp::tcp_check_ack(2000, 3000, 4096, 3001), tcp::AckValidity::ChallengeAck);
    assert_eq!(tcp::tcp_check_ack(20000, 21000, 4096, 1000), tcp::AckValidity::ChallengeAck);
    assert_eq!(tcp::tcp_check_ack(2000, 3000, 4096, 2500), tcp::AckValidity::Valid);

    // XFRM IV salt uniqueness & rollover ERANGE & forward policy block
    let mut eng = xfrm::XfrmEngine::new();
    let mut pol = vec![0u8; xfrm::XFRM_USERPOLICY_INFO_LEN];
    pol[40..42].copy_from_slice(&xfrm::AF_INET.to_le_bytes());
    pol[56..120].fill(0xff);
    pol[160] = xfrm::XFRM_POLICY_FWD;
    pol[161] = xfrm::XFRM_POLICY_BLOCK;
    let (_, prc) = xfrm::handle_xfrm_netlink(&mut eng, xfrm::XFRM_MSG_NEWPOLICY, 0, 1, 10, &pol, [0u8; 16]);
    assert_eq!(prc, 0);
    assert_eq!(
        eng.xfrm4_forward_pkt([10, 0, 0, 1], [10, 0, 0, 2], xfrm::IPPROTO_UDP, &[0u8; 12]),
        Err(-xfrm::EPERM)
    );

    let mut sa1 = xfrm::XfrmState::new(xfrm::AF_INET, [0; 16], [0; 16], 0x1010, xfrm::IPPROTO_ESP, xfrm::XFRM_MODE_TRANSPORT, 1);
    sa1.iv_salt = [0x11u8; 16];
    let mut key36 = vec![0x42u8; 32];
    key36.extend_from_slice(&[1, 2, 3, 4]);
    sa1.aead = Some(xfrm::XfrmAlgoSpec::new(b"rfc4106(gcm(aes))", &key36, 128));
    let mut sa2 = sa1.clone();
    sa2.iv_salt = [0x22u8; 16];
    let e1 = xfrm::xfrm_esp_encrypt(&mut sa1, xfrm::IPPROTO_UDP, b"hello").unwrap();
    let e2 = xfrm::xfrm_esp_encrypt(&mut sa2, xfrm::IPPROTO_UDP, b"hello").unwrap();
    assert_ne!(&e1[8..16], &e2[8..16], "distinct salts must yield distinct explicit IVs");
    sa1.oseq = u32::MAX;
    assert_eq!(xfrm::xfrm_esp_encrypt(&mut sa1, xfrm::IPPROTO_UDP, b"hi"), Err(-xfrm::ERANGE));
    sa1.flags |= xfrm::XFRM_STATE_ESN;
    assert!(xfrm::xfrm_esp_encrypt(&mut sa1, xfrm::IPPROTO_UDP, b"hi").is_ok());
    assert_eq!(sa1.oseq_hi, 1);
}

#[test]
fn a62_xtables_validation_and_packet_filtering() {
    use crate::xtables::*;

    assert!(xt_match_supported(false, "udp"));
    assert!(xt_match_supported(false, "tcp"));
    assert!(xt_match_supported(false, "icmp"));
    assert!(!xt_match_supported(false, "icmp6"));
    assert!(xt_match_supported(true, "icmp6"));
    assert!(!xt_match_supported(false, "conntrack_unknown"));
    assert!(xt_target_supported(false, "REJECT"));
    assert!(xt_target_supported(false, "MARK"));
    assert!(!xt_target_supported(false, "TPROXY"));

    // Build an IPv4 filter table with INPUT (hook 1) matching UDP dport 5555 -> DROP, default -> ACCEPT
    // Entry 0 (offset 0): ipt_entry(112) + xt_udp match(48 = 32+16) + xt_std_target(40) = 200 (8B aligned!)
    // Entry 1 (offset 200): underflow ACCEPT rule = 112 + 40 = 152
    // Entry 2 (offset 352): ERROR rule = 112 + 64 = 176
    let mut entries = vec![0u8; 200 + 152 + 176];
    // Entry 0
    entries[80..82].copy_from_slice(&17u16.to_le_bytes()); // proto = UDP
    entries[88..90].copy_from_slice(&(112 + 48u16).to_le_bytes()); // target_offset = 160
    entries[90..92].copy_from_slice(&200u16.to_le_bytes()); // next_offset = 200
    // xt_udp match at 112..160
    entries[112..114].copy_from_slice(&48u16.to_le_bytes());
    entries[114..117].copy_from_slice(b"udp");
    entries[112 + 32..112 + 34].copy_from_slice(&0u16.to_le_bytes()); // spts[0]
    entries[112 + 34..112 + 36].copy_from_slice(&65535u16.to_le_bytes()); // spts[1]
    entries[112 + 36..112 + 38].copy_from_slice(&5555u16.to_le_bytes()); // dpts[0]
    entries[112 + 38..112 + 40].copy_from_slice(&5555u16.to_le_bytes()); // dpts[1]
    // xt_standard_target at 160..200: DROP (-1)
    entries[160..162].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[160 + 32..160 + 36].copy_from_slice(&(XT_VERDICT_DROP as u32).to_le_bytes());

    // Entry 1 (offset 200): underflow ACCEPT
    entries[200 + 88..200 + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[200 + 90..200 + 92].copy_from_slice(&152u16.to_le_bytes());
    entries[200 + 112..200 + 114].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[200 + 112 + 32..200 + 112 + 36].copy_from_slice(&(XT_VERDICT_ACCEPT as u32).to_le_bytes());

    // Entry 2 (offset 352): ERROR
    entries[352 + 88..352 + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[352 + 90..352 + 92].copy_from_slice(&176u16.to_le_bytes());
    entries[352 + 112..352 + 114].copy_from_slice(&(XT_ERR_TARGET_LEN as u16).to_le_bytes());
    entries[352 + 112 + 2..352 + 112 + 7].copy_from_slice(b"ERROR");

    let hook_entry = [200, 0, 200, 200, 200];
    let underflow = [200, 200, 200, 200, 200];
    let nontrivial = validate_xt_table(false, 0x0e, &hook_entry, &underflow, 3, &entries).expect("valid v4 table");
    assert!(nontrivial);

    let mut m_drop = XtPktMeta::empty_v4();
    m_drop.proto = 17;
    m_drop.sport = 12345;
    m_drop.dport = 5555;
    m_drop.pkt_len = 64;
    assert_eq!(eval_xt_table(false, 1, 0x0e, &hook_entry, &underflow, &mut entries, &mut m_drop, &NoBpfHook), XtVerdict::Drop);
    assert_eq!(u64::from_le_bytes(entries[96..104].try_into().unwrap()), 1);
    assert_eq!(u64::from_le_bytes(entries[104..112].try_into().unwrap()), 64);

    let mut m_ok = XtPktMeta::empty_v4();
    m_ok.proto = 17;
    m_ok.dport = 5556;
    m_ok.pkt_len = 100;
    assert_eq!(eval_xt_table(false, 1, 0x0e, &hook_entry, &underflow, &mut entries, &mut m_ok, &NoBpfHook), XtVerdict::Accept);
    assert_eq!(u64::from_le_bytes(entries[200 + 96..200 + 104].try_into().unwrap()), 1);

    // Unsupported target must fail validation with -ENOENT.
    entries[160 + 2..160 + 9].copy_from_slice(b"BADTARG");
    assert_eq!(validate_xt_table(false, 0x0e, &hook_entry, &underflow, 3, &entries), Err(vfs::errno::ENOENT));
}

#[test]
fn a62_xtables_android_netd_extensions() {
    use crate::xtables::*;

    // Revision checks required by Android netd iptables-restore
    assert!(xt_match_supported_rev(false, "connmark", 0));
    assert!(xt_match_supported_rev(false, "connmark", 1));
    assert!(xt_match_supported_rev(false, "state", 0));
    assert!(xt_match_supported_rev(false, "u32", 0));
    assert!(xt_match_supported_rev(false, "bpf", 1));
    assert!(!xt_match_supported_rev(false, "bpf", 0));
    assert!(xt_target_supported_rev(false, "CONNMARK", 1));
    assert!(xt_target_supported_rev(false, "CONNMARK", 2));
    assert!(!xt_target_supported_rev(false, "CONNMARK", 0));
    assert!(xt_target_supported_rev(false, "TCPMSS", 0));
    assert!(xt_target_supported_rev(false, "NFLOG", 0));

    // Entry 0 (0..2264): u32 TLS ClientHello check + connmark=0/0 -> CONNMARK SET(or 0x1000000) rev 1
    // hdr(112) + xt_u32(32 + 1984 = 2016) + xt_connmark_mt1(32 + 16 = 48) + CONNMARK_tg1(32 + 16 = 48) = 2224
    // Entry 1 (2224..2376): underflow ACCEPT (112 + 40 = 152)
    // Entry 2 (2376..2552): ERROR (112 + 64 = 176)
    let e0_sz = 112 + 2016 + 48 + 48;
    let mut entries = vec![0u8; e0_sz + 152 + 176];
    entries[80..82].copy_from_slice(&6u16.to_le_bytes()); // TCP
    entries[88..90].copy_from_slice(&((112 + 2016 + 48) as u16).to_le_bytes());
    entries[90..92].copy_from_slice(&(e0_sz as u16).to_le_bytes());

    // u32 match at 112..2128: check offset 40 & 0xffff_0000 == 0x1603_0000
    // Test 0: loc[0]={0, RIGHTSH(2)}, loc[1]={22, AND(0)}, loc[2]={0x3c, AT(3)},
    //         loc[3]={12, RIGHTSH(2)}, loc[4]={26, AND(0)}, loc[5]={0x3c, AT(3)},
    //         loc[6]={0, AND(0)}, loc[7]={0xffff0000, 0}; val[0]={0x16030000, 0x16030000}
    let m0 = 112usize;
    entries[m0..m0 + 2].copy_from_slice(&2016u16.to_le_bytes());
    entries[m0 + 2..m0 + 5].copy_from_slice(b"u32");
    let u0 = m0 + 32;
    let locs: [(u32, u32); 8] = [
        (0, 2), (22, 0), (0x3c, 3), (12, 2), (26, 0), (0x3c, 3), (0, 0), (0xffff_0000, 0),
    ];
    for (i, (num, op)) in locs.iter().enumerate() {
        entries[u0 + i * 8..u0 + i * 8 + 4].copy_from_slice(&num.to_le_bytes());
        entries[u0 + i * 8 + 4..u0 + i * 8 + 8].copy_from_slice(&op.to_le_bytes());
    }
    entries[u0 + 88..u0 + 92].copy_from_slice(&0x1603_0000u32.to_le_bytes());
    entries[u0 + 92..u0 + 96].copy_from_slice(&0x1603_0000u32.to_le_bytes());
    entries[u0 + 176] = 8; // nnums
    entries[u0 + 177] = 1; // nvals
    entries[u0 + 1980] = 1; // ntests

    // connmark match at 112+2016
    let m1 = 112 + 2016;
    entries[m1..m1 + 2].copy_from_slice(&48u16.to_le_bytes());
    entries[m1 + 2..m1 + 10].copy_from_slice(b"connmark");
    entries[m1 + 31] = 1; // rev 1
    entries[m1 + 32 + 4..m1 + 32 + 8].copy_from_slice(&0x0100_0000u32.to_le_bytes()); // mask

    // CONNMARK SET target (or 0x0100_0000) rev 1 at 112+2016+48
    let tp = 112 + 2016 + 48;
    entries[tp..tp + 2].copy_from_slice(&48u16.to_le_bytes());
    entries[tp + 2..tp + 10].copy_from_slice(b"CONNMARK");
    entries[tp + 31] = 1;
    entries[tp + 32..tp + 36].copy_from_slice(&0x0100_0000u32.to_le_bytes()); // ctmark
    entries[tp + 36..tp + 40].copy_from_slice(&0x0100_0000u32.to_le_bytes()); // ctmask (or-mark!)

    // Underflow ACCEPT
    entries[e0_sz + 88..e0_sz + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[e0_sz + 90..e0_sz + 92].copy_from_slice(&152u16.to_le_bytes());
    entries[e0_sz + 112..e0_sz + 114].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[e0_sz + 112 + 32..e0_sz + 112 + 36].copy_from_slice(&(XT_VERDICT_ACCEPT as u32).to_le_bytes());

    // ERROR
    let err_off = e0_sz + 152;
    entries[err_off + 88..err_off + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[err_off + 90..err_off + 92].copy_from_slice(&176u16.to_le_bytes());
    entries[err_off + 112..err_off + 114].copy_from_slice(&(XT_ERR_TARGET_LEN as u16).to_le_bytes());
    entries[err_off + 112 + 2..err_off + 112 + 7].copy_from_slice(b"ERROR");

    let hook_entry = [e0_sz as u32, 0, e0_sz as u32, e0_sz as u32, e0_sz as u32];
    let underflow = [e0_sz as u32, e0_sz as u32, e0_sz as u32, e0_sz as u32, e0_sz as u32];
    assert_eq!(validate_xt_table(false, 0x0e, &hook_entry, &underflow, 3, &entries), Ok(true));

    let mut meta = XtPktMeta::empty_v4();
    meta.proto = 6;
    meta.pkt_head[0] = 0x45; // IPv4 IHL=20
    meta.pkt_head[9] = 6;    // TCP
    meta.pkt_head[20 + 12] = 0x50; // TCP doff=20
    meta.pkt_head[40] = 0x16; // TLS handshake
    meta.pkt_head[41] = 0x03;
    meta.pkt_head_len = 48;
    assert_eq!(eval_xt_table(false, 1, 0x0e, &hook_entry, &underflow, &mut entries, &mut meta, &NoBpfHook), XtVerdict::Accept);
    assert_eq!(meta.ct_mark, 0x0100_0000);

    // Non-matching payload leaves ct_mark untouched.
    let mut meta2 = meta;
    meta2.ct_mark = 0;
    meta2.pkt_head[40] = 0x47; // 'G'ET
    assert_eq!(eval_xt_table(false, 1, 0x0e, &hook_entry, &underflow, &mut entries, &mut meta2, &NoBpfHook), XtVerdict::Accept);
    assert_eq!(meta2.ct_mark, 0);
}

/// One-rule IPv4 filter table on INPUT: `<match> -j <verdict>` then an
/// underflow rule with `underflow` verdict, then the ERROR terminator.
fn xt_one_rule_table(mname: &[u8], mrev: u8, mdata: &[u8], verdict: u32, underflow: u32) -> (Vec<u8>, [u32; 5], [u32; 5]) {
    use crate::xtables::*;
    let msz = (32 + mdata.len() + 7) / 8 * 8;
    let e0 = 112 + msz + 40;
    let mut entries = vec![0u8; e0 + 152 + 176];
    entries[88..90].copy_from_slice(&((112 + msz) as u16).to_le_bytes());
    entries[90..92].copy_from_slice(&(e0 as u16).to_le_bytes());
    entries[112..114].copy_from_slice(&(msz as u16).to_le_bytes());
    entries[114..114 + mname.len()].copy_from_slice(mname);
    entries[112 + 31] = mrev;
    entries[112 + 32..112 + 32 + mdata.len()].copy_from_slice(mdata);
    let tp = 112 + msz;
    entries[tp..tp + 2].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[tp + 32..tp + 36].copy_from_slice(&verdict.to_le_bytes());
    let u = e0;
    entries[u + 88..u + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[u + 90..u + 92].copy_from_slice(&152u16.to_le_bytes());
    entries[u + 112..u + 114].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[u + 112 + 32..u + 112 + 36].copy_from_slice(&underflow.to_le_bytes());
    let er = e0 + 152;
    entries[er + 88..er + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[er + 90..er + 92].copy_from_slice(&176u16.to_le_bytes());
    entries[er + 112..er + 114].copy_from_slice(&(XT_ERR_TARGET_LEN as u16).to_le_bytes());
    entries[er + 112 + 2..er + 112 + 7].copy_from_slice(b"ERROR");
    let ue = e0 as u32;
    (entries, [ue, 0, ue, ue, ue], [ue, ue, ue, ue, ue])
}

/// `-m limit --limit 1/s --limit-burst 2 -j ACCEPT` with a DROP policy must
/// admit two packets, then drop until a second has passed.
#[test]
fn a62_xtables_limit_is_a_token_bucket() {
    use crate::xtables::*;
    let mut rate = [0u8; 40];
    rate[0..4].copy_from_slice(&10_000u32.to_le_bytes()); // 1/s in 1/10000 s
    rate[4..8].copy_from_slice(&2u32.to_le_bytes());
    let (mut e, he, uf) = xt_one_rule_table(b"limit", 0, &rate, XT_VERDICT_ACCEPT as u32, XT_VERDICT_DROP as u32);
    validate_xt_table(false, 0x0e, &he, &uf, 3, &e).expect("limit rule validates");
    let mut verdicts = Vec::new();
    for t in [1_000_000_000u64, 1_000_000_001, 1_000_000_002, 2_000_000_100] {
        let mut m = XtPktMeta::empty_v4();
        m.proto = 17;
        m.now_ns = t;
        verdicts.push(eval_xt_table(false, 1, 0x0e, &he, &uf, &mut e, &mut m, &NoBpfHook));
    }
    assert_eq!(verdicts, vec![XtVerdict::Accept, XtVerdict::Accept, XtVerdict::Drop, XtVerdict::Accept]);
}

/// NF_QUEUE with no queue reader and NF_STOLEN must not deliver the packet.
#[test]
fn a62_xtables_queue_and_stolen_do_not_accept() {
    use crate::xtables::*;
    for v in [XT_VERDICT_QUEUE as u32, XT_VERDICT_STOLEN as u32] {
        let (mut e, he, uf) = xt_one_rule_table(b"comment", 0, &[0u8; 256], v, XT_VERDICT_ACCEPT as u32);
        validate_xt_table(false, 0x0e, &he, &uf, 3, &e).expect("validates");
        let mut m = XtPktMeta::empty_v4();
        assert_eq!(eval_xt_table(false, 1, 0x0e, &he, &uf, &mut e, &mut m, &NoBpfHook), XtVerdict::Drop, "verdict {v:#x}");
    }
}

/// Matches whose criteria the evaluator cannot honour are refused when the
/// table is loaded instead of matching on constants or ignoring criteria.
#[test]
fn a62_xtables_refuses_partly_implemented_matches() {
    use crate::xtables::*;
    let eopnotsupp = vfs::errno::EOPNOTSUPP;
    // conntrack --ctorigsrc (XT_CONNTRACK_ORIGSRC = 0x4)
    let mut ct = [0u8; 160];
    ct[146..148].copy_from_slice(&(0x0001u16 | 0x0004).to_le_bytes());
    let (e, he, uf) = xt_one_rule_table(b"conntrack", 3, &ct, XT_VERDICT_ACCEPT as u32, XT_VERDICT_DROP as u32);
    assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e), Err(eopnotsupp));
    // conntrack --ctstate only is fine
    ct[146..148].copy_from_slice(&0x0001u16.to_le_bytes());
    let (e, he, uf) = xt_one_rule_table(b"conntrack", 3, &ct, XT_VERDICT_ACCEPT as u32, XT_VERDICT_DROP as u32);
    assert!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e).is_ok());
    let (e, he, uf) = xt_one_rule_table(b"rpfilter", 0, &[0u8; 312], XT_VERDICT_DROP as u32, XT_VERDICT_ACCEPT as u32);
    assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e), Err(eopnotsupp), "rpfilter");
    // `policy` is evaluated (a7_xtables_policy_match_sec_path_and_bundle);
    // only the forms needing per-state data are refused there.
    assert!(!xt_match_supported_rev(false, "owner", 0));
    assert!(xt_match_supported_rev(false, "owner", 1));
    assert!(!xt_match_supported_rev(false, "multiport", 0));
}

/// One rule `-m policy <data> -j DROP` entered only from `hook`, then the
/// ACCEPT policies and the ERROR entry (Linux rejects `--dir in` reachable
/// from OUTPUT/POSTROUTING and `--dir out` from PREROUTING/INPUT).
fn xt_policy_table(hook: usize, flags: u16, plen: u16, elem0_match: u8) -> (Vec<u8>, [u32; 5], [u32; 5]) {
    use crate::xtables::*;
    let msz = 344usize; // 32-byte header + 308-byte xt_policy_info, 8-aligned
    let e0 = 112 + msz + 40;
    let mut entries = vec![0u8; e0 + 152 + 176];
    entries[88..90].copy_from_slice(&((112 + msz) as u16).to_le_bytes());
    entries[90..92].copy_from_slice(&(e0 as u16).to_le_bytes());
    entries[112..114].copy_from_slice(&(msz as u16).to_le_bytes());
    entries[114..120].copy_from_slice(b"policy");
    let d = 112 + 32;
    entries[d + 74] = elem0_match;
    entries[d + 304..d + 306].copy_from_slice(&flags.to_le_bytes());
    entries[d + 306..d + 308].copy_from_slice(&plen.to_le_bytes());
    let tp = 112 + msz;
    entries[tp..tp + 2].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[tp + 32..tp + 36].copy_from_slice(&(XT_VERDICT_DROP as u32).to_le_bytes());
    entries[e0 + 88..e0 + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[e0 + 90..e0 + 92].copy_from_slice(&152u16.to_le_bytes());
    entries[e0 + 112..e0 + 114].copy_from_slice(&(XT_STD_TARGET_LEN as u16).to_le_bytes());
    entries[e0 + 112 + 32..e0 + 112 + 36].copy_from_slice(&(XT_VERDICT_ACCEPT as u32).to_le_bytes());
    let er = e0 + 152;
    entries[er + 88..er + 90].copy_from_slice(&112u16.to_le_bytes());
    entries[er + 90..er + 92].copy_from_slice(&176u16.to_le_bytes());
    entries[er + 112..er + 114].copy_from_slice(&(XT_ERR_TARGET_LEN as u16).to_le_bytes());
    entries[er + 112 + 2..er + 112 + 7].copy_from_slice(b"ERROR");
    let e0 = e0 as u32;
    let mut he = [e0; 5];
    he[hook] = 0;
    (entries, he, [e0; 5])
}

#[test]
fn a7_xtables_policy_match_sec_path_and_bundle() {
    use crate::xtables::*;
    let verdict = |flags: u16, hook: usize, sec_path: bool, bundle: bool| {
        let (mut entries, he, uf) = xt_policy_table(hook, flags, if (flags & XT_POLICY_MATCH_NONE) != 0 { 0 } else { 1 }, 0);
        assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &entries), Ok(true), "flags {flags:#x} loads");
        let mut m = XtPktMeta::empty_v4();
        m.proto = 17;
        m.xfrm_sec_path = sec_path;
        m.xfrm_bundle = bundle;
        eval_xt_table(false, hook, 0x0e, &he, &uf, &mut entries, &mut m, &NoBpfHook)
    };
    // --pol ipsec --dir in: only a decapsulated packet (sec path) matches.
    assert_eq!(verdict(XT_POLICY_MATCH_IN, 1, false, false), XtVerdict::Accept);
    assert_eq!(verdict(XT_POLICY_MATCH_IN, 1, true, false), XtVerdict::Drop);
    assert_eq!(verdict(XT_POLICY_MATCH_IN, 1, false, true), XtVerdict::Accept);
    // --pol ipsec --dir out: only a packet an xfrm bundle will transform.
    assert_eq!(verdict(XT_POLICY_MATCH_OUT, 3, false, false), XtVerdict::Accept);
    assert_eq!(verdict(XT_POLICY_MATCH_OUT, 3, false, true), XtVerdict::Drop);
    assert_eq!(verdict(XT_POLICY_MATCH_OUT, 3, true, false), XtVerdict::Accept);
    // --pol none inverts.
    assert_eq!(verdict(XT_POLICY_MATCH_IN | XT_POLICY_MATCH_NONE, 1, false, false), XtVerdict::Drop);
    assert_eq!(verdict(XT_POLICY_MATCH_IN | XT_POLICY_MATCH_NONE, 1, true, false), XtVerdict::Accept);
    assert_eq!(verdict(XT_POLICY_MATCH_OUT | XT_POLICY_MATCH_NONE, 3, false, true), XtVerdict::Accept);

    // Linux policy_mt_check: a direction is required, at most 4 elements.
    let (e, he, uf) = xt_policy_table(1, 0, 1, 0);
    assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e), Err(vfs::errno::EINVAL));
    let (e, he, uf) = xt_policy_table(1, XT_POLICY_MATCH_IN, 5, 0);
    assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e), Err(vfs::errno::EINVAL));
    // Per-state criteria and --strict need the states themselves: refused.
    let (e, he, uf) = xt_policy_table(1, XT_POLICY_MATCH_IN, 1, 0x04 /* proto */);
    assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e), Err(vfs::errno::EOPNOTSUPP));
    let (e, he, uf) = xt_policy_table(1, XT_POLICY_MATCH_IN | XT_POLICY_MATCH_STRICT, 1, 0);
    assert_eq!(validate_xt_table(false, 0x0e, &he, &uf, 3, &e), Err(vfs::errno::EOPNOTSUPP));
    // rpfilter has no reverse-route lookup behind it: still refused.
    assert_eq!(xt_match_data_supported("rpfilter", 0, &[0u8; 8]), Err(vfs::errno::EOPNOTSUPP));
}

#[test]
fn unix_can_enqueue_holds_non_peers_to_max_dgram_qlen() {
    // unix_recvq_full(): with max_dgram_qlen 10 a non-peer sender may queue
    // an 11th message and no more; a peer (cap usize::MAX) only by bytes.
    let cost = unix::unix_msg_cost(1).unwrap();
    assert!(unix::unix_can_enqueue(cost * 10, cost, 212992, 10, 10, false, false));
    assert!(!unix::unix_can_enqueue(cost * 11, cost, 212992, 11, 10, false, false));
    assert!(unix::unix_can_enqueue(cost * 600, cost, 212992, 600, usize::MAX, false, false));
    assert!(!unix::unix_can_enqueue(212992, cost, 212992, 1, usize::MAX, false, false));
    assert!(unix::unix_can_enqueue(212992, cost, 212992, 100000, 10, false, true));
    assert_eq!(unix::UNIX_DEFAULT_MAX_DGRAM_QLEN, 10);
}

/// A connection with `len` bytes sent and none acknowledged, the peer's
/// window `wnd` and SACK on. Returns it and its segment size.
fn tcp_with_unacked(len: usize, wnd: u32, sack: bool) -> (tcp::TcpCore, usize) {
    let mut core = tcp::TcpCore::new(inet::any_for(sock::AF_INET), tcp::CongAlgo::Cubic);
    let now = 20_000_000_000u64;
    core.on_connect(inet::v4(0x0a00_0002), 51000, inet::v4(0x0a00_0001), 443, 1, 5000, 1460, 1500, false, sack, false, 777);
    core.on_syn_sent_step(
        8000, 5001, tcp::SYN | tcp::ACK, wnd, 1460, 1500, now, now,
        tcp::TcpPeerOpts { wscale: None, sackok: sack, ts: None, allow_ws: false, allow_sack: true, allow_ts: false },
    );
    let m = core.eff_mss();
    core.cong.cwnd = 1 << 20;
    assert_eq!(core.push_send_data(&vec![0x42u8; len], 1 << 20, false), len);
    while let Some((n, seq, _)) = core.next_output_chunk(false, false) {
        core.record_output_sent(seq, n, now);
    }
    assert_eq!(core.sent(), len);
    (core, m)
}

fn rexmits(core: &mut tcp::TcpCore) -> Vec<(usize, usize)> {
    let mut v = Vec::new();
    while let Some(x) = core.next_loss_rexmit() {
        v.push(x);
        assert!(v.len() < 1000, "endless retransmission: {:?}", &v[..4]);
    }
    v
}

#[test]
fn test_fast_recovery_resends_only_the_holes_once() {
    // One byte short of the peer's window: the kernel used to fill that byte
    // with one-byte retransmissions of everything outstanding, until the list
    // of segments was too large to allocate.
    let now = 21_000_000_000u64;
    let (mut core, m) = tcp_with_unacked(65534, 65535, true);
    let una = 5001u32;
    let at = |k: usize| una + (k * m) as u32;
    // segments 0 and 5 are missing; 1-4 and 6-7 arrived
    let blk = |s, e| tcp::SackBlk { start: s, end: e };
    let none = blk(0, 0);
    core.set_peer_sacks([blk(at(6), at(8)), blk(at(1), at(5)), none, none], 2);
    assert_eq!(core.on_dup_ack(m, now), tcp::DupAckAction::None);
    assert_eq!(core.on_dup_ack(m, now), tcp::DupAckAction::None);
    assert_eq!(core.on_dup_ack(m, now), tcp::DupAckAction::FastRetrans(0, m));
    let mut got = rexmits(&mut core);
    for _ in 0..60 {
        assert_eq!(core.on_dup_ack(m, now), tcp::DupAckAction::None);
        got.extend(rexmits(&mut core));
    }
    assert_eq!(got, vec![(5 * m, m)]);
}

#[test]
fn test_fast_recovery_without_sack_waits_for_partial_acks() {
    let now = 21_000_000_000u64;
    let (mut core, m) = tcp_with_unacked(65534, 65535, false);
    for _ in 0..2 { core.on_dup_ack(m, now); }
    assert_eq!(core.on_dup_ack(m, now), tcp::DupAckAction::FastRetrans(0, m));
    for _ in 0..40 {
        core.on_dup_ack(m, now);
        assert_eq!(rexmits(&mut core), vec![]);
    }
    let nxt = core.snd_nxt();
    let r = core.on_ack_accepted(5001 + 3 * m as u32, nxt, m, now + 1000, now + 1000, None, -1, 60);
    assert_eq!(r, Some((false, false, Some((0, m)))));
}

#[test]
fn test_timeout_resends_whole_segments() {
    let (mut core, m) = tcp_with_unacked(10 * 1460 + 7, 65535, true);
    assert_eq!(core.on_data_timeout(), tcp::DataTimeout::RetransData(m));
    core.cong.cwnd = (3 * m + 10) as u64;
    // room for two more whole segments, and ten bytes that stay unused
    assert_eq!(rexmits(&mut core), vec![(m, m), (2 * m, m)]);
    core.cong.cwnd = 1 << 20;
    let rest = rexmits(&mut core);
    assert_eq!(rest.len(), 8);
    assert_eq!(rest[7], (10 * m, 7));
}
