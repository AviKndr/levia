// SPDX-License-Identifier: Apache-2.0
//! Ethernet, ARP, IPv4 and ICMP: net/ethernet/eth.c, net/ipv4/arp.c,
//! ip_input.c, ip_output.c, icmp.c. Frames from the driver and packets
//! looped back to this host wait on one queue that the network thread
//! empties, so no protocol code runs in an interrupt and output never
//! recurses into input. The same thread ticks the protocol timers (TCP
//! retransmission and TIME_WAIT, ARP and neighbour retries) every 20 ms.
//!
//! Each queued packet carries its interface, and so its namespace: replies
//! (ICMP, resets) leave through the namespace the packet came into. A
//! loopback carries bare IP packets of either version.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use super::iface::{self, BrMcastStats, Iface, LinkKind, Neigh4, NetNs, Route};
use super::inet::{self, Addr};
use super::{max_i32, max_u64, max_usize, min_usize};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::vec::Vec;
use image_net::ipconfig;
use sync::hooks::{AtomicBoolCell, AtomicU16Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;

pub use image_net::ip::*;

verus! {

/// ARM64 64-byte `LDP` + `ADCS` hardware carry-chain Internet checksum for payloads >= 64B,
/// falling back to verified `image_net::ip::csum_add` for short headers.
#[verifier::truncate]
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn csum_add(init_sum: u32, data: &[u8]) -> (res: u32) {
    if data.len() >= 64 {
        crate::sched::arch_sched_op(crate::sched::ArchSchedOp::CsumPartial { init: init_sum, data }) as u32
    } else {
        image_net::ip::csum_add(init_sum, data)
    }
}

pub trait NetTunnelHook: Send + Sync {
    fn xmit_nh(&self, i: &Iface, et: u16, inner: &[u8], nh6: u128) -> bool;
}

exec static NET_TUNNEL_CLASS: LockClass = LockClass::new("net_tunnel_hook");
exec static NET_TUNNEL_HOOK: SpinLock<Option<&'static dyn NetTunnelHook>> =
    SpinLock::new(&NET_TUNNEL_CLASS, None);

pub fn set_net_tunnel_hook(h: &'static dyn NetTunnelHook) {
    *NET_TUNNEL_HOOK.lock_irqsave() = Some(h);
}

pub(super) fn dispatch_tunnel_xmit_nh(i: &Iface, et: u16, inner: &[u8], nh6: u128) -> bool {
    let h = *NET_TUNNEL_HOOK.lock_irqsave();
    match h {
        Some(f) => f.xmit_nh(i, et, inner, nh6),
        None => false,
    }
}

fn dispatch_tunnel_xmit(i: &Iface, et: u16, inner: &[u8]) -> bool {
    dispatch_tunnel_xmit_nh(i, et, inner, 0)
}

exec static RXQ_CLASS: LockClass = LockClass::new("net_rxq");
exec static RXQ: SpinLock<VecDeque<(Shared<Iface>, Vec<u8>)>> = SpinLock::new(&RXQ_CLASS, VecDeque::new());
exec static WAKE_CLASS: LockClass = LockClass::new("net_rx_wq");
exec static WAKE: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&WAKE_CLASS);

exec static RX_DRAINING: AtomicBoolCell = AtomicBoolCell::new(false);
exec static RXQ_NONEMPTY: AtomicBoolCell = AtomicBoolCell::new(false);
exec static TUNNEL4_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(true);
exec static SIT_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(true);
exec static BOOTP_LISTENING: AtomicBoolCell = AtomicBoolCell::new(false);
exec static BOOTP_CLASS: LockClass = LockClass::new("net_bootp_rx");
exec static BOOTP_RX: SpinLock<VecDeque<(u32, Vec<u8>)>> = SpinLock::new(&BOOTP_CLASS, VecDeque::new());
exec static IPCFG_TEXT_CLASS: LockClass = LockClass::new("net_ipcfg_text");
pub exec static PNP_TEXT: SpinLock<String> = SpinLock::new(&IPCFG_TEXT_CLASS, String::new());
pub exec static NTP_TEXT: SpinLock<String> = SpinLock::new(&IPCFG_TEXT_CLASS, String::new());

struct IcmpLim {
    credit: i32,
    stamp_ns: u64,
    rng: u64,
}
exec static ICMP_LIM_CLASS: LockClass = LockClass::new("icmp_ratelimit");
exec static ICMP_LIM: SpinLock<IcmpLim> = SpinLock::new(&ICMP_LIM_CLASS, IcmpLim {
    credit: 50,
    stamp_ns: 0,
    rng: 0x9e37_79b9_7f4a_7c15,
});

exec static IP_ID: AtomicU16Cell = AtomicU16Cell::new(1);

struct Frag4 {
    hdr: Vec<u8>,
    pieces: Vec<(usize, Vec<u8>)>,
    total: Option<usize>,
    has_first: bool,
    max_frag: u16,
    seq: u64,
    #[allow(dead_code)]
    src: u32,
    expires: u64,
}
exec static FRAG4_CLASS: LockClass = LockClass::new("ip4_frag");
exec static FRAG4: SpinLock<BTreeMap<(u32, u32, u32, u16, u8), Frag4>> = SpinLock::new(&FRAG4_CLASS, BTreeMap::new());
exec static FRAG4_SEQ: AtomicU64Cell = AtomicU64Cell::new(0);

// ---- Small VIR-safe byte and vector helpers ------------------------------------------------

pub(super) fn read_u16_be(b: &[u8], off: usize) -> u16
    requires
        off + 2 <= b@.len(),
{
    vfs::vops::u16_from_be([b[off], b[off + 1]])
}

pub(super) fn read_u32_be(b: &[u8], off: usize) -> u32
    requires
        off + 4 <= b@.len(),
{
    vfs::vops::u32_from_be([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

pub(super) fn read_u128_be(b: &[u8], off: usize) -> u128
    requires
        off + 16 <= b@.len(),
{
    vfs::vops::u128_from_be([
        b[off], b[off + 1], b[off + 2], b[off + 3],
        b[off + 4], b[off + 5], b[off + 6], b[off + 7],
        b[off + 8], b[off + 9], b[off + 10], b[off + 11],
        b[off + 12], b[off + 13], b[off + 14], b[off + 15],
    ])
}

pub(super) fn read_mac6(b: &[u8], off: usize) -> [u8; 6]
    requires
        off + 6 <= b@.len(),
{
    [b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5]]
}

fn mac_eq(a: [u8; 6], b: [u8; 6]) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3] && a[4] == b[4] && a[5] == b[5]
}

fn slice_eq_mac6(s: &[u8], b: [u8; 6]) -> bool {
    s.len() >= 6 && s[0] == b[0] && s[1] == b[1] && s[2] == b[2] && s[3] == b[3] && s[4] == b[4] && s[5] == b[5]
}

fn bytes_match_arp_hdr(p: &[u8]) -> bool {
    p.len() >= 6 && p[0] == 0 && p[1] == 1 && p[2] == 8 && p[3] == 0 && p[4] == 6 && p[5] == 4
}

pub(super) fn sort_frag_pieces(pieces: &mut Vec<(usize, Vec<u8>)>) {
    if pieces.len() <= 1 {
        return;
    }
    let _plen = pieces.len();
    let mut i = 1usize;
    while i < pieces.len()
        invariant
            1 <= i <= pieces@.len(),
            pieces@.len() == _plen,
        decreases pieces@.len() - i,
    {
        let mut j = i;
        while j > 0 && pieces[j - 1].0 > pieces[j].0
            invariant
                0 <= j <= i,
                i < pieces@.len(),
                pieces@.len() == _plen,
            decreases j,
        {
            let a = (pieces[j].0, vfs::vops::vec_from_slice(&pieces[j].1));
            let b = (pieces[j - 1].0, vfs::vops::vec_from_slice(&pieces[j - 1].1));
            vfs::vops::vec_set(pieces, j, b);
            vfs::vops::vec_set(pieces, j - 1, a);
            j -= 1;
        }
        i += 1;
    }
}

pub(super) fn frag_pieces_have_piece(pieces: &Vec<(usize, Vec<u8>)>, off: usize, len: usize) -> bool {
    let mut i = 0usize;
    while i < pieces.len()
        invariant
            0 <= i <= pieces@.len(),
        decreases pieces@.len() - i,
    {
        if pieces[i].0 == off && pieces[i].1.len() == len {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn frag_pieces_total_covered(pieces: &Vec<(usize, Vec<u8>)>) -> (bool, usize) {
    let mut cur = 0usize;
    let mut i = 0usize;
    while i < pieces.len()
        invariant
            0 <= i <= pieces@.len(),
        decreases pieces@.len() - i,
    {
        let o = pieces[i].0;
        let dlen = pieces[i].1.len();
        if o > cur || dlen > usize::MAX - o {
            return (false, cur);
        }
        if o + dlen > cur {
            cur = o + dlen;
        }
        i += 1;
    }
    (true, cur)
}

pub(super) fn frag_pieces_mem(pieces: &Vec<(usize, Vec<u8>)>) -> usize {
    let mut total = 0usize;
    let mut i = 0usize;
    while i < pieces.len()
        invariant
            0 <= i <= pieces@.len(),
        decreases pieces@.len() - i,
    {
        total = total.saturating_add(pieces[i].1.len().saturating_add(64));
        i += 1;
    }
    total.saturating_add(128)
}

fn log_line(msg: &str) {
    let mut kl = crate::console::KLine::new();
    kl.push_str(msg);
    kl.print_line();
}

fn bytes_to_string_or_empty(v: Vec<u8>) -> String {
    match vfs::vops::bytes_to_utf8_string(v) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

// ---- RX queue & dispatch thread -----------------------------------------------------------

/// A packet for the network thread: an ethernet frame from a device, or an
/// IP packet a loopback sent itself.
pub fn rx_enqueue(i: Shared<Iface>, frame: Vec<u8>) {
    let mut q = RXQ.lock_irqsave();
    if q.len() > 8192 {
        i.stats.rx_dropped.fetch_add(1);
        return;
    }
    q.push_back((i, frame));
    RXQ_NONEMPTY.store(true);
    vfs::vops::drop_val(q);
    WAKE.wake_all();
}

/// From the driver's interrupt: deliver a frame to the device's current namespace.
pub fn rx_from_device(ifindex: u32, frame: Vec<u8>) {
    let iface_opt = match iface::iface_by_global_index(ifindex) {
        Some(x) => Some(x),
        None => iface::init_ns().by_index(ifindex),
    };
    if let Some(i) = iface_opt {
        rx_enqueue(i, frame);
    }
}

pub fn set_tunnel_handler_active(proto: u8, on: bool) {
    match proto {
        4 => TUNNEL4_ACTIVE.store(on),
        41 => SIT_ACTIVE.store(on),
        _ => {}
    }
}

pub fn sit_active() -> bool {
    TUNNEL4_ACTIVE.load() && SIT_ACTIVE.load()
}

pub fn tunnel4_active() -> bool {
    TUNNEL4_ACTIVE.load()
}

fn deliver_rx_frame(i: &Shared<Iface>, f: &[u8]) {
    if i.is_loopback() {
        if super::packet::wants_lo_pkt(f) && f.len() <= usize::MAX - 14 {
            super::packet::tap(i, &loop_frame(f), super::packet::PACKET_HOST);
        }
        ip_rcv(i, f);
    } else {
        eth_rcv(i, f);
    }
}

/// Empty the shared RX queue now; safe to call outside socket/device locks.
#[verifier::exec_allows_no_decreases_clause]
pub fn drain_rx_now() -> bool {
    if !RXQ_NONEMPTY.load_relaxed() {
        return true;
    }
    if RX_DRAINING.compare_exchange(false, true).is_err() {
        return false;
    }
    loop {
        let mut batch: Vec<(Shared<Iface>, Vec<u8>)> = Vec::new();
        {
            let mut q = RXQ.lock_irqsave();
            if q.len() == 0 {
                RXQ_NONEMPTY.store(false);
                RX_DRAINING.store(false);
                break;
            }
            while !vfs::vops::vecdeque_is_empty(q.borrow()) {
                if let Some(item) = q.pop_front() {
                    batch.push(item);
                }
            }
        }
        if batch.len() == 1 {
            if let Some((i, f)) = batch.pop() {
                i.stats.rx_packets.fetch_add(1);
                i.stats.rx_bytes.fetch_add(f.len() as u64);
                if i.up() {
                    deliver_rx_frame(&i, &f);
                }
            }
            continue;
        }
        let mut rev_batch: Vec<(Shared<Iface>, Vec<u8>)> = Vec::new();
        while !batch.is_empty() {
            if let Some(item) = batch.pop() {
                rev_batch.push(item);
            }
        }
        let mut coalesced: Vec<(Shared<Iface>, Vec<u8>)> = Vec::new();
        let mut cur: Option<(Shared<Iface>, Vec<u8>)> = None;
        while !rev_batch.is_empty() {
            let Some((i, f)) = rev_batch.pop() else { break; };
            i.stats.rx_packets.fetch_add(1);
            i.stats.rx_bytes.fetch_add(f.len() as u64);
            if !i.up() {
                continue;
            }
            let gro_on = (i.offload_flags.load() & (iface::FEAT_GRO | iface::FEAT_RX_GRO_LIST)) != 0;
            let gro_ok = gro_on && f.len() >= 34 && f[12] == 0x08 && f[13] == 0x00;
            let mut absorbed = false;
            if !i.is_loopback() && gro_ok {
                if let Some((prev_i, prev_f)) = cur.take() {
                    if prev_i.index == i.index {
                        if let Some(merged) = gro_merge_eth(&prev_f, &f, 65535) {
                            cur = Some((prev_i, merged));
                            absorbed = true;
                        } else {
                            coalesced.push((prev_i, prev_f));
                        }
                    } else {
                        coalesced.push((prev_i, prev_f));
                    }
                }
            }
            if !absorbed {
                if let Some(prev) = cur.take() {
                    coalesced.push(prev);
                }
                cur = Some((i, f));
            }
        }
        if let Some(last) = cur.take() {
            coalesced.push(last);
        }
        let mut rev_coalesced: Vec<(Shared<Iface>, Vec<u8>)> = Vec::new();
        while !coalesced.is_empty() {
            if let Some(item) = coalesced.pop() {
                rev_coalesced.push(item);
            }
        }
        while !rev_coalesced.is_empty() {
            if let Some((i, f)) = rev_coalesced.pop() {
                deliver_rx_frame(&i, &f);
            }
        }
    }
    true
}

#[verifier::exec_allows_no_decreases_clause]
fn net_tick_loop() {
    loop {
        crate::time::msleep(20);
        let now = crate::time::now_ns();
        super::tcp::tick(now);
        arp_tick(now);
        super::ipv6::nd_tick(now);
        frag_gc(now);
        super::ipv6::frag6_gc(now);
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn net_rx_loop() {
    loop {
        if !drain_rx_now() {
            crate::sched::schedule();
            continue;
        }
        WAKE.wait_until(|| RXQ.lock_irqsave().borrow().len() != 0);
    }
}

pub fn start() {
    let _ = crate::sched::spawn("net_tick", 0, || net_tick_loop());
    let _ = crate::sched::spawn("net_rx", 0, || net_rx_loop());
}

/// An IP packet of either version.
fn ip_rcv(i: &Shared<Iface>, p: &[u8]) {
    if p.is_empty() {
        return;
    }
    let ver = p[0] >> 4;
    if ver == 4 {
        ipv4_rcv(i, p);
    } else if ver == 6 {
        super::ipv6::rcv(i, p);
    }
}

/// The ethernet header a loopback's packet carries for packet sockets
/// (loopback_xmit() keeps one, zero-addressed) is verified in `loop_frame`.
/// A loopback sends to itself; deliver synchronously when in non-atomic context
/// and bounded recursion depth to avoid RXQ locking and cross-CPU SGI IPIs.
fn try_deliver_loop_udp_v4(net_opt: Option<&NetNs>, i: &Shared<Iface>, p: &[u8]) -> bool {
    if p.len() < 28
        || p[0] != 0x45
        || p[9] != PROTO_UDP
        || (p[6] & 0x3f) != 0
        || p[7] != 0
        || super::packet::PKT_LO_IPV4.load_relaxed()
        || super::raw::RAW4_UDP_ACTIVE.load_relaxed() != 0
        || super::xfrm::XFRM_ACTIVE.load_relaxed()
        || super::xtables::XTABLES_ACTIVE.load_relaxed()
        || crate::sched::in_atomic_uaccess()
        || !i.up()
    {
        return false;
    }
    let tot = vfs::vops::u16_from_be([p[2], p[3]]) as usize;
    if tot < 28 || tot > p.len() {
        return false;
    }
    let src = vfs::vops::u32_from_be([p[12], p[13], p[14], p[15]]);
    let dst = vfs::vops::u32_from_be([p[16], p[17], p[18], p[19]]);
    let ok = match net_opt {
        Some(rx_net) => {
            if super::udp::rcv_meta(rx_net, inet::v4(src), inet::v4(dst), &p[20..tot], i.index, PROTO_UDP, p[8], p[1], 0, &[]) {
                rx_net.snmp.ip_in_receives.fetch_add(1);
                rx_net.snmp.ip_in_delivers.fetch_add(1);
                true
            } else {
                false
            }
        }
        None => {
            let Some(rx_net) = i.net() else { return false; };
            if super::udp::rcv_meta(&rx_net, inet::v4(src), inet::v4(dst), &p[20..tot], i.index, PROTO_UDP, p[8], p[1], 0, &[]) {
                rx_net.snmp.ip_in_receives.fetch_add(1);
                rx_net.snmp.ip_in_delivers.fetch_add(1);
                true
            } else {
                false
            }
        }
    };
    if ok {
        i.stats.rx_packets.fetch_add(1);
        i.stats.rx_bytes.fetch_add(p.len() as u64);
        true
    } else {
        false
    }
}

fn try_deliver_loop_udp_v6(net_opt: Option<&NetNs>, i: &Shared<Iface>, p: &[u8]) -> bool {
    if p.len() < 48
        || (p[0] >> 4) != 6
        || p[6] != PROTO_UDP
        || super::packet::PKT_LO_IPV6.load_relaxed()
        || super::raw::RAW6_UDP_ACTIVE.load_relaxed() != 0
        || super::xfrm::XFRM_ACTIVE.load_relaxed()
        || super::xtables::XTABLES_ACTIVE.load_relaxed()
        || crate::sched::in_atomic_uaccess()
        || !i.up()
    {
        return false;
    }
    let plen = vfs::vops::u16_from_be([p[4], p[5]]) as usize;
    if plen < 8 || 40usize.saturating_add(plen) > p.len() {
        return false;
    }
    let tot = 40 + plen;
    let tclass = ((p[0] & 0x0f) << 4) | (p[1] >> 4);
    let hop = p[7];
    let src = vfs::vops::u128_from_be([
        p[8], p[9], p[10], p[11], p[12], p[13], p[14], p[15],
        p[16], p[17], p[18], p[19], p[20], p[21], p[22], p[23],
    ]);
    let dst = vfs::vops::u128_from_be([
        p[24], p[25], p[26], p[27], p[28], p[29], p[30], p[31],
        p[32], p[33], p[34], p[35], p[36], p[37], p[38], p[39],
    ]);
    let ok = match net_opt {
        Some(rx_net) => {
            if super::udp::rcv_meta(rx_net, src, dst, &p[40..tot], i.index, PROTO_UDP, hop, tclass, 0, &[]) {
                rx_net.snmp.ip6_in_receives.fetch_add(1);
                rx_net.snmp.ip6_in_delivers.fetch_add(1);
                true
            } else {
                false
            }
        }
        None => {
            let Some(rx_net) = i.net() else { return false; };
            if super::udp::rcv_meta(&rx_net, src, dst, &p[40..tot], i.index, PROTO_UDP, hop, tclass, 0, &[]) {
                rx_net.snmp.ip6_in_receives.fetch_add(1);
                rx_net.snmp.ip6_in_delivers.fetch_add(1);
                true
            } else {
                false
            }
        }
    };
    if ok {
        i.stats.rx_packets.fetch_add(1);
        i.stats.rx_bytes.fetch_add(p.len() as u64);
        true
    } else {
        false
    }
}

pub fn loop_xmit_slice_net(net: &NetNs, i: &Shared<Iface>, p: &[u8]) {
    i.stats.tx_packets.fetch_add(1);
    i.stats.tx_bytes.fetch_add(p.len() as u64);
    if super::packet::wants_lo_pkt(p) && p.len() <= usize::MAX - 14 {
        super::packet::tap(i, &loop_frame(p), super::packet::PACKET_OUTGOING);
    }
    if try_deliver_loop_udp_v4(Some(net), i, p) || try_deliver_loop_udp_v6(Some(net), i, p) {
        return;
    }
    rx_enqueue(i.clone(), vfs::vops::vec_from_slice(p));
}

pub fn loop_xmit_net(net: &NetNs, i: &Shared<Iface>, p: Vec<u8>) {
    i.stats.tx_packets.fetch_add(1);
    i.stats.tx_bytes.fetch_add(p.len() as u64);
    if super::packet::wants_lo_pkt(&p) && p.len() <= usize::MAX - 14 {
        super::packet::tap(i, &loop_frame(&p), super::packet::PACKET_OUTGOING);
    }
    if try_deliver_loop_udp_v4(Some(net), i, &p) || try_deliver_loop_udp_v6(Some(net), i, &p) {
        return;
    }
    rx_enqueue(i.clone(), p);
}

// ---- ethernet and ARP ---------------------------------------------------------------------

pub fn active_children(i: &Iface) -> Vec<Shared<Iface>> {
    let mut g = i.children.lock_irqsave();
    let mut out: Vec<Shared<Iface>> = Vec::new();
    let glen = {
        let gref = g.borrow();
        if gref.is_empty() {
            return Vec::new();
        }
        let mut k = 0usize;
        while k < gref.len()
            invariant
                0 <= k <= gref@.len(),
            decreases gref@.len() - k,
        {
            if let Some(s) = gref[k].upgrade() {
                out.push(s);
            }
            k += 1;
        }
        gref.len()
    };
    if out.len() != glen {
        let mut nw: Vec<WeakShared<Iface>> = Vec::new();
        let mut j = 0usize;
        while j < out.len()
            invariant
                0 <= j <= out@.len(),
            decreases out@.len() - j,
        {
            nw.push(Shared::downgrade(&out[j]));
            j += 1;
        }
        *g.borrow_mut() = nw;
    }
    out
}

fn is_active_bridge_port(port: &Iface, br_idx: u32) -> bool {
    if !port.up() {
        return false;
    }
    match port.master() {
        Some(m) => m.index == br_idx,
        None => false,
    }
}

fn br_mcast_inc_v6(br: &Iface, kind: i8, ty: u8) {
    if let Some(net) = br.net() {
        let mut st = net.br_mcast_stats.lock_irqsave();
        if !st.contains_key(&br.index) {
            st.insert(br.index, BrMcastStats::default());
        }
        if let Some(e) = st.get_mut(&br.index) {
            match kind {
                1 => e.mld_query_rx = e.mld_query_rx.wrapping_add(1),
                2 | 3 => {
                    if ty == 143 {
                        e.mld_v2_rx = e.mld_v2_rx.wrapping_add(1);
                    } else {
                        e.mld_v1_rx = e.mld_v1_rx.wrapping_add(1);
                    }
                }
                _ => e.mld_v1_rx = e.mld_v1_rx.wrapping_add(1),
            }
        }
    }
}

fn br_mcast_inc_v4(br: &Iface, igmp_type: u8) {
    if let Some(net) = br.net() {
        let mut st = net.br_mcast_stats.lock_irqsave();
        if !st.contains_key(&br.index) {
            st.insert(br.index, BrMcastStats::default());
        }
        if let Some(e) = st.get_mut(&br.index) {
            match igmp_type {
                0x11 => e.igmp_query_rx = e.igmp_query_rx.wrapping_add(1),
                0x12 => e.igmp_v1_rx = e.igmp_v1_rx.wrapping_add(1),
                0x16 | 0x17 => e.igmp_v2_rx = e.igmp_v2_rx.wrapping_add(1),
                0x22 => e.igmp_v3_rx = e.igmp_v3_rx.wrapping_add(1),
                _ => {}
            }
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn eth_rcv(i: &Shared<Iface>, f: &[u8]) {
    if f.len() < 14 {
        return;
    }
    let dst = &f[0..6];
    let my_mac = i.mac();
    let is_bcast = slice_eq_mac6(dst, [0xff; 6]);
    let is_mcast = !is_bcast && ((dst[0] & 1) != 0);
    let kind = if slice_eq_mac6(dst, my_mac) {
        super::packet::PACKET_HOST
    } else if is_bcast {
        super::packet::PACKET_BROADCAST
    } else if is_mcast {
        super::packet::PACKET_MULTICAST
    } else {
        super::packet::PACKET_OTHERHOST
    };
    super::packet::tap(i, f, kind);

    if let Some(br) = i.master() {
        if br.up() {
            let now = crate::time::now_ns();
            let smac = read_mac6(f, 6);
            iface::fdb_learn(&mut br.fdb.lock_irqsave(), smac, i.index, now, false, false);
            if br.br_mcast_snoop.load() != 0 && is_mcast {
                let et = match parse_eth_type(f) {
                    Some(v) => v,
                    None => 0,
                };
                if et == 0x86dd && f.len() >= 62 && (f[14] >> 4) == 6 && f[20] == 0 && f[14 + 40] == 58 {
                    let icmp_off = 14 + 40 + ((f[14 + 41] as usize + 1) * 8);
                    let src6 = read_u128_be(f, 22);
                    let dst6 = read_u128_be(f, 38);
                    let mut has_ra = false;
                    let mut ho = 56usize;
                    let hend = min_usize(icmp_off, f.len());
                    while ho < hend.saturating_sub(1)
                        invariant
                            hend <= f@.len(),
                    {
                        let opt = f[ho];
                        if opt == 0 {
                            ho += 1;
                            continue;
                        }
                        let olen = f[ho + 1] as usize;
                        if opt == 5 && olen == 2 {
                            has_ra = true;
                        }
                        ho = ho.saturating_add(2 + olen);
                    }
                    let icmp_slice: &[u8] = if icmp_off <= f.len() { &f[icmp_off..] } else { &[] };
                    let mld_kind = mld_snoop_validate(src6, dst6, f[21], has_ra, icmp_slice);
                    if mld_kind > 0 {
                        let ty = if !icmp_slice.is_empty() { icmp_slice[0] } else { 0 };
                        br_mcast_inc_v6(&br, mld_kind, ty);
                        if mld_kind == 1 {
                            *br.br_mcast_q6.lock_irqsave() = (src6, i.index, now.saturating_add(255_000_000_000));
                        }
                    }
                } else if et == 0x0800 && f.len() >= 42 && (f[14] >> 4) == 4 && f[23] == PROTO_IGMP {
                    let ihl = ((f[14] & 15) as usize) * 4;
                    if 14 + ihl < f.len() {
                        br_mcast_inc_v4(&br, f[14 + ihl]);
                    }
                }
            }
            let dmac = read_mac6(f, 0);
            let brmac = br.mac();
            if is_bcast || is_mcast || mac_eq(dmac, brmac) {
                rx_enqueue(br.clone(), vfs::vops::vec_from_slice(f));
                if mac_eq(dmac, brmac) {
                    return;
                }
            }
            let ageing_ns = max_u64(br.bridge_cfg.lock_irqsave().1 as u64, 1) * 10_000_000;
            if !is_bcast && !is_mcast {
                let out_idx = iface::fdb_lookup(&br.fdb.lock_irqsave(), dmac, now, ageing_ns);
                if let Some(out_idx) = out_idx {
                    if out_idx != i.index {
                        let br_ports = active_children(&br);
                        let mut k = 0usize;
                        while k < br_ports.len()
                            invariant
                                0 <= k <= br_ports@.len(),
                        {
                            let port = &br_ports[k];
                            if port.index == out_idx && is_active_bridge_port(port, br.index) {
                                let _ = xmit_raw(port, f);
                                break;
                            }
                            k += 1;
                        }
                    }
                    return;
                }
                if br.promisc.load() > 0 {
                    rx_enqueue(br.clone(), vfs::vops::vec_from_slice(f));
                }
            }
            let br_ports = active_children(&br);
            let mut k = 0usize;
            while k < br_ports.len()
                invariant
                    0 <= k <= br_ports@.len(),
            {
                let port = &br_ports[k];
                if port.index != i.index && is_active_bridge_port(port, br.index) {
                    let _ = xmit_raw(port, f);
                }
                k += 1;
            }
            return;
        }
    }

    // Demux child macvlans (before rejecting OTHERHOST, since macvlans have distinct MACs)
    let children = active_children(i);
    let mut passthru_taken = false;
    let mut k = 0usize;
    while k < children.len()
        invariant
            0 <= k <= children@.len(),
            f@.len() >= 14,
            dst@.len() == 6,
    {
        let c = &children[k];
        if let LinkKind::Macvlan { mode, .. } = c.link_kind {
            if c.up() {
                let cmac = c.mac();
                let dst_eq = slice_eq_mac6(dst, cmac);
                if is_bcast || is_mcast || dst_eq || mode == 8 /* passthru */ {
                    if mode == 8 && dst_eq {
                        passthru_taken = true;
                    }
                    rx_enqueue(c.clone(), vfs::vops::vec_from_slice(f));
                    if !is_bcast && !is_mcast && dst_eq {
                        return;
                    }
                }
            }
        }
        k += 1;
    }
    if passthru_taken {
        return;
    }

    let promisc = i.promisc.load() > 0;
    if kind == super::packet::PACKET_OTHERHOST && !promisc {
        return;
    }

    let Some(et) = parse_eth_type(f) else { return; };
    if (et == 0x8100 || et == 0x88a8) && f.len() >= 18 {
        let vid = read_u16_be(f, 14) & 0x0fff;
        let inner_et = read_u16_be(f, 16);
        let is_vlan_self = match i.link_kind {
            LinkKind::Vlan { .. } => true,
            _ => false,
        };
        let is_ip_arp_v6 = inner_et == 0x0800 || inner_et == 0x0806 || inner_et == 0x86dd;
        if !is_vlan_self && is_ip_arp_v6 {
            let mut matched_vlan = false;
            let mut idx = 0usize;
            while idx < children.len()
                invariant
                    0 <= idx <= children@.len(),
                    f@.len() >= 18,
                    dst@.len() == 6,
            {
                let c = &children[idx];
                if let LinkKind::Vlan { proto, vid: cvid, .. } = c.link_kind {
                    if c.up() && proto == et && cvid == vid {
                        matched_vlan = true;
                        if c.master().is_none() && c.children.lock_irqsave().is_empty() {
                            c.stats.rx_packets.fetch_add(1);
                            c.stats.rx_bytes.fetch_add((f.len() - 4) as u64);
                            let c_kind = if slice_eq_mac6(dst, c.mac()) {
                                super::packet::PACKET_HOST
                            } else if is_bcast {
                                super::packet::PACKET_BROADCAST
                            } else if is_mcast {
                                super::packet::PACKET_MULTICAST
                            } else {
                                super::packet::PACKET_OTHERHOST
                            };
                            if super::packet::PKT_NONEMPTY.load() {
                                if let Some((_, _, untagged)) = strip_vlan_tag(f) {
                                    super::packet::tap(c, &untagged, c_kind);
                                }
                            }
                            if c_kind != super::packet::PACKET_OTHERHOST || c.promisc.load() > 0 {
                                match inner_et {
                                    0x0800 => ipv4_rcv(c, &f[18..]),
                                    0x0806 => arp_rcv(c, &f[18..]),
                                    0x86dd => super::ipv6::rcv(c, &f[18..]),
                                    _ => {}
                                }
                            }
                        } else if let Some((_, _, untagged)) = strip_vlan_tag(f) {
                            rx_enqueue(c.clone(), untagged);
                        }
                    }
                }
                idx += 1;
            }
            if matched_vlan || vid != 0 {
                return;
            }
            if kind != super::packet::PACKET_OTHERHOST {
                match inner_et {
                    0x0800 => ipv4_rcv(i, &f[18..]),
                    0x0806 => arp_rcv(i, &f[18..]),
                    0x86dd => super::ipv6::rcv(i, &f[18..]),
                    _ => {}
                }
            }
            return;
        }
        if let Some((et2, vid2, untagged)) = strip_vlan_tag(f) {
            let mut matched_vlan = false;
            let mut idx = 0usize;
            while idx < children.len()
                invariant
                    0 <= idx <= children@.len(),
                    f@.len() >= 18,
                    dst@.len() == 6,
            {
                let c = &children[idx];
                if let LinkKind::Vlan { proto, vid: cvid, .. } = c.link_kind {
                    if c.up() && proto == et2 && cvid == vid2 {
                        matched_vlan = true;
                        rx_enqueue(c.clone(), vfs::vops::vec_from_slice(&untagged));
                    }
                }
                idx += 1;
            }
            if matched_vlan || vid2 != 0 {
                return;
            }
            // 802.1p priority-tagged frame (vid == 0) strips tag onto parent
            if kind != super::packet::PACKET_OTHERHOST && untagged.len() >= 14 {
                let ut_et = match parse_eth_type(&untagged) {
                    Some(v) => v,
                    None => 0,
                };
                match ut_et {
                    0x0800 => ipv4_rcv(i, &untagged[14..]),
                    0x0806 => arp_rcv(i, &untagged[14..]),
                    0x86dd => super::ipv6::rcv(i, &untagged[14..]),
                    _ => {}
                }
            }
            return;
        }
    }

    if kind == super::packet::PACKET_OTHERHOST {
        return;
    }
    match et {
        0x0800 => ipv4_rcv(i, &f[14..]),
        0x0806 => arp_rcv(i, &f[14..]),
        0x86dd => super::ipv6::rcv(i, &f[14..]),
        _ => {}
    }
}

const MAX_XMIT_DEPTH: u8 = 8;

pub fn xmit_raw(i: &Iface, f: &[u8]) -> bool {
    xmit_raw_depth(i, f, 0)
}

#[verifier::exec_allows_no_decreases_clause]
fn xmit_raw_depth(i: &Iface, f: &[u8], depth: u8) -> bool {
    if depth >= MAX_XMIT_DEPTH {
        i.stats.tx_dropped.fetch_add(1);
        return false;
    }
    if i.is_loopback() {
        super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
        i.stats.tx_packets.fetch_add(1);
        i.stats.tx_bytes.fetch_add(f.len() as u64);
        if f.len() >= 14 {
            let et = read_u16_be(f, 12);
            if et == 0x0800 || et == 0x86dd {
                if let Some(net) = i.net() {
                    rx_enqueue(net.loopback(), vfs::vops::vec_from_slice(&f[14..]));
                }
            }
        }
        return true;
    }
    match i.link_kind {
        LinkKind::Virtio => {
            let Some(ref d) = i.dev else { return false; };
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            let tos = if f.len() >= 16 && f[12] == 0x08 && f[13] == 0x00 {
                f[15]
            } else if f.len() >= 16 && f[12] == 0x86 && f[13] == 0xdd {
                ((f[14] & 0x0f) << 4) | (f[15] >> 4)
            } else {
                0
            };
            let Some(pkt) = i.qdisc_st.lock_irqsave().enqueue_dequeue(f, tos, crate::time::now_ns()) else {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            };
            let mtu_now = i.mtu.load();
            let mtu_u = mtu_now as usize;
            let ok = if pkt.len() > mtu_u + 14 && pkt.len() >= 54 && (pkt[12] == 0x08 || pkt[12] == 0x86) {
                let is_v6 = pkt[12] == 0x86;
                let offl = i.offload_flags.load();
                let l3 = &pkt[14..];
                let ip_proto = if !is_v6 && l3.len() >= 20 { l3[9] } else { 0 };
                let sw_tso = !is_v6 && ip_proto == PROTO_TCP && (offl & (iface::FEAT_TSO | iface::FEAT_GSO)) != (iface::FEAT_TSO | iface::FEAT_GSO);
                let sw_udp = !is_v6 && ip_proto == PROTO_UDP && (offl & iface::FEAT_TX_UDP_SEG) == 0;
                if sw_tso {
                    let mss = max_usize(mtu_u.saturating_sub(40), 64);
                    let segs = gso_segment_ipv4_tcp(l3, mss);
                    let dmac = read_mac6(&pkt, 0);
                    let smac = read_mac6(&pkt, 6);
                    let mut all_ok = true;
                    let mut idx = 0usize;
                    while idx < segs.len()
                        invariant
                            0 <= idx <= segs@.len(),
                    {
                        if segs[idx].len() <= usize::MAX - 60 {
                            let ef = eth_frame_bytes(dmac, smac, ETH_P_IP, &segs[idx]);
                            if !d.send(&ef) {
                                all_ok = false;
                            }
                        } else {
                            all_ok = false;
                        }
                        idx += 1;
                    }
                    all_ok
                } else if sw_udp {
                    let gsz = max_usize(mtu_u.saturating_sub(28) & !7usize, 64);
                    let segs = gso_segment_ipv4_udp(l3, gsz);
                    let dmac = read_mac6(&pkt, 0);
                    let smac = read_mac6(&pkt, 6);
                    let mut all_ok = true;
                    let mut idx = 0usize;
                    while idx < segs.len()
                        invariant
                            0 <= idx <= segs@.len(),
                    {
                        if segs[idx].len() <= usize::MAX - 60 {
                            let ef = eth_frame_bytes(dmac, smac, ETH_P_IP, &segs[idx]);
                            if !d.send(&ef) {
                                all_ok = false;
                            }
                        } else {
                            all_ok = false;
                        }
                        idx += 1;
                    }
                    all_ok
                } else {
                    let sub = if is_v6 { 60usize } else { 40usize };
                    let mss = max_usize(mtu_u.saturating_sub(sub), 64) as u16;
                    d.send_gso(&pkt, mss, is_v6)
                }
            } else {
                d.send(&pkt)
            };
            if ok {
                i.stats.tx_packets.fetch_add(1);
                i.stats.tx_bytes.fetch_add(pkt.len() as u64);
            } else {
                i.stats.tx_dropped.fetch_add(1);
            }
            ok
        }
        LinkKind::Veth => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            let peer = match *i.peer.lock_irqsave() {
                Some(ref w) => w.upgrade(),
                None => None,
            };
            if let Some(p) = peer {
                if p.up() {
                    let offl = i.offload_flags.load();
                    let mtu_u = i.mtu.load() as usize;
                    if f.len() > mtu_u + 14 && f.len() >= 42 && f[12] == 0x08 && f[13] == 0x00 {
                        let l3 = &f[14..];
                        let segs = if l3[9] == PROTO_TCP && ((offl & iface::FEAT_TSO) == 0 || (offl & iface::FEAT_TX_GSO_LIST) == 0) {
                            Some(gso_segment_ipv4_tcp(l3, max_usize(mtu_u.saturating_sub(40), 64)))
                        } else if l3[9] == PROTO_UDP && (offl & iface::FEAT_TX_UDP_SEG) == 0 {
                            Some(gso_segment_ipv4_udp(l3, max_usize(mtu_u.saturating_sub(28) & !7usize, 64)))
                        } else {
                            None
                        };
                        if let Some(segs) = segs {
                            let dmac = read_mac6(f, 0);
                            let smac = read_mac6(f, 6);
                            let mut idx = 0usize;
                            while idx < segs.len()
                                invariant
                                    0 <= idx <= segs@.len(),
                            {
                                if segs[idx].len() <= usize::MAX - 60 {
                                    let ef = eth_frame_bytes(dmac, smac, ETH_P_IP, &segs[idx]);
                                    i.stats.tx_packets.fetch_add(1);
                                    i.stats.tx_bytes.fetch_add(ef.len() as u64);
                                    rx_enqueue(p.clone(), ef);
                                }
                                idx += 1;
                            }
                            return true;
                        }
                    }
                    i.stats.tx_packets.fetch_add(1);
                    i.stats.tx_bytes.fetch_add(f.len() as u64);
                    rx_enqueue(p, vfs::vops::vec_from_slice(f));
                    return true;
                }
            }
            i.stats.tx_dropped.fetch_add(1);
            false
        }
        LinkKind::Dummy => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            i.stats.tx_packets.fetch_add(1);
            i.stats.tx_bytes.fetch_add(f.len() as u64);
            true
        }
        LinkKind::Tun => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            i.stats.tx_packets.fetch_add(1);
            i.stats.tx_bytes.fetch_add(f.len() as u64);
            let tq = i.tun_q.lock_irqsave().clone();
            if let Some(tq) = tq {
                let et = match parse_eth_type(f) {
                    Some(v) => v,
                    None => 0,
                };
                tq.push_from_kernel(f, et);
            }
            true
        }
        LinkKind::Bridge { .. } => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            if f.len() < 14 {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
            let dst = read_mac6(f, 0);
            let now = crate::time::now_ns();
            let ageing_ns = max_u64(i.bridge_cfg.lock_irqsave().1 as u64, 1) * 10_000_000;
            i.stats.tx_packets.fetch_add(1);
            i.stats.tx_bytes.fetch_add(f.len() as u64);
            let br_ports = active_children(i);
            if (dst[0] & 1) == 0 {
                let pid = iface::fdb_lookup(&i.fdb.lock_irqsave(), dst, now, ageing_ns);
                if let Some(pid) = pid {
                    let mut k = 0usize;
                    while k < br_ports.len()
                        invariant
                            0 <= k <= br_ports@.len(),
                            depth < MAX_XMIT_DEPTH,
                        decreases br_ports@.len() - k,
                    {
                        let port = &br_ports[k];
                        if port.index == pid && is_active_bridge_port(port, i.index) {
                            return xmit_raw_depth(port, f, depth + 1);
                        }
                        k += 1;
                    }
                }
            }
            let mut any = false;
            let mut k = 0usize;
            while k < br_ports.len()
                invariant
                    0 <= k <= br_ports@.len(),
                    depth < MAX_XMIT_DEPTH,
                decreases br_ports@.len() - k,
            {
                let port = &br_ports[k];
                if is_active_bridge_port(port, i.index) && xmit_raw_depth(port, f, depth + 1) {
                    any = true;
                }
                k += 1;
            }
            any
        }
        LinkKind::Sit { .. } | LinkKind::Ipip { .. } | LinkKind::Gre { .. } => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            if f.len() < 15 {
                return false;
            }
            let et = match parse_eth_type(f) {
                Some(v) => v,
                None => 0,
            };
            dispatch_tunnel_xmit(i, et, &f[14..])
        }
        LinkKind::Vlan { proto, vid, .. } => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            let Some(tagged) = push_vlan_tag(f, proto, vid) else {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            };
            let parent_opt = match *i.parent.lock_irqsave() {
                Some(ref w) => w.upgrade(),
                None => None,
            };
            let Some(parent) = parent_opt else {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            };
            if !parent.up() {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
            i.stats.tx_packets.fetch_add(1);
            i.stats.tx_bytes.fetch_add(f.len() as u64);
            xmit_raw_depth(&parent, &tagged, depth + 1)
        }
        LinkKind::Macvlan { mode, .. } => {
            super::packet::tap_iface(i, f, super::packet::PACKET_OUTGOING);
            if f.len() < 14 {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
            let parent_opt = match *i.parent.lock_irqsave() {
                Some(ref w) => w.upgrade(),
                None => None,
            };
            let Some(parent) = parent_opt else {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            };
            if !parent.up() {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
            i.stats.tx_packets.fetch_add(1);
            i.stats.tx_bytes.fetch_add(f.len() as u64);
            let dst = &f[0..6];
            let mcast = (dst[0] & 1) != 0;
            if mode == 4 /* bridge */ {
                let sibs = active_children(&parent);
                let mut k = 0usize;
                while k < sibs.len() {
                    let sib = &sibs[k];
                    if sib.index != i.index && sib.up() {
                        let is_bridge_mv = match sib.link_kind {
                            LinkKind::Macvlan { mode: 4, .. } => true,
                            _ => false,
                        };
                        if is_bridge_mv && (mcast || slice_eq_mac6(dst, sib.mac())) {
                            rx_enqueue(sib.clone(), vfs::vops::vec_from_slice(f));
                            if !mcast {
                                return true;
                            }
                        }
                    }
                    k += 1;
                }
            }
            xmit_raw_depth(&parent, f, depth + 1)
        }
        LinkKind::Loopback => true,
    }
}

pub(crate) fn tunnel_xmit_nh(i: &Iface, et: u16, inner: &[u8], nh6: u128) -> bool {
    let Some(tdev_net) = i.net() else { return false; };
    if inner.is_empty() {
        return false;
    }
    let cfg = *i.tun_cfg.lock_irqsave();
    let unet = if cfg.underlay_net_id == tdev_net.id {
        tdev_net.clone()
    } else {
        let all_ns = iface::all_netns();
        let mut found: Option<Shared<NetNs>> = None;
        let mut ni: usize = 0;
        while ni < all_ns.len()
            invariant ni <= all_ns.len(),
            decreases all_ns.len() - ni,
        {
            if all_ns[ni].id == cfg.underlay_net_id {
                found = Some(all_ns[ni].clone());
                break;
            }
            ni += 1;
        }
        match found {
            Some(n) => n,
            None => {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
        }
    };
    let mut gre_stack = [0u8; 1600];
    let mut gre_buf: Vec<u8> = Vec::new();
    let mut use_stack = false;
    let mut stack_len = 0usize;
    let mut is_gre = false;
    let (outer_proto, dst): (u8, u32) = match i.link_kind {
        LinkKind::Sit { .. } => {
            let op = if et == ETH_P_IPV6 {
                PROTO_IPV6
            } else if et == ETH_P_IP {
                PROTO_IPIP
            } else {
                return false;
            };
            if cfg.proto != 0 && cfg.proto != op {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
            let is_isatap = (cfg.flags & 0x0001) != 0;
            let d = if cfg.remote != 0 {
                cfg.remote
            } else if et == ETH_P_IPV6 && inner.len() >= 40 {
                super::ipv6::sit_tunnel_dst(is_isatap, 0, nh6, read_u128_be(inner, 24))
            } else {
                0
            };
            (op, d)
        }
        LinkKind::Ipip { .. } => {
            if et != ETH_P_IP {
                return false;
            }
            (PROTO_IPIP, cfg.remote)
        }
        LinkKind::Gre { .. } => {
            is_gre = true;
            let hdr = build_gre_hdr(cfg.okey, cfg.flags, et);
            if hdr.len() > usize::MAX - inner.len() {
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
            let total = hdr.len() + inner.len();
            if total <= gre_stack.len() {
                vfs::vops::slice_copy(&mut gre_stack[..hdr.len()], &hdr);
                vfs::vops::slice_copy(&mut gre_stack[hdr.len()..total], inner);
                use_stack = true;
                stack_len = total;
            } else {
                vfs::vops::vec_extend_from_slice(&mut gre_buf, &hdr);
                vfs::vops::vec_extend_from_slice(&mut gre_buf, inner);
            }
            (PROTO_GRE, cfg.remote)
        }
        _ => return false,
    };
    if dst == 0 {
        i.stats.tx_dropped.fetch_add(1);
        return false;
    }
    let payload: &[u8] = if is_gre {
        if use_stack {
            &gre_stack[..stack_len]
        } else {
            gre_buf.as_slice()
        }
    } else {
        inner
    };
    let ttl = if cfg.ttl != 0 {
        cfg.ttl
    } else if et == ETH_P_IPV6 && inner.len() >= 40 {
        inner[7]
    } else if et == ETH_P_IP && inner.len() >= 20 {
        inner[8]
    } else {
        64
    };
    let tos = if cfg.tos == 1 {
        if et == ETH_P_IPV6 && inner.len() >= 2 {
            ((inner[0] & 0x0f) << 4) | ((inner[1] >> 4) & 0x0f)
        } else if et == ETH_P_IP && inner.len() >= 2 {
            inner[1]
        } else {
            0
        }
    } else {
        cfg.tos
    };
    let mtu_locked = match unet.best_route_metrics(dst as u128, true) {
        Some(rm) => (rm.locks & (1 << 2)) != 0,
        None => false,
    };
    let inner_df = et == ETH_P_IP && inner.len() >= 20 && (read_u16_be(inner, 6) & 0x4000) != 0;
    let mut df = if mtu_locked {
        false
    } else if cfg.pmtudisc != 0 {
        true
    } else {
        inner_df
    };
    if df {
        let u_mtu = match unet.route_mtu(dst) {
            Some(v) => v as usize,
            None => 1500,
        };
        if u_mtu < 20 || payload.len() > u_mtu - 20 {
            if et == ETH_P_IPV6 && u_mtu.saturating_sub(20) < 1280 {
                df = false;
            } else {
                let inner_mtu = max_usize(u_mtu.saturating_sub(20), if et == ETH_P_IPV6 { 1280 } else { 68 }) as u32;
                let offender_v4 = match i.first_addr() { Some(a) => a, None => 0 };
                if et == ETH_P_IP && inner.len() >= 20 {
                    let i_ihl = ((inner[0] & 0x0f) as usize) * 4;
                    let i_dst = read_u32_be(inner, 16);
                    tdev_net.record_pmtu(i_dst as u128, true, inner_mtu);
                    super::tcp::on_pmtu(&tdev_net, inet::v4(i_dst), inner_mtu);
                    if inner[9] == PROTO_ICMP && i_ihl >= 20 && inner.len() >= i_ihl + 8 && inner[i_ihl] == 8 {
                        let id = read_u16_be(inner, i_ihl + 4);
                        let q_end = min_usize(inner.len(), i_ihl.saturating_add(64));
                        super::raw::ping_error(&tdev_net, id, i_dst, offender_v4, super::EMSGSIZE, 3, 4, inner_mtu, 64, &inner[i_ihl..q_end]);
                    } else if inner[9] == PROTO_UDP && i_ihl >= 20 && inner.len() >= i_ihl + 4 {
                        let sport = read_u16_be(inner, i_ihl);
                        let dport = read_u16_be(inner, i_ihl + 2);
                        super::udp::error_icmp_ex(&tdev_net, sport, inet::v4(i_dst), dport, super::EMSGSIZE, inet::v4(offender_v4), 3, 4, 2, inner_mtu, 64);
                    }
                } else if et == ETH_P_IPV6 && inner.len() >= 40 {
                    let i_dst6 = read_u128_be(inner, 24);
                    tdev_net.record_pmtu(i_dst6, false, inner_mtu);
                    super::tcp::on_pmtu(&tdev_net, i_dst6, inner_mtu);
                }
                i.stats.tx_dropped.fetch_add(1);
                return false;
            }
        }
    }
    match output_opts_full(&unet, cfg.local, dst, outer_proto, payload, ttl, tos, df, df, cfg.link_idx, false, &[]) {
        Ok(()) => {
            i.stats.tx_packets.fetch_add(1);
            i.stats.tx_bytes.fetch_add(inner.len().saturating_add(14) as u64);
            true
        }
        Err(_) => {
            i.stats.tx_dropped.fetch_add(1);
            false
        }
    }
}

pub fn eth_send(i: &Iface, dst: [u8; 6], ethertype: u16, payload: &[u8]) {
    if payload.len() > usize::MAX - 60 {
        return;
    }
    let f = eth_frame_bytes(dst, i.mac(), ethertype, payload);
    let _ = xmit_raw(i, &f);
}

/// The ARP cache as /proc/net/arp shows it: (ip, mac, ifindex, state).
pub fn arp_entries_ns(net: &NetNs) -> Vec<(u32, [u8; 6], u32, u16)> {
    let mut out = Vec::new();
    let t = net.arp.lock_irqsave();
    let t_ref = t.borrow();
    let keys = vfs::vops::btree_keys(t_ref);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant
            0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let a = keys[ki];
        ki += 1;
        if let Some(n) = t_ref.get(&a) {
            if let Some(m) = n.mac {
                out.push((a, m, n.ifindex, n.state));
            }
        }
    }
    out
}

fn arp_send(i: &Iface, op: u16, tha: [u8; 6], tpa: u32, spa: u32) {
    if (i.flags.load() & iface::IFF_NOARP) != 0 {
        return;
    }
    let mut p = Vec::new();
    vfs::vops::vec_extend_from_slice(&mut p, &[0, 1, 8, 0, 6, 4]);
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u16_to_be(op));
    vfs::vops::vec_extend_from_slice(&mut p, &i.mac());
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u32_to_be(spa));
    vfs::vops::vec_extend_from_slice(&mut p, &tha);
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u32_to_be(tpa));
    eth_send(i, if op == 1 { [0xff; 6] } else { tha }, 0x0806, &p);
}

fn arp_rcv(i: &Shared<Iface>, p: &[u8]) {
    if p.len() < 28 || !bytes_match_arp_hdr(p) {
        return;
    }
    let Some(net) = i.net() else { return; };
    if (i.flags.load() & iface::IFF_NOARP) != 0 {
        return;
    }
    let op = read_u16_be(p, 6);
    let sha = read_mac6(p, 8);
    let spa = read_u32_be(p, 14);
    let tpa = read_u32_be(p, 24);
    // learn the sender; flush what waited for it (unless permanent)
    let now = crate::time::now_ns();
    let ifn = i.name();
    let reach_ns = (max_i32(net.neigh(false, &ifn, "base_reachable_time_ms"), 1000) as u64) * 1_000_000;
    let pending = {
        let mut t = net.arp.lock_irqsave();
        if !t.contains_key(&spa) {
            if t.len() >= 1024usize {
                let ks = vfs::vops::btree_keys(&*t);
                let mut vic: Option<u32> = None;
                let mut best_t: u64 = u64::MAX;
                let mut vi: usize = 0;
                while vi < ks.len()
                    invariant vi <= ks@.len(),
                    decreases ks@.len() - vi,
                {
                    let ka = ks[vi];
                    if let Some(kn) = t.get(&ka) {
                        if (kn.state & NUD_PERMANENT) == 0 && (vic.is_none() || kn.next < best_t) {
                            best_t = kn.next;
                            vic = Some(ka);
                        }
                    }
                    vi += 1;
                }
                if let Some(vk) = vic {
                    t.remove(&vk);
                }
            }
            if t.len() < 1024usize {
                t.insert(spa, Neigh4 { mac: None, pending: Vec::new(), tries: 0, next: now.saturating_add(reach_ns), ifindex: i.index, state: NUD_REACHABLE });
            }
        }
        match t.get_mut(&spa) {
            Some(n) => {
                if (n.state & NUD_PERMANENT) == 0 {
                    n.mac = Some(sha);
                    n.ifindex = i.index;
                    n.state = NUD_REACHABLE;
                    n.tries = 0;
                    n.next = now.saturating_add(reach_ns);
                }
                vfs::vops::mem_replace(&mut n.pending, Vec::new())
            }
            None => Vec::new(),
        }
    };
    let mut k = 0usize;
    while k < pending.len()
        invariant
            0 <= k <= pending@.len(),
        decreases pending@.len() - k,
    {
        eth_send(i, sha, 0x0800, &pending[k]);
        k += 1;
    }
    let mut match_local = false;
    {
        let addrs = i.addrs.lock_irqsave();
        let a_ref = addrs.borrow();
        let mut idx = 0usize;
        while idx < a_ref.len()
            invariant
                0 <= idx <= a_ref@.len(),
            decreases a_ref@.len() - idx,
        {
            if a_ref[idx].addr == tpa {
                match_local = true;
                break;
            }
            idx += 1;
        }
    }
    let match_proxy = !match_local
        && (net.conf(&ifn, "proxy_arp") != 0 || net.conf("all", "proxy_arp") != 0)
        && match net.lookup_oif(tpa, 0) {
            Some((oif, _, _)) => oif.index != i.index,
            None => false,
        };
    if op == 1 && (match_local || match_proxy) {
        arp_send(i, 2, sha, spa, tpa);
    }
}

fn arp_tick(now: u64) {
    let nss = iface::all_netns();
    let mut ni = 0usize;
    while ni < nss.len()
        decreases nss@.len() - ni,
    {
        let net = &nss[ni];
        let mut actions: Vec<(u32, u32, Option<[u8; 6]>, u8, Vec<Vec<u8>>)> = Vec::new();
        {
            let mut t = net.arp.lock_irqsave();
            let keys = vfs::vops::btree_keys(&*t);
            let mut ki = 0usize;
            while ki < keys.len()
                decreases keys@.len() - ki,
            {
                let a = keys[ki];
                ki += 1;
                let Some(n) = t.get_mut(&a) else { continue; };
                if (n.state & NUD_PERMANENT) != 0 || n.next > now {
                    continue;
                }
                let (ns, tries, next, act) = nud_on_timer(n.state, n.tries, now, 1_000_000_000, 60_000_000_000);
                n.state = ns;
                n.tries = tries;
                n.next = next;
                if act == 3 {
                    t.remove(&a);
                } else if act == 1 || act == 2 {
                    let pend = if act == 2 { vfs::vops::mem_replace(&mut n.pending, Vec::new()) } else { Vec::new() };
                    actions.push((a, n.ifindex, n.mac, act, pend));
                }
            }
        }
        let mut ai = 0usize;
        while ai < actions.len()
            decreases actions@.len() - ai,
        {
            let (a, idx, mac, act, ref pend) = actions[ai];
            if act == 1 {
                if let Some(i) = net.by_index(idx) {
                    if let Some(src) = i.first_addr() {
                        let m = match mac {
                            Some(x) => x,
                            None => [0; 6],
                        };
                        arp_send(&i, 1, m, a, src);
                    }
                }
            } else if act == 2 {
                let mut pi = 0usize;
                while pi < pend.len()
                    invariant
                        0 <= pi <= pend@.len(),
                    decreases pend@.len() - pi,
                {
                    if let Some((_, qdst, sport, dport, proto)) = parse_icmp_quoted_ports(&pend[pi]) {
                        if proto == PROTO_UDP {
                            super::udp::error_icmp_ex(net, sport, inet::v4(qdst), dport, super::EHOSTUNREACH, inet::v4(a), 0, 0, 1, 0, 0);
                        }
                    }
                    pi += 1;
                }
            }
            ai += 1;
        }
        ni += 1;
    }
}

// ---- ICMP rate limit (CVE-2020-25705 randomized token bucket) ----------------------------

pub fn icmp_global_allow(net: &NetNs) -> bool {
    let msgs_per_sec = max_i32(net.sysctl.icmp_msgs_per_sec.load(), 0);
    let burst = max_i32(net.sysctl.icmp_msgs_burst.load(), 0);
    let now = crate::time::now_ns();
    let mut g = ICMP_LIM.lock_irqsave();
    let gref = g.borrow_mut();
    gref.rng = xorshift64_step(gref.rng, now);
    let r = gref.rng;
    if gref.stamp_ns == 0 {
        gref.stamp_ns = now;
        gref.credit = burst;
    }
    let elapsed_ns = now.saturating_sub(gref.stamp_ns);
    // Refill with randomized interval jitter >= 20ms (like Linux commit b38e7819cae9)
    let min_win = 20_000_000u64 + (r % 30_000_000);
    if elapsed_ns >= min_win {
        let added = ((elapsed_ns / 1_000_000).saturating_mul(max_i32(msgs_per_sec, 0) as u64)) / 1000;
        if added > 0 || msgs_per_sec == 0 {
            let jitter_cap = if burst >= 4 {
                let half = (burst / 4) as u64;
                let off = (r >> 16) % (half * 2 + 1);
                let cap64 = (burst as i64) - (half as i64) + (off as i64);
                if cap64 > (i32::MAX as i64) { i32::MAX } else if cap64 < 1 { 1 } else { cap64 as i32 }
            } else {
                burst
            };
            let add_i32 = if added < (i32::MAX as u64) { added as i32 } else { i32::MAX };
            let sum = if gref.credit > i32::MAX - add_i32 { i32::MAX } else { gref.credit + add_i32 };
            gref.credit = if sum < jitter_cap { sum } else { jitter_cap };
            gref.stamp_ns = now;
        }
    }
    if gref.credit > 0 {
        gref.credit -= 1;
        true
    } else {
        false
    }
}

// ---- IPv4 --------------------------------------------------------------------------------

/// The source address a packet to `dst` would leave with (honoring FIB policy rules).
pub fn route_src_mark(net: &NetNs, dst: Addr, fwmark: u32, uid: u32) -> Option<Addr> {
    if inet::is_v4(dst) {
        match net.lookup_oif_mark(inet::v4_of(dst), 0, fwmark, uid) {
            Some(r) => Some(inet::v4(r.2)),
            None => None,
        }
    } else {
        match net.lookup6_mark(dst, 0, fwmark, uid) {
            Some(r) => Some(r.2),
            None => None,
        }
    }
}

/// The source address a packet to `dst` would leave with.
pub fn route_src(net: &NetNs, dst: Addr) -> Option<Addr> {
    route_src_mark(net, dst, 0, 0)
}

/// The MTU toward `dst`.
pub fn route_mtu(net: &NetNs, dst: Addr) -> Option<u32> {
    if inet::is_v4(dst) {
        net.route_mtu(inet::v4_of(dst))
    } else {
        net.route_mtu6(dst, 0)
    }
}

fn deliver_ip4_mc(net: &NetNs, i: &Shared<Iface>, nexthop: u32, src: u32, pk: Vec<u8>, mc_loop: bool) {
    if pk.len() > usize::MAX - 60 {
        return;
    }
    if i.is_loopback() {
        loop_xmit_net(net, i, pk);
        return;
    }
    if nexthop == 0xffff_ffff || net.is_broadcast(nexthop) {
        eth_send(i, [0xff; 6], 0x0800, &pk);
        return;
    }
    if (nexthop >> 28) == 0xe {
        let f = eth_frame_bytes(iface::mcast4_mac(nexthop), i.mac(), 0x0800, &pk);
        if mc_loop {
            rx_enqueue(i.clone(), vfs::vops::vec_from_slice(&f));
        }
        let _ = xmit_raw(i, &f);
        return;
    }
    if (i.flags.load() & iface::IFF_NOARP) != 0 {
        let is_tun = match i.link_kind {
            LinkKind::Sit { .. } | LinkKind::Ipip { .. } | LinkKind::Gre { .. } => true,
            _ => false,
        };
        if is_tun && !super::packet::PKT_NONEMPTY.load() {
            let _ = dispatch_tunnel_xmit(i, ETH_P_IP, &pk);
        } else {
            eth_send(i, [0; 6], 0x0800, &pk);
        }
        return;
    }
    let (mac, failed, need_nud) = {
        let t = net.arp.lock_irqsave();
        if let Some(n) = t.get(&nexthop) {
            if n.state == NUD_FAILED {
                (None, true, false)
            } else if n.state == NUD_REACHABLE || n.state == NUD_PERMANENT {
                (n.mac, false, false)
            } else {
                (None, false, true)
            }
        } else {
            (None, false, false)
        }
    };
    if failed {
        return;
    }
    let mac = if need_nud {
        let now = crate::time::now_ns();
        let delay_ns = (max_i32(net.neigh(false, &i.name(), "delay_first_probe_time"), 1) as u64) * 1_000_000_000;
        let mut t = net.arp.lock_irqsave();
        if let Some(n) = t.get_mut(&nexthop) {
            if n.state == NUD_FAILED {
                vfs::vops::drop_val(t);
                return;
            }
            let (ns, next) = nud_on_send(n.state, now, delay_ns);
            if ns != n.state {
                n.state = ns;
                n.next = next;
            }
            n.mac
        } else {
            None
        }
    } else {
        mac
    };
    match mac {
        Some(m) => eth_send(i, m, 0x0800, &pk),
        None => {
            let now = crate::time::now_ns();
            let (hit, first) = {
                let mut t = net.arp.lock_irqsave();
                if !t.contains_key(&nexthop) {
                    if t.len() >= 1024usize {
                        let ks = vfs::vops::btree_keys(&*t);
                        let mut vic: Option<u32> = None;
                        let mut best_t: u64 = u64::MAX;
                        let mut vi: usize = 0;
                        while vi < ks.len()
                            invariant vi <= ks@.len(),
                            decreases ks@.len() - vi,
                        {
                            let ka = ks[vi];
                            if let Some(kn) = t.get(&ka) {
                                if (kn.state & NUD_PERMANENT) == 0 && (vic.is_none() || kn.next < best_t) {
                                    best_t = kn.next;
                                    vic = Some(ka);
                                }
                            }
                            vi += 1;
                        }
                        if let Some(vk) = vic {
                            t.remove(&vk);
                        }
                    }
                    if t.len() < 1024usize {
                        t.insert(nexthop, Neigh4 { mac: None, pending: Vec::new(), tries: 0, next: 0, ifindex: i.index, state: NUD_INCOMPLETE });
                    }
                }
                match t.get_mut(&nexthop) {
                    Some(n) => {
                        if let Some(m) = n.mac {
                            (Some(m), false)
                        } else {
                            if n.pending.len() < 16usize {
                                n.pending.push(pk);
                            }
                            let is_first = n.tries == 0;
                            if is_first {
                                n.tries = 1;
                                n.next = now.saturating_add(1_000_000_000);
                            }
                            (None, is_first)
                        }
                    }
                    None => (None, false),
                }
            };
            if let Some(m) = hit {
                let drained = {
                    let mut t = net.arp.lock_irqsave();
                    match t.get_mut(&nexthop) {
                        Some(n) => vfs::vops::mem_replace(&mut n.pending, Vec::new()),
                        None => Vec::new(),
                    }
                };
                let mut k = 0usize;
                while k < drained.len()
                    invariant
                        0 <= k <= drained@.len(),
                    decreases drained@.len() - k,
                {
                    eth_send(i, m, 0x0800, &drained[k]);
                    k += 1;
                }
            } else if first {
                arp_send(i, 1, [0; 6], nexthop, src);
            }
        }
    }
}

pub fn stamp_ipv4_rr(opts: &mut [u8], ip: u32)
    ensures
        (*final(opts))@.len() == (*old(opts))@.len(),
{
    let mut o = 0usize;
    let n = opts.len();
    while o < n
        invariant
            0 <= o <= n,
            n == opts@.len(),
        decreases n - o,
    {
        let kind = opts[o];
        if kind == 0 {
            break;
        }
        if kind == 1 {
            o += 1;
            continue;
        }
        if n - o < 2 {
            break;
        }
        let olen = opts[o + 1] as usize;
        if olen < 2 || olen > n - o {
            break;
        }
        if kind == 7 && olen >= 7 {
            let ptr = opts[o + 2] as usize;
            if ptr >= 4 && ptr + 3 <= olen {
                vfs::vops::slice_copy(&mut opts[o + ptr - 1..o + ptr + 3], &vfs::vops::u32_to_be(ip));
                opts[o + 2] = (ptr as u8).wrapping_add(4);
            }
        } else if kind == 68 && olen >= 4 {
            let ptr = opts[o + 2] as usize;
            let oflw_flg = opts[o + 3];
            let flg = oflw_flg & 0x0f;
            let ts_ms = ((crate::time::now_ns() / 1_000_000) % 86_400_000) as u32;
            if flg == 0 && ptr >= 5 && ptr + 3 <= olen {
                vfs::vops::slice_copy(&mut opts[o + ptr - 1..o + ptr + 3], &vfs::vops::u32_to_be(ts_ms));
                opts[o + 2] = (ptr as u8).wrapping_add(4);
            } else if flg == 1 && ptr >= 5 && ptr + 7 <= olen {
                vfs::vops::slice_copy(&mut opts[o + ptr - 1..o + ptr + 3], &vfs::vops::u32_to_be(ip));
                vfs::vops::slice_copy(&mut opts[o + ptr + 3..o + ptr + 7], &vfs::vops::u32_to_be(ts_ms));
                opts[o + 2] = (ptr as u8).wrapping_add(8);
            } else if flg == 3 && ptr >= 5 && ptr + 7 <= olen {
                let want = read_u32_be(opts, o + ptr - 1);
                if want == ip {
                    vfs::vops::slice_copy(&mut opts[o + ptr + 3..o + ptr + 7], &vfs::vops::u32_to_be(ts_ms));
                    opts[o + 2] = (ptr as u8).wrapping_add(8);
                }
            } else if (oflw_flg >> 4) < 15 {
                proof {
                    assert(oflw_flg <= 0xefu8) by (bit_vector)
                        requires (oflw_flg >> 4) < 15u8;
                }
                opts[o + 3] = oflw_flg + 0x10;
            }
        }
        o += olen;
    }
}

fn build_ipv4_pkt_opts(
    tos: u8,
    id: u16,
    frag_val: u16,
    ttl: u8,
    proto: u8,
    src: u32,
    dst: u32,
    ip_opts: &[u8],
    payload: &[u8],
) -> Vec<u8>
    requires
        ip_opts@.len() <= 40,
        20 + (((ip_opts@.len() + 3) as usize & !3usize) as int) + payload@.len() <= 65535,
{
    if ip_opts.is_empty() {
        return build_ipv4_pkt(tos, id, frag_val, ttl, proto, src, dst, payload);
    }
    let opts_len = ip_opts.len();
    let olen = (opts_len + 3) & !3usize;
    proof {
        assert(((opts_len + 3) as usize & !3usize) <= 40usize
            && ((opts_len + 3) as usize & !3usize) >= opts_len) by (bit_vector)
            requires opts_len <= 40usize;
    }
    let ihl = 20 + olen;
    let tot = (ihl + payload.len()) as u16;
    let mut p = Vec::new();
    p.push(0x40 | ((ihl / 4) as u8));
    p.push(tos);
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u16_to_be(tot));
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u16_to_be(id));
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u16_to_be(frag_val));
    p.push(ttl);
    p.push(proto);
    vfs::vops::vec_extend_from_slice(&mut p, &[0, 0]);
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u32_to_be(src));
    vfs::vops::vec_extend_from_slice(&mut p, &vfs::vops::u32_to_be(dst));
    vfs::vops::vec_extend_from_slice(&mut p, ip_opts);
    vfs::vops::vec_resize(&mut p, ihl, 0);
    let c = csum_fold(csum_add(0, &p));
    vfs::vops::slice_copy(&mut p.as_mut_slice()[10..12], &vfs::vops::u16_to_be(c));
    vfs::vops::vec_extend_from_slice(&mut p, payload);
    p
}

fn find_broadcast_iface(net: &NetNs, oif: u32) -> Option<Shared<Iface>> {
    if oif != 0 {
        if let Some(x) = net.by_index(oif) {
            if x.up() {
                return Some(x);
            }
        }
        return None;
    }
    let all = net.all();
    let mut k = 0usize;
    while k < all.len()
        invariant
            0 <= k <= all@.len(),
        decreases all@.len() - k,
    {
        if !all[k].is_loopback() && all[k].up() {
            return Some(all[k].clone());
        }
        k += 1;
    }
    None
}

fn find_src_mcast_iface(net: &NetNs, src: u32) -> Option<Shared<Iface>> {
    let all = net.all();
    let mut k = 0usize;
    while k < all.len()
        invariant
            0 <= k <= all@.len(),
        decreases all@.len() - k,
    {
        let x = &all[k];
        if x.up() {
            let addrs = x.addrs.lock_irqsave();
            let a_ref = addrs.borrow();
            let mut j = 0usize;
            while j < a_ref.len()
                invariant
                    0 <= j <= a_ref@.len(),
                decreases a_ref@.len() - j,
            {
                if a_ref[j].addr == src {
                    return Some(x.clone());
                }
                j += 1;
            }
        }
        k += 1;
    }
    None
}

fn any_route_has_mtu(net: &NetNs) -> bool {
    let routes = net.routes.lock_irqsave();
    let r_ref = routes.borrow();
    let mut k = 0usize;
    while k < r_ref.len()
        invariant
            0 <= k <= r_ref@.len(),
        decreases r_ref@.len() - k,
    {
        if r_ref[k].mtu != 0 {
            return true;
        }
        k += 1;
    }
    false
}

pub fn route_mtu_oif(net: &NetNs, dst: u32, oif: u32) -> Option<u32> {
    if dst == 0xffff_ffff {
        let e = find_broadcast_iface(net, oif)?;
        let mtu = e.mtu.load();
        return Some(if mtu > 68 { mtu } else { 68 });
    }
    let (i, _, _) = net.lookup_oif(dst, oif)?;
    let dev_mtu = i.mtu.load();
    let rmtu = match net.route_mtu(dst) {
        Some(v) => v,
        None => dev_mtu,
    };
    let min_mtu = if dev_mtu < rmtu { dev_mtu } else { rmtu };
    Some(net.effective_pmtu(dst as u128, true, min_mtu))
}

pub(super) fn try_loopback_tcp_fast(
    net: &Shared<NetNs>,
    src: u32,
    dst: u32,
    payload_len: usize,
    oif: u32,
) -> Option<(Shared<NetNs>, Addr, Addr)> {
    if (src >> 28) == 0xe
        || (dst >> 24) != 127
        || super::packet::PKT_LO_IPV4.load_relaxed()
        || super::raw::RAW4_TCP_ACTIVE.load_relaxed() != 0
        || super::xfrm::XFRM_ACTIVE.load_relaxed()
        || super::xtables::XTABLES_ACTIVE.load_relaxed()
        || crate::sched::in_atomic_uaccess()
    {
        return None;
    }
    let Some((i, _, rsrc)) = net.lookup_oif(dst, oif) else { return None; };
    if !i.is_loopback() || !i.up() {
        return None;
    }
    let dev_mtu = i.mtu.load();
    let route_mtu = if !net.route_metrics_nonempty.load_relaxed() && !net.route_mtu_nonempty.load_relaxed() {
        dev_mtu
    } else if net.route_metrics.lock_irqsave().is_empty() && !any_route_has_mtu(net) {
        dev_mtu
    } else {
        match net.route_mtu(dst) {
            Some(v) => v,
            None => dev_mtu,
        }
    };
    let base_mtu = if dev_mtu < route_mtu { dev_mtu } else { route_mtu };
    let mtu = net.effective_pmtu(dst as u128, true, base_mtu) as usize;
    if 20usize.saturating_add(payload_len) > mtu {
        return None;
    }
    let rx_net = net.clone();
    let eff_src = if src != 0 { src } else { rsrc };
    net.snmp.ip_out_requests.fetch_add(1);
    let _ = IP_ID.fetch_add(1);
    let tot_len = (20usize.saturating_add(payload_len)) as u64;
    i.stats.tx_packets.fetch_add(1);
    i.stats.tx_bytes.fetch_add(tot_len);
    i.stats.rx_packets.fetch_add(1);
    i.stats.rx_bytes.fetch_add(tot_len);
    rx_net.snmp.ip_in_receives.fetch_add(1);
    rx_net.snmp.ip_in_delivers.fetch_add(1);
    Some((rx_net, inet::v4(eff_src), inet::v4(dst)))
}

pub fn output_opts_full(
    net: &NetNs,
    src: u32,
    dst: u32,
    proto: u8,
    payload: &[u8],
    ttl: u8,
    tos: u8,
    set_df: bool,
    forbid_frag: bool,
    oif: u32,
    mc_loop: bool,
    ip_opts: &[u8],
) -> Result<(), i32> {
    output_opts_full_depth(
        net,
        src,
        dst,
        proto,
        payload,
        ttl,
        tos,
        set_df,
        forbid_frag,
        oif,
        mc_loop,
        ip_opts,
        0,
        0,
        6,
    )
}

pub fn output_opts_full_mark(
    net: &NetNs,
    src: u32,
    dst: u32,
    proto: u8,
    payload: &[u8],
    ttl: u8,
    tos: u8,
    set_df: bool,
    forbid_frag: bool,
    oif: u32,
    mc_loop: bool,
    ip_opts: &[u8],
    fwmark: u32,
    uid: u32,
) -> Result<(), i32> {
    output_opts_full_depth(
        net,
        src,
        dst,
        proto,
        payload,
        ttl,
        tos,
        set_df,
        forbid_frag,
        oif,
        mc_loop,
        ip_opts,
        fwmark,
        uid,
        6,
    )
}

fn output_opts_full_depth(
    net: &NetNs,
    src: u32,
    dst: u32,
    proto: u8,
    payload: &[u8],
    ttl: u8,
    tos: u8,
    set_df: bool,
    forbid_frag: bool,
    oif: u32,
    mc_loop: bool,
    ip_opts: &[u8],
    fwmark: u32,
    uid: u32,
    xfrm_depth: u8,
) -> Result<(), i32>
    decreases xfrm_depth,
{
    let (i, nexthop, rsrc) = if dst == 0xffff_ffff {
        let Some(e) = find_broadcast_iface(net, oif) else { return Err(super::ENETUNREACH); };
        let s = match e.first_addr() {
            Some(a) => a,
            None => 0,
        };
        (e, dst, s)
    } else if oif == 0 && src != 0 && (dst >> 28) == 0xe {
        if let Some(e) = find_src_mcast_iface(net, src) {
            (e, dst, src)
        } else {
            match net.lookup_oif_mark(dst, oif, fwmark, uid) {
                Some(r) => r,
                None => {
                    net.snmp.ip_out_no_routes.fetch_add(1);
                    return Err(super::ENETUNREACH);
                }
            }
        }
    } else {
        match net.lookup_oif_mark(dst, oif, fwmark, uid) {
            Some(r) => r,
            None => {
                net.snmp.ip_out_no_routes.fetch_add(1);
                return Err(super::ENETUNREACH);
            }
        }
    };
    let nexthop = if (dst >> 28) == 0xe { dst } else { nexthop };
    let set_df = if !forbid_frag && net.sysctl.ip_no_pmtu_disc.load() != 0 { false } else { set_df };
    net.snmp.ip_out_requests.fetch_add(1);
    let mut fwmark = fwmark;
    let src = if src != 0 { src } else { rsrc };
    // Linux resolves the xfrm bundle with the route, before LOCAL_OUT, so
    // `-m policy --dir out` sees it there; xfrm4_output then runs
    // POST_ROUTING on the plaintext before the transform.
    let mut xfrm_out: Option<(u8, [u8; 4], [u8; 4], Vec<u8>)> = None;
    if xfrm_depth > 0 && super::xfrm::XFRM_ACTIVE.load_relaxed() && proto != 50 && proto != 51 && proto != 108 {
        match super::xfrm::xfrm4_output(
            vfs::vops::u32_to_be(src),
            vfs::vops::u32_to_be(dst),
            proto,
            payload,
        ) {
            Ok(r) => {
                xfrm_out = r;
            }
            Err(e) => return Err(if e == i32::MIN { super::EINVAL } else if e < 0 { -e } else { e }),
        }
    }
    if xfrm_depth == 6 && super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let cur_gid = crate::perm::current().gid;
        super::xtables::eval_pkt_v4(
            net,
            super::xtables::XT_HOOK_LOCAL_OUT,
            src,
            dst,
            proto,
            tos,
            false,
            payload,
            20usize.saturating_add(payload.len()),
            "",
            &i.name(),
            &mut fwmark,
            uid,
            cur_gid,
            true,
            false,
            xfrm_out.is_some(),
        )?;
    }
    if let Some((np, ns, nd, nbuf)) = xfrm_out {
        if super::xtables::XTABLES_ACTIVE.load_relaxed() {
            let cur_gid = crate::perm::current().gid;
            let mut post_mark = fwmark;
            super::xtables::eval_pkt_v4(
                net,
                super::xtables::XT_HOOK_POST_ROUTING,
                src,
                dst,
                proto,
                tos,
                false,
                payload,
                20usize.saturating_add(ip_opts.len()).saturating_add(payload.len()),
                "",
                &i.name(),
                &mut post_mark,
                uid,
                cur_gid,
                true,
                false,
                true,
            )?;
        }
        return output_opts_full_depth(
            net,
            vfs::vops::u32_from_be(ns),
            vfs::vops::u32_from_be(nd),
            np,
            nbuf.as_slice(),
            ttl,
            tos,
            set_df,
            forbid_frag,
            oif,
            mc_loop,
            ip_opts,
            fwmark,
            uid,
            xfrm_depth - 1,
        );
    }
    if ip_opts.len() > 40 {
        return Err(super::EINVAL);
    }
    let dev_mtu = i.mtu.load();
    let route_mtu = if !net.route_metrics_nonempty.load_relaxed() && !net.route_mtu_nonempty.load_relaxed() {
        dev_mtu
    } else if net.route_metrics.lock_irqsave().is_empty() && !any_route_has_mtu(net) {
        dev_mtu
    } else {
        match net.route_mtu(dst) {
            Some(v) => v,
            None => dev_mtu,
        }
    };
    let base_mtu = if dev_mtu < route_mtu { dev_mtu } else { route_mtu };
    let mtu = net.effective_pmtu(dst as u128, true, base_mtu) as usize;
    if super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let cur_gid = crate::perm::current().gid;
        let mut post_mark = fwmark;
        super::xtables::eval_pkt_v4(
            net,
            super::xtables::XT_HOOK_POST_ROUTING,
            src,
            dst,
            proto,
            tos,
            false,
            payload,
            20usize.saturating_add(ip_opts.len()).saturating_add(payload.len()),
            "",
            &i.name(),
            &mut post_mark,
            uid,
            cur_gid,
            true,
            false,
            false,
        )?;
    }
    if ip_opts.is_empty() && i.is_loopback() && payload.len() <= 300 && 20 + payload.len() <= mtu {
        let tot = 20 + payload.len();
        let id = IP_ID.fetch_add(1);
        let frag_val: u16 = if set_df { 0x4000 } else { 0 };
        let tot_b = vfs::vops::u16_to_be(tot as u16);
        let id_b = vfs::vops::u16_to_be(id);
        let fr_b = vfs::vops::u16_to_be(frag_val);
        let src_b = vfs::vops::u32_to_be(src);
        let dst_b = vfs::vops::u32_to_be(dst);
        if tot <= 96 {
            let mut pbuf = [0u8; 96];
            pbuf[0] = 0x45;
            pbuf[1] = tos;
            pbuf[2] = tot_b[0];
            pbuf[3] = tot_b[1];
            pbuf[4] = id_b[0];
            pbuf[5] = id_b[1];
            pbuf[6] = fr_b[0];
            pbuf[7] = fr_b[1];
            pbuf[8] = ttl;
            pbuf[9] = proto;
            vfs::vops::slice_copy(&mut pbuf[12..16], &src_b);
            vfs::vops::slice_copy(&mut pbuf[16..20], &dst_b);
            let c = csum_fold(csum_add(0, &pbuf[..20]));
            let cb = vfs::vops::u16_to_be(c);
            pbuf[10] = cb[0];
            pbuf[11] = cb[1];
            vfs::vops::slice_copy(&mut pbuf[20..tot], payload);
            loop_xmit_slice_net(net, &i, &pbuf[..tot]);
            return Ok(());
        }
        let mut pbuf = [0u8; 320];
        pbuf[0] = 0x45;
        pbuf[1] = tos;
        pbuf[2] = tot_b[0];
        pbuf[3] = tot_b[1];
        pbuf[4] = id_b[0];
        pbuf[5] = id_b[1];
        pbuf[6] = fr_b[0];
        pbuf[7] = fr_b[1];
        pbuf[8] = ttl;
        pbuf[9] = proto;
        vfs::vops::slice_copy(&mut pbuf[12..16], &src_b);
        vfs::vops::slice_copy(&mut pbuf[16..20], &dst_b);
        let c = csum_fold(csum_add(0, &pbuf[..20]));
        let cb = vfs::vops::u16_to_be(c);
        pbuf[10] = cb[0];
        pbuf[11] = cb[1];
        vfs::vops::slice_copy(&mut pbuf[20..tot], payload);
        loop_xmit_slice_net(net, &i, &pbuf[..tot]);
        return Ok(());
    }
    let mut opts_buf = if ip_opts.is_empty() { Vec::new() } else { vfs::vops::vec_from_slice(ip_opts) };
    if !opts_buf.is_empty() {
        let blen = opts_buf.len();
        let padded = (blen + 3) & !3usize;
        proof {
            assert(((blen + 3) as usize & !3usize) % 4usize == 0usize
                && ((blen + 3) as usize & !3usize) <= 40usize) by (bit_vector)
                requires blen <= 40usize;
        }
        vfs::vops::vec_resize(&mut opts_buf, padded, 0);
        stamp_ipv4_rr(opts_buf.as_mut_slice(), src);
    }
    let _blen2 = opts_buf.len();
    proof {
        assert(_blen2 <= 40 && (_blen2 % 4) == 0);
        assert(((_blen2 + 3) as usize & !3usize) == _blen2) by (bit_vector)
            requires _blen2 <= 40usize, (_blen2 % 4usize) == 0usize;
    }
    let ihl = 20 + opts_buf.len();
    if payload.len() > 65535 - ihl {
        return Err(super::EMSGSIZE);
    }
    if ihl + payload.len() <= mtu {
        let id = IP_ID.fetch_add(1);
        let p = build_ipv4_pkt_opts(tos, id, if set_df { 0x4000 } else { 0 }, ttl, proto, src, dst, &opts_buf, payload);
        deliver_ip4_mc(net, &i, nexthop, src, p, mc_loop);
        return Ok(());
    }
    if forbid_frag {
        return Err(super::EMSGSIZE);
    }
    let id = IP_ID.fetch_add(1);
    let mut off = 0usize;
    while off < payload.len()
        invariant
            0 <= off <= payload@.len(),
            payload@.len() <= 65535,
            opts_buf@.len() <= 40,
            (opts_buf@.len() % 4) == 0,
            ((opts_buf@.len() + 3) as usize & !3usize) == opts_buf@.len(),
            20 + opts_buf@.len() + payload@.len() <= 65535,
            off < payload@.len() ==> off % 8 == 0,
        decreases payload@.len() - off,
    {
        let cur_opts: &[u8] = if off == 0 { opts_buf.as_slice() } else { &[] };
        let cur_len = cur_opts.len();
        proof {
            assert(((cur_len + 3) as usize & !3usize) == cur_len) by (bit_vector)
                requires cur_len <= 40usize, (cur_len % 4usize) == 0usize;
        }
        let cur_ihl = 20 + cur_len;
        let raw_sub = mtu.saturating_sub(cur_ihl);
        let raw_mf = raw_sub & !7usize;
        proof {
            assert((raw_mf % 8) == 0) by (bit_vector)
                requires raw_mf == (raw_sub & !7usize);
        }
        let max_frag = max_usize(raw_mf, 8);
        let (end, frag_val) = ipv4_frag_step(off, max_frag, payload.len());
        let p = build_ipv4_pkt_opts(tos, id, frag_val, ttl, proto, src, dst, cur_opts, &payload[off..end]);
        deliver_ip4_mc(net, &i, nexthop, src, p, mc_loop);
        off = end;
    }
    Ok(())
}

// ---- IPv4 Reassembly ---------------------------------------------------------------------

fn frag_gc(now: u64) {
    let mut expired: Vec<(u32, u32, Vec<u8>)> = Vec::new();
    {
        let mut g = FRAG4.lock_irqsave();
        let mut drop_keys: Vec<(u32, u32, u32, u16, u8)> = Vec::new();
        let keys = vfs::vops::btree_keys(&*g);
        let mut ksi = 0usize;
        while ksi < keys.len()
            decreases keys@.len() - ksi,
        {
            let k = keys[ksi];
            if let Some(f) = g.get(&k) {
                if f.expires <= now {
                    drop_keys.push(k);
                }
            }
            ksi += 1;
        }
        let mut ki = 0usize;
        while ki < drop_keys.len()
            decreases drop_keys@.len() - ki,
        {
            let k = drop_keys[ki];
            if let Some(f) = g.remove(&k) {
                if f.has_first {
                    expired.push((k.0, k.1, f.hdr));
                }
            }
            ki += 1;
        }
    }
    let mut ei = 0usize;
    while ei < expired.len()
        decreases expired@.len() - ei,
    {
        let nid = expired[ei].0;
        let src = expired[ei].1;
        let hdr = &expired[ei].2;
        if let Some(net) = iface::net_by_id(nid) {
            net.snmp.ip_reasm_fails.fetch_add(1);
            if icmp_global_allow(&net) && hdr.len() >= 20 {
                let mut r = vfs::vops::vec_from_slice(&[11u8, 1, 0, 0, 0, 0, 0, 0]);
                vfs::vops::vec_extend_from_slice(&mut r, &hdr[..min_usize(hdr.len(), 68)]);
                let c = csum_fold(csum_add(0, &r));
                vfs::vops::slice_copy(&mut r.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
                let _ = output_opts_full(&net, 0, src, PROTO_ICMP, &r, 64, 0xc0, false, false, 0, true, &[]);
            }
        }
        ei += 1;
    }
}

fn reassemble4(net_id: u32, src: u32, dst: u32, id: u16, proto: u8, hdr: &[u8], frag: u16, body: &[u8], high_thresh: usize) -> Option<(Vec<u8>, u16)> {
    let more = (frag & 0x2000) != 0;
    let off = ((frag & 0x1fff) as usize) * 8;
    if (more && (body.is_empty() || body.len() % 8 != 0)) || body.len() > 65535 || off > 65535 - body.len() {
        return None;
    }
    let now = crate::time::now_ns();
    let seq = FRAG4_SEQ.fetch_add(1);
    let (ttl_ns, max_dist) = match iface::net_by_id(net_id) {
        Some(n) => {
            let t = (max_i32(n.sysctl.ipfrag_time.load(), 1) as u64) * 1_000_000_000;
            let d = max_i32(n.sysctl.ipfrag_max_dist.load(), 0) as u64;
            (t, d)
        }
        None => (30_000_000_000u64, 64u64),
    };
    let key = (net_id, src, dst, id, proto);
    let mut g = FRAG4.lock_irqsave();
    if max_dist > 0 {
        if let Some(prev) = g.get(&key) {
            if seq.saturating_sub(prev.seq) > max_dist {
                g.remove(&key);
            }
        }
    }
    let mut cur_mem = 0usize;
    {
        let keys = vfs::vops::btree_keys(&*g);
        let mut ki = 0usize;
        while ki < keys.len()
            decreases keys@.len() - ki,
        {
            let k = keys[ki];
            if k.0 == net_id {
                if let Some(f) = g.get(&k) {
                    cur_mem = cur_mem.saturating_add(frag_pieces_mem(&f.pieces));
                }
            }
            ki += 1;
        }
    }
    if body.len() > high_thresh || cur_mem > high_thresh - body.len() {
        g.remove(&key);
        return None;
    }
    if g.len() > 64 {
        let mut exp_keys: Vec<(u32, u32, u32, u16, u8)> = Vec::new();
        {
            let keys = vfs::vops::btree_keys(&*g);
            let mut ksi = 0usize;
            while ksi < keys.len()
                decreases keys@.len() - ksi,
            {
                let k = keys[ksi];
                if let Some(v) = g.get(&k) {
                    if v.expires <= now {
                        exp_keys.push(k);
                    }
                }
                ksi += 1;
            }
        }
        let mut ki = 0usize;
        while ki < exp_keys.len()
            invariant
                0 <= ki <= exp_keys@.len(),
            decreases exp_keys@.len() - ki,
        {
            g.remove(&exp_keys[ki]);
            ki += 1;
        }
    }
    if g.len() > 64 {
        let keys = vfs::vops::btree_keys(&*g);
        if !keys.is_empty() {
            g.remove(&keys[0]);
        }
    }
    if !g.contains_key(&key) {
        g.insert(key, Frag4 {
            hdr: vfs::vops::vec_from_slice(&hdr[..min_usize(hdr.len(), 60)]),
            pieces: Vec::new(),
            total: None,
            has_first: false,
            max_frag: 0,
            seq,
            src,
            expires: now.saturating_add(ttl_ns),
        });
    }
    let Some(entry) = g.get_mut(&key) else { return None; };
    entry.seq = seq;
    let flen = min_usize(hdr.len().saturating_add(body.len()), 65535) as u16;
    if flen > entry.max_frag {
        entry.max_frag = flen;
    }
    if off == 0 {
        entry.has_first = true;
        let cap = min_usize(hdr.len().saturating_add(body.len()), 68);
        entry.hdr = vfs::vops::vec_from_slice(&hdr[..min_usize(hdr.len(), cap)]);
        if entry.hdr.len() < cap {
            let take = min_usize(cap - entry.hdr.len(), body.len());
            vfs::vops::vec_extend_from_slice(&mut entry.hdr, &body[..take]);
        }
    }
    if !more {
        entry.total = Some(off + body.len());
    }
    if entry.pieces.len() < 256 && !frag_pieces_have_piece(&entry.pieces, off, body.len()) {
        entry.pieces.push((off, vfs::vops::vec_from_slice(body)));
    }
    let Some(total) = entry.total else { return None; };
    if total == 0 || total > 65535 - 20 {
        g.remove(&key);
        return None;
    }
    sort_frag_pieces(&mut entry.pieces);
    let (ok, cur) = frag_pieces_total_covered(&entry.pieces);
    if !ok || cur < total {
        return None;
    }
    let Some(entry) = g.remove(&key) else { return None; };
    let max_frag = entry.max_frag;
    vfs::vops::drop_val(g);
    let mut pkt = Vec::new();
    let hcopy = min_usize(entry.hdr.len(), 20);
    vfs::vops::vec_extend_from_slice(&mut pkt, &entry.hdr[..hcopy]);
    vfs::vops::vec_resize(&mut pkt, 20 + total, 0);
    let mut pi = 0usize;
    while pi < entry.pieces.len()
        invariant
            0 <= pi <= entry.pieces@.len(),
            pkt@.len() == 20 + total,
            total <= 65535 - 20,
        decreases entry.pieces@.len() - pi,
    {
        let o = entry.pieces[pi].0;
        let d = &entry.pieces[pi].1;
        if let Some((end, copy_len)) = frag_piece_bounds(o, d.len(), total) {
            vfs::vops::slice_copy(&mut pkt.as_mut_slice()[20 + o..20 + end], &d[..copy_len]);
        }
        pi += 1;
    }
    vfs::vops::vec_set(&mut pkt, 0, 0x45);
    vfs::vops::slice_copy(&mut pkt.as_mut_slice()[2..4], &vfs::vops::u16_to_be((20 + total) as u16));
    vfs::vops::vec_set(&mut pkt, 6, 0);
    vfs::vops::vec_set(&mut pkt, 7, 0);
    vfs::vops::vec_set(&mut pkt, 10, 0);
    vfs::vops::vec_set(&mut pkt, 11, 0);
    let c = csum_fold(csum_add(0, &pkt[..20]));
    vfs::vops::slice_copy(&mut pkt.as_mut_slice()[10..12], &vfs::vops::u16_to_be(c));
    Some((pkt, max_frag))
}

fn find_tunnel_iface_v4(net: &NetNs, proto: u8, src: u32, dst: u32) -> Option<Shared<Iface>> {
    let sit_on = SIT_ACTIVE.load();
    let all_ns = iface::all_netns();
    let mut best: Option<Shared<Iface>> = None;
    let mut best_score = 0u8;
    let mut ni = 0usize;
    while ni < all_ns.len()
        invariant
            0 <= ni <= all_ns@.len(),
        decreases all_ns@.len() - ni,
    {
        let n = &all_ns[ni];
        ni += 1;
        let ifaces = n.ifaces.lock_irqsave();
        let if_ref = ifaces.borrow();
        let mut k = 0usize;
        while k < if_ref.len()
            invariant
                0 <= k <= if_ref@.len(),
            decreases if_ref@.len() - k,
        {
            let x = &if_ref[k];
            k += 1;
            if !x.up() { continue; }
            let c = *x.tun_cfg.lock_irqsave();
            if c.underlay_net_id != net.id { continue; }
            let kind_ok = match (proto, x.link_kind) {
                (PROTO_IPV6, LinkKind::Sit { .. }) => sit_on && (c.proto == 0 || c.proto == PROTO_IPV6),
                (PROTO_IPIP, LinkKind::Sit { .. }) => sit_on && (c.proto == 0 || c.proto == PROTO_IPIP),
                (PROTO_IPIP, LinkKind::Ipip { .. }) => true,
                (PROTO_GRE, LinkKind::Gre { .. }) => true,
                _ => false,
            };
            if !kind_ok { continue; }
            if (c.local == 0 || c.local == dst) && (c.remote == 0 || c.remote == src) {
                let score: u8 = if c.is_fallback {
                    1
                } else if c.local != 0 && c.remote != 0 {
                    4
                } else if c.local != 0 || c.remote != 0 {
                    3
                } else {
                    2
                };
                if score > best_score {
                    best_score = score;
                    best = Some(x.clone());
                }
            }
        }
    }
    best
}

#[verifier::exec_allows_no_decreases_clause]
fn ipv4_rcv(i: &Shared<Iface>, p: &[u8]) {
    let Some(net) = i.net() else { return; };
    net.snmp.ip_in_receives.fetch_add(1);
    let Some(h) = parse_ipv4_hdr(p) else {
        net.snmp.ip_in_hdr_errors.fetch_add(1);
        return;
    };
    if csum_fold(csum_add(0, &p[..h.ihl])) != 0 {
        net.snmp.ip_in_hdr_errors.fetch_add(1);
        return;
    }
    let (ihl, tot, frag, proto, src, dst) = (h.ihl, h.tot_len, h.frag, h.proto, h.src, h.dst);
    if (src >> 28) == 0xe {
        return;
    }
    if !i.is_loopback() && ((src >> 24) == 127 || (dst >> 24) == 127) {
        net.snmp.ip_in_addr_errors.fetch_add(1);
        return;
    }
    let mut xt_fwmark: u32 = 0;
    if super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let l4 = if ihl <= tot && tot <= p.len() { &p[ihl..tot] } else { &[] };
        if super::xtables::eval_pkt_v4(
            &net,
            super::xtables::XT_HOOK_PRE_ROUTING,
            src,
            dst,
            proto,
            p[1],
            (frag & 0x3fff) != 0,
            l4,
            tot,
            &i.name(),
            "",
            &mut xt_fwmark,
            0,
            0,
            false,
            false,
            false,
        ).is_err() {
            return;
        }
    }
    if BOOTP_LISTENING.load_relaxed() && net.id == 0 && proto == PROTO_UDP && (frag & 0x3fff) == 0 && tot >= ihl + 8 {
        let dp = read_u16_be(p, ihl + 2);
        if dp == 68 {
            BOOTP_RX.lock_irqsave().push_back((i.index, vfs::vops::vec_from_slice(&p[ihl + 8..tot])));
            WAKE.wake_all();
        }
    }
    let ours = (i.is_loopback() && (dst >> 24) == 127)
        || net.is_local(dst)
        || net.is_broadcast(dst)
        || i.has_mc4(dst)
        || dst == 0xe000_0001
        || dst == IGMPV3_ALL_MCR;
    if !ours {
        let can_fwd = net.conf(&i.name(), "forwarding") != 0
            && !i.is_loopback()
            && (dst >> 24) != 127
            && (dst >> 16) != 0xa9fe
            && (dst >> 28) != 0xe
            && dst != 0xffff_ffff;
        if !can_fwd {
            net.snmp.ip_in_addr_errors.fetch_add(1);
            if !i.is_loopback() && (dst >> 28) != 0xe && dst != 0xffff_ffff && net.lookup_oif(dst, 0).is_some() {
                icmp_unreach(&net, 1, &p[..tot], src);
            }
            return;
        }
        net.snmp.ip_forw_datagrams.fetch_add(1);
        if h.ttl <= 1 {
            let mut r = vfs::vops::vec_from_slice(&[11u8, 0, 0, 0, 0, 0, 0, 0]);
            vfs::vops::vec_extend_from_slice(&mut r, &p[..min_usize(tot, 548)]);
            let c = csum_fold(csum_add(0, &r));
            vfs::vops::slice_copy(&mut r.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
            let _ = output_opts_full(&net, 0, src, PROTO_ICMP, &r, 64, 0xc0, false, false, 0, true, &[]);
            return;
        }
        let mut fwd_proto = proto;
        let mut fwd_src = src;
        let mut fwd_dst = dst;
        let mut fwd_xfrm_buf: Vec<u8> = Vec::new();
        let mut fwd_use_xfrm = false;
        if super::xfrm::XFRM_ACTIVE.load_relaxed() {
            match super::xfrm::xfrm4_forward(
                vfs::vops::u32_to_be(src),
                vfs::vops::u32_to_be(dst),
                proto,
                &p[ihl..tot],
            ) {
                Ok(Some((np, ns, nd, nbuf))) => {
                    fwd_proto = np;
                    fwd_src = vfs::vops::u32_from_be(ns);
                    fwd_dst = vfs::vops::u32_from_be(nd);
                    fwd_xfrm_buf = nbuf;
                    fwd_use_xfrm = true;
                }
                Ok(None) => {}
                Err(_) => return,
            }
        }
        let Some((out_if, nexthop, _)) = net.lookup_oif(fwd_dst, 0) else {
            icmp_unreach(&net, 1, &p[..tot], src);
            return;
        };
        if super::xtables::XTABLES_ACTIVE.load_relaxed() {
            let l4 = if ihl <= tot && tot <= p.len() { &p[ihl..tot] } else { &[] };
            let mut fwd_mark = xt_fwmark;
            if super::xtables::eval_pkt_v4(
                &net,
                super::xtables::XT_HOOK_FORWARD,
                src,
                dst,
                proto,
                p[1],
                (frag & 0x3fff) != 0,
                l4,
                tot,
                &i.name(),
                &out_if.name(),
                &mut fwd_mark,
                0,
                0,
                false,
                false,
                fwd_use_xfrm,
            ).is_err() {
                return;
            }
        }
        let out_mtu = match net.route_mtu(fwd_dst) {
            Some(v) => v,
            None => out_if.mtu.load(),
        } as usize;
        let tx_src = match out_if.first_addr() {
            Some(a) => a,
            None => 0,
        };
        let fwd_tos = p[1];
        if fwd_use_xfrm && fwd_xfrm_buf.len() > 65515 {
            return;
        }
        let fwd = if fwd_use_xfrm {
            build_ipv4_pkt(fwd_tos, h.id, 0, h.ttl - 1, fwd_proto, fwd_src, fwd_dst, fwd_xfrm_buf.as_slice())
        } else {
            let mut raw = vfs::vops::vec_from_slice(&p[..tot]);
            vfs::vops::vec_set(&mut raw, 8, h.ttl - 1);
            if ihl > 20 && ihl <= raw.len() {
                stamp_ipv4_rr(&mut raw.as_mut_slice()[20..ihl], tx_src);
            }
            vfs::vops::vec_set(&mut raw, 10, 0);
            vfs::vops::vec_set(&mut raw, 11, 0);
            let c = csum_fold(csum_add(0, &raw[..ihl]));
            vfs::vops::slice_copy(&mut raw.as_mut_slice()[10..12], &vfs::vops::u16_to_be(c));
            raw
        };
        let fwd_ihl = if fwd_use_xfrm { 20usize } else { ihl };
        let fwd_tot = fwd.len();
        if fwd_tot > 65535 || fwd_ihl < 20 || fwd_ihl > fwd_tot {
            return;
        }
        let fwd_frag = if fwd_use_xfrm { 0u16 } else { frag };
        let is_gro_super = fwd_proto == PROTO_TCP && (fwd_frag & 0x4000) != 0 && fwd_tot > 1500
            && (i.offload_flags.load() & (iface::FEAT_GRO | iface::FEAT_RX_GRO_LIST)) != 0;
        if fwd_tot <= out_mtu || is_gro_super {
            deliver_ip4_mc(&net, &out_if, nexthop, tx_src, fwd, true);
        } else if (fwd_frag & 0x4000) != 0 {
            let mut r = vfs::vops::vec_from_slice(&[3u8, 4, 0, 0, 0, 0, (out_mtu >> 8) as u8, (out_mtu & 0xff) as u8]);
            vfs::vops::vec_extend_from_slice(&mut r, &p[..min_usize(tot, 548)]);
            let ic = csum_fold(csum_add(0, &r));
            vfs::vops::slice_copy(&mut r.as_mut_slice()[2..4], &vfs::vops::u16_to_be(ic));
            let _ = output_opts_full(&net, 0, src, PROTO_ICMP, &r, 64, 0xc0, false, false, 0, true, &[]);
        } else {
            let pay = &fwd[fwd_ihl..fwd_tot];
            let raw_sub = out_mtu.saturating_sub(20);
            let raw_mf = raw_sub & !7usize;
            proof {
                assert((raw_mf % 8) == 0) by (bit_vector)
                    requires raw_mf == (raw_sub & !7usize);
            }
            let max_frag = max_usize(raw_mf, 8);
            let mut off = 0usize;
            while off < pay.len()
                invariant
                    0 <= off <= pay@.len(),
                    20 + pay@.len() <= 65535,
                    max_frag >= 8,
                    max_frag % 8 == 0,
                    off < pay@.len() ==> off % 8 == 0,
                    fwd@.len() == fwd_tot,
                    20 <= fwd_ihl <= fwd_tot <= 65535,
            {
                let (end, frag_val) = ipv4_frag_step(off, max_frag, pay.len());
                let sub_frag = ((fwd_frag & 0x1fff).wrapping_add(frag_val & 0x1fff) & 0x1fff) | (frag_val & 0x2000) | (fwd_frag & 0x2000);
                let pf = build_ipv4_pkt(fwd_tos, h.id, sub_frag, fwd[8], fwd_proto, fwd_src, fwd_dst, &pay[off..end]);
                deliver_ip4_mc(&net, &out_if, nexthop, tx_src, pf, true);
                off = end;
            }
        }
        return;
    }

    let mut reasm_buf: Vec<u8> = Vec::new();
    let mut frag_max: u16 = 0;
    let use_reasm = (frag & 0x3fff) != 0;
    if use_reasm {
        let high_thresh = max_i32(net.sysctl.ipfrag_high_thresh.load(), 0) as usize;
        let Some((full, mf)) = reassemble4(net.id, src, dst, h.id, proto, &p[..ihl], frag, &p[ihl..tot], high_thresh) else {
            return;
        };
        reasm_buf = full;
        frag_max = mf;
    }
    let pkt0: &[u8] = if use_reasm { reasm_buf.as_slice() } else { &p[..tot] };
    if pkt0.len() < 20 {
        return;
    }
    let pi = ((pkt0[0] & 15) as usize) * 4;
    if pi < 20 || pi > pkt0.len() {
        return;
    }
    let mut stamped_buf: Vec<u8> = Vec::new();
    let use_stamped = pi > 20;
    if use_stamped {
        stamped_buf = vfs::vops::vec_from_slice(pkt0);
        let rx_ip = if net.is_local(dst) && dst != 0 {
            dst
        } else {
            match i.first_addr() {
                Some(a) => a,
                None => dst,
            }
        };
        stamp_ipv4_rr(&mut stamped_buf.as_mut_slice()[20..pi], rx_ip);
    }
    let pkt: &[u8] = if use_stamped { stamped_buf.as_slice() } else { pkt0 };
    let ttl = pkt[8];
    let tos = pkt[1];
    let ip_opts = &pkt[20..pi];
    let mut xfrm_buf: Vec<u8> = Vec::new();
    let mut use_xfrm = false;
    let (mut proto, mut src, mut dst) = (proto, src, dst);
    if super::xfrm::XFRM_ACTIVE.load_relaxed() {
        match super::xfrm::xfrm4_input(
            vfs::vops::u32_to_be(src),
            vfs::vops::u32_to_be(dst),
            proto,
            &pkt[pi..],
        ) {
            Ok(Some((np, ns, nd, nbuf))) => {
                proto = np;
                src = vfs::vops::u32_from_be(ns);
                dst = vfs::vops::u32_from_be(nd);
                if !i.is_loopback() && ((src >> 24) == 127 || (dst >> 24) == 127) {
                    return;
                }
                xfrm_buf = nbuf;
                use_xfrm = true;
            }
            Ok(None) => {}
            Err(_) => return,
        }
    }
    let data: &[u8] = if use_xfrm { xfrm_buf.as_slice() } else { &pkt[pi..] };
    if super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let mut in_mark = xt_fwmark;
        // Linux runs PRE_ROUTING again on the decapsulated packet with the
        // sec path attached (xfrm4_transport_finish; tunnel mode re-enters
        // ip_rcv), so `-m policy --dir in` matches there and in INPUT.
        if use_xfrm && super::xtables::eval_pkt_v4(
            &net,
            super::xtables::XT_HOOK_PRE_ROUTING,
            src,
            dst,
            proto,
            tos,
            false,
            data,
            20usize.saturating_add(data.len()),
            &i.name(),
            "",
            &mut in_mark,
            0,
            0,
            false,
            true,
            false,
        ).is_err() {
            return;
        }
        if super::xtables::eval_pkt_v4(
            &net,
            super::xtables::XT_HOOK_LOCAL_IN,
            src,
            dst,
            proto,
            tos,
            false,
            data,
            20usize.saturating_add(data.len()),
            &i.name(),
            "",
            &mut in_mark,
            0,
            0,
            false,
            use_xfrm,
            false,
        ).is_err() {
            return;
        }
    }
    net.snmp.ip_in_delivers.fetch_add(1);
    super::raw::deliver_if(&net, proto, pkt, src, dst, i.index);
    let (s, d) = (inet::v4(src), inet::v4(dst));
    match proto {
        PROTO_ICMP => {
            net.snmp.icmp_in_msgs.fetch_add(1);
            icmp_rcv(&net, i, src, dst, ttl, tos, ip_opts, data);
        }
        PROTO_IGMP => {
            if let Some((grp, _)) = parse_igmp_query(data) {
                let mut groups: Vec<u32> = Vec::new();
                {
                    let mc = i.mc4.lock_irqsave();
                    let mcref = mc.borrow();
                    let mut k = 0usize;
                    while k < mcref.len()
                        invariant
                            0 <= k <= mcref@.len(),
                    {
                        let g = mcref[k].0;
                        if g != 0xe000_0001 && (grp == 0 || grp == g) {
                            groups.push(g);
                        }
                        k += 1;
                    }
                }
                let mut k = 0usize;
                while k < groups.len()
                    invariant
                        0 <= k <= groups@.len(),
                {
                    send_igmp_report(&net, i.index, groups[k], 2, &[]);
                    k += 1;
                }
            }
        }
        PROTO_IPIP | PROTO_IPV6 | PROTO_GRE => {
            let allow_tun = match proto {
                PROTO_IPV6 => sit_active(),
                PROTO_IPIP => TUNNEL4_ACTIVE.load(),
                _ => true,
            };
            let tun = if allow_tun {
                find_tunnel_iface_v4(&net, proto, src, dst)
            } else {
                None
            };
            if let Some(tdev) = tun {
                let (et, inner): (u16, &[u8]) = if proto == PROTO_GRE {
                    let Some((et, key, off)) = parse_gre_hdr(data) else { return; };
                    let ikey = tdev.tun_cfg.lock_irqsave().ikey;
                    if (ikey != 0 && key != ikey) || off > data.len() {
                        return;
                    }
                    (et, &data[off..])
                } else {
                    (if proto == PROTO_IPV6 { ETH_P_IPV6 } else { ETH_P_IP }, data)
                };
                if !inner.is_empty() {
                    let i_is_tun = match i.link_kind {
                        LinkKind::Sit { .. } | LinkKind::Ipip { .. } | LinkKind::Gre { .. } => true,
                        _ => false,
                    };
                    if !i_is_tun && tdev.index != i.index {
                        tdev.stats.rx_packets.fetch_add(1);
                        tdev.stats.rx_bytes.fetch_add(inner.len().saturating_add(14) as u64);
                        if super::packet::PKT_NONEMPTY.load() && inner.len() <= usize::MAX - 60 {
                            super::packet::tap(&tdev, &eth_frame_bytes(tdev.mac(), [0; 6], et, inner), super::packet::PACKET_HOST);
                        }
                        match et {
                            ETH_P_IP => ipv4_rcv(&tdev, inner),
                            ETH_P_IPV6 => super::ipv6::rcv(&tdev, inner),
                            _ => {}
                        }
                    } else if inner.len() <= usize::MAX - 60 {
                        rx_enqueue(tdev.clone(), eth_frame_bytes(tdev.mac(), [0; 6], et, inner));
                    }
                    return;
                }
            }
            if !super::raw::has(&net, proto) && !net.is_broadcast(dst) && (dst >> 28) != 0xe {
                icmp_unreach(&net, 2, pkt, src);
            }
        }
        PROTO_UDP => {
            if !super::udp::rcv_meta(&net, s, d, data, i.index, PROTO_UDP, ttl, tos, frag_max, ip_opts)
                && !net.is_broadcast(dst)
                && (dst >> 28) != 0xe
            {
                icmp_unreach(&net, 3, pkt, src);
            }
        }
        PROTO_UDPLITE => {
            if !super::udp::rcv_meta(&net, s, d, data, i.index, PROTO_UDPLITE, ttl, tos, frag_max, ip_opts)
                && !net.is_broadcast(dst)
                && (dst >> 28) != 0xe
            {
                icmp_unreach(&net, 3, pkt, src);
            }
        }
        PROTO_TCP => super::tcp::rcv(&net, s, d, data),
        _ => {
            if !super::raw::has(&net, proto) && !net.is_broadcast(dst) && (dst >> 28) != 0xe {
                icmp_unreach(&net, 2, pkt, src);
            }
        }
    }
}

// ---- ICMP ---------------------------------------------------------------------------------

fn icmp_rcv(net: &NetNs, i: &Shared<Iface>, src: u32, dst: u32, ttl: u8, tos: u8, ip_opts: &[u8], d: &[u8]) {
    if d.len() < 8 || csum_fold(csum_add(0, d)) != 0 {
        return;
    }
    match d[0] {
        8 => {
            if net.sysctl.icmp_echo_ignore_all.load() != 0 {
                return;
            }
            let is_mc_bc = net.is_broadcast(dst) || (dst >> 28) == 0xe;
            if is_mc_bc && net.sysctl.icmp_echo_ignore_broadcasts.load() != 0 {
                return;
            }
            // echo request: the reply is the request with type 0
            let mut r = vfs::vops::vec_from_slice(d);
            vfs::vops::vec_set(&mut r, 0, 0);
            vfs::vops::vec_set(&mut r, 2, 0);
            vfs::vops::vec_set(&mut r, 3, 0);
            let c = csum_fold(csum_add(0, &r));
            vfs::vops::slice_copy(&mut r.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
            let reply_src = if is_mc_bc {
                match i.first_addr() {
                    Some(a) => a,
                    None => 0,
                }
            } else {
                dst
            };
            let reply_opts = echo_ipv4_rr(ip_opts);
            let _ = output_opts_full(net, reply_src, src, PROTO_ICMP, &r, 64, 0, false, false, 0, true, &reply_opts);
        }
        0 => super::raw::ping_reply(net, src, dst, i.index, ttl, tos, ip_opts, d),
        5 => {
            if d.len() < 8 + 20 {
                return;
            }
            // ICMP Redirect (host/net)
            let ifname = i.name();
            if net.conf(&ifname, "forwarding") != 0 || net.conf("all", "forwarding") != 0 {
                return;
            }
            let accept = net.conf(&ifname, "accept_redirects") != 0 || net.conf("all", "accept_redirects") != 0;
            if !accept {
                return;
            }
            let gw = read_u32_be(d, 4);
            let q = &d[8..];
            if (q[0] >> 4) != 4 {
                return;
            }
            let qdst = read_u32_be(q, 16);
            if gw == 0 || (gw >> 24) == 127 || (gw >> 28) == 0xe || gw == 0xffff_ffff
                || qdst == 0 || (qdst >> 24) == 127 || (qdst >> 28) == 0xe || qdst == 0xffff_ffff
            {
                return;
            }
            let mut on_link = false;
            let mut src_on_link = false;
            {
                let addrs = i.addrs.lock_irqsave();
                let a_ref = addrs.borrow();
                let mut k = 0usize;
                while k < a_ref.len()
                    invariant
                        0 <= k <= a_ref@.len(),
                    decreases a_ref@.len() - k,
                {
                    let m = iface::mask(a_ref[k].prefix);
                    if (a_ref[k].addr & m) == (gw & m) {
                        on_link = true;
                    }
                    if (a_ref[k].addr & m) == (src & m) {
                        src_on_link = true;
                    }
                    k += 1;
                }
            }
            let is_cur_gw = match net.lookup_oif(qdst, 0) {
                Some((_, nh, _)) => nh == src || nh == 0,
                None => false,
            };
            if on_link && src_on_link && is_cur_gw {
                let r = Route { dst: qdst, prefix: 32, gw, ifindex: i.index, metric: 0, proto: 5, scope: 0, prefsrc: 0, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN };
                if net.add_route_opts(r, true, false).is_ok() {
                    super::netlink::notify_route4(net, &r, true);
                }
            }
        }
        3 => {
            if d.len() < 8 + 20 {
                return;
            }
            // destination unreachable: tell the socket the quoted packet came from
            let q = &d[8..];
            if let Some((ihl, qdst_u32, sport, dport, proto)) = parse_icmp_quoted_ports(q) {
                let qdst = inet::v4(qdst_u32);
                let err = match d[1] {
                    3 => super::ECONNREFUSED,
                    4 => super::EMSGSIZE,
                    _ => super::EHOSTUNREACH,
                };
                let info = if d[1] == 4 { read_u16_be(d, 6) as u32 } else { 0 };
                if d[1] == 4 && info >= 68 {
                    net.record_pmtu(read_u32_be(q, 16) as u128, true, info);
                    super::tcp::on_pmtu(net, qdst, info);
                }
                match proto {
                    PROTO_UDP => super::udp::error_icmp_ex(net, sport, qdst, dport, err, inet::v4(src), d[0], d[1], 2, info, ttl),
                    PROTO_TCP => {
                        if d[1] == 3 {
                            super::tcp::refused(net, sport, qdst, dport);
                        }
                    }
                    PROTO_ICMP => {
                        if q.len() >= 8 && ihl <= q.len() - 8 && q[ihl] == 8 {
                            let id = read_u16_be(q, ihl + 4);
                            super::raw::ping_error(net, id, qdst_u32, src, err, d[0], d[1], info, ttl, &q[ihl..min_usize(q.len(), ihl.saturating_add(64))]);
                        }
                    }
                    PROTO_IPIP | PROTO_IPV6 => {
                        if d[1] == 4 && info >= 68 {
                            let qsrc_u32 = read_u32_be(q, 12);
                            if let Some(tdev) = find_tunnel_iface_v4(net, proto, qdst_u32, qsrc_u32) {
                                if let Some(tdev_net) = tdev.net() {
                                    let offender_v4 = match tdev.first_addr() { Some(a) => a, None => qsrc_u32 };
                                    if proto == PROTO_IPIP {
                                        let im = info.saturating_sub(20);
                                        let inner_mtu = if im > 68 { im } else { 68 };
                                        if q.len() >= 20 && ihl <= q.len() - 20 {
                                            let inner = &q[ihl..];
                                            if (inner[0] >> 4) == 4 {
                                                let i_dst = read_u32_be(inner, 16);
                                                tdev_net.record_pmtu(i_dst as u128, true, inner_mtu);
                                                super::tcp::on_pmtu(&tdev_net, inet::v4(i_dst), inner_mtu);
                                                let i_ihl = ((inner[0] & 0x0f) as usize) * 4;
                                                if inner[9] == PROTO_ICMP && i_ihl >= 20 && inner.len() >= i_ihl + 8 && inner[i_ihl] == 8 {
                                                    let id = read_u16_be(inner, i_ihl + 4);
                                                    let q_end = min_usize(inner.len(), i_ihl.saturating_add(64));
                                                    super::raw::ping_error(&tdev_net, id, i_dst, offender_v4, super::EMSGSIZE, 3, 4, inner_mtu, ttl, &inner[i_ihl..q_end]);
                                                } else if inner[9] == PROTO_UDP && i_ihl >= 20 && inner.len() >= i_ihl + 4 {
                                                    let sport = read_u16_be(inner, i_ihl);
                                                    let dport = read_u16_be(inner, i_ihl + 2);
                                                    super::udp::error_icmp_ex(&tdev_net, sport, inet::v4(i_dst), dport, super::EMSGSIZE, inet::v4(offender_v4), 3, 4, 2, inner_mtu, ttl);
                                                }
                                            }
                                        }
                                    } else {
                                        let inner_mtu = info.saturating_sub(20);
                                        if inner_mtu >= 1280 && q.len() >= 40 && ihl <= q.len() - 40 {
                                            let inner = &q[ihl..];
                                            if (inner[0] >> 4) == 6 {
                                                let i_dst6 = read_u128_be(inner, 24);
                                                tdev_net.record_pmtu(i_dst6, false, inner_mtu);
                                                super::tcp::on_pmtu(&tdev_net, i_dst6, inner_mtu);
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        11 => {
            if d.len() < 8 + 20 {
                return;
            }
            let q = &d[8..];
            if let Some((ihl, qdst_u32, sport, dport, proto)) = parse_icmp_quoted_ports(q) {
                match proto {
                    PROTO_UDP => super::udp::error_icmp_ex(net, sport, inet::v4(qdst_u32), dport, super::EHOSTUNREACH, inet::v4(src), d[0], d[1], 2, 0, ttl),
                    PROTO_ICMP => {
                        if q.len() >= 8 && ihl <= q.len() - 8 && q[ihl] == 8 {
                            let id = read_u16_be(q, ihl + 4);
                            super::raw::ping_error(net, id, qdst_u32, src, super::EHOSTUNREACH, d[0], d[1], 0, ttl, &q[ihl..min_usize(q.len(), ihl.saturating_add(64))]);
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

/// icmp_send(): destination unreachable (`code`: 2 protocol, 3 port).
pub fn icmp_unreach(net: &NetNs, code: u8, orig: &[u8], to: u32) {
    if !icmp_global_allow(net) {
        return;
    }
    let mut r = vfs::vops::vec_from_slice(&[3u8, code, 0, 0, 0, 0, 0, 0]);
    vfs::vops::vec_extend_from_slice(&mut r, &orig[..min_usize(orig.len(), 548)]);
    let c = csum_fold(csum_add(0, &r));
    vfs::vops::slice_copy(&mut r.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
    let _ = output_opts_full(net, 0, to, PROTO_ICMP, &r, 64, 0xc0, false, false, 0, true, &[]);
}

pub fn send_igmp_report(net: &NetNs, ifindex: u32, group: u32, rec_type: u8, srcs: &[u32]) {
    let rep = build_igmpv3_report(group, rec_type, srcs);
    let _ = output_opts_full(net, 0, IGMPV3_ALL_MCR, PROTO_IGMP, &rep, 1, 0xc0, false, false, ifindex, false, &[0x94, 0x04, 0x00, 0x00]);
}

fn any_has_carrier(nics: &Vec<Shared<Iface>>) -> bool {
    let mut k = 0usize;
    while k < nics.len()
        decreases nics@.len() - k,
    {
        if nics[k].has_carrier() {
            return true;
        }
        k += 1;
    }
    false
}

fn find_static_nic(nics: &Vec<Shared<Iface>>) -> Option<Shared<Iface>> {
    let mut k = 0usize;
    while k < nics.len()
        decreases nics@.len() - k,
    {
        if nics[k].has_carrier() && nics[k].mtu.load() >= 68 {
            return Some(nics[k].clone());
        }
        k += 1;
    }
    let mut j = 0usize;
    while j < nics.len()
        decreases nics@.len() - j,
    {
        if nics[j].mtu.load() >= 68 {
            return Some(nics[j].clone());
        }
        j += 1;
    }
    None
}

fn collect_live_bootp_nics(nics: &Vec<Shared<Iface>>) -> Vec<Shared<Iface>> {
    let mut out = Vec::new();
    let mut k = 0usize;
    while k < nics.len()
        decreases nics@.len() - k,
    {
        if nics[k].has_carrier() && nics[k].mtu.load() >= 364 {
            out.push(nics[k].clone());
        }
        k += 1;
    }
    if out.is_empty() {
        let mut j = 0usize;
        while j < nics.len()
            decreases nics@.len() - j,
        {
            if nics[j].mtu.load() >= 364 {
                out.push(nics[j].clone());
            }
            j += 1;
        }
    }
    out
}

fn find_nic_by_index(nics: &Vec<Shared<Iface>>, idx: u32) -> Option<Shared<Iface>> {
    let mut k = 0usize;
    while k < nics.len()
        decreases nics@.len() - k,
    {
        if nics[k].index == idx {
            return Some(nics[k].clone());
        }
        k += 1;
    }
    None
}

fn apply_boot_ip_cfg(
    net: &NetNs,
    dev: &Iface,
    ip: u32,
    nmask: u32,
    gw: u32,
    srv: u32,
    host: &[u8],
    dom: &[u8],
    dns0: u32,
    dns1: u32,
    ntp0: u32,
    proto: &[u8],
    dev_mtu: u16,
) {
    let eff_mask = if nmask != 0 {
        nmask
    } else {
        match ipconfig::guess_classful_netmask(ip) {
            Some(m) => m,
            None => 0xffff_ff00,
        }
    };
    let prefix = ipconfig::netmask_to_prefix(eff_mask);
    if dev_mtu >= 68 {
        dev.mtu.store(dev_mtu as u32);
    }
    {
        let mut g = dev.addrs.lock_irqsave();
        g.clear();
        g.push(iface::IfAddr4 { addr: ip, prefix, label: String::new(), scope: 0 });
        dev.sync_addr4_hints(g.as_slice());
    }
    if gw != 0 {
        let _ = net.add_route_opts(Route {
            dst: 0, prefix: 0, gw, ifindex: dev.index, metric: 0,
            proto: 2, scope: 0, prefsrc: ip, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN,
        }, true, false);
    }
    if !host.is_empty() {
        if let Ok(hs) = vfs::vops::bytes_slice_to_utf8_string(host) {
            *crate::nsproxy::NsProxy::init().uts.hostname.lock_irqsave() = hs;
        }
    }
    if !dom.is_empty() {
        if let Ok(ds) = vfs::vops::bytes_slice_to_utf8_string(dom) {
            *crate::nsproxy::NsProxy::init().uts.domainname.lock_irqsave() = ds;
        }
    }
    *PNP_TEXT.lock_irqsave() = bytes_to_string_or_empty(ipconfig::format_proc_net_pnp(proto, dom, dns0, dns1, srv));
    *NTP_TEXT.lock_irqsave() = bytes_to_string_or_empty(ipconfig::format_proc_net_ntp_servers(ntp0));
}

fn send_udp_bootp(dev: &Iface, payload: &[u8]) {
    if payload.len() > 65535 - 28 {
        return;
    }
    let ulen = (8 + payload.len()) as u16;
    let mut udp = Vec::new();
    vfs::vops::vec_extend_from_slice(&mut udp, &vfs::vops::u16_to_be(68));
    vfs::vops::vec_extend_from_slice(&mut udp, &vfs::vops::u16_to_be(67));
    vfs::vops::vec_extend_from_slice(&mut udp, &vfs::vops::u16_to_be(ulen));
    vfs::vops::vec_extend_from_slice(&mut udp, &[0u8, 0u8]);
    vfs::vops::vec_extend_from_slice(&mut udp, payload);
    let csum = csum_fold(csum_add(pseudo(inet::v4(0), inet::v4(0xffff_ffff), PROTO_UDP, udp.len()), &udp));
    let csum = if csum == 0 { 0xffff } else { csum };
    vfs::vops::slice_copy(&mut udp.as_mut_slice()[6..8], &vfs::vops::u16_to_be(csum));
    let ip_pkt = build_ipv4_pkt(0, IP_ID.fetch_add(1), 0, 64, PROTO_UDP, 0, 0xffff_ffff, &udp);
    eth_send(dev, [0xff; 6], ETH_P_IP, &ip_pkt);
}

/// Kernel boot-time IP autoconfiguration (`net/ipv4/ipconfig.c`: `ip=`, `nfsaddrs=`, `dhcpclass=`, `carrier_timeout=`).
#[verifier::exec_allows_no_decreases_clause]
pub fn boot_ip_auto_config(cmdline: &str) {
    let cmd = ipconfig::parse_ipconfig_cmdline(cmdline.as_bytes());
    if !cmd.has_ip || cmd.mode == ipconfig::IP_MODE_OFF {
        return;
    }
    if cmd.vendor_truncated {
        log_line("IP-Config: dhcpclass= option truncated to 252 bytes");
    }
    let net = iface::init_ns();
    let dlen = min_usize(cmd.dev_len, cmd.dev_name.len());
    let req_dev = &cmd.dev_name[..dlen];
    let all_devs = net.all();
    let mut nics: Vec<Shared<Iface>> = Vec::new();
    let mut k = 0usize;
    while k < all_devs.len()
        invariant
            0 <= k <= all_devs@.len(),
    {
        let i = &all_devs[k];
        if !i.is_loopback()
            && (i.flags.load() & iface::IFF_NOARP) == 0
            && (req_dev.is_empty() || vfs::vops::bytes_eq(i.name().as_str().as_bytes(), req_dev))
        {
            if i.mtu.load() >= 364 {
                nics.push(i.clone());
            } else {
                log_line("DHCP/BOOTP: Ignoring device, MTU too small");
            }
        }
        k += 1;
    }
    if nics.is_empty() {
        log_line("IP-Config: No network devices available");
        return;
    }
    let hlen = min_usize(cmd.hostname_len, cmd.hostname.len());
    let dmlen = min_usize(cmd.domain_len, cmd.domain.len());
    if cmd.mode == ipconfig::IP_MODE_NONE {
        if hlen > 0 {
            if let Ok(h) = vfs::vops::bytes_slice_to_utf8_string(&cmd.hostname[..hlen]) {
                *crate::nsproxy::NsProxy::init().uts.hostname.lock_irqsave() = h;
            }
        }
        *PNP_TEXT.lock_irqsave() = bytes_to_string_or_empty(ipconfig::format_proc_net_pnp(b"none", b"", 0, 0, 0));
        *NTP_TEXT.lock_irqsave() = String::new();
        return;
    }
    let mut di = 0usize;
    while di < nics.len()
        invariant
            0 <= di <= nics@.len(),
    {
        nics[di].set_up(true);
        di += 1;
    }
    let max_wait_ms = if cmd.carrier_timeout_valid {
        let capped = if cmd.carrier_timeout_sec < 10 { cmd.carrier_timeout_sec } else { 10 };
        capped * 1000
    } else {
        1000
    };
    let mut waited = 0u32;
    while waited < max_wait_ms && !any_has_carrier(&nics)
        invariant
            waited <= max_wait_ms + 50,
            max_wait_ms <= 10_000,
    {
        crate::time::msleep(50);
        waited += 50;
    }

    if cmd.mode == ipconfig::IP_MODE_RARP {
        let configured_dev = if nics.len() == 1 {
            if let Some(dev) = find_static_nic(&nics) {
                apply_boot_ip_cfg(
                    &net, &dev, 0xc800_0000, 0xffff_ff00, 0, 0,
                    b"200.0.0.0", &[], 0, 0, 0, b"none", 0,
                );
                Some(dev.index)
            } else {
                None
            }
        } else {
            None
        };
        let mut ci = 0usize;
        while ci < nics.len()
            invariant 0 <= ci <= nics@.len(),
        {
            let keep = match configured_dev { Some(idx) => nics[ci].index == idx, None => false };
            if !keep {
                nics[ci].set_up(false);
            }
            ci += 1;
        }
        return;
    }
    if cmd.mode == ipconfig::IP_MODE_STATIC && nics.len() == 1 {
        let (rc, eff_mask) = ipconfig::validate_static_ipcfg(cmd.myaddr, cmd.netmask, cmd.gateway);
        if rc != 0 {
            log_line("IP-Config: Incomplete or invalid static IPv4 configuration");
            nics[0].set_up(false);
            return;
        }
        let Some(dev) = find_static_nic(&nics) else {
            log_line("IP-Config: No carrier or valid device for static configuration");
            nics[0].set_up(false);
            return;
        };
        apply_boot_ip_cfg(
            &net, &dev, cmd.myaddr, eff_mask, cmd.gateway, cmd.servaddr,
            &cmd.hostname[..hlen], &cmd.domain[..dmlen],
            cmd.dns0, cmd.dns1, cmd.ntp0, b"none", 0,
        );
        return;
    }

    // Dynamic DHCP / BOOTP / BOTH / ANY / RARP
    BOOTP_LISTENING.store(true);
    BOOTP_RX.lock_irqsave().clear();
    let vclen = min_usize(cmd.vendor_class_len, cmd.vendor_class.len());
    let cidlen = min_usize(cmd.client_id_len, cmd.client_id.len());
    let vcls = &cmd.vendor_class[..vclen];
    let cid = &cmd.client_id[..cidlen];
    let mut configured = false;

    let mut attempt = 0u16;
    while attempt < 4
        invariant
            attempt <= 4,
            hlen <= cmd.hostname@.len(),
            dmlen <= cmd.domain@.len(),
    {
        let live_nics = collect_live_bootp_nics(&nics);
        if live_nics.is_empty() {
            break;
        }
        let xid = 0x4156_4f53u32.wrapping_add((attempt as u32) * 0x101);
        let mut li = 0usize;
        while li < live_nics.len()
            invariant
                0 <= li <= live_nics@.len(),
                attempt < 4,
        {
            let d = &live_nics[li];
            let m = d.mac();
            let mtu = d.mtu.load();
            let msg_ty = if cmd.mode == ipconfig::IP_MODE_BOOTP { 0 } else { ipconfig::DHCPDISCOVER };
            let pkt = ipconfig::craft_bootp_dhcp_packet(msg_ty, xid, &m, 0, 0, 0, vcls, cmd.client_id_type, cid, attempt * 2, mtu);
            send_udp_bootp(d, &pkt);
            li += 1;
        }
        let mut poll = 0u32;
        while poll < 10
            invariant
                poll <= 10,
                attempt < 4,
                hlen <= cmd.hostname@.len(),
                dmlen <= cmd.domain@.len(),
        {
            drain_rx_now();
            loop
                invariant
                    attempt < 4,
                    poll < 10,
                    hlen <= cmd.hostname@.len(),
                    dmlen <= cmd.domain@.len(),
            {
                let Some((rx_if, rx_pay)) = BOOTP_RX.lock_irqsave().pop_front() else { break; };
                let Some(dev) = find_nic_by_index(&live_nics, rx_if) else { continue; };
                let mac = dev.mac();
                let Some(rep) = ipconfig::parse_bootp_dhcp_reply(&rx_pay, xid, &mac) else { continue; };
                if cmd.mode != ipconfig::IP_MODE_BOOTP && rep.msg_type == ipconfig::DHCPOFFER {
                    let req = ipconfig::craft_bootp_dhcp_packet(
                        ipconfig::DHCPREQUEST, xid, &mac, 0, rep.yiaddr, rep.server_id,
                        vcls, cmd.client_id_type, cid, attempt * 2, dev.mtu.load(),
                    );
                    send_udp_bootp(&dev, &req);
                    continue;
                }
                if cmd.mode != ipconfig::IP_MODE_BOOTP && rep.msg_type == ipconfig::DHCPNAK {
                    continue;
                }
                let final_ip = if rep.yiaddr != 0 { rep.yiaddr } else { cmd.myaddr };
                if final_ip == 0 {
                    continue;
                }
                let mask = if cmd.netmask != 0 { cmd.netmask } else { rep.subnet_mask };
                let gw = if cmd.gateway != 0 {
                    cmd.gateway
                } else if rep.router != 0 {
                    rep.router
                } else {
                    rep.giaddr
                };
                let srv = if cmd.servaddr != 0 { cmd.servaddr } else if rep.siaddr != 0 { rep.siaddr } else { rep.server_id };
                let dns0 = if cmd.dns0 != 0 { cmd.dns0 } else { rep.dns0 };
                let dns1 = if cmd.dns1 != 0 { cmd.dns1 } else { rep.dns1 };
                let ntp0 = if cmd.ntp0 != 0 { cmd.ntp0 } else { rep.ntp0 };
                let r_hlen = min_usize(rep.hostname_len, rep.hostname.len());
                let r_dmlen = min_usize(rep.domain_len, rep.domain.len());
                let host = if hlen > 0 { &cmd.hostname[..hlen] } else { &rep.hostname[..r_hlen] };
                let dom = if dmlen > 0 { &cmd.domain[..dmlen] } else { &rep.domain[..r_dmlen] };
                let pstr: &[u8] = if cmd.mode == ipconfig::IP_MODE_BOOTP || rep.msg_type == 0 { b"bootp" } else { b"dhcp" };
                apply_boot_ip_cfg(&net, &dev, final_ip, mask, gw, srv, host, dom, dns0, dns1, ntp0, pstr, rep.mtu);
                let mut ci = 0usize;
                while ci < nics.len()
                    invariant 0 <= ci <= nics@.len(),
                {
                    if nics[ci].index != dev.index {
                        nics[ci].set_up(false);
                    }
                    ci += 1;
                }
                configured = true;
                break;
            }
            if configured {
                break;
            }
            crate::time::msleep(50);
            poll += 1;
        }
        if configured {
            break;
        }
        attempt += 1;
    }
    BOOTP_LISTENING.store(false);
    if !configured {
        let mut keep_idx: Option<u32> = None;
        if cmd.myaddr != 0 && cmd.mode == ipconfig::IP_MODE_STATIC && nics.len() == 1 {
            let (rc, eff_mask) = ipconfig::validate_static_ipcfg(cmd.myaddr, cmd.netmask, cmd.gateway);
            if rc == 0 {
                if let Some(dev) = find_static_nic(&nics) {
                    apply_boot_ip_cfg(
                        &net, &dev, cmd.myaddr, eff_mask, cmd.gateway, cmd.servaddr,
                        &cmd.hostname[..hlen], &cmd.domain[..dmlen],
                        cmd.dns0, cmd.dns1, cmd.ntp0, b"none", 0,
                    );
                    keep_idx = Some(dev.index);
                }
            }
        }
        let mut ci = 0usize;
        while ci < nics.len()
            invariant 0 <= ci <= nics@.len(),
        {
            let keep = match keep_idx { Some(id) => nics[ci].index == id, None => false };
            if !keep {
                nics[ci].set_up(false);
            }
            ci += 1;
        }
    }
}

} // verus!
