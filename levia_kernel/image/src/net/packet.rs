// SPDX-License-Identifier: Apache-2.0
//! AF_PACKET: net/packet/af_packet.c. A socket bound to a protocol (or
//! ETH_P_ALL) and, optionally, one interface gets a copy of every frame that
//! passes -- received, or sent (PACKET_OUTGOING) -- in its namespace; SOCK_RAW
//! with the link header, SOCK_DGRAM without. It sends whole frames
//! (SOCK_RAW) or payloads the device heads (SOCK_DGRAM).
//!
//! The ring options (PACKET_RX_RING / TX_RING, versions 1-3, PACKET_RESERVE)
//! make packet_set_ring()'s checks and keep the geometry, but no ring is
//! mapped: frames go to the socket's queue, and mmap() of a packet socket
//! fails (bug M7-4, with fanout).
extern crate alloc;

use super::iface::Iface;
use super::*;
use crate::usermm::Frame;
use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::{LockInv, SpinLock};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::packet::*;

verus! {

pub struct State {
    pub proto: u16,      // network order, as sll_protocol
    pub ifindex: u32,    // 0: every interface
    pub running: bool,   // a protocol hook is registered
    pub version: u32,
    pub reserve: u32,
    pub vnet: bool,
    pub rx_ring: Option<Ring>,
    pub tx_ring: Option<Ring>,
    pub rx_frames: Option<Arc<Vec<Shared<Frame>>>>,
    pub tx_frames: Option<Arc<Vec<Shared<Frame>>>>,
    pub rx_head: u32,
    pub tx_head: u32,
    pub rx_poll_cursor: u32,
    pub flags: u32,      // AUXDATA, ORIGDEV, LOSS, IGNORE_OUTGOING, QDISC_BYPASS, TX_HAS_OFF by bit
    pub timestamp: i32,
    pub copy_thresh: i32,
    pub fanout_val: u32,
    pub packets: u32,
    pub drops: u32,
    pub mc: Vec<(u32, u16, Vec<u8>)>,
}

pub(crate) struct PacketInv;
impl LockInv<State> for PacketInv {
    open spec fn inv(v: &State) -> bool {
        v.version <= TPACKET_V3
            && v.reserve <= (i32::MAX as u32)
            && (v.rx_ring.is_some() ==> (
                v.rx_frames.is_some()
                && spec_ring_valid(v.rx_ring.unwrap(), v.version, v.reserve)
                && 1 <= v.rx_frames.unwrap()@.len() <= RING_MAX_PAGES
                && (v.rx_ring.unwrap().block_size as u64) * (v.rx_ring.unwrap().block_nr as u64)
                    == (v.rx_frames.unwrap()@.len() as u64) * 4096u64
            ))
            && (v.tx_ring.is_some() ==> (
                v.tx_frames.is_some()
                && spec_ring_valid(v.tx_ring.unwrap(), v.version, v.reserve)
                && 1 <= v.tx_frames.unwrap()@.len() <= RING_MAX_PAGES
                && (v.tx_ring.unwrap().block_size as u64) * (v.tx_ring.unwrap().block_nr as u64)
                    == (v.tx_frames.unwrap()@.len() as u64) * 4096u64
            ))
    }
}

pub struct Packet {
    common: Common,
    ty: u32,
    st: SpinLock<State, PacketInv>,
    rx: SpinLock<VecDeque<(Vec<u8>, [u8; SOCKADDR_LL])>>,
    rx_bytes: AtomicUsizeCell,
    rx_seq: AtomicU32Cell,
    #[allow(dead_code)]
    me: WeakShared<Packet>,
    id: u64,
}

exec static PKT_CLASS: LockClass = LockClass::new("packet_sock");
exec static PKTQ_CLASS: LockClass = LockClass::new("packet_rxq");
exec static TABLE_CLASS: LockClass = LockClass::new("packet_table");
exec static TABLE: SpinLock<Vec<WeakShared<Packet>>> = SpinLock::new(&TABLE_CLASS, Vec::new());
pub(super) exec static PKT_NONEMPTY: AtomicBoolCell = AtomicBoolCell::new(false);
exec static PKT_IFACE_MASK: AtomicU64Cell = AtomicU64Cell::new(0);
pub(super) exec static PKT_LO_IPV4: AtomicBoolCell = AtomicBoolCell::new(false);
pub(super) exec static PKT_LO_IPV6: AtomicBoolCell = AtomicBoolCell::new(false);
exec static FANOUT_RR: AtomicU32Cell = AtomicU32Cell::new(0);

/// packet_create(): CAP_NET_RAW over the namespace, then the type.
pub fn create(ty: u32, proto: u32) -> Result<super::SocketHandle, i32> {
    let net = crate::nsproxy::current().net;
    if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_RAW) { return Err(EPERM); }
    if ty != SOCK_DGRAM && ty != SOCK_RAW { return Err(ESOCKTNOSUPPORT); } // SOCK_PACKET is not built
    let p = proto as u16;
    let s = Shared::new_cyclic(|me| {
        let id = me.id();
        Packet {
            common: Common::with_ns(net),
            ty,
            me,
            id,
            rx_bytes: AtomicUsizeCell::new(0),
            rx_seq: AtomicU32Cell::new(1),
            rx: SpinLock::new(&PKTQ_CLASS, VecDeque::new()),
            st: SpinLock::new_inv(&PKT_CLASS, State {
                proto: p,
                ifindex: 0,
                running: p != 0,
                version: TPACKET_V1,
                reserve: 0,
                vnet: false,
                rx_ring: None,
                tx_ring: None,
                rx_frames: None,
                tx_frames: None,
                rx_head: 0,
                tx_head: 0,
                rx_poll_cursor: 0,
                flags: 0,
                timestamp: 0,
                copy_thresh: 0,
                fanout_val: 0,
                packets: 0,
                drops: 0,
                mc: Vec::new(),
            }),
        }
    });
    TABLE.lock_irqsave().push(Shared::downgrade(&s));
    recompute_pkt_masks();
    Ok(super::SocketHandle::Packet(s))
}

fn all() -> Vec<Shared<Packet>> {
    let mut t = TABLE.lock_irqsave();
    let mut old = vfs::vops::mem_replace(&mut *t, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(w) = old.pop() { rev.push(w); }
    }
    let mut out = Vec::new();
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(w) = rev.pop() {
            if w.strong_count() > 0 {
                if let Some(p) = w.upgrade() { out.push(p); }
                t.push(w);
            }
        }
    }
    if t.is_empty() { PKT_NONEMPTY.store(false); }
    out
}

fn recompute_pkt_masks() {
    let socks = all();
    let eth_p_all_be = vfs::vops::u16_from_le(vfs::vops::u16_to_be(ETH_P_ALL));
    let eth_p_ip_be = vfs::vops::u16_from_le(vfs::vops::u16_to_be(0x0800u16));
    let eth_p_ipv6_be = vfs::vops::u16_from_le(vfs::vops::u16_to_be(0x86ddu16));
    let mut mask: u64 = 0;
    let mut lo4 = false;
    let mut lo6 = false;
    let mut i: usize = 0;
    while i < socks.len()
        invariant 0 <= i <= socks@.len(),
        decreases socks@.len() - i,
    {
        let st = socks[i].st.lock_irqsave_inv();
        let sref = st.borrow();
        if sref.running {
            let idx = sref.ifindex;
            if idx == 0 || idx >= 64 {
                mask |= 1u64;
            } else {
                mask |= 1u64 << (idx as u64);
            }
            if idx == 0 || idx == 1 {
                if sref.proto == eth_p_all_be || sref.proto == eth_p_ip_be {
                    lo4 = true;
                }
                if sref.proto == eth_p_all_be || sref.proto == eth_p_ipv6_be {
                    lo6 = true;
                }
            }
        }
        st.unlock();
        i += 1;
    }
    PKT_IFACE_MASK.store(mask);
    PKT_LO_IPV4.store(lo4);
    PKT_LO_IPV6.store(lo6);
    PKT_NONEMPTY.store(!socks.is_empty());
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(super) fn wants_lo_pkt(p: &[u8]) -> bool {
    if !PKT_NONEMPTY.load_relaxed() {
        return false;
    }
    if p.is_empty() {
        return true;
    }
    let ver = p[0] >> 4;
    if ver == 4 {
        PKT_LO_IPV4.load_relaxed()
    } else if ver == 6 {
        PKT_LO_IPV6.load_relaxed()
    } else {
        true
    }
}

fn ring_write_slice(frames: &[Shared<Frame>], mut byte_off: usize, mut data: &[u8])
    requires
        1 <= frames@.len() && frames@.len() <= RING_MAX_PAGES,
        byte_off + data@.len() <= frames@.len() * RING_PAGE,
{
    while !data.is_empty()
        invariant
            1 <= frames@.len() && frames@.len() <= RING_MAX_PAGES,
            byte_off + data@.len() <= frames@.len() * RING_PAGE,
        decreases data@.len(),
    {
        let (pg, in_pg, take) = ring_write_step(byte_off, data.len(), frames.len());
        frames[pg].write_bytes(in_pg, &data[..take]);
        byte_off += take;
        data = &data[take..];
    }
}

/// dev_queue_xmit_nit() and __netif_receive_skb()'s ptype walk: a copy of
/// an ethernet frame for every packet socket that wants it.
pub fn tap(i: &Iface, f: &[u8], kind: u8) {
    if !PKT_NONEMPTY.load_relaxed() { return; }
    let idx_bit = if i.index < 64 { 1u64 << (i.index as u64) } else { 0u64 };
    if (PKT_IFACE_MASK.load_relaxed() & (1u64 | idx_bit)) == 0 { return; }
    if f.len() < 14 { return; }
    let ethertype = [f[12], f[13]];
    let proto = vfs::vops::u16_from_le(ethertype); // as sll_protocol holds it
    let eth_p_all_be = vfs::vops::u16_from_le(vfs::vops::u16_to_be(ETH_P_ALL));
    let ns_id = i.ns_id.load();
    let mut fanout_groups: Vec<(u32, Vec<(Shared<Packet>, Vec<u8>)>)> = Vec::new();
    let mut direct: Vec<(Shared<Packet>, Vec<u8>)> = Vec::new();
    let socks = all();
    let mut si: usize = 0;
    while si < socks.len()
        invariant
            f@.len() >= 14,
            0 <= si <= socks@.len(),
        decreases socks@.len() - si,
    {
        let s = socks[si].clone();
        si += 1;
        if s.common.ns.id != ns_id { continue; }
        let (want, vnet, fanout_val) = {
            let st = s.st.lock_irqsave_inv();
            let sref = st.borrow();
            let want = sref.running && (sref.ifindex == 0 || sref.ifindex == i.index)
                && (sref.proto == eth_p_all_be || sref.proto == proto)
                && !(kind == PACKET_OUTGOING && sref.flags & (1 << 23) != 0);
            let res = (want, sref.vnet, sref.fanout_val);
            st.unlock();
            res
        };
        if !want { continue; }
        let body = if s.ty == SOCK_DGRAM { &f[14..] } else { f };
        let Some(keep) = s.common.run_filter(body, proto, i.index) else { continue };
        let mut d = Vec::new();
        if vnet { vfs::vops::vec_extend_from_slice(&mut d, &[0; VNET_HDR]); }
        vfs::vops::vec_extend_from_slice(&mut d, &body[..keep]);
        if fanout_val != 0 {
            let mut old = vfs::vops::mem_replace(&mut fanout_groups, Vec::new());
            let mut rev = Vec::new();
            while !old.is_empty()
                decreases old@.len(),
            {
                if let Some(x) = old.pop() { rev.push(x); }
            }
            let mut added = false;
            let mut item_opt = Some((s, d));
            while !rev.is_empty()
                decreases rev@.len(),
            {
                if let Some((fv, mut grp)) = rev.pop() {
                    if !added && (fv & 0xffff) == (fanout_val & 0xffff) {
                        if let Some(it) = item_opt.take() { grp.push(it); }
                        added = true;
                    }
                    fanout_groups.push((fv, grp));
                }
            }
            if !added {
                if let Some(it) = item_opt.take() {
                    let mut nv = Vec::new();
                    nv.push(it);
                    fanout_groups.push((fanout_val, nv));
                }
            }
        } else {
            direct.push((s, d));
        }
    }
    let mut rev_fg = Vec::new();
    while !fanout_groups.is_empty()
        decreases fanout_groups@.len(),
    {
        if let Some(x) = fanout_groups.pop() { rev_fg.push(x); }
    }
    while !rev_fg.is_empty()
        decreases rev_fg@.len(),
    {
        let Some((fv, mut grp)) = rev_fg.pop() else { break; };
        if grp.is_empty() { continue; }
        let mode = ((fv >> 16) & 0xff) as u8;
        let idx = if mode == PACKET_FANOUT_ROLLOVER {
            let mut chosen = 0usize;
            let mut k: usize = 0;
            while k < grp.len()
                decreases grp@.len() - k,
            {
                let s = &grp[k].0;
                if (s.rx_bytes.load() as u32) < s.common.rcvbuf.load() {
                    chosen = k;
                    break;
                }
                k += 1;
            }
            chosen
        } else {
            let hash = super::iface::fq_codel_flow_hash(f, 0x10000) as u32;
            let rr = FANOUT_RR.fetch_add(1);
            select_fanout_idx(mode, grp.len(), hash, rr, 0, crate::time::now_ns() as u32)
        };
        let mut cur = grp.len();
        while !grp.is_empty()
            invariant
                cur == grp@.len(),
            decreases grp@.len(),
        {
            if let Some(item) = grp.pop() {
                cur -= 1;
                if cur == idx {
                    direct.push(item);
                    break;
                }
            }
        }
    }
    let src = &f[6..12];
    let sll_addr = sll_bytes(proto, i.index, i.is_loopback(), kind, src);
    let mut rev_d = Vec::new();
    while !direct.is_empty()
        decreases direct@.len(),
    {
        if let Some(x) = direct.pop() { rev_d.push(x); }
    }
    while !rev_d.is_empty()
        decreases rev_d@.len(),
    {
        let Some((s, d)) = rev_d.pop() else { break; };
        let has_ring = {
            let st = s.st.lock_irqsave_inv();
            let hr = st.borrow().rx_ring.is_some();
            st.unlock();
            hr
        };
        if has_ring {
            let now_ns = crate::time::realtime_ns();
            let sec = (now_ns / 1_000_000_000) as u32;
            let nsec = (now_ns % 1_000_000_000) as u32;
            let mut st = s.st.lock_irqsave_inv();
            let sref = st.borrow_mut();
            sref.packets = sref.packets.wrapping_add(1);
            let (ring, frames, version, reserve) = match (sref.rx_ring, &sref.rx_frames) {
                (Some(r), Some(fr)) => (r, fr.clone(), sref.version, sref.reserve),
                _ => {
                    st.unlock();
                    continue;
                }
            };
            let nslots = if version == TPACKET_V3 { ring.block_nr } else { ring.frame_nr };
            if nslots == 0 {
                sref.drops = sref.drops.wrapping_add(1);
                st.unlock();
                continue;
            }
            let idx = sref.rx_head % nslots;
            let slot_off = ring_slot_off(ring, version, idx, reserve, frames.len());
            if version == TPACKET_V3 {
                let (upg, uoff) = ring_u32_loc(slot_off + 8, frames.len());
                let status = frames[upg].load_u32_acquire(uoff);
                if status & 1 != 0 {
                    sref.drops = sref.drops.wrapping_add(1);
                    st.unlock();
                    continue;
                }
                let Some((first_pkt, macoff, snaplen, mac_rel, net_rel)) =
                    v3_frame_layout(ring, reserve, slot_off, d.len(), s.ty == SOCK_RAW, frames.len()) else {
                        sref.drops = sref.drops.wrapping_add(1);
                        st.unlock();
                        continue;
                    };
                let hdr_len = 48usize;
                let seq = s.rx_seq.fetch_add(1) as u64;
                let mut pkt3 = [0u8; 48];
                vfs::vops::slice_copy(&mut pkt3[4..8], &vfs::vops::u32_to_le(sec));
                vfs::vops::slice_copy(&mut pkt3[8..12], &vfs::vops::u32_to_le(nsec));
                vfs::vops::slice_copy(&mut pkt3[12..16], &vfs::vops::u32_to_le(snaplen as u32));
                vfs::vops::slice_copy(&mut pkt3[16..20], &vfs::vops::u32_to_le(d.len() as u32));
                vfs::vops::slice_copy(&mut pkt3[20..24], &vfs::vops::u32_to_le(1u32));
                vfs::vops::slice_copy(&mut pkt3[24..26], &vfs::vops::u16_to_le(mac_rel));
                vfs::vops::slice_copy(&mut pkt3[26..28], &vfs::vops::u16_to_le(net_rel));
                ring_write_slice(&frames, slot_off + first_pkt, &pkt3);
                ring_write_slice(&frames, slot_off + first_pkt + hdr_len, &sll_addr);
                ring_write_slice(&frames, slot_off + macoff, &d[..snaplen]);
                let mut blk = [0u8; 48];
                vfs::vops::slice_copy(&mut blk[0..4], &vfs::vops::u32_to_le(1u32)); // version
                vfs::vops::slice_copy(&mut blk[4..8], &vfs::vops::u32_to_le(BLK_HDR_LEN as u32)); // offset_to_priv
                vfs::vops::slice_copy(&mut blk[12..16], &vfs::vops::u32_to_le(1u32)); // num_pkts = 1
                vfs::vops::slice_copy(&mut blk[16..20], &vfs::vops::u32_to_le(first_pkt as u32)); // offset_to_first_pkt
                vfs::vops::slice_copy(&mut blk[20..24], &vfs::vops::u32_to_le((macoff + snaplen) as u32)); // blk_len
                vfs::vops::slice_copy(&mut blk[24..32], &vfs::vops::u64_to_le(seq));
                vfs::vops::slice_copy(&mut blk[32..36], &vfs::vops::u32_to_le(sec));
                vfs::vops::slice_copy(&mut blk[36..40], &vfs::vops::u32_to_le(nsec));
                vfs::vops::slice_copy(&mut blk[40..44], &vfs::vops::u32_to_le(sec));
                vfs::vops::slice_copy(&mut blk[44..48], &vfs::vops::u32_to_le(nsec));
                ring_write_slice(&frames, slot_off, &blk);
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DmbIshst, 0);
                frames[upg].store_u32_release(uoff, 1);
            } else {
                let (upg, uoff) = ring_u32_loc(slot_off, frames.len());
                let status = frames[upg].load_u32_acquire(uoff);
                if status & 1 != 0 {
                    sref.drops = sref.drops.wrapping_add(1);
                    st.unlock();
                    continue;
                }
                let Some((hdr_len, macoff, snaplen, netoff)) =
                    v12_frame_layout(ring, version, reserve, slot_off, d.len(), s.ty == SOCK_RAW, frames.len()) else {
                        sref.drops = sref.drops.wrapping_add(1);
                        st.unlock();
                        continue;
                    };
                let mut hdr = [0u8; 32];
                if version == TPACKET_V1 {
                    vfs::vops::slice_copy(&mut hdr[8..12], &vfs::vops::u32_to_le(d.len() as u32));
                    vfs::vops::slice_copy(&mut hdr[12..16], &vfs::vops::u32_to_le(snaplen as u32));
                    vfs::vops::slice_copy(&mut hdr[16..18], &vfs::vops::u16_to_le(macoff as u16));
                    vfs::vops::slice_copy(&mut hdr[18..20], &vfs::vops::u16_to_le(netoff));
                    vfs::vops::slice_copy(&mut hdr[20..24], &vfs::vops::u32_to_le(sec));
                    vfs::vops::slice_copy(&mut hdr[24..28], &vfs::vops::u32_to_le(nsec / 1000));
                } else {
                    vfs::vops::slice_copy(&mut hdr[4..8], &vfs::vops::u32_to_le(d.len() as u32));
                    vfs::vops::slice_copy(&mut hdr[8..12], &vfs::vops::u32_to_le(snaplen as u32));
                    vfs::vops::slice_copy(&mut hdr[12..14], &vfs::vops::u16_to_le(macoff as u16));
                    vfs::vops::slice_copy(&mut hdr[14..16], &vfs::vops::u16_to_le(netoff));
                    vfs::vops::slice_copy(&mut hdr[16..20], &vfs::vops::u32_to_le(sec));
                    vfs::vops::slice_copy(&mut hdr[20..24], &vfs::vops::u32_to_le(nsec));
                }
                ring_write_slice(&frames, slot_off + 4, &hdr[4..]);
                ring_write_slice(&frames, slot_off + hdr_len, &sll_addr);
                ring_write_slice(&frames, slot_off + macoff, &d[..snaplen]);
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DmbIshst, 0);
                frames[upg].store_u32_release(uoff, 1);
            }
            sref.rx_head = (idx + 1) % nslots;
            st.unlock();
            s.common.wake();
            continue;
        }

        let limit = s.common.rcvbuf.load() as usize;
        let cur_rx = s.rx_bytes.load();
        let ok = cur_rx <= limit && d.len() <= limit - cur_rx;
        {
            let mut st = s.st.lock_irqsave_inv();
            let sref = st.borrow_mut();
            sref.packets = sref.packets.wrapping_add(1);
            if !ok { sref.drops = sref.drops.wrapping_add(1); }
            st.unlock();
        }
        if !ok { continue; }
        s.rx_bytes.fetch_add(d.len());
        s.rx.lock_irqsave().push_back((d, sll_addr));
        s.common.wake();
    }
}

/// The same, for a sender that has only a plain reference.
pub fn tap_iface(i: &Iface, f: &[u8], kind: u8) { tap(i, f, kind) }

pub fn mmap_frames(sk: &super::SocketHandle, off: u64, len: u64) -> Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize), i32> {
    if sk.family() != AF_PACKET || off % 4096 != 0 || len == 0 { return Err(ENODEV); }
    let sk_cookie = sk.common().cookie;
    let socks = all();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let p = &socks[si];
        if p.common.cookie == sk_cookie {
            let st = p.st.lock_irqsave_inv();
            let mut combined: Vec<Shared<Frame>> = Vec::new();
            if let Some(rf) = &st.borrow().rx_frames {
                let mut k: usize = 0;
                while k < rf.len()
                    invariant 0 <= k <= rf@.len(),
                    decreases rf@.len() - k,
                {
                    combined.push(rf[k].clone());
                    k += 1;
                }
            }
            if let Some(tf) = &st.borrow().tx_frames {
                let mut k: usize = 0;
                while k < tf.len()
                    invariant 0 <= k <= tf@.len(),
                    decreases tf@.len() - k,
                {
                    combined.push(tf[k].clone());
                    k += 1;
                }
            }
            st.unlock();
            if combined.is_empty() { return Err(EINVAL); }
            let start_pg = (off / 4096) as usize;
            let Some(total) = (combined.len() as u64).checked_mul(4096) else { return Err(EINVAL); };
            if off > total || len > total - off { return Err(EINVAL); }
            let mut sliced_vec = Vec::new();
            let mut k = start_pg;
            while k < combined.len()
                invariant k <= combined@.len() || k >= combined@.len(),
                decreases combined@.len() - k,
            {
                sliced_vec.push(combined[k].clone());
                k += 1;
            }
            return Ok(("[socket:packet]", Arc::new(sliced_vec), 0));
        }
        si += 1;
    }
    Err(ENODEV)
}

fn state_is_busy(st: &State) -> (res: bool)
    ensures
        res == (st.rx_ring.is_some() || st.tx_ring.is_some()),
{
    st.rx_ring.is_some() || st.tx_ring.is_some()
}

impl Packet {
    /// packet_set_ring()'s checks + physical ring buffer allocation for mmap.
    fn set_ring(&self, v: &[u8], tx: bool) -> Result<(), i32> {
        let mut st = self.st.lock_irqsave_inv();
        let (existing, cur_ver, cur_res) = {
            let sref = st.borrow();
            (if tx { sref.tx_ring } else { sref.rx_ring }, sref.version, sref.reserve)
        };
        let parsed = match validate_ring_req(v, cur_ver, cur_res, tx) {
            Ok(p) => p,
            Err(e) => {
                st.unlock();
                return Err(e);
            }
        };
        match parsed {
            Some((ring, pages)) => {
                if existing.is_some() {
                    st.unlock();
                    return Err(EBUSY);
                }
                let mut frames = Vec::new();
                let mut k: usize = 0;
                let mut oom = false;
                while k < pages
                    invariant
                        0 <= k <= pages,
                        !oom ==> frames@.len() == k,
                    decreases pages - k,
                {
                    let Some(fr) = Frame::new_zeroed() else {
                        oom = true;
                        break;
                    };
                    frames.push(Shared::new(fr));
                    k += 1;
                }
                if oom {
                    st.unlock();
                    return Err(ENOMEM);
                }
                let af = Arc::new(frames);
                if af.len() != pages {
                    st.unlock();
                    return Err(ENOMEM);
                }
                let sref = st.borrow_mut();
                if tx {
                    sref.tx_frames = Some(af);
                    sref.tx_head = 0;
                    sref.tx_ring = Some(ring);
                } else {
                    sref.rx_frames = Some(af);
                    sref.rx_head = 0;
                    sref.rx_poll_cursor = 0;
                    sref.rx_ring = Some(ring);
                }
            }
            None => {
                let sref = st.borrow_mut();
                if tx {
                    sref.tx_ring = None;
                    sref.tx_frames = None;
                    sref.tx_head = 0;
                } else {
                    sref.rx_ring = None;
                    sref.rx_frames = None;
                    sref.rx_head = 0;
                    sref.rx_poll_cursor = 0;
                }
            }
        }
        st.unlock();
        Ok(())
    }
}

impl Socket for Packet {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_PACKET }
    fn sock_type(&self) -> u32 { self.ty }
    fn protocol(&self) -> u32 {
        let st = self.st.lock_irqsave_inv();
        let p = st.borrow().proto as u32;
        st.unlock();
        p
    }

    /// packet_bind() / packet_do_bind().
    fn bind(&self, a: &[u8]) -> Result<(), i32> {
        if a.len() < SOCKADDR_LL { return Err(EINVAL); }
        if vfs::vops::u16_from_le([a[0], a[1]]) != AF_PACKET { return Err(EINVAL); }
        let proto = vfs::vops::u16_from_le([a[2], a[3]]);
        let ifindex = vfs::vops::i32_from_le([a[4], a[5], a[6], a[7]]);
        let dev = if ifindex != 0 {
            match self.common.ns.by_index(ifindex as u32) { Some(d) => Some(d), None => return Err(ENODEV) }
        } else {
            None
        };
        let mut st = self.st.lock_irqsave_inv();
        let sref = st.borrow_mut();
        let proto = if proto != 0 { proto } else { sref.proto };
        sref.proto = proto;
        sref.ifindex = max_i32(ifindex, 0) as u32;
        if proto == 0 {
            sref.running = false;
            st.unlock();
            recompute_pkt_masks();
            return Ok(());
        }
        let dev_up = match &dev { Some(d) => d.up(), None => true };
        if dev_up { sref.running = true; } else {
            sref.running = false;
            self.common.err.store(ENETDOWN);
        }
        st.unlock();
        recompute_pkt_masks();
        Ok(())
    }

    /// packet_snd().
    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, _nb: bool, _r: Vec<Shared<crate::process::File>>) -> Result<usize, i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        if data.is_empty() {
            let (ifidx, ring, frames, ver, reserve, mut head) = {
                let st = self.st.lock_irqsave_inv();
                let sref = st.borrow();
                let res = match (sref.tx_ring, &sref.tx_frames) {
                    (Some(r), Some(fr)) => Some((sref.ifindex, r, fr.clone(), sref.version, sref.reserve, sref.tx_head)),
                    _ => None,
                };
                st.unlock();
                match res {
                    Some(v) => v,
                    None => return Ok(0),
                }
            };
            let Some(dev) = self.common.ns.by_index(ifidx) else { return Err(ENXIO); };
            if !dev.up() { return Err(ENETDOWN); }
            let nslots = if ver == TPACKET_V3 { ring.block_nr } else { ring.frame_nr };
            let total_bytes = frames.len() * 4096;
            let mut sent_bytes = 0usize;
            let mut slot_step: u32 = 0;
            while slot_step < nslots
                invariant
                    spec_ring_valid(ring, ver, reserve),
                    1 <= frames@.len() && frames@.len() <= RING_MAX_PAGES,
                    (ring.block_size as u64) * (ring.block_nr as u64) == (frames@.len() as u64) * 4096u64,
                    ver == TPACKET_V3 ==> nslots == ring.block_nr,
                    ver != TPACKET_V3 ==> nslots == ring.frame_nr,
                    nslots > 0,
                    total_bytes == frames@.len() * 4096,
                    slot_step <= nslots,
                decreases nslots - slot_step,
            {
                let idx = head % nslots;
                let slot_off = ring_slot_off(ring, ver, idx, reserve, frames.len());
                let (upg, uoff) = ring_u32_loc(slot_off, frames.len());
                let status = frames[upg].load_u32_acquire(uoff);
                if status & 1 == 0 { break; }
                let (lpg, loff) = ring_u32_loc(slot_off + if ver == TPACKET_V1 { 8 } else { 4 }, frames.len());
                let flen = frames[lpg].load_u32_acquire(loff);
                if let Some((start, end)) = tpacket_tx_bounds(ring, ver, slot_off, flen, total_bytes) {
                    if start <= end && end <= total_bytes {
                        let mut buf = vfs::vops::vec_zeroed(end - start);
                        let mut k: usize = 0;
                        while k < buf.len()
                            invariant
                                0 <= k <= buf@.len(),
                                buf@.len() == end - start,
                                start <= end <= total_bytes,
                                total_bytes == frames@.len() * 4096,
                                1 <= frames@.len() && frames@.len() <= RING_MAX_PAGES,
                            decreases buf@.len() - k,
                        {
                            let byte_pos = start + k;
                            let aligned_pos = byte_pos & !3usize;
                            proof {
                                assert((byte_pos & !3usize) % 4usize == 0usize && (byte_pos & !3usize) <= byte_pos) by (bit_vector)
                                    requires aligned_pos == (byte_pos & !3usize);
                                assert((byte_pos & 3usize) <= 3usize) by (bit_vector);
                                assert((aligned_pos as int) + 4 <= (total_bytes as int)) by (nonlinear_arith)
                                    requires
                                        aligned_pos < total_bytes,
                                        aligned_pos % 4 == 0,
                                        total_bytes == frames@.len() * 4096;
                            }
                            let (pg, off) = ring_u32_loc(aligned_pos, frames.len());
                            let shift = ((byte_pos & 3usize) * 8usize) as u32;
                            let b = ((frames[pg].load_u32_acquire(off) >> shift) & 0xff) as u8;
                            vfs::vops::vec_set(&mut buf, k, b);
                            k += 1;
                        }
                        if super::ip::xmit_raw(&dev, &buf) {
                            sent_bytes = sent_bytes.saturating_add(buf.len());
                        }
                    }
                }
                frames[upg].store_u32_release(uoff, 0);
                head = ((idx as u64 + 1) % (nslots as u64)) as u32;
                slot_step += 1;
            }
            let mut st = self.st.lock_irqsave_inv();
            st.borrow_mut().tx_head = head;
            st.unlock();
            return Ok(sent_bytes);
        }
        let (proto, dev, dst) = match to {
            None => {
                let st = self.st.lock_irqsave_inv();
                let sref = st.borrow();
                let proto = sref.proto;
                let ifidx = sref.ifindex;
                st.unlock();
                (proto, if ifidx != 0 { self.common.ns.by_index(ifidx) } else { None }, [0u8; 6])
            }
            Some(a) => {
                if a.len() < SOCKADDR_LL || a.len() < 12 + a[11] as usize { return Err(EINVAL); }
                let dev = self.common.ns.by_index(vfs::vops::i32_from_le([a[4], a[5], a[6], a[7]]) as u32);
                if self.ty == SOCK_DGRAM && a.len() < 12 + 6 { return Err(EINVAL); }
                (vfs::vops::u16_from_le([a[2], a[3]]), dev, [a[12], a[13], a[14], a[15], a[16], a[17]])
            }
        };
        let Some(dev) = dev else { return Err(ENXIO); };
        if !dev.up() { return Err(ENETDOWN); }
        let vnet = {
            let st = self.st.lock_irqsave_inv();
            let v = st.borrow().vnet;
            st.unlock();
            v
        };
        let payload = if vnet && self.ty == SOCK_RAW {
            if data.len() < VNET_HDR { return Err(EINVAL); }
            &data[VNET_HDR..]
        } else { data };
        let reserve = if self.ty == SOCK_RAW { 14 } else { 0 };
        if payload.len() > dev.mtu.load() as usize + reserve + 4 { return Err(EMSGSIZE); }
        let frame = if self.ty == SOCK_RAW {
            if payload.len() < 14 { return Err(EINVAL); } // dev_validate_header()
            vfs::vops::vec_from_slice(payload)
        } else {
            let mut f = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut f, &dst);
            vfs::vops::vec_extend_from_slice(&mut f, &dev.mac());
            vfs::vops::vec_extend_from_slice(&mut f, &vfs::vops::u16_to_le(proto));
            vfs::vops::vec_extend_from_slice(&mut f, payload);
            f
        };
        if !super::ip::xmit_raw(&dev, &frame) { return Err(ENOBUFS); }
        Ok(data.len())
    }

    fn recv(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        self.common.wait(nb, false, || (self.rx.lock_irqsave().len() != 0) || self.common.err.load() != 0)?;
        let e = self.common.err.swap(0);
        if e != 0 { return Err(e); }
        let mut q = self.rx.lock_irqsave();
        let pkt_opt = if flags & MSG_PEEK != 0 {
            match vfs::vops::vecdeque_front(q.borrow()) { Some((d, a)) => Some((vfs::vops::vec_from_slice(d), *a)), None => None }
        } else {
            q.pop_front()
        };
        let Some((d, a)) = pkt_opt else { return Ok((0, 0, None, Vec::new())) };
        vfs::vops::drop_val(q);
        if flags & MSG_PEEK == 0 { self.rx_bytes.fetch_sub(d.len()); }
        let n = min_usize(buf.len(), d.len());
        vfs::vops::slice_copy(&mut buf[..n], &d[..n]);
        Ok((n, d.len(), Some(vfs::vops::vec_from_slice(&a)), Vec::new()))
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let (st_proto, st_ifindex) = {
            let st = self.st.lock_irqsave_inv();
            let sref = st.borrow();
            let res = (sref.proto, sref.ifindex);
            st.unlock();
            res
        };
        let mut a = [0u8; SOCKADDR_LL];
        vfs::vops::slice_copy(&mut a[0..2], &vfs::vops::u16_to_le(AF_PACKET));
        vfs::vops::slice_copy(&mut a[2..4], &vfs::vops::u16_to_le(st_proto));
        vfs::vops::slice_copy(&mut a[4..8], &vfs::vops::i32_to_le(st_ifindex as i32));
        if let Some(i) = self.common.ns.by_index(st_ifindex) {
            vfs::vops::slice_copy(&mut a[8..10], &vfs::vops::u16_to_le(hatype_of(i.is_loopback())));
            a[11] = 6;
            vfs::vops::slice_copy(&mut a[12..18], &i.mac());
        }
        Ok(vfs::vops::vec_from_slice(&a))
    }

    fn setopt(&self, level: u32, name: u32, v: &[u8]) -> Result<(), i32> {
        if level != SOL_PACKET { return Err(ENOPROTOOPT); }
        match name {
            1 | 2 => {
                // PACKET_ADD/DROP_MEMBERSHIP: struct packet_mreq
                let Some((idx, mr_type, alen)) = validate_packet_mreq(v) else { return Err(EINVAL); };
                let Some(dev) = self.common.ns.by_index(idx) else { return Err(ENODEV); };
                let addr_b = vfs::vops::vec_from_slice(&v[8..8 + alen]);
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if name == 1 {
                    sref.mc.push((idx, mr_type, addr_b));
                    if mr_type == 1 { dev.promisc.fetch_add(1); }
                    st.unlock();
                    Ok(())
                } else {
                    let mut old = vfs::vops::mem_replace(&mut sref.mc, Vec::new());
                    let mut rev = Vec::new();
                    while !old.is_empty()
                        decreases old@.len(),
                    {
                        if let Some(x) = old.pop() { rev.push(x); }
                    }
                    let mut removed = false;
                    while !rev.is_empty()
                        decreases rev@.len(),
                    {
                        if let Some(x) = rev.pop() {
                            if !removed && x.0 == idx && x.1 == mr_type && vfs::vops::bytes_eq(&x.2, &addr_b) {
                                removed = true;
                                if mr_type == 1 { dev.promisc.fetch_sub(1); }
                            } else {
                                sref.mc.push(x);
                            }
                        }
                    }
                    st.unlock();
                    if removed { Ok(()) } else { Err(EADDRNOTAVAIL) }
                }
            }
            5 | 13 => self.set_ring(v, name == 13), // PACKET_RX_RING, PACKET_TX_RING
            7 => {
                let x = decode_sockopt_i32(v, true)?;
                let mut st = self.st.lock_irqsave_inv();
                st.borrow_mut().copy_thresh = x;
                st.unlock();
                Ok(())
            } // COPY_THRESH
            10 => {
                // PACKET_VERSION: not while a ring is set up
                let x = decode_sockopt_i32(v, true)?;
                let xu = x as u32;
                if xu != TPACKET_V1 && xu != TPACKET_V2 && xu != TPACKET_V3 { return Err(EINVAL); }
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if state_is_busy(sref) {
                    st.unlock();
                    return Err(EBUSY);
                }
                sref.version = xu;
                st.unlock();
                Ok(())
            }
            12 => {
                // PACKET_RESERVE: at most INT_MAX, and not under a ring
                let Some(x) = clamp_packet_reserve(v) else { return Err(EINVAL); };
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if state_is_busy(sref) {
                    st.unlock();
                    return Err(EBUSY);
                }
                sref.reserve = x;
                st.unlock();
                Ok(())
            }
            14 | 19 => {
                // PACKET_LOSS, PACKET_TX_HAS_OFF
                if v.len() != 4 { return Err(EINVAL); }
                let x = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if state_is_busy(sref) {
                    st.unlock();
                    return if name == 14 { Err(EBUSY) } else { Ok(()) };
                }
                if x != 0 { sref.flags |= 1 << name; } else { sref.flags &= !(1 << name); }
                st.unlock();
                Ok(())
            }
            8 | 9 => {
                // PACKET_AUXDATA, PACKET_ORIGDEV
                let x = decode_sockopt_i32(v, false)?;
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if x != 0 { sref.flags |= 1 << name; } else { sref.flags &= !(1 << name); }
                st.unlock();
                Ok(())
            }
            15 => {
                // PACKET_VNET_HDR: SOCK_RAW only, not under a ring
                if self.ty != SOCK_RAW { return Err(EINVAL); }
                let x = decode_sockopt_i32(v, false)?;
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if state_is_busy(sref) {
                    st.unlock();
                    return Err(EBUSY);
                }
                sref.vnet = x != 0;
                st.unlock();
                Ok(())
            }
            17 => {
                let x = decode_sockopt_i32(v, true)?;
                let mut st = self.st.lock_irqsave_inv();
                st.borrow_mut().timestamp = x;
                st.unlock();
                Ok(())
            } // TIMESTAMP
            23 => {
                // PACKET_IGNORE_OUTGOING
                let x = decode_sockopt_i32(v, true)?;
                if x != 0 && x != 1 { return Err(EINVAL); }
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if x != 0 { sref.flags |= 1 << 23; } else { sref.flags &= !(1 << 23); }
                st.unlock();
                Ok(())
            }
            20 => {
                // PACKET_QDISC_BYPASS
                let x = decode_sockopt_i32(v, true)?;
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if x != 0 { sref.flags |= 1 << 20; } else { sref.flags &= !(1 << 20); }
                st.unlock();
                Ok(())
            }
            18 => {
                let x = decode_sockopt_i32(v, true)? as u32;
                if validate_fanout_opt(x).is_none() { return Err(EINVAL); }
                let mut st = self.st.lock_irqsave_inv();
                let sref = st.borrow_mut();
                if !sref.running {
                    st.unlock();
                    return Err(EINVAL);
                }
                sref.fanout_val = x;
                st.unlock();
                Ok(())
            }
            22 => Ok(()), // PACKET_FANOUT_DATA
            _ => Err(ENOPROTOOPT),
        }
    }

    fn getopt_in(&self, level: u32, name: u32, input: &[u8]) -> Result<Vec<u8>, i32> {
        if level != SOL_PACKET { return Err(ENOPROTOOPT); }
        let mut st = self.st.lock_irqsave_inv();
        let sref = st.borrow_mut();
        let res = match name {
            6 => {
                // PACKET_STATISTICS: read and reset; drops count as packets too
                let (p, d) = (sref.packets, sref.drops);
                sref.packets = 0; sref.drops = 0;
                let mut v = vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(p));
                vfs::vops::vec_extend_from_slice(&mut v, &vfs::vops::u32_to_le(d));
                if sref.version == TPACKET_V3 {
                    vfs::vops::vec_extend_from_slice(&mut v, &vfs::vops::u32_to_le(0u32)); // tp_freeze_q_cnt
                }
                Ok(v)
            }
            8 | 9 => Ok(opt_i32(((sref.flags >> name) & 1) as i32)),
            15 => Ok(opt_i32(if sref.vnet { 1 } else { 0 })),
            7 => Ok(opt_i32(sref.copy_thresh)),
            10 => Ok(opt_i32(sref.version as i32)),
            11 => {
                // PACKET_HDRLEN: of the version asked for
                if input.len() < 4 {
                    Err(EINVAL)
                } else {
                    let x = vfs::vops::u32_from_le([input[0], input[1], input[2], input[3]]);
                    match tpacket_hdr_size(x) {
                        Some(hsz) => Ok(opt_i32(hsz as i32)),
                        None => Err(EINVAL),
                    }
                }
            }
            12 => Ok(opt_i32(sref.reserve as i32)),
            14 => Ok(opt_i32(((sref.flags >> 14) & 1) as i32)),
            17 => Ok(opt_i32(sref.timestamp)),
            18 => Ok(opt_i32(sref.fanout_val as i32)),
            23 => Ok(opt_i32(((sref.flags >> 23) & 1) as i32)),
            19 => Ok(opt_i32(((sref.flags >> 19) & 1) as i32)),
            20 => Ok(opt_i32(((sref.flags >> 20) & 1) as i32)),
            21 => Err(EINVAL), // PACKET_ROLLOVER_STATS without a rollover
            _ => Err(ENOPROTOOPT),
        };
        st.unlock();
        res
    }

    fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> { self.getopt_in(level, name, &[]) }

    fn poll(&self) -> u16 {
        let mut r = POLLOUT;
        let mut has_rx = self.rx.lock_irqsave().len() != 0;
        if !has_rx {
            let mut st = self.st.lock_irqsave_inv();
            let (has_ring, ring, frames_opt, ver, reserve, head, mut cur) = {
                let sref = st.borrow();
                match (sref.rx_ring, &sref.rx_frames) {
                    (Some(rng), Some(fr)) => (true, rng, Some(fr.clone()), sref.version, sref.reserve, sref.rx_head, sref.rx_poll_cursor),
                    _ => (false, Ring { block_size: 0, block_nr: 0, frame_size: 0, frame_nr: 0, priv_size: 0 }, None, 0, 0, 0, 0),
                }
            };
            if has_ring {
                if let Some(frames) = frames_opt {
                    let nslots = if ver == TPACKET_V3 { ring.block_nr } else { ring.frame_nr };
                    if nslots > 0 {
                        cur = cur % nslots;
                        let mut steps: u32 = 0;
                        while steps < nslots
                            invariant
                                spec_ring_valid(ring, ver, reserve),
                                1 <= frames@.len() && frames@.len() <= RING_MAX_PAGES,
                                (ring.block_size as u64) * (ring.block_nr as u64) == (frames@.len() as u64) * 4096u64,
                                ver == TPACKET_V3 ==> nslots == ring.block_nr,
                                ver != TPACKET_V3 ==> nslots == ring.frame_nr,
                                nslots > 0,
                                cur < nslots,
                                0 <= steps <= nslots,
                            decreases nslots - steps,
                        {
                            let slot = ring_slot_off(ring, ver, cur, reserve, frames.len());
                            let (upg, uoff) = ring_u32_loc(slot + if ver == TPACKET_V3 { 8 } else { 0 }, frames.len());
                            if frames[upg].load_u32_acquire(uoff) & 1 != 0 {
                                has_rx = true;
                                break;
                            }
                            if cur == head % nslots { break; }
                            cur = ((cur as u64 + 1) % (nslots as u64)) as u32;
                            steps += 1;
                        }
                        st.borrow_mut().rx_poll_cursor = cur;
                    }
                }
            }
            st.unlock();
        }
        if has_rx { r |= POLLIN; }
        if self.common.err.load() != 0 { r |= POLLERR; }
        r
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        match cmd {
            0x541b => {
                let n = match vfs::vops::vecdeque_front(self.rx.lock_irqsave().borrow()) { Some(d) => d.0.len(), None => 0 } as i32;
                if write_val(arg, &n).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x5411 => {
                if write_val(arg, &0i32).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            _ => super::dev_ioctl_fam(&self.common.ns, super::AF_INET, cmd, arg),
        }
    }

    fn release(&self) {
        {
            let mut t = TABLE.lock_irqsave();
            let mut old = vfs::vops::mem_replace(&mut *t, Vec::new());
            let mut rev = Vec::new();
            while !old.is_empty()
                decreases old@.len(),
            {
                if let Some(w) = old.pop() { rev.push(w); }
            }
            while !rev.is_empty()
                decreases rev@.len(),
            {
                if let Some(w) = rev.pop() {
                    if w.id() != self.id { t.push(w); }
                }
            }
            if t.is_empty() { PKT_NONEMPTY.store(false); }
        }
        let mut mc = {
            let mut st = self.st.lock_irqsave_inv();
            let sref = st.borrow_mut();
            sref.running = false;
            sref.rx_ring = None;
            sref.tx_ring = None;
            sref.rx_frames = None;
            sref.tx_frames = None;
            let mc = vfs::vops::mem_replace(&mut sref.mc, Vec::new());
            st.unlock();
            mc
        };
        while !mc.is_empty()
            decreases mc@.len(),
        {
            if let Some((idx, mr_type, _)) = mc.pop() {
                if mr_type == 1 {
                    if let Some(dev) = self.common.ns.by_index(idx) {
                        dev.promisc.fetch_sub(1);
                    }
                }
            }
        }
        recompute_pkt_masks();
    }
}

} // verus!
