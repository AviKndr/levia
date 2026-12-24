// SPDX-License-Identifier: Apache-2.0
//! IPv6: net/ipv6/ip6_input.c, ip6_output.c, icmp.c, ndisc.c and the
//! autoconfiguration part of addrconf.c.
//!
//! In: the fixed header, the extension headers walked to the upper layer
//! (a segment-routing header with segments left is dropped, as with
//! seg6_enabled at its default 0), ICMPv6, UDP and TCP. Out: the header, a
//! socket's sticky routing header, and neighbour discovery to find the
//! next hop's address. Echo, neighbour solicitation and advertisement, and
//! router advertisements -- a prefix with the autonomous flag gives an
//! address (EUI-64), a router a default route -- are answered.
//!
//! Not done (bug M7-3): fragments (dropped, and nothing larger than the
//! MTU is sent), duplicate address detection, MLD, and raw or ping sockets
//! for IPv6.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use super::iface::{self, Addr6Meta, Iface, Neigh6, NetNs, Route6};
use super::inet::{self, Addr};
use super::ip::{
    self, csum_add, csum_fold, frag_pieces_have_piece, frag_pieces_mem, frag_pieces_total_covered,
    pseudo, read_u16_be, read_u32_be, read_u128_be, sort_frag_pieces, PROTO_ICMPV6, PROTO_TCP,
    PROTO_UDP,
};
use super::{max_i32, min_u32, min_usize};
use alloc::collections::BTreeMap;
use alloc::vec::Vec;
use sync::hooks::AtomicU32Cell;
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;

pub use image_net::ipv6::*;

verus! {

exec static FRAG6_ID: AtomicU32Cell = AtomicU32Cell::new(1);

pub trait NdpSolicitHook: Send + Sync {
    fn solicit(&self, i: &Iface, target: Addr);
}

exec static NDP_SOLICIT_CLASS: LockClass = LockClass::new("ndp_solicit_hook");
exec static NDP_SOLICIT_HOOK: SpinLock<Option<&'static dyn NdpSolicitHook>> =
    SpinLock::new(&NDP_SOLICIT_CLASS, None);

pub fn set_ndp_solicit_hook(h: &'static dyn NdpSolicitHook) {
    *NDP_SOLICIT_HOOK.lock_irqsave() = Some(h);
}

fn dispatch_solicit(i: &Iface, target: Addr) {
    let h = *NDP_SOLICIT_HOOK.lock_irqsave();
    if let Some(f) = h {
        f.solicit(i, target);
    }
}

struct Frag6 {
    inner_nh: u8,
    hop: u8,
    pieces: Vec<(usize, Vec<u8>)>,
    total: Option<usize>,
    first_pkt: Vec<u8>,
    has_first: bool,
    src: u128,
    expires: u64,
}
exec static FRAG6_CLASS: LockClass = LockClass::new("ip6_frag");
exec static FRAG6: SpinLock<BTreeMap<(u32, u128, u128, u32), Frag6>> = SpinLock::new(&FRAG6_CLASS, BTreeMap::new());

/// Is `dst` for this interface: one of its addresses, or a multicast group
/// every node (or this address's solicited-node group, or joined socket group) listens to.
fn ours(net: &NetNs, i: &Iface, dst: Addr) -> bool {
    if net.is_local6(dst) || i.is_loopback() {
        return true;
    }
    if dst == ALL_NODES || dst == 0xff01_0000_0000_0000_0000_0000_0000_0001 || dst == ALL_MLD2_ROUTERS {
        return true;
    }
    if i.has_mc6(dst) {
        return true;
    }
    if (dst >> 24) == (solicited_node(0) >> 24) {
        let a6 = i.addrs6.lock_irqsave();
        let a6_ref = a6.borrow();
        let mut k = 0usize;
        while k < a6_ref.len()
            invariant
                0 <= k <= a6_ref@.len(),
            decreases a6_ref@.len() - k,
        {
            if solicited_node(a6_ref[k].0) == dst {
                return true;
            }
            k += 1;
        }
    }
    false
}

pub fn frag6_gc(now: u64) {
    let mut expired: Vec<(u32, u128, Vec<u8>)> = Vec::new();
    {
        let mut g = FRAG6.lock_irqsave();
        let mut drop_keys: Vec<(u32, u128, u128, u32)> = Vec::new();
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
                    expired.push((k.0, f.src, f.first_pkt));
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
        let orig = &expired[ei].2;
        if let Some(net) = iface::net_by_id(nid) {
            net.snmp.ip6_reasm_fails.fetch_add(1);
            net.snmp.ip6_reasm_timeout.fetch_add(1);
            if !orig.is_empty() {
                icmp6_error(&net, 3, 1, orig, src);
            }
        }
        ei += 1;
    }
}

fn reassemble6(
    net_id: u32,
    src: u128,
    dst: u128,
    id: u32,
    hop: u8,
    inner_nh: u8,
    frag_off: usize,
    more: bool,
    body: &[u8],
    high_thresh: usize,
    raw_pkt: &[u8],
) -> Option<(u8, u8, Vec<u8>)> {
    if (more && (body.is_empty() || body.len() % 8 != 0)) || body.len() > 65535 || frag_off > 65535 - body.len() {
        return None;
    }
    let now = crate::time::now_ns();
    let ttl_ns = match iface::net_by_id(net_id) {
        Some(n) => (max_i32(n.sysctl.ip6frag_time.load(), 1) as u64) * 1_000_000_000,
        None => 60_000_000_000u64,
    };
    let key = (net_id, src, dst, id);
    let mut g = FRAG6.lock_irqsave();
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
        let mut exp_keys: Vec<(u32, u128, u128, u32)> = Vec::new();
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
        g.insert(key, Frag6 {
            inner_nh,
            hop,
            pieces: Vec::new(),
            total: None,
            first_pkt: Vec::new(),
            has_first: false,
            src,
            expires: now.saturating_add(ttl_ns),
        });
    }
    let Some(entry) = g.get_mut(&key) else { return None; };
    if frag_off == 0 {
        entry.inner_nh = inner_nh;
        entry.hop = hop;
        entry.has_first = true;
        entry.first_pkt = vfs::vops::vec_from_slice(&raw_pkt[..min_usize(raw_pkt.len(), 1232)]);
    }
    if !more {
        entry.total = Some(frag_off + body.len());
    }
    if entry.pieces.len() < 256 && !frag_pieces_have_piece(&entry.pieces, frag_off, body.len()) {
        entry.pieces.push((frag_off, vfs::vops::vec_from_slice(body)));
    }
    let Some(total) = entry.total else { return None; };
    if total == 0 || total > 65535 {
        g.remove(&key);
        return None;
    }
    sort_frag_pieces(&mut entry.pieces);
    let (ok, cur) = frag_pieces_total_covered(&entry.pieces);
    if !ok || cur < total {
        return None;
    }
    let Some(entry) = g.remove(&key) else { return None; };
    vfs::vops::drop_val(g);
    let mut out = vfs::vops::vec_zeroed(total);
    let mut pi = 0usize;
    while pi < entry.pieces.len()
        invariant
            0 <= pi <= entry.pieces@.len(),
            out@.len() == total,
        decreases entry.pieces@.len() - pi,
    {
        let o = entry.pieces[pi].0;
        let d = &entry.pieces[pi].1;
        if let Some((end, copy_len)) = frag6_piece_bounds(o, d.len(), total) {
            vfs::vops::slice_copy(&mut out.as_mut_slice()[o..end], &d[..copy_len]);
        }
        pi += 1;
    }
    Some((entry.inner_nh, entry.hop, out))
}

pub fn rcv(i: &Shared<Iface>, p: &[u8]) {
    let Some(net) = i.net() else { return; };
    net.snmp.ip6_in_receives.fetch_add(1);
    let Some(hdr) = parse_ipv6_hdr(p) else { return; };
    let p = &p[..40 + hdr.plen];
    let (tclass, mut hop, src, dst) = (hdr.tclass, hdr.hop, hdr.src, hdr.dst);
    if (src >> 120) == 0xff {
        return; // martian multicast source
    }
    if !i.is_loopback() && (src == 1 || dst == 1) {
        return;
    }
    let mut xt_fwmark: u32 = 0;
    if super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let (xnh, xfrag, xl4): (u8, bool, &[u8]) = match walk_ipv6_exthdrs(p, hdr.nh) {
            ExtHdrResult::Upper { nh: inh, off: ioff } if ioff <= p.len() => (inh, false, &p[ioff..]),
            ExtHdrResult::NeedReasm { inner_nh, .. } => (inner_nh, true, &[]),
            _ => (hdr.nh, false, &[]),
        };
        if super::xtables::eval_pkt_v6(
            &net,
            super::xtables::XT_HOOK_PRE_ROUTING,
            src,
            dst,
            xnh,
            tclass,
            xfrag,
            xl4,
            p.len(),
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
    if !ours(&net, i, dst) {
        let can_fwd = (net.sysctl.ip6_forwarding.load() != 0
            || net.conf6(&i.name(), "forwarding") != 0
            || net.conf6("all", "forwarding") != 0)
            && !i.is_loopback()
            && (dst >> 118) != 0x3fa
            && dst != 1
            && (dst >> 120) != 0xff;
        if !can_fwd {
            return;
        }
        if hdr.hop <= 1 {
            let (has_frag, foff) = ipv6_frag_exthdr_info(p);
            let skip = hdr.nh == 44 && has_frag && foff == 40;
            if !skip {
                icmp6_error(&net, 3, 0, p, src);
            }
            return;
        }
        let mut fwd_dst = dst;
        let mut fwd_src = src;
        let mut fwd_nh = hdr.nh;
        let mut fwd_xfrm_buf: Vec<u8> = Vec::new();
        let mut fwd_use_xfrm = false;
        if super::xfrm::XFRM_ACTIVE.load() {
            if let ExtHdrResult::Upper { nh: inh, off: ioff } = walk_ipv6_exthdrs(p, hdr.nh) {
                match super::xfrm::xfrm6_forward(
                    vfs::vops::u128_to_be(src),
                    vfs::vops::u128_to_be(dst),
                    inh,
                    &p[ioff..],
                ) {
                    Ok(Some((np, ns, nd, nbuf))) => {
                        fwd_nh = np;
                        fwd_src = vfs::vops::u128_from_be(ns);
                        fwd_dst = vfs::vops::u128_from_be(nd);
                        fwd_xfrm_buf = nbuf;
                        fwd_use_xfrm = true;
                    }
                    Ok(None) => {}
                    Err(_) => return,
                }
            }
        }
        let Some((out_if, nexthop, _)) = net.lookup6(fwd_dst, 0) else {
            icmp6_error(&net, 1, 0, p, src);
            return;
        };
        if super::xtables::XTABLES_ACTIVE.load_relaxed() {
            let (xnh, xfrag, xl4): (u8, bool, &[u8]) = match walk_ipv6_exthdrs(p, hdr.nh) {
                ExtHdrResult::Upper { nh: inh, off: ioff } if ioff <= p.len() => (inh, false, &p[ioff..]),
                ExtHdrResult::NeedReasm { inner_nh, .. } => (inner_nh, true, &[]),
                _ => (hdr.nh, false, &[]),
            };
            let mut fwd_mark = xt_fwmark;
            if super::xtables::eval_pkt_v6(
                &net,
                super::xtables::XT_HOOK_FORWARD,
                src,
                dst,
                xnh,
                tclass,
                xfrag,
                xl4,
                p.len(),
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
        let out_mtu = match net.route_mtu6(fwd_dst, 0) {
            Some(v) => v,
            None => out_if.mtu.load(),
        } as usize;
        let fwd = if fwd_use_xfrm {
            let plen = fwd_xfrm_buf.len();
            if plen > u16::MAX as usize {
                return;
            }
            let mut h = Vec::with_capacity(40 + plen);
            h.push(0x60 | ((tclass >> 4) & 0x0f));
            h.push((tclass & 0x0f) << 4);
            h.push(0);
            h.push(0);
            h.push((plen >> 8) as u8);
            h.push((plen & 0xff) as u8);
            h.push(fwd_nh);
            h.push(hdr.hop - 1);
            vfs::vops::vec_extend_from_slice(&mut h, &vfs::vops::u128_to_be(fwd_src));
            vfs::vops::vec_extend_from_slice(&mut h, &vfs::vops::u128_to_be(fwd_dst));
            vfs::vops::vec_extend_from_slice(&mut h, fwd_xfrm_buf.as_slice());
            h
        } else {
            let mut raw = vfs::vops::vec_from_slice(p);
            vfs::vops::vec_set(&mut raw, 7, hdr.hop - 1);
            raw
        };
        if fwd.len() > out_mtu {
            let mut m = vfs::vops::vec_from_slice(&[
                2u8, 0, 0, 0,
                (out_mtu >> 24) as u8, ((out_mtu >> 16) & 0xff) as u8, ((out_mtu >> 8) & 0xff) as u8, (out_mtu & 0xff) as u8,
            ]);
            vfs::vops::vec_extend_from_slice(&mut m, &p[..min_usize(p.len(), 1232)]);
            icmp6_send(&net, None, 0, src, m, 64);
            return;
        }
        deliver_ip6(&net, &out_if, nexthop, fwd, false);
        return;
    }
    // the extension headers, to the upper layer
    let mut reasm_buf: Vec<u8> = Vec::new();
    let mut use_reasm = false;
    let (nh, off): (u8, usize) = match walk_ipv6_exthdrs(p, hdr.nh) {
        ExtHdrResult::Upper { nh, off } => (nh, off),
        ExtHdrResult::NeedReasm { inner_nh, frag_off, more, frag_id, body_off } => {
            let high_thresh = max_i32(net.sysctl.ip6frag_high_thresh.load(), 0) as usize;
            let Some((rnh, rhop, full)) = reassemble6(net.id, src, dst, frag_id, hop, inner_nh, frag_off, more, &p[body_off..], high_thresh, p) else {
                return;
            };
            hop = rhop;
            reasm_buf = full;
            use_reasm = true;
            (rnh, 0)
        }
        ExtHdrResult::Drop => return,
    };
    let mut xfrm_buf: Vec<u8> = Vec::new();
    let mut use_xfrm = false;
    let (mut nh, mut src, mut dst) = (nh, src, dst);
    if super::xfrm::XFRM_ACTIVE.load() {
        let raw_in = if use_reasm { reasm_buf.as_slice() } else { &p[off..] };
        match super::xfrm::xfrm6_input(
            vfs::vops::u128_to_be(src),
            vfs::vops::u128_to_be(dst),
            nh,
            raw_in,
        ) {
            Ok(Some((np, ns, nd, nbuf))) => {
                nh = np;
                src = vfs::vops::u128_from_be(ns);
                dst = vfs::vops::u128_from_be(nd);
                if !i.is_loopback() && (src == 1 || dst == 1) {
                    return;
                }
                xfrm_buf = nbuf;
                use_xfrm = true;
            }
            Ok(None) => {}
            Err(_) => return,
        }
    }
    let data: &[u8] = if use_xfrm { xfrm_buf.as_slice() } else if use_reasm { reasm_buf.as_slice() } else { &p[off..] };
    if super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let mut in_mark = xt_fwmark;
        // Linux runs PRE_ROUTING again on the decapsulated packet with the
        // sec path attached, so `-m policy --dir in` matches there and in INPUT.
        if use_xfrm && super::xtables::eval_pkt_v6(
            &net,
            super::xtables::XT_HOOK_PRE_ROUTING,
            src,
            dst,
            nh,
            tclass,
            false,
            data,
            40usize.saturating_add(data.len()),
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
        if super::xtables::eval_pkt_v6(
            &net,
            super::xtables::XT_HOOK_LOCAL_IN,
            src,
            dst,
            nh,
            tclass,
            false,
            data,
            40usize.saturating_add(data.len()),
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
    net.snmp.ip6_in_delivers.fetch_add(1);
    if nh != PROTO_ICMPV6 {
        super::raw::deliver6_tc(&net, nh, data, src, dst, i.index, hop, tclass);
    }
    match nh {
        PROTO_ICMPV6 => icmp6_rcv(&net, i, src, dst, hop, tclass, data),
        PROTO_UDP => {
            if !super::udp::rcv_meta(&net, src, dst, data, i.index, PROTO_UDP, hop, tclass, 0, &[]) && (dst >> 120) != 0xff {
                icmp6_error(&net, 1, 4, p, src); // port unreachable
            }
        }
        ip::PROTO_UDPLITE => {
            if !super::udp::rcv_meta(&net, src, dst, data, i.index, ip::PROTO_UDPLITE, hop, tclass, 0, &[]) && (dst >> 120) != 0xff {
                icmp6_error(&net, 1, 4, p, src);
            }
        }
        PROTO_TCP => super::tcp::rcv(&net, src, dst, data),
        _ => {}
    }
}

// ---- output ---------------------------------------------------------------------------

fn deliver_ip6(net: &NetNs, i: &Shared<Iface>, nexthop: u128, pk: Vec<u8>, mc_loop: bool) {
    if pk.len() > usize::MAX - 60 {
        return;
    }
    if i.is_loopback() {
        ip::loop_xmit_net(net, i, pk);
        return;
    }
    if net.is_local6(nexthop) {
        let f = ip::eth_frame_bytes(i.mac(), i.mac(), 0x86dd, &pk);
        ip::rx_enqueue(i.clone(), f);
        return;
    }
    if (nexthop >> 120) == 0xff {
        let f = ip::eth_frame_bytes(multicast_mac(nexthop), i.mac(), 0x86dd, &pk);
        if mc_loop {
            ip::rx_enqueue(i.clone(), vfs::vops::vec_from_slice(&f));
        }
        let _ = ip::xmit_raw(i, &f);
        return;
    }
    if (i.flags.load() & iface::IFF_NOARP) != 0 {
        let is_tun = match i.link_kind {
            iface::LinkKind::Sit { .. } | iface::LinkKind::Ipip { .. } | iface::LinkKind::Gre { .. } => true,
            _ => false,
        };
        if is_tun && !super::packet::PKT_NONEMPTY.load() {
            let _ = ip::dispatch_tunnel_xmit_nh(i, ip::ETH_P_IPV6, &pk, nexthop);
        } else {
            ip::eth_send(i, [0; 6], 0x86dd, &pk);
        }
        return;
    }
    let (mac, failed, need_nud) = {
        let t = net.nd.lock_irqsave();
        if let Some(n) = t.get(&nexthop) {
            if n.state == ip::NUD_FAILED {
                (None, true, false)
            } else if n.state == ip::NUD_REACHABLE || n.state == ip::NUD_PERMANENT {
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
        let delay_ns = (max_i32(net.neigh(true, &i.name(), "delay_first_probe_time"), 1) as u64) * 1_000_000_000;
        let mut t = net.nd.lock_irqsave();
        if let Some(n) = t.get_mut(&nexthop) {
            if n.state == ip::NUD_FAILED {
                vfs::vops::drop_val(t);
                return;
            }
            let (ns, next) = ip::nud_on_send(n.state, now, delay_ns);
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
        Some(m) => ip::eth_send(i, m, 0x86dd, &pk),
        None => {
            let now = crate::time::now_ns();
            let (hit, first) = {
                let mut t = net.nd.lock_irqsave();
                if !t.contains_key(&nexthop) {
                    if t.len() >= 1024usize {
                        let ks = vfs::vops::btree_keys(&*t);
                        let mut vic: Option<u128> = None;
                        let mut best_t: u64 = u64::MAX;
                        let mut vi: usize = 0;
                        while vi < ks.len()
                            invariant vi <= ks@.len(),
                            decreases ks@.len() - vi,
                        {
                            let ka = ks[vi];
                            if let Some(kn) = t.get(&ka) {
                                if (kn.state & ip::NUD_PERMANENT) == 0 && (vic.is_none() || kn.next < best_t) {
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
                        t.insert(nexthop, Neigh6 { mac: None, pending: Vec::new(), tries: 0, next: 0, ifindex: i.index, state: ip::NUD_INCOMPLETE });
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
                    let mut t = net.nd.lock_irqsave();
                    match t.get_mut(&nexthop) {
                        Some(n) => vfs::vops::mem_replace(&mut n.pending, Vec::new()),
                        None => Vec::new(),
                    }
                };
                let mut k = 0usize;
                while k < drained.len()
                    decreases drained@.len() - k,
                {
                    ip::eth_send(i, m, 0x86dd, &drained[k]);
                    k += 1;
                }
            } else if first {
                dispatch_solicit(i, nexthop);
            }
        }
    }
}

fn any_route6_has_mtu(net: &NetNs) -> bool {
    let routes = net.routes6.lock_irqsave();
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

/// Direct IPv6 loopback TCP delivery fast path (mirrors `ip::try_loopback_tcp_fast`).
pub(super) fn try_loopback_tcp_fast6(
    net: &Shared<NetNs>,
    src: Addr,
    dst: Addr,
    payload_len: usize,
    oif: u32,
) -> Option<(Shared<NetNs>, Addr, Addr)> {
    if dst != 1u128
        || (src >> 120) == 0xff
        || super::packet::PKT_LO_IPV6.load_relaxed()
        || super::raw::RAW6_ACTIVE.load_relaxed() != 0
        || super::xfrm::XFRM_ACTIVE.load_relaxed()
        || super::xtables::XTABLES_ACTIVE.load_relaxed()
        || crate::sched::in_atomic_uaccess()
    {
        return None;
    }
    let Some((i, _, rsrc)) = net.lookup6(dst, oif) else { return None; };
    if !i.is_loopback() || !i.up() {
        return None;
    }
    let dev_mtu = i.mtu.load();
    let route_mtu = if !net.route_metrics_nonempty.load_relaxed() && !net.route6_mtu_nonempty.load_relaxed() {
        dev_mtu
    } else if net.route_metrics.lock_irqsave().is_empty() && !any_route6_has_mtu(net) {
        dev_mtu
    } else {
        match net.route_mtu6(dst, oif) {
            Some(v) => v,
            None => dev_mtu,
        }
    };
    let base_mtu = min_u32(dev_mtu, route_mtu);
    let mtu = net.effective_pmtu(dst, false, base_mtu) as usize;
    if payload_len > 65535 || 40usize.saturating_add(payload_len) > mtu {
        return None;
    }
    let rx_net = net.clone();
    let eff_src = if inet::is_any(src) { rsrc } else { src };
    net.snmp.ip6_out_requests.fetch_add(1);
    let tot_len = (40usize.saturating_add(payload_len)) as u64;
    i.stats.tx_packets.fetch_add(1);
    i.stats.tx_bytes.fetch_add(tot_len);
    i.stats.rx_packets.fetch_add(1);
    i.stats.rx_bytes.fetch_add(tot_len);
    rx_net.snmp.ip6_in_receives.fetch_add(1);
    rx_net.snmp.ip6_in_delivers.fetch_add(1);
    Some((rx_net, eff_src, dst))
}

/// ip6_xmit() (and ip6_append_data()'s room check): route, the fixed
/// header, a routing header if the socket has one, and out. `oif` pins the
/// interface of a link-local or multicast destination; `mtu` is the
/// socket's IPV6_MTU (0: the interface's).
pub fn output_tc_mc(
    net: &NetNs,
    src: Addr,
    dst: Addr,
    nh: u8,
    payload: &[u8],
    hop: u8,
    tclass: u8,
    rthdr: Option<&[u8]>,
    oif: u32,
    mtu: u32,
    mc_loop: bool,
    forbid_frag: bool,
) -> Result<(), i32> {
    output_tc_mc_depth(
        net,
        src,
        dst,
        nh,
        payload,
        hop,
        tclass,
        rthdr,
        oif,
        mtu,
        mc_loop,
        forbid_frag,
        0,
        0,
        6,
    )
}

pub fn output_tc_mc_mark(
    net: &NetNs,
    src: Addr,
    dst: Addr,
    nh: u8,
    payload: &[u8],
    hop: u8,
    tclass: u8,
    rthdr: Option<&[u8]>,
    oif: u32,
    mtu: u32,
    mc_loop: bool,
    forbid_frag: bool,
    fwmark: u32,
    uid: u32,
) -> Result<(), i32> {
    output_tc_mc_depth(
        net,
        src,
        dst,
        nh,
        payload,
        hop,
        tclass,
        rthdr,
        oif,
        mtu,
        mc_loop,
        forbid_frag,
        fwmark,
        uid,
        6,
    )
}

fn output_tc_mc_depth(
    net: &NetNs,
    src: Addr,
    dst: Addr,
    nh: u8,
    payload: &[u8],
    hop: u8,
    tclass: u8,
    rthdr: Option<&[u8]>,
    oif: u32,
    mtu: u32,
    mc_loop: bool,
    forbid_frag: bool,
    fwmark: u32,
    uid: u32,
    xfrm_depth: u8,
) -> Result<(), i32>
    decreases xfrm_depth,
{
    let (first_hop, ext) = parse_rthdr_first_hop(rthdr, dst);
    let Some((i, nexthop, rsrc)) = net.lookup6_mark(first_hop, oif, fwmark, uid) else { return Err(super::ENETUNREACH); };
    net.snmp.ip6_out_requests.fetch_add(1);
    let mut fwmark = fwmark;
    let src = if inet::is_any(src) { rsrc } else { src };
    // Linux resolves the xfrm bundle with the route, before LOCAL_OUT, so
    // `-m policy --dir out` sees it there; xfrm6_output then runs
    // POST_ROUTING on the plaintext before the transform.
    let mut xfrm_out: Option<(u8, [u8; 16], [u8; 16], Vec<u8>)> = None;
    if xfrm_depth > 0 && super::xfrm::XFRM_ACTIVE.load_relaxed() && nh != 50 && nh != 51 && nh != 108 {
        match super::xfrm::xfrm6_output(
            vfs::vops::u128_to_be(src),
            vfs::vops::u128_to_be(dst),
            nh,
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
        super::xtables::eval_pkt_v6(
            net,
            super::xtables::XT_HOOK_LOCAL_OUT,
            src,
            dst,
            nh,
            tclass,
            false,
            payload,
            40usize.saturating_add(payload.len()),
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
            let pre_ext_len = match ext {
                Some(ref e) => e.len(),
                None => 0,
            };
            super::xtables::eval_pkt_v6(
                net,
                super::xtables::XT_HOOK_POST_ROUTING,
                src,
                first_hop,
                nh,
                tclass,
                false,
                payload,
                40usize.saturating_add(pre_ext_len).saturating_add(payload.len()),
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
        return output_tc_mc_depth(
            net,
            vfs::vops::u128_from_be(ns),
            vfs::vops::u128_from_be(nd),
            np,
            nbuf.as_slice(),
            hop,
            tclass,
            rthdr,
            oif,
            mtu,
            mc_loop,
            forbid_frag,
            fwmark,
            uid,
            xfrm_depth - 1,
        );
    }
    let fl = auto_flowlabel_calc(src, first_hop, nh);
    let ext_len = match ext {
        Some(ref e) => e.len(),
        None => 0,
    };
    if ext_len > 65535 || payload.len() > 65535 - ext_len {
        return Err(super::EMSGSIZE);
    }
    let plen = ext_len + payload.len();
    let link = i.mtu.load();
    let rmtu = if !net.route_metrics_nonempty.load_relaxed() && !net.route6_mtu_nonempty.load_relaxed() {
        link
    } else if net.route_metrics.lock_irqsave().is_empty() && !any_route6_has_mtu(net) {
        link
    } else {
        match net.route_mtu6(first_hop, oif) {
            Some(v) => v,
            None => link,
        }
    };
    let base_mtu = if mtu != 0 {
        min_u32(mtu, min_u32(link, rmtu))
    } else {
        min_u32(link, rmtu)
    };
    let mtu = net.effective_pmtu(first_hop, false, base_mtu) as usize;
    if super::xtables::XTABLES_ACTIVE.load_relaxed() {
        let cur_gid = crate::perm::current().gid;
        let mut post_mark = fwmark;
        super::xtables::eval_pkt_v6(
            net,
            super::xtables::XT_HOOK_POST_ROUTING,
            src,
            first_hop,
            nh,
            tclass,
            false,
            payload,
            40usize.saturating_add(ext_len).saturating_add(payload.len()),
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
    if ext.is_none() && i.is_loopback() && payload.len() <= 280 && 40 + payload.len() <= mtu {
        let tot = 40 + payload.len();
        let fl_m = fl & 0x000f_ffffu32;
        let b0 = 0x60u8 | ((tclass >> 4) & 0x0f);
        #[verifier::truncate]
        let b1 = ((tclass & 0x0f) << 4) | (((fl_m >> 16) & 0x0f) as u8);
        #[verifier::truncate]
        let b2 = ((fl_m >> 8) & 0xff) as u8;
        #[verifier::truncate]
        let b3 = (fl_m & 0xff) as u8;
        let pl_b = vfs::vops::u16_to_be(plen as u16);
        let src_b = vfs::vops::u128_to_be(src);
        let dst_b = vfs::vops::u128_to_be(first_hop);
        if tot <= 112 {
            let mut pbuf = [0u8; 112];
            pbuf[0] = b0;
            pbuf[1] = b1;
            pbuf[2] = b2;
            pbuf[3] = b3;
            pbuf[4] = pl_b[0];
            pbuf[5] = pl_b[1];
            pbuf[6] = nh;
            pbuf[7] = hop;
            vfs::vops::slice_copy(&mut pbuf[8..24], &src_b);
            vfs::vops::slice_copy(&mut pbuf[24..40], &dst_b);
            vfs::vops::slice_copy(&mut pbuf[40..tot], payload);
            ip::loop_xmit_slice_net(net, &i, &pbuf[..tot]);
            return Ok(());
        }
        let mut pbuf = [0u8; 320];
        pbuf[0] = b0;
        pbuf[1] = b1;
        pbuf[2] = b2;
        pbuf[3] = b3;
        pbuf[4] = pl_b[0];
        pbuf[5] = pl_b[1];
        pbuf[6] = nh;
        pbuf[7] = hop;
        vfs::vops::slice_copy(&mut pbuf[8..24], &src_b);
        vfs::vops::slice_copy(&mut pbuf[24..40], &dst_b);
        vfs::vops::slice_copy(&mut pbuf[40..tot], payload);
        ip::loop_xmit_slice_net(net, &i, &pbuf[..tot]);
        return Ok(());
    }
    if 40 + plen <= mtu {
        let next_hdr = if ext.is_some() { 43 } else { nh };
        let mut pk = build_ipv6_fixed_hdr_fl(tclass, fl, plen as u16, next_hdr, hop, src, first_hop, plen);
        if let Some(mut e) = ext {
            vfs::vops::vec_set(&mut e, 0, nh);
            vfs::vops::vec_extend_from_slice(&mut pk, &e);
        }
        vfs::vops::vec_extend_from_slice(&mut pk, payload);
        deliver_ip6(net, &i, nexthop, pk, mc_loop);
        return Ok(());
    }
    if forbid_frag {
        return Err(super::EMSGSIZE);
    }
    let avail = mtu.saturating_sub(40 + ext_len + 8);
    if avail < 8 {
        return Err(super::EMSGSIZE);
    }
    let max_frag = avail & !7usize;
    proof {
        assert((avail & !7usize) >= 8 && (avail & !7usize) % 8 == 0) by (bit_vector)
            requires avail >= 8;
    }
    let frag_id = FRAG6_ID.fetch_add(1);
    let mut off = 0usize;
    while off < payload.len()
        invariant
            0 <= off <= payload@.len(),
            payload@.len() <= 65535,
            ext_len <= 65535,
            ext_len + payload@.len() <= 65535,
            max_frag >= 8,
            max_frag % 8 == 0,
            off < payload@.len() ==> off % 8 == 0,
        decreases payload@.len() - off,
    {
        let (end, _more, frag_val) = ipv6_frag_step(off, max_frag, payload.len());
        let chunk = &payload[off..end];
        let fplen = ext_len + 8 + chunk.len();
        if fplen > 65535 {
            return Err(super::EMSGSIZE);
        }
        let next_hdr = if ext.is_some() { 43 } else { 44 };
        let mut pk = build_ipv6_fixed_hdr_fl(tclass, fl, fplen as u16, next_hdr, hop, src, first_hop, fplen);
        if let Some(ref e0) = ext {
            let mut e = vfs::vops::vec_from_slice(e0);
            if !e.is_empty() {
                vfs::vops::vec_set(&mut e, 0, 44);
            }
            vfs::vops::vec_extend_from_slice(&mut pk, &e);
        }
        vfs::vops::vec_extend_from_slice(&mut pk, &[nh, 0]);
        vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u16_to_be(frag_val));
        vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u32_to_be(frag_id));
        vfs::vops::vec_extend_from_slice(&mut pk, chunk);
        deliver_ip6(net, &i, nexthop, pk, mc_loop);
        off = end;
    }
    Ok(())
}

/// An ICMPv6 message: its checksum over the pseudo-header, then out.
fn icmp6_send(net: &NetNs, i: Option<&Iface>, src: Addr, dst: Addr, mut m: Vec<u8>, hop: u8) {
    net.snmp.icmp6_out_msgs.fetch_add(1);
    let src = if inet::is_any(src) && i.is_none() {
        match net.lookup6(dst, 0) {
            Some((_, _, rsrc)) => rsrc,
            None => return,
        }
    } else {
        src
    };
    if m.len() < 4 {
        return;
    }
    vfs::vops::vec_set(&mut m, 2, 0);
    vfs::vops::vec_set(&mut m, 3, 0);
    let c = csum_fold(csum_add(pseudo(src, dst, PROTO_ICMPV6, m.len()), &m));
    vfs::vops::slice_copy(&mut m.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
    match i {
        // neighbour discovery is link-local and leaves by the interface named
        Some(iface_ref) if !iface_ref.is_loopback() => {
            let mut pk = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut pk, &[0x60, 0, 0, 0]);
            vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u16_to_be(m.len() as u16));
            pk.push(PROTO_ICMPV6);
            pk.push(hop);
            vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u128_to_be(src));
            vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u128_to_be(dst));
            vfs::vops::vec_extend_from_slice(&mut pk, &m);
            let mac = if (dst >> 120) == 0xff {
                Some(multicast_mac(dst))
            } else {
                match net.nd.lock_irqsave().get(&dst) {
                    Some(n) => n.mac,
                    None => None,
                }
            };
            if let Some(mac) = mac {
                ip::eth_send(iface_ref, mac, 0x86dd, &pk);
            }
        }
        _ => {
            let _ = output_tc_mc(net, src, dst, PROTO_ICMPV6, &m, hop, 0, None, 0, 0, true, false);
        }
    }
}

/// icmp6_send() of an error quoting `orig`.
fn icmp6_error(net: &NetNs, ty: u8, code: u8, orig: &[u8], to: Addr) {
    if !ip::icmp_global_allow(net) {
        return;
    }
    let mut m = vfs::vops::vec_from_slice(&[ty, code, 0, 0, 0, 0, 0, 0]);
    vfs::vops::vec_extend_from_slice(&mut m, &orig[..min_usize(orig.len(), 1232)]);
    icmp6_send(net, None, 0, to, m, 64);
}

// ---- ICMPv6 and neighbour discovery -----------------------------------------------------------

/// ndisc_send_ns(): who has `target`? To its solicited-node group.
pub(crate) fn solicit(i: &Iface, target: Addr) {
    let Some(src) = i.link_local6() else { return; };
    let Some(net) = i.net() else { return; };
    if (i.flags.load() & iface::IFF_NOARP) != 0 {
        return;
    }
    let mut m = vfs::vops::vec_from_slice(&[135u8, 0, 0, 0, 0, 0, 0, 0]);
    vfs::vops::vec_extend_from_slice(&mut m, &vfs::vops::u128_to_be(target));
    vfs::vops::vec_extend_from_slice(&mut m, &[1, 1]);
    vfs::vops::vec_extend_from_slice(&mut m, &i.mac());
    icmp6_send(&net, Some(i), src, solicited_node(target), m, 255);
}

/// ndisc_send_rs(): as an interface comes up, ask the routers to speak.
pub fn router_solicit(i: &Iface) {
    let Some(src) = i.link_local6() else { return; };
    let Some(net) = i.net() else { return; };
    let mut m = vfs::vops::vec_from_slice(&[133u8, 0, 0, 0, 0, 0, 0, 0]);
    vfs::vops::vec_extend_from_slice(&mut m, &[1, 1]);
    vfs::vops::vec_extend_from_slice(&mut m, &i.mac());
    icmp6_send(&net, Some(i), src, ALL_ROUTERS, m, 255);
}

fn learn(net: &NetNs, i: &Iface, a: Addr, mac: [u8; 6]) {
    let now = crate::time::now_ns();
    let ifn = i.name();
    let reach_ns = (max_i32(net.neigh(true, &ifn, "base_reachable_time_ms"), 1000) as u64) * 1_000_000;
    let pending = {
        let mut t = net.nd.lock_irqsave();
        if !t.contains_key(&a) {
            if t.len() >= 1024usize {
                let ks = vfs::vops::btree_keys(&*t);
                let mut vic: Option<u128> = None;
                let mut best_t: u64 = u64::MAX;
                let mut vi: usize = 0;
                while vi < ks.len()
                    invariant vi <= ks@.len(),
                    decreases ks@.len() - vi,
                {
                    let ka = ks[vi];
                    if let Some(kn) = t.get(&ka) {
                        if (kn.state & ip::NUD_PERMANENT) == 0 && (vic.is_none() || kn.next < best_t) {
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
                t.insert(a, Neigh6 { mac: None, pending: Vec::new(), tries: 0, next: now.saturating_add(reach_ns), ifindex: i.index, state: ip::NUD_REACHABLE });
            }
        }
        match t.get_mut(&a) {
            Some(n) => {
                if (n.state & ip::NUD_PERMANENT) == 0 {
                    n.mac = Some(mac);
                    n.ifindex = i.index;
                    n.state = ip::NUD_REACHABLE;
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
        invariant k <= pending@.len(),
        decreases pending@.len() - k,
    {
        ip::eth_send(i, mac, 0x86dd, &pending[k]);
        k += 1;
    }
}

pub fn send_mld_report(net: &NetNs, ifindex: u32, group: u128, join: bool) {
    let rec_type = if join { 4 } else { 3 };
    let m = build_mldv2_report(group, rec_type, &[]);
    let Some(i) = net.by_index(ifindex) else { return; };
    let src = match i.link_local6() {
        Some(a) => a,
        None => 0,
    };
    icmp6_send(net, Some(&i), src, ALL_MLD2_ROUTERS, m, 1);
}

fn remove_addr6_meta(meta: &mut Vec<Addr6Meta>, addr: u128)
    ensures
        final(meta)@.len() <= old(meta)@.len(),
        forall|i: int| 0 <= i < final(meta)@.len() ==> (#[trigger] final(meta)@[i]).addr != addr,
{
    let old = vfs::vops::mem_replace(meta, Vec::new());
    let mut k = 0usize;
    while k < old.len()
        invariant
            k <= old@.len(),
            meta@.len() <= k,
            forall|i: int| 0 <= i < meta@.len() ==> (#[trigger] meta@[i]).addr != addr,
        decreases old@.len() - k,
    {
        if old[k].addr != addr {
            meta.push(old[k]);
        }
        k += 1;
    }
}

fn remove_addr6(addrs6: &mut Vec<(u128, u8)>, addr: u128)
    ensures
        final(addrs6)@.len() <= old(addrs6)@.len(),
        forall|i: int| 0 <= i < final(addrs6)@.len() ==> (#[trigger] final(addrs6)@[i]).0 != addr,
{
    let old = vfs::vops::mem_replace(addrs6, Vec::new());
    let mut k = 0usize;
    while k < old.len()
        invariant
            k <= old@.len(),
            addrs6@.len() <= k,
            forall|i: int| 0 <= i < addrs6@.len() ==> (#[trigger] addrs6@[i]).0 != addr,
        decreases old@.len() - k,
    {
        if old[k].0 != addr {
            addrs6.push(old[k]);
        }
        k += 1;
    }
}

fn remove_ra_route(rr: &mut Vec<(u128, u64)>, gw_addr: u128)
    ensures
        final(rr)@.len() <= old(rr)@.len(),
        forall|i: int| 0 <= i < final(rr)@.len() ==> (#[trigger] final(rr)@[i]).0 != gw_addr,
{
    let old = vfs::vops::mem_replace(rr, Vec::new());
    let mut k = 0usize;
    while k < old.len()
        invariant
            k <= old@.len(),
            rr@.len() <= k,
            forall|i: int| 0 <= i < rr@.len() ==> (#[trigger] rr@[i]).0 != gw_addr,
        decreases old@.len() - k,
    {
        if old[k].0 != gw_addr {
            rr.push(old[k]);
        }
        k += 1;
    }
}

pub fn start_dad6(net: &NetNs, i: &Iface, addr: u128, prefix: u8, nodad: bool) {
    let no_dad = nodad
        || i.is_loopback()
        || (i.flags.load() & iface::IFF_NOARP) != 0
        || net.conf6(&i.name(), "accept_dad") == 0
        || net.conf6(&i.name(), "dad_transmits") <= 0;
    let now = crate::time::now_ns();
    {
        let mut meta = i.addrs6_meta.lock_irqsave();
        remove_addr6_meta(&mut *meta, addr);
        if no_dad {
            meta.push(Addr6Meta { addr, prefix, flags: IFA_F_PERMANENT, dad_tries: 0, dad_deadline: 0, valid_until: u64::MAX, pref_until: u64::MAX });
            return;
        }
        meta.push(Addr6Meta { addr, prefix, flags: IFA_F_PERMANENT | IFA_F_TENTATIVE, dad_tries: 1, dad_deadline: now.saturating_add(100_000_000), valid_until: u64::MAX, pref_until: u64::MAX });
    }
    let mut m = vfs::vops::vec_from_slice(&[135u8, 0, 0, 0, 0, 0, 0, 0]);
    vfs::vops::vec_extend_from_slice(&mut m, &vfs::vops::u128_to_be(addr));
    icmp6_send(net, Some(i), 0, solicited_node(addr), m, 255);
}

fn mark_dad_failed(i: &Iface, target: u128) -> bool {
    let mut meta = i.addrs6_meta.lock_irqsave();
    let n = meta.borrow().len();
    let mut k = 0usize;
    while k < n
        invariant
            0 <= k <= n,
            n == meta@@.len(),
        decreases n - k,
    {
        let cur = meta.borrow()[k];
        if cur.addr == target && (cur.flags & IFA_F_TENTATIVE) != 0 {
            let mut upd = cur;
            upd.flags = (upd.flags & !IFA_F_TENTATIVE) | IFA_F_DADFAILED;
            vfs::vops::vec_set(meta.borrow_mut(), k, upd);
            return true;
        }
        k += 1;
    }
    false
}

fn icmp6_rcv(net: &Shared<NetNs>, i: &Shared<Iface>, src: Addr, dst: Addr, hop: u8, tclass: u8, d: &[u8]) {
    net.snmp.icmp6_in_msgs.fetch_add(1);
    if d.len() < 8 || csum_fold(csum_add(pseudo(src, dst, PROTO_ICMPV6, d.len()), d)) != 0 {
        return;
    }
    super::raw::deliver6_tc(net, PROTO_ICMPV6, d, src, dst, i.index, hop, tclass);
    match d[0] {
        128 => {
            // echo request: answered from the address asked, or ours on the link
            let from = if (dst >> 120) == 0xff {
                match i.link_local6() {
                    Some(a) => a,
                    None => {
                        let a6 = i.addrs6.lock_irqsave();
                        let a6_ref = a6.borrow();
                        if !a6_ref.is_empty() { a6_ref[0].0 } else { 0 }
                    }
                }
            } else {
                dst
            };
            let mut r = vfs::vops::vec_from_slice(d);
            vfs::vops::vec_set(&mut r, 0, 129);
            vfs::vops::vec_set(&mut r, 2, 0);
            vfs::vops::vec_set(&mut r, 3, 0);
            let c = csum_fold(csum_add(pseudo(from, src, PROTO_ICMPV6, r.len()), &r));
            vfs::vops::slice_copy(&mut r.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
            let oif = if (src >> 118) == 0x3fa && !i.is_loopback() { i.index } else { 0 };
            let _ = output_tc_mc(net, from, src, PROTO_ICMPV6, &r, 64, 0, None, oif, 0, true, false);
        }
        129 => super::raw::ping6_reply(net, src, dst, i.index, hop, tclass, d),
        130 => {
            if let Some(qgrp) = parse_mld_query(d) {
                let mut groups: Vec<u128> = Vec::new();
                {
                    let mc = i.mc6.lock_irqsave();
                    let mcref = mc.borrow();
                    let mut k = 0usize;
                    while k < mcref.len()
                        invariant
                            0 <= k <= mcref@.len(),
                        decreases mcref@.len() - k,
                    {
                        let g = mcref[k].0;
                        if g != ALL_NODES && g != 0xff01_0000_0000_0000_0000_0000_0000_0001 && (qgrp == 0 || qgrp == g) {
                            groups.push(g);
                        }
                        k += 1;
                    }
                }
                let mut k = 0usize;
                while k < groups.len()
                    decreases groups@.len() - k,
                {
                    send_mld_report(net, i.index, groups[k], true);
                    k += 1;
                }
            }
        }
        135 => {
            if hop != 255 || d.len() < 24 {
                return;
            }
            let target = read_u128_be(d, 8);
            if src == 0 && mark_dad_failed(i, target) {
                return;
            }
            let mut has_target = false;
            {
                let a6 = i.addrs6.lock_irqsave();
                let a6_ref = a6.borrow();
                let mut k = 0usize;
                while k < a6_ref.len()
                    invariant
                        0 <= k <= a6_ref@.len(),
                    decreases a6_ref@.len() - k,
                {
                    if a6_ref[k].0 == target {
                        has_target = true;
                        break;
                    }
                    k += 1;
                }
            }
            if !has_target {
                return;
            }
            let solicited = src != 0;
            if solicited {
                if let Some(m) = lladdr(&d[24..], 1) {
                    learn(net, i, src, m);
                }
            }
            let is_router = net.sysctl.ip6_forwarding.load() != 0
                || net.conf6(&i.name(), "forwarding") != 0
                || net.conf6("all", "forwarding") != 0;
            let flags_b = (if is_router { 0x80 } else { 0 }) | (if solicited { 0x60 } else { 0x20 });
            let mut m = vfs::vops::vec_from_slice(&[136u8, 0, 0, 0, flags_b, 0, 0, 0]);
            vfs::vops::vec_extend_from_slice(&mut m, &vfs::vops::u128_to_be(target));
            vfs::vops::vec_extend_from_slice(&mut m, &[2, 1]);
            vfs::vops::vec_extend_from_slice(&mut m, &i.mac());
            icmp6_send(net, Some(i), target, if solicited { src } else { ALL_NODES }, m, 255);
        }
        136 => {
            if hop != 255 || d.len() < 24 {
                return;
            }
            let target = read_u128_be(d, 8);
            if mark_dad_failed(i, target) {
                return;
            }
            if let Some(m) = lladdr(&d[24..], 2) {
                learn(net, i, target, m);
            }
        }
        137 => {
            if hop != 255 || d.len() < 40 || (src >> 118) != 0x3fa {
                return;
            }
            let ifname = i.name();
            if net.sysctl.ip6_forwarding.load() != 0
                || net.conf6(&ifname, "forwarding") != 0
                || net.conf6("all", "forwarding") != 0
            {
                return;
            }
            let accept = net.conf6(&ifname, "accept_redirects") != 0 || net.conf6("all", "accept_redirects") != 0;
            if !accept {
                return;
            }
            let target = read_u128_be(d, 8);
            let rdst = read_u128_be(d, 24);
            if target == 0 || target == 1 || (target >> 120) == 0xff
                || rdst == 0 || rdst == 1 || (rdst >> 120) == 0xff
            {
                return;
            }
            let is_cur_gw = match net.lookup6(rdst, 0) {
                Some((_, nh, _)) => nh == src || nh == 0,
                None => false,
            };
            if !is_cur_gw {
                return;
            }
            if let Some(m) = lladdr(&d[40..], 2) {
                learn(net, i, target, m);
            }
            let r6 = Route6 { dst: rdst, prefix: 128, gw: target, ifindex: i.index, metric: 0, proto: 5, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN };
            if net.add_route6_opts(r6, true, false).is_ok() {
                super::netlink::notify_route6(net.id, &r6, true);
            }
        }
        134 => {
            if hop == 255 && (src >> 118) == 0x3fa && d.len() >= 16 {
                ra_rcv(net, i, src, d);
            }
        }
        1 | 2 | 3 => {
            if d.len() < 8 + 40 + 4 {
                return;
            }
            // destination unreachable / packet too big / time exceeded: the quoted packet's socket learns of it
            if let Some((qdst, sport, dport, nh)) = parse_icmpv6_quoted_ports(&d[8..]) {
                let e = if d[0] == 2 {
                    super::EMSGSIZE
                } else if d[0] == 1 && d[1] == 4 {
                    super::ECONNREFUSED
                } else {
                    super::EHOSTUNREACH
                };
                let info = if d[0] == 2 { read_u32_be(d, 4) } else { 0 };
                if d[0] == 2 && info >= 1280 {
                    net.record_pmtu(qdst, false, info);
                    super::tcp::on_pmtu(net, qdst, info);
                }
                let quoted = &d[8 + 40..min_usize(d.len(), 8 + 40 + 128)];
                match nh {
                    PROTO_UDP => super::udp::error_icmp_ex(net, sport, qdst, dport, e, src, d[0], d[1], 3, info, hop),
                    PROTO_TCP => {
                        if d[0] == 1 && d[1] == 4 {
                            super::tcp::refused(net, sport, qdst, dport);
                        }
                    }
                    PROTO_ICMPV6 => {
                        if d.len() >= 8 + 40 + 8 {
                            let id = read_u16_be(d, 8 + 40 + 4);
                            super::raw::ping6_error(net, id, qdst, src, e, d[0], d[1], info, hop, quoted);
                        }
                    }
                    _ => {}
                }
                let qsrc = read_u128_be(d, 8 + 8);
                super::raw::raw6_error(net, nh, qsrc, qdst, src, e, d[0], d[1], info, hop, quoted);
            }
        }
        _ => {}
    }
}

/// ndisc_router_discovery() and addrconf_prefix_rcv(): a default route by
/// the router (with lifetime), and an address in each autonomous /64 prefix (with lifetimes).
fn ra_rcv(net: &NetNs, i: &Shared<Iface>, src: Addr, d: &[u8]) {
    let ifname = i.name();
    if net.conf6(&ifname, "accept_ra") == 0 {
        return;
    }
    let Some((cur_hop, lifetime)) = parse_ra_header(d) else { return; };
    if d.len() < 16 { return; }
    if cur_hop > 0 && (cur_hop as i32) >= net.conf6(&ifname, "accept_ra_min_hop_limit") {
        net.set_conf6(&ifname, "hop_limit", cur_hop as i32);
    }
    let reach_ms = read_u32_be(d, 8);
    if reach_ms > 0 {
        let clamped_ms = min_u32(reach_ms, 86_400_000) as i32;
        net.set_neigh(true, &ifname, "base_reachable_time_ms", clamped_ms);
        net.set_neigh(true, &ifname, "gc_stale_time", max_i32(clamped_ms / 1000, 60));
    }
    let retrans_ms = read_u32_be(d, 12);
    if retrans_ms > 0 {
        net.set_neigh(true, &ifname, "retrans_time_ms", min_u32(retrans_ms, 86_400_000) as i32);
    }
    let now = crate::time::now_ns();
    let opts = &d[16..];
    if let Some(m) = lladdr(opts, 1) {
        learn(net, i, src, m);
    }
    if lifetime > 0 {
        let exp = now.saturating_add((lifetime as u64) * 1_000_000_000);
        {
            let mut rr = i.ra_routes.lock_irqsave();
            remove_ra_route(&mut *rr, src);
            rr.push((src, exp));
        }
        let r6 = Route6 { dst: 0, prefix: 0, gw: src, ifindex: i.index, metric: 1024, proto: 9, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN };
        if net.add_route6_opts(r6, true, false).is_ok() {
            super::netlink::notify_route6(net.id, &r6, true);
        }
    } else {
        remove_ra_route(&mut *i.ra_routes.lock_irqsave(), src);
        let _ = net.del_route6_match(0, 0, src, i.index);
    }
    let mac = i.mac();
    let mut o = 0usize;
    while o < opts.len()
        invariant
            0 <= o <= opts@.len(),
        decreases opts@.len() - o,
    {
        if let Some((plen, pflags, valid_lt, pref_lt, prefix, next_o)) = parse_ra_prefix_lifetimes(opts, o) {
            if next_o <= o || next_o > opts.len() { break; }
            if (pflags & 0x40) != 0 && plen == 64 && (prefix >> 118) != 0x3fa {
                let m = iface::mask6(64);
                let ll = iface::link_local(mac);
                let addr = (prefix & m) | (ll & !m);
                if valid_lt == 0 {
                    remove_addr6(&mut *i.addrs6.lock_irqsave(), addr);
                    remove_addr6_meta(&mut *i.addrs6_meta.lock_irqsave(), addr);
                    super::netlink::notify_addr6(net.id, i, addr, 64, false);
                } else {
                    let valid_until = if valid_lt == u32::MAX { u64::MAX } else { now.saturating_add((valid_lt as u64) * 1_000_000_000) };
                    let pref_until = if pref_lt == u32::MAX { u64::MAX } else { now.saturating_add((pref_lt as u64) * 1_000_000_000) };
                    let added = {
                        let mut a6 = i.addrs6.lock_irqsave();
                        let mut exists = false;
                        {
                            let a6_ref = a6.borrow();
                            let mut k = 0usize;
                            while k < a6_ref.len()
                                invariant
                                    0 <= k <= a6_ref@.len(),
                                decreases a6_ref@.len() - k,
                            {
                                if a6_ref[k].0 == addr {
                                    exists = true;
                                    break;
                                }
                                k += 1;
                            }
                        }
                        if !exists {
                            a6.borrow_mut().push((addr, 64));
                            true
                        } else {
                            false
                        }
                    };
                    {
                        let mut meta = i.addrs6_meta.lock_irqsave();
                        remove_addr6_meta(&mut *meta, addr);
                        meta.push(Addr6Meta { addr, prefix: 64, flags: 0, dad_tries: 0, dad_deadline: 0, valid_until, pref_until });
                    }
                    if added {
                        super::netlink::notify_addr6(net.id, i, addr, 64, true);
                    }
                }
            }
            o = next_o;
            continue;
        }
        let Some((opt, next_o)) = next_ra_opt(opts, o, mac) else { break; };
        if let RaOpt::Mtu { mtu } = opt {
            if mtu >= 1280 && mtu <= i.mtu.load() {
                i.mtu.store(mtu);
            }
        }
        o = next_o;
    }
}

/// Neighbour solicitations, NUD ageing, DAD completion, and RA route/prefix lifetime expiry.
pub fn nd_tick(now: u64) {
    let nss = iface::all_netns();
    let mut ni = 0usize;
    while ni < nss.len()
        decreases nss@.len() - ni,
    {
        let net = &nss[ni];
        let mut actions: Vec<(u128, u32, Option<[u8; 6]>, u8, Vec<Vec<u8>>)> = Vec::new();
        {
            let mut t = net.nd.lock_irqsave();
            let keys = vfs::vops::btree_keys(&*t);
            let mut ki = 0usize;
            while ki < keys.len()
                decreases keys@.len() - ki,
            {
                let a = keys[ki];
                ki += 1;
                let Some(n) = t.get_mut(&a) else { continue; };
                if (n.state & ip::NUD_PERMANENT) != 0 || n.next > now {
                    continue;
                }
                let (ns, tries, next, act) = ip::nud_on_timer(n.state, n.tries, now, 1_000_000_000, 60_000_000_000);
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
                    if let Some(m) = mac {
                        if let Some(src) = i.link_local6() {
                            let mut msg = vfs::vops::vec_from_slice(&[135u8, 0, 0, 0, 0, 0, 0, 0]);
                            vfs::vops::vec_extend_from_slice(&mut msg, &vfs::vops::u128_to_be(a));
                            vfs::vops::vec_extend_from_slice(&mut msg, &[1, 1]);
                            vfs::vops::vec_extend_from_slice(&mut msg, &i.mac());
                            vfs::vops::vec_set(&mut msg, 2, 0);
                            vfs::vops::vec_set(&mut msg, 3, 0);
                            let c = csum_fold(csum_add(pseudo(src, a, PROTO_ICMPV6, msg.len()), &msg));
                            vfs::vops::slice_copy(&mut msg.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
                            let mut pk = Vec::new();
                            vfs::vops::vec_extend_from_slice(&mut pk, &[0x60, 0, 0, 0]);
                            vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u16_to_be(msg.len() as u16));
                            pk.push(PROTO_ICMPV6);
                            pk.push(255);
                            vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u128_to_be(src));
                            vfs::vops::vec_extend_from_slice(&mut pk, &vfs::vops::u128_to_be(a));
                            vfs::vops::vec_extend_from_slice(&mut pk, &msg);
                            ip::eth_send(&i, m, 0x86dd, &pk);
                        }
                    } else {
                        solicit(&i, a);
                    }
                }
            } else if act == 2 {
                let mut pi = 0usize;
                while pi < pend.len()
                    decreases pend@.len() - pi,
                {
                    if let Some((qdst, sport, dport, nh)) = parse_icmpv6_quoted_ports(&pend[pi]) {
                        if nh == PROTO_UDP {
                            super::udp::error_icmp_ex(net, sport, qdst, dport, super::EHOSTUNREACH, a, 0, 0, 1, 0, 0);
                        }
                    }
                    pi += 1;
                }
            }
            ai += 1;
        }
        let all_ifs = net.all();
        let mut ii = 0usize;
        while ii < all_ifs.len()
            decreases all_ifs@.len() - ii,
        {
            let i = &all_ifs[ii];
            let mut expired_rts = Vec::new();
            {
                let mut rr = i.ra_routes.lock_irqsave();
                let old_rr = vfs::vops::mem_replace(&mut *rr, Vec::new());
                let mut k = 0usize;
                while k < old_rr.len()
                    decreases old_rr@.len() - k,
                {
                    if old_rr[k].1 <= now {
                        expired_rts.push(old_rr[k].0);
                    } else {
                        rr.push(old_rr[k]);
                    }
                    k += 1;
                }
            }
            let mut rk = 0usize;
            while rk < expired_rts.len()
                decreases expired_rts@.len() - rk,
            {
                let _ = net.del_route6_match(0, 0, expired_rts[rk], i.index);
                rk += 1;
            }
            let mut expired_addrs = Vec::new();
            {
                let mut meta = i.addrs6_meta.lock_irqsave();
                let old_meta = vfs::vops::mem_replace(&mut *meta, Vec::new());
                let mut k = 0usize;
                while k < old_meta.len()
                    decreases old_meta@.len() - k,
                {
                    let mut e = old_meta[k];
                    if (e.flags & IFA_F_TENTATIVE) != 0 && e.dad_deadline <= now {
                        e.flags &= !IFA_F_TENTATIVE;
                    }
                    if e.valid_until != u64::MAX && e.valid_until <= now {
                        expired_addrs.push((e.addr, e.prefix));
                    } else {
                        meta.push(e);
                    }
                    k += 1;
                }
            }
            let mut ek = 0usize;
            while ek < expired_addrs.len()
                decreases expired_addrs@.len() - ek,
            {
                let (addr, plen) = expired_addrs[ek];
                remove_addr6(&mut *i.addrs6.lock_irqsave(), addr);
                super::netlink::notify_addr6(net.id, i, addr, plen, false);
                ek += 1;
            }
            ii += 1;
        }
        ni += 1;
    }
}

/// /proc/net/ipv6_neigh-like rows for the neighbour table: (address, mac, ifindex, state).
pub fn neighbours_ns(net: &NetNs) -> Vec<(Addr, [u8; 6], u32, u16)> {
    let mut out = Vec::new();
    let t = net.nd.lock_irqsave();
    let keys = vfs::vops::btree_keys(&*t);
    let mut ki = 0usize;
    while ki < keys.len()
        decreases keys@.len() - ki,
    {
        let a = keys[ki];
        if let Some(n) = t.get(&a) {
            if let Some(m) = n.mac {
                out.push((a, m, n.ifindex, n.state));
            }
        }
        ki += 1;
    }
    out
}

} // verus!
