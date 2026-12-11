// SPDX-License-Identifier: Apache-2.0
//! UDP for both families: net/ipv4/udp.c and net/ipv6/udp.c. Sockets are
//! found by namespace, local port and address (an AF_INET6 socket bound to
//! the wildcard takes IPv4 too, unless IPV6_V6ONLY); each keeps a queue of
//! datagrams with their source. MSG_MORE and UDP_CORK build one datagram
//! from several sends, as udp_sendmsg()'s pending frame does, and a close
//! drops what was pending (udp_destroy_sock()).
extern crate alloc;

use super::inet::{self, Addr, IpOpts, Ipv6Opts};
use super::ip;
use super::*;
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use sync::hooks::AtomicU16Cell;
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::udp::*;

verus! {

enum DgramBuf {
    Inline([u8; 64], u8),
    Heap(Vec<u8>),
}

impl DgramBuf {
    closed spec fn view_len(&self) -> nat {
        match self {
            DgramBuf::Inline(_, n) => if (*n as nat) <= 64 { *n as nat } else { 64 },
            DgramBuf::Heap(v) => v@.len(),
        }
    }

    fn from_slice(src: &[u8]) -> (res: Self)
        ensures
            res.view_len() == src@.len(),
    {
        if src.len() <= 64 {
            let mut arr = [0u8; 64];
            vfs::vops::slice_copy(&mut arr[..src.len()], src);
            DgramBuf::Inline(arr, src.len() as u8)
        } else {
            DgramBuf::Heap(vfs::vops::vec_from_slice(src))
        }
    }

    fn as_slice(&self) -> (res: &[u8])
        ensures
            res@.len() == self.view_len(),
    {
        match self {
            DgramBuf::Inline(arr, n) => {
                let u = *n as usize;
                if u <= 64 { &arr[..u] } else { &arr[..64] }
            }
            DgramBuf::Heap(v) => v.as_slice(),
        }
    }

    fn len(&self) -> (res: usize)
        ensures
            res == self.view_len(),
    {
        match self {
            DgramBuf::Inline(_, n) => {
                let u = *n as usize;
                if u <= 64 { u } else { 64 }
            }
            DgramBuf::Heap(v) => v.len(),
        }
    }

    fn dup(&self) -> (res: Self)
        ensures
            res.view_len() == self.view_len(),
    {
        match self {
            DgramBuf::Inline(arr, n) => DgramBuf::Inline(*arr, *n),
            DgramBuf::Heap(v) => DgramBuf::Heap(vfs::vops::vec_from_slice(v)),
        }
    }
}

struct Dgram {
    data: DgramBuf,
    src: Addr,
    sport: u16,
    dst: Addr,
    dport: u16,
    ifindex: u32,
    ttl: u8,
    tos: u8,
    frag_max: u16,
    ip_opts: Vec<u8>,
}

impl Dgram {
    fn dup(&self) -> (res: Self)
        ensures
            res.data.view_len() == self.data.view_len(),
    {
        Dgram {
            data: self.data.dup(),
            src: self.src,
            sport: self.sport,
            dst: self.dst,
            dport: self.dport,
            ifindex: self.ifindex,
            ttl: self.ttl,
            tos: self.tos,
            frag_max: self.frag_max,
            ip_opts: if self.ip_opts.is_empty() { Vec::new() } else { vfs::vops::vec_from_slice(&self.ip_opts) },
        }
    }
}

impl Clone for Dgram {
    fn clone(&self) -> Self {
        self.dup()
    }
}

#[derive(Clone, Copy)]
struct ErrEntry {
    dst: Addr,
    dport: u16,
    offender: Addr,
    err: i32,
    ty: u8,
    code: u8,
    v6: bool,
    origin: u8,
    info: u32,
    ttl: u8,
}

struct Inner {
    lip: Addr, lport: u16,
    bound_addr: bool,
    rip: Addr, rport: u16, // connected peer, rport 0 if none
    rx: VecDeque<Dgram>,
    errq: VecDeque<ErrEntry>,
    rx_bytes: usize,
    err: i32,
    /// MSG_MORE / UDP_CORK: the datagram being built, and where it goes
    cork: Option<(Addr, u16, Vec<u8>)>,
    corked: bool, // UDP_CORK
    send_cscov: u16,
    recv_cscov: u16,
    shut_rd: bool,
    shut_wr: bool,
}

pub struct Udp {
    common: Common,
    ip: IpOpts,
    ip6: Ipv6Opts,
    family: AtomicU16Cell,
    lport_fast: AtomicU16Cell,
    proto: u8,
    inner: SpinLock<Inner>,
    me: WeakShared<Udp>,
    id: u64,
}

exec static UDP_CLASS: LockClass = LockClass::new("udp_sock");
exec static TABLE_CLASS: LockClass = LockClass::new("udp_table");
exec static TABLE: SpinLock<Vec<(u16, WeakShared<Udp>)>> = SpinLock::new(&TABLE_CLASS, Vec::new());

pub fn create_proto(family: u16, proto: u8) -> super::SocketHandle {
    let s = Shared::new_cyclic(|me| {
        let id = me.id();
        Udp {
            common: Common::new(),
            ip: IpOpts::new(),
            ip6: Ipv6Opts::new(),
            me,
            id,
            family: AtomicU16Cell::new(family),
            lport_fast: AtomicU16Cell::new(0),
            proto,
            inner: SpinLock::new(&UDP_CLASS, Inner {
                lip: inet::any_for(family),
                lport: 0,
                bound_addr: false,
                rip: inet::any_for(family),
                rport: 0,
                rx: VecDeque::new(),
                errq: VecDeque::new(),
                rx_bytes: 0,
                err: 0,
                cork: None,
                corked: false,
                send_cscov: 0,
                recv_cscov: 0,
                shut_rd: false,
                shut_wr: false,
            }),
        }
    });
    super::SocketHandle::Udp(s)
}

fn bound() -> Vec<Shared<Udp>> {
    let mut t = TABLE.lock();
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
        if let Some((pt, w)) = rev.pop() {
            if w.strong_count() > 0 {
                if let Some(s) = w.upgrade() { out.push(s); }
                t.push((pt, w));
            }
        }
    }
    out
}

fn snapshot_udp_ports(self_id: u64, ns: u32, proto: u8) -> Vec<(u16, Addr, u16, bool, bool, bool, u32)> {
    let socks = bound();
    let mut out: Vec<(u16, Addr, u16, bool, bool, bool, u32)> = Vec::with_capacity(socks.len());
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.id == self_id || s.common.ns.id != ns || s.proto != proto { continue; }
        let sfam = s.family.load();
        let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
        let (lport, lip) = {
            let g = s.inner.lock();
            (g.lport, g.lip)
        };
        out.push((lport, lip, sfam, sv6, s.common.reuseaddr.load(), s.common.reuseport.load(), s.common.uid.load()));
    }
    out
}

fn udp_port_used_snapped(
    port: u16,
    lip: Addr,
    fam: u16,
    v6: bool,
    reuse: bool,
    my_rp: bool,
    my_uid: u32,
    snap: &Vec<(u16, Addr, u16, bool, bool, bool, u32)>,
) -> bool {
    let mut si: usize = 0;
    while si < snap.len()
        invariant
            0 <= si <= snap@.len(),
        decreases snap@.len() - si,
    {
        let &(sport, slip, sfam, sv6, sreuse, sreuseport, suid) = &snap[si];
        si += 1;
        if sport == port && inet::overlap((slip, sfam, sv6), (lip, fam, v6)) {
            let ok = (reuse && sreuse) || (my_rp && sreuseport && my_uid == suid);
            if !ok {
                return true;
            }
        }
    }
    false
}

impl Udp {
    /// udp_lib_lport_inuse(): another socket of this namespace holds `port`
    /// for an overlapping address (SO_REUSEADDR or same-EUID SO_REUSEPORT on both lets them share).
    fn port_used(&self, port: u16, lip: Addr, reuse: bool) -> bool {
        let ns = self.common.ns.id;
        let fam = self.family.load();
        let v6 = fam == AF_INET6 && self.ip6.v6only.load();
        let my_rp = self.common.reuseport.load();
        let my_uid = self.common.uid.load();
        let socks = bound();
        let mut si: usize = 0;
        while si < socks.len()
            decreases socks@.len() - si,
        {
            let s = &socks[si];
            si += 1;
            if s.id == self.id || s.common.ns.id != ns || s.proto != self.proto { continue; }
            let sfam = s.family.load();
            let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
            let g = s.inner.lock();
            if g.lport == port && inet::overlap((g.lip, sfam, sv6), (lip, fam, v6)) {
                let ok = (reuse && s.common.reuseaddr.load()) || (my_rp && s.common.reuseport.load() && my_uid == s.common.uid.load());
                if !ok {
                    return true;
                }
            }
        }
        false
    }

    fn autobind(&self) -> Result<(), i32> {
        let lip = {
            let g = self.inner.lock();
            if g.lport != 0 { return Ok(()); }
            g.lip
        };
        let srng = self.ip.local_port_range.load();
        let fam = self.family.load();
        let v6 = fam == AF_INET6 && self.ip6.v6only.load();
        let my_rp = self.common.reuseport.load();
        let my_uid = self.common.uid.load();
        let snap = snapshot_udp_ports(self.id, self.common.ns.id, self.proto);
        let Some(p) = inet::pick_port_ns(&self.common.ns, srng, |p| udp_port_used_snapped(p, lip, fam, v6, false, my_rp, my_uid, &snap)) else {
            return Err(EAGAIN);
        };
        self.inner.lock().lport = p;
        self.lport_fast.store(p);
        let mut t = TABLE.lock();
        let mut found = false;
        let mut k: usize = 0;
        {
            let tref = t.borrow_mut();
            while k < tref.len()
                invariant
                    0 <= k <= tref@.len(),
                decreases tref@.len() - k,
            {
                if tref[k].1.id() == self.id {
                    tref[k].0 = p;
                    found = true;
                    break;
                }
                k += 1;
            }
        }
        if !found { t.borrow_mut().push((p, self.me.clone())); }
        Ok(())
    }

    fn hop(&self, dst: Addr, meta: &SendMeta) -> u8 {
        if let Some(t) = meta.ttl { return t; }
        if inet::is_v4(dst) {
            if inet::v4_of(dst) >> 28 == 0xe { self.ip.mc_ttl.load_relaxed() as u8 }
            else { self.ip.ttl.load_relaxed() as u8 }
        } else if inet::is_multicast(dst) {
            let h = self.ip6.mc_hops.load();
            if h < 0 { 1 } else { h as u8 }
        } else {
            self.ip6.hop_limit()
        }
    }

    fn output_pkt(&self, src: Addr, dst: Addr, dport: u16, u: &[u8], meta: &SendMeta, oif: u32) -> Result<(), i32> {
        let net = &self.common.ns;
        if inet::is_v4(dst) {
            net.snmp.udp_out_datagrams.fetch_add(1);
            let tos = match meta.tos { Some(t) => t, None => self.ip.tos.load_relaxed() as u8 };
            let (set_df, forbid_frag) = self.ip.df_mode();
            let mut opts_buf = [0u8; 40];
            let mut opts_len: usize = 0;
            if meta.opts.is_none() && self.ip.has_options.load_relaxed() {
                let sock_opts = self.ip.options.lock_irqsave();
                let s_slice = sock_opts.as_slice();
                let n = min_usize(s_slice.len(), 40);
                vfs::vops::slice_copy(&mut opts_buf[..n], &s_slice[..n]);
                opts_len = n;
            }
            let ip_opts: &[u8] = match &meta.opts { Some(v) => v.as_slice(), None => &opts_buf[..opts_len] };
            let fwmark = match meta.mark { Some(m) => m, None => self.common.mark.load_relaxed() };
            let uid = crate::perm::current_uid();
            let res = ip::output_opts_full_mark(
                net,
                inet::v4_of(src),
                inet::v4_of(dst),
                self.proto,
                u,
                self.hop(dst, meta),
                tos,
                set_df,
                forbid_frag,
                oif,
                self.ip.mc_loop.load_relaxed(),
                ip_opts,
                fwmark,
                uid,
            );
            if res == Err(EMSGSIZE) && self.ip.recverr.load_relaxed() {
                let mtu = match ip::route_mtu_oif(net, inet::v4_of(dst), oif) { Some(m) => m, None => 1500 };
                let mut g = self.inner.lock();
                if g.errq.len() < 64 {
                    g.errq.push_back(ErrEntry {
                        dst,
                        dport,
                        offender: src,
                        err: EMSGSIZE,
                        ty: 0,
                        code: 0,
                        v6: false,
                        origin: 1,
                        info: mtu,
                        ttl: 0,
                    });
                }
                vfs::vops::drop_val(g);
                self.common.wake();
            }
            res
        } else {
            net.snmp.udp6_out_datagrams.fetch_add(1);
            let rt = if self.ip6.has_rthdr.load_relaxed() {
                match &*self.ip6.rthdr.lock_irqsave() { Some(v) => Some(vfs::vops::vec_from_slice(v)), None => None }
            } else {
                None
            };
            let rt_ref = match &rt { Some(v) => Some(v.as_slice()), None => None };
            let tc = match meta.tos { Some(t) => t, None => self.ip6.tclass.load_relaxed() as u8 };
            let md = self.ip6.mtu_discover.load_relaxed();
            let forbid_frag = md == 2 || md == 3 || md == 4;
            let fwmark = match meta.mark { Some(m) => m, None => self.common.mark.load_relaxed() };
            let uid = crate::perm::current_uid();
            let res = super::ipv6::output_tc_mc_mark(net, src, dst, self.proto, u, self.hop(dst, meta), tc, rt_ref, oif, self.ip6.mtu.load_relaxed(), self.ip6.mc_loop.load_relaxed(), forbid_frag, fwmark, uid);
            if res == Err(EMSGSIZE) && self.ip6.has_flag(25) {
                let mut mtu = match net.route_mtu6(dst, oif) { Some(m) => m, None => 1500 };
                let smtu = self.ip6.mtu.load();
                if smtu != 0 { mtu = min_u32(mtu, smtu); }
                let mut g = self.inner.lock();
                if g.errq.len() < 64 {
                    g.errq.push_back(ErrEntry {
                        dst,
                        dport,
                        offender: src,
                        err: EMSGSIZE,
                        ty: 0,
                        code: 0,
                        v6: true,
                        origin: 1,
                        info: mtu,
                        ttl: 0,
                    });
                }
                vfs::vops::drop_val(g);
                self.common.wake();
            }
            res
        }
    }

    fn output(&self, src: Addr, sport: u16, dst: Addr, dport: u16, data: &[u8], meta: &SendMeta) -> Result<(), i32> {
        let net = &self.common.ns;
        let is_v4 = inet::is_v4(dst);
        let bdev = self.common.bound_dev.load_relaxed();
        let uif = if is_v4 { self.ip.unicast_if.load_relaxed() } else { 0 };
        let mut oif = match meta.oif { Some(o) => o, None => if bdev != 0 { bdev } else { uif } };
        if self.proto == ip::PROTO_UDP
            && meta.opts.is_none()
            && meta.src.is_none()
            && meta.mark.is_none()
            && (oif == 0 || oif == net.lo.index)
            && data.len() <= udp_max_payload(is_v4)
            && !net.has_custom_rules.load_relaxed()
            && !net.lo_route_custom.load_relaxed()
            && net.lo.up()
            && !super::xfrm::XFRM_ACTIVE.load_relaxed()
            && !super::xtables::XTABLES_ACTIVE.load_relaxed()
            && !super::BPF_SOCKMAP_ACTIVE.load_relaxed()
            && !crate::sched::in_atomic_uaccess()
        {
            let lo_ok = if is_v4 {
                (inet::v4_of(dst) >> 24) == 127
                    && net.lo.has_127_slash8.load_relaxed()
                    && !super::packet::PKT_LO_IPV4.load_relaxed()
                    && super::raw::RAW4_UDP_ACTIVE.load_relaxed() == 0
            } else {
                dst == 1u128
                    && !self.ip6.has_sticky_pktinfo.load_relaxed()
                    && !self.ip6.has_rthdr.load_relaxed()
                    && net.lo.has_lo6.load_relaxed()
                    && !super::packet::PKT_LO_IPV6.load_relaxed()
                    && super::raw::RAW6_UDP_ACTIVE.load_relaxed() == 0
            };
            if lo_ok {
                let dsrc = if !inet::is_any(src) {
                    src
                } else if is_v4 {
                    inet::v4(iface::LOOP4)
                } else {
                    1u128
                };
                let ifindex = net.lo.index;
                let mut c0: Option<Shared<Udp>> = None;
                let mut ncand: usize = 0;
                {
                    let t = TABLE.lock();
                    let tref = t.borrow();
                    let mut ti: usize = 0;
                    while ti < tref.len()
                        invariant
                            0 <= ti <= tref@.len(),
                        decreases tref@.len() - ti,
                    {
                        if tref[ti].0 == dport {
                            if let Some(s) = tref[ti].1.upgrade() {
                                if s.common.ns.id == net.id && s.proto == ip::PROTO_UDP {
                                    let sbdev = s.common.bound_dev.load_relaxed();
                                    if sbdev == 0 || sbdev == ifindex {
                                        if ncand == 0 {
                                            c0 = Some(s);
                                        }
                                        ncand = ncand.saturating_add(1);
                                        if ncand > 1 {
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                        ti += 1;
                    }
                }
                if ncand == 1 {
                    if let Some(rs) = c0 {
                        if !rs.common.has_filter.load_relaxed() {
                            let sfam = rs.family.load_relaxed();
                            let sv6 = sfam == AF_INET6 && rs.ip6.v6only.load();
                            let limit = rs.common.rcvbuf.load_relaxed() as usize;
                            let charge = udp_dgram_charge(data.len());
                            let ttl_v = self.hop(dst, meta);
                            let tos_v = if is_v4 {
                                match meta.tos { Some(t) => t, None => self.ip.tos.load_relaxed() as u8 }
                            } else {
                                match meta.tos { Some(t) => t, None => self.ip6.tclass.load_relaxed() as u8 }
                            };
                            let mut rg = rs.inner.lock();
                            let rref = rg.borrow_mut();
                            let matched = rref.lport == dport
                                && inet::accepts(rref.lip, sfam, sv6, dst)
                                && (rref.rport == 0 || (rref.rip == dsrc && rref.rport == sport));
                            if matched {
                                if udp_can_enqueue(rref.rx_bytes, charge, limit, rref.rx.len(), rref.shut_rd) {
                                    rref.rx_bytes += charge;
                                    rref.rx.push_back(Dgram {
                                        data: DgramBuf::from_slice(data),
                                        src: dsrc,
                                        sport,
                                        dst,
                                        dport,
                                        ifindex,
                                        ttl: ttl_v,
                                        tos: tos_v,
                                        frag_max: 0,
                                        ip_opts: Vec::new(),
                                    });
                                }
                                vfs::vops::drop_val(rg);
                                let ip_hdr_b: u64 = if is_v4 { 20u64 } else { 40u64 };
                                let pkt_b = (data.len() as u64).saturating_add(8u64 + ip_hdr_b);
                                net.lo.stats.tx_packets.fetch_add_relaxed(1);
                                net.lo.stats.tx_bytes.fetch_add_relaxed(pkt_b);
                                net.lo.stats.rx_packets.fetch_add_relaxed(1);
                                net.lo.stats.rx_bytes.fetch_add_relaxed(pkt_b);
                                if is_v4 {
                                    net.snmp.udp_out_datagrams.fetch_add_relaxed(1);
                                    net.snmp.ip_out_requests.fetch_add_relaxed(1);
                                    net.snmp.ip_in_receives.fetch_add_relaxed(1);
                                    net.snmp.ip_in_delivers.fetch_add_relaxed(1);
                                    net.snmp.udp_in_datagrams.fetch_add_relaxed(1);
                                } else {
                                    net.snmp.udp6_out_datagrams.fetch_add_relaxed(1);
                                    net.snmp.ip6_out_requests.fetch_add_relaxed(1);
                                    net.snmp.ip6_in_receives.fetch_add_relaxed(1);
                                    net.snmp.ip6_in_delivers.fetch_add_relaxed(1);
                                    net.snmp.udp6_in_datagrams.fetch_add_relaxed(1);
                                }
                                rs.common.wake();
                                return Ok(());
                            }
                        }
                    }
                }
            }
        }
        if is_v4 {
            let max4 = MAX4;
            if data.len() > max4 { return Err(EMSGSIZE); }
        } else if data.len() > MAX6 {
            return Err(EMSGSIZE);
        }
        let len = 8 + data.len();
        if oif == 0 && inet::is_multicast(dst) {
            oif = if is_v4 { self.ip.mc_if.load_relaxed() } else { self.ip6.mc_if.load() };
        }
        let sticky6 = if !is_v4 && self.ip6.has_sticky_pktinfo.load_relaxed() {
            *self.ip6.sticky_pktinfo.lock_irqsave()
        } else {
            None
        };
        if oif == 0 {
            if let Some((_, si)) = sticky6 {
                if si != 0 { oif = si; }
            }
        }
        let fwmark = match meta.mark { Some(m) => m, None => self.common.mark.load_relaxed() };
        let uid = crate::perm::current_uid();
        let src = if let Some(ms) = meta.src {
            ms
        } else if let Some((sa, _)) = sticky6 {
            if !inet::is_any(sa) {
                sa
            } else if !inet::is_any(src) {
                src
            } else if oif != 0 {
                if is_v4 {
                    match net.lookup_oif_mark(inet::v4_of(dst), oif, fwmark, uid) { Some(r) => inet::v4(r.2), None => return Err(ENETUNREACH) }
                } else {
                    match net.lookup6_mark(dst, oif, fwmark, uid) { Some(r) => r.2, None => return Err(ENETUNREACH) }
                }
            } else {
                match ip::route_src_mark(net, dst, fwmark, uid) { Some(s) => s, None => return Err(ENETUNREACH) }
            }
        } else if !inet::is_any(src) {
            src
        } else if oif != 0 {
            if is_v4 {
                match net.lookup_oif_mark(inet::v4_of(dst), oif, fwmark, uid) { Some(r) => inet::v4(r.2), None => return Err(ENETUNREACH) }
            } else {
                match net.lookup6_mark(dst, oif, fwmark, uid) { Some(r) => r.2, None => return Err(ENETUNREACH) }
            }
        } else {
            match ip::route_src_mark(net, dst, fwmark, uid) { Some(s) => s, None => return Err(ENETUNREACH) }
        };
        let (len_field, csum_len) = if self.proto == ip::PROTO_UDPLITE {
            let scov = self.inner.lock().send_cscov;
            udplite_send_cov(scov, len)
        } else {
            (len as u16, len)
        };
        let do_csum = self.proto == ip::PROTO_UDPLITE || !(is_v4 && self.common.no_check.load_relaxed());
        if len <= 72 {
            let mut u = [0u8; 72];
            vfs::vops::slice_copy(&mut u[0..2], &vfs::vops::u16_to_be(sport));
            vfs::vops::slice_copy(&mut u[2..4], &vfs::vops::u16_to_be(dport));
            vfs::vops::slice_copy(&mut u[4..6], &vfs::vops::u16_to_be(len_field));
            vfs::vops::slice_copy(&mut u[8..len], data);
            if do_csum {
                let mut c = ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, self.proto, len), &u[..csum_len]));
                if c == 0 { c = 0xffff; }
                vfs::vops::slice_copy(&mut u[6..8], &vfs::vops::u16_to_be(c));
            }
            self.output_pkt(src, dst, dport, &u[..len], meta, oif)
        } else if len <= 264 {
            let mut u = [0u8; 264];
            vfs::vops::slice_copy(&mut u[0..2], &vfs::vops::u16_to_be(sport));
            vfs::vops::slice_copy(&mut u[2..4], &vfs::vops::u16_to_be(dport));
            vfs::vops::slice_copy(&mut u[4..6], &vfs::vops::u16_to_be(len_field));
            vfs::vops::slice_copy(&mut u[8..len], data);
            if do_csum {
                let mut c = ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, self.proto, len), &u[..csum_len]));
                if c == 0 { c = 0xffff; }
                vfs::vops::slice_copy(&mut u[6..8], &vfs::vops::u16_to_be(c));
            }
            self.output_pkt(src, dst, dport, &u[..len], meta, oif)
        } else {
            let mut u = build_udp_pkt(sport, dport, len_field, data);
            if do_csum {
                let mut c = ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, self.proto, len), &u[..csum_len]));
                if c == 0 { c = 0xffff; }
                vfs::vops::slice_copy(&mut u.as_mut_slice()[6..8], &vfs::vops::u16_to_be(c));
            }
            self.output_pkt(src, dst, dport, u.as_slice(), meta, oif)
        }
    }

    fn sockmap_ingress_avail(&self) -> usize {
        if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
            let hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
            match hook { Some(h) => h.ingress_avail(self.common.cookie), None => 0 }
        } else {
            0
        }
    }

    fn poll_cur(&self) -> u16 {
        let ing = self.sockmap_ingress_avail();
        let g = self.inner.lock();
        let mut r = POLLOUT;
        if ing > 0 || (g.rx.len() != 0) || g.shut_rd { r |= POLLIN; }
        if g.err != 0 || !vfs::vops::vecdeque_is_empty(&g.errq) { r |= POLLERR; }
        r
    }

    fn rx_ready(&self) -> bool {
        let ing = self.sockmap_ingress_avail();
        let g = self.inner.lock();
        ing > 0 || (g.rx.len() != 0) || g.err != 0 || g.shut_rd
    }
}

/// udp_rcv() / udpv6_rcv(): false if no socket wants it (the caller sends
/// port unreachable).
fn udp_rcv_collect_cands(
    socks: &Vec<Shared<Udp>>,
    net_id: u32,
    proto: u8,
    src: Addr,
    sport: u16,
    dst: Addr,
    dport: u16,
    ifindex: u32,
    eff_cov: usize,
    bcast: bool,
) -> Vec<(u8, Shared<Udp>)> {
    let mut cands: Vec<(u8, Shared<Udp>)> = Vec::new();
    let mut si: usize = 0;
    while si < socks.len()
        invariant
            0 <= si <= socks@.len(),
        decreases socks@.len() - si,
    {
        let s = socks[si].clone();
        si += 1;
        if s.common.ns.id != net_id || s.proto != proto { continue; }
        let bdev = s.common.bound_dev.load();
        if bdev != 0 && ifindex != 0 && bdev != ifindex { continue; }
        let sfam = s.family.load();
        let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
        let g = s.inner.lock();
        if proto == ip::PROTO_UDPLITE && !udplite_cscov_accepts(eff_cov, g.recv_cscov) { continue; }
        if g.lport != dport { continue; }
        if !bcast && !inet::accepts(g.lip, sfam, sv6, dst) { continue; }
        if bcast && !inet::is_any(g.lip) && g.lip != dst { continue; }
        if g.rport != 0 && (g.rip != src || g.rport != sport) { continue; }
        let score = udp_score(inet::is_any(g.lip), g.rport);
        vfs::vops::drop_val(g);
        if inet::is_multicast(dst) {
            if inet::is_v4(dst) {
                let has_g = !s.ip.groups.lock_irqsave().is_empty();
                if has_g && !s.ip.allows_src(inet::v4_of(dst), ifindex, inet::v4_of(src)) { continue; }
            } else {
                let has_g = !s.ip6.groups.lock_irqsave().is_empty();
                if has_g && !s.ip6.allows_src(dst, ifindex, src) { continue; }
            }
        }
        cands.push((score, s));
    }
    cands
}

fn udp_rcv_sort_cands(cands: &mut Vec<(u8, Shared<Udp>)>) {
    if cands.len() <= 1 {
        return;
    }
    let _clen = cands.len();
    let mut i: usize = 1;
    while i < cands.len()
        invariant
            1 <= i <= cands@.len(),
            cands@.len() == _clen,
        decreases cands@.len() - i,
    {
        let cur = (cands[i].0, cands[i].1.clone());
        let mut j = i;
        while j > 0 && cands[j - 1].0 < cur.0
            invariant
                0 <= j <= i,
                i < cands@.len(),
                cands@.len() == _clen,
            decreases j,
        {
            let prev = (cands[j - 1].0, cands[j - 1].1.clone());
            vfs::vops::vec_set(cands, j, prev);
            j -= 1;
        }
        vfs::vops::vec_set(cands, j, cur);
        i += 1;
    }
}

pub fn rcv_meta(net: &super::ns::NetNs, src: Addr, dst: Addr, d: &[u8], ifindex: u32, proto: u8, ttl: u8, tos: u8, frag_max: u16, ip_opts: &[u8]) -> bool {
    let Some((sport, dport, len, csum_len, ck, eff_cov)) = parse_udp_rcv(d, proto) else { return true };
    let is_v4 = inet::is_v4(dst);
    // a zero checksum means none over IPv4 UDP; over IPv6 or UDPLite it is invalid
    if (ck != 0 || !is_v4 || proto == ip::PROTO_UDPLITE)
        && ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, proto, len), &d[..csum_len])) != 0 {
        net.snmp.udp_csum_errors.fetch_add(1);
        net.snmp.udp_in_errors.fetch_add(1);
        return true;
    }
    let bcast = (is_v4 && net.is_broadcast(inet::v4_of(dst))) || inet::is_multicast(dst);
    // Fast unicast path: scan TABLE in-place without allocating bound()/cands Vecs
    // and fuse the socket check + rx enqueue into a single inner lock when 1 socket matches dport.
    if !bcast {
        let mut c0: Option<Shared<Udp>> = None;
        let mut c1: Option<Shared<Udp>> = None;
        let mut c2: Option<Shared<Udp>> = None;
        let mut c3: Option<Shared<Udp>> = None;
        let mut ncand: usize = 0;
        {
            let t = TABLE.lock();
            let tref = t.borrow();
            let mut ti: usize = 0;
            while ti < tref.len()
                invariant
                    0 <= ti <= tref@.len(),
                decreases tref@.len() - ti,
            {
                if tref[ti].0 == dport {
                    if let Some(s) = tref[ti].1.upgrade() {
                        if s.common.ns.id == net.id
                            && s.proto == proto
                        {
                        let bdev = s.common.bound_dev.load_relaxed();
                        if bdev == 0 || ifindex == 0 || bdev == ifindex {
                            if ncand == 0 {
                                c0 = Some(s);
                            } else if ncand == 1 {
                                c1 = Some(s);
                            } else if ncand == 2 {
                                c2 = Some(s);
                            } else if ncand == 3 {
                                c3 = Some(s);
                            }
                            ncand = ncand.saturating_add(1);
                            if ncand > 4 {
                                break;
                            }
                        }
                        }
                    }
                }
                ti += 1;
            }
        }
        if ncand == 0 {
            if is_v4 {
                net.snmp.udp_no_ports.fetch_add(1);
            }
            return false;
        }
        if ncand == 1 {
            if let Some(s) = c0 {
                let sfam = s.family.load_relaxed();
                let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
                let no_hooks = !s.common.has_filter.load_relaxed()
                    && !super::BPF_SOCKMAP_ACTIVE.load_relaxed();
                let payload = &d[8..len];
                if no_hooks {
                    let limit = s.common.rcvbuf.load_relaxed() as usize;
                    let charge = udp_dgram_charge(payload.len());
                    let mut g = s.inner.lock();
                    let gref = g.borrow_mut();
                    let ok = !(proto == ip::PROTO_UDPLITE && !udplite_cscov_accepts(eff_cov, gref.recv_cscov))
                        && gref.lport == dport
                        && inet::accepts(gref.lip, sfam, sv6, dst)
                        && (gref.rport == 0 || (gref.rip == src && gref.rport == sport));
                    if !ok {
                        vfs::vops::drop_val(g);
                        if is_v4 {
                            net.snmp.udp_no_ports.fetch_add(1);
                        }
                        return false;
                    }
                    if udp_can_enqueue(gref.rx_bytes, charge, limit, gref.rx.len(), gref.shut_rd) {
                        gref.rx_bytes += charge;
                        gref.rx.push_back(Dgram {
                            data: DgramBuf::from_slice(payload),
                            src,
                            sport,
                            dst,
                            dport,
                            ifindex,
                            ttl,
                            tos,
                            frag_max,
                            ip_opts: if ip_opts.is_empty() { Vec::new() } else { vfs::vops::vec_from_slice(ip_opts) },
                        });
                    }
                    vfs::vops::drop_val(g);
                    if is_v4 { net.snmp.udp_in_datagrams.fetch_add(1); }
                    else { net.snmp.udp6_in_datagrams.fetch_add(1); }
                    s.common.wake();
                    return true;
                }
                // Hooks active: check match, then run filter/sockmap, then enqueue.
                let matched = {
                    let g = s.inner.lock();
                    !(proto == ip::PROTO_UDPLITE && !udplite_cscov_accepts(eff_cov, g.recv_cscov))
                        && g.lport == dport
                        && inet::accepts(g.lip, sfam, sv6, dst)
                        && (g.rport == 0 || (g.rip == src && g.rport == sport))
                };
                if !matched {
                    if is_v4 { net.snmp.udp_no_ports.fetch_add(1); }
                    return false;
                }
                if is_v4 { net.snmp.udp_in_datagrams.fetch_add(1); }
                else { net.snmp.udp6_in_datagrams.fetch_add(1); }
                let Some(keep) = s.common.run_filter(payload, if is_v4 { 0x0800 } else { 0x86dd }, ifindex) else {
                    return true;
                };
                if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
                    let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                    if let Some(h) = sockmap_hook {
                        if let Some(false) = h.on_rx(s.common.cookie, false, &payload[..keep]) {
                            return true;
                        }
                    }
                }
                let limit = s.common.rcvbuf.load_relaxed() as usize;
                let charge = udp_dgram_charge(keep);
                let mut g = s.inner.lock();
                let gref = g.borrow_mut();
                if udp_can_enqueue(gref.rx_bytes, charge, limit, gref.rx.len(), gref.shut_rd) {
                    gref.rx_bytes += charge;
                    gref.rx.push_back(Dgram {
                        data: DgramBuf::from_slice(&payload[..keep]),
                        src,
                        sport,
                        dst,
                        dport,
                        ifindex,
                        ttl,
                        tos,
                        frag_max,
                        ip_opts: if ip_opts.is_empty() { Vec::new() } else { vfs::vops::vec_from_slice(ip_opts) },
                    });
                }
                vfs::vops::drop_val(g);
                s.common.wake();
                return true;
            }
        }
        if ncand <= 4 {
            let mut best_score: u8 = 0;
            let mut best: Option<Shared<Udp>> = None;
            let mut ci: usize = 0;
            while ci < 4
                invariant 0 <= ci <= 4,
                decreases 4 - ci,
            {
                let cand = if ci == 0 { c0.take() }
                    else if ci == 1 { c1.take() }
                    else if ci == 2 { c2.take() }
                    else { c3.take() };
                ci += 1;
                if let Some(s) = cand {
                    let sfam = s.family.load_relaxed();
                    let sv6 = sfam == AF_INET6 && s.ip6.v6only.load();
                    let g = s.inner.lock();
                    if proto == ip::PROTO_UDPLITE && !udplite_cscov_accepts(eff_cov, g.recv_cscov) { continue; }
                    if g.lport != dport { continue; }
                    if !inet::accepts(g.lip, sfam, sv6, dst) { continue; }
                    if g.rport != 0 && (g.rip != src || g.rport != sport) { continue; }
                    let score = udp_score(inet::is_any(g.lip), g.rport);
                    vfs::vops::drop_val(g);
                    if best.is_none() || score > best_score {
                        best_score = score;
                        best = Some(s);
                    }
                }
            }
            let Some(s) = best else {
                if is_v4 { net.snmp.udp_no_ports.fetch_add(1); }
                return false;
            };
            if is_v4 { net.snmp.udp_in_datagrams.fetch_add(1); }
            else { net.snmp.udp6_in_datagrams.fetch_add(1); }
            let payload = &d[8..len];
            let Some(keep) = s.common.run_filter(payload, if is_v4 { 0x0800 } else { 0x86dd }, ifindex) else {
                return true;
            };
            if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
                let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                if let Some(h) = sockmap_hook {
                    if let Some(false) = h.on_rx(s.common.cookie, false, &payload[..keep]) {
                        return true;
                    }
                }
            }
            let limit = s.common.rcvbuf.load_relaxed() as usize;
            let charge = udp_dgram_charge(keep);
            let mut g = s.inner.lock();
            let gref = g.borrow_mut();
            if udp_can_enqueue(gref.rx_bytes, charge, limit, gref.rx.len(), gref.shut_rd) {
                gref.rx_bytes += charge;
                gref.rx.push_back(Dgram {
                    data: DgramBuf::from_slice(&payload[..keep]),
                    src,
                    sport,
                    dst,
                    dport,
                    ifindex,
                    ttl,
                    tos,
                    frag_max,
                    ip_opts: if ip_opts.is_empty() { Vec::new() } else { vfs::vops::vec_from_slice(ip_opts) },
                });
            }
            vfs::vops::drop_val(g);
            s.common.wake();
            return true;
        }
    }
    let mut hit = false;
    // the most specific socket: exact address before wildcard; broadcast/multicast to all matching
    let socks = bound();
    let mut cands = udp_rcv_collect_cands(&socks, net.id, proto, src, sport, dst, dport, ifindex, eff_cov, bcast);
    udp_rcv_sort_cands(&mut cands);
    if cands.is_empty() && is_v4 {
        net.snmp.udp_no_ports.fetch_add(1);
    } else if !cands.is_empty() {
        if is_v4 { net.snmp.udp_in_datagrams.fetch_add(1); }
        else { net.snmp.udp6_in_datagrams.fetch_add(1); }
    }
    let mut ci: usize = 0;
    while ci < cands.len()
        invariant
            0 <= ci <= cands@.len(),
            8 <= len <= d@.len(),
        decreases cands@.len() - ci,
    {
        let s = &cands[ci].1;
        ci += 1;
        hit = true;
        let payload = &d[8..len];
        let Some(keep) = s.common.run_filter(payload, if is_v4 { 0x0800 } else { 0x86dd }, ifindex) else {
            if !bcast { break; }
            continue;
        };
        if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
            let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
            if let Some(h) = sockmap_hook {
                if let Some(false) = h.on_rx(s.common.cookie, false, &payload[..keep]) {
                    if !bcast { break; }
                    continue;
                }
            }
        }
        let limit = s.common.rcvbuf.load_relaxed() as usize;
        let charge = udp_dgram_charge(keep);
        let mut g = s.inner.lock();
        let gref = g.borrow_mut();
        if udp_can_enqueue(gref.rx_bytes, charge, limit, gref.rx.len(), gref.shut_rd) {
            gref.rx_bytes += charge;
            gref.rx.push_back(Dgram {
                data: DgramBuf::from_slice(&payload[..keep]),
                src,
                sport,
                dst,
                dport,
                ifindex,
                ttl,
                tos,
                frag_max,
                ip_opts: if ip_opts.is_empty() { Vec::new() } else { vfs::vops::vec_from_slice(ip_opts) },
            });
        }
        vfs::vops::drop_val(g);
        s.common.wake();
        if !bcast { break; }
    }
    hit
}

/// An ICMP error for a datagram we sent: report it to connected or IP_RECVERR sockets.
pub fn error_icmp_ex(
    net: &super::ns::NetNs,
    sport: u16,
    dst: Addr,
    dport: u16,
    e: i32,
    offender: Addr,
    icmp_ty: u8,
    icmp_code: u8,
    origin: u8,
    info: u32,
    ttl: u8,
) {
    let v6 = !inet::is_v4(dst);
    let socks = bound();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id { continue; }
        let recverr = if v6 { s.ip6.has_flag(25) } else { s.ip.recverr.load() };
        let mut g = s.inner.lock();
        if g.lport != sport { continue; }
        let conn_match = g.rport == dport && g.rip == dst;
        let unconn_match = g.rport == 0 && recverr;
        if conn_match || unconn_match {
            if conn_match || recverr {
                g.err = e;
            }
            if recverr && g.errq.len() < 64 {
                g.errq.push_back(ErrEntry { dst, dport, offender, err: e, ty: icmp_ty, code: icmp_code, v6, origin, info, ttl });
            }
            vfs::vops::drop_val(g);
            s.common.wake();
        }
    }
}

impl Socket for Udp {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { self.family.load() }
    fn sock_type(&self) -> u32 { SOCK_DGRAM }
    fn protocol(&self) -> u32 { self.proto as u32 }

    fn bind(&self, a: &[u8]) -> Result<(), i32> {
        let net = self.common.ns.clone();
        let fam = self.family.load();
        let v6only = fam == AF_INET6 && self.ip6.v6only.load();
        let ip = if fam == AF_INET {
            if a.len() < 16 { return Err(EINVAL); }
            let (ip, _) = inet::parse(a)?;
            if inet::family_of(a) != AF_INET && !(inet::family_of(a) == 0 && ip == 0) { return Err(EAFNOSUPPORT_); }
            inet::v4(ip)
        } else {
            let (x, _, _) = inet::parse6(a)?;
            if inet::is_v4(x) && v6only && x != inet::v4(0) { return Err(EINVAL); }
            x
        };
        let port = vfs::vops::u16_from_be([a[2], a[3]]);
        {
            let g = self.inner.lock();
            if g.lport != 0 || (g.bound_addr && self.ip.bind_no_port.load()) { return Err(EINVAL); }
        }
        inet::check_local(&net, ip)?;
        inet::check_port(&net, port)?;
        if port == 0 && self.ip.bind_no_port.load() {
            let mut g = self.inner.lock();
            g.lip = ip;
            g.bound_addr = !inet::is_any(ip);
            return Ok(());
        }
        let srng = self.ip.local_port_range.load();
        let port = if port == 0 {
            let my_rp = self.common.reuseport.load();
            let my_uid = self.common.uid.load();
            let snap = snapshot_udp_ports(self.id, net.id, self.proto);
            match inet::pick_port_ns(&net, srng, |p| udp_port_used_snapped(p, ip, fam, v6only, false, my_rp, my_uid, &snap)) {
                Some(p) => p,
                None => return Err(EADDRINUSE),
            }
        } else {
            if self.port_used(port, ip, self.common.reuseaddr.load()) { return Err(EADDRINUSE); }
            port
        };
        { let mut g = self.inner.lock(); g.lip = ip; g.lport = port; g.bound_addr = !inet::is_any(ip); }
        self.lport_fast.store(port);
        TABLE.lock().push((port, self.me.clone()));
        Ok(())
    }

    fn connect(&self, a: &[u8], _nb: bool) -> Result<(), i32> {
        let fam = self.family.load();
        let v6only = fam == AF_INET6 && self.ip6.v6only.load();
        if inet::family_of(a) == 0 && a.len() >= 2 {
            // AF_UNSPEC: dissolve the association
            let mut g = self.inner.lock();
            if !g.bound_addr { g.lip = inet::any_for(fam); }
            g.rip = inet::any_for(fam); g.rport = 0;
            return Ok(());
        }
        let Some((ip, port)) = udp_parse_dest(a, fam, v6only)? else { return Err(EINVAL); };
        let fwmark = self.common.mark.load();
        let uid = crate::perm::current_uid();
        let Some(src) = ip::route_src_mark(&self.common.ns, ip, fwmark, uid) else { return Err(ENETUNREACH); };
        if inet::is_v4(ip) && self.common.ns.is_broadcast(inet::v4_of(ip)) && !self.common.broadcast.load() {
            return Err(EACCES);
        }
        self.autobind()?;
        let mut g = self.inner.lock();
        if !g.bound_addr { g.lip = src; }
        g.rip = ip; g.rport = port; g.err = 0;
        Ok(())
    }

    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nb: bool, r: Vec<Shared<crate::process::File>>) -> Result<usize, i32> {
        self.send_with_meta(data, to, flags, nb, r, &SendMeta::default())
    }

    fn send_with_meta(&self, data: &[u8], to: Option<&[u8]>, flags: u32, _nb: bool, _r: Vec<Shared<crate::process::File>>, meta: &SendMeta) -> Result<usize, i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        // Fast path: already bound, uncorked, no MSG_MORE, no BPF sockmap -> single inner lock and zero Vec allocation!
        if !super::BPF_SOCKMAP_ACTIVE.load_relaxed()
            && self.lport_fast.load_relaxed() != 0
            && (flags & MSG_MORE) == 0
        {
            let fast_state = {
                let mut g = self.inner.lock();
                if g.shut_wr { return Err(EPIPE); }
                if g.err != 0 { let e = g.err; g.err = 0; return Err(e); }
                if g.lport != 0 && !g.corked && g.cork.is_none() {
                    Some((g.lip, g.lport, g.rip, g.rport))
                } else {
                    None
                }
            };
            if let Some((lip, lport, rip, rport)) = fast_state {
                let fam = self.family.load_relaxed();
                let v6only = fam == AF_INET6 && self.ip6.v6only.load();
                let named = match to { Some(a) => udp_parse_dest(a, fam, v6only)?, None => None };
                let (dst, dport) = match named {
                    Some((d, p)) => { if p == 0 { return Err(EINVAL); } (d, p) }
                    None => { if rport == 0 { return Err(EDESTADDRREQ); } (rip, rport) }
                };
                let is_v4 = inet::is_v4(dst);
                if is_v4 && self.common.ns.is_broadcast(inet::v4_of(dst)) && !self.common.broadcast.load_relaxed() {
                    return Err(EACCES);
                }
                let max = if is_v4 { MAX4 } else { MAX6 };
                if data.len() <= max {
                    self.output(lip, lport, dst, dport, data, meta)?;
                    super::ip::drain_rx_now();
                    return Ok(data.len());
                }
                // Fall through to EMSGSIZE errq handling below.
            }
        }
        {
            let mut g = self.inner.lock();
            if g.shut_wr { return Err(EPIPE); }
            if g.err != 0 { let e = g.err; g.err = 0; return Err(e); }
        }
        if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
            let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
            if let Some(h) = sockmap_hook {
                if let Some(consumed) = h.on_tx(self.common.cookie, false, data)? {
                    return Ok(consumed);
                }
            }
        }
        let fam = self.family.load_relaxed();
        let v6only = fam == AF_INET6 && self.ip6.v6only.load();
        let named = match to { Some(a) => udp_parse_dest(a, fam, v6only)?, None => None };
        let (dst, dport) = match named {
            Some((d, p)) => { if p == 0 { return Err(EINVAL); } (d, p) }
            None => { let g = self.inner.lock(); if g.rport == 0 { return Err(EDESTADDRREQ); } (g.rip, g.rport) }
        };
        if inet::is_v4(dst) && self.common.ns.is_broadcast(inet::v4_of(dst)) && !self.common.broadcast.load_relaxed() { return Err(EACCES); }
        self.autobind()?;
        let (lip, lport) = { let g = self.inner.lock(); (g.lip, g.lport) };
        // MSG_MORE and UDP_CORK: the pieces are one datagram, sent when neither holds it
        let max = if inet::is_v4(dst) { MAX4 } else { MAX6 };
        let whole = {
            let mut g = self.inner.lock();
            let mut d = match g.cork.take() { Some((cd, cp, v)) if cd == dst && cp == dport => v, _ => Vec::new() };
            if data.len() > max || d.len() > max - data.len() {
                let is_v4 = inet::is_v4(dst);
                let want_err = if is_v4 {
                    self.ip.df_mode().1 && self.ip.recverr.load_relaxed()
                } else {
                    self.ip6.has_flag(25)
                };
                if want_err {
                    let bdev = self.common.bound_dev.load_relaxed();
                    let oif = match meta.oif { Some(o) => o, None => bdev };
                    let mtu = if is_v4 {
                        match ip::route_mtu_oif(&self.common.ns, inet::v4_of(dst), oif) { Some(m) => m, None => 1500 }
                    } else {
                        match self.common.ns.route_mtu6(dst, oif) { Some(m) => m, None => 1500 }
                    };
                    let offender = match meta.src {
                        Some(s) => s,
                        None => if !inet::is_any(g.lip) { g.lip } else {
                            match ip::route_src(&self.common.ns, dst) { Some(s) => s, None => 0 }
                        },
                    };
                    if g.errq.len() < 64 {
                        g.errq.push_back(ErrEntry {
                            dst,
                            dport,
                            offender,
                            err: EMSGSIZE,
                            ty: 0,
                            code: 0,
                            v6: !is_v4,
                            origin: 1,
                            info: mtu,
                            ttl: 0,
                        });
                    }
                    vfs::vops::drop_val(g);
                    self.common.wake();
                }
                return Err(EMSGSIZE);
            }
            vfs::vops::vec_extend_from_slice(&mut d, data);
            if flags & MSG_MORE != 0 || g.corked { g.cork = Some((dst, dport, d)); return Ok(data.len()); }
            d
        };
        self.output(lip, lport, dst, dport, &whole, meta)?;
        super::ip::drain_rx_now();
        Ok(data.len())
    }

    fn recv_with_meta(&self, buf: &mut [u8], flags: u32, nb: bool)
        -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        const MSG_ERRQUEUE_FLAG: u32 = 0x2000;
        if flags & MSG_ERRQUEUE_FLAG != 0 {
            let mut g = self.inner.lock();
            let ee = if flags & MSG_PEEK != 0 {
                match vfs::vops::vecdeque_front(&g.errq) { Some(e) => *e, None => return Err(EAGAIN) }
            } else {
                let Some(item) = g.errq.pop_front() else { return Err(EAGAIN); };
                if g.errq.len() == 0 { g.err = 0; }
                item
            };
            vfs::vops::drop_val(g);
            let _ = buf;
            let mut ext = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(ee.err as u32)); // ee_errno
            ext.push(ee.origin);                                                             // SO_EE_ORIGIN_*
            ext.push(ee.ty);
            ext.push(ee.code);
            ext.push(0);
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(ee.info));         // ee_info
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(0u32));            // ee_data
            let off_sa = if ee.v6 { inet::sockaddr6(ee.offender, 0, 0) } else { inet::sockaddr(inet::v4_of(ee.offender), 0) };
            vfs::vops::vec_extend_from_slice(&mut ext, &off_sa);
            let clevel = if ee.v6 { inet::SOL_IPV6 } else { inet::SOL_IP };
            let cty = if ee.v6 { 25 } else { 11 };
            let mut cmsgs = Vec::new();
            cmsgs.push((clevel, cty, ext));
            if !ee.v6 && self.ip.recvttl.load() && ee.ttl != 0 {
                cmsgs.push((inet::SOL_IP, 2, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(ee.ttl as i32))));
            } else if ee.v6 && (self.ip6.has_flag(51) || self.ip6.has_flag(8)) && ee.ttl != 0 {
                cmsgs.push((inet::SOL_IPV6, 52, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(ee.ttl as i32))));
            }
            let from = inet::sockaddr_for(self.family.load(), ee.dst, ee.dport);
            return Ok((0, 0, Some(from), Vec::new(), None, cmsgs));
        }
        let fast_dgram = if flags & MSG_PEEK == 0 && !super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
            let mut g = self.inner.lock();
            if g.err != 0 { let e = g.err; g.err = 0; return Err(e); }
            let gref = g.borrow_mut();
            if let Some(item) = gref.rx.pop_front() {
                gref.rx_bytes = gref.rx_bytes.saturating_sub(item.data.len().saturating_add(256));
                vfs::vops::drop_val(g);
                let poff = self.common.peek_off.load_relaxed();
                if poff >= 0 {
                    self.common.peek_off.store((poff as usize).saturating_sub(item.data.len()) as i32);
                }
                Some(item)
            } else if gref.shut_rd {
                return Ok((0, 0, None, Vec::new(), None, Vec::new()));
            } else {
                None
            }
        } else {
            None
        };
        let (d, off, peek, poff) = if let Some(item) = fast_dgram {
            (item, 0usize, false, -1i32)
        } else {
            self.common.wait(nb, false, || self.rx_ready())?;
            if super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
                let sockmap_hook = *super::BPF_SOCKMAP_HOOKS.lock_irqsave();
                if let Some(h) = sockmap_hook {
                    if let Some(k) = h.take_ingress(self.common.cookie, buf, flags & MSG_PEEK != 0) {
                        let g = self.inner.lock();
                        let from = if g.rport != 0 { Some(inet::sockaddr_for(self.family.load(), g.rip, g.rport)) } else { None };
                        return Ok((k, k, from, Vec::new(), None, Vec::new()));
                    }
                }
            }
            let mut g = self.inner.lock();
            if g.err != 0 { let e = g.err; g.err = 0; return Err(e); }
            let peek = flags & MSG_PEEK != 0;
            let poff = self.common.peek_off.load_relaxed();
            let (d, off) = if peek {
                let pair = if poff >= 0 {
                    let mut rem = poff as usize;
                    let mut found: Option<(Dgram, usize)> = None;
                    let mut ri: usize = 0;
                    let gref = g.borrow();
                    while ri < gref.rx.len()
                        invariant
                            0 <= ri <= gref.rx@.len(),
                            found.is_some() ==> found.unwrap().1 <= found.unwrap().0.data.view_len(),
                        decreases gref.rx@.len() - ri,
                    {
                        let item = &gref.rx[ri];
                        let ilen = item.data.len();
                        if rem < ilen || (rem == 0 && ilen == 0) {
                            found = Some((item.dup(), rem));
                            break;
                        }
                        rem -= ilen;
                        ri += 1;
                    }
                    let Some(pair) = found else { return Err(EAGAIN) };
                    pair
                } else {
                    let Some(item) = vfs::vops::vecdeque_front(&g.borrow().rx) else {
                        return Ok((0, 0, None, Vec::new(), None, Vec::new()));
                    };
                    (item.dup(), 0usize)
                };
                vfs::vops::drop_val(g);
                pair
            } else {
                let Some(item) = g.borrow_mut().rx.pop_front() else {
                    return Ok((0, 0, None, Vec::new(), None, Vec::new()));
                };
                let gref = g.borrow_mut();
                gref.rx_bytes = gref.rx_bytes.saturating_sub(item.data.len().saturating_add(256));
                vfs::vops::drop_val(g);
                if poff >= 0 {
                    self.common.peek_off.store((poff as usize).saturating_sub(item.data.len()) as i32);
                }
                (item, 0usize)
            };
            (d, off, peek, poff)
        };
        let dslice = d.data.as_slice();
        let slice = &dslice[off..];
        let n = min_usize(buf.len(), slice.len());
        vfs::vops::slice_copy(&mut buf[..n], &slice[..n]);
        if peek && poff >= 0 {
            self.common.peek_off.store(min_usize((poff as usize).saturating_add(n), i32::MAX as usize) as i32);
        }
        let fam = self.family.load();
        let mut cmsgs = Vec::new();
        if inet::is_v4(d.dst) {
            if self.ip.pktinfo.load() {
                let ip4 = inet::v4_of(d.dst);
                let mut info = [0u8; 12];
                vfs::vops::slice_copy(&mut info[0..4], &vfs::vops::u32_to_le(d.ifindex));
                vfs::vops::slice_copy(&mut info[4..8], &vfs::vops::u32_to_be(ip4));
                vfs::vops::slice_copy(&mut info[8..12], &vfs::vops::u32_to_be(ip4));
                cmsgs.push((inet::SOL_IP, 8, vfs::vops::vec_from_slice(&info)));
            }
            if self.ip.recvttl.load() { cmsgs.push((inet::SOL_IP, 2, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(d.ttl as i32)))); }
            if self.ip.recvtos.load() {
                let mut tv = Vec::new();
                tv.push(d.tos);
                cmsgs.push((inet::SOL_IP, 1, tv));
            }
            if self.ip.recvopts.load() && !d.ip_opts.is_empty() { cmsgs.push((inet::SOL_IP, 6, vfs::vops::vec_from_slice(&d.ip_opts))); }
            if self.ip.retopts.load() && !d.ip_opts.is_empty() { cmsgs.push((inet::SOL_IP, 7, vfs::vops::vec_from_slice(&d.ip_opts))); }
            if self.ip.passsec.load() { cmsgs.push((inet::SOL_IP, 18, vfs::vops::vec_from_slice(b"unconfined\0"))); }
            if self.ip.recvorigdstaddr.load() { cmsgs.push((inet::SOL_IP, 20, inet::sockaddr(inet::v4_of(d.dst), d.dport))); }
            if self.ip.checksum.load() { cmsgs.push((inet::SOL_IP, 23, vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(ip::csum_add(0, slice) as u32)))); }
            if self.ip.recvfragsize.load() && d.frag_max != 0 { cmsgs.push((inet::SOL_IP, 25, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(d.frag_max as i32)))); }
        }
        if !inet::is_v4(d.dst) || fam == AF_INET6 {
            if self.ip6.has_flag(49) || self.ip6.has_flag(2) {
                let mut info = Vec::new();
                vfs::vops::vec_extend_from_slice(&mut info, &vfs::vops::u128_to_be(d.dst));
                vfs::vops::vec_extend_from_slice(&mut info, &vfs::vops::u32_to_le(d.ifindex));
                let cty = if self.ip6.has_flag(49) { 50 } else { 2 };
                cmsgs.push((inet::SOL_IPV6, cty, info));
            }
            if self.ip6.has_flag(51) { cmsgs.push((inet::SOL_IPV6, 52, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(d.ttl as i32)))); }
            if self.ip6.has_flag(8) { cmsgs.push((inet::SOL_IPV6, 8, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(d.ttl as i32)))); }
            if self.ip6.has_flag(66) { cmsgs.push((inet::SOL_IPV6, 67, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(d.tos as i32)))); }
            if self.ip6.has_flag(74) { cmsgs.push((inet::SOL_IPV6, 74, inet::sockaddr6(d.dst, d.dport, d.ifindex))); }
        }
        Ok((n, slice.len(), Some(inet::sockaddr_for(fam, d.src, d.sport)), Vec::new(), None, cmsgs))
    }

    fn recv(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32> {
        let (n, full, from, rights, _, _) = self.recv_with_meta(buf, flags, nb)?;
        Ok((n, full, from, rights))
    }

    fn recv_no_from(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize), i32> {
        const MSG_ERRQUEUE_FLAG: u32 = 0x2000;
        if flags & (MSG_ERRQUEUE_FLAG | MSG_PEEK) != 0 || super::BPF_SOCKMAP_ACTIVE.load_relaxed() {
            let (n, full, _, _, _, _) = self.recv_with_meta(buf, flags, nb)?;
            return Ok((n, full));
        }
        // Single-lock fast path when datagram is already queued.
        let popped = {
            let mut g = self.inner.lock();
            if g.err != 0 { let e = g.err; g.err = 0; return Err(e); }
            let gref = g.borrow_mut();
            if let Some(item) = gref.rx.pop_front() {
                gref.rx_bytes = gref.rx_bytes.saturating_sub(item.data.len().saturating_add(256));
                Some(item)
            } else if gref.shut_rd {
                return Ok((0, 0));
            } else {
                None
            }
        };
        let d = if let Some(item) = popped {
            item
        } else {
            self.common.wait(nb, false, || self.rx_ready())?;
            let mut g = self.inner.lock();
            if g.err != 0 { let e = g.err; g.err = 0; return Err(e); }
            let gref = g.borrow_mut();
            let Some(item) = gref.rx.pop_front() else {
                return Ok((0, 0));
            };
            gref.rx_bytes = gref.rx_bytes.saturating_sub(item.data.len().saturating_add(256));
            item
        };
        let poff = self.common.peek_off.load_relaxed();
        if poff >= 0 {
            self.common.peek_off.store((poff as usize).saturating_sub(d.data.len()) as i32);
        }
        let slice = d.data.as_slice();
        let n = min_usize(buf.len(), slice.len());
        vfs::vops::slice_copy(&mut buf[..n], &slice[..n]);
        Ok((n, slice.len()))
    }

    fn shutdown(&self, how: u32) -> Result<(), i32> {
        let mut g = self.inner.lock();
        if g.rport == 0 { return Err(ENOTCONN); }
        if how != 1 { g.shut_rd = true; }
        if how != 0 { g.shut_wr = true; }
        vfs::vops::drop_val(g);
        self.common.wake();
        Ok(())
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let g = self.inner.lock();
        Ok(inet::sockaddr_for(self.family.load(), g.lip, g.lport))
    }

    fn peername(&self) -> Result<Vec<u8>, i32> {
        let g = self.inner.lock();
        if g.rport == 0 { return Err(ENOTCONN); }
        Ok(inet::sockaddr_for(self.family.load(), g.rip, g.rport))
    }

    fn setopt(&self, level: u32, name: u32, v: &[u8]) -> Result<(), i32> {
        let fam = self.family.load();
        match level {
            inet::SOL_IP => {
                if name == 50 && v.len() >= 4 {
                    let idx = vfs::vops::u32_from_be([v[0], v[1], v[2], v[3]]);
                    let bdev = self.common.bound_dev.load();
                    if bdev != 0 && idx != 0 && idx != bdev { return Err(EINVAL); }
                }
                self.ip.set(name, v, &self.common.ns)
            }
            inet::SOL_IPV6 if fam == AF_INET6 => {
                if name == 1 { return self.addrform(v); }
                let bound = self.inner.lock().lport != 0;
                self.ip6.set(name, v, bound, &self.common.ns)
            }
            17 => {
                let x = if v.len() >= 4 { vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]) } else { return Err(EINVAL) };
                match name {
                    1 => {
                        // UDP_CORK: off pushes what it held
                        self.inner.lock().corked = x != 0;
                        if x == 0 {
                            let (lip, lport, pend) = { let mut g = self.inner.lock(); (g.lip, g.lport, g.cork.take()) };
                            if let Some((d, p, data)) = pend { self.output(lip, lport, d, p, &data, &SendMeta::default())?; }
                        }
                        Ok(())
                    }
                    100 | 101 | 102 | 103 => Ok(()), // UDP_ENCAP, NO_CHECK6_TX/RX, SEGMENT
                    _ => Err(ENOPROTOOPT),
                }
            }
            136 if self.proto == ip::PROTO_UDPLITE => {
                let x = if v.len() >= 4 { vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]) } else { return Err(EINVAL) };
                let val = clamp_udplite_cscov(x)?;
                match name {
                    10 => { self.inner.lock().send_cscov = val; Ok(()) }
                    11 => { self.inner.lock().recv_cscov = val; Ok(()) }
                    1 => {
                        self.inner.lock().corked = x != 0;
                        if x == 0 {
                            let (lip, lport, pend) = { let mut g = self.inner.lock(); (g.lip, g.lport, g.cork.take()) };
                            if let Some((d, p, data)) = pend { self.output(lip, lport, d, p, &data, &SendMeta::default())?; }
                        }
                        Ok(())
                    }
                    _ => Err(ENOPROTOOPT),
                }
            }
            _ => Err(ENOPROTOOPT),
        }
    }

    fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> {
        let fam = self.family.load();
        match level {
            inet::SOL_IP => {
                if name == 52 { return Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(self.proto as i32))); }
                let mtu = if name == 14 {
                    let peer = { let g = self.inner.lock(); if g.rport != 0 { Some(g.rip) } else { None } };
                    match peer {
                        Some(p) => match ip::route_mtu(&self.common.ns, p) { Some(m) => m, None => 0 },
                        None => 0,
                    }
                } else {
                    1500
                };
                self.ip.get_with_mtu(name, mtu)
            }
            inet::SOL_IPV6 if fam == AF_INET6 => {
                let peer = { let g = self.inner.lock(); if g.rport != 0 { Some(g.rip) } else { None } };
                let mtu = match peer {
                    Some(p) => match ip::route_mtu(&self.common.ns, p) { Some(m) => m, None => 0 },
                    None => 0,
                };
                self.ip6.get(name, mtu)
            }
            17 => match name {
                1 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(if self.inner.lock().corked { 1 } else { 0 }))),
                _ => Err(ENOPROTOOPT),
            },
            136 if self.proto == ip::PROTO_UDPLITE => {
                let g = self.inner.lock();
                match name {
                    10 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(g.send_cscov as i32))),
                    11 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(g.recv_cscov as i32))),
                    1 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(if g.corked { 1 } else { 0 }))),
                    _ => Err(ENOPROTOOPT),
                }
            }
            _ => Err(EOPNOTSUPP),
        }
    }

    fn poll(&self) -> u16 {
        let mut r = self.poll_cur();
        if r & (POLLIN | POLLERR | POLLHUP) == 0 {
            let _ = self.common.busy_poll_for(true, || (self.poll_cur() & (POLLIN | POLLERR | POLLHUP)) != 0);
            r = self.poll_cur();
        }
        r
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        match cmd {
            0x541b => {
                let ing = self.sockmap_ingress_avail();
                let n = match vfs::vops::vecdeque_front(&self.inner.lock().rx) { Some(d) => d.data.len(), None => ing } as i32;
                if write_val(arg, &n).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x5411 => {
                if write_val(arg, &0i32).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            _ => super::dev_ioctl_fam(&self.common.ns, self.family.load(), cmd, arg),
        }
    }

    fn release(&self) {
        self.ip.cleanup(&self.common.ns);
        self.ip6.cleanup(&self.common.ns);
        let mut t = TABLE.lock();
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
            if let Some((pt, w)) = rev.pop() {
                if w.id() != self.id { t.push((pt, w)); }
            }
        }
        self.inner.lock().cork = None; // udp_flush_pending_frames()
    }
}

impl Udp {
    /// IPV6_ADDRFORM to PF_INET: a connected socket whose peer is a
    /// v4-mapped address becomes an AF_INET one (unless something is pending).
    fn addrform(&self, v: &[u8]) -> Result<(), i32> {
        if v.len() < 4 { return Err(EINVAL); }
        if vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]) != AF_INET as i32 { return Err(EINVAL); }
        let g = self.inner.lock();
        if g.cork.is_some() { return Err(EBUSY); }
        if g.rport == 0 { return Err(ENOTCONN); }
        if self.ip6.v6only.load() || !inet::is_v4(g.rip) { return Err(EADDRNOTAVAIL); }
        self.family.store(AF_INET);
        Ok(())
    }
}

pub fn diag(net: &super::ns::NetNs, proto: u8) -> Vec<super::DiagSock> {
    let socks = bound();
    let mut out = Vec::new();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id == net.id && (proto == 0 || s.proto == proto) {
            let g = s.inner.lock();
            out.push(super::DiagSock {
                family: s.family.load(),
                proto: s.proto,
                state: udp_state_num(g.rport),
                lip: g.lip,
                lport: g.lport,
                rip: g.rip,
                rport: g.rport,
                rxq: g.rx_bytes,
                txq: 0,
                uid: s.common.uid.load(),
                inode: super::socket_inode(s.common.cookie) as u32,
                cookie: s.common.cookie,
                timer: 0,
                expires_ms: 0,
            });
        }
    }
    out
}

pub fn wake_cookie(cookie: u64) -> bool {
    let socks = bound();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        if socks[si].common.cookie == cookie {
            socks[si].common.wake();
            return true;
        }
        si += 1;
    }
    false
}

} // verus!
