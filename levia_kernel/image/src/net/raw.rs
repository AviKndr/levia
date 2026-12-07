// SPDX-License-Identifier: Apache-2.0
//! Raw IP sockets (net/ipv4/raw.c) and ICMP "ping" sockets (ping.c):
//! what ping(8) uses. A raw socket gets a copy of every packet of its
//! protocol, IP header included; a ping socket sends echo requests whose
//! identifier is its port and gets the matching replies.
extern crate alloc;

use super::inet::{self, Addr, IpOpts, Ipv6Opts};
use super::ip;
use super::*;
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use sync::hooks::{AtomicI32Cell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::raw::*;

verus! {

struct RawRx {
    data: Vec<u8>,
    src: u32,
    dst: u32,
    ifindex: u32,
    ttl: u8,
    tos: u8,
    ip_opts: Vec<u8>,
}

impl Clone for RawRx {
    fn clone(&self) -> Self {
        RawRx {
            data: vfs::vops::vec_from_slice(&self.data),
            src: self.src,
            dst: self.dst,
            ifindex: self.ifindex,
            ttl: self.ttl,
            tos: self.tos,
            ip_opts: vfs::vops::vec_from_slice(&self.ip_opts),
        }
    }
}

struct PingErr {
    dst: u32,
    offender: u32,
    err: i32,
    ty: u8,
    code: u8,
    info: u32,
    ttl: u8,
    quoted: Vec<u8>,
}

pub struct Raw {
    common: Common,
    ip: IpOpts,
    proto: u8,
    ping: bool, // SOCK_DGRAM IPPROTO_ICMP
    rx: SpinLock<VecDeque<RawRx>>,
    errq: SpinLock<VecDeque<PingErr>>,
    bound: SpinLock<(u32, u16, u32)>, // local ip, ping id, connected peer
    #[allow(dead_code)]
    me: WeakShared<Raw>,
    id: u64,
}

exec static RAW_CLASS: LockClass = LockClass::new("raw_sock");
exec static RAW_ERRQ_CLASS: LockClass = LockClass::new("raw_errq");
exec static TABLE_CLASS: LockClass = LockClass::new("raw_table");
exec static TABLE: SpinLock<Vec<WeakShared<Raw>>> = SpinLock::new(&TABLE_CLASS, Vec::new());

fn check_ping_perm(net: &super::ns::NetNs) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let (lo, hi) = *net.sysctl.ping_group_range.lock_irqsave();
    let c = crate::perm::current();
    if lo > hi { return Err(EACCES); }
    if lo <= c.fsgid && c.fsgid <= hi { return Ok(()); }
    let ng = min_usize(c.ngroups, c.groups.len());
    let mut k: usize = 0;
    while k < ng
        invariant
            0 <= k <= ng,
            ng <= c.groups@.len(),
        decreases ng - k,
    {
        if lo <= c.groups[k] && c.groups[k] <= hi { return Ok(()); }
        k += 1;
    }
    Err(EACCES)
}

pub(super) exec static RAW4_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);
pub(super) exec static RAW6_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);
pub(super) exec static RAW4_UDP_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);
pub(super) exec static RAW4_TCP_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);
pub(super) exec static RAW6_UDP_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);
pub(super) exec static RAW6_TCP_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);

pub fn create(ty: u32, proto: u32) -> Result<super::SocketHandle, i32> {
    let ping = ty == SOCK_DGRAM;
    if ping && proto != 1 { return Err(EPROTONOSUPPORT); }
    if proto > 255 || (proto == 0 && !ping) { return Err(EPROTONOSUPPORT); } // the protocol before the permission, as inet_create()
    let net = crate::nsproxy::current().net;
    if ping {
        check_ping_perm(&net)?;
    } else if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_RAW) {
        return Err(EPERM);
    }
    let s = Shared::new_cyclic(|me| {
        let id = me.id();
        Raw {
            common: Common::new(),
            ip: IpOpts::new(),
            proto: proto as u8,
            ping,
            rx: SpinLock::new(&RAW_CLASS, VecDeque::new()),
            errq: SpinLock::new(&RAW_ERRQ_CLASS, VecDeque::new()),
            bound: SpinLock::new(&RAW_CLASS, (0, 0, 0)),
            me,
            id,
        }
    });
    if proto == 255 { s.ip.hdrincl.store(true); }
    TABLE.lock_irqsave().push(Shared::downgrade(&s));
    RAW4_ACTIVE.fetch_add(1);
    if !ping {
        if proto == 17 || proto == 255 { let _ = RAW4_UDP_ACTIVE.fetch_add(1); }
        if proto == 6 || proto == 255 { let _ = RAW4_TCP_ACTIVE.fetch_add(1); }
    }
    Ok(super::SocketHandle::Raw(s))
}

fn all() -> Vec<Shared<Raw>> {
    if RAW4_ACTIVE.load_relaxed() == 0 {
        return Vec::new();
    }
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
                if let Some(s) = w.upgrade() { out.push(s); }
                t.push(w);
            }
        }
    }
    out
}

pub fn has(net: &super::ns::NetNs, proto: u8) -> bool {
    let socks = all();
    let mut k: usize = 0;
    while k < socks.len()
        decreases socks@.len() - k,
    {
        let s = &socks[k];
        if s.common.ns.id == net.id && !s.ping && s.proto == proto { return true; }
        k += 1;
    }
    false
}

/// raw_local_deliver(): a copy for every raw socket of this protocol.
pub fn deliver_if(net: &super::ns::NetNs, proto: u8, whole: &[u8], src: u32, dst: u32, ifindex: u32) {
    if RAW4_ACTIVE.load_relaxed() == 0 {
        return;
    }
    let ttl = if whole.len() > 8 { whole[8] } else { 64 };
    let tos = if whole.len() > 1 { whole[1] } else { 0 };
    let b0 = if !whole.is_empty() { whole[0] } else { 0x45 };
    let ihl = ((b0 & 0x0f) as usize) * 4;
    let ip_opts = if ihl > 20 && ihl <= whole.len() { vfs::vops::vec_from_slice(&whole[20..ihl]) } else { Vec::new() };
    let socks = all();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id || s.ping || s.proto != proto { continue; }
        let bdev = s.common.bound_dev.load();
        if bdev != 0 && ifindex != 0 && bdev != ifindex { continue; }
        let (lip, _, peer) = *s.bound.lock_irqsave();
        if lip != 0 && dst != 0 && lip != dst { continue; }
        if peer != 0 && peer != src { continue; }
        let Some(keep) = s.common.run_filter(whole, 0x0800, ifindex) else { continue };
        let mut q = s.rx.lock_irqsave();
        if q.len() < 256 {
            q.push_back(RawRx {
                data: vfs::vops::vec_from_slice(&whole[..keep]),
                src,
                dst,
                ifindex,
                ttl,
                tos,
                ip_opts: vfs::vops::vec_from_slice(&ip_opts),
            });
        }
        vfs::vops::drop_val(q);
        s.common.wake();
    }
}

/// An echo reply: to the ping socket whose id it carries.
pub fn ping_reply(net: &super::ns::NetNs, src: u32, dst: u32, ifindex: u32, ttl: u8, tos: u8, ip_opts: &[u8], d: &[u8]) {
    let Some(id) = parse_icmp_echo_id(d) else { return };
    let socks = all();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id || !s.ping || s.bound.lock_irqsave().1 != id { continue; }
        let Some(keep) = s.common.run_filter(d, 0x0800, ifindex) else { continue };
        let mut q = s.rx.lock_irqsave();
        if q.len() < 256 {
            q.push_back(RawRx {
                data: vfs::vops::vec_from_slice(&d[..keep]),
                src,
                dst,
                ifindex,
                ttl,
                tos,
                ip_opts: vfs::vops::vec_from_slice(ip_opts),
            });
        }
        vfs::vops::drop_val(q);
        s.common.wake();
    }
}

pub fn ping_error(net: &super::ns::NetNs, id: u16, dst: u32, offender: u32, err: i32, ty: u8, code: u8, info: u32, ttl: u8, quoted: &[u8]) {
    let socks = all();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id { continue; }
        let matched = if s.ping {
            s.bound.lock_irqsave().1 == id
        } else {
            let peer = s.bound.lock_irqsave().2;
            s.proto == ip::PROTO_ICMP && s.ip.recverr.load() && (peer == 0 || peer == dst)
        };
        if !matched { continue; }
        if s.ip.recverr.load() {
            let mut eq = s.errq.lock_irqsave();
            if eq.len() < 64 {
                eq.push_back(PingErr { dst, offender, err, ty, code, info, ttl, quoted: vfs::vops::vec_from_slice(quoted) });
            }
        }
        if s.bound.lock_irqsave().2 != 0 || s.ip.recverr.load() {
            s.common.err.store(err);
        }
        s.common.wake();
    }
}

impl Socket for Raw {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_INET }
    fn sock_type(&self) -> u32 { if self.ping { SOCK_DGRAM } else { SOCK_RAW } }
    fn protocol(&self) -> u32 { self.proto as u32 }

    fn bind(&self, a: &[u8]) -> Result<(), i32> {
        let (ip, port) = inet::parse(a)?;
        inet::check_local(&self.common.ns, inet::v4(ip))?;
        let mut b = self.bound.lock_irqsave();
        b.0 = ip;
        if self.ping { b.1 = if port != 0 { port } else { (crate::time::now_ns() as u16) | 1 }; }
        Ok(())
    }

    fn connect(&self, a: &[u8], _nb: bool) -> Result<(), i32> {
        let (ip, _) = inet::parse(a)?;
        if self.common.ns.is_broadcast(ip) && !self.common.broadcast.load() {
            return Err(EACCES);
        }
        self.bound.lock_irqsave().2 = ip;
        Ok(())
    }

    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nb: bool, r: Vec<Shared<crate::process::File>>) -> Result<usize, i32> {
        self.send_with_meta(data, to, flags, nb, r, &SendMeta::default())
    }

    fn send_with_meta(&self, data: &[u8], to: Option<&[u8]>, _f: u32, _nb: bool, _r: Vec<Shared<crate::process::File>>, meta: &SendMeta) -> Result<usize, i32> {
        if _f & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        let dst = match to {
            Some(a) => inet::parse(a)?.0,
            None => {
                let p = self.bound.lock_irqsave().2;
                if p == 0 { return Err(EDESTADDRREQ); }
                p
            }
        };
        let ttl = match meta.ttl {
            Some(t) => t,
            None => if dst >> 28 == 0xe { self.ip.mc_ttl.load() as u8 } else { self.ip.ttl.load() as u8 },
        };
        let tos = match meta.tos { Some(t) => t, None => self.ip.tos.load() as u8 };
        let oif = match meta.oif {
            Some(o) => o,
            None => {
                let b = self.common.bound_dev.load();
                if b != 0 { b } else if dst >> 28 == 0xe { self.ip.mc_if.load() } else { 0 }
            }
        };
        let msrc = match meta.src { Some(s) => inet::v4_of(s), None => 0 };
        if self.common.ns.is_broadcast(dst) && !self.common.broadcast.load() {
            return Err(EACCES);
        }
        let fwmark = match meta.mark { Some(m) => m, None => self.common.mark.load() };
        let uid = crate::perm::current().uid;
        if self.ip.hdrincl.load() {
            let (proto, src, payload_off, ttl, tos, df) = raw_hdrincl_parse(data)?;
            let eff_proto = match meta.proto { Some(p) => p, None => proto };
            ip::output_opts_full_mark(&self.common.ns, if src != 0 { src } else { msrc }, dst, eff_proto, &data[payload_off..], ttl, tos, df, df, oif, self.ip.mc_loop.load(), &[], fwmark, uid)?;
            super::ip::drain_rx_now();
            return Ok(data.len());
        }
        let mut opt_buf = [0u8; 40];
        let mut opt_len: usize = 0;
        if meta.opts.is_none() && self.ip.has_options.load_relaxed() {
            let sock_opts = self.ip.options.lock_irqsave();
            let s_slice = sock_opts.as_slice();
            let n = min_usize(s_slice.len(), 40);
            vfs::vops::slice_copy(&mut opt_buf[..n], &s_slice[..n]);
            opt_len = n;
        }
        let ip_opts: &[u8] = match &meta.opts { Some(v) => v.as_slice(), None => &opt_buf[..opt_len] };
        let (set_df, forbid_frag) = self.ip.df_mode();
        if self.ping {
            if data.len() < 8 || data[0] != 8 || data[1] != 0 { return Err(EINVAL); }
            let mut id = self.bound.lock_irqsave().1;
            if id == 0 { id = (crate::time::now_ns() as u16) | 1; self.bound.lock_irqsave().1 = id; }
            let mut m = icmp_echo_prepare(data, id)?;
            let c = ip::csum_fold(ip::csum_add(0, &m));
            vfs::vops::slice_copy(&mut m.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
            let src = if msrc != 0 { msrc } else { self.bound.lock_irqsave().0 };
            ip::output_opts_full_mark(&self.common.ns, src, dst, ip::PROTO_ICMP, &m, ttl, tos, set_df, forbid_frag, oif, self.ip.mc_loop.load(), ip_opts, fwmark, uid)?;
            super::ip::drain_rx_now();
            return Ok(data.len());
        }
        let src = if msrc != 0 { msrc } else { self.bound.lock_irqsave().0 };
        let eff_proto = match meta.proto { Some(p) => p, None => self.proto };
        ip::output_opts_full_mark(&self.common.ns, src, dst, eff_proto, data, ttl, tos, set_df, forbid_frag, oif, self.ip.mc_loop.load(), ip_opts, fwmark, uid)?;
        super::ip::drain_rx_now();
        Ok(data.len())
    }

    fn recv_with_meta(&self, buf: &mut [u8], flags: u32, nb: bool)
        -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        if flags & 0x2000 != 0 {
            if !self.ping && self.proto != ip::PROTO_ICMP { return Err(EAGAIN); }
            let ee = {
                let mut eq = self.errq.lock_irqsave();
                if flags & MSG_PEEK != 0 {
                    let Some(f) = vfs::vops::vecdeque_front(eq.borrow()) else { return Err(EAGAIN); };
                    PingErr { dst: f.dst, offender: f.offender, err: f.err, ty: f.ty, code: f.code, info: f.info, ttl: f.ttl, quoted: vfs::vops::vec_from_slice(&f.quoted) }
                } else {
                    let Some(e) = eq.pop_front() else { return Err(EAGAIN); };
                    let next_err = match vfs::vops::vecdeque_front(eq.borrow()) { Some(n) => n.err, None => 0 };
                    self.common.err.store(next_err);
                    e
                }
            };
            let n = min_usize(buf.len(), ee.quoted.len());
            vfs::vops::slice_copy(&mut buf[..n], &ee.quoted[..n]);
            let mut ext = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(ee.err as u32));
            ext.push(2); // SO_EE_ORIGIN_ICMP
            ext.push(ee.ty);
            ext.push(ee.code);
            ext.push(0);
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(ee.info));
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(0u32));
            vfs::vops::vec_extend_from_slice(&mut ext, &inet::sockaddr(ee.offender, 0));
            let mut cmsgs = Vec::new();
            cmsgs.push((inet::SOL_IP, 11, ext));
            if self.ip.recvttl.load() && ee.ttl != 0 {
                cmsgs.push((inet::SOL_IP, 2, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(ee.ttl as i32))));
            }
            return Ok((n, ee.quoted.len(), Some(inet::sockaddr(ee.dst, 0)), Vec::new(), None, cmsgs));
        }
        self.common.wait(nb, false, || {
            (self.rx.lock_irqsave().len() != 0) || self.common.err.load() != 0
        })?;
        let e = self.common.err.swap(0);
        if e != 0 {
            return Err(e);
        }
        let mut q = self.rx.lock_irqsave();
        let rx_opt = if flags & MSG_PEEK != 0 {
            match vfs::vops::vecdeque_front(q.borrow()) { Some(r) => Some(r.clone()), None => None }
        } else {
            q.pop_front()
        };
        let Some(rx) = rx_opt else {
            return Ok((0, 0, None, Vec::new(), None, Vec::new()));
        };
        vfs::vops::drop_val(q);
        let d = &rx.data;
        let n = min_usize(buf.len(), d.len());
        vfs::vops::slice_copy(&mut buf[..n], &d[..n]);
        let mut cmsgs = Vec::new();
        if self.ip.pktinfo.load() {
            let mut info = [0u8; 12];
            vfs::vops::slice_copy(&mut info[0..4], &vfs::vops::u32_to_le(rx.ifindex));
            vfs::vops::slice_copy(&mut info[4..8], &vfs::vops::u32_to_be(rx.dst));
            vfs::vops::slice_copy(&mut info[8..12], &vfs::vops::u32_to_be(rx.dst));
            cmsgs.push((inet::SOL_IP, 8, vfs::vops::vec_from_slice(&info)));
        }
        if self.ip.recvttl.load() {
            cmsgs.push((inet::SOL_IP, 2, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(rx.ttl as i32))));
        }
        if self.ip.recvtos.load() {
            let mut tv = Vec::new();
            tv.push(rx.tos);
            cmsgs.push((inet::SOL_IP, 1, tv));
        }
        if self.ip.recvopts.load() && !rx.ip_opts.is_empty() {
            cmsgs.push((inet::SOL_IP, 6, vfs::vops::vec_from_slice(&rx.ip_opts)));
        }
        if self.ip.retopts.load() && !rx.ip_opts.is_empty() {
            cmsgs.push((inet::SOL_IP, 7, vfs::vops::vec_from_slice(&rx.ip_opts)));
        }
        Ok((n, d.len(), Some(inet::sockaddr(rx.src, 0)), Vec::new(), None, cmsgs))
    }

    fn recv(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32> {
        let (n, full, from, rights, _, _) = self.recv_with_meta(buf, flags, nb)?;
        Ok((n, full, from, rights))
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let b = *self.bound.lock_irqsave();
        Ok(inet::sockaddr(b.0, if self.ping { b.1 } else { 0 }))
    }

    fn setopt(&self, level: u32, name: u32, v: &[u8]) -> Result<(), i32> {
        match level { inet::SOL_IP => self.ip.set(name, v, &self.common.ns), 1 | 255 => Ok(()), _ => Err(ENOPROTOOPT) } // SOL_ICMP filters, SOL_RAW
    }

    fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> {
        match level {
            inet::SOL_IP => {
                if name == 52 { return Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(self.proto as i32))); }
                let mtu = if name == 14 {
                    let peer = self.bound.lock_irqsave().2;
                    if peer != 0 {
                        match ip::route_mtu(&self.common.ns, inet::v4(peer)) { Some(m) => m, None => 0 }
                    } else { 0 }
                } else {
                    1500
                };
                self.ip.get_with_mtu(name, mtu)
            }
            _ => Err(EOPNOTSUPP),
        }
    }

    fn poll(&self) -> u16 {
        let mut r = POLLOUT;
        if self.rx.lock_irqsave().len() != 0 { r |= POLLIN; }
        if !vfs::vops::vecdeque_is_empty(self.errq.lock_irqsave().borrow()) || self.common.err.load() != 0 { r |= POLLERR; }
        r
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        match cmd {
            0x541b => {
                let n = match vfs::vops::vecdeque_front(self.rx.lock_irqsave().borrow()) { Some(d) => d.data.len(), None => 0 } as i32;
                if write_val(arg, &n).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x5411 => {
                if write_val(arg, &0i32).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            _ => super::dev_ioctl_fam(&self.common.ns, AF_INET, cmd, arg),
        }
    }

    fn release(&self) {
        self.ip.cleanup(&self.common.ns);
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
        vfs::vops::drop_val(t);
        RAW4_ACTIVE.fetch_sub(1);
        if !self.ping {
            if self.proto == 17 || self.proto == 255 { let _ = RAW4_UDP_ACTIVE.fetch_sub(1); }
            if self.proto == 6 || self.proto == 255 { let _ = RAW4_TCP_ACTIVE.fetch_sub(1); }
        }
    }
}

// ---- AF_INET6 SOCK_RAW ---------------------------------------------------------------

struct Ping6Err {
    dst: Addr,
    offender: Addr,
    err: i32,
    origin: u8,
    ty: u8,
    code: u8,
    info: u32,
    hop: u8,
    quoted: Vec<u8>,
}

impl Clone for Ping6Err {
    fn clone(&self) -> Self {
        Ping6Err {
            dst: self.dst,
            offender: self.offender,
            err: self.err,
            origin: self.origin,
            ty: self.ty,
            code: self.code,
            info: self.info,
            hop: self.hop,
            quoted: vfs::vops::vec_from_slice(&self.quoted),
        }
    }
}

pub struct Raw6 {
    common: Common,
    ip6: Ipv6Opts,
    proto: u8,
    ping: bool,
    csum_off: AtomicI32Cell,
    rx: SpinLock<VecDeque<(Vec<u8>, Addr, u32, u8, Addr, u8)>>, // (payload, src, ifindex, hop, dst, tclass)
    errq: SpinLock<VecDeque<Ping6Err>>,
    bound: SpinLock<(Addr, u16, Addr)>,                        // (local, ping_id, peer)
    icmp6_filter: SpinLock<[u32; 8]>,                          // bit set => blocked (Linux ICMP6_FILTER)
    tx_cork: SpinLock<Vec<u8>>,
    #[allow(dead_code)]
    me: WeakShared<Raw6>,
    id: u64,
}

exec static RAW6_RX_CLASS: LockClass = LockClass::new("raw6_rx");
exec static RAW6_ERRQ_CLASS: LockClass = LockClass::new("raw6_errq");
exec static RAW6_BOUND_CLASS: LockClass = LockClass::new("raw6_bound");
exec static RAW6_FLT_CLASS: LockClass = LockClass::new("raw6_flt");
exec static TABLE6_CLASS: LockClass = LockClass::new("raw6_table");
exec static TABLE6: SpinLock<Vec<WeakShared<Raw6>>> = SpinLock::new(&TABLE6_CLASS, Vec::new());

fn all6() -> Vec<Shared<Raw6>> {
    let mut t = TABLE6.lock_irqsave();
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
                if let Some(s) = w.upgrade() { out.push(s); }
                t.push(w);
            }
        }
    }
    out
}

pub fn create6(ty: u32, proto: u32) -> Result<super::SocketHandle, i32> {
    let ping = ty == SOCK_DGRAM;
    if ping && proto != inet::IPPROTO_ICMPV6 { return Err(EPROTONOSUPPORT); }
    if proto == 0 || proto > 255 { return Err(EPROTONOSUPPORT); }
    let net = crate::nsproxy::current().net;
    if ping {
        check_ping_perm(&net)?;
    } else if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_RAW) {
        return Err(EPERM);
    }
    let default_csum = if proto as u8 == inet::IPPROTO_ICMPV6 as u8 { 2 } else { -1 };
    let s = Shared::new_cyclic(|me| {
        let id = me.id();
        Raw6 {
            common: Common::new(),
            ip6: Ipv6Opts::new(),
            proto: proto as u8,
            ping,
            csum_off: AtomicI32Cell::new(default_csum),
            rx: SpinLock::new(&RAW6_RX_CLASS, VecDeque::new()),
            errq: SpinLock::new(&RAW6_ERRQ_CLASS, VecDeque::new()),
            bound: SpinLock::new(&RAW6_BOUND_CLASS, (0, 0, 0)),
            icmp6_filter: SpinLock::new(&RAW6_FLT_CLASS, [0u32; 8]),
            tx_cork: SpinLock::new(&RAW6_BOUND_CLASS, Vec::new()),
            me,
            id,
        }
    });
    if !ping && proto == 255 {
        s.ip6.hdrincl.store(true);
    }
    TABLE6.lock_irqsave().push(Shared::downgrade(&s));
    RAW6_ACTIVE.fetch_add(1);
    if !ping {
        if proto == 17 || proto == 255 { let _ = RAW6_UDP_ACTIVE.fetch_add(1); }
        if proto == 6 || proto == 255 { let _ = RAW6_TCP_ACTIVE.fetch_add(1); }
    }
    Ok(super::SocketHandle::Raw6(s))
}

pub fn ping6_reply(net: &super::ns::NetNs, src: Addr, dst: Addr, ifindex: u32, hop: u8, tclass: u8, d: &[u8]) {
    let Some(id) = parse_icmp_echo_id(d) else { return };
    let socks = all6();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id || !s.ping || s.bound.lock_irqsave().1 != id { continue; }
        let bdev = s.common.bound_dev.load();
        if bdev != 0 && bdev != ifindex { continue; }
        let Some(keep) = s.common.run_filter(d, 0x86dd, ifindex) else { continue };
        let mut q = s.rx.lock_irqsave();
        if q.len() < 256 { q.push_back((vfs::vops::vec_from_slice(&d[..keep]), src, ifindex, hop, dst, tclass)); }
        vfs::vops::drop_val(q);
        s.common.wake();
    }
}

pub fn ping6_error(net: &super::ns::NetNs, id: u16, qdst: Addr, offender: Addr, err: i32, ty: u8, code: u8, info: u32, hop: u8, quoted: &[u8]) {
    let socks = all6();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id || !s.ping || s.bound.lock_irqsave().1 != id { continue; }
        if s.ip6.has_flag(25) {
            let mut eq = s.errq.lock_irqsave();
            if eq.len() < 64 {
                eq.push_back(Ping6Err { dst: qdst, offender, err, origin: 3, ty, code, info, hop, quoted: vfs::vops::vec_from_slice(quoted) });
            }
        }
        s.common.err.store(err);
        s.common.wake();
    }
}

pub fn raw6_error(net: &super::ns::NetNs, proto: u8, qsrc: Addr, qdst: Addr, offender: Addr, err: i32, ty: u8, code: u8, info: u32, hop: u8, quoted: &[u8]) {
    let socks = all6();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id || s.ping || s.proto != proto { continue; }
        let (lip, _, peer) = *s.bound.lock_irqsave();
        if !inet::is_any(lip) && lip != qsrc { continue; }
        if !inet::is_any(peer) && peer != qdst { continue; }
        if s.ip6.has_flag(25) {
            let mut eq = s.errq.lock_irqsave();
            if eq.len() < 64 {
                eq.push_back(Ping6Err { dst: qdst, offender, err, origin: 3, ty, code, info, hop, quoted: vfs::vops::vec_from_slice(quoted) });
            }
        }
        if !inet::is_any(peer) || s.ip6.has_flag(25) {
            s.common.err.store(err);
        }
        s.common.wake();
    }
}

pub fn deliver6_tc(net: &super::ns::NetNs, proto: u8, payload: &[u8], src: Addr, dst: Addr, ifindex: u32, hop: u8, tclass: u8) {
    if RAW6_ACTIVE.load_relaxed() == 0 {
        return;
    }
    let socks = all6();
    let mut si: usize = 0;
    while si < socks.len()
        decreases socks@.len() - si,
    {
        let s = &socks[si];
        si += 1;
        if s.common.ns.id != net.id || s.ping || s.proto != proto { continue; }
        let bdev = s.common.bound_dev.load();
        if bdev != 0 && bdev != ifindex { continue; }
        let (lip, _, peer) = *s.bound.lock_irqsave();
        if !inet::is_any(lip) && lip != dst { continue; }
        if peer != 0 && peer != src { continue; }
        if proto == inet::IPPROTO_ICMPV6 as u8 && !payload.is_empty() {
            let flt = *s.icmp6_filter.lock_irqsave();
            if icmp6_filter_blocked(&flt, payload[0]) { continue; }
        }
        let csum_off = s.csum_off.load();
        match raw6_csum_bounds(payload.len(), csum_off) {
            Err(()) => continue,
            Ok(Some(_)) => {
                if ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, proto, payload.len()), payload)) != 0 {
                    continue;
                }
            }
            Ok(None) => {}
        }
        let Some(keep) = s.common.run_filter(payload, 0x86dd, ifindex) else { continue };
        let mut q = s.rx.lock_irqsave();
        if q.len() < 256 { q.push_back((vfs::vops::vec_from_slice(&payload[..keep]), src, ifindex, hop, dst, tclass)); }
        vfs::vops::drop_val(q);
        s.common.wake();
    }
}

fn ping6_port_in_use(ns_id: u32, p: u16) -> bool {
    let t = TABLE6.lock_irqsave();
    let tref = t.borrow();
    let mut k: usize = 0;
    while k < tref.len()
        invariant
            0 <= k <= tref@.len(),
        decreases tref@.len() - k,
    {
        if let Some(s) = tref[k].upgrade() {
            if s.common.ns.id == ns_id && s.ping && s.bound.lock_irqsave().1 == p {
                return true;
            }
        }
        k += 1;
    }
    false
}

fn ping6_port_conflict(self_id: u64, ns_id: u32, port: u16, ip: Addr) -> bool {
    let t = TABLE6.lock_irqsave();
    let tref = t.borrow();
    let mut k: usize = 0;
    while k < tref.len()
        invariant
            0 <= k <= tref@.len(),
        decreases tref@.len() - k,
    {
        if let Some(s) = tref[k].upgrade() {
            if s.id != self_id && s.common.ns.id == ns_id && s.ping {
                let (s_lip, s_port, _) = *s.bound.lock_irqsave();
                if s_port == port && (inet::is_any(ip) || s_lip == ip || inet::is_any(s_lip)) {
                    return true;
                }
            }
        }
        k += 1;
    }
    false
}

impl Socket for Raw6 {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_INET6 }
    fn sock_type(&self) -> u32 { if self.ping { SOCK_DGRAM } else { SOCK_RAW } }
    fn protocol(&self) -> u32 { self.proto as u32 }

    fn bind(&self, a: &[u8]) -> Result<(), i32> {
        let (ip, port, scope) = inet::parse6(a)?;
        if !inet::is_any(ip) { inet::check_local(&self.common.ns, ip)?; }
        if self.ping {
            let reuse = self.common.reuseaddr.load();
            let ns_id = self.common.ns.id;
            let id = if port == 0 {
                match inet::pick_port_ns(&self.common.ns, 0, |p| ping6_port_in_use(ns_id, p)) {
                    Some(p) => p,
                    None => return Err(EAGAIN),
                }
            } else {
                if !reuse && ping6_port_conflict(self.id, ns_id, port, ip) {
                    return Err(EADDRINUSE);
                }
                port
            };
            let mut b = self.bound.lock_irqsave();
            b.0 = ip;
            b.1 = id;
        } else {
            self.bound.lock_irqsave().0 = ip;
        }
        if scope != 0 && self.common.bound_dev.load() == 0 {
            self.common.bound_dev.store(scope);
        }
        Ok(())
    }

    fn connect(&self, a: &[u8], _nb: bool) -> Result<(), i32> {
        let (ip, _, scope) = inet::parse6(a)?;
        self.bound.lock_irqsave().2 = ip;
        if scope != 0 && self.common.bound_dev.load() == 0 {
            self.common.bound_dev.store(scope);
        }
        Ok(())
    }

    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nb: bool, r: Vec<Shared<crate::process::File>>) -> Result<usize, i32> {
        self.send_with_meta(data, to, flags, nb, r, &SendMeta::default())
    }

    fn send_with_meta(&self, data: &[u8], to: Option<&[u8]>, flags: u32, _nb: bool, _r: Vec<Shared<crate::process::File>>, meta: &SendMeta) -> Result<usize, i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        let (raw_dst, sin6_port, scope) = match to {
            Some(a) => inet::parse6(a)?,
            None => {
                let d = self.bound.lock_irqsave().2;
                if d == 0 { return Err(EDESTADDRREQ); }
                (d, 0, 0)
            }
        };
        let hdrincl = !self.ping && self.ip6.hdrincl.load();
        let (dst, tx_proto, hop_override, src_override, send_slice): (Addr, u8, Option<u8>, Option<Addr>, &[u8]) = if hdrincl {
            if data.len() < 40 || (data[0] >> 4) != 6 { return Err(EINVAL); }
            let ip6_dst = vfs::vops::u128_from_be([
                data[24], data[25], data[26], data[27], data[28], data[29], data[30], data[31],
                data[32], data[33], data[34], data[35], data[36], data[37], data[38], data[39],
            ]);
            let eff_dst = if ip6_dst != 0 { ip6_dst } else if raw_dst != 0 { raw_dst } else { 1 };
            let ip6_src = vfs::vops::u128_from_be([
                data[8], data[9], data[10], data[11], data[12], data[13], data[14], data[15],
                data[16], data[17], data[18], data[19], data[20], data[21], data[22], data[23],
            ]);
            (eff_dst, data[6], Some(data[7]), if ip6_src != 0 { Some(ip6_src) } else { None }, &data[40..])
        } else {
            let eff_dst = if !self.ping && raw_dst == 0 { 1 } else { raw_dst };
            let eff_proto = if !self.ping && sin6_port != 0 {
                if sin6_port > 255 { return Err(EINVAL); }
                if self.proto == 255 { sin6_port as u8 } else if sin6_port as u8 == self.proto { self.proto } else { return Err(EINVAL); }
            } else {
                self.proto
            };
            (eff_dst, eff_proto, None, None, data)
        };
        if self.ping {
            if send_slice.len() < 8 || send_slice[0] != 128 || send_slice[1] != 0 { return Err(EINVAL); }
        }
        let sticky_pk = *self.ip6.sticky_pktinfo.lock_irqsave();
        let mut oif = match meta.oif {
            Some(o) => o,
            None => match sticky_pk {
                Some((_, idx)) if idx != 0 => idx,
                _ => 0,
            },
        };
        if oif == 0 { oif = if scope != 0 { scope } else { self.common.bound_dev.load() }; }
        if oif == 0 && inet::is_multicast(dst) { oif = self.ip6.mc_if.load(); }
        let bound_src = self.bound.lock_irqsave().0;
        let src = if let Some(s_hdr) = src_override {
            s_hdr
        } else if let Some(ms) = meta.src {
            ms
        } else if let Some((sp, _)) = sticky_pk {
            if !inet::is_any(sp) {
                sp
            } else if !inet::is_any(bound_src) {
                bound_src
            } else {
                match self.common.ns.lookup6(dst, oif) { Some(r) => r.2, None => return Err(ENETUNREACH) }
            }
        } else if !inet::is_any(bound_src) {
            bound_src
        } else {
            match self.common.ns.lookup6(dst, oif) { Some(r) => r.2, None => return Err(ENETUNREACH) }
        };
        let hop = if let Some(h) = hop_override {
            h
        } else if let Some(h) = meta.ttl {
            h
        } else if inet::is_multicast(dst) {
            let h = self.ip6.mc_hops.load();
            if h < 0 { 1 } else { h as u8 }
        } else {
            self.ip6.hop_limit()
        };
        let tclass = match meta.tos { Some(t) => t, None => self.ip6.tclass.load() as u8 };
        let mut buf = vfs::vops::vec_from_slice(send_slice);
        if !self.ping && !hdrincl && (flags & MSG_MORE) != 0 {
            let mut ck = self.tx_cork.lock_irqsave();
            if buf.len() > 65535 || ck.len() > 65535 - buf.len() { return Err(EMSGSIZE); }
            vfs::vops::vec_extend_from_slice(&mut ck, &buf);
            return Ok(data.len());
        }
        if !self.ping && !hdrincl {
            let mut ck = self.tx_cork.lock_irqsave();
            if !ck.is_empty() {
                let mut whole = vfs::vops::mem_replace(&mut *ck, Vec::new());
                if buf.len() > 65535 || whole.len() > 65535 - buf.len() { return Err(EMSGSIZE); }
                vfs::vops::vec_extend_from_slice(&mut whole, &buf);
                buf = whole;
            }
        }
        if self.ping {
            let mut id = self.bound.lock_irqsave().1;
            if id == 0 { id = (crate::time::now_ns() as u16) | 1; self.bound.lock_irqsave().1 = id; }
            vfs::vops::slice_copy(&mut buf.as_mut_slice()[4..6], &vfs::vops::u16_to_be(id));
            vfs::vops::vec_set(&mut buf, 2, 0);
            vfs::vops::vec_set(&mut buf, 3, 0);
            let mut c = ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, inet::IPPROTO_ICMPV6 as u8, buf.len()), &buf));
            if c == 0 { c = 0xffff; }
            vfs::vops::slice_copy(&mut buf.as_mut_slice()[2..4], &vfs::vops::u16_to_be(c));
        } else if !hdrincl {
            let csum_off = self.csum_off.load();
            let off_opt = match raw6_csum_bounds(buf.len(), csum_off) { Ok(v) => v, Err(()) => return Err(EINVAL) };
            if let Some(off) = off_opt {
                vfs::vops::vec_set(&mut buf, off, 0);
                vfs::vops::vec_set(&mut buf, off + 1, 0);
                let mut c = ip::csum_fold(ip::csum_add(ip::pseudo(src, dst, tx_proto, buf.len()), &buf));
                if c == 0 && (tx_proto == 17 || tx_proto == inet::IPPROTO_ICMPV6 as u8) { c = 0xffff; }
                vfs::vops::slice_copy(&mut buf.as_mut_slice()[off..off + 2], &vfs::vops::u16_to_be(c));
            }
        }
        let rt = match &*self.ip6.rthdr.lock_irqsave() { Some(v) => Some(vfs::vops::vec_from_slice(v)), None => None };
        let rt_ref = match &rt { Some(v) => Some(v.as_slice()), None => None };
        let mtu = self.ip6.mtu.load();
        let md = self.ip6.mtu_discover.load();
        let forbid_frag = md == 2 || md == 3 || md == 4;
        match super::ipv6::output_tc_mc(&self.common.ns, src, dst, tx_proto, &buf, hop, tclass, rt_ref, oif, mtu, self.ip6.mc_loop.load(), forbid_frag) {
            Ok(()) => {
                super::ip::drain_rx_now();
                Ok(data.len())
            }
            Err(e) => {
                if e == EMSGSIZE && self.ip6.has_flag(25) {
                    let mut pmtu = match self.common.ns.route_mtu6(dst, oif) { Some(m) => m, None => 1500 };
                    if mtu != 0 { pmtu = min_u32(pmtu, mtu); }
                    let mut eq = self.errq.lock_irqsave();
                    if eq.len() < 64 {
                        let qlen = min_usize(buf.len(), 128);
                        eq.push_back(Ping6Err {
                            dst,
                            offender: src,
                            err: EMSGSIZE,
                            origin: 1,
                            ty: 0,
                            code: 0,
                            info: pmtu,
                            hop: 0,
                            quoted: vfs::vops::vec_from_slice(&buf[..qlen]),
                        });
                    }
                    vfs::vops::drop_val(eq);
                    self.common.wake();
                }
                Err(e)
            }
        }
    }

    fn recv_with_meta(&self, buf: &mut [u8], flags: u32, nb: bool)
        -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        if flags & 0x2000 != 0 {
            let ee = {
                let mut eq = self.errq.lock_irqsave();
                if flags & MSG_PEEK != 0 {
                    match vfs::vops::vecdeque_front(eq.borrow()) { Some(e) => e.clone(), None => return Err(EAGAIN) }
                } else {
                    let Some(e) = eq.pop_front() else { return Err(EAGAIN); };
                    let next_err = match vfs::vops::vecdeque_front(eq.borrow()) { Some(n) => n.err, None => 0 };
                    self.common.err.store(next_err);
                    e
                }
            };
            let n = min_usize(buf.len(), ee.quoted.len());
            vfs::vops::slice_copy(&mut buf[..n], &ee.quoted[..n]);
            let mut ext = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(ee.err as u32));
            ext.push(ee.origin);
            ext.push(ee.ty);
            ext.push(ee.code);
            ext.push(0);
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(ee.info));
            vfs::vops::vec_extend_from_slice(&mut ext, &vfs::vops::u32_to_le(0u32));
            vfs::vops::vec_extend_from_slice(&mut ext, &inet::sockaddr6(ee.offender, 0, 0));
            let mut cmsgs = Vec::new();
            cmsgs.push((inet::SOL_IPV6, 25, ext));
            if (self.ip6.has_flag(51) || self.ip6.has_flag(8)) && ee.hop != 0 {
                cmsgs.push((inet::SOL_IPV6, 52, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(ee.hop as i32))));
            }
            return Ok((n, ee.quoted.len(), Some(inet::sockaddr6(ee.dst, 0, 0)), Vec::new(), None, cmsgs));
        }
        self.common.wait(nb, false, || {
            (self.rx.lock_irqsave().len() != 0) || self.common.err.load() != 0
        })?;
        let e = self.common.err.swap(0);
        if e != 0 {
            return Err(e);
        }
        let mut q = self.rx.lock_irqsave();
        let pkt_opt = if flags & MSG_PEEK != 0 {
            match vfs::vops::vecdeque_front(q.borrow()) {
                Some((d, src, ifindex, hop, dst, tclass)) => Some((vfs::vops::vec_from_slice(d), *src, *ifindex, *hop, *dst, *tclass)),
                None => None,
            }
        } else {
            q.pop_front()
        };
        let Some((d, src, ifindex, hop, dst, tclass)) = pkt_opt else {
            return Ok((0, 0, None, Vec::new(), None, Vec::new()));
        };
        let n = min_usize(buf.len(), d.len());
        vfs::vops::slice_copy(&mut buf[..n], &d[..n]);
        let mut cmsgs = Vec::new();
        if self.ip6.has_flag(51) {
            cmsgs.push((inet::SOL_IPV6, 52, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(hop as i32))));
        }
        if self.ip6.has_flag(8) {
            cmsgs.push((inet::SOL_IPV6, 8, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(hop as i32))));
        }
        if self.ip6.has_flag(49) || self.ip6.has_flag(2) {
            let mut info = Vec::new();
            vfs::vops::vec_extend_from_slice(&mut info, &vfs::vops::u128_to_be(dst));
            vfs::vops::vec_extend_from_slice(&mut info, &vfs::vops::u32_to_le(ifindex));
            let cty = if self.ip6.has_flag(49) { 50 } else { 2 };
            cmsgs.push((inet::SOL_IPV6, cty, info));
        }
        if self.ip6.has_flag(66) {
            cmsgs.push((inet::SOL_IPV6, 67, vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(tclass as i32))));
        }
        let is_ll_or_mc = (src >> 118) == 0x3fa || ((src >> 120) == 0xff && ((src >> 112) & 0x0f) <= 2);
        let scope = if is_ll_or_mc { ifindex } else { 0 };
        Ok((n, d.len(), Some(inet::sockaddr6(src, 0, scope)), Vec::new(), None, cmsgs))
    }

    fn recv(&self, buf: &mut [u8], flags: u32, nb: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<crate::process::File>>), i32> {
        let (n, full, from, rights, _, _) = self.recv_with_meta(buf, flags, nb)?;
        Ok((n, full, from, rights))
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> {
        let b = *self.bound.lock_irqsave();
        Ok(inet::sockaddr6(b.0, if self.ping { b.1 } else { 0 }, self.common.bound_dev.load()))
    }

    fn setopt(&self, level: u32, name: u32, v: &[u8]) -> Result<(), i32> {
        match level {
            inet::SOL_IPV6 if name == 7 => {
                // IPV6_CHECKSUM: immutable on ICMPv6 raw sockets; -1 disables, otherwise must be even
                let val = validate_ipv6_csum_opt(self.proto, v)?;
                self.csum_off.store(val);
                Ok(())
            }
            inet::SOL_IPV6 => self.ip6.set(name, v, false, &self.common.ns),
            58 => {
                if name == 1 {
                    let mut f = [0u32; 8];
                    let cnt = min_usize(v.len() / 4, 8);
                    proof {
                        assert((v@.len() / 4) * 4 <= v@.len()) by (nonlinear_arith);
                    }
                    let mut k: usize = 0;
                    while k < cnt
                        invariant
                            0 <= k <= cnt,
                            cnt <= 8,
                            4 * cnt <= v@.len(),
                        decreases cnt - k,
                    {
                        proof {
                            assert(4 * k + 4 <= 4 * cnt) by (nonlinear_arith)
                                requires k < cnt;
                        }
                        f[k] = vfs::vops::u32_from_le([v[4 * k], v[4 * k + 1], v[4 * k + 2], v[4 * k + 3]]);
                        k += 1;
                    }
                    *self.icmp6_filter.lock_irqsave() = f;
                    Ok(())
                } else {
                    Err(ENOPROTOOPT)
                }
            }
            255 => Ok(()),
            _ => Err(ENOPROTOOPT),
        }
    }

    fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> {
        match level {
            inet::SOL_IPV6 if name == 7 => Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(self.csum_off.load()))),
            inet::SOL_IPV6 => {
                let mtu = if name == 24 {
                    let peer = self.bound.lock_irqsave().2;
                    if !inet::is_any(peer) {
                        match ip::route_mtu(&self.common.ns, peer) { Some(m) => m, None => 0 }
                    } else { 0 }
                } else { 0 };
                self.ip6.get(name, mtu)
            }
            58 if name == 1 => {
                let f = *self.icmp6_filter.lock_irqsave();
                let mut out = Vec::new();
                let mut k: usize = 0;
                while k < 8
                    decreases 8 - k,
                {
                    vfs::vops::vec_extend_from_slice(&mut out, &vfs::vops::u32_to_le(f[k]));
                    k += 1;
                }
                Ok(out)
            }
            _ => Err(EOPNOTSUPP),
        }
    }

    fn poll(&self) -> u16 {
        let mut r = POLLOUT;
        if self.rx.lock_irqsave().len() != 0 { r |= POLLIN; }
        if !vfs::vops::vecdeque_is_empty(self.errq.lock_irqsave().borrow()) || self.common.err.load() != 0 { r |= POLLERR; }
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
                let n = self.tx_cork.lock_irqsave().len() as i32;
                if write_val(arg, &n).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            _ => super::dev_ioctl_fam(&self.common.ns, AF_INET6, cmd, arg),
        }
    }

    fn release(&self) {
        self.ip6.cleanup(&self.common.ns);
        let mut t = TABLE6.lock_irqsave();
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
        vfs::vops::drop_val(t);
        RAW6_ACTIVE.fetch_sub(1);
        if !self.ping {
            if self.proto == 17 || self.proto == 255 { let _ = RAW6_UDP_ACTIVE.fetch_sub(1); }
            if self.proto == 6 || self.proto == 255 { let _ = RAW6_TCP_ACTIVE.fetch_sub(1); }
        }
    }
}

pub fn table(net: &super::ns::NetNs, v6: bool) -> Vec<(Addr, Addr, u8, usize, u32, u64, u16, bool)> {
    let mut out = Vec::new();
    if v6 {
        let socks = all6();
        let mut si: usize = 0;
        while si < socks.len()
            decreases socks@.len() - si,
        {
            let s = &socks[si];
            if s.common.ns.id == net.id {
                let (la, pid, ra) = *s.bound.lock_irqsave();
                out.push((la, ra, s.proto, s.rx.lock_irqsave().len(), s.common.uid.load(), super::socket_inode(s.common.cookie), pid, s.ping));
            }
            si += 1;
        }
    } else {
        let socks = all();
        let mut si: usize = 0;
        while si < socks.len()
            decreases socks@.len() - si,
        {
            let s = &socks[si];
            if s.common.ns.id == net.id {
                let (la, pid, ra) = *s.bound.lock_irqsave();
                out.push((inet::v4(la), inet::v4(ra), s.proto, s.rx.lock_irqsave().len(), s.common.uid.load(), super::socket_inode(s.common.cookie), pid, s.ping));
            }
            si += 1;
        }
    }
    out
}

} // verus!
