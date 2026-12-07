// SPDX-License-Identifier: Apache-2.0
//! What AF_INET and AF_INET6 sockets share: addresses, sockaddr_in and
//! sockaddr_in6, the IP- and IPv6-level options, and local port allocation
//! (inet_csk_get_port(), inet_hash_connect()).
//!
//! An address is a u128 in IPv6 form; an IPv4 address is its v4-mapped
//! form (::ffff:a.b.c.d). That is how a dual-stack AF_INET6 socket sees
//! IPv4 peers in the C too, and it lets one UDP and one TCP serve both
//! families: the destination's form decides which IP carries a packet.
extern crate alloc;
use super::*;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell};
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::inet::*;

verus! {

pub struct McFilter4 {
    pub group: u32,
    pub dev: u32,
    pub include: bool,
    pub srcs: Vec<u32>,
}

impl Clone for McFilter4 {
    fn clone(&self) -> Self {
        let mut s = Vec::new();
        let mut i: usize = 0;
        while i < self.srcs.len()
            decreases self.srcs@.len() - i,
        {
            s.push(self.srcs[i]);
            i += 1;
        }
        McFilter4 { group: self.group, dev: self.dev, include: self.include, srcs: s }
    }
}

pub struct McFilter6 {
    pub group: u128,
    pub dev: u32,
    pub include: bool,
    pub srcs: Vec<u128>,
}

impl Clone for McFilter6 {
    fn clone(&self) -> Self {
        let mut s = Vec::new();
        let mut i: usize = 0;
        while i < self.srcs.len()
            decreases self.srcs@.len() - i,
        {
            s.push(self.srcs[i]);
            i += 1;
        }
        McFilter6 { group: self.group, dev: self.dev, include: self.include, srcs: s }
    }
}

/// The IP-level options every AF_INET (and AF_INET6) socket keeps.
pub struct IpOpts {
    pub ttl: AtomicU32Cell,
    pub tos: AtomicU32Cell,
    pub hdrincl: AtomicBoolCell,
    pub recverr: AtomicBoolCell,
    pub pktinfo: AtomicBoolCell,
    pub recvttl: AtomicBoolCell,
    pub recvtos: AtomicBoolCell,
    pub recvopts: AtomicBoolCell,
    pub retopts: AtomicBoolCell,
    pub passsec: AtomicBoolCell,
    pub recvorigdstaddr: AtomicBoolCell,
    pub checksum: AtomicBoolCell,
    pub recvfragsize: AtomicBoolCell,
    pub bind_no_port: AtomicBoolCell,
    pub mtu_discover: AtomicU32Cell,
    pub mc_if: AtomicU32Cell,
    pub mc_if_addr: AtomicU32Cell,
    pub mc_ttl: AtomicU32Cell,
    pub mc_loop: AtomicBoolCell,
    pub unicast_if: AtomicU32Cell,
    pub local_port_range: AtomicU32Cell,
    pub has_options: AtomicBoolCell,
    pub options: SpinLock<Vec<u8>>,
    /// Multicast groups joined, with the interface: memberships are the
    /// socket's own, and not inherited by accept().
    pub groups: SpinLock<Vec<(u32, u32)>>,
    pub msf: SpinLock<Vec<McFilter4>>,
}

exec static GROUPS_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("ip_mc_groups");
exec static MSF_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("ip_mc_msf");
exec static IP_OPTS_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("ip_opts");
exec static OPT6_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("ipv6_txoptions");
exec static MSF6_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("ipv6_mc_msf");
exec static NEXT_PORT: AtomicU32Cell = AtomicU32Cell::new(0);

fn vec_contains_u32(v: &[u32], val: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        if v[i] == val { return true; }
        i += 1;
    }
    false
}

fn vec_contains_u128(v: &[u128], val: u128) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        if v[i] == val { return true; }
        i += 1;
    }
    false
}

fn vec_contains_pair4(v: &[(u32, u32)], g: u32, dev: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        if v[i].0 == g && v[i].1 == dev { return true; }
        i += 1;
    }
    false
}

fn vec_contains_pair6(v: &[(u128, u32)], g: u128, dev: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v@.len() - i,
    {
        if v[i].0 == g && v[i].1 == dev { return true; }
        i += 1;
    }
    false
}

fn vec_remove_u32_once(v: &mut Vec<u32>, target: u32) -> bool {
    let old = vfs::vops::mem_replace(v, Vec::new());
    let mut removed = false;
    let mut i: usize = 0;
    while i < old.len()
        decreases old@.len() - i,
    {
        if !removed && old[i] == target {
            removed = true;
        } else {
            v.push(old[i]);
        }
        i += 1;
    }
    removed
}

fn vec_remove_u32_all(v: &mut Vec<u32>, target: u32) {
    let old = vfs::vops::mem_replace(v, Vec::new());
    let mut i: usize = 0;
    while i < old.len()
        decreases old@.len() - i,
    {
        if old[i] != target {
            v.push(old[i]);
        }
        i += 1;
    }
}

fn vec_remove_u128_once(v: &mut Vec<u128>, target: u128) -> bool {
    let old = vfs::vops::mem_replace(v, Vec::new());
    let mut removed = false;
    let mut i: usize = 0;
    while i < old.len()
        decreases old@.len() - i,
    {
        if !removed && old[i] == target {
            removed = true;
        } else {
            v.push(old[i]);
        }
        i += 1;
    }
    removed
}

fn find_dev4_by_addr(net: &super::ns::NetNs, addr: u32) -> Option<u32> {
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        invariant
            0 <= ii <= all@.len(),
        decreases all@.len() - ii,
    {
        let addrs = all[ii].addrs.lock_irqsave();
        let addrs_ref = addrs.borrow();
        let mut ai: usize = 0;
        while ai < addrs_ref.len()
            invariant
                0 <= ii < all@.len(),
                0 <= ai <= addrs_ref@.len(),
            decreases addrs_ref@.len() - ai,
        {
            if addrs_ref[ai].addr == addr {
                return Some(all[ii].index);
            }
            ai += 1;
        }
        ii += 1;
    }
    None
}

fn find_up_nonlo_index(net: &super::ns::NetNs) -> Option<u32> {
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        decreases all@.len() - ii,
    {
        if all[ii].up() && !all[ii].is_loopback() {
            return Some(all[ii].index);
        }
        ii += 1;
    }
    None
}

fn find_dev4(net: &super::ns::NetNs, addr: u32, idx: u32, group: u32) -> Option<u32> {
    if idx != 0 {
        return match net.by_index(idx) { Some(i) => Some(i.index), None => None };
    }
    if addr != 0 {
        return find_dev4_by_addr(net, addr);
    }
    if let Some(r) = net.lookup_oif(group, 0) {
        return Some(r.0.index);
    }
    if let Some(idx_u) = find_up_nonlo_index(net) {
        return Some(idx_u);
    }
    Some(net.loopback().index)
}

fn retain_msf4_ne(msf: &mut Vec<McFilter4>, g: u32, dev: u32) {
    let mut old = vfs::vops::mem_replace(msf, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(x) = old.pop() { rev.push(x); }
    }
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(f) = rev.pop() {
            if !(f.group == g && f.dev == dev) {
                msf.push(f);
            }
        }
    }
}

fn retain_msf6_ne(msf: &mut Vec<McFilter6>, g: u128, dev: u32) {
    let mut old = vfs::vops::mem_replace(msf, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(x) = old.pop() { rev.push(x); }
    }
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(f) = rev.pop() {
            if !(f.group == g && f.dev == dev) {
                msf.push(f);
            }
        }
    }
}

impl IpOpts {
    pub fn new() -> IpOpts {
        IpOpts {
            ttl: AtomicU32Cell::new(64),
            tos: AtomicU32Cell::new(0),
            hdrincl: AtomicBoolCell::new(false),
            recverr: AtomicBoolCell::new(false),
            pktinfo: AtomicBoolCell::new(false),
            recvttl: AtomicBoolCell::new(false),
            recvtos: AtomicBoolCell::new(false),
            recvopts: AtomicBoolCell::new(false),
            retopts: AtomicBoolCell::new(false),
            passsec: AtomicBoolCell::new(false),
            recvorigdstaddr: AtomicBoolCell::new(false),
            checksum: AtomicBoolCell::new(false),
            recvfragsize: AtomicBoolCell::new(false),
            bind_no_port: AtomicBoolCell::new(false),
            mtu_discover: AtomicU32Cell::new(1),
            mc_if: AtomicU32Cell::new(0),
            mc_if_addr: AtomicU32Cell::new(0),
            mc_ttl: AtomicU32Cell::new(1),
            mc_loop: AtomicBoolCell::new(true),
            unicast_if: AtomicU32Cell::new(0),
            local_port_range: AtomicU32Cell::new(0),
            has_options: AtomicBoolCell::new(false),
            options: SpinLock::new(&IP_OPTS_CLASS, Vec::new()),
            groups: SpinLock::new(&GROUPS_CLASS, Vec::new()),
            msf: SpinLock::new(&MSF_CLASS, Vec::new()),
        }
    }

    pub fn df_mode(&self) -> (bool, bool) {
        match self.mtu_discover.load() {
            0 | 5 => (false, false),
            1 => (true, false),
            2 | 3 | 4 => (true, true),
            _ => (true, false),
        }
    }

    pub fn cleanup(&self, net: &super::ns::NetNs) {
        let gs = vfs::vops::mem_replace(&mut *self.groups.lock_irqsave(), Vec::new());
        self.msf.lock_irqsave().clear();
        let mut i: usize = 0;
        while i < gs.len()
            decreases gs@.len() - i,
        {
            let (g, dev) = gs[i];
            if let Some(iface) = net.by_index(dev) { iface.leave_mc4(g); }
            i += 1;
        }
    }

    pub fn allows_src(&self, group: u32, dev: u32, src: u32) -> bool {
        {
            let gs = self.groups.lock_irqsave();
            let gs_ref = gs.borrow();
            let mut found = false;
            let mut i: usize = 0;
            while i < gs_ref.len()
                invariant
                    0 <= i <= gs_ref@.len(),
                decreases gs_ref@.len() - i,
            {
                let (g, d) = gs_ref[i];
                if g == group && (d == 0 || d == dev) { found = true; break; }
                i += 1;
            }
            if !found { return false; }
        }
        let msf = self.msf.lock_irqsave();
        let msf_ref = msf.borrow();
        let mut i: usize = 0;
        while i < msf_ref.len()
            invariant
                0 <= i <= msf_ref@.len(),
            decreases msf_ref@.len() - i,
        {
            let f = &msf_ref[i];
            if f.group == group && (f.dev == 0 || f.dev == dev) {
                let has = vec_contains_u32(&f.srcs, src);
                return if f.include { has } else { !has };
            }
            i += 1;
        }
        true
    }

    fn join_group(&self, net: &super::ns::NetNs, g: u32, dev: u32, max_memb: usize) -> Result<(), i32> {
        {
            let mut gs = self.groups.lock_irqsave();
            can_join_mcast4(&gs, g, dev, max_memb)?;
            gs.push((g, dev));
        }
        if let Some(i) = net.by_index(dev) { i.join_mc4(g); }
        super::ip::send_igmp_report(net, dev, g, 4, &[]);
        Ok(())
    }

    fn leave_group(&self, net: &super::ns::NetNs, g: u32, idx: u32, addr: u32, dev: Option<u32>) -> Result<(), i32> {
        let rdev_opt = {
            let mut gs = self.groups.lock_irqsave();
            let old = vfs::vops::mem_replace(&mut *gs, Vec::new());
            let mut removed: Option<u32> = None;
            let mut i: usize = 0;
            while i < old.len()
                decreases old@.len() - i,
            {
                let (x, d) = old[i];
                let matches = x == g && (idx == 0 || d == idx) && (addr == 0 || match dev { Some(dv) => d == dv, None => false });
                if removed.is_none() && matches {
                    removed = Some(d);
                } else {
                    gs.push((x, d));
                }
                i += 1;
            }
            removed
        };
        let Some(rdev) = rdev_opt else { return Err(EADDRNOTAVAIL); };
        retain_msf4_ne(&mut *self.msf.lock_irqsave(), g, rdev);
        if let Some(i) = net.by_index(rdev) { i.leave_mc4(g); }
        super::ip::send_igmp_report(net, rdev, g, 3, &[]);
        Ok(())
    }

    fn msf4_add_src(&self, net: &super::ns::NetNs, g: u32, dev: u32, src: u32, max_memb: usize, max_msf: usize) -> Result<(), i32> {
        let already = vec_contains_pair4(&*self.groups.lock_irqsave(), g, dev);
        if !already {
            self.join_group(net, g, dev, max_memb)?;
            let mut srcs = Vec::new();
            srcs.push(src);
            self.msf.lock_irqsave().push(McFilter4 { group: g, dev, include: true, srcs });
            return Ok(());
        }
        let mut msf = self.msf.lock_irqsave();
        let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let mut res: Result<(), i32> = Err(EINVAL);
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(mut f) = rev.pop() {
                if res.is_err() && f.group == g && f.dev == dev {
                    if !f.include {
                        res = Err(EINVAL);
                    } else if vec_contains_u32(&f.srcs, src) {
                        res = Err(EADDRNOTAVAIL);
                    } else if f.srcs.len() >= max_msf {
                        res = Err(ENOBUFS);
                    } else {
                        f.srcs.push(src);
                        res = Ok(());
                    }
                }
                msf.push(f);
            }
        }
        res
    }

    fn msf4_drop_src(&self, net: &super::ns::NetNs, g: u32, dev: u32, src: u32) -> Result<(), i32> {
        let mut empty_drop = false;
        let mut res: Result<(), i32> = Err(EADDRNOTAVAIL);
        {
            let mut msf = self.msf.lock_irqsave();
            let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
            let mut rev = Vec::new();
            while !old.is_empty()
                decreases old@.len(),
            {
                if let Some(x) = old.pop() { rev.push(x); }
            }
            let mut handled = false;
            while !rev.is_empty()
                decreases rev@.len(),
            {
                if let Some(mut f) = rev.pop() {
                    let mut keep = true;
                    if !handled && f.group == g && f.dev == dev {
                        handled = true;
                        if !f.include {
                            res = Err(EINVAL);
                        } else if !vec_remove_u32_once(&mut f.srcs, src) {
                            res = Err(EADDRNOTAVAIL);
                        } else {
                            res = Ok(());
                            if f.srcs.is_empty() {
                                keep = false;
                                empty_drop = true;
                            }
                        }
                    }
                    if keep { msf.push(f); }
                }
            }
        }
        res?;
        if empty_drop {
            let _ = self.leave_group(net, g, dev, 0, Some(dev));
        }
        Ok(())
    }

    fn msf4_block_src(&self, g: u32, dev: u32, src: u32, max_msf: usize) -> Result<(), i32> {
        if !vec_contains_pair4(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let mut msf = self.msf.lock_irqsave();
        let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let mut found = false;
        let mut res: Result<(), i32> = Ok(());
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(mut f) = rev.pop() {
                if !found && f.group == g && f.dev == dev {
                    found = true;
                    if f.include {
                        res = Err(EINVAL);
                    } else if vec_contains_u32(&f.srcs, src) {
                        res = Err(EADDRNOTAVAIL);
                    } else if f.srcs.len() >= max_msf {
                        res = Err(ENOBUFS);
                    } else {
                        f.srcs.push(src);
                    }
                }
                msf.push(f);
            }
        }
        res?;
        if !found {
            if max_msf == 0 { return Err(ENOBUFS); }
            let mut srcs = Vec::new();
            srcs.push(src);
            msf.push(McFilter4 { group: g, dev, include: false, srcs });
        }
        Ok(())
    }

    fn msf4_unblock_src(&self, g: u32, dev: u32, src: u32) -> Result<(), i32> {
        if !vec_contains_pair4(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let mut msf = self.msf.lock_irqsave();
        let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let mut res: Result<(), i32> = Err(EADDRNOTAVAIL);
        let mut handled = false;
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(mut f) = rev.pop() {
                if !handled && f.group == g && f.dev == dev {
                    handled = true;
                    if f.include {
                        res = Err(EINVAL);
                    } else if !vec_remove_u32_once(&mut f.srcs, src) {
                        res = Err(EADDRNOTAVAIL);
                    } else {
                        res = Ok(());
                    }
                }
                msf.push(f);
            }
        }
        res
    }

    fn msf4_set_ip_msfilter(&self, net: &super::ns::NetNs, v: &[u8], max_msf: usize) -> Result<(), i32> {
        if v.len() < 16 { return Err(EINVAL); }
        let g = vfs::vops::u32_from_be([v[0], v[1], v[2], v[3]]);
        let addr = vfs::vops::u32_from_be([v[4], v[5], v[6], v[7]]);
        let fmode = vfs::vops::u32_from_le([v[8], v[9], v[10], v[11]]);
        let numsrc = vfs::vops::u32_from_le([v[12], v[13], v[14], v[15]]) as usize;
        validate_msfilter_bounds(v.len(), 16, 4, fmode, numsrc, max_msf)?;
        let Some(dev) = find_dev4(net, addr, 0, g) else { return Err(ENODEV); };
        if !vec_contains_pair4(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let mut srcs = Vec::new();
        let mut k: usize = 0;
        let mut off: usize = 16;
        while k < numsrc
            invariant
                0 <= k <= numsrc,
                off == 16 + k * 4,
                16 + numsrc * 4 <= v@.len(),
            decreases numsrc - k,
        {
            proof {
                assert(off + 4 <= v@.len()) by (nonlinear_arith)
                    requires k < numsrc, off == 16 + k * 4, 16 + numsrc * 4 <= v@.len();
            }
            srcs.push(vfs::vops::u32_from_be([v[off], v[off + 1], v[off + 2], v[off + 3]]));
            off += 4;
            k += 1;
        }
        let mut msf = self.msf.lock_irqsave();
        retain_msf4_ne(&mut msf, g, dev);
        msf.push(McFilter4 { group: g, dev, include: fmode == 1, srcs });
        Ok(())
    }

    fn msf4_set_mcast_msfilter(&self, net: &super::ns::NetNs, v: &[u8], max_msf: usize) -> Result<(), i32> {
        if v.len() < 144 { return Err(EINVAL); }
        let idx = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
        let g = parse_sa_v4(&v[8..136])?;
        let fmode = vfs::vops::u32_from_le([v[136], v[137], v[138], v[139]]);
        let numsrc = vfs::vops::u32_from_le([v[140], v[141], v[142], v[143]]) as usize;
        validate_msfilter_bounds(v.len(), 144, 128, fmode, numsrc, max_msf)?;
        let Some(dev) = find_dev4(net, 0, idx, g) else { return Err(ENODEV); };
        if !vec_contains_pair4(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let _vlen = v.len();
        let mut srcs = Vec::new();
        let mut k: usize = 0;
        let mut off: usize = 144;
        while k < numsrc
            invariant
                0 <= k <= numsrc,
                off == 144 + k * 128,
                _vlen == v@.len(),
                144 + numsrc * 128 <= _vlen,
            decreases numsrc - k,
        {
            proof {
                assert(off + 128 <= _vlen && off + 128 <= usize::MAX) by (nonlinear_arith)
                    requires k < numsrc, off == 144 + k * 128, 144 + numsrc * 128 <= _vlen;
            }
            let end = off + 128;
            srcs.push(parse_sa_v4(&v[off..end])?);
            off += 128;
            k += 1;
        }
        let mut msf = self.msf.lock_irqsave();
        retain_msf4_ne(&mut msf, g, dev);
        msf.push(McFilter4 { group: g, dev, include: fmode == 1, srcs });
        Ok(())
    }

    fn set_ip4_options(&self, v: &[u8]) -> Result<(), i32> {
        if v.is_empty() {
            self.options.lock_irqsave().clear();
            self.has_options.store(false);
            return Ok(());
        }
        if v.len() > 40 { return Err(EINVAL); }
        let mut o = 0usize;
        while o < v.len()
            invariant
                0 <= o <= v@.len(),
                v@.len() <= 40,
            decreases v@.len() - o,
        {
            let kind = v[o];
            if kind == 0 {
                break;
            } else if kind == 1 {
                o += 1;
            } else {
                if o + 2 > v.len() { return Err(EINVAL); }
                let olen = v[o + 1] as usize;
                if olen < 2 || o + olen > v.len() { return Err(EINVAL); }
                if kind == 7 {
                    if olen < 7 { return Err(EINVAL); }
                    let ptr = v[o + 2] as usize;
                    if ptr < 4 || ptr % 4 != 0 { return Err(EINVAL); }
                }
                o += olen;
            }
        }
        let padded_len = (v.len() + 3) & !3;
        let mut padded = vfs::vops::vec_from_slice(v);
        vfs::vops::vec_resize(&mut padded, padded_len, 0);
        *self.options.lock_irqsave() = padded;
        self.has_options.store(true);
        Ok(())
    }

    pub fn set(&self, name: u32, v: &[u8], net: &super::ns::NetNs) -> Result<(), i32> {
        let max_memb = clamp_max_limit(net.sysctl.igmp_max_memberships.load());
        let max_msf = clamp_max_limit(net.sysctl.igmp_max_msf.load());

        match name {
            // IP_ADD_MEMBERSHIP (35), IP_DROP_MEMBERSHIP (36), MCAST_JOIN_GROUP (42), MCAST_LEAVE_GROUP (45)
            35 | 36 | 42 | 45 => {
                let (g, addr, idx) = if name == 35 || name == 36 {
                    if v.len() < 8 { return Err(EINVAL); }
                    let g = vfs::vops::u32_from_be([v[0], v[1], v[2], v[3]]);
                    let a = vfs::vops::u32_from_be([v[4], v[5], v[6], v[7]]);
                    let idx = if v.len() >= 12 { vfs::vops::u32_from_le([v[8], v[9], v[10], v[11]]) } else { 0 };
                    (g, a, idx)
                } else {
                    if v.len() < 8 + 128 { return Err(EINVAL); }
                    (parse_sa_v4(&v[8..136])?, 0, vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]))
                };
                if g >> 28 != 0xe { return Err(EINVAL); }
                let dev = find_dev4(net, addr, idx, g);
                if name == 35 || name == 42 {
                    let Some(d) = dev else { return Err(ENODEV); };
                    return self.join_group(net, g, d, max_memb);
                } else {
                    if idx == 0 && addr == 0 && dev.is_none() { return Err(ENODEV); }
                    return self.leave_group(net, g, idx, addr, dev);
                }
            }
            // IP_ADD/DROP_SOURCE_MEMBERSHIP (39, 40), IP_BLOCK/UNBLOCK_SOURCE (38, 37)
            // MCAST_BLOCK/UNBLOCK_SOURCE (43, 44), MCAST_JOIN/LEAVE_SOURCE_GROUP (46, 47)
            37 | 38 | 39 | 40 | 43 | 44 | 46 | 47 => {
                let (g, addr, idx, src) = if name <= 40 {
                    if v.len() < 12 { return Err(EINVAL); }
                    let g = vfs::vops::u32_from_be([v[0], v[1], v[2], v[3]]);
                    let a = vfs::vops::u32_from_be([v[4], v[5], v[6], v[7]]);
                    let s = vfs::vops::u32_from_be([v[8], v[9], v[10], v[11]]);
                    (g, a, 0u32, s)
                } else {
                    if v.len() < 8 + 128 + 128 { return Err(EINVAL); }
                    let idx = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
                    (parse_sa_v4(&v[8..136])?, 0, idx, parse_sa_v4(&v[136..264])?)
                };
                if g >> 28 != 0xe { return Err(EINVAL); }
                let Some(dev) = find_dev4(net, addr, idx, g) else { return Err(ENODEV); };
                return match name {
                    39 | 46 => self.msf4_add_src(net, g, dev, src, max_memb, max_msf),
                    40 | 47 => self.msf4_drop_src(net, g, dev, src),
                    38 | 43 => self.msf4_block_src(g, dev, src, max_msf),
                    37 | 44 => self.msf4_unblock_src(g, dev, src),
                    _ => Err(EINVAL),
                };
            }
            41 => return self.msf4_set_ip_msfilter(net, v, max_msf),
            48 => return self.msf4_set_mcast_msfilter(net, v, max_msf),
            32 => { // IP_MULTICAST_IF
                if v.len() >= 12 {
                    let addr = vfs::vops::u32_from_be([v[4], v[5], v[6], v[7]]);
                    let idx = vfs::vops::u32_from_le([v[8], v[9], v[10], v[11]]);
                    if idx != 0 {
                        if net.by_index(idx).is_none() { return Err(ENODEV); }
                        self.mc_if.store(idx);
                        self.mc_if_addr.store(addr);
                        return Ok(());
                    }
                    if addr == 0 {
                        self.mc_if.store(0);
                        self.mc_if_addr.store(0);
                        return Ok(());
                    }
                    let Some(didx) = find_dev4_by_addr(net, addr) else { return Err(EADDRNOTAVAIL); };
                    self.mc_if.store(didx);
                    self.mc_if_addr.store(addr);
                    return Ok(());
                } else if v.len() >= 4 {
                    let addr = vfs::vops::u32_from_be([v[0], v[1], v[2], v[3]]);
                    if addr == 0 {
                        self.mc_if.store(0);
                        self.mc_if_addr.store(0);
                        return Ok(());
                    }
                    let Some(didx) = find_dev4_by_addr(net, addr) else { return Err(EADDRNOTAVAIL); };
                    self.mc_if.store(didx);
                    self.mc_if_addr.store(addr);
                    return Ok(());
                }
                return Err(EINVAL);
            }
            4 => return self.set_ip4_options(v),
            50 => { // IP_UNICAST_IF (big-endian ifindex, 4 bytes)
                if v.len() < 4 { return Err(EINVAL); }
                let idx = vfs::vops::u32_from_be([v[0], v[1], v[2], v[3]]);
                if idx != 0 && net.by_index(idx).is_none() { return Err(EADDRNOTAVAIL); }
                self.unicast_if.store(idx);
                return Ok(());
            }
            51 => { // IP_LOCAL_PORT_RANGE (packed u32: lo | (hi << 16))
                if v.len() < 4 { return Err(EINVAL); }
                let raw = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
                let lo = (raw & 0xffff) as u16;
                let hi = (raw >> 16) as u16;
                if hi != 0 && lo > hi { return Err(EINVAL); }
                if lo != 0 && hi == 0 { return Err(EINVAL); }
                self.local_port_range.store(raw);
                return Ok(());
            }
            16 | 17 => { return Ok(()); } // IP_IPSEC_POLICY / IP_XFRM_POLICY
            _ => {}
        }
        let x = if v.len() >= 4 {
            vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]])
        } else if v.len() == 1 {
            v[0] as i32
        } else {
            return Err(EINVAL);
        };
        match name {
            1 => { self.tos.store(x as u32 & 0xff); Ok(()) }                  // IP_TOS
            2 => { if x == -1 { self.ttl.store(64); Ok(()) } else if x < 1 || x > 255 { Err(EINVAL) } else { self.ttl.store(x as u32); Ok(()) } } // IP_TTL
            3 => { self.hdrincl.store(x != 0); Ok(()) }                        // IP_HDRINCL
            6 => { self.recvopts.store(x != 0); Ok(()) }                       // IP_RECVOPTS
            7 => { self.retopts.store(x != 0); Ok(()) }                        // IP_RETOPTS
            8 => { self.pktinfo.store(x != 0); Ok(()) }                        // IP_PKTINFO
            10 => { self.mtu_discover.store(x as u32); Ok(()) }                // IP_MTU_DISCOVER
            11 => { self.recverr.store(x != 0); Ok(()) }                       // IP_RECVERR
            12 => { self.recvttl.store(x != 0); Ok(()) }                       // IP_RECVTTL
            13 => { self.recvtos.store(x != 0); Ok(()) }                       // IP_RECVTOS
            18 => { self.passsec.store(x != 0); Ok(()) }                       // IP_PASSSEC
            20 => { self.recvorigdstaddr.store(x != 0); Ok(()) }               // IP_RECVORIGDSTADDR
            23 => { self.checksum.store(x != 0); Ok(()) }                      // IP_CHECKSUM
            24 => { self.bind_no_port.store(x != 0); Ok(()) }                  // IP_BIND_ADDRESS_NO_PORT
            25 => { self.recvfragsize.store(x != 0); Ok(()) }                  // IP_RECVFRAGSIZE
            33 => { // IP_MULTICAST_TTL
                let ttl = if x == -1 { 1 } else if x >= 0 && x <= 255 { x as u32 } else { return Err(EINVAL); };
                self.mc_ttl.store(ttl);
                Ok(())
            }
            34 => { self.mc_loop.store(x != 0); Ok(()) }                       // IP_MULTICAST_LOOP
            15 | 19 | 21 | 22 | 49 => Ok(()),
            _ => Err(ENOPROTOOPT),
        }
    }

    pub fn get_with_mtu(&self, name: u32, mtu: u32) -> Result<Vec<u8>, i32> {
        if name == 4 {
            return Ok(vfs::vops::vec_from_slice(&*self.options.lock_irqsave()));
        }
        if name == 32 {
            return Ok(vfs::vops::vec_from_slice(&vfs::vops::u32_to_be(self.mc_if_addr.load())));
        }
        if name == 50 {
            return Ok(vfs::vops::vec_from_slice(&vfs::vops::u32_to_be(self.unicast_if.load())));
        }
        if name == 51 {
            return Ok(vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(self.local_port_range.load())));
        }
        let v = match name {
            1 => self.tos.load() as i32,
            2 => self.ttl.load() as i32,
            3 => if self.hdrincl.load() { 1 } else { 0 },
            6 => if self.recvopts.load() { 1 } else { 0 },
            7 => if self.retopts.load() { 1 } else { 0 },
            8 => if self.pktinfo.load() { 1 } else { 0 },
            10 => self.mtu_discover.load() as i32,
            11 => if self.recverr.load() { 1 } else { 0 },
            12 => if self.recvttl.load() { 1 } else { 0 },
            13 => if self.recvtos.load() { 1 } else { 0 },
            14 => { if mtu == 0 { return Err(ENOTCONN); } mtu as i32 } // IP_MTU
            18 => if self.passsec.load() { 1 } else { 0 },
            20 => if self.recvorigdstaddr.load() { 1 } else { 0 },
            23 => if self.checksum.load() { 1 } else { 0 },
            24 => if self.bind_no_port.load() { 1 } else { 0 },
            25 => if self.recvfragsize.load() { 1 } else { 0 },
            33 => self.mc_ttl.load() as i32,
            34 => if self.mc_loop.load() { 1 } else { 0 },
            _ => return Err(ENOPROTOOPT),
        };
        Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(v)))
    }
}

/// The IPv6-level options (struct ipv6_pinfo) of an AF_INET6 socket.
pub struct Ipv6Opts {
    pub v6only: AtomicBoolCell,
    pub hops: AtomicI32Cell,     // IPV6_UNICAST_HOPS, -1: the route's (64)
    pub mc_if: AtomicU32Cell,
    pub mc_hops: AtomicI32Cell,
    pub mc_loop: AtomicBoolCell,
    pub mtu: AtomicU32Cell,      // IPV6_MTU (frag_size), 0: the route's
    pub mtu_discover: AtomicI32Cell,
    pub tclass: AtomicI32Cell,
    pub hdrincl: AtomicBoolCell,
    pub flowinfo_send: AtomicBoolCell,
    pub flags: [AtomicU64Cell; 2], // boolean receive options, 1 bit per option number (0..127)
    /// Fast lock-free presence flags mirroring `IpOpts::has_options`.
    pub has_rthdr: AtomicBoolCell,
    pub has_sticky_pktinfo: AtomicBoolCell,
    /// Sticky extension headers (struct ipv6_txoptions): routing, hop-by-hop, destination.
    pub rthdr: SpinLock<Option<Vec<u8>>>,
    pub hopopts: SpinLock<Option<Vec<u8>>>,
    pub dstopts: SpinLock<Option<Vec<u8>>>,
    pub sticky_pktinfo: SpinLock<Option<(u128, u32)>>,
    pub groups: SpinLock<Vec<(u128, u32)>>,
    pub msf6: SpinLock<Vec<McFilter6>>,
    pub held_flowlabels: SpinLock<Vec<u32>>,
}

fn find_dev6(net: &super::ns::NetNs, idx: u32, group: u128) -> Option<u32> {
    if idx != 0 {
        return match net.by_index(idx) { Some(i) => Some(i.index), None => None };
    }
    if let Some(r) = net.lookup6(group, 0) {
        return Some(r.0.index);
    }
    if let Some(idx_u) = find_up_nonlo_index(net) {
        return Some(idx_u);
    }
    Some(net.loopback().index)
}

fn get_int_le(v: &[u8]) -> Result<i32, i32> {
    if v.len() < 4 {
        Err(EINVAL)
    } else {
        Ok(vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]))
    }
}

impl Ipv6Opts {
    pub fn new() -> Ipv6Opts {
        Ipv6Opts {
            v6only: AtomicBoolCell::new(false),
            hops: AtomicI32Cell::new(-1),
            mc_if: AtomicU32Cell::new(0),
            mc_hops: AtomicI32Cell::new(1),
            mc_loop: AtomicBoolCell::new(true),
            mtu: AtomicU32Cell::new(0),
            mtu_discover: AtomicI32Cell::new(0),
            tclass: AtomicI32Cell::new(0),
            hdrincl: AtomicBoolCell::new(false),
            flowinfo_send: AtomicBoolCell::new(false),
            flags: [AtomicU64Cell::new(0), AtomicU64Cell::new(0)],
            has_rthdr: AtomicBoolCell::new(false),
            has_sticky_pktinfo: AtomicBoolCell::new(false),
            rthdr: SpinLock::new(&OPT6_CLASS, None),
            hopopts: SpinLock::new(&OPT6_CLASS, None),
            dstopts: SpinLock::new(&OPT6_CLASS, None),
            sticky_pktinfo: SpinLock::new(&OPT6_CLASS, None),
            groups: SpinLock::new(&OPT6_CLASS, Vec::new()),
            msf6: SpinLock::new(&MSF6_CLASS, Vec::new()),
            held_flowlabels: SpinLock::new(&OPT6_CLASS, Vec::new()),
        }
    }

    pub fn has_flag(&self, bit: u32) -> bool {
        if let Some((w, mask)) = flag_slot(bit) {
            (self.flags[w].load() & mask) != 0
        } else {
            false
        }
    }

    pub fn set_flag(&self, bit: u32, on: bool) {
        if let Some((w, mask)) = flag_slot(bit) {
            if on { self.flags[w].fetch_or(mask); }
            else { self.flags[w].fetch_and(!mask); }
        }
    }

    pub fn cleanup(&self, net: &super::ns::NetNs) {
        let gs = vfs::vops::mem_replace(&mut *self.groups.lock_irqsave(), Vec::new());
        self.msf6.lock_irqsave().clear();
        let mut gi: usize = 0;
        while gi < gs.len()
            decreases gs@.len() - gi,
        {
            let (g, dev) = gs[gi];
            if let Some(i) = net.by_index(dev) { i.leave_mc6(g); }
            gi += 1;
        }
        let held = vfs::vops::mem_replace(&mut *self.held_flowlabels.lock_irqsave(), Vec::new());
        if !held.is_empty() {
            let now = crate::time::now_ns();
            let mut fls = net.flowlabels.lock_irqsave();
            let old = vfs::vops::mem_replace(&mut *fls, Vec::new());
            let mut k: usize = 0;
            while k < old.len()
                decreases old@.len() - k,
            {
                let mut e = old[k];
                let mut hi: usize = 0;
                while hi < held.len()
                    decreases held@.len() - hi,
                {
                    if e.label == held[hi] {
                        e.refcnt = e.refcnt.saturating_sub(1);
                    }
                    hi += 1;
                }
                if e.refcnt > 0 || e.linger_until_ns > now {
                    fls.push(e);
                }
                k += 1;
            }
        }
    }

    pub fn allows_src(&self, group: u128, dev: u32, src: u128) -> bool {
        {
            let gs = self.groups.lock_irqsave();
            let gs_ref = gs.borrow();
            let mut found = false;
            let mut i: usize = 0;
            while i < gs_ref.len()
                invariant
                    0 <= i <= gs_ref@.len(),
                decreases gs_ref@.len() - i,
            {
                let (g, d) = gs_ref[i];
                if g == group && (d == 0 || d == dev) { found = true; break; }
                i += 1;
            }
            if !found { return false; }
        }
        let msf = self.msf6.lock_irqsave();
        let msf_ref = msf.borrow();
        let mut i: usize = 0;
        while i < msf_ref.len()
            invariant
                0 <= i <= msf_ref@.len(),
            decreases msf_ref@.len() - i,
        {
            let f = &msf_ref[i];
            if f.group == group && (f.dev == 0 || f.dev == dev) {
                let has = vec_contains_u128(&f.srcs, src);
                return if f.include { has } else { !has };
            }
            i += 1;
        }
        true
    }

    pub fn hop_limit(&self) -> u8 {
        let h = self.hops.load();
        if h < 0 { 64 } else { h as u8 }
    }

    fn join6(&self, net: &super::ns::NetNs, g: u128, dev: u32, max_memb: usize) -> Result<(), i32> {
        {
            let mut gs = self.groups.lock_irqsave();
            can_join_mcast6(&gs, g, dev, max_memb)?;
            gs.push((g, dev));
        }
        if let Some(i) = net.by_index(dev) { i.join_mc6(g); }
        super::ipv6::send_mld_report(net, dev, g, true);
        Ok(())
    }

    fn leave6(&self, net: &super::ns::NetNs, g: u128, idx: u32) -> Result<(), i32> {
        let rdev_opt = {
            let mut gs = self.groups.lock_irqsave();
            let old = vfs::vops::mem_replace(&mut *gs, Vec::new());
            let mut removed: Option<u32> = None;
            let mut i: usize = 0;
            while i < old.len()
                decreases old@.len() - i,
            {
                let x = old[i];
                if removed.is_none() && x.0 == g && (idx == 0 || x.1 == idx) {
                    removed = Some(x.1);
                } else {
                    gs.push(x);
                }
                i += 1;
            }
            removed
        };
        let Some(rdev) = rdev_opt else { return Err(EADDRNOTAVAIL); };
        retain_msf6_ne(&mut *self.msf6.lock_irqsave(), g, rdev);
        if let Some(i) = net.by_index(rdev) { i.leave_mc6(g); }
        super::ipv6::send_mld_report(net, rdev, g, false);
        Ok(())
    }

    /// do_ipv6_setsockopt(). `bound`: the socket has a local port (V6ONLY
    fn msf6_add_src(&self, net: &super::ns::NetNs, g: u128, dev: u32, src: u128, max_memb: usize, max_msf: usize) -> Result<(), i32> {
        let already = vec_contains_pair6(&*self.groups.lock_irqsave(), g, dev);
        if !already {
            self.join6(net, g, dev, max_memb)?;
            let mut srcs = Vec::new();
            srcs.push(src);
            self.msf6.lock_irqsave().push(McFilter6 { group: g, dev, include: true, srcs });
            return Ok(());
        }
        let mut msf = self.msf6.lock_irqsave();
        let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let mut res: Result<(), i32> = Err(EINVAL);
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(mut f) = rev.pop() {
                if res.is_err() && f.group == g && f.dev == dev {
                    if !f.include {
                        res = Err(EINVAL);
                    } else if vec_contains_u128(&f.srcs, src) {
                        res = Err(EADDRNOTAVAIL);
                    } else if f.srcs.len() >= max_msf {
                        res = Err(ENOBUFS);
                    } else {
                        f.srcs.push(src);
                        res = Ok(());
                    }
                }
                msf.push(f);
            }
        }
        res
    }

    fn msf6_drop_src(&self, net: &super::ns::NetNs, g: u128, dev: u32, src: u128) -> Result<(), i32> {
        let mut empty_drop = false;
        let mut res: Result<(), i32> = Err(EADDRNOTAVAIL);
        {
            let mut msf = self.msf6.lock_irqsave();
            let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
            let mut rev = Vec::new();
            while !old.is_empty()
                decreases old@.len(),
            {
                if let Some(x) = old.pop() { rev.push(x); }
            }
            let mut handled = false;
            while !rev.is_empty()
                decreases rev@.len(),
            {
                if let Some(mut f) = rev.pop() {
                    let mut keep = true;
                    if !handled && f.group == g && f.dev == dev {
                        handled = true;
                        if !f.include {
                            res = Err(EINVAL);
                        } else if !vec_remove_u128_once(&mut f.srcs, src) {
                            res = Err(EADDRNOTAVAIL);
                        } else {
                            res = Ok(());
                            if f.srcs.is_empty() {
                                keep = false;
                                empty_drop = true;
                            }
                        }
                    }
                    if keep { msf.push(f); }
                }
            }
        }
        res?;
        if empty_drop {
            let _ = self.leave6(net, g, dev);
        }
        Ok(())
    }

    fn msf6_block_src(&self, g: u128, dev: u32, src: u128, max_msf: usize) -> Result<(), i32> {
        if !vec_contains_pair6(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let mut msf = self.msf6.lock_irqsave();
        let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let mut found = false;
        let mut res: Result<(), i32> = Ok(());
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(mut f) = rev.pop() {
                if !found && f.group == g && f.dev == dev {
                    found = true;
                    if f.include {
                        res = Err(EINVAL);
                    } else if vec_contains_u128(&f.srcs, src) {
                        res = Err(EADDRNOTAVAIL);
                    } else if f.srcs.len() >= max_msf {
                        res = Err(ENOBUFS);
                    } else {
                        f.srcs.push(src);
                    }
                }
                msf.push(f);
            }
        }
        res?;
        if !found {
            if max_msf == 0 { return Err(ENOBUFS); }
            let mut srcs = Vec::new();
            srcs.push(src);
            msf.push(McFilter6 { group: g, dev, include: false, srcs });
        }
        Ok(())
    }

    fn msf6_unblock_src(&self, g: u128, dev: u32, src: u128) -> Result<(), i32> {
        if !vec_contains_pair6(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let mut msf = self.msf6.lock_irqsave();
        let mut old = vfs::vops::mem_replace(&mut *msf, Vec::new());
        let mut rev = Vec::new();
        while !old.is_empty()
            decreases old@.len(),
        {
            if let Some(x) = old.pop() { rev.push(x); }
        }
        let mut res: Result<(), i32> = Err(EADDRNOTAVAIL);
        let mut handled = false;
        while !rev.is_empty()
            decreases rev@.len(),
        {
            if let Some(mut f) = rev.pop() {
                if !handled && f.group == g && f.dev == dev {
                    handled = true;
                    if f.include {
                        res = Err(EINVAL);
                    } else if !vec_remove_u128_once(&mut f.srcs, src) {
                        res = Err(EADDRNOTAVAIL);
                    } else {
                        res = Ok(());
                    }
                }
                msf.push(f);
            }
        }
        res
    }

    fn msf6_set_mcast_msfilter(&self, net: &super::ns::NetNs, v: &[u8], max_msf: usize) -> Result<(), i32> {
        if v.len() < 144 { return Err(EINVAL); }
        let idx = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
        let g = parse_sa_v6(&v[8..136])?;
        let fmode = vfs::vops::u32_from_le([v[136], v[137], v[138], v[139]]);
        let numsrc = vfs::vops::u32_from_le([v[140], v[141], v[142], v[143]]) as usize;
        validate_msfilter_bounds(v.len(), 144, 128, fmode, numsrc, max_msf)?;
        let Some(dev) = find_dev6(net, idx, g) else { return Err(ENODEV); };
        if !vec_contains_pair6(&*self.groups.lock_irqsave(), g, dev) { return Err(EINVAL); }
        let _vlen = v.len();
        let mut srcs = Vec::new();
        let mut k: usize = 0;
        let mut off: usize = 144;
        while k < numsrc
            invariant
                0 <= k <= numsrc,
                off == 144 + k * 128,
                _vlen == v@.len(),
                144 + numsrc * 128 <= _vlen,
            decreases numsrc - k,
        {
            proof {
                assert(off + 128 <= _vlen && off + 128 <= usize::MAX) by (nonlinear_arith)
                    requires k < numsrc, off == 144 + k * 128, 144 + numsrc * 128 <= _vlen;
            }
            let end = off + 128;
            srcs.push(parse_sa_v6(&v[off..end])?);
            off += 128;
            k += 1;
        }
        let mut msf = self.msf6.lock_irqsave();
        retain_msf6_ne(&mut msf, g, dev);
        msf.push(McFilter6 { group: g, dev, include: fmode == 1, srcs });
        Ok(())
    }

    fn fl6_gc_expired(fls: &mut Vec<super::iface::FlowLabelEntry>, now: u64) {
        let old = vfs::vops::mem_replace(fls, Vec::new());
        let mut i: usize = 0;
        while i < old.len()
            invariant 0 <= i <= old@.len(),
            decreases old@.len() - i,
        {
            let e = old[i];
            if e.refcnt > 0 || (e.linger_until_ns > now && e.expires_ns > now) {
                fls.push(e);
            }
            i += 1;
        }
    }

    fn fl6_pick_unused(fls: &Vec<super::iface::FlowLabelEntry>, max_lbl: u32) -> Result<u32, i32>
        requires max_lbl <= 0xf_ffffu32,
    {
        let mut cand: u32 = 1;
        while cand <= max_lbl
            invariant
                1 <= cand <= max_lbl + 1,
                max_lbl <= 0xf_ffffu32,
            decreases max_lbl + 1 - cand,
        {
            let mut used = false;
            let mut fi: usize = 0;
            while fi < fls.len()
                invariant 0 <= fi <= fls@.len(),
                decreases fls@.len() - fi,
            {
                if fls[fi].label == cand { used = true; break; }
                fi += 1;
            }
            if !used { return Ok(cand); }
            cand += 1;
        }
        Err(EAGAIN)
    }

    fn fl6_get(&self, net: &super::ns::NetNs, fls: &mut Vec<super::iface::FlowLabelEntry>, dst: u128, lbl_in: u32, share: u8, flags: u16, exp_s: u16, ling_s: u16, now: u64, uid: u32, gid: u32) -> Result<u32, i32> {
        let mut lbl = lbl_in;
        if lbl == 0 {
            if flags & 1 == 0 { return Err(EINVAL); }
            let max_lbl = if net.sysctl.flowlabel_state_ranges.load() != 0 { 0x7_ffffu32 } else { 0xf_ffffu32 };
            lbl = Self::fl6_pick_unused(fls, max_lbl)?;
        }
        let exp_ns = now.saturating_add((if exp_s == 0 { 60 } else { exp_s as u64 }) * 1_000_000_000);
        let ling_cap = if ling_s < 60 { ling_s } else { 60 };
        let ling_ns = now.saturating_add((if ling_s == 0 { 6 } else { ling_cap as u64 }) * 1_000_000_000);
        let old = vfs::vops::mem_replace(fls, Vec::new());
        let mut found = false;
        let mut res: Result<(), i32> = Ok(());
        let mut fi: usize = 0;
        while fi < old.len()
            invariant 0 <= fi <= old@.len(),
            decreases old@.len() - fi,
        {
            let mut ex = old[fi];
            if !found && ex.label == lbl && (ex.dst == 0 || dst == 0 || ex.dst == dst) {
                found = true;
                if (ex.refcnt > 0 && (ex.share == 1 || share == 1))
                    || (ex.share == 2 && ex.uid != uid)
                    || (ex.refcnt == 0 && ex.uid != uid)
                {
                    res = Err(EACCES);
                } else if flags & 2 != 0 && ex.refcnt > 0 {
                    res = Err(EEXIST);
                } else {
                    ex.refcnt = ex.refcnt.saturating_add(1);
                    ex.expires_ns = exp_ns;
                    ex.linger_until_ns = ling_ns;
                }
            }
            fls.push(ex);
            fi += 1;
        }
        res?;
        if !found {
            if flags & 1 == 0 { return Err(ENOENT); }
            fls.push(super::iface::FlowLabelEntry {
                label: lbl, dst, share, uid, gid, refcnt: 1,
                linger_until_ns: ling_ns, expires_ns: exp_ns,
            });
        }
        Ok(lbl)
    }

    fn fl6_put(fls: &mut Vec<super::iface::FlowLabelEntry>, lbl: u32, now: u64, uid: u32) -> Result<(), i32> {
        let old = vfs::vops::mem_replace(fls, Vec::new());
        let mut found = false;
        let mut fi: usize = 0;
        while fi < old.len()
            invariant 0 <= fi <= old@.len(),
            decreases old@.len() - fi,
        {
            let mut ex = old[fi];
            if !found && ex.label == lbl && ex.uid == uid {
                found = true;
                ex.refcnt = ex.refcnt.saturating_sub(1);
            }
            if ex.refcnt > 0 || ex.linger_until_ns > now {
                fls.push(ex);
            }
            fi += 1;
        }
        if !found { Err(ENOENT) } else { Ok(()) }
    }

    fn fl6_renew(fls: &mut Vec<super::iface::FlowLabelEntry>, lbl: u32, exp_s: u16, now: u64, uid: u32) -> Result<(), i32> {
        let exp_ns = now.saturating_add((if exp_s == 0 { 60 } else { exp_s as u64 }) * 1_000_000_000);
        let old = vfs::vops::mem_replace(fls, Vec::new());
        let mut found = false;
        let mut fi: usize = 0;
        while fi < old.len()
            invariant 0 <= fi <= old@.len(),
            decreases old@.len() - fi,
        {
            let mut ex = old[fi];
            if !found && ex.label == lbl && ex.uid == uid {
                found = true;
                ex.expires_ns = exp_ns;
            }
            fls.push(ex);
            fi += 1;
        }
        if !found { Err(ENOENT) } else { Ok(()) }
    }

    /// may not change then). IPV6_ADDRFORM is the socket's own business.
    pub fn set(&self, name: u32, v: &[u8], bound: bool, net: &super::ns::NetNs) -> Result<(), i32> {
        let max_memb = clamp_max_limit(net.sysctl.igmp_max_memberships.load());
        let max_msf = clamp_max_limit(net.sysctl.mld_max_msf.load());

        if name == 50 { // sticky IPV6_PKTINFO
            if v.len() < 20 { return Err(EINVAL); }
            let ip = vfs::vops::u128_from_be([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15]]);
            let idx = vfs::vops::u32_from_le([v[16], v[17], v[18], v[19]]);
            let present = !(ip == 0 && idx == 0);
            *self.sticky_pktinfo.lock_irqsave() = if present { Some((ip, idx)) } else { None };
            self.has_sticky_pktinfo.store(present);
            return Ok(());
        }
        if name == 43 || name == 44 || name == 46 || name == 47 {
            if v.len() < 8 + 128 + 128 { return Err(EINVAL); }
            let idx = vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]);
            let g = parse_sa_v6(&v[8..136])?;
            let src = parse_sa_v6(&v[136..264])?;
            if g >> 120 != 0xff { return Err(EINVAL); }
            let Some(dev) = find_dev6(net, idx, g) else { return Err(ENODEV); };
            return match name {
                46 => self.msf6_add_src(net, g, dev, src, max_memb, max_msf),
                47 => self.msf6_drop_src(net, g, dev, src),
                43 => self.msf6_block_src(g, dev, src, max_msf),
                44 => self.msf6_unblock_src(g, dev, src),
                _ => Err(EINVAL),
            };
        }
        if name == 48 { // MCAST_MSFILTER
            return self.msf6_set_mcast_msfilter(net, v, max_msf);
        }

        if name == 34 || name == 35 { // IPV6_IPSEC_POLICY / IPV6_XFRM_POLICY
            return Ok(());
        }

        let val = if v.len() >= 4 { vfs::vops::i32_from_le([v[0], v[1], v[2], v[3]]) } else { 0 };
        match name {
            26 => { get_int_le(v)?; if bound { return Err(EINVAL); } self.v6only.store(val != 0); Ok(()) } // IPV6_V6ONLY
            16 => { get_int_le(v)?; if val < -1 || val > 255 { return Err(EINVAL); } self.hops.store(val); Ok(()) } // UNICAST_HOPS
            17 => { // IPV6_MULTICAST_IF
                get_int_le(v)?;
                if val < 0 { return Err(EINVAL); }
                if val > 0 && net.by_index(val as u32).is_none() { return Err(ENODEV); }
                self.mc_if.store(val as u32);
                Ok(())
            }
            18 => { get_int_le(v)?; if val < -1 || val > 255 { return Err(EINVAL); } self.mc_hops.store(if val == -1 { 1 } else { val }); Ok(()) }
            19 => { get_int_le(v)?; if val != 0 && val != 1 { return Err(EINVAL); } self.mc_loop.store(val != 0); Ok(()) }
            24 => { get_int_le(v)?; if val != 0 && val < 1280 { return Err(EINVAL); } self.mtu.store(val as u32); Ok(()) } // IPV6_MTU
            23 => { get_int_le(v)?; if val < 0 || val > 5 { return Err(EINVAL); } self.mtu_discover.store(val); Ok(()) }
            67 => { get_int_le(v)?; if val < -1 || val > 0xff { return Err(EINVAL); } self.tclass.store(if val == -1 { 0 } else { val }); Ok(()) }
            36 => { get_int_le(v)?; self.hdrincl.store(val != 0); Ok(()) } // IPV6_HDRINCL
            33 => { get_int_le(v)?; self.flowinfo_send.store(val != 0); Ok(()) } // IPV6_FLOWINFO_SEND
            32 => { // IPV6_FLOWLABEL_MGR
                let (dst, mut lbl, act, share, flags, exp_s, ling_s) = super::ipv6::parse_flowlabel_mgr(v)?;
                let now = crate::time::now_ns();
                let (uid, gid, _) = super::cred();
                let mut fls = net.flowlabels.lock_irqsave();
                Self::fl6_gc_expired(fls.borrow_mut(), now);
                if net.sysctl.flowlabel_state_ranges.load() != 0 && lbl >= 0x8_0000 {
                    return Err(ERANGE);
                }
                match act {
                    0 => { // FL_A_GET
                        lbl = self.fl6_get(net, fls.borrow_mut(), dst, lbl, share, flags, exp_s, ling_s, now, uid, gid)?;
                        vfs::vops::drop_val(fls);
                        let mut held = self.held_flowlabels.lock_irqsave();
                        if !vec_contains_u32(&held, lbl) { held.push(lbl); }
                        Ok(())
                    }
                    1 => { // FL_A_PUT
                        Self::fl6_put(fls.borrow_mut(), lbl, now, uid)?;
                        vec_remove_u32_all(&mut *self.held_flowlabels.lock_irqsave(), lbl);
                        Ok(())
                    }
                    2 => Self::fl6_renew(fls.borrow_mut(), lbl, exp_s, now, uid),
                    _ => Err(EINVAL),
                }
            }
            // boolean receive & RFC2292/3542 options
            2 | 3 | 4 | 5 | 8 | 11 | 25 | 49 | 51 | 53 | 56 | 58 | 60 | 62 | 66 | 70 | 74 | 77 | 29 => {
                get_int_le(v)?;
                self.set_flag(name, val != 0);
                Ok(())
            }
            // sticky extension headers: a whole number of 8-byte units, and a routing
            // header must be one the stack knows (only segment routing, type 4, here)
            54 | 55 | 57 | 59 => {
                if name != 57 && !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_RAW) { return Err(EPERM); }
                let slot = match name { 54 => &self.hopopts, 57 => &self.rthdr, _ => &self.dstopts };
                if v.is_empty() {
                    *slot.lock_irqsave() = None;
                    if name == 57 { self.has_rthdr.store(false); }
                    return Ok(());
                }
                if v.len() < 2 || v.len() & 7 != 0 || v.len() > 8 * 255 || (v[1] as usize + 1) * 8 > v.len() { return Err(EINVAL); }
                if name == 57 && !seg6_valid(v, v.len()) { return Err(EINVAL); }
                *slot.lock_irqsave() = Some(vfs::vops::vec_from_slice(v));
                if name == 57 { self.has_rthdr.store(true); }
                Ok(())
            }
            20 | 21 | 42 | 45 => {
                let (g, idx) = if name == 20 || name == 21 {
                    if v.len() < 20 { return Err(EINVAL); }
                    let g = vfs::vops::u128_from_be([v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7], v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15]]);
                    let i = vfs::vops::u32_from_le([v[16], v[17], v[18], v[19]]);
                    (g, i)
                } else {
                    if v.len() < 8 + 24 { return Err(EINVAL); }
                    (parse_sa_v6(&v[8..])?, vfs::vops::u32_from_le([v[0], v[1], v[2], v[3]]))
                };
                if g >> 120 != 0xff { return Err(EINVAL); }
                if name == 20 || name == 42 {
                    let Some(dev) = find_dev6(net, idx, g) else { return Err(ENODEV); };
                    self.join6(net, g, dev, max_memb)
                } else {
                    self.leave6(net, g, idx)
                }
            }
            22 | 30 | 72 | 73 | 75 | 76 | 78 => { get_int_le(v)?; Ok(()) }
            _ => Err(ENOPROTOOPT),
        }
    }

    /// do_ipv6_getsockopt(). `mtu`: the route's, 0 if not connected.
    pub fn get(&self, name: u32, mtu: u32) -> Result<Vec<u8>, i32> {
        if name == 50 {
            let mut b = [0u8; 20];
            if let Some((ip, idx)) = *self.sticky_pktinfo.lock_irqsave() {
                vfs::vops::slice_copy(&mut b[..16], &vfs::vops::u128_to_be(ip));
                vfs::vops::slice_copy(&mut b[16..20], &vfs::vops::u32_to_le(idx));
            }
            return Ok(vfs::vops::vec_from_slice(&b));
        }
        let v: i32 = match name {
            26 => if self.v6only.load() { 1 } else { 0 },
            16 => self.hop_limit() as i32,
            17 => self.mc_if.load() as i32,
            18 => self.mc_hops.load(),
            19 => if self.mc_loop.load() { 1 } else { 0 },
            23 => self.mtu_discover.load(),
            24 => { if mtu == 0 { return Err(ENOTCONN); } mtu as i32 }
            67 => self.tclass.load(),
            36 => if self.hdrincl.load() { 1 } else { 0 },
            33 => if self.flowinfo_send.load() { 1 } else { 0 },
            2 | 3 | 4 | 5 | 8 | 11 | 25 | 49 | 51 | 53 | 56 | 58 | 60 | 62 | 66 | 70 | 74 | 77 | 29 => if self.has_flag(name) { 1 } else { 0 },
            54 | 55 | 57 | 59 => {
                let slot = match name { 54 => &self.hopopts, 57 => &self.rthdr, _ => &self.dstopts };
                return Ok(match &*slot.lock_irqsave() {
                    Some(v) => vfs::vops::vec_from_slice(v),
                    None => Vec::new(),
                });
            }
            _ => return Err(ENOPROTOOPT),
        };
        Ok(vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(v)))
    }
}

/// A free port in `in_use`'s eyes, honoring ip_local_port_range, optional
/// IP_LOCAL_PORT_RANGE, and ip_local_reserved_ports.
pub fn pick_port_ns<F: Fn(u16) -> bool>(net: &super::ns::NetNs, sock_range: u32, in_use: F) -> Option<u16>
    requires
        forall|p: u16| #[trigger] in_use.requires((p,)),
{
    let (mut lo, mut hi) = *net.sysctl.ip_local_port_range.lock_irqsave();
    let slo = (sock_range & 0xffff) as u16;
    let shi = (sock_range >> 16) as u16;
    if slo != 0 || shi != 0 {
        let s_lo = if slo == 0 { lo } else { slo };
        let s_hi = if shi == 0 { hi } else { shi };
        if s_lo <= s_hi {
            let ilo = if lo > s_lo { lo } else { s_lo };
            let ihi = if hi < s_hi { hi } else { s_hi };
            if ilo <= ihi { lo = ilo; hi = ihi; } else { lo = s_lo; hi = s_hi; }
        }
    }
    if lo == 0 || lo > hi { lo = EPHEMERAL.0; hi = EPHEMERAL.1; }
    let reserved = if net.sysctl.ip_local_reserved_ports_nonempty.load() {
        net.sysctl.ip_local_reserved_ports.lock_irqsave().clone()
    } else {
        Vec::new()
    };
    let span = (hi - lo + 1) as u32;
    let base = NEXT_PORT.fetch_add(1);
    let mut off: u32 = 0;
    while off < span
        invariant
            0 <= off <= span,
            1 <= span <= 65535,
            (lo as u32) + (span - 1) == (hi as u32),
            hi <= u16::MAX,
            forall|p: u16| #[trigger] in_use.requires((p,)),
        decreases span - off,
    {
        let delta = ((base.wrapping_add(off)) % span) as u16;
        proof {
            assert((delta as u32) < span);
        }
        let p = lo + delta;
        if !iface::port_in_ranges(p, &reserved) && !in_use(p) { return Some(p); }
        off += 1;
    }
    None
}

/// bind()'s address check: any, or one of this namespace's (or, for IPv4,
/// a broadcast address).
pub fn check_local(net: &super::ns::NetNs, a: Addr) -> Result<(), i32> {
    if is_any(a) { return Ok(()); }
    let ok = if is_v4(a) { net.is_local(v4_of(a)) || net.is_broadcast(v4_of(a)) || is_multicast(a) } else { net.is_local6(a) || is_multicast(a) };
    if ok { Ok(()) } else { Err(EADDRNOTAVAIL) }
}

/// The privileged-port rule: CAP_NET_BIND_SERVICE below ip_unprivileged_port_start,
/// over the namespace's owner.
pub fn check_port(net: &super::ns::NetNs, port: u16) -> Result<(), i32> {
    let start = clamp_i32(net.sysctl.ip_unprivileged_port_start.load(), 0, 65536) as u32;
    if port != 0 && (port as u32) < start && !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_BIND_SERVICE) { Err(EACCES) } else { Ok(()) }
}

} // verus!
