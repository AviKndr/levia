// SPDX-License-Identifier: Apache-2.0
//! M7: sockets. The file side of a socket (net/socket.c): a `Socket` behind
//! a file descriptor, the socket syscalls, and SOL_SOCKET options. The
//! families live beside it: unix (AF_UNIX), netlink (NETLINK_ROUTE), inet
//! and inet6 (ARP, IPv4, IPv6, ICMP, UDP, TCP), and packet (AF_PACKET),
//! over the interfaces of each network namespace (iface).
extern crate alloc;
pub mod unix;
pub mod iface;
pub mod inet;
pub mod ip;
pub mod ipv6;
pub mod netlink;
pub mod packet;
pub mod raw;
/// struct net and its constructors.
pub mod ns { pub use super::iface::{init_net, NetNs}; }
pub mod tcp;
pub mod udp;
pub mod vsock;
pub mod xfrm;
pub mod xtables;

use crate::process::{self, Fd, File, Kind};
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell};
use sync::shared::Shared;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::sock::*;
use image_net::sock::{ENXIO, ETIMEDOUT};

verus! {

pub type R = Result<i64, i32>;

pub(super) fn min_usize(a: usize, b: usize) -> (r: usize)
    ensures r == if a < b { a } else { b },
{
    if a < b { a } else { b }
}

pub(super) fn max_usize(a: usize, b: usize) -> (r: usize)
    ensures r == if a > b { a } else { b },
{
    if a > b { a } else { b }
}

pub(super) fn min_u32(a: u32, b: u32) -> (r: u32)
    ensures r == if a < b { a } else { b },
{
    if a < b { a } else { b }
}

pub(super) fn max_u32(a: u32, b: u32) -> (r: u32)
    ensures r == if a > b { a } else { b },
{
    if a > b { a } else { b }
}

pub(super) fn min_u64(a: u64, b: u64) -> (r: u64)
    ensures r == if a < b { a } else { b },
{
    if a < b { a } else { b }
}

pub(super) fn max_u64(a: u64, b: u64) -> (r: u64)
    ensures r == if a > b { a } else { b },
{
    if a > b { a } else { b }
}

pub(super) fn max_i32(a: i32, b: i32) -> (r: i32)
    ensures r == if a > b { a } else { b },
{
    if a > b { a } else { b }
}

pub(super) fn clamp_i32(x: i32, lo: i32, hi: i32) -> (r: i32)
    requires lo <= hi,
    ensures lo <= r <= hi,
{
    if x < lo { lo } else if x > hi { hi } else { x }
}

pub(super) fn swap_bytes_u32(x: u32) -> u32 {
    ((x & 0x0000_00ff) << 24)
        | ((x & 0x0000_ff00) << 8)
        | ((x & 0x00ff_0000) >> 8)
        | ((x & 0xff00_0000) >> 24)
}

pub(super) fn count_ones_u32(mut x: u32) -> u32 {
    let mut cnt: u32 = 0;
    let mut k: u32 = 0;
    while k < 32
        invariant 0 <= k <= 32, cnt <= k,
        decreases 32 - k,
    {
        if (x & 1) != 0 {
            cnt += 1;
        }
        x >>= 1;
        k += 1;
    }
    cnt
}

pub(super) fn cstr_prefix(b: &[u8]) -> (out: &[u8])
    ensures out@.len() <= b@.len(),
{
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == 0 {
            return &b[..i];
        }
        i += 1;
    }
    b
}

pub(super) fn lossy_utf8(b: &[u8]) -> String {
    if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) {
        return s;
    }
    let mut out = String::new();
    let mut i: usize = 0;
    while i < b.len()
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < 0x80 {
            out.push(c as char);
        } else {
            out.push('\u{FFFD}');
        }
        i += 1;
    }
    out
}

pub(super) fn push_str_right(out: &mut String, s: &str, width: usize) {
    let len = s.as_bytes().len();
    let mut k = len;
    while k < width
        decreases width - k,
    {
        out.push(' ');
        k += 1;
    }
    out.push_str(s);
}

pub(super) fn push_str_left(out: &mut String, s: &str, width: usize) {
    let len = s.as_bytes().len();
    out.push_str(s);
    let mut k = len;
    while k < width
        decreases width - k,
    {
        out.push(' ');
        k += 1;
    }
}

pub(super) fn push_u64_right(out: &mut String, v: u64, width: usize) {
    let mut tmp = String::new();
    vfs::vops::push_dec_u64(&mut tmp, v);
    push_str_right(out, tmp.as_str(), width);
}

pub(super) fn push_u64_left(out: &mut String, v: u64, width: usize) {
    let mut tmp = String::new();
    vfs::vops::push_dec_u64(&mut tmp, v);
    push_str_left(out, tmp.as_str(), width);
}

pub(super) fn push_u128_hex32(out: &mut String, v: u128) {
    let hi = (v >> 64) as u64;
    let lo = v as u64;
    vfs::vops::push_hex_u64_padded(out, hi, 16, false);
    vfs::vops::push_hex_u64_padded(out, lo, 16, false);
}

pub(super) fn bytes_contain_byte(b: &[u8], ch: u8) -> bool {
    let mut i: usize = 0;
    while i < b.len()
        decreases b@.len() - i,
    {
        if b[i] == ch {
            return true;
        }
        i += 1;
    }
    false
}

pub(super) fn bytes_split_once_byte(b: &[u8], sep: u8) -> Option<(&[u8], &[u8])> {
    let mut i: usize = 0;
    while i < b.len()
        decreases b@.len() - i,
    {
        if b[i] == sep {
            return Some((&b[..i], &b[i + 1..]));
        }
        i += 1;
    }
    None
}

pub(super) fn bytes_in_str_slice(list: &[&str], target: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < list.len()
        decreases list@.len() - i,
    {
        if vfs::vops::bytes_eq(list[i].as_bytes(), target) {
            return true;
        }
        i += 1;
    }
    false
}

exec static SOCK_WQ_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("sock_wq");
exec static SOCK_BPF_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("sock_bpf");

#[derive(Clone, Copy)]
pub struct DiagSock {
    pub family: u16,
    pub proto: u8,
    pub state: u8,
    pub lip: inet::Addr,
    pub lport: u16,
    pub rip: inet::Addr,
    pub rport: u16,
    pub rxq: usize,
    pub txq: usize,
    pub uid: u32,
    pub inode: u32,
    pub cookie: u64,
    pub timer: u8,
    pub expires_ms: u32,
}

pub struct SendMeta {
    pub ttl: Option<u8>,
    pub tos: Option<u8>,
    pub oif: Option<u32>,
    pub src: Option<inet::Addr>,
    pub opts: Option<Vec<u8>>,
    pub mark: Option<u32>,
    pub proto: Option<u8>,
    pub flowinfo: Option<u32>,
}

impl SendMeta {
    pub const fn new() -> Self {
        SendMeta {
            ttl: None,
            tos: None,
            oif: None,
            src: None,
            opts: None,
            mark: None,
            proto: None,
            flowinfo: None,
        }
    }
}

impl Default for SendMeta {
    fn default() -> Self {
        Self::new()
    }
}

impl Clone for SendMeta {
    fn clone(&self) -> Self {
        let opts = match &self.opts {
            Some(v) => Some(vfs::vops::vec_from_slice(v)),
            None => None,
        };
        SendMeta {
            ttl: self.ttl,
            tos: self.tos,
            oif: self.oif,
            src: self.src,
            opts,
            mark: self.mark,
            proto: self.proto,
            flowinfo: self.flowinfo,
        }
    }
}

pub trait BpfSockmapHook: Send + Sync {
    fn on_tx(&self, cookie: u64, is_tcp: bool, data: &[u8]) -> Result<Option<usize>, i32>;
    fn on_rx(&self, cookie: u64, is_tcp: bool, data: &[u8]) -> Option<bool>;
    fn take_ingress(&self, cookie: u64, buf: &mut [u8], peek: bool) -> Option<usize>;
    fn ingress_avail(&self, cookie: u64) -> usize;
    fn on_release(&self, cookie: u64);
}

pub(crate) exec static BPF_SOCKMAP_HOOKS: sync::spin::SpinLock<Option<&'static dyn BpfSockmapHook>> =
    sync::spin::SpinLock::new(&SOCK_BPF_CLASS, None);
pub(crate) exec static BPF_SOCKMAP_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

pub fn set_bpf_sockmap_hooks(hooks: &'static dyn BpfSockmapHook) {
    *BPF_SOCKMAP_HOOKS.lock_irqsave() = Some(hooks);
}

/// Shared socket metadata and wait queue.
exec static SOCK_COOKIE: AtomicU64Cell = AtomicU64Cell::new(1);

pub struct Common {
    /// The network namespace the socket was made in (sock_net()).
    pub ns: Shared<ns::NetNs>,
    pub wq: WaitQueue,
    pub rcvtimeo: AtomicU64Cell, // ns, 0 = forever
    pub sndtimeo: AtomicU64Cell,
    pub rcvbuf: AtomicU32Cell,
    pub sndbuf: AtomicU32Cell,
    /// sk_userlocks' SOCK_SNDBUF_LOCK (1) and SOCK_RCVBUF_LOCK (2): set by
    /// SO_SNDBUF and SO_RCVBUF, read and written by SO_BUF_LOCK.
    pub userlocks: AtomicU32Cell,
    pub reuseaddr: AtomicBoolCell,
    pub reuseport: AtomicBoolCell,
    pub keepalive: AtomicBoolCell,
    pub broadcast: AtomicBoolCell,
    pub oobinline: AtomicBoolCell,
    pub passcred: AtomicBoolCell,
    pub linger: AtomicU64Cell, // onoff << 32 | secs
    pub err: AtomicI32Cell,    // SO_ERROR, cleared when read
    pub rcvlowat: AtomicU32Cell,
    pub priority: AtomicU32Cell,
    pub mark: AtomicU32Cell,
    pub bound_dev: AtomicU32Cell,
    pub busy_poll: AtomicU32Cell,
    pub uid: AtomicU32Cell,
    pub timestamp: AtomicBoolCell,
    pub timestampns: AtomicBoolCell,
    /// SO_NO_CHECK (sk_no_check_tx): IPv4 UDP goes without a checksum.
    pub no_check: AtomicBoolCell,
    pub passpidfd: AtomicBoolCell,
    pub passrights: AtomicBoolCell,
    pub passsec: AtomicBoolCell,
    pub zerocopy: AtomicBoolCell,
    pub cookie: u64,
    pub edge_gen: AtomicU64Cell,
    pub exclusive_claimed_gen: AtomicU64Cell,
    pub peek_off: AtomicI32Cell,
    pub filter_locked: AtomicBoolCell,
    pub has_filter: AtomicBoolCell,
    pub cbpf_filter: sync::spin::SpinLock<Option<Vec<CbpfInsn>>>,
    pub bpf_filter: sync::spin::SpinLock<Option<Arc<crate::bpf::BpfProg>>>,
    pub(crate) hub: crate::anon::PollHub,
}

impl Common {
    /// A socket of the caller's network namespace.
    pub fn new() -> Common {
        Common::with_ns(crate::nsproxy::current().net)
    }

    pub fn with_ns(ns: Shared<ns::NetNs>) -> Common {
        let uid = cred().1;
        let rm_def = max_i32(ns.sysctl.rmem_default.load(), 128) as u32;
        let wm_def = max_i32(ns.sysctl.wmem_default.load(), 1024) as u32;
        let rdef = max_u32(rm_def.saturating_mul(2), 2048);
        let sdef = max_u32(wm_def.saturating_mul(2), 4096);
        Common {
            ns,
            wq: WaitQueue::with_class(&SOCK_WQ_CLASS),
            rcvtimeo: AtomicU64Cell::new(0),
            sndtimeo: AtomicU64Cell::new(0),
            rcvbuf: AtomicU32Cell::new(min_u32(rdef, 425984)),
            sndbuf: AtomicU32Cell::new(min_u32(sdef, 425984)),
            userlocks: AtomicU32Cell::new(0),
            reuseaddr: AtomicBoolCell::new(false),
            reuseport: AtomicBoolCell::new(false),
            keepalive: AtomicBoolCell::new(false),
            broadcast: AtomicBoolCell::new(false),
            oobinline: AtomicBoolCell::new(false),
            passcred: AtomicBoolCell::new(false),
            linger: AtomicU64Cell::new(0),
            err: AtomicI32Cell::new(0),
            rcvlowat: AtomicU32Cell::new(1),
            priority: AtomicU32Cell::new(0),
            mark: AtomicU32Cell::new(0),
            bound_dev: AtomicU32Cell::new(0),
            busy_poll: AtomicU32Cell::new(0),
            uid: AtomicU32Cell::new(uid),
            timestamp: AtomicBoolCell::new(false),
            timestampns: AtomicBoolCell::new(false),
            no_check: AtomicBoolCell::new(false),
            passpidfd: AtomicBoolCell::new(false),
            passrights: AtomicBoolCell::new(true),
            passsec: AtomicBoolCell::new(false),
            zerocopy: AtomicBoolCell::new(false),
            cookie: SOCK_COOKIE.fetch_add(1),
            edge_gen: AtomicU64Cell::new(1),
            exclusive_claimed_gen: AtomicU64Cell::new(0),
            peek_off: AtomicI32Cell::new(-1),
            filter_locked: AtomicBoolCell::new(false),
            has_filter: AtomicBoolCell::new(false),
            cbpf_filter: sync::spin::SpinLock::new(&SOCK_BPF_CLASS, None),
            bpf_filter: sync::spin::SpinLock::new(&SOCK_BPF_CLASS, None),
            hub: crate::anon::PollHub::new(),
        }
    }

    /// Execute attached cBPF or eBPF socket filter; returns `None` to drop or `Some(cap_len)` to keep.
    pub fn run_filter(&self, data: &[u8], proto: u16, ifindex: u32) -> (res: Option<usize>)
        ensures res.is_some() ==> res.unwrap() <= data@.len(),
    {
        if !self.has_filter.load_relaxed() {
            return Some(data.len());
        }
        let cbpf = {
            let g = self.cbpf_filter.lock_irqsave();
            match &*g {
                Some(insns) => {
                    let mut v = Vec::new();
                    let mut k: usize = 0;
                    while k < insns.len()
                        decreases insns@.len() - k,
                    {
                        v.push(insns[k]);
                        k += 1;
                    }
                    Some(v)
                }
                None => None,
            }
        };
        if let Some(insns) = cbpf {
            let ret = run_cbpf(&insns, data, proto, ifindex, self.mark.load());
            return sock_filter_verdict(ret, data.len());
        }
        let bpf = {
            let g = self.bpf_filter.lock_irqsave();
            match &*g {
                Some(p) => Some(p.clone()),
                None => None,
            }
        };
        if let Some(p) = bpf {
            let ret = crate::bpf::run_prog(&p, data);
            return sock_filter_verdict(ret as u32, data.len());
        }
        Some(data.len())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn busy_poll_mut<F: Fn() -> bool>(&self, is_poll: bool, ready: &F) -> bool
        requires
            ready.requires(()),
    {
        let sys = if is_poll {
            iface::BUSY_POLL.load()
        } else {
            max_i32(iface::BUSY_READ.load(), iface::BUSY_POLL.load())
        };
        let us = max_u32(self.busy_poll.load(), max_i32(sys, 0) as u32);
        if us == 0 {
            return false;
        }
        let deadline = crate::time::now_ns().saturating_add((min_u32(us, 200) as u64) * 1_000);
        loop
            invariant
                ready.requires(()),
        {
            ip::drain_rx_now();
            if ready() {
                return true;
            }
            if crate::time::now_ns() >= deadline || crate::signal::pending_for_current() {
                return false;
            }
            if crate::sched::locks_held() == 0 {
                crate::sched::cond_resched();
            }
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::SpinLoop, 0);
        }
    }

    /// Spin-drain `RXQ` for up to `busy_poll` / `BUSY_POLL` / `BUSY_READ` us.
    pub fn busy_poll_for<F: Fn() -> bool>(&self, is_poll: bool, ready: F) -> bool
        requires
            ready.requires(()),
    {
        self.busy_poll_mut(is_poll, &ready)
    }

    /// Sleep until `cond`, the receive timeout, or a signal: sock_rcvtimeo()
    /// plus sk_wait_event(). Err(EAGAIN) on the timeout, as the C returns.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn wait<F: Fn() -> bool>(&self, nonblock: bool, send: bool, cond: F) -> Result<(), i32>
        requires
            cond.requires(()),
    {
        if cond() {
            return Ok(());
        }
        if !send && self.busy_poll_mut(false, &cond) {
            return Ok(());
        }
        if nonblock {
            return Err(EAGAIN);
        }
        let t = if send { self.sndtimeo.load() } else { self.rcvtimeo.load() };
        let deadline = if t == 0 { None } else { Some(crate::time::now_ns().saturating_add(t)) };
        loop
            invariant
                cond.requires(()),
        {
            let step = match deadline {
                Some(d) => Some(min_u64(d, crate::time::now_ns().saturating_add(20_000_000))),
                None => None,
            };
            if self.wq.wait_until_deadline_ref(&cond, step, true) {
                return Ok(());
            }
            if crate::signal::pending_for_current() {
                return Err(if t == 0 { crate::signal::ERESTARTSYS } else { EINTR });
            }
            if let Some(d) = deadline {
                if crate::time::now_ns() >= d {
                    return Err(EAGAIN);
                }
            }
        }
    }

    pub fn wake(&self) {
        self.edge_gen.fetch_add_relaxed(1);
        crate::sysreg::fence_seq_cst();
        if self.wq.has_waiters_relaxed() {
            self.wq.wake_all_nofence();
        }
        if self.hub.sub_count.load_relaxed() != 0 {
            self.hub.notify_mask_nofence(0xffff_ffffu32);
        }
    }
}

/// One socket (`struct socket` + `struct proto_ops`). Addresses are the raw
/// sockaddr bytes; each family parses its own.
pub trait Socket: Send + Sync {
    fn common(&self) -> &Common;
    fn family(&self) -> u16;
    fn sock_type(&self) -> u32;
    fn protocol(&self) -> u32 { 0 }
    fn is_tcp(&self) -> bool { false }
    fn bind(&self, _addr: &[u8]) -> Result<(), i32> { Err(EOPNOTSUPP) }
    fn listen(&self, _backlog: i32) -> Result<(), i32> { Err(EOPNOTSUPP) }
    fn accept(&self, _nonblock: bool) -> Result<(SocketHandle, Vec<u8>), i32> { Err(EOPNOTSUPP) }
    fn connect(&self, _addr: &[u8], _nonblock: bool) -> Result<(), i32> { Err(EOPNOTSUPP) }
    /// Returns bytes taken. `rights`: files passed with SCM_RIGHTS.
    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nonblock: bool, rights: Vec<Shared<File>>) -> Result<usize, i32>;
    fn send_with_meta(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nonblock: bool, rights: Vec<Shared<File>>, _meta: &SendMeta) -> Result<usize, i32> {
        self.send(data, to, flags, nonblock, rights)
    }
    /// Returns (bytes copied, the datagram's full length, source address, rights).
    fn recv(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>), i32>;
    /// Fast receive path when the caller discards source address and ancillary rights.
    fn recv_no_from(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize), i32> {
        let (n, full, _, _) = self.recv(buf, flags, nonblock)?;
        Ok((n, full))
    }
    /// Variant returning sender `(pid, uid, gid)` for `SO_PASSCRED` / `SCM_CREDENTIALS`.
    fn recv_with_cred(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>, Option<(u32, u32, u32)>), i32> {
        let (n, full, from, rights) = self.recv(buf, flags, nonblock)?;
        Ok((n, full, from, rights, self.peercred()))
    }
    /// Variant also returning extra ancillary control messages `(level, type, payload)`.
    fn recv_with_meta(&self, buf: &mut [u8], flags: u32, nonblock: bool)
        -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        let (n, full, from, rights, cred) = self.recv_with_cred(buf, flags, nonblock)?;
        Ok((n, full, from, rights, cred, Vec::new()))
    }
    fn shutdown(&self, _how: u32) -> Result<(), i32> { Err(ENOTCONN) }
    fn sockname(&self) -> Result<Vec<u8>, i32>;
    fn peername(&self) -> Result<Vec<u8>, i32> { Err(ENOTCONN) }
    fn setopt(&self, _level: u32, _name: u32, _val: &[u8]) -> Result<(), i32> { Err(ENOPROTOOPT) }
    fn getopt(&self, _level: u32, _name: u32) -> Result<Vec<u8>, i32> { Err(ENOPROTOOPT) }
    /// getsockopt for the few options that read the caller's buffer first
    /// (PACKET_HDRLEN).
    fn getopt_in(&self, level: u32, name: u32, _input: &[u8]) -> Result<Vec<u8>, i32> { self.getopt(level, name) }
    /// POLLIN / POLLOUT / POLLHUP / POLLERR as they stand now.
    fn poll(&self) -> u16;
    fn ioctl(&self, _cmd: u32, _arg: u64) -> Result<i64, i32> { Err(ENOTTY) }
    /// SO_PEERCRED: (pid, uid, gid).
    fn peercred(&self) -> Option<(u32, u32, u32)> { None }
    fn peersec(&self) -> Option<String> { None }
    fn recv_secctx(&self) -> Option<String> { None }
    /// Called when the last file referring to it closes.
    fn release(&self) {}
}

pub enum SocketHandle {
    Unix(Shared<unix::Unix>),
    Netlink(Shared<netlink::Netlink>),
    Raw(Shared<raw::Raw>),
    Raw6(Shared<raw::Raw6>),
    Packet(Shared<packet::Packet>),
    Tcp(Shared<tcp::Tcp>),
    Udp(Shared<udp::Udp>),
    Vsock(Shared<vsock::VsockSocket>),
    AfAlg(Arc<crate::crypto::AfAlgSock>),
    PfKey(Arc<PfKeySock>),
}

impl Clone for SocketHandle {
    fn clone(&self) -> Self {
        match self {
            SocketHandle::Unix(x) => SocketHandle::Unix(x.clone()),
            SocketHandle::Netlink(x) => SocketHandle::Netlink(x.clone()),
            SocketHandle::Raw(x) => SocketHandle::Raw(x.clone()),
            SocketHandle::Raw6(x) => SocketHandle::Raw6(x.clone()),
            SocketHandle::Packet(x) => SocketHandle::Packet(x.clone()),
            SocketHandle::Tcp(x) => SocketHandle::Tcp(x.clone()),
            SocketHandle::Udp(x) => SocketHandle::Udp(x.clone()),
            SocketHandle::Vsock(x) => SocketHandle::Vsock(x.clone()),
            SocketHandle::AfAlg(x) => SocketHandle::AfAlg(x.clone()),
            SocketHandle::PfKey(x) => SocketHandle::PfKey(x.clone()),
        }
    }
}

impl SocketHandle {
    pub fn common(&self) -> &Common {
        match self {
            SocketHandle::Unix(x) => Socket::common(x.get()),
            SocketHandle::Netlink(x) => Socket::common(x.get()),
            SocketHandle::Raw(x) => Socket::common(x.get()),
            SocketHandle::Raw6(x) => Socket::common(x.get()),
            SocketHandle::Packet(x) => Socket::common(x.get()),
            SocketHandle::Tcp(x) => Socket::common(x.get()),
            SocketHandle::Udp(x) => Socket::common(x.get()),
            SocketHandle::Vsock(x) => Socket::common(x.get()),
            SocketHandle::AfAlg(x) => Socket::common(&**x),
            SocketHandle::PfKey(x) => Socket::common(&**x),
        }
    }
    pub fn family(&self) -> u16 {
        match self {
            SocketHandle::Unix(x) => Socket::family(x.get()),
            SocketHandle::Netlink(x) => Socket::family(x.get()),
            SocketHandle::Raw(x) => Socket::family(x.get()),
            SocketHandle::Raw6(x) => Socket::family(x.get()),
            SocketHandle::Packet(x) => Socket::family(x.get()),
            SocketHandle::Tcp(x) => Socket::family(x.get()),
            SocketHandle::Udp(x) => Socket::family(x.get()),
            SocketHandle::Vsock(x) => Socket::family(x.get()),
            SocketHandle::AfAlg(x) => Socket::family(&**x),
            SocketHandle::PfKey(x) => Socket::family(&**x),
        }
    }
    pub fn sock_type(&self) -> u32 {
        match self {
            SocketHandle::Unix(x) => Socket::sock_type(x.get()),
            SocketHandle::Netlink(x) => Socket::sock_type(x.get()),
            SocketHandle::Raw(x) => Socket::sock_type(x.get()),
            SocketHandle::Raw6(x) => Socket::sock_type(x.get()),
            SocketHandle::Packet(x) => Socket::sock_type(x.get()),
            SocketHandle::Tcp(x) => Socket::sock_type(x.get()),
            SocketHandle::Udp(x) => Socket::sock_type(x.get()),
            SocketHandle::Vsock(x) => Socket::sock_type(x.get()),
            SocketHandle::AfAlg(x) => Socket::sock_type(&**x),
            SocketHandle::PfKey(x) => Socket::sock_type(&**x),
        }
    }
    pub fn protocol(&self) -> u32 {
        match self {
            SocketHandle::Unix(x) => Socket::protocol(x.get()),
            SocketHandle::Netlink(x) => Socket::protocol(x.get()),
            SocketHandle::Raw(x) => Socket::protocol(x.get()),
            SocketHandle::Raw6(x) => Socket::protocol(x.get()),
            SocketHandle::Packet(x) => Socket::protocol(x.get()),
            SocketHandle::Tcp(x) => Socket::protocol(x.get()),
            SocketHandle::Udp(x) => Socket::protocol(x.get()),
            SocketHandle::Vsock(x) => Socket::protocol(x.get()),
            SocketHandle::AfAlg(x) => Socket::protocol(&**x),
            SocketHandle::PfKey(x) => Socket::protocol(&**x),
        }
    }
    pub fn is_tcp(&self) -> bool {
        match self {
            SocketHandle::Unix(x) => Socket::is_tcp(x.get()),
            SocketHandle::Netlink(x) => Socket::is_tcp(x.get()),
            SocketHandle::Raw(x) => Socket::is_tcp(x.get()),
            SocketHandle::Raw6(x) => Socket::is_tcp(x.get()),
            SocketHandle::Packet(x) => Socket::is_tcp(x.get()),
            SocketHandle::Tcp(x) => Socket::is_tcp(x.get()),
            SocketHandle::Udp(x) => Socket::is_tcp(x.get()),
            SocketHandle::Vsock(x) => Socket::is_tcp(x.get()),
            SocketHandle::AfAlg(x) => Socket::is_tcp(&**x),
            SocketHandle::PfKey(x) => Socket::is_tcp(&**x),
        }
    }
    pub fn as_netlink(&self) -> Option<Shared<crate::net::netlink::Netlink>> {
        match self {
            SocketHandle::Netlink(x) => Some(x.clone()),
            _ => None,
        }
    }
    pub fn bind(&self, addr: &[u8]) -> Result<(), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::bind(x.get(), addr),
            SocketHandle::Netlink(x) => Socket::bind(x.get(), addr),
            SocketHandle::Raw(x) => Socket::bind(x.get(), addr),
            SocketHandle::Raw6(x) => Socket::bind(x.get(), addr),
            SocketHandle::Packet(x) => Socket::bind(x.get(), addr),
            SocketHandle::Tcp(x) => Socket::bind(x.get(), addr),
            SocketHandle::Udp(x) => Socket::bind(x.get(), addr),
            SocketHandle::Vsock(x) => Socket::bind(x.get(), addr),
            SocketHandle::AfAlg(x) => Socket::bind(&**x, addr),
            SocketHandle::PfKey(x) => Socket::bind(&**x, addr),
        }
    }
    pub fn listen(&self, backlog: i32) -> Result<(), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Netlink(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Raw(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Raw6(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Packet(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Tcp(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Udp(x) => Socket::listen(x.get(), backlog),
            SocketHandle::Vsock(x) => Socket::listen(x.get(), backlog),
            SocketHandle::AfAlg(x) => Socket::listen(&**x, backlog),
            SocketHandle::PfKey(x) => Socket::listen(&**x, backlog),
        }
    }
    pub fn accept(&self, nonblock: bool) -> Result<(SocketHandle, Vec<u8>), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Netlink(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Raw(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Raw6(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Packet(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Tcp(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Udp(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::Vsock(x) => Socket::accept(x.get(), nonblock),
            SocketHandle::AfAlg(x) => Socket::accept(&**x, nonblock),
            SocketHandle::PfKey(x) => Socket::accept(&**x, nonblock),
        }
    }
    pub fn connect(&self, addr: &[u8], nonblock: bool) -> Result<(), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Netlink(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Raw(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Raw6(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Packet(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Tcp(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Udp(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::Vsock(x) => Socket::connect(x.get(), addr, nonblock),
            SocketHandle::AfAlg(x) => Socket::connect(&**x, addr, nonblock),
            SocketHandle::PfKey(x) => Socket::connect(&**x, addr, nonblock),
        }
    }
    pub fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nonblock: bool, rights: Vec<Shared<File>>) -> Result<usize, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Netlink(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Raw(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Raw6(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Packet(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Tcp(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Udp(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::Vsock(x) => Socket::send(x.get(), data, to, flags, nonblock, rights),
            SocketHandle::AfAlg(x) => Socket::send(&**x, data, to, flags, nonblock, rights),
            SocketHandle::PfKey(x) => Socket::send(&**x, data, to, flags, nonblock, rights),
        }
    }
    pub fn send_with_meta(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nonblock: bool, rights: Vec<Shared<File>>, meta: &SendMeta) -> Result<usize, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Netlink(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Raw(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Raw6(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Packet(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Tcp(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Udp(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::Vsock(x) => Socket::send_with_meta(x.get(), data, to, flags, nonblock, rights, meta),
            SocketHandle::AfAlg(x) => Socket::send_with_meta(&**x, data, to, flags, nonblock, rights, meta),
            SocketHandle::PfKey(x) => Socket::send_with_meta(&**x, data, to, flags, nonblock, rights, meta),
        }
    }
    pub fn recv(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Netlink(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Raw(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Raw6(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Packet(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Tcp(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Udp(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::Vsock(x) => Socket::recv(x.get(), buf, flags, nonblock),
            SocketHandle::AfAlg(x) => Socket::recv(&**x, buf, flags, nonblock),
            SocketHandle::PfKey(x) => Socket::recv(&**x, buf, flags, nonblock),
        }
    }
    pub fn recv_no_from(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Netlink(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Raw(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Raw6(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Packet(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Tcp(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Udp(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::Vsock(x) => Socket::recv_no_from(x.get(), buf, flags, nonblock),
            SocketHandle::AfAlg(x) => Socket::recv_no_from(&**x, buf, flags, nonblock),
            SocketHandle::PfKey(x) => Socket::recv_no_from(&**x, buf, flags, nonblock),
        }
    }
    pub fn recv_with_cred(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>, Option<(u32, u32, u32)>), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Netlink(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Raw(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Raw6(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Packet(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Tcp(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Udp(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::Vsock(x) => Socket::recv_with_cred(x.get(), buf, flags, nonblock),
            SocketHandle::AfAlg(x) => Socket::recv_with_cred(&**x, buf, flags, nonblock),
            SocketHandle::PfKey(x) => Socket::recv_with_cred(&**x, buf, flags, nonblock),
        }
    }
    pub fn recv_with_meta(&self, buf: &mut [u8], flags: u32, nonblock: bool)
        -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>, Option<(u32, u32, u32)>, Vec<(u32, u32, Vec<u8>)>), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Netlink(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Raw(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Raw6(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Packet(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Tcp(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Udp(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::Vsock(x) => Socket::recv_with_meta(x.get(), buf, flags, nonblock),
            SocketHandle::AfAlg(x) => Socket::recv_with_meta(&**x, buf, flags, nonblock),
            SocketHandle::PfKey(x) => Socket::recv_with_meta(&**x, buf, flags, nonblock),
        }
    }
    pub fn shutdown(&self, how: u32) -> Result<(), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Netlink(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Raw(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Raw6(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Packet(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Tcp(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Udp(x) => Socket::shutdown(x.get(), how),
            SocketHandle::Vsock(x) => Socket::shutdown(x.get(), how),
            SocketHandle::AfAlg(x) => Socket::shutdown(&**x, how),
            SocketHandle::PfKey(x) => Socket::shutdown(&**x, how),
        }
    }
    pub fn sockname(&self) -> Result<Vec<u8>, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::sockname(x.get()),
            SocketHandle::Netlink(x) => Socket::sockname(x.get()),
            SocketHandle::Raw(x) => Socket::sockname(x.get()),
            SocketHandle::Raw6(x) => Socket::sockname(x.get()),
            SocketHandle::Packet(x) => Socket::sockname(x.get()),
            SocketHandle::Tcp(x) => Socket::sockname(x.get()),
            SocketHandle::Udp(x) => Socket::sockname(x.get()),
            SocketHandle::Vsock(x) => Socket::sockname(x.get()),
            SocketHandle::AfAlg(x) => Socket::sockname(&**x),
            SocketHandle::PfKey(x) => Socket::sockname(&**x),
        }
    }
    pub fn peername(&self) -> Result<Vec<u8>, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::peername(x.get()),
            SocketHandle::Netlink(x) => Socket::peername(x.get()),
            SocketHandle::Raw(x) => Socket::peername(x.get()),
            SocketHandle::Raw6(x) => Socket::peername(x.get()),
            SocketHandle::Packet(x) => Socket::peername(x.get()),
            SocketHandle::Tcp(x) => Socket::peername(x.get()),
            SocketHandle::Udp(x) => Socket::peername(x.get()),
            SocketHandle::Vsock(x) => Socket::peername(x.get()),
            SocketHandle::AfAlg(x) => Socket::peername(&**x),
            SocketHandle::PfKey(x) => Socket::peername(&**x),
        }
    }
    pub fn setopt(&self, level: u32, name: u32, val: &[u8]) -> Result<(), i32> {
        match self {
            SocketHandle::Unix(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Netlink(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Raw(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Raw6(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Packet(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Tcp(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Udp(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::Vsock(x) => Socket::setopt(x.get(), level, name, val),
            SocketHandle::AfAlg(x) => Socket::setopt(&**x, level, name, val),
            SocketHandle::PfKey(x) => Socket::setopt(&**x, level, name, val),
        }
    }
    pub fn getopt(&self, level: u32, name: u32) -> Result<Vec<u8>, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Netlink(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Raw(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Raw6(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Packet(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Tcp(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Udp(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::Vsock(x) => Socket::getopt(x.get(), level, name),
            SocketHandle::AfAlg(x) => Socket::getopt(&**x, level, name),
            SocketHandle::PfKey(x) => Socket::getopt(&**x, level, name),
        }
    }
    pub fn getopt_in(&self, level: u32, name: u32, input: &[u8]) -> Result<Vec<u8>, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Netlink(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Raw(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Raw6(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Packet(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Tcp(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Udp(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::Vsock(x) => Socket::getopt_in(x.get(), level, name, input),
            SocketHandle::AfAlg(x) => Socket::getopt_in(&**x, level, name, input),
            SocketHandle::PfKey(x) => Socket::getopt_in(&**x, level, name, input),
        }
    }
    pub fn poll(&self) -> u16 {
        match self {
            SocketHandle::Unix(x) => Socket::poll(x.get()),
            SocketHandle::Netlink(x) => Socket::poll(x.get()),
            SocketHandle::Raw(x) => Socket::poll(x.get()),
            SocketHandle::Raw6(x) => Socket::poll(x.get()),
            SocketHandle::Packet(x) => Socket::poll(x.get()),
            SocketHandle::Tcp(x) => Socket::poll(x.get()),
            SocketHandle::Udp(x) => Socket::poll(x.get()),
            SocketHandle::Vsock(x) => Socket::poll(x.get()),
            SocketHandle::AfAlg(x) => Socket::poll(&**x),
            SocketHandle::PfKey(x) => Socket::poll(&**x),
        }
    }
    pub fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        match self {
            SocketHandle::Unix(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Netlink(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Raw(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Raw6(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Packet(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Tcp(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Udp(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::Vsock(x) => Socket::ioctl(x.get(), cmd, arg),
            SocketHandle::AfAlg(x) => Socket::ioctl(&**x, cmd, arg),
            SocketHandle::PfKey(x) => Socket::ioctl(&**x, cmd, arg),
        }
    }
    pub fn peercred(&self) -> Option<(u32, u32, u32)> {
        match self {
            SocketHandle::Unix(x) => Socket::peercred(x.get()),
            SocketHandle::Netlink(x) => Socket::peercred(x.get()),
            SocketHandle::Raw(x) => Socket::peercred(x.get()),
            SocketHandle::Raw6(x) => Socket::peercred(x.get()),
            SocketHandle::Packet(x) => Socket::peercred(x.get()),
            SocketHandle::Tcp(x) => Socket::peercred(x.get()),
            SocketHandle::Udp(x) => Socket::peercred(x.get()),
            SocketHandle::Vsock(x) => Socket::peercred(x.get()),
            SocketHandle::AfAlg(x) => Socket::peercred(&**x),
            SocketHandle::PfKey(x) => Socket::peercred(&**x),
        }
    }
    pub fn peersec(&self) -> Option<String> {
        match self {
            SocketHandle::Unix(x) => Socket::peersec(x.get()),
            SocketHandle::Netlink(x) => Socket::peersec(x.get()),
            SocketHandle::Raw(x) => Socket::peersec(x.get()),
            SocketHandle::Raw6(x) => Socket::peersec(x.get()),
            SocketHandle::Packet(x) => Socket::peersec(x.get()),
            SocketHandle::Tcp(x) => Socket::peersec(x.get()),
            SocketHandle::Udp(x) => Socket::peersec(x.get()),
            SocketHandle::Vsock(x) => Socket::peersec(x.get()),
            SocketHandle::AfAlg(x) => Socket::peersec(&**x),
            SocketHandle::PfKey(x) => Socket::peersec(&**x),
        }
    }
    pub fn recv_secctx(&self) -> Option<String> {
        match self {
            SocketHandle::Unix(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Netlink(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Raw(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Raw6(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Packet(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Tcp(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Udp(x) => Socket::recv_secctx(x.get()),
            SocketHandle::Vsock(x) => Socket::recv_secctx(x.get()),
            SocketHandle::AfAlg(x) => Socket::recv_secctx(&**x),
            SocketHandle::PfKey(x) => Socket::recv_secctx(&**x),
        }
    }
    pub fn release(&self) {
        match self {
            SocketHandle::Unix(x) => Socket::release(x.get()),
            SocketHandle::Netlink(x) => Socket::release(x.get()),
            SocketHandle::Raw(x) => Socket::release(x.get()),
            SocketHandle::Raw6(x) => Socket::release(x.get()),
            SocketHandle::Packet(x) => Socket::release(x.get()),
            SocketHandle::Tcp(x) => Socket::release(x.get()),
            SocketHandle::Udp(x) => Socket::release(x.get()),
            SocketHandle::Vsock(x) => Socket::release(x.get()),
            SocketHandle::AfAlg(x) => Socket::release(&**x),
            SocketHandle::PfKey(x) => Socket::release(&**x),
        }
    }
}

/// The file's end of a socket; the socket goes when the last file does.
pub struct SockFile(pub SocketHandle);

impl SockFile {
    fn drop_inner(&mut self) {
        let cookie = self.0.common().cookie;
        let fam = self.0.family();
        let sty = self.0.sock_type();
        let pr = self.0.protocol();
        if (fam == AF_INET || fam == AF_INET6)
            && (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << 34u64)) != 0
        {
            let raw_cg = crate::sched::current_cg_v2_raw();
            if crate::cgroup::v2_raw_has_bpf_type(raw_cg, 34) {
                let mut ctx = [0u8; 80];
                vfs::vops::slice_copy(&mut ctx[4..8], &vfs::vops::u32_to_le(fam as u32));
                vfs::vops::slice_copy(&mut ctx[8..12], &vfs::vops::u32_to_le(sty));
                vfs::vops::slice_copy(&mut ctx[12..16], &vfs::vops::u32_to_le(pr));
                let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
                let _ = crate::bpf::run_cgroup_bpf_sock_hook(
                    cg_id,
                    34, /* BPF_CGROUP_INET_SOCK_RELEASE */
                    &mut ctx,
                    cookie,
                    crate::perm::current_euid(),
                );
            }
        }
        crate::bpf::on_sock_release(cookie);
        self.0.release();
        if BPF_SOCKMAP_ACTIVE.load() {
            let hook = *BPF_SOCKMAP_HOOKS.lock_irqsave();
            if let Some(h) = hook {
                h.on_release(cookie);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for SockFile {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

pub fn socket_of(f: &File) -> Result<SocketHandle, i32> {
    match &f.kind { Kind::Socket(s) => Ok(s.0.clone()), _ => Err(ENOTSOCK) }
}

fn socket_ref(f: &File) -> Result<&SocketHandle, i32> {
    match &f.kind { Kind::Socket(s) => Ok(&s.0), _ => Err(ENOTSOCK) }
}

fn sock_fd(fd: i32) -> Result<(Shared<File>, SocketHandle), i32> {
    let f = crate::syscall::file(fd)?;
    if f.is_path() { return Err(EBADF); }
    let s = socket_of(&f)?;
    Ok((f, s))
}

fn install(s: SocketHandle, flags: u32) -> R {
    let f = File::new(Kind::Socket(SockFile(s)), process::O_RDWR | (flags & SOCK_NONBLOCK));
    let t = crate::syscall::files()?;
    match t.alloc(0, Fd { file: f, cloexec: flags & SOCK_CLOEXEC != 0 }) {
        Ok(x) => Ok(x as i64),
        Err(e) => Err(e),
    }
}

pub fn mmap_socket(sk: &SocketHandle, off: u64, len: u64) -> Result<(&'static str, Arc<Vec<Shared<crate::usermm::Frame>>>, usize), i32> {
    packet::mmap_frames(sk, off, len)
}

pub fn wake_cookie(cookie: u64) {
    if cookie == 0 { return; }
    if !tcp::wake_cookie(cookie) {
        let _ = udp::wake_cookie(cookie);
    }
}

pub const AF_KEY: u16 = 15;
const PF_KEY_V2: u32 = 2;

pub struct PfKeySock {
    common: Common,
    proto: u32,
}

impl Socket for PfKeySock {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_KEY }
    fn sock_type(&self) -> u32 { SOCK_RAW }
    fn protocol(&self) -> u32 { self.proto }
    fn send(&self, data: &[u8], _to: Option<&[u8]>, _flags: u32, _nonblock: bool, _rights: Vec<Shared<File>>) -> Result<usize, i32> {
        if data.len() < 16 { return Err(EINVAL); }
        Ok(data.len())
    }
    fn recv(&self, _buf: &mut [u8], _flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>), i32> {
        if nonblock { Err(EAGAIN) } else { Err(EOPNOTSUPP) }
    }
    fn sockname(&self) -> Result<Vec<u8>, i32> { Ok(Vec::new()) }
    fn poll(&self) -> u16 { POLLOUT }
    fn release(&self) {}
}

fn pfkey_create(ty: u32, proto: u32) -> Result<SocketHandle, i32> {
    let net = crate::nsproxy::current().net;
    if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
        return Err(EPERM);
    }
    if ty != SOCK_RAW {
        return Err(ESOCKTNOSUPPORT);
    }
    if proto != 0 && proto != PF_KEY_V2 {
        return Err(EPROTONOSUPPORT);
    }
    Ok(SocketHandle::PfKey(Arc::new(PfKeySock {
        common: Common::new(),
        proto,
    })))
}

pub fn create(family: u16, ty: u32, proto: u32) -> Result<SocketHandle, i32> {
    const AF_ALG: u16 = 38;
    match family {
        AF_UNIX => unix::create(ty, proto),
        AF_INET => match (ty, proto) {
            (SOCK_STREAM, 0 | 6) => Ok(tcp::create(AF_INET)),
            (SOCK_STREAM, _) => Err(EPROTONOSUPPORT),
            (SOCK_DGRAM, 0 | 17) => Ok(udp::create_proto(AF_INET, 17)),
            (SOCK_DGRAM, 136) => Ok(udp::create_proto(AF_INET, 136)),
            (SOCK_DGRAM, 1) => raw::create(ty, proto),
            (SOCK_DGRAM, _) => Err(EPROTONOSUPPORT),
            (SOCK_RAW, _) => raw::create(ty, proto),
            _ => Err(ESOCKTNOSUPPORT),
        },
        AF_INET6 => match (ty, proto) {
            (SOCK_STREAM, 0 | 6) => Ok(tcp::create(AF_INET6)),
            (SOCK_STREAM, _) => Err(EPROTONOSUPPORT),
            (SOCK_DGRAM, 0 | 17) => Ok(udp::create_proto(AF_INET6, 17)),
            (SOCK_DGRAM, 136) => Ok(udp::create_proto(AF_INET6, 136)),
            (SOCK_DGRAM, 58) => raw::create6(ty, proto),
            (SOCK_RAW, _) => raw::create6(ty, proto),
            (SOCK_DGRAM, _) => Err(EPROTONOSUPPORT),
            _ => Err(ESOCKTNOSUPPORT),
        },
        AF_NETLINK => netlink::create(ty, proto),
        AF_PACKET => packet::create(ty, proto),
        AF_VSOCK => vsock::create(ty, proto),
        AF_KEY => pfkey_create(ty, proto),
        AF_ALG => crate::crypto::af_alg_create(ty, proto),
        _ => Err(EAFNOSUPPORT_),
    }
}

pub fn sys_socket(family: u32, ty: u32, proto: u32) -> R {
    let kind = validate_sock_type(ty)?;
    let s = create_checked(family as u16, kind, proto, crate::sched::current_cg_v2_raw())?;
    install(s, ty)
}

/// socket creation shared by socket(2) and IORING_OP_SOCKET: create the socket
/// and run the BPF_CGROUP_INET_SOCK_CREATE program of `raw_cg` (the caller's
/// cgroup; an io_uring worker passes the submitter's).
pub(crate) fn create_checked(family: u16, kind: u32, proto: u32, raw_cg: u64) -> Result<SocketHandle, i32> {
    let s = create(family, kind, proto)?;
    let fam = s.family();
    if (fam == AF_INET || fam == AF_INET6)
        && (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << 2u64)) != 0
    {
        if crate::cgroup::v2_raw_has_bpf_type(raw_cg, 2) {
            let cookie = s.common().cookie;
            let mut ctx = [0u8; 80];
            vfs::vops::slice_copy(&mut ctx[4..8], &vfs::vops::u32_to_le(fam as u32));
            vfs::vops::slice_copy(&mut ctx[8..12], &vfs::vops::u32_to_le(s.sock_type()));
            vfs::vops::slice_copy(&mut ctx[12..16], &vfs::vops::u32_to_le(s.protocol()));
            let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
            match crate::bpf::run_cgroup_bpf_sock_hook(
                cg_id,
                2, /* BPF_CGROUP_INET_SOCK_CREATE */
                &mut ctx,
                cookie,
                crate::perm::current_euid(),
            ) {
                Ok(0) => {
                    s.release();
                    crate::bpf::on_sock_release(cookie);
                    return Err(EPERM);
                }
                Err(e) => {
                    s.release();
                    crate::bpf::on_sock_release(cookie);
                    return Err(e);
                }
                Ok(_) => {}
            }
        }
    }
    Ok(s)
}

pub fn sys_socketpair(family: u32, ty: u32, proto: u32, sv: u64) -> R {
    let kind = validate_sock_type(ty)?;
    if family as u16 != AF_UNIX {
        // __sys_socketpair(): the socket is made (with its errors) first;
        // only then does the family refuse pairs
        create(family as u16, kind, proto)?;
        return Err(EOPNOTSUPP);
    }
    let (a, b) = unix::pair(kind, proto)?;
    let t = crate::syscall::files()?;
    let fa_file = File::new(Kind::Socket(SockFile(a)), process::O_RDWR | (ty & SOCK_NONBLOCK));
    let fb_file = File::new(Kind::Socket(SockFile(b)), process::O_RDWR | (ty & SOCK_NONBLOCK));
    let (fa, fb) = t.alloc_pair(
        Fd { file: fa_file, cloexec: ty & SOCK_CLOEXEC != 0 },
        Fd { file: fb_file, cloexec: ty & SOCK_CLOEXEC != 0 },
    )?;
    if write_val(sv, &[fa, fb]).is_err() {
        let _ = t.close(fa);
        let _ = t.close(fb);
        return Err(EFAULT);
    }
    Ok(0)
}

fn read_addr(addr: u64, len: u32) -> Result<Vec<u8>, i32> {
    if len as usize > 128 { return Err(EINVAL); }
    let mut v = vfs::vops::vec_zeroed(len as usize);
    match copy_from_user(&mut v, addr) {
        Ok(()) => Ok(v),
        Err(_) => Err(EFAULT),
    }
}

/// move_addr_to_user(): truncate to the caller's buffer, report the full length.
fn put_addr(a: &[u8], addr: u64, lenp: u64) -> Result<(), i32> {
    if addr == 0 || lenp == 0 { return Ok(()); }
    let len: i32 = match read_val(lenp) {
        Ok(v) => v,
        Err(_) => return Err(EFAULT),
    };
    if len < 0 { return Err(EINVAL); }
    let n = min_usize(len as usize, a.len());
    if copy_to_user(addr, &a[..n]).is_err() {
        return Err(EFAULT);
    }
    match write_val(lenp, &(a.len() as u32)) {
        Ok(()) => Ok(()),
        Err(_) => Err(EFAULT),
    }
}

fn cgroup_sock_addr_hook(attach_type: u32, sock_family: u16, sock_type: u32, addr: &mut [u8]) -> (res: Result<bool, i32>)
    ensures
        final(addr)@.len() == old(addr)@.len(),
{
    if attach_type >= 64 || (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << (attach_type as u64))) == 0 {
        return Ok(true);
    }
    let raw_cg = crate::sched::current_cg_v2_raw();
    if !crate::cgroup::v2_raw_has_bpf_type(raw_cg, attach_type) {
        return Ok(true);
    }
    let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
    let mut ctx = [0u8; 64];
    let proto: u32 = if sock_type == SOCK_STREAM { 6 } else if sock_type == SOCK_DGRAM { 17 } else { 0 };
    if sock_family == AF_INET {
        if addr.len() < 8 {
            return Ok(true);
        }
        vfs::vops::slice_copy(&mut ctx[0..4], &vfs::vops::u32_to_le(AF_INET as u32));
        vfs::vops::slice_copy(&mut ctx[4..8], &addr[4..8]);
        ctx[24] = addr[2];
        ctx[25] = addr[3];
    } else if sock_family == AF_INET6 {
        if addr.len() < 24 {
            return Ok(true);
        }
        vfs::vops::slice_copy(&mut ctx[0..4], &vfs::vops::u32_to_le(AF_INET6 as u32));
        vfs::vops::slice_copy(&mut ctx[8..24], &addr[8..24]);
        ctx[24] = addr[2];
        ctx[25] = addr[3];
    } else {
        return Ok(true);
    }
    vfs::vops::slice_copy(&mut ctx[28..32], &vfs::vops::u32_to_le(sock_family as u32));
    vfs::vops::slice_copy(&mut ctx[32..36], &vfs::vops::u32_to_le(sock_type));
    vfs::vops::slice_copy(&mut ctx[36..40], &vfs::vops::u32_to_le(proto));
    let allow = crate::bpf::run_cgroup_bpf_hook(cg_id, attach_type, &mut ctx)?;
    if allow == 0 {
        return Ok(false);
    }
    if sock_family == AF_INET {
        addr[4] = ctx[4];
        addr[5] = ctx[5];
        addr[6] = ctx[6];
        addr[7] = ctx[7];
        addr[2] = ctx[24];
        addr[3] = ctx[25];
    } else if sock_family == AF_INET6 {
        vfs::vops::slice_copy(&mut addr[8..24], &ctx[8..24]);
        addr[2] = ctx[24];
        addr[3] = ctx[25];
    }
    Ok(true)
}

fn sock_addr_attach_type_bind(fam: u16) -> Option<u32> {
    if fam == AF_INET { Some(crate::bpf::BPF_CGROUP_INET4_BIND) }
    else if fam == AF_INET6 { Some(crate::bpf::BPF_CGROUP_INET6_BIND) }
    else { None }
}

fn sock_addr_attach_type_connect(fam: u16) -> Option<u32> {
    if fam == AF_INET { Some(crate::bpf::BPF_CGROUP_INET4_CONNECT) }
    else if fam == AF_INET6 { Some(crate::bpf::BPF_CGROUP_INET6_CONNECT) }
    else { None }
}

fn sock_addr_attach_type_send(fam: u16) -> Option<u32> {
    if fam == AF_INET { Some(crate::bpf::BPF_CGROUP_UDP4_SENDMSG) }
    else if fam == AF_INET6 { Some(crate::bpf::BPF_CGROUP_UDP6_SENDMSG) }
    else { None }
}

fn sock_addr_attach_type_recv(fam: u16) -> Option<u32> {
    if fam == AF_INET { Some(crate::bpf::BPF_CGROUP_UDP4_RECVMSG) }
    else if fam == AF_INET6 { Some(crate::bpf::BPF_CGROUP_UDP6_RECVMSG) }
    else { None }
}

pub fn sys_bind(fd: i32, addr: u64, len: u32) -> R {
    let (_, s) = sock_fd(fd)?;
    let mut a = read_addr(addr, len)?;
    let sty = s.sock_type();
    if a.len() >= 4 {
        let fam = vfs::vops::u16_from_le([a[0], a[1]]);
        if let Some(at) = sock_addr_attach_type_bind(fam) {
            if !cgroup_sock_addr_hook(at, fam, sty, a.as_mut_slice())? {
                return Err(EPERM);
            }
        }
        if a.len() >= 4 && (fam == AF_INET || fam == AF_INET6) {
            let port = vfs::vops::u16_from_be([a[2], a[3]]);
            if s.is_tcp() {
                crate::landlock::check_net(port, crate::landlock::LANDLOCK_ACCESS_NET_BIND_TCP)?;
            } else {
                crate::landlock::landlock_may_udp(port, true)?;
            }
        }
    }
    s.bind(&a)?;
    Ok(0)
}

pub fn sys_listen(fd: i32, backlog: i32) -> R {
    let (_, s) = sock_fd(fd)?;
    let lim = clamp_i32(s.common().ns.sysctl.somaxconn.load(), 1, 65535);
    s.listen(clamp_i32(backlog, 0, lim))?;
    Ok(0)
}

pub fn sys_accept(fd: i32, addr: u64, lenp: u64, flags: u32) -> R {
    if flags & !(SOCK_NONBLOCK | SOCK_CLOEXEC) != 0 { return Err(EINVAL); }
    let (f, s) = sock_fd(fd)?;
    if addr != 0 && lenp != 0 {
        let l: i32 = match read_val(lenp) {
            Ok(v) => v,
            Err(_) => return Err(EFAULT),
        };
        if l < 0 { return Err(EINVAL); }
    }
    let (ns, peer) = s.accept(f.nonblock())?;
    let nfd = install(ns, flags)?;
    if let Err(e) = put_addr(&peer, addr, lenp) {
        let t = crate::syscall::files()?;
        let _ = t.close(nfd as i32);
        return Err(e);
    }
    Ok(nfd)
}

pub fn sys_connect(fd: i32, addr: u64, len: u32) -> R {
    let (f, s) = sock_fd(fd)?;
    let mut a = read_addr(addr, len)?;
    connect_sock_checked(s, &mut a, f.nonblock())
}

pub(crate) fn connect_sock_checked(s: SocketHandle, a: &mut Vec<u8>, nb: bool) -> R {
    let sty = s.sock_type();
    if a.len() >= 4 {
        let fam = vfs::vops::u16_from_le([a[0], a[1]]);
        if let Some(at) = sock_addr_attach_type_connect(fam) {
            if !cgroup_sock_addr_hook(at, fam, sty, a.as_mut_slice())? {
                return Err(EPERM);
            }
        }
        if a.len() >= 4 && (fam == AF_INET || fam == AF_INET6) {
            let port = vfs::vops::u16_from_be([a[2], a[3]]);
            if s.is_tcp() {
                crate::landlock::check_net(port, crate::landlock::LANDLOCK_ACCESS_NET_CONNECT_TCP)?;
            } else {
                crate::landlock::landlock_may_udp(port, false)?;
            }
        }
    }
    s.connect(a, nb)?;
    Ok(0)
}

pub fn sys_getname(fd: i32, addr: u64, lenp: u64, peer: bool) -> R {
    let (_, s) = sock_fd(fd)?;
    let l: i32 = match read_val(lenp) {
        Ok(v) => v,
        Err(_) => return Err(EFAULT),
    };
    if l < 0 { return Err(EINVAL); }
    if addr == 0 { return Err(EFAULT); }
    let a = if peer { s.peername()? } else { s.sockname()? };
    put_addr(&a, addr, lenp)?;
    Ok(0)
}

fn sigpipe(e: i32, flags: u32) -> i32 {
    if e == EPIPE && flags & MSG_NOSIGNAL == 0 { crate::signal::send_current_thread(crate::signal::SIGPIPE); }
    e
}

exec static NET_IO_SCRATCH_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("net_io_scratch");
exec static NET_IO_SCRATCH: crate::percpu::PerCpu<sync::spin::SpinLock<Vec<Vec<u8>>>> =
    crate::percpu::PerCpu::new(
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
        sync::spin::SpinLock::new(&NET_IO_SCRATCH_CLASS, Vec::new()),
    );

fn take_net_io_buf(n: usize) -> (res: Vec<u8>)
    ensures
        res@.len() >= n,
{
    if n <= 65536 {
        let mut g = NET_IO_SCRATCH.this().lock();
        let gvec = &mut *g;
        let glen = gvec.len();
        let mut i: usize = 0;
        while i < glen
            invariant
                0 <= i <= glen,
                glen == gvec@.len(),
            decreases glen - i,
        {
            if gvec[i].len() >= n {
                return gvec.remove(i);
            }
            i += 1;
        }
        if let Some(mut v) = gvec.pop() {
            vfs::vops::drop_val(g);
            vfs::vops::vec_resize(&mut v, n, 0u8);
            return v;
        }
    }
    vfs::vops::vec_zeroed(n)
}

fn put_net_io_buf(v: Vec<u8>) {
    if v.len() <= 65536 {
        let mut g = NET_IO_SCRATCH.this().lock();
        if g.len() < 4 {
            g.push(v);
        }
    }
}

/// True when a `BPF_CGROUP_INET_INGRESS` program may run for the current
/// task on an `family` socket. Receive paths that copy straight into user
/// memory must not be used then: the program has to see the data first.
pub(crate) fn cgroup_skb_ingress_may_apply(family: u16) -> bool {
    if (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & 1u64) == 0 {
        return false;
    }
    if family != AF_INET && family != AF_INET6 {
        return false;
    }
    crate::cgroup::v2_raw_has_bpf_type(crate::sched::current_cg_v2_raw(), 0)
}

pub(crate) fn cgroup_skb_allow(family: u16, attach_type: u32, payload_len: usize) -> Result<bool, i32> {
    if attach_type < 64 && (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << (attach_type as u64))) == 0 {
        return Ok(true);
    }
    if family != AF_INET && family != AF_INET6 {
        return Ok(true);
    }
    let raw_cg = crate::sched::current_cg_v2_raw();
    if !crate::cgroup::v2_raw_has_bpf_type(raw_cg, attach_type) {
        return Ok(true);
    }
    let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
    #[verifier::truncate]
    let plen32 = payload_len as u32;
    let allow = crate::bpf::run_cgroup_skb_fast(cg_id, attach_type, plen32, family as u32)?;
    Ok(allow != 0)
}

pub fn sys_sendto(fd: i32, buf: u64, len: usize, flags: u32, addr: u64, alen: u32) -> R {
    let f = crate::syscall::file(fd)?;
    if f.is_path() { return Err(EBADF); }
    let s = socket_ref(&f)?;
    if len > i32::MAX as usize && s.sock_type() != SOCK_STREAM { return Err(EMSGSIZE); }
    if !cgroup_skb_allow(s.family(), 1, len)? { return Err(EPERM); }
    let nb = f.nonblock() || flags & MSG_DONTWAIT != 0;
    let sty = s.sock_type();
    if addr == 0 || alen as usize <= 32 {
        let mut addr_small = [0u8; 32];
        let to_slice: Option<&[u8]> = if addr != 0 {
            let al = alen as usize;
            if copy_from_user(&mut addr_small[..al], addr).is_err() {
                return Err(EFAULT);
            }
            if sty == SOCK_DGRAM && al >= 4 {
                let afam = vfs::vops::u16_from_le([addr_small[0], addr_small[1]]);
                if let Some(at) = sock_addr_attach_type_send(afam) {
                    if !cgroup_sock_addr_hook(at, afam, sty, &mut addr_small[..al])? {
                        return Err(EPERM);
                    }
                }
            }
            Some(&addr_small[..al])
        } else {
            None
        };
        if crate::landlock::is_active() && !s.is_tcp() {
            if let Some(a) = to_slice {
                if a.len() >= 4 {
                    let fam = vfs::vops::u16_from_le([a[0], a[1]]);
                    if fam == AF_INET || fam == AF_INET6 {
                        let port = vfs::vops::u16_from_be([a[2], a[3]]);
                        crate::landlock::landlock_may_udp(port, false)?;
                    }
                }
            }
        }
        if len <= 64 {
            let mut stack = [0u8; 64];
            if copy_from_user(&mut stack[..len], buf).is_err() {
                return Err(EFAULT);
            }
            return match s.send(&stack[..len], to_slice, flags, nb, Vec::new()) {
                Ok(n) => Ok(n as i64),
                Err(e) => Err(sigpipe(e, flags)),
            };
        } else if len <= 256 {
            let mut stack = [0u8; 256];
            if copy_from_user(&mut stack[..len], buf).is_err() {
                return Err(EFAULT);
            }
            return match s.send(&stack[..len], to_slice, flags, nb, Vec::new()) {
                Ok(n) => Ok(n as i64),
                Err(e) => Err(sigpipe(e, flags)),
            };
        } else {
            if to_slice.is_none() {
                if let SocketHandle::Tcp(t) = s {
                    if let Some(r) = t.get().send_from_user(buf, len, flags, nb) {
                        return match r {
                            Ok(n) => Ok(n as i64),
                            Err(e) => Err(sigpipe(e, flags)),
                        };
                    }
                } else if let SocketHandle::Unix(u) = s {
                    if let Some(r) = u.get().send_from_user(buf, len, flags) {
                        return match r {
                            Ok(n) => Ok(n as i64),
                            Err(e) => Err(sigpipe(e, flags)),
                        };
                    }
                }
            }
            let take = min_usize(len, 1 << 20);
            let mut k = take_net_io_buf(take);
            if copy_from_user(&mut k.as_mut_slice()[..take], buf).is_err() {
                put_net_io_buf(k);
                return Err(EFAULT);
            }
            let r = s.send(&k.as_slice()[..take], to_slice, flags, nb, Vec::new());
            put_net_io_buf(k);
            return match r {
                Ok(n) => Ok(n as i64),
                Err(e) => Err(sigpipe(e, flags)),
            };
        }
    }
    if alen as usize > 128 { return Err(EINVAL); }
    let mut addr_big = [0u8; 128];
    let al = alen as usize;
    if copy_from_user(&mut addr_big[..al], addr).is_err() {
        return Err(EFAULT);
    }
    if sty == SOCK_DGRAM && al >= 4 {
        let afam = vfs::vops::u16_from_le([addr_big[0], addr_big[1]]);
        if let Some(at) = sock_addr_attach_type_send(afam) {
            if !cgroup_sock_addr_hook(at, afam, sty, &mut addr_big[..al])? {
                return Err(EPERM);
            }
        }
    }
    let to_slice = Some(&addr_big[..al]);
    if crate::landlock::is_active() && !s.is_tcp() {
        if al >= 4 {
            let fam = vfs::vops::u16_from_le([addr_big[0], addr_big[1]]);
            if fam == AF_INET || fam == AF_INET6 {
                let port = vfs::vops::u16_from_be([addr_big[2], addr_big[3]]);
                crate::landlock::landlock_may_udp(port, false)?;
            }
        }
    }
    let mut k = vfs::vops::vec_zeroed(min_usize(len, 1 << 20));
    if copy_from_user(&mut k, buf).is_err() {
        return Err(EFAULT);
    }
    match s.send(&k, to_slice, flags, nb, Vec::new()) {
        Ok(n) => Ok(n as i64),
        Err(e) => Err(sigpipe(e, flags)),
    }
}

pub fn sys_recvfrom(fd: i32, buf: u64, len: usize, flags: u32, addr: u64, lenp: u64) -> R {
    let f = crate::syscall::file(fd)?;
    if f.is_path() { return Err(EBADF); }
    let s = socket_ref(&f)?;
    let fam = s.family();
    if addr != 0 && lenp != 0 {
        let l: i32 = match read_val(lenp) {
            Ok(v) => v,
            Err(_) => return Err(EFAULT),
        };
        if l < 0 { return Err(EINVAL); }
    }
    if flags & MSG_ERRQUEUE != 0 { return Err(EAGAIN); } // no error queues: always empty
    let nb = f.nonblock() || flags & MSG_DONTWAIT != 0;
    let need_from = addr != 0 && lenp != 0;
    if len <= 64 && !need_from {
        let mut stack = [0u8; 64];
        let (n, full) = s.recv_no_from(&mut stack[..len], flags, nb)?;
        let n = min_usize(n, len);
        if n > 0 && !cgroup_skb_allow(fam, 0, n)? { return Err(EAGAIN); }
        if copy_to_user(buf, &stack[..n]).is_err() {
            return Err(EFAULT);
        }
        return Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64);
    }
    if len <= 256 && !need_from {
        let mut stack = [0u8; 256];
        let (n, full) = s.recv_no_from(&mut stack[..len], flags, nb)?;
        let n = min_usize(n, len);
        if n > 0 && !cgroup_skb_allow(fam, 0, n)? { return Err(EAGAIN); }
        if copy_to_user(buf, &stack[..n]).is_err() {
            return Err(EFAULT);
        }
        return Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64);
    }
    if !need_from {
        if let SocketHandle::Tcp(t) = s {
            if let Some(r) = t.get().recv_to_user(buf, len, flags, nb) {
                let rn = r?;
                if rn > 0 && !cgroup_skb_allow(fam, 0, rn)? { return Err(EAGAIN); }
                return Ok(rn as i64);
            }
        } else if let SocketHandle::Unix(u) = s {
            if let Some(r) = u.get().recv_to_user(buf, len, flags) {
                let rn = r?;
                if rn > 0 && !cgroup_skb_allow(fam, 0, rn)? { return Err(EAGAIN); }
                return Ok(rn as i64);
            }
        }
        let take = min_usize(len, 1 << 20);
        let mut k = take_net_io_buf(take);
        let r = s.recv_no_from(&mut k.as_mut_slice()[..take], flags, nb);
        let (n, full) = match r {
            Ok(v) => v,
            Err(e) => {
                put_net_io_buf(k);
                return Err(e);
            }
        };
        let n = min_usize(n, take);
        if n > 0 && !cgroup_skb_allow(fam, 0, n)? {
            put_net_io_buf(k);
            return Err(EAGAIN);
        }
        let ok = copy_to_user(buf, &k.as_slice()[..n]).is_ok();
        put_net_io_buf(k);
        if !ok {
            return Err(EFAULT);
        }
        return Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64);
    }
    if len <= 256 {
        let mut stack = [0u8; 256];
        let (n, full, from, _rights) = s.recv(&mut stack[..len], flags, nb)?;
        let n = min_usize(n, len);
        if n > 0 && !cgroup_skb_allow(fam, 0, n)? { return Err(EAGAIN); }
        if copy_to_user(buf, &stack[..n]).is_err() {
            return Err(EFAULT);
        }
        if let Some(mut a) = from {
            if s.sock_type() == SOCK_DGRAM && a.len() >= 4 {
                let afam = vfs::vops::u16_from_le([a[0], a[1]]);
                if let Some(at) = sock_addr_attach_type_recv(afam) {
                    if !cgroup_sock_addr_hook(at, afam, SOCK_DGRAM, &mut a)? {
                        return Err(EPERM);
                    }
                }
            }
            put_addr(&a, addr, lenp)?;
        } else {
            if write_val(lenp, &0u32).is_err() {
                return Err(EFAULT);
            }
        }
        return Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64);
    }
    let mut k = vfs::vops::vec_zeroed(min_usize(len, 1 << 20));
    let (n, full, from, _rights) = s.recv(&mut k, flags, nb)?;
    let n = min_usize(n, k.len());
    if n > 0 && !cgroup_skb_allow(fam, 0, n)? { return Err(EAGAIN); }
    if copy_to_user(buf, &k[..n]).is_err() {
        return Err(EFAULT);
    }
    if let Some(mut a) = from {
        if s.sock_type() == SOCK_DGRAM && a.len() >= 4 {
            let afam = vfs::vops::u16_from_le([a[0], a[1]]);
            if let Some(at) = sock_addr_attach_type_recv(afam) {
                if !cgroup_sock_addr_hook(at, afam, SOCK_DGRAM, &mut a)? {
                    return Err(EPERM);
                }
            }
        }
        put_addr(&a, addr, lenp)?;
    } else if lenp != 0 && addr != 0 {
        if write_val(lenp, &0u32).is_err() {
            return Err(EFAULT);
        }
    }
    Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64)
}

/// The data paths of read(2)/write(2) on a socket.
pub fn file_read(f: &File, buf: &mut [u8]) -> R {
    let s = socket_ref(f)?;
    let fam = s.family();
    let (n, _) = s.recv_no_from(buf, 0, f.nonblock())?;
    if n > 0 && !cgroup_skb_allow(fam, 0, n)? { return Err(EAGAIN); }
    Ok(n as i64)
}
pub fn file_write(f: &File, buf: &[u8]) -> R { file_send(f, buf, 0) }
/// A write with send flags: splice() says MSG_MORE for SPLICE_F_MORE.
pub fn file_send(f: &File, buf: &[u8], flags: u32) -> R {
    let s = socket_ref(f)?;
    if !cgroup_skb_allow(s.family(), 1, buf.len())? { return Err(EPERM); }
    match s.send(buf, None, flags, f.nonblock(), Vec::new()) {
        Ok(n) => Ok(n as i64),
        Err(e) => Err(sigpipe(e, flags)),
    }
}

pub(crate) fn send_sock_checked(
    s: SocketHandle,
    data: &[u8],
    to: &mut Option<Vec<u8>>,
    flags: u32,
    nb: bool,
    rights: Vec<Shared<File>>,
) -> R {
    if !cgroup_skb_allow(s.family(), 1, data.len())? {
        return Err(EPERM);
    }
    let sty = s.sock_type();
    if let Some(ref mut a) = *to {
        if sty == SOCK_DGRAM && a.len() >= 4 {
            let afam = vfs::vops::u16_from_le([a[0], a[1]]);
            if let Some(at) = sock_addr_attach_type_send(afam) {
                if !cgroup_sock_addr_hook(at, afam, SOCK_DGRAM, a.as_mut_slice())? {
                    return Err(EPERM);
                }
            }
        }
        if crate::landlock::is_active() && !s.is_tcp() && a.len() >= 4 {
            let fam = vfs::vops::u16_from_le([a[0], a[1]]);
            if fam == AF_INET || fam == AF_INET6 {
                let port = vfs::vops::u16_from_be([a[2], a[3]]);
                crate::landlock::landlock_may_udp(port, false)?;
            }
        }
    }
    let to_slice = match to {
        Some(v) => Some(v.as_slice()),
        None => None,
    };
    match s.send(data, to_slice, flags, nb, rights) {
        Ok(n) => Ok(n as i64),
        Err(e) => Err(sigpipe(e, flags)),
    }
}

pub(crate) fn recv_sock_checked(
    s: SocketHandle,
    buf: &mut [u8],
    flags: u32,
    nb: bool,
) -> Result<(usize, usize, Option<Vec<u8>>), i32> {
    let fam = s.family();
    let (n_raw, full, from, _) = s.recv(buf, flags, nb)?;
    let n = min_usize(n_raw, buf.len());
    if n > 0 && !cgroup_skb_allow(fam, 0, n)? {
        return Err(EAGAIN);
    }
    let checked_from = if s.sock_type() == SOCK_DGRAM {
        if let Some(mut a) = from {
            if a.len() >= 4 {
                let afam = vfs::vops::u16_from_le([a[0], a[1]]);
                if let Some(at) = sock_addr_attach_type_recv(afam) {
                    if !cgroup_sock_addr_hook(at, afam, SOCK_DGRAM, a.as_mut_slice())? {
                        return Err(EPERM);
                    }
                }
            }
            Some(a)
        } else {
            None
        }
    } else {
        from
    };
    Ok((n, full, checked_from))
}

// ---- msghdr ---------------------------------------------------------------------------

struct MsgHdr { name: u64, namelen: u32, iov: u64, iovlen: usize, control: u64, controllen: usize, flags: u32 }

fn read_msghdr(p: u64) -> Result<MsgHdr, i32> {
    let w: [u64; 7] = match read_val(p) {
        Ok(v) => v,
        Err(_) => return Err(EFAULT),
    };
    // __copy_msghdr(): no name means no length; a negative one is EINVAL
    let namelen = if w[0] == 0 { 0 } else { w[1] as u32 };
    if (namelen as i32) < 0 { return Err(EINVAL); }
    Ok(MsgHdr { name: w[0], namelen, iov: w[2], iovlen: w[3] as usize, control: w[4], controllen: w[5] as usize, flags: w[6] as u32 })
}

fn iov_list(iov: u64, n: usize) -> Result<Vec<(u64, usize)>, i32> {
    if n > 1024 { return Err(EMSGSIZE); }
    let mut v = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i <= n <= 1024,
        decreases n - i,
    {
        let Some(p0) = iov.checked_add(16 * (i as u64)) else { return Err(EFAULT); };
        let Some(p1) = p0.checked_add(8) else { return Err(EFAULT); };
        let b: u64 = match read_val(p0) {
            Ok(x) => x,
            Err(_) => return Err(EFAULT),
        };
        let l: u64 = match read_val(p1) {
            Ok(x) => x,
            Err(_) => return Err(EFAULT),
        };
        if l > i64::MAX as u64 { return Err(EINVAL); }
        v.push((b, l as usize));
        i += 1;
    }
    Ok(v)
}

pub fn sys_sendmsg(fd: i32, msg: u64, flags: u32) -> R {
    let (f, s) = sock_fd(fd)?;
    let m = read_msghdr(msg)?;
    // Stack fast path for single-iov small AF_UNIX sendmsg (with optional small SCM_RIGHTS).
    if s.family() == AF_UNIX && m.name == 0 && m.iovlen == 1 && m.controllen <= 64 {
        let mut iov_raw = [0u8; 16];
        if copy_from_user(&mut iov_raw, m.iov).is_err() {
            return Err(EFAULT);
        }
        let ib = vfs::vops::u64_from_le([
            iov_raw[0], iov_raw[1], iov_raw[2], iov_raw[3],
            iov_raw[4], iov_raw[5], iov_raw[6], iov_raw[7],
        ]);
        let il = vfs::vops::u64_from_le([
            iov_raw[8], iov_raw[9], iov_raw[10], iov_raw[11],
            iov_raw[12], iov_raw[13], iov_raw[14], iov_raw[15],
        ]) as usize;
        if il <= 256 {
            let mut sbuf = [0u8; 256];
            if il > 0 && copy_from_user(&mut sbuf[..il], ib).is_err() {
                return Err(EFAULT);
            }
            let mut fast_ok = true;
            let mut right0: Option<Shared<File>> = None;
            let mut rights_extra: Vec<Shared<File>> = Vec::new();
            let mut r_cnt: usize = 0;
            if m.control != 0 && m.controllen >= 16 {
                let clen = m.controllen;
                let mut cbuf = [0u8; 64];
                if copy_from_user(&mut cbuf[..clen], m.control).is_err() {
                    return Err(EFAULT);
                }
                let mut ft_opt: Option<Shared<crate::process::FilesTable>> = None;
                let mut off: usize = 0;
                while off <= clen && clen - off >= 16
                    invariant 0 <= off <= clen, clen <= 64,
                    decreases clen - off,
                {
                    let (len, level, ty, next_off) = parse_cmsg_hdr(&cbuf[..clen], off)?;
                    if level == SOL_SOCKET && ty == SCM_RIGHTS {
                        let d = &cbuf[off + 16..off + len];
                        let cnt = scm_rights_count(d.len(), r_cnt)?;
                        if cnt > 0 && ft_opt.is_none() {
                            ft_opt = Some(crate::syscall::files()?);
                        }
                        let mut k: usize = 0;
                        while k < cnt
                            invariant 0 <= k <= cnt, (cnt * 4) <= d@.len(),
                            decreases cnt - k,
                        {
                            let fdn = vfs::vops::i32_from_le([d[4 * k], d[4 * k + 1], d[4 * k + 2], d[4 * k + 3]]);
                            let rf = match &ft_opt {
                                Some(ft) => ft.get_fd(fdn)?,
                                None => return Err(EBADF),
                            };
                            if r_cnt == 0 {
                                right0 = Some(rf);
                            } else {
                                if let Some(r0) = right0.take() {
                                    rights_extra.push(r0);
                                }
                                rights_extra.push(rf);
                            }
                            r_cnt = r_cnt.saturating_add(1);
                            k += 1;
                        }
                    } else if level == SOL_SOCKET && ty == SCM_CREDENTIALS {
                    } else {
                        fast_ok = false;
                        break;
                    }
                    off = min_usize(next_off, clen);
                }
            }
            if fast_ok {
                let nb = f.nonblock() || flags & MSG_DONTWAIT != 0;
                let res = if let SocketHandle::Unix(ref u) = s {
                    u.get().send_fast_scm(&sbuf[..il], flags, nb, right0, rights_extra)
                } else {
                    let mut rv = rights_extra;
                    if let Some(r0) = right0 {
                        rv.push(r0);
                    }
                    s.send(&sbuf[..il], None, flags, nb, rv)
                };
                return match res {
                    Ok(n) => Ok(n as i64),
                    Err(e) => Err(sigpipe(e, flags)),
                };
            }
        }
    }
    let mut data = Vec::new();
    let iov = iov_list(m.iov, m.iovlen)?;
    let mut iov_i: usize = 0;
    while iov_i < iov.len()
        invariant
            0 <= iov_i <= iov@.len(),
            data@.len() <= 0x40_0000usize,
        decreases iov@.len() - iov_i,
    {
        let (b, l) = iov[iov_i];
        if l > i32::MAX as usize && s.sock_type() != SOCK_STREAM { return Err(EMSGSIZE); }
        let st = data.len();
        let next = iov_add_checked(st, l, 0x40_0000usize)?;
        vfs::vops::vec_resize(&mut data, next, 0);
        if copy_from_user(&mut data.as_mut_slice()[st..], b).is_err() {
            return Err(EFAULT);
        }
        iov_i += 1;
    }
    let mut to = if m.name != 0 && m.namelen != 0 { Some(read_addr(m.name, m.namelen)?) } else { None };
    if s.sock_type() == SOCK_DGRAM {
        if let Some(ref mut a) = to {
            if a.len() >= 4 {
                let afam = vfs::vops::u16_from_le([a[0], a[1]]);
                if let Some(at) = sock_addr_attach_type_send(afam) {
                    if !cgroup_sock_addr_hook(at, afam, SOCK_DGRAM, a)? {
                        return Err(EPERM);
                    }
                }
            }
        }
    }
    let mut rights = Vec::new();
    let mut meta = SendMeta::new();
    if m.control != 0 && m.controllen >= 16 {
        let mut c = vfs::vops::vec_zeroed(min_usize(m.controllen, 4096));
        if copy_from_user(&mut c, m.control).is_err() {
            return Err(EFAULT);
        }
        let mut off = 0;
        while off <= c.len() && c.len() - off >= 16
            invariant 0 <= off <= c@.len(),
            decreases c@.len() - off,
        {
            let (len, level, ty, next_off) = parse_cmsg_hdr(&c, off)?;
            let d = &c[off + 16..off + len];
            match (level, ty) {
                (SOL_SOCKET, SCM_RIGHTS) => {
                    if s.family() == AF_UNIX {
                        let cnt = scm_rights_count(d.len(), rights.len())?;
                        let mut k: usize = 0;
                        while k < cnt
                            invariant 0 <= k <= cnt, (cnt * 4) <= d@.len(),
                            decreases cnt - k,
                        {
                            let fdn = vfs::vops::i32_from_le([d[4 * k], d[4 * k + 1], d[4 * k + 2], d[4 * k + 3]]);
                            rights.push(crate::syscall::file(fdn)?);
                            k += 1;
                        }
                    }
                }
                (SOL_SOCKET, SCM_CREDENTIALS) => {}
                (SOL_SOCKET, SO_MARK) => {
                    if d.len() < 4 { return Err(EINVAL); }
                    meta.mark = Some(vfs::vops::u32_from_le([d[0], d[1], d[2], d[3]]));
                }
                (inet::SOL_IP, 8) => { // IP_PKTINFO
                    if d.len() < 12 { return Err(EINVAL); }
                    let ifidx = vfs::vops::u32_from_le([d[0], d[1], d[2], d[3]]);
                    let spec = vfs::vops::u32_from_be([d[4], d[5], d[6], d[7]]);
                    if ifidx != 0 { meta.oif = Some(ifidx); }
                    if spec != 0 { meta.src = Some(inet::v4(spec)); }
                }
                (inet::SOL_IP, 2) => { // IP_TTL
                    if d.len() < 4 { return Err(EINVAL); }
                    let v = vfs::vops::i32_from_le([d[0], d[1], d[2], d[3]]);
                    if v < 1 || v > 255 { return Err(EINVAL); }
                    meta.ttl = Some(v as u8);
                }
                (inet::SOL_IP, 1) => { // IP_TOS
                    let v = if d.len() == 1 {
                        d[0]
                    } else if d.len() == 4 {
                        vfs::vops::i32_from_le([d[0], d[1], d[2], d[3]]) as u8
                    } else {
                        return Err(EINVAL);
                    };
                    meta.tos = Some(v);
                }
                (inet::SOL_IP, 7) => { // IP_RETOPTS / IP_OPTS
                    if d.len() > 40 || (d.len() & 3) != 0 { return Err(EINVAL); }
                    meta.opts = Some(vfs::vops::vec_from_slice(d));
                }
                (inet::SOL_IP, 52) => { // IP_PROTOCOL
                    if d.len() < 4 { return Err(EINVAL); }
                    let p = vfs::vops::i32_from_le([d[0], d[1], d[2], d[3]]);
                    if p < 1 || p > 255 { return Err(EINVAL); }
                    meta.proto = Some(p as u8);
                }
                (inet::SOL_IPV6, 50) | (inet::SOL_IPV6, 2) => { // IPV6_PKTINFO / IPV6_2292PKTINFO
                    if s.family() != AF_INET6 || d.len() < 20 { return Err(EINVAL); }
                    let ip6 = vfs::vops::u128_from_be([
                        d[0], d[1], d[2], d[3], d[4], d[5], d[6], d[7],
                        d[8], d[9], d[10], d[11], d[12], d[13], d[14], d[15],
                    ]);
                    let ifidx = vfs::vops::i32_from_le([d[16], d[17], d[18], d[19]]);
                    if ifidx < 0 { return Err(EINVAL); }
                    if ifidx > 0 { meta.oif = Some(ifidx as u32); }
                    if ip6 != 0 { meta.src = Some(ip6); }
                }
                (inet::SOL_IPV6, 52) | (inet::SOL_IPV6, 8) => { // IPV6_HOPLIMIT / IPV6_2292HOPLIMIT
                    if s.family() != AF_INET6 || d.len() < 4 { return Err(EINVAL); }
                    let v = vfs::vops::i32_from_le([d[0], d[1], d[2], d[3]]);
                    if v < -1 || v > 255 { return Err(EINVAL); }
                    if v >= 0 { meta.ttl = Some(v as u8); }
                }
                (inet::SOL_IPV6, 67) => { // IPV6_TCLASS
                    if s.family() != AF_INET6 || d.len() < 4 { return Err(EINVAL); }
                    let v = vfs::vops::i32_from_le([d[0], d[1], d[2], d[3]]);
                    if v < -1 || v > 255 { return Err(EINVAL); }
                    if v >= 0 { meta.tos = Some(v as u8); }
                }
                (inet::SOL_IPV6, 11) => { // IPV6_FLOWINFO
                    if s.family() != AF_INET6 || d.len() < 4 { return Err(EINVAL); }
                    meta.flowinfo = Some(vfs::vops::u32_from_be([d[0], d[1], d[2], d[3]]) & 0x000f_ffff);
                }
                (inet::SOL_IPV6, 62) => { // IPV6_DONTFRAG
                    if s.family() != AF_INET6 || d.len() < 4 { return Err(EINVAL); }
                    let v = vfs::vops::i32_from_le([d[0], d[1], d[2], d[3]]);
                    if v != 0 && v != 1 { return Err(EINVAL); }
                }
                (inet::SOL_IPV6, 54 | 59) => {
                    if s.family() != AF_INET6 { return Err(EINVAL); }
                    if !d.is_empty() && (d.len() < 2 || (d.len() & 7) != 0 || d.len() > 8 * 255 || (d[1] as usize + 1) * 8 > d.len()) {
                        return Err(EINVAL);
                    }
                }
                (inet::SOL_IPV6, 57) => {
                    return Err(EINVAL); // ip6_datagram_send_ctl rejects IPV6_RTHDR type 4 / non-routing headers
                }
                (inet::SOL_IPV6, 3 | 4 | 5 | 9) => {
                    if s.family() != AF_INET6 { return Err(EINVAL); }
                }
                (279, ty) => {
                    if s.family() != 38 { return Err(EINVAL); }
                    s.setopt(279, ty as u32, d)?;
                }
                _ => return Err(EINVAL),
            }
            off = min_usize(next_off, c.len());
        }
    }
    let nb = f.nonblock() || flags & MSG_DONTWAIT != 0;
    if !cgroup_skb_allow(s.family(), 1, data.len())? { return Err(EPERM); }
    let to_slice = match &to {
        Some(v) => Some(v.as_slice()),
        None => None,
    };
    match s.send_with_meta(&data, to_slice, flags, nb, rights, &meta) {
        Ok(n) => Ok(n as i64),
        Err(e) => Err(sigpipe(e, flags)),
    }
}

pub fn sys_recvmsg(fd: i32, msg: u64, flags: u32) -> R {
    let (f, s) = sock_fd(fd)?;
    let m = read_msghdr(msg)?;
    const MSG_ERRQUEUE_FLAG: u32 = 0x2000;
    if flags & MSG_ERRQUEUE_FLAG != 0 {
        let fam_ok = s.family() == AF_INET || s.family() == AF_INET6;
        let ty_ok = s.sock_type() == SOCK_DGRAM || s.sock_type() == SOCK_RAW || s.sock_type() == SOCK_STREAM;
        if !(fam_ok && ty_ok) {
            return Err(EAGAIN);
        }
    } else if s.family() == AF_UNIX
        && m.name == 0
        && m.iovlen == 1
        && !s.common().passcred.load_relaxed()
        && !s.common().passpidfd.load_relaxed()
        && !s.common().passsec.load_relaxed()
        && !s.common().timestampns.load_relaxed()
        && !s.common().timestamp.load_relaxed()
    {
        let mut iov_raw = [0u8; 16];
        if copy_from_user(&mut iov_raw, m.iov).is_err() {
            return Err(EFAULT);
        }
        let ib = vfs::vops::u64_from_le([
            iov_raw[0], iov_raw[1], iov_raw[2], iov_raw[3],
            iov_raw[4], iov_raw[5], iov_raw[6], iov_raw[7],
        ]);
        let il = vfs::vops::u64_from_le([
            iov_raw[8], iov_raw[9], iov_raw[10], iov_raw[11],
            iov_raw[12], iov_raw[13], iov_raw[14], iov_raw[15],
        ]) as usize;
        if il <= 256 {
            let mut rbuf = [0u8; 256];
            let nb = f.nonblock() || flags & MSG_DONTWAIT != 0;
            let (n_raw, full, right0, rights_extra) = if let SocketHandle::Unix(ref u) = s {
                u.get().recv_fast_scm(&mut rbuf[..il], flags, nb)?
            } else {
                let (nr, fl, _fr, mut rv) = s.recv(&mut rbuf[..il], flags, nb)?;
                if rv.len() == 1 {
                    (nr, fl, rv.pop(), Vec::new())
                } else {
                    (nr, fl, None, rv)
                }
            };
            let n = min_usize(n_raw, il);
            if n > 0 && copy_to_user(ib, &rbuf[..n]).is_err() {
                return Err(EFAULT);
            }
            let mut oflags = 0u32;
            if full > n && s.sock_type() != SOCK_STREAM {
                oflags |= MSG_TRUNC;
            }
            let mut clen: usize = 0;
            let r_cnt = rights_extra.len().saturating_add(if right0.is_some() { 1usize } else { 0usize });
            if r_cnt > 0 && s.common().passrights.load_relaxed() {
                let need = 16usize.saturating_add(4usize.saturating_mul(r_cnt));
                if m.control == 0 || !cmsg_fits(0, need, m.controllen) {
                    oflags |= 8; // MSG_CTRUNC
                } else if r_cnt == 1 {
                    let Some(r0) = right0 else { return Err(EINVAL); };
                    let t = crate::syscall::files()?;
                    let new_fd = t.alloc(0, crate::process::Fd { file: r0, cloexec: flags & MSG_CMSG_CLOEXEC != 0 })?;
                    let mut cbuf = [0u8; 24];
                    vfs::vops::slice_copy(&mut cbuf[0..8], &vfs::vops::u64_to_le(need as u64));
                    vfs::vops::slice_copy(&mut cbuf[8..12], &vfs::vops::u32_to_le(SOL_SOCKET));
                    vfs::vops::slice_copy(&mut cbuf[12..16], &vfs::vops::u32_to_le(SCM_RIGHTS));
                    vfs::vops::slice_copy(&mut cbuf[16..20], &vfs::vops::i32_to_le(new_fd));
                    let a8 = match align8(need) { Some(v) => v, None => need };
                    clen = min_usize(min_usize(a8, m.controllen), 24);
                    if copy_to_user(m.control, &cbuf[..clen]).is_err() {
                        return Err(EFAULT);
                    }
                } else if r_cnt <= 8 {
                    let mut rv = rights_extra;
                    if let Some(r0) = right0 {
                        rv.push(r0);
                    }
                    let t = crate::syscall::files()?;
                    let rlen = rv.len();
                    let fds = t.alloc_many(rv.as_slice(), flags & MSG_CMSG_CLOEXEC != 0)?;
                    let mut cbuf = [0u8; 48];
                    vfs::vops::slice_copy(&mut cbuf[0..8], &vfs::vops::u64_to_le(need as u64));
                    vfs::vops::slice_copy(&mut cbuf[8..12], &vfs::vops::u32_to_le(SOL_SOCKET));
                    vfs::vops::slice_copy(&mut cbuf[12..16], &vfs::vops::u32_to_le(SCM_RIGHTS));
                    let mut fi: usize = 0;
                    let flen = min_usize(rlen, fds.len());
                    while fi < flen
                        invariant 0 <= fi <= flen, flen <= 8, flen <= fds@.len(),
                        decreases flen - fi,
                    {
                        let off_f = 16 + 4 * fi;
                        vfs::vops::slice_copy(&mut cbuf[off_f..off_f + 4], &vfs::vops::i32_to_le(fds[fi]));
                        fi += 1;
                    }
                    let a8 = match align8(need) { Some(v) => v, None => need };
                    clen = min_usize(min_usize(a8, m.controllen), 48);
                    if copy_to_user(m.control, &cbuf[..clen]).is_err() {
                        return Err(EFAULT);
                    }
                } else {
                    let mut rv = rights_extra;
                    if let Some(r0) = right0 {
                        rv.push(r0);
                    }
                    let t = crate::syscall::files()?;
                    let mut cmsg_buf = Vec::with_capacity(need.saturating_add(8));
                    let fds = t.alloc_many(rv.as_slice(), flags & MSG_CMSG_CLOEXEC != 0)?;
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SCM_RIGHTS));
                    let mut fi: usize = 0;
                    while fi < fds.len()
                        decreases fds@.len() - fi,
                    {
                        vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i32_to_le(fds[fi]));
                        fi += 1;
                    }
                    let a8 = match align8(cmsg_buf.len()) { Some(v) => v, None => cmsg_buf.len() };
                    let padded = min_usize(a8, m.controllen);
                    vfs::vops::vec_resize(&mut cmsg_buf, padded, 0);
                    clen = cmsg_buf.len();
                    if copy_to_user(m.control, &cmsg_buf).is_err() {
                        return Err(EFAULT);
                    }
                }
            }
            let Some(p_clen) = msg.checked_add(40) else { return Err(EFAULT); };
            let mut tail = [0u8; 12];
            vfs::vops::slice_copy(&mut tail[0..8], &vfs::vops::u64_to_le(clen as u64));
            vfs::vops::slice_copy(&mut tail[8..12], &vfs::vops::u32_to_le(oflags));
            if copy_to_user(p_clen, &tail).is_err() {
                return Err(EFAULT);
            }
            return Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64);
        }
    }
    let iov = iov_list(m.iov, m.iovlen)?;
    let mut total: usize = 0;
    let mut i: usize = 0;
    while i < iov.len()
        invariant
            0 <= i <= iov@.len(),
            total <= 0x40_0000usize,
        decreases iov@.len() - i,
    {
        let (_, l) = iov[i];
        total = match iov_add_checked(total, l, 0x40_0000usize) {
            Ok(v) => v,
            Err(_) => 0x40_0000usize,
        };
        i += 1;
    }
    let mut k = vfs::vops::vec_zeroed(total);
    let nb = f.nonblock() || flags & MSG_DONTWAIT != 0;
    let fam = s.family();
    let (n, full, from, rights, scred, extra_cmsgs) = s.recv_with_meta(&mut k, flags, nb)?;
    let n = min_usize(n, k.len());
    if n > 0 && !cgroup_skb_allow(fam, 0, n)? { return Err(EAGAIN); }
    let mut done = 0;
    i = 0;
    while i < iov.len()
        invariant
            0 <= i <= iov@.len(),
            0 <= done <= n <= k@.len(),
        decreases iov@.len() - i,
    {
        if done >= n { break; }
        let (b, l) = iov[i];
        let c = min_usize(l, n - done);
        if copy_to_user(b, &k[done..done + c]).is_err() {
            return Err(EFAULT);
        }
        done += c;
        i += 1;
    }
    let mut oflags = 0u32;
    if flags & MSG_ERRQUEUE_FLAG != 0 { oflags |= MSG_ERRQUEUE_FLAG; }
    if full > n && s.sock_type() != SOCK_STREAM { oflags |= MSG_TRUNC; }
    // msg_name
    // msg_name
    let from = if s.sock_type() == SOCK_DGRAM {
        if let Some(mut a) = from {
            if a.len() >= 4 {
                let afam = vfs::vops::u16_from_le([a[0], a[1]]);
                if let Some(at) = sock_addr_attach_type_recv(afam) {
                    if !cgroup_sock_addr_hook(at, afam, SOCK_DGRAM, &mut a)? {
                        return Err(EPERM);
                    }
                }
            }
            Some(a)
        } else {
            None
        }
    } else {
        from
    };
    if m.name != 0 {
        let a = match from { Some(v) => v, None => Vec::new() };
        let nl = min_usize(m.namelen as usize, a.len());
        if copy_to_user(m.name, &a[..nl]).is_err() {
            return Err(EFAULT);
        }
        let Some(p_namelen) = msg.checked_add(8) else { return Err(EFAULT); };
        if write_val(p_namelen, &(a.len() as u32)).is_err() {
            return Err(EFAULT);
        }
    }
    // control: optional SCM_CREDENTIALS (SO_PASSCRED) + SCM_RIGHTS
    let mut cmsg_buf = Vec::new();
    if s.common().passcred.load() {
        let need = 28usize;
        if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
            oflags |= 8; // MSG_CTRUNC
        } else {
            let (pid, uid, gid) = match scred { Some(x) => x, None => (0, 0, 0) };
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SCM_CREDENTIALS));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(pid));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(uid));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(gid));
            let a8 = match align8(cmsg_buf.len()) { Some(v) => v, None => cmsg_buf.len() };
            let padded = min_usize(a8, m.controllen);
            vfs::vops::vec_resize(&mut cmsg_buf, padded, 0);
        }
    }
    if s.common().passpidfd.load() {
        if let Some((pid, _, _)) = scred {
            if pid != 0 {
                let need = 20usize;
                if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
                    oflags |= 8; // MSG_CTRUNC
                } else {
                    let pfd = crate::anon::alloc_pidfd_for_cloexec(pid, flags & MSG_CMSG_CLOEXEC != 0)?;
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SCM_PIDFD));
                    vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i32_to_le(pfd));
                    let a8 = match align8(cmsg_buf.len()) { Some(v) => v, None => cmsg_buf.len() };
                    let padded = min_usize(a8, m.controllen);
                    vfs::vops::vec_resize(&mut cmsg_buf, padded, 0);
                }
            }
        }
    }
    if !rights.is_empty() && s.common().passrights.load() {
        let need = 16usize.saturating_add(4usize.saturating_mul(rights.len()));
        if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
            oflags |= 8; // MSG_CTRUNC: the files are dropped, as the C drops them
        } else {
            let t = crate::syscall::files()?;
            let fds = t.alloc_many(rights.as_slice(), flags & MSG_CMSG_CLOEXEC != 0)?;
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SCM_RIGHTS));
            let mut fi: usize = 0;
            while fi < fds.len()
                decreases fds@.len() - fi,
            {
                vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i32_to_le(fds[fi]));
                fi += 1;
            }
            let a8 = match align8(cmsg_buf.len()) { Some(v) => v, None => cmsg_buf.len() };
            let padded = min_usize(a8, m.controllen);
            vfs::vops::vec_resize(&mut cmsg_buf, padded, 0);
        }
    }
    if s.common().passsec.load() {
        let sc = match s.recv_secctx() {
            Some(v) => v,
            None => crate::selinux::current_proc_ctx(),
        };
        let mut sc_v = vfs::vops::vec_from_slice(sc.as_str().as_bytes());
        sc_v.push(0);
        let need = 16usize.saturating_add(sc_v.len());
        if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
            oflags |= 8; // MSG_CTRUNC
        } else {
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SCM_SECURITY));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &sc_v);
            let a8 = match align8(cmsg_buf.len()) { Some(v) => v, None => cmsg_buf.len() };
            let padded = min_usize(a8, m.controllen);
            vfs::vops::vec_resize(&mut cmsg_buf, padded, 0);
        }
    }
    let mut ei: usize = 0;
    while ei < extra_cmsgs.len()
        decreases extra_cmsgs@.len() - ei,
    {
        let clevel = extra_cmsgs[ei].0;
        let ctype = extra_cmsgs[ei].1;
        let cdata = &extra_cmsgs[ei].2;
        let need = 16usize.saturating_add(cdata.len());
        if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
            oflags |= 8; // MSG_CTRUNC
        } else {
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(clevel));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(ctype));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, cdata);
            let a8 = match align8(cmsg_buf.len()) { Some(v) => v, None => cmsg_buf.len() };
            let padded = min_usize(a8, m.controllen);
            vfs::vops::vec_resize(&mut cmsg_buf, padded, 0);
        }
        ei += 1;
    }
    if s.common().timestampns.load() {
        let ns_now = crate::time::realtime_ns();
        let need = 32usize;
        if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
            oflags |= 8;
        } else {
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SO_TIMESTAMPNS));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i64_to_le((ns_now / 1_000_000_000) as i64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i64_to_le((ns_now % 1_000_000_000) as i64));
        }
    } else if s.common().timestamp.load() {
        let ns_now = crate::time::realtime_ns();
        let need = 32usize;
        if m.control == 0 || !cmsg_fits(cmsg_buf.len(), need, m.controllen) {
            oflags |= 8;
        } else {
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u64_to_le(need as u64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SOL_SOCKET));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::u32_to_le(SO_TIMESTAMP));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i64_to_le((ns_now / 1_000_000_000) as i64));
            vfs::vops::vec_extend_from_slice(&mut cmsg_buf, &vfs::vops::i64_to_le(((ns_now % 1_000_000_000) / 1000) as i64));
        }
    }
    let clen = cmsg_buf.len();
    if clen > 0 {
        if copy_to_user(m.control, &cmsg_buf).is_err() {
            return Err(EFAULT);
        }
    }
    let Some(p_clen) = msg.checked_add(40) else { return Err(EFAULT); };
    if write_val(p_clen, &(clen as u64)).is_err() {
        return Err(EFAULT);
    }
    let Some(p_flags) = msg.checked_add(48) else { return Err(EFAULT); };
    if write_val(p_flags, &oflags).is_err() {
        return Err(EFAULT);
    }
    let _ = m.flags;
    Ok(if flags & MSG_TRUNC != 0 { full } else { n } as i64)
}

// ---- options --------------------------------------------------------------------------

const SO_DEBUG: u32 = 1;
const SO_REUSEADDR: u32 = 2;
const SO_TYPE: u32 = 3;
const SO_ERROR: u32 = 4;
const SO_DONTROUTE: u32 = 5;
const SO_BROADCAST: u32 = 6;
const SO_SNDBUF: u32 = 7;
const SO_RCVBUF: u32 = 8;
const SO_KEEPALIVE: u32 = 9;
const SO_OOBINLINE: u32 = 10;
const SO_NO_CHECK: u32 = 11;
const SO_PRIORITY: u32 = 12;
const SO_LINGER: u32 = 13;
const SO_REUSEPORT: u32 = 15;
const SO_PASSCRED: u32 = 16;
const SO_PEERCRED: u32 = 17;
const SO_RCVLOWAT: u32 = 18;
const SO_SNDLOWAT: u32 = 19;
const SO_RCVTIMEO: u32 = 20;
const SO_SNDTIMEO: u32 = 21;
const SO_BINDTODEVICE: u32 = 25;
const SO_ATTACH_FILTER: u32 = 26;
const SO_DETACH_FILTER: u32 = 27;
const SO_TIMESTAMP: u32 = 29;
const SO_ACCEPTCONN: u32 = 30;
const SO_PEERSEC: u32 = 31;
const SO_SNDBUFFORCE: u32 = 32;
const SO_RCVBUFFORCE: u32 = 33;
const SO_PASSSEC: u32 = 34;
const SCM_SECURITY: u32 = 3;
const SO_TIMESTAMPNS: u32 = 35;
const SO_PROTOCOL: u32 = 38;
const SO_DOMAIN: u32 = 39;
const SO_MARK: u32 = 36;
const SO_PEEK_OFF: u32 = 42;
const SO_LOCK_FILTER: u32 = 44;
const SO_BUSY_POLL: u32 = 46;
const SO_ATTACH_BPF: u32 = 50;
const SO_COOKIE: u32 = 57;
const SO_PEERGROUPS: u32 = 59;
const SO_ZEROCOPY: u32 = 60;
const SO_BINDTOIFINDEX: u32 = 62;
const SO_PASSPIDFD: u32 = 76;
const SO_PEERPIDFD: u32 = 77;
const SO_BUF_LOCK: u32 = 72;
const SOCK_BUF_LOCK_MASK: u32 = 3;
const SO_PASSRIGHTS: u32 = 83;

fn set_bool_sockopt(x: &AtomicBoolCell, v: &[u8]) -> R {
    x.store(packet::decode_sockopt_i32(v, false)? != 0);
    Ok(0)
}

pub fn sys_setsockopt(fd: i32, level: u32, name: u32, val: u64, len: u32) -> R {
    let (_, s) = sock_fd(fd)?;
    let fam = s.family();
    let is_xt = ((level == 0 && fam == AF_INET) || (level == 41 && fam == AF_INET6))
        && (name == xtables::XT_SO_SET_REPLACE || name == xtables::XT_SO_SET_ADD_COUNTERS);
    if is_xt {
        if (len as usize) > xtables::XT_MAX_BLOB { return Err(EINVAL); }
        let mut v = vfs::vops::vec_zeroed(len as usize);
        if len > 0 && copy_from_user(&mut v, val).is_err() {
            return Err(EFAULT);
        }
        xtables::setsockopt(&s.common().ns, level == 41, name, &v)?;
        return Ok(0);
    }
    if len > 4096 { return Err(EINVAL); }
    let mut v = vfs::vops::vec_zeroed(len as usize);
    if len > 0 {
        if copy_from_user(&mut v, val).is_err() {
            return Err(EFAULT);
        }
    }
    let mut level = level;
    let mut name = name;
    if (fam == AF_INET || fam == AF_INET6)
        && (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << 22u64)) != 0
    {
        let raw_cg = crate::sched::current_cg_v2_raw();
        if crate::cgroup::v2_raw_has_bpf_type(raw_cg, 22) {
            let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
            match crate::bpf::run_cgroup_setsockopt(
                cg_id,
                fam as u32,
                s.sock_type(),
                s.protocol(),
                s.common().cookie,
                crate::perm::current_euid(),
                level,
                name,
                v,
            )? {
                None => return Ok(0),
                Some((nl, nn, nv)) => {
                    level = nl;
                    name = nn;
                    v = nv;
                }
            }
        }
    }
    if level != SOL_SOCKET {
        s.setopt(level, name, &v)?;
        return Ok(0);
    }
    let c = s.common();
    match name {
        SO_REUSEADDR => set_bool_sockopt(&c.reuseaddr, &v),
        SO_REUSEPORT => set_bool_sockopt(&c.reuseport, &v),
        SO_KEEPALIVE => set_bool_sockopt(&c.keepalive, &v),
        SO_BROADCAST => set_bool_sockopt(&c.broadcast, &v),
        SO_OOBINLINE => set_bool_sockopt(&c.oobinline, &v),
        SO_PASSCRED => set_bool_sockopt(&c.passcred, &v),
        SO_PASSPIDFD => set_bool_sockopt(&c.passpidfd, &v),
        SO_PASSRIGHTS => set_bool_sockopt(&c.passrights, &v),
        SO_ZEROCOPY => set_bool_sockopt(&c.zerocopy, &v),
        SO_TIMESTAMP => set_bool_sockopt(&c.timestamp, &v),
        SO_TIMESTAMPNS => set_bool_sockopt(&c.timestampns, &v),
        SO_NO_CHECK => set_bool_sockopt(&c.no_check, &v),
        SO_DEBUG | SO_DONTROUTE => { let _ = packet::decode_sockopt_i32(&v, false)?; Ok(0) }
        SO_SNDBUF => {
            let wm_max = max_i32(c.ns.sysctl.wmem_max.load(), 2048) as u32;
            let max_s = max_u32(wm_max.saturating_mul(2), 4096);
            let x = packet::decode_sockopt_i32(&v, false)?;
            c.sndbuf.store(min_u32(clamp_sndbuf(x), max_s));
            c.userlocks.fetch_or(1);
            Ok(0)
        }
        SO_RCVBUF => {
            let rm_max = max_i32(c.ns.sysctl.rmem_max.load(), 256) as u32;
            let max_r = max_u32(rm_max.saturating_mul(2), 2048);
            let x = packet::decode_sockopt_i32(&v, false)?;
            c.rcvbuf.store(min_u32(clamp_rcvbuf(x), max_r));
            c.userlocks.fetch_or(2);
            Ok(0)
        }
        SO_SNDBUFFORCE => {
            if !crate::nsproxy::ns_capable(&c.ns.owner, crate::perm::CAP_NET_ADMIN) { return Err(EPERM); }
            let x = packet::decode_sockopt_i32(&v, false)?;
            c.sndbuf.store(clamp_sndbuf(x));
            c.userlocks.fetch_or(1);
            Ok(0)
        }
        SO_RCVBUFFORCE => {
            if !crate::nsproxy::ns_capable(&c.ns.owner, crate::perm::CAP_NET_ADMIN) { return Err(EPERM); }
            let x = packet::decode_sockopt_i32(&v, false)?;
            c.rcvbuf.store(clamp_rcvbuf(x));
            c.userlocks.fetch_or(2);
            Ok(0)
        }
        SO_BUF_LOCK => {
            // sk_setsockopt(): only the two buffer locks
            let x = packet::decode_sockopt_i32(&v, false)?;
            if (x as u32) & !SOCK_BUF_LOCK_MASK != 0 { return Err(EINVAL); }
            c.userlocks.store((c.userlocks.load() & !SOCK_BUF_LOCK_MASK) | (x as u32));
            Ok(0)
        }
        SO_PRIORITY => { c.priority.store(packet::decode_sockopt_i32(&v, false)? as u32); Ok(0) }
        SO_MARK => { c.mark.store(packet::decode_sockopt_i32(&v, false)? as u32); Ok(0) }
        SO_RCVLOWAT => { c.rcvlowat.store(max_i32(packet::decode_sockopt_i32(&v, false)?, 1) as u32); Ok(0) }
        SO_SNDLOWAT => Err(ENOPROTOOPT),
        SO_LINGER => {
            if v.len() < 8 { return Err(EINVAL); }
            let on = packet::decode_sockopt_i32(&v, false)?;
            let secs = vfs::vops::i32_from_le([v[4], v[5], v[6], v[7]]);
            c.linger.store(pack_linger(on, secs));
            Ok(0)
        }
        SO_RCVTIMEO => { c.rcvtimeo.store(timeval_ns(&v)?); Ok(0) }
        SO_SNDTIMEO => { c.sndtimeo.store(timeval_ns(&v)?); Ok(0) }
        SO_BINDTODEVICE => {
            let name_b = cstr_prefix(&v);
            if name_b.is_empty() { c.bound_dev.store(0); return Ok(0); }
            let nm = match vfs::vops::bytes_slice_to_utf8_string(name_b) {
                Ok(x) => x,
                Err(_) => return Err(ENODEV),
            };
            let dev = match c.ns.by_exact_name(nm.as_str()) {
                Some(d) => d,
                None => return Err(ENODEV),
            };
            c.bound_dev.store(dev.index);
            Ok(0)
        }
        SO_BUSY_POLL => {
            let x = packet::decode_sockopt_i32(&v, false)?;
            if x < 0 { return Err(EINVAL); }
            c.busy_poll.store(x as u32);
            Ok(0)
        }
        SO_BINDTOIFINDEX => {
            let idx = packet::decode_sockopt_i32(&v, false)? as u32;
            if idx != 0 && c.ns.by_index(idx).is_none() { return Err(ENODEV); }
            c.bound_dev.store(idx);
            Ok(0)
        }
        SO_ATTACH_BPF => {
            if c.filter_locked.load() { return Err(EPERM); }
            let pfd = packet::decode_sockopt_i32(&v, false)?;
            let prog = crate::bpf::prog_from_fd(pfd)?;
            if prog.prog_type != crate::bpf::BPF_PROG_TYPE_SOCKET_FILTER {
                return Err(EINVAL);
            }
            *c.bpf_filter.lock_irqsave() = Some(prog);
            *c.cbpf_filter.lock_irqsave() = None;
            c.has_filter.store(true);
            Ok(0)
        }
        SO_ATTACH_FILTER => {
            if c.filter_locked.load() { return Err(EPERM); }
            if v.len() < 16 { return Err(EINVAL); }
            let cnt = vfs::vops::u16_from_le([v[0], v[1]]) as usize;
            if cnt == 0 || cnt > BPF_MAXINSNS { return Err(EINVAL); }
            let fptr = vfs::vops::u64_from_le([v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15]]);
            let mut raw = vfs::vops::vec_zeroed(cnt * 8);
            if copy_from_user(&mut raw, fptr).is_err() {
                return Err(EFAULT);
            }
            let insns = match parse_cbpf_insns(&raw) {
                Some(ins) => ins,
                None => return Err(EINVAL),
            };
            if !validate_cbpf(&insns) { return Err(EINVAL); }
            *c.cbpf_filter.lock_irqsave() = Some(insns);
            *c.bpf_filter.lock_irqsave() = None;
            c.has_filter.store(true);
            Ok(0)
        }
        SO_DETACH_FILTER => {
            if c.filter_locked.load() { return Err(EPERM); }
            c.has_filter.store(false);
            *c.bpf_filter.lock_irqsave() = None;
            *c.cbpf_filter.lock_irqsave() = None;
            Ok(0)
        }
        SO_LOCK_FILTER => {
            let x = packet::decode_sockopt_i32(&v, false)?;
            if x == 0 && c.filter_locked.load() { return Err(EPERM); }
            if x != 0 { c.filter_locked.store(true); }
            Ok(0)
        }
        SO_PASSSEC => set_bool_sockopt(&c.passsec, &v),
        SO_PEEK_OFF => {
            let x = packet::decode_sockopt_i32(&v, false)?;
            c.peek_off.store(if x < 0 { -1 } else { x });
            Ok(0)
        }
        SO_TYPE | SO_ERROR | SO_PEERCRED | SO_ACCEPTCONN | SO_PROTOCOL | SO_DOMAIN | SO_COOKIE | SO_PEERGROUPS | SO_PEERPIDFD => Err(ENOPROTOOPT),
        _ => {
            s.setopt(level, name, &v)?;
            Ok(0)
        }
    }
}

fn opt_i32(x: i32) -> Vec<u8> {
    vfs::vops::vec_from_slice(&vfs::vops::i32_to_le(x))
}

fn opt_bool(x: &AtomicBoolCell) -> Vec<u8> {
    opt_i32(if x.load() { 1 } else { 0 })
}

fn opt_tv(ns: u64) -> Vec<u8> {
    let mut v = vfs::vops::vec_from_slice(&vfs::vops::i64_to_le((ns / 1_000_000_000) as i64));
    vfs::vops::vec_extend_from_slice(&mut v, &vfs::vops::i64_to_le(((ns % 1_000_000_000) / 1000) as i64));
    v
}

fn kernel_getsockopt_val(s: &SocketHandle, level: u32, name: u32, len: i32, val: u64, lenp: u64) -> Result<Vec<u8>, i32> {
    if level != SOL_SOCKET {
        let mut input = vfs::vops::vec_zeroed(min_usize(len as usize, 64));
        if !input.is_empty() && copy_from_user(&mut input, val).is_err() { input.clear(); }
        return s.getopt_in(level, name, &input);
    }
    let c = s.common();
    match name {
        SO_TYPE => Ok(opt_i32(s.sock_type() as i32)),
        SO_PROTOCOL => Ok(opt_i32(s.protocol() as i32)),
        SO_DOMAIN => Ok(opt_i32(s.family() as i32)),
        SO_ERROR => Ok(opt_i32(c.err.swap(0))),
        SO_REUSEADDR => Ok(opt_bool(&c.reuseaddr)),
        SO_REUSEPORT => Ok(opt_bool(&c.reuseport)),
        SO_KEEPALIVE => Ok(opt_bool(&c.keepalive)),
        SO_BROADCAST => Ok(opt_bool(&c.broadcast)),
        SO_OOBINLINE => Ok(opt_bool(&c.oobinline)),
        SO_PASSCRED => Ok(opt_bool(&c.passcred)),
        SO_PASSPIDFD => Ok(opt_bool(&c.passpidfd)),
        SO_PASSRIGHTS => Ok(opt_bool(&c.passrights)),
        SO_ZEROCOPY => Ok(opt_bool(&c.zerocopy)),
        SO_TIMESTAMP => Ok(opt_bool(&c.timestamp)),
        SO_TIMESTAMPNS => Ok(opt_bool(&c.timestampns)),
        SO_LOCK_FILTER => Ok(opt_bool(&c.filter_locked)),
        SO_NO_CHECK => Ok(opt_bool(&c.no_check)),
        SO_PASSSEC => Ok(opt_bool(&c.passsec)),
        SO_DEBUG | SO_DONTROUTE => Ok(opt_i32(0)),
        SO_PEEK_OFF => Ok(opt_i32(c.peek_off.load())),
        SO_SNDBUF => Ok(opt_i32(c.sndbuf.load() as i32)),
        SO_RCVBUF => Ok(opt_i32(c.rcvbuf.load() as i32)),
        SO_BUF_LOCK => Ok(opt_i32((c.userlocks.load() & SOCK_BUF_LOCK_MASK) as i32)),
        SO_PRIORITY => Ok(opt_i32(c.priority.load() as i32)),
        SO_MARK => Ok(opt_i32(c.mark.load() as i32)),
        SO_RCVLOWAT => Ok(opt_i32(c.rcvlowat.load() as i32)),
        SO_SNDLOWAT => Ok(opt_i32(1)),
        SO_ACCEPTCONN => Ok(opt_i32(if (s.poll() & 0x8000) != 0 { 1 } else { 0 })),
        SO_LINGER => {
            let l = c.linger.load();
            let mut v = opt_i32((l >> 32) as i32);
            vfs::vops::vec_extend_from_slice(&mut v, &vfs::vops::i32_to_le((l & 0xffff_ffff) as i32));
            Ok(v)
        }
        SO_RCVTIMEO => Ok(opt_tv(c.rcvtimeo.load())),
        SO_SNDTIMEO => Ok(opt_tv(c.sndtimeo.load())),
        SO_PEERCRED => {
            let (p, u, g) = match s.peercred() { Some(x) => x, None => (0, u32::MAX, u32::MAX) };
            let mut v = vfs::vops::vec_from_slice(&vfs::vops::u32_to_le(p));
            vfs::vops::vec_extend_from_slice(&mut v, &vfs::vops::u32_to_le(u));
            vfs::vops::vec_extend_from_slice(&mut v, &vfs::vops::u32_to_le(g));
            Ok(v)
        }
        SO_COOKIE => Ok(vfs::vops::vec_from_slice(&vfs::vops::u64_to_le(c.cookie))),
        SO_PEERSEC => {
            let sc = match s.peersec() { Some(x) => x, None => return Err(ENOPROTOOPT) };
            let mut out_v = vfs::vops::vec_from_slice(sc.as_str().as_bytes());
            out_v.push(0);
            if (len as usize) < out_v.len() {
                let _ = write_val(lenp, &(out_v.len() as u32));
                return Err(ERANGE);
            }
            Ok(out_v)
        }
        SO_PEERGROUPS => {
            let mut out_v = Vec::new();
            if let Some((pid, _, _)) = s.peercred() {
                if pid != 0 {
                    if let Some(p) = crate::process::find_process(pid) {
                        let cr = p.cred.lock_irqsave().clone();
                        let ng = if cr.ngroups <= cr.groups.len() { cr.ngroups } else { cr.groups.len() };
                        let mut gi: usize = 0;
                        while gi < ng
                            invariant
                                0 <= gi <= ng <= cr.groups@.len(),
                            decreases ng - gi,
                        {
                            vfs::vops::vec_extend_from_slice(&mut out_v, &vfs::vops::u32_to_le(cr.groups[gi]));
                            gi += 1;
                        }
                    }
                }
            }
            if (len as usize) < out_v.len() {
                let _ = write_val(lenp, &(out_v.len() as u32));
                return Err(ERANGE);
            }
            Ok(out_v)
        }
        SO_BINDTODEVICE => {
            let idx = c.bound_dev.load();
            if idx == 0 {
                Ok(Vec::new())
            } else if let Some(dev) = c.ns.by_index(idx) {
                let dn = dev.name();
                let mut b = vfs::vops::vec_from_slice(dn.as_str().as_bytes());
                b.push(0);
                Ok(b)
            } else {
                Ok(Vec::new())
            }
        }
        SO_BUSY_POLL => Ok(opt_i32(c.busy_poll.load() as i32)),
        SO_BINDTOIFINDEX => Ok(opt_i32(c.bound_dev.load() as i32)),
        SO_PEERPIDFD => {
            if len < 4 { return Err(EINVAL); }
            let (pid, _, _) = match s.peercred() { Some(x) => x, None => return Err(ENODATA) };
            if pid == 0 { return Err(ENODATA); }
            Ok(opt_i32(crate::anon::alloc_pidfd_for(pid)? as i32))
        }
        // sk_getsockopt(): an option it does not know is ENOPROTOOPT for every
        // family; no protocol answers a SOL_SOCKET get.
        _ => Err(ENOPROTOOPT),
    }
}

pub fn sys_getsockopt(fd: i32, level: u32, name: u32, val: u64, lenp: u64) -> R {
    let (_, s) = sock_fd(fd)?;
    let len: i32 = match read_val(lenp) {
        Ok(v) => v,
        Err(_) => return Err(EFAULT),
    };
    if len < 0 { return Err(EINVAL); }
    let fam = s.family();
    let is_xt = (level == 0
        && fam == AF_INET
        && (name == xtables::XT_SO_GET_INFO
            || name == xtables::XT_SO_GET_ENTRIES
            || name == xtables::XT_SO_GET_REVISION_MATCH
            || name == xtables::XT_SO_GET_REVISION_TARGET))
        || (level == 41
            && fam == AF_INET6
            && (name == xtables::XT_SO_GET_INFO
                || name == xtables::XT_SO_GET_ENTRIES
                || name == xtables::XT6_SO_GET_REVISION_MATCH
                || name == xtables::XT6_SO_GET_REVISION_TARGET));
    if is_xt {
        if (len as usize) > xtables::XT_MAX_BLOB { return Err(EINVAL); }
        let in_len = min_usize(len as usize, 84);
        let mut input = vfs::vops::vec_zeroed(in_len);
        if in_len > 0 && copy_from_user(&mut input, val).is_err() {
            return Err(EFAULT);
        }
        let out = xtables::getsockopt(&s.common().ns, level == 41, name, &input, len as usize)?;
        let n = min_usize(len as usize, out.len());
        if n > 0 && copy_to_user(val, &out[..n]).is_err() {
            return Err(EFAULT);
        }
        if write_val(lenp, &(n as u32)).is_err() {
            return Err(EFAULT);
        }
        return Ok(0);
    }
    let kernel_res = kernel_getsockopt_val(&s, level, name, len, val, lenp);
    let out = if (fam == AF_INET || fam == AF_INET6)
        && (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << 21u64)) != 0
    {
        let raw_cg = crate::sched::current_cg_v2_raw();
        if crate::cgroup::v2_raw_has_bpf_type(raw_cg, 21) {
            let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
            crate::bpf::run_cgroup_getsockopt(
                cg_id,
                fam as u32,
                s.sock_type(),
                s.protocol(),
                s.common().cookie,
                crate::perm::current_euid(),
                level,
                name,
                len as usize,
                kernel_res,
            )?
        } else {
            kernel_res?
        }
    } else {
        kernel_res?
    };
    let n = min_usize(len as usize, out.len());
    if copy_to_user(val, &out[..n]).is_err() {
        return Err(EFAULT);
    }
    if write_val(lenp, &(n as u32)).is_err() {
        return Err(EFAULT);
    }
    Ok(0)
}

pub fn sys_shutdown(fd: i32, how: u32) -> R {
    let (_, s) = sock_fd(fd)?;
    if how > 2 { return Err(EINVAL); }
    s.shutdown(how)?;
    Ok(0)
}

/// The caller's (pid, uid, gid), for SO_PEERCRED.
pub fn cred() -> (u32, u32, u32) {
    let pid = (crate::sched::current_syscall_fast_flags() >> 32) as u32;
    if pid != 0 {
        return (
            pid,
            crate::perm::current_euid(),
            crate::perm::current_egid(),
        );
    }
    (0, 0, 0)
}

// ---- interface ioctls (net/core/dev_ioctl.c) ------------------------------------------

fn check_net_admin(net: &ns::NetNs) -> Result<(), i32> {
    if crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
        Ok(())
    } else {
        Err(EPERM)
    }
}

fn ifr_name(arg: u64) -> Result<String, i32> {
    let mut n = [0u8; 16];
    if copy_from_user(&mut n, arg).is_err() {
        return Err(EFAULT);
    }
    Ok(lossy_utf8(cstr_prefix(&n)))
}

fn retain_addrs_ne_label(addrs: &mut Vec<iface::IfAddr4>, lbl: &str) {
    let mut old = vfs::vops::mem_replace(addrs, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(x) = old.pop() {
            rev.push(x);
        }
    }
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(x) = rev.pop() {
            if !vfs::vops::str_eq(x.label.as_str(), lbl) {
                addrs.push(x);
            }
        }
    }
}

fn retain_addrs_ne_addr(addrs: &mut Vec<iface::IfAddr4>, a: u32) {
    let mut old = vfs::vops::mem_replace(addrs, Vec::new());
    let mut rev = Vec::new();
    while !old.is_empty()
        decreases old@.len(),
    {
        if let Some(x) = old.pop() {
            rev.push(x);
        }
    }
    while !rev.is_empty()
        decreases rev@.len(),
    {
        if let Some(x) = rev.pop() {
            if x.addr != a {
                addrs.push(x);
            }
        }
    }
}

pub fn dev_ioctl_fam(net: &ns::NetNs, fam: u16, cmd: u32, arg: u64) -> Result<i64, i32> {
    use iface::*;
    const SIOCGIFNAME: u32 = 0x8910;
    const SIOCGIFCONF: u32 = 0x8912;
    const SIOCGIFFLAGS: u32 = 0x8913;
    const SIOCSIFFLAGS: u32 = 0x8914;
    const SIOCGIFADDR: u32 = 0x8915;
    const SIOCSIFADDR: u32 = 0x8916;
    const SIOCGIFDSTADDR: u32 = 0x8917;
    const SIOCGIFBRDADDR: u32 = 0x8919;
    const SIOCSIFBRDADDR: u32 = 0x891a;
    const SIOCGIFNETMASK: u32 = 0x891b;
    const SIOCSIFNETMASK: u32 = 0x891c;
    const SIOCGIFMETRIC: u32 = 0x891d;
    const SIOCGIFMTU: u32 = 0x8921;
    const SIOCSIFMTU: u32 = 0x8922;
    const SIOCSIFHWADDR: u32 = 0x8924;
    const SIOCGIFHWADDR: u32 = 0x8927;
    const SIOCGIFINDEX: u32 = 0x8933;
    const SIOCDIFADDR: u32 = 0x8936;
    const SIOCGIFTXQLEN: u32 = 0x8942;
    const SIOCSIFTXQLEN: u32 = 0x8943;
    const SIOCETHTOOL: u32 = 0x8946;
    const SIOCDARP: u32 = 0x8953;
    const SIOCGARP: u32 = 0x8954;
    const SIOCSARP: u32 = 0x8955;
    const SIOCADDRT: u32 = 0x890b;
    const SIOCDELRT: u32 = 0x890c;
    match cmd {
        SIOCGIFCONF => {
            let ifc: [u64; 2] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            let len = ifc[0] as u32 as i32;
            let buf = ifc[1];
            let mut out = Vec::new();
            let all = net.all();
            let mut ii: usize = 0;
            while ii < all.len()
                invariant 0 <= ii <= all@.len(),
                decreases all@.len() - ii,
            {
                let i = &all[ii];
                let iname = i.name();
                let addrs_g = i.addrs.lock_irqsave();
                let addrs = addrs_g.borrow();
                let alen = addrs.len();
                let mut ai: usize = 0;
                while ai < alen
                    invariant 0 <= ai <= alen, alen == addrs@.len(),
                    decreases alen - ai,
                {
                    let a4 = &addrs[ai];
                    let mut r = [0u8; 40];
                    let nm = if a4.label.is_empty() { iname.as_str() } else { a4.label.as_str() };
                    let nb = nm.as_bytes();
                    let l = min_usize(nb.len(), 15);
                    vfs::vops::slice_copy(&mut r[..l], &nb[..l]);
                    vfs::vops::slice_copy(&mut r[16..32], &inet::sin_bytes(a4.addr));
                    out.push(r);
                    ai += 1;
                }
                ii += 1;
            }
            if buf == 0 {
                let out_bytes = min_usize(out.len(), (i32::MAX as usize) / 40) * 40;
                if write_val(arg, &(out_bytes as i32)).is_err() {
                    return Err(EFAULT);
                }
                return Ok(0);
            }
            let n = min_usize(max_i32(len, 0) as usize / 40, min_usize(out.len(), (i32::MAX as usize) / 40));
            let mut k: usize = 0;
            while k < n
                invariant
                    0 <= k <= n <= out@.len(),
                    n <= (i32::MAX as usize) / 40,
                decreases n - k,
            {
                let Some(dst_u) = buf.checked_add(40 * (k as u64)) else { return Err(EFAULT); };
                if copy_to_user(dst_u, &out[k]).is_err() {
                    return Err(EFAULT);
                }
                k += 1;
            }
            if write_val(arg, &((n * 40) as i32)).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        SIOCGIFNAME => {
            let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
            let idx: i32 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            let i = match net.by_index(idx as u32) { Some(d) => d, None => return Err(ENODEV) };
            let iname = i.name();
            let nb = iname.as_str().as_bytes();
            let mut n = [0u8; 16];
            let l = min_usize(nb.len(), 15);
            vfs::vops::slice_copy(&mut n[..l], &nb[..l]);
            if copy_to_user(arg, &n).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        SIOCETHTOOL => ethtool_ioctl(net, cmd, arg),
        0x89f0..=0x89fb => {
            // SIOCGETTUNNEL (0x89f0), SIOCADDTUNNEL (0x89f1), SIOCDELTUNNEL (0x89f2), SIOCCHGTUNNEL (0x89f3)
            let dev_nm = ifr_name(arg)?;
            if fam == AF_INET6 || vfs::vops::str_starts_with(dev_nm.as_str(), "ip6") { return Err(ENODEV); }
            if cmd == 0x89f8 {
                let i = match net.by_exact_name(dev_nm.as_str()) {
                    Some(d) => d,
                    None => return Err(ENODEV),
                };
                match i.link_kind {
                    LinkKind::Sit { .. } => {
                        let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                        let uptr: u64 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                        if uptr == 0 { return Err(EFAULT); }
                        let z = [0u8; 24];
                        if copy_to_user(uptr, &z).is_err() { return Err(EFAULT); }
                        return Ok(0);
                    }
                    _ => return Err(EINVAL),
                }
            }
            if cmd >= 0x89f4 {
                return Err(EINVAL);
            }
            let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
            let uptr: u64 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            if uptr == 0 { return Err(EFAULT); }
            let mut parm = [0u8; 52];
            if copy_from_user(&mut parm, uptr).is_err() {
                return Err(EFAULT);
            }
            let pend_slice = cstr_prefix(&parm[..16]);
            let tname = if !pend_slice.is_empty() { lossy_utf8(pend_slice) } else { dev_nm.clone() };
            let proto = parm[41];
            let local = vfs::vops::u32_from_be([parm[44], parm[45], parm[46], parm[47]]);
            let remote = vfs::vops::u32_from_be([parm[48], parm[49], parm[50], parm[51]]);
            let ttl = parm[40];
            let tos = parm[33];
            let pmtudisc = if (parm[38] & 0x40) != 0 || ttl != 0 { 1u8 } else { 0u8 };
            let link_idx = max_i32(vfs::vops::i32_from_le([parm[16], parm[17], parm[18], parm[19]]), 0) as u32;
            let iflags = vfs::vops::u16_from_be([parm[20], parm[21]]);
            let ikey = vfs::vops::u32_from_be([parm[24], parm[25], parm[26], parm[27]]);
            let okey = vfs::vops::u32_from_be([parm[28], parm[29], parm[30], parm[31]]);
            match cmd {
                0x89f0 => {
                    let mut i_opt = match net.by_exact_name(tname.as_str()) {
                        Some(d) => Some(d),
                        None => net.by_exact_name(dev_nm.as_str()),
                    };
                    let base = match net.by_exact_name(dev_nm.as_str()) {
                        Some(d) => d,
                        None => match i_opt { Some(ref d) => d.clone(), None => return Err(ENODEV) },
                    };
                    if let Some(ref b) = i_opt {
                        if b.tun_cfg.lock_irqsave().is_fallback && (local != 0 || remote != 0 || link_idx != 0) {
                            let all = net.all();
                            let mut ak = 0usize;
                            while ak < all.len()
                                invariant
                                    0 <= ak <= all@.len(),
                                decreases all@.len() - ak,
                            {
                                let cand = &all[ak];
                                if link_kind_is_tunnel(cand.link_kind) {
                                    let cc = *cand.tun_cfg.lock_irqsave();
                                    if cc.local == local && cc.remote == remote && cc.link_idx == link_idx {
                                        i_opt = Some(cand.clone());
                                        break;
                                    }
                                }
                                ak += 1;
                            }
                        }
                    }
                    let i = match i_opt { Some(d) => d, None => base };
                    if !link_kind_is_tunnel(i.link_kind) {
                        return Err(ENOTTY);
                    }
                    let c = *i.tun_cfg.lock_irqsave();
                    let iname = i.name();
                    let inb = iname.as_str().as_bytes();
                    let mut nbuf = [0u8; 16];
                    let nl = min_usize(inb.len(), 15);
                    vfs::vops::slice_copy(&mut nbuf[..nl], &inb[..nl]);
                    vfs::vops::slice_copy(&mut parm[0..16], &nbuf);
                    vfs::vops::slice_copy(&mut parm[16..20], &vfs::vops::i32_to_le(c.link_idx as i32));
                    vfs::vops::slice_copy(&mut parm[20..22], &vfs::vops::u16_to_be(c.flags));
                    vfs::vops::slice_copy(&mut parm[24..28], &vfs::vops::u32_to_be(c.ikey));
                    vfs::vops::slice_copy(&mut parm[28..32], &vfs::vops::u32_to_be(c.okey));
                    parm[33] = c.tos;
                    parm[36] = 0x45; // iph version=4, ihl=5
                    parm[38] = if c.pmtudisc != 0 { 0x40 } else { 0 };
                    parm[39] = 0;
                    parm[40] = c.ttl;
                    parm[41] = match i.link_kind {
                        LinkKind::Sit { .. } => { if !ip::sit_active() { return Err(ENODEV); } c.proto }
                        LinkKind::Ipip { .. } => { if !ip::tunnel4_active() { return Err(ENODEV); } 4 }
                        LinkKind::Gre { .. } => 47,
                        _ => 0,
                    };
                    vfs::vops::slice_copy(&mut parm[44..48], &vfs::vops::u32_to_be(c.local));
                    vfs::vops::slice_copy(&mut parm[48..52], &vfs::vops::u32_to_be(c.remote));
                    if copy_to_user(uptr, &parm).is_err() {
                        return Err(EFAULT);
                    }
                    Ok(0)
                }
                0x89f1 => {
                    check_net_admin(net)?;
                    let proto_eff = if proto == 0 { 41 } else { proto };
                    if (proto_eff == 4 && !ip::tunnel4_active()) || (proto_eff == 41 && !ip::sit_active()) {
                        return Err(ENODEV);
                    }
                    let final_name = if tname.is_empty() {
                        let mut nm = String::from("sit");
                        vfs::vops::push_dec_u64(&mut nm, alloc_ifindex() as u64);
                        nm
                    } else {
                        tname
                    };
                    if net.by_exact_name(final_name.as_str()).is_some() { return Err(EEXIST); }
                    let kind = match proto {
                        4 => LinkKind::Ipip { local, remote, ttl, tos, flags: iflags, link_idx },
                        47 => LinkKind::Gre { local, remote, ttl, tos, flags: iflags, ikey, okey, link_idx },
                        _ => LinkKind::Sit { local, remote, ttl, tos, flags: iflags, link_idx },
                    };
                    let idx = alloc_ifindex();
                    let net_shared = match net_by_id(net.id) {
                        Some(n) => n,
                        None => crate::nsproxy::current().net,
                    };
                    let tun_mtu = if proto == 47 { 1476 } else { 1480 };
                    let mut fl = IFF_NOARP;
                    if remote != 0 { fl |= 0x10; } else { fl |= IFF_MULTICAST; }
                    let dev = make_iface(idx, net.id, sync::shared::Shared::downgrade(&net_shared), final_name, [0; 6], tun_mtu, fl, kind, "noqueue", None);
                    {
                        let mut tc = dev.tun_cfg.lock_irqsave();
                        tc.pmtudisc = pmtudisc;
                        tc.proto = match kind { LinkKind::Sit { .. } => proto, LinkKind::Ipip { .. } => 4, _ => 47 };
                    }
                    net.add_iface(dev.clone());
                    netlink::notify_link(net.id, &dev);
                    Ok(0)
                }
                0x89f2 => {
                    check_net_admin(net)?;
                    let i = match net.by_exact_name(tname.as_str()) {
                        Some(d) => d,
                        None => match net.by_exact_name(dev_nm.as_str()) {
                            Some(d) => d,
                            None => return Err(ENODEV),
                        },
                    };
                    if !link_kind_is_tunnel(i.link_kind) { return Err(EINVAL); }
                    if i.tun_cfg.lock_irqsave().is_fallback { return Err(EPERM); }
                    if let Some(rem) = net.remove_iface(i.index) { netlink::notify_link_del(net.id, &rem); }
                    Ok(0)
                }
                _ => {
                    check_net_admin(net)?;
                    let i = match net.by_exact_name(tname.as_str()) {
                        Some(d) => d,
                        None => match net.by_exact_name(dev_nm.as_str()) {
                            Some(d) => d,
                            None => return Err(ENODEV),
                        },
                    };
                    let mut tc = i.tun_cfg.lock_irqsave();
                    if tc.is_fallback { return Err(ENOENT); }
                    tc.local = local;
                    tc.remote = remote;
                    tc.ttl = ttl;
                    tc.tos = tos;
                    tc.flags = iflags;
                    tc.ikey = ikey;
                    tc.okey = okey;
                    tc.link_idx = link_idx;
                    tc.pmtudisc = pmtudisc;
                    if let LinkKind::Sit { .. } = i.link_kind {
                        tc.proto = proto;
                    }
                    Ok(0)
                }
            }
        }
        c if c < 0x8900 || c > 0x89ff => Err(ENOTTY),
        0x8905 => Err(ENOTTY), // SIOCATMARK: only TCP answers
        SIOCADDRT | SIOCDELRT => {
            check_net_admin(net)?;
            if fam == AF_INET6 {
                let raw: [u8; 80] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                let dst6 = vfs::vops::u128_from_be([
                    raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
                    raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15],
                ]);
                let gw6 = vfs::vops::u128_from_be([
                    raw[32], raw[33], raw[34], raw[35], raw[36], raw[37], raw[38], raw[39],
                    raw[40], raw[41], raw[42], raw[43], raw[44], raw[45], raw[46], raw[47],
                ]);
                let dst_len_raw = vfs::vops::u16_from_le([raw[52], raw[53]]);
                let dst_len = (if dst_len_raw < 128 { dst_len_raw } else { 128 }) as u8;
                let metric = vfs::vops::u32_from_le([raw[56], raw[57], raw[58], raw[59]]);
                let ifidx = vfs::vops::i32_from_le([raw[76], raw[77], raw[78], raw[79]]);
                let dst = dst6 & mask6(dst_len);
                if cmd == SIOCDELRT {
                    net.del_route6_match(dst, dst_len, gw6, max_i32(ifidx, 0) as u32)?;
                    netlink::notify_route6(net.id, &Route6 { dst, prefix: dst_len, gw: gw6, ifindex: max_i32(ifidx, 0) as u32, metric, proto: 4, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN }, false);
                    return Ok(0);
                }
                let oif = if ifidx > 0 {
                    match net.by_index(ifidx as u32) { Some(d) => d.index, None => return Err(ENODEV) }
                } else {
                    match net.lookup6(gw6, 0) { Some(x) => x.0.index, None => return Err(ENETUNREACH) }
                };
                let r6 = Route6 { dst, prefix: dst_len, gw: gw6, ifindex: oif, metric: if metric == 0 { 1024 } else { metric }, proto: 4, mtu: 0, rtype: 1, table: iface::RT_TABLE_MAIN };
                net.add_route6_opts(r6, false, false)?;
                netlink::notify_route6(net.id, &r6, true);
                return Ok(0);
            }
            // struct rtentry (aarch64): dst at 8, gateway at 24, genmask at 40, flags at 56, metric at 80, dev at 88, mtu at 96
            let raw: [u8; 120] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            let dst = vfs::vops::u32_from_be([raw[12], raw[13], raw[14], raw[15]]);
            let gw = vfs::vops::u32_from_be([raw[28], raw[29], raw[30], raw[31]]);
            let m = vfs::vops::u32_from_be([raw[44], raw[45], raw[46], raw[47]]);
            let flags = vfs::vops::u16_from_le([raw[56], raw[57]]);
            let rt_metric = vfs::vops::i16_from_le([raw[80], raw[81]]);
            let dev_ptr = vfs::vops::u64_from_le([raw[88], raw[89], raw[90], raw[91], raw[92], raw[93], raw[94], raw[95]]);
            let rt_mtu = vfs::vops::u64_from_le([raw[96], raw[97], raw[98], raw[99], raw[100], raw[101], raw[102], raw[103]]);
            let dev_idx = if dev_ptr != 0 {
                let dname = crate::uaccess::read_cstr(dev_ptr, 16)?;
                match net.by_exact_name(dname.as_str()) {
                    Some(d) => Some(d.index),
                    None => return Err(ENODEV),
                }
            } else { None };
            let prefix = if m != 0 { count_ones_u32(m) as u8 } else if flags & 4 != 0 /* RTF_HOST */ { 32 } else { 0 };
            let metric = if rt_metric > 0 { (rt_metric - 1) as u32 } else { 0 };
            let mtu = if flags & 0x40 != 0 /* RTF_MTU */ { min_u64(rt_mtu, u32::MAX as u64) as u32 } else { 0 };
            if cmd == SIOCDELRT {
                let d = dst & mask(prefix);
                let oif = match dev_idx { Some(x) => x, None => 0 };
                net.del_route_match(d, prefix, gw, oif)?;
                netlink::notify_route4(net, &Route { dst: d, prefix, gw, ifindex: oif, metric, proto: 4, scope: if gw == 0 { 253 } else { 0 }, prefsrc: 0, mtu, rtype: 1, table: iface::RT_TABLE_MAIN }, false);
                return Ok(0);
            }
            let oif = match dev_idx {
                Some(idx) => idx,
                None => match net.lookup_oif(gw, 0) { Some(x) => x.0.index, None => return Err(ENETUNREACH) },
            };
            let r = Route { dst: dst & mask(prefix), prefix, gw, ifindex: oif, metric, proto: 4, scope: if gw == 0 { 253 } else { 0 }, prefsrc: 0, mtu, rtype: 1, table: iface::RT_TABLE_MAIN };
            net.add_route_opts(r, false, false)?;
            netlink::notify_route4(net, &r, true);
            Ok(0)
        }
        SIOCGARP | SIOCSARP | SIOCDARP => {
            let mut raw: [u8; 68] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            if vfs::vops::u16_from_le([raw[0], raw[1]]) != AF_INET { return Err(EAFNOSUPPORT_); }
            let ip = vfs::vops::u32_from_be([raw[4], raw[5], raw[6], raw[7]]);
            let aflags = vfs::vops::i32_from_le([raw[32], raw[33], raw[34], raw[35]]);
            let netmask = vfs::vops::u32_from_be([raw[40], raw[41], raw[42], raw[43]]);
            let dev_b = cstr_prefix(&raw[52..68]);
            let dev_name = match vfs::vops::bytes_slice_to_utf8_string(dev_b) { Ok(s) => s, Err(_) => String::new() };
            if cmd == SIOCGARP {
                let (mac, ifindex, state) = {
                    let t = net.arp.lock_irqsave();
                    let n = match t.get(&ip) { Some(x) => x, None => return Err(ENXIO) };
                    let mac = match n.mac { Some(m) => m, None => return Err(ENXIO) };
                    (mac, n.ifindex, n.state)
                };
                if !dev_name.is_empty() {
                    let want = match net.by_exact_name(dev_name.as_str()) { Some(d) => d.index, None => return Err(ENODEV) };
                    if ifindex != want { return Err(ENXIO); }
                }
                vfs::vops::slice_copy(&mut raw[16..18], &vfs::vops::u16_to_le(1u16));
                vfs::vops::slice_copy(&mut raw[18..24], &mac);
                let af: i32 = 2 | if state & 0x80 != 0 { 4 } else { 0 };
                vfs::vops::slice_copy(&mut raw[32..36], &vfs::vops::i32_to_le(af));
                if copy_to_user(arg, &raw).is_err() {
                    return Err(EFAULT);
                }
                return Ok(0);
            }
            check_net_admin(net)?;
            if (aflags & 0x08) != 0 && (aflags & 0x20) != 0 && netmask == 0 {
                let target = if dev_name.is_empty() {
                    "all"
                } else {
                    if net.by_exact_name(dev_name.as_str()).is_none() { return Err(ENODEV); }
                    dev_name.as_str()
                };
                if cmd == SIOCDARP {
                    let was = net.conf(target, "proxy_arp");
                    net.set_conf(target, "proxy_arp", 0);
                    let removed = net.arp.lock_irqsave().remove(&ip).is_some();
                    if was == 0 && !removed { return Err(ENXIO); }
                } else {
                    net.set_conf(target, "proxy_arp", 1);
                }
                return Ok(0);
            }
            if cmd == SIOCDARP {
                if net.arp.lock_irqsave().remove(&ip).is_none() { return Err(ENXIO); }
                return Ok(0);
            }
            let mac: [u8; 6] = [raw[18], raw[19], raw[20], raw[21], raw[22], raw[23]];
            let idx = if !dev_name.is_empty() {
                match net.by_exact_name(dev_name.as_str()) { Some(d) => d.index, None => return Err(ENODEV) }
            } else {
                match net.lookup_oif(ip, 0) { Some(x) => x.0.index, None => return Err(ENETUNREACH) }
            };
            let state = if aflags & 4 != 0 { 0x80 } else { 0x02 };
            let old_pending = {
                let mut t = net.arp.lock_irqsave();
                let old_p = match t.get_mut(&ip) {
                    Some(n) => vfs::vops::mem_replace(&mut n.pending, Vec::new()),
                    None => Vec::new(),
                };
                t.insert(ip, Neigh4 { mac: Some(mac), pending: Vec::new(), tries: 0, next: 0, ifindex: idx, state });
                old_p
            };
            if let Some(dev) = net.by_index(idx) {
                let mut pi: usize = 0;
                while pi < old_pending.len()
                    invariant 0 <= pi <= old_pending@.len(),
                    decreases old_pending@.len() - pi,
                {
                    ip::eth_send(&dev, mac, 0x0800, &old_pending[pi]);
                    pi += 1;
                }
            }
            Ok(0)
        }
        SIOCSIFADDR if fam == AF_INET6 => dev_ioctl_inet6_addr(net, cmd, arg),
        SIOCDIFADDR if fam == AF_INET6 => dev_ioctl_inet6_addr(net, cmd, arg),
        _ => {
            let name = ifr_name(arg)?;
            let is_alias = bytes_contain_byte(name.as_str().as_bytes(), b':');
            let i = match net.by_name(name.as_str()) { Some(d) => d, None => return Err(ENODEV) };
            match cmd {
                SIOCGIFINDEX => {
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    if write_val(arg16, &(i.index as i32)).is_err() { return Err(EFAULT); }
                    Ok(0)
                }
                SIOCGIFFLAGS => {
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    if write_val(arg16, &(i.flags() as u16)).is_err() { return Err(EFAULT); }
                    Ok(0)
                }
                SIOCSIFFLAGS => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let f: u16 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    let fl = f as u32;
                    if is_alias {
                        if fl & IFF_UP == 0 {
                            let mut g = i.addrs.lock_irqsave();
                            retain_addrs_ne_label(&mut g, name.as_str());
                            i.sync_addr4_hints(g.as_slice());
                        } else {
                            i.set_up(true);
                        }
                        return Ok(0);
                    }
                    if fl & IFF_PROMISC != 0 { i.flags.fetch_or(IFF_PROMISC); }
                    else { i.flags.fetch_and(!IFF_PROMISC); }
                    if fl & IFF_NOARP != 0 { i.flags.fetch_or(IFF_NOARP); }
                    else { i.flags.fetch_and(!IFF_NOARP); }
                    i.set_up(fl & IFF_UP != 0);
                    Ok(0)
                }
                SIOCGIFADDR | SIOCGIFNETMASK | SIOCGIFBRDADDR | SIOCGIFDSTADDR => {
                    let (a, p) = {
                        let g_lock = i.addrs.lock_irqsave();
                        let g = g_lock.borrow();
                        let glen = g.len();
                        let mut found: Option<(u32, u8)> = None;
                        let mut k: usize = 0;
                        if is_alias {
                            while k < glen
                                invariant 0 <= k <= glen == g@.len(),
                                decreases glen - k,
                            {
                                if vfs::vops::str_eq(g[k].label.as_str(), name.as_str()) {
                                    found = Some((g[k].addr, g[k].prefix));
                                    break;
                                }
                                k += 1;
                            }
                        } else {
                            while k < glen
                                invariant 0 <= k <= glen == g@.len(),
                                decreases glen - k,
                            {
                                if g[k].label.is_empty() {
                                    found = Some((g[k].addr, g[k].prefix));
                                    break;
                                }
                                k += 1;
                            }
                            if found.is_none() && glen > 0 {
                                found = Some((g[0].addr, g[0].prefix));
                            }
                        }
                        match found { Some(ap) => ap, None => return Err(EADDRNOTAVAIL) }
                    };
                    let v = match cmd { SIOCGIFADDR | SIOCGIFDSTADDR => a, SIOCGIFNETMASK => mask(p), _ => a | !mask(p) };
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    if copy_to_user(arg16, &inet::sin_bytes(v)).is_err() {
                        return Err(EFAULT);
                    }
                    Ok(0)
                }
                SIOCSIFADDR => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let s: [u8; 16] = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    let a = vfs::vops::u32_from_be([s[4], s[5], s[6], s[7]]);
                    let mut g = i.addrs.lock_irqsave();
                    let lbl = if is_alias { name.clone() } else { String::new() };
                    if a == 0 {
                        retain_addrs_ne_label(&mut g, lbl.as_str());
                        i.sync_addr4_hints(g.as_slice());
                        return Ok(0);
                    }
                    let def_p = if a >> 24 < 128 { 8 } else if a >> 24 < 192 { 16 } else { 24 };
                    let mut old = vfs::vops::mem_replace(&mut *g, Vec::new());
                    let mut rev = Vec::new();
                    while !old.is_empty()
                        decreases old@.len(),
                    {
                        if let Some(x) = old.pop() { rev.push(x); }
                    }
                    let mut updated = false;
                    while !rev.is_empty()
                        decreases rev@.len(),
                    {
                        if let Some(mut x) = rev.pop() {
                            if !updated && vfs::vops::str_eq(x.label.as_str(), lbl.as_str()) {
                                x.addr = a;
                                updated = true;
                            }
                            g.push(x);
                        }
                    }
                    if !updated {
                        g.push(IfAddr4 { addr: a, prefix: def_p, label: lbl, scope: 0 });
                    }
                    i.sync_addr4_hints(g.as_slice());
                    Ok(0)
                }
                SIOCDIFADDR => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let s: [u8; 16] = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    let a = vfs::vops::u32_from_be([s[4], s[5], s[6], s[7]]);
                    let mut g = i.addrs.lock_irqsave();
                    let n = g.len();
                    if is_alias {
                        retain_addrs_ne_label(&mut g, name.as_str());
                    } else {
                        retain_addrs_ne_addr(&mut g, a);
                    }
                    if g.len() == n { return Err(EADDRNOTAVAIL); }
                    i.sync_addr4_hints(g.as_slice());
                    Ok(0)
                }
                SIOCSIFNETMASK => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let s: [u8; 16] = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    let m = vfs::vops::u32_from_be([s[4], s[5], s[6], s[7]]);
                    let mut g_lock = i.addrs.lock_irqsave();
                    let g = g_lock.borrow_mut();
                    if g.is_empty() { return Err(EADDRNOTAVAIL); }
                    let mut target_idx: Option<usize> = None;
                    let mut k: usize = 0;
                    if is_alias {
                        while k < g.len()
                            invariant 0 <= k <= g@.len(),
                            decreases g@.len() - k,
                        {
                            if vfs::vops::str_eq(g[k].label.as_str(), name.as_str()) {
                                target_idx = Some(k);
                                break;
                            }
                            k += 1;
                        }
                    } else {
                        while k < g.len()
                            invariant 0 <= k <= g@.len(),
                            decreases g@.len() - k,
                        {
                            if g[k].label.is_empty() {
                                target_idx = Some(k);
                                break;
                            }
                            k += 1;
                        }
                        if target_idx.is_none() {
                            target_idx = Some(0);
                        }
                    }
                    let Some(idx_t) = target_idx else { return Err(EADDRNOTAVAIL); };
                    let mut old = vfs::vops::mem_replace(g, Vec::new());
                    let mut rev = Vec::new();
                    while !old.is_empty()
                        decreases old@.len(),
                    {
                        if let Some(x) = old.pop() { rev.push(x); }
                    }
                    let _rev_len = rev.len();
                    let new_p = count_ones_u32(m) as u8;
                    let mut cur: usize = 0;
                    while !rev.is_empty()
                        invariant cur + rev@.len() == _rev_len,
                        decreases rev@.len(),
                    {
                        if let Some(mut x) = rev.pop() {
                            if cur == idx_t {
                                x.prefix = new_p;
                            }
                            g.push(x);
                            cur += 1;
                        }
                    }
                    i.sync_addr4_hints(g.as_slice());
                    Ok(0)
                }
                SIOCSIFBRDADDR => { check_net_admin(net)?; Ok(0) }
                SIOCGIFMETRIC => {
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    if write_val(arg16, &0i32).is_err() { return Err(EFAULT); }
                    Ok(0)
                }
                SIOCGIFMTU => {
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    if write_val(arg16, &(i.mtu.load() as i32)).is_err() { return Err(EFAULT); }
                    Ok(0)
                }
                SIOCSIFMTU => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let m: i32 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    if m < 0 { return Err(EINVAL); }
                    let mu = m as u32;
                    let mtu_ok = match i.link_kind {
                        LinkKind::Sit { .. } => mu >= 1280 && mu <= 65555,
                        _ => iface::valid_mtu(mu),
                    };
                    if !mtu_ok { return Err(EINVAL); }
                    i.mtu.store(mu);
                    Ok(0)
                }
                SIOCGIFHWADDR => {
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let mut s = [0u8; 16];
                    let htype: u16 = if i.is_loopback() {
                        772u16
                    } else {
                        match i.link_kind {
                            LinkKind::Sit { .. } => 776,
                            LinkKind::Ipip { .. } => 768,
                            LinkKind::Gre { .. } => 778,
                            _ => 1,
                        }
                    };
                    vfs::vops::slice_copy(&mut s[0..2], &vfs::vops::u16_to_le(htype));
                    if link_kind_is_tunnel(i.link_kind) {
                        let tc = *i.tun_cfg.lock_irqsave();
                        vfs::vops::slice_copy(&mut s[2..6], &vfs::vops::u32_to_be(tc.local));
                    } else {
                        vfs::vops::slice_copy(&mut s[2..8], &i.mac());
                    }
                    if copy_to_user(arg16, &s).is_err() {
                        return Err(EFAULT);
                    }
                    Ok(0)
                }
                SIOCSIFHWADDR => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let s: [u8; 16] = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    let mac: [u8; 6] = [s[2], s[3], s[4], s[5], s[6], s[7]];
                    if mac[0] & 1 != 0 || vfs::vops::bytes_eq(&mac, &[0; 6]) { return Err(EADDRNOTAVAIL); }
                    *i.mac.lock_irqsave() = mac;
                    Ok(0)
                }
                SIOCGIFTXQLEN => {
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    if write_val(arg16, &(i.tx_queue_len.load() as i32)).is_err() { return Err(EFAULT); }
                    Ok(0)
                }
                SIOCSIFTXQLEN => {
                    check_net_admin(net)?;
                    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
                    let q: i32 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                    if q < 0 { return Err(EINVAL); }
                    i.tx_queue_len.store(q as u32);
                    Ok(0)
                }
                _ => Err(ENOTTY),
            }
        }
    }
}

fn dev_ioctl_inet6_addr(net: &ns::NetNs, cmd: u32, arg: u64) -> Result<i64, i32> {
    check_net_admin(net)?;
    let raw: [u8; 24] = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let ip6 = vfs::vops::u128_from_be([
        raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
        raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15],
    ]);
    let prefixlen = vfs::vops::u32_from_le([raw[16], raw[17], raw[18], raw[19]]);
    let ifidx = vfs::vops::i32_from_le([raw[20], raw[21], raw[22], raw[23]]);
    if prefixlen > 128 { return Err(EINVAL); }
    let i = match net.by_index(ifidx as u32) { Some(d) => d, None => return Err(ENODEV) };
    if cmd == 0x8936 /* SIOCDIFADDR */ {
        {
            let mut g_lock = i.addrs6.lock_irqsave();
            let g = g_lock.borrow_mut();
            let n = g.len();
            let old = vfs::vops::mem_replace(g, Vec::new());
            let mut k: usize = 0;
            while k < old.len()
                invariant 0 <= k <= old@.len(),
                decreases old@.len() - k,
            {
                if old[k].0 != ip6 {
                    g.push(old[k]);
                }
                k += 1;
            }
            if g.len() == n { return Err(EADDRNOTAVAIL); }
        }
        netlink::notify_addr6(net.id, &i, ip6, prefixlen as u8, false);
        return Ok(0);
    }
    {
        let mut g_lock = i.addrs6.lock_irqsave();
        let g = g_lock.borrow_mut();
        let mut k: usize = 0;
        while k < g.len()
            invariant 0 <= k <= g@.len(),
            decreases g@.len() - k,
        {
            if g[k].0 == ip6 { return Err(EEXIST); }
            k += 1;
        }
        g.push((ip6, prefixlen as u8));
    }
    netlink::notify_addr6(net.id, &i, ip6, prefixlen as u8, true);
    Ok(0)
}

/// SIOCETHTOOL implementation (also exposed for Stage 2 socket ioctl wiring).
pub fn ethtool_ioctl(net: &ns::NetNs, _cmd: u32, arg: u64) -> Result<i64, i32> {
    use iface::LinkKind;
    const ETHTOOL_GSET: u32 = 0x00000001;
    const ETHTOOL_SSET: u32 = 0x00000002;
    const ETHTOOL_GDRVINFO: u32 = 0x00000003;
    const ETHTOOL_GLINK: u32 = 0x0000000a;
    const ETHTOOL_GCOALESCE: u32 = 0x0000000e;
    const ETHTOOL_SCOALESCE: u32 = 0x0000000f;
    const ETHTOOL_GSTRINGS: u32 = 0x0000001b;
    const ETHTOOL_GSSET_INFO: u32 = 0x00000037;
    const ETHTOOL_GFEATURES: u32 = 0x0000003a;
    const ETHTOOL_SFEATURES: u32 = 0x0000003b;
    const ETHTOOL_GCHANNELS: u32 = 0x0000003c;
    const ETHTOOL_GLINKSETTINGS: u32 = 0x0000004c;

    let nm = ifr_name(arg)?;
    let i = match net.by_name(nm.as_str()) { Some(d) => d, None => return Err(ENODEV) };
    let Some(arg16) = arg.checked_add(16) else { return Err(EFAULT); };
    let uptr: u64 = match read_val(arg16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    if uptr == 0 { return Err(EFAULT); }
    let ecmd: u32 = match read_val(uptr) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let matched_virt = if i.dev.is_some() {
        i.dev.clone()
    } else {
        let devs = crate::virtio_net::devices();
        let mut found = None;
        let mut di: usize = 0;
        while di < devs.len()
            invariant 0 <= di <= devs@.len(),
            decreases devs@.len() - di,
        {
            if devs[di].ifindex.load() == i.index {
                found = Some(devs[di].clone());
                break;
            }
            di += 1;
        }
        found
    };
    let speed = match i.link_kind { LinkKind::Veth | LinkKind::Bridge { .. } | LinkKind::Virtio => 10_000u32, _ => 1_000u32 };
    match ecmd {
        ETHTOOL_GSET => {
            let mut buf = [0u8; 44];
            vfs::vops::slice_copy(&mut buf[0..4], &vfs::vops::u32_to_le(ETHTOOL_GSET));
            vfs::vops::slice_copy(&mut buf[4..8], &vfs::vops::u32_to_le(0x2fu32)); // supported: 10/100/1000baseT + TP + Autoneg
            vfs::vops::slice_copy(&mut buf[8..12], &vfs::vops::u32_to_le(0x2fu32));
            vfs::vops::slice_copy(&mut buf[12..14], &vfs::vops::u16_to_le(speed as u16));
            buf[14] = 1; // DUPLEX_FULL
            buf[18] = 1; // AUTONEG_ENABLE
            if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        ETHTOOL_SSET => { check_net_admin(net)?; Ok(0) }
        ETHTOOL_GDRVINFO => {
            let drv: &[u8] = match i.link_kind {
                LinkKind::Loopback => b"loopback",
                LinkKind::Veth => b"veth",
                LinkKind::Bridge { .. } => b"bridge",
                LinkKind::Vlan { .. } => b"802.1Q VLAN Support",
                LinkKind::Macvlan { .. } => b"macvlan",
                LinkKind::Dummy => b"dummy",
                LinkKind::Sit { .. } => b"sit",
                LinkKind::Ipip { .. } => b"ipip",
                LinkKind::Gre { .. } => b"ip_gre",
                LinkKind::Virtio => b"virtio_net",
                LinkKind::Tun => b"tun",
            };
            let mut buf = [0u8; 196];
            vfs::vops::slice_copy(&mut buf[0..4], &vfs::vops::u32_to_le(ETHTOOL_GDRVINFO));
            let dl = min_usize(drv.len(), 31);
            vfs::vops::slice_copy(&mut buf[4..4 + dl], &drv[..dl]);
            vfs::vops::slice_copy(&mut buf[36..39], b"1.0");
            let iname = i.name();
            let inb = iname.as_str().as_bytes();
            let bl = min_usize(inb.len(), 31);
            vfs::vops::slice_copy(&mut buf[100..100 + bl], &inb[..bl]);
            if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        ETHTOOL_GLINK => {
            let mut buf = [0u8; 8];
            vfs::vops::slice_copy(&mut buf[0..4], &vfs::vops::u32_to_le(ETHTOOL_GLINK));
            vfs::vops::slice_copy(&mut buf[4..8], &vfs::vops::u32_to_le(if i.up() { 1u32 } else { 0 }));
            if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        ETHTOOL_GCOALESCE => {
            let mut buf = [0u8; 104];
            vfs::vops::slice_copy(&mut buf[0..4], &vfs::vops::u32_to_le(ETHTOOL_GCOALESCE));
            vfs::vops::slice_copy(&mut buf[12..16], &vfs::vops::u32_to_le(1u32)); // rx_max_coalesced_frames
            vfs::vops::slice_copy(&mut buf[20..24], &vfs::vops::u32_to_le(1u32)); // tx_max_coalesced_frames
            if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        ETHTOOL_SCOALESCE => { check_net_admin(net)?; Ok(0) }
        ETHTOOL_GSTRINGS => {
            let mut hdr = [0u8; 12];
            if copy_from_user(&mut hdr, uptr).is_err() { return Err(EFAULT); }
            let sset = vfs::vops::u32_from_le([hdr[4], hdr[5], hdr[6], hdr[7]]);
            let req = vfs::vops::u32_from_le([hdr[8], hdr[9], hdr[10], hdr[11]]);
            const FEAT_STRS: [&str; 12] = [
                "tx-tcp-segmentation", "tx-generic-segmentation", "rx-gro",
                "rx-checksum", "tx-checksum-ipv4", "tx-scatter-gather",
                "rx-gro-list", "tx-gso-list", "rx-udp-gro-forwarding",
                "tx-udp-segmentation", "tx-ipxip4-segmentation", "tx-tcp6-segmentation",
            ];
            let avail = if sset == 4 { FEAT_STRS.len() as u32 } else { 0 };
            let n = min_u32(req, avail) as usize;
            vfs::vops::slice_copy(&mut hdr[8..12], &vfs::vops::u32_to_le(avail));
            if copy_to_user(uptr, &hdr).is_err() { return Err(EFAULT); }
            if sset == 4 {
                let mut k: usize = 0;
                while k < n
                    invariant 0 <= k <= n <= 12,
                    decreases n - k,
                {
                    let s = FEAT_STRS[k].as_bytes();
                    let mut slot = [0u8; 32];
                    let l = min_usize(s.len(), 31);
                    vfs::vops::slice_copy(&mut slot[..l], &s[..l]);
                    let Some(dst_u) = uptr.checked_add(12 + (k * 32) as u64) else { return Err(EFAULT); };
                    if copy_to_user(dst_u, &slot).is_err() { return Err(EFAULT); }
                    k += 1;
                }
            }
            Ok(0)
        }
        ETHTOOL_GSSET_INFO => {
            let mut hdr = [0u8; 16];
            if copy_from_user(&mut hdr, uptr).is_err() { return Err(EFAULT); }
            let sset_mask = vfs::vops::u64_from_le([hdr[8], hdr[9], hdr[10], hdr[11], hdr[12], hdr[13], hdr[14], hdr[15]]);
            let out_mask = sset_mask & (1u64 << 4); // ETH_SS_FEATURES
            vfs::vops::slice_copy(&mut hdr[8..16], &vfs::vops::u64_to_le(out_mask));
            if copy_to_user(uptr, &hdr).is_err() { return Err(EFAULT); }
            if out_mask != 0 {
                let Some(u16_ptr) = uptr.checked_add(16) else { return Err(EFAULT); };
                if copy_to_user(u16_ptr, &vfs::vops::u32_to_le(12u32)).is_err() { return Err(EFAULT); }
            }
            Ok(0)
        }
        ETHTOOL_GFEATURES => {
            let mut hdr = [0u8; 8];
            if copy_from_user(&mut hdr, uptr).is_err() { return Err(EFAULT); }
            let sz = vfs::vops::u32_from_le([hdr[4], hdr[5], hdr[6], hdr[7]]);
            let mut avail = 0xfffu32;
            if let Some(d) = matched_virt.as_ref() {
                if d.feats & crate::virtio_net::F_CSUM == 0 { avail &= !(0x18 | 0x01 | 0x800); }
                if d.feats & (crate::virtio_net::F_CSUM | crate::virtio_net::F_HOST_TSO4) != (crate::virtio_net::F_CSUM | crate::virtio_net::F_HOST_TSO4) { avail &= !0x01; }
                if d.feats & (crate::virtio_net::F_CSUM | crate::virtio_net::F_HOST_TSO6) != (crate::virtio_net::F_CSUM | crate::virtio_net::F_HOST_TSO6) { avail &= !0x800; }
            }
            let active = i.offload_flags.load() & avail;
            vfs::vops::slice_copy(&mut hdr[4..8], &vfs::vops::u32_to_le(1u32));
            if copy_to_user(uptr, &hdr).is_err() { return Err(EFAULT); }
            if sz >= 1 {
                let mut blk = [0u8; 16];
                vfs::vops::slice_copy(&mut blk[0..4], &vfs::vops::u32_to_le(avail));
                vfs::vops::slice_copy(&mut blk[4..8], &vfs::vops::u32_to_le(active));
                vfs::vops::slice_copy(&mut blk[8..12], &vfs::vops::u32_to_le(active));
                let Some(u8_ptr) = uptr.checked_add(8) else { return Err(EFAULT); };
                if copy_to_user(u8_ptr, &blk).is_err() { return Err(EFAULT); }
            }
            Ok(0)
        }
        ETHTOOL_SFEATURES => {
            check_net_admin(net)?;
            let mut hdr = [0u8; 8];
            if copy_from_user(&mut hdr, uptr).is_err() { return Err(EFAULT); }
            let sz = vfs::vops::u32_from_le([hdr[4], hdr[5], hdr[6], hdr[7]]);
            if sz >= 1 {
                let mut blk = [0u8; 8];
                let Some(u8_ptr) = uptr.checked_add(8) else { return Err(EFAULT); };
                if copy_from_user(&mut blk, u8_ptr).is_err() { return Err(EFAULT); }
                let valid = vfs::vops::u32_from_le([blk[0], blk[1], blk[2], blk[3]]) & 0xfff;
                let req = vfs::vops::u32_from_le([blk[4], blk[5], blk[6], blk[7]]);
                let mut cur = i.offload_flags.load();
                let mut bit_idx: u32 = 0;
                while bit_idx < 12
                    invariant 0 <= bit_idx <= 12,
                    decreases 12 - bit_idx,
                {
                    let bit = 1u32 << bit_idx;
                    if valid & bit != 0 {
                        cur = iface::ethtool_feature_toggle(cur, bit, (req & bit) != 0);
                    }
                    bit_idx += 1;
                }
                i.offload_flags.store(cur);
            }
            Ok(0)
        }
        ETHTOOL_GCHANNELS => {
            let max_q = match matched_virt.as_ref() { Some(d) => d.queue_pairs as u32, None => 1 };
            let mut buf = [0u8; 40];
            vfs::vops::slice_copy(&mut buf[0..4], &vfs::vops::u32_to_le(ETHTOOL_GCHANNELS));
            vfs::vops::slice_copy(&mut buf[16..20], &vfs::vops::u32_to_le(max_q)); // max_combined
            vfs::vops::slice_copy(&mut buf[36..40], &vfs::vops::u32_to_le(max_q)); // combined_count
            if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
            Ok(0)
        }
        ETHTOOL_GLINKSETTINGS => {
            let mut buf = [0u8; 48];
            if copy_from_user(&mut buf, uptr).is_err() { return Err(EFAULT); }
            let nwords = buf[15] as i8;
            vfs::vops::slice_copy(&mut buf[4..8], &vfs::vops::u32_to_le(speed));
            buf[8] = 1; // DUPLEX_FULL
            buf[11] = 1; // AUTONEG_ENABLE
            if nwords <= 0 {
                buf[15] = (-1i8) as u8;
                if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
            } else {
                buf[15] = 1;
                if copy_to_user(uptr, &buf).is_err() { return Err(EFAULT); }
                let masks = [0x2fu32, 0x2fu32, 0u32];
                let limit: usize = if nwords > 0 { (nwords as usize) * 3 } else { 0 };
                let mut k: usize = 0;
                while k < masks.len()
                    invariant 0 <= k <= 3,
                    decreases 3 - k,
                {
                    if k < limit {
                        let Some(dst_u) = uptr.checked_add(48 + (k * 4) as u64) else { return Err(EFAULT); };
                        if write_val(dst_u, &masks[k]).is_err() { return Err(EFAULT); }
                    }
                    k += 1;
                }
            }
            Ok(0)
        }
        _ => Err(EOPNOTSUPP),
    }
}

fn push_hexip4(out: &mut String, a: u32) {
    vfs::vops::push_hex_u64_padded(out, swap_bytes_u32(a) as u64, 8, true);
}

fn push_hexip6(out: &mut String, a: u128) {
    let b = vfs::vops::u128_to_be(a);
    let mut k: usize = 0;
    while k < 4
        decreases 4 - k,
    {
        let w = vfs::vops::u32_from_le([b[4 * k], b[4 * k + 1], b[4 * k + 2], b[4 * k + 3]]);
        vfs::vops::push_hex_u64_padded(out, w as u64, 8, true);
        k += 1;
    }
}

fn push_proc_addr(out: &mut String, v6: bool, a: u128) {
    if v6 {
        push_hexip6(out, a);
    } else {
        push_hexip4(out, inet::v4_of(a));
    }
}

fn push_dec_space_i64(out: &mut String, v: i64) {
    out.push(' ');
    vfs::vops::push_dec_i64(out, v);
}

fn push_dec_space_u64(out: &mut String, v: u64) {
    out.push(' ');
    vfs::vops::push_dec_u64(out, v);
}

fn proc_net_tcp(net: &ns::NetNs, v6: bool) -> String {
    let fam = if v6 { AF_INET6 } else { AF_INET };
    let mut s = if v6 {
        String::from("  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n")
    } else {
        String::from("  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n")
    };
    let diags = tcp::diag(net);
    let mut idx: usize = 0;
    let mut k: usize = 0;
    while idx < diags.len()
        invariant 0 <= idx <= diags@.len(), k <= idx,
        decreases diags@.len() - idx,
    {
        let d = &diags[idx];
        if d.family == fam {
            let when = if d.timer != 0 { d.expires_ms } else { 0 };
            push_u64_right(&mut s, k as u64, 4);
            s.push_str(": ");
            push_proc_addr(&mut s, v6, d.lip);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, d.lport as u64, 4, true);
            s.push(' ');
            push_proc_addr(&mut s, v6, d.rip);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, d.rport as u64, 4, true);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, d.state as u64, 2, true);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, d.txq as u64, 8, true);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, d.rxq as u64, 8, true);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, d.timer as u64, 2, true);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, when as u64, 8, true);
            s.push_str(" 00000000 ");
            push_u64_right(&mut s, d.uid as u64, 5);
            s.push_str("        0 ");
            vfs::vops::push_dec_u64(&mut s, d.inode as u64);
            s.push('\n');
            k += 1;
        }
        idx += 1;
    }
    s
}

fn proc_net_udp(net: &ns::NetNs, name: &str) -> String {
    let v6 = vfs::vops::str_ends_with(name, "6");
    let fam = if v6 { AF_INET6 } else { AF_INET };
    let proto = if vfs::vops::str_starts_with(name, "udplite") { ip::PROTO_UDPLITE } else { ip::PROTO_UDP };
    let mut s = if v6 {
        String::from("  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode ref pointer drops\n")
    } else {
        String::from("   sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode ref pointer drops\n")
    };
    let diags = udp::diag(net, proto);
    let mut idx: usize = 0;
    let mut k: usize = 0;
    while idx < diags.len()
        invariant 0 <= idx <= diags@.len(), k <= idx,
        decreases diags@.len() - idx,
    {
        let d = &diags[idx];
        if d.family == fam {
            push_u64_right(&mut s, k as u64, 5);
            s.push_str(": ");
            push_proc_addr(&mut s, v6, d.lip);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, d.lport as u64, 4, true);
            s.push(' ');
            push_proc_addr(&mut s, v6, d.rip);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, d.rport as u64, 4, true);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, d.state as u64, 2, true);
            s.push_str(" 00000000:");
            vfs::vops::push_hex_u64_padded(&mut s, d.rxq as u64, 8, true);
            s.push_str(" 00:00000000 00000000 ");
            push_u64_right(&mut s, d.uid as u64, 5);
            s.push_str("        0 ");
            vfs::vops::push_dec_u64(&mut s, d.inode as u64);
            s.push_str(" 2 0000000000000000 0\n");
            k += 1;
        }
        idx += 1;
    }
    s
}

fn proc_net_raw_or_icmp(net: &ns::NetNs, v6: bool, want_ping: bool) -> String {
    let mut s = if v6 {
        String::from("  sl  local_address                         remote_address                        st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n")
    } else {
        String::from("  sl  local_address rem_address   st tx_queue rx_queue tr tm->when retrnsmt   uid  timeout inode\n")
    };
    let rows = raw::table(net, v6);
    let mut idx: usize = 0;
    let mut k: usize = 0;
    while idx < rows.len()
        invariant 0 <= idx <= rows@.len(), k <= idx,
        decreases rows@.len() - idx,
    {
        let (la, ra, proto, rx, uid, ino, pid, is_ping) = rows[idx];
        if is_ping == want_ping {
            push_u64_right(&mut s, k as u64, 4);
            s.push_str(": ");
            push_proc_addr(&mut s, v6, la);
            s.push(':');
            vfs::vops::push_hex_u64_padded(&mut s, if want_ping { pid as u64 } else { proto as u64 }, 4, true);
            s.push(' ');
            push_proc_addr(&mut s, v6, ra);
            s.push_str(":0000 07 00000000:");
            vfs::vops::push_hex_u64_padded(&mut s, rx as u64, 8, true);
            s.push_str(" 00:00000000 00000000 ");
            push_u64_right(&mut s, uid as u64, 5);
            s.push_str("        0 ");
            vfs::vops::push_dec_u64(&mut s, ino as u64);
            s.push('\n');
            k += 1;
        }
        idx += 1;
    }
    s
}

fn push_snmp6_row(out: &mut String, label: &str, v: u64) {
    push_str_left(out, label, 40);
    vfs::vops::push_dec_u64(out, v);
    out.push('\n');
}

/// /proc/net/*, as their C show functions print them, for the reader's
/// network namespace.
fn proc_net_dev(net: &ns::NetNs) -> String {
    let mut s = String::from("Inter-|   Receive                                                |  Transmit\n face |bytes    packets errs drop fifo frame compressed multicast|bytes    packets errs drop fifo colls carrier compressed\n");
    let all = net.all();
    let mut idx: usize = 0;
    while idx < all.len()
        invariant 0 <= idx <= all@.len(),
        decreases all@.len() - idx,
    {
        let i = &all[idx];
        let st = &i.stats;
        let nm = i.name();
        push_str_right(&mut s, nm.as_str(), 6);
        s.push_str(": ");
        push_u64_right(&mut s, st.rx_bytes.load(), 7);
        s.push(' ');
        push_u64_right(&mut s, st.rx_packets.load(), 7);
        s.push(' ');
        push_u64_right(&mut s, st.rx_errors.load(), 4);
        s.push(' ');
        push_u64_right(&mut s, st.rx_dropped.load(), 4);
        s.push_str("    0     0          0         0 ");
        push_u64_right(&mut s, st.tx_bytes.load(), 8);
        s.push(' ');
        push_u64_right(&mut s, st.tx_packets.load(), 7);
        s.push(' ');
        push_u64_right(&mut s, st.tx_errors.load(), 4);
        s.push(' ');
        push_u64_right(&mut s, st.tx_dropped.load(), 4);
        s.push_str("    0     0       0          0\n");
        idx += 1;
    }
    s
}

fn proc_net_route(net: &ns::NetNs) -> String {
    let mut s = String::from("Iface\tDestination\tGateway \tFlags\tRefCnt\tUse\tMetric\tMask\t\tMTU\tWindow\tIRTT\n");
    let rts = net.routes();
    let mut idx: usize = 0;
    while idx < rts.len()
        invariant 0 <= idx <= rts@.len(),
        decreases rts@.len() - idx,
    {
        let r = &rts[idx];
        let n = match net.by_index(r.ifindex) { Some(i) => i.name(), None => String::from("?") };
        let fl = 1u64 | if r.gw != 0 { 2 } else { 0 } | if r.prefix == 32 { 4 } else { 0 };
        s.push_str(n.as_str());
        s.push('\t');
        push_hexip4(&mut s, r.dst);
        s.push('\t');
        push_hexip4(&mut s, r.gw);
        s.push('\t');
        vfs::vops::push_hex_u64_padded(&mut s, fl, 4, true);
        s.push_str("\t0\t0\t");
        vfs::vops::push_dec_u64(&mut s, r.metric as u64);
        s.push('\t');
        push_hexip4(&mut s, iface::mask(r.prefix));
        s.push('\t');
        vfs::vops::push_dec_u64(&mut s, r.mtu as u64);
        s.push_str("\t0\t0\n");
        idx += 1;
    }
    s
}

fn proc_net_if_inet6(net: &ns::NetNs) -> String {
    let mut s = String::new();
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        invariant 0 <= ii <= all@.len(),
        decreases all@.len() - ii,
    {
        let i = &all[ii];
        let nm = i.name();
        let metas = i.addrs6_meta.lock_irqsave().clone();
        let addrs6_g = i.addrs6.lock_irqsave();
        let addrs6 = addrs6_g.borrow();
        let a6_len = addrs6.len();
        let mut ai: usize = 0;
        while ai < a6_len
            invariant 0 <= ai <= a6_len == addrs6@.len(),
            decreases a6_len - ai,
        {
            let (a, p) = addrs6[ai];
            let scope: u64 = if a == iface::LOOP6 { 0x10 } else if a >> 118 == 0x3fa { 0x20 } else { 0 };
            let mut fl: u32 = 0x80;
            let mut mi: usize = 0;
            while mi < metas.len()
                invariant 0 <= mi <= metas@.len(),
                decreases metas@.len() - mi,
            {
                if metas[mi].addr == a && metas[mi].prefix == p {
                    fl = metas[mi].flags;
                    break;
                }
                mi += 1;
            }
            push_u128_hex32(&mut s, a);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, i.index as u64, 2, false);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, p as u64, 2, false);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, scope, 2, false);
            s.push(' ');
            vfs::vops::push_hex_u64_padded(&mut s, fl as u64, 2, false);
            s.push(' ');
            push_str_right(&mut s, nm.as_str(), 8);
            s.push('\n');
            ai += 1;
        }
        ii += 1;
    }
    s
}

fn proc_net_ipv6_route(net: &ns::NetNs) -> String {
    let mut s = String::new();
    let rts = net.routes6();
    let mut idx: usize = 0;
    while idx < rts.len()
        invariant 0 <= idx <= rts@.len(),
        decreases rts@.len() - idx,
    {
        let r = &rts[idx];
        let n = match net.by_index(r.ifindex) { Some(i) => i.name(), None => String::from("?") };
        let fl: u64 = 1 | if r.gw != 0 { 2 } else { 0 };
        push_u128_hex32(&mut s, r.dst);
        s.push(' ');
        vfs::vops::push_hex_u64_padded(&mut s, r.prefix as u64, 2, false);
        s.push_str(" 00000000000000000000000000000000 00 ");
        push_u128_hex32(&mut s, r.gw);
        s.push(' ');
        vfs::vops::push_hex_u64_padded(&mut s, r.metric as u64, 8, false);
        s.push_str(" 00000000 00000000 ");
        vfs::vops::push_hex_u64_padded(&mut s, fl, 8, false);
        s.push(' ');
        push_str_right(&mut s, n.as_str(), 8);
        s.push('\n');
        idx += 1;
    }
    s
}

fn proc_net_arp(net: &ns::NetNs) -> String {
    let mut s = String::from("IP address       HW type     Flags       HW address            Mask     Device\n");
    let ents = ip::arp_entries_ns(net);
    let mut idx: usize = 0;
    while idx < ents.len()
        invariant 0 <= idx <= ents@.len(),
        decreases ents@.len() - idx,
    {
        let (a, m, ifidx, st) = ents[idx];
        let fl: u64 = 0x2 | if st & 0x80 != 0 { 0x4 } else { 0 };
        let dev = match net.by_index(ifidx) { Some(i) => i.name(), None => String::from("?") };
        let mut mac_s = String::new();
        vfs::vops::push_mac(&mut mac_s, m);
        let mut ip_s = String::new();
        vfs::vops::push_ipv4(&mut ip_s, vfs::vops::u32_to_be(a));
        let mut fl_s = String::new();
        vfs::vops::push_hex_u64(&mut fl_s, fl);
        push_str_left(&mut s, ip_s.as_str(), 16);
        s.push_str(" 0x1         0x");
        push_str_left(&mut s, fl_s.as_str(), 8);
        s.push_str("  ");
        s.push_str(mac_s.as_str());
        s.push_str("     *        ");
        s.push_str(dev.as_str());
        s.push('\n');
        idx += 1;
    }
    s
}

fn proc_net_igmp(net: &ns::NetNs) -> String {
    let mut s = String::from("Idx\tDevice    : Count Querier\tGroup    Users Timer\tReporter\n");
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        invariant 0 <= ii <= all@.len(),
        decreases all@.len() - ii,
    {
        let i = &all[ii];
        let mcs = i.mc4.lock_irqsave().clone();
        if !(mcs.is_empty() && !i.up()) {
            let nm = i.name();
            vfs::vops::push_dec_u64(&mut s, i.index as u64);
            s.push('\t');
            push_str_left(&mut s, nm.as_str(), 10);
            s.push_str(": ");
            push_u64_right(&mut s, mcs.len() as u64, 5);
            s.push_str(" V3\n");
            let mut mi: usize = 0;
            while mi < mcs.len()
                invariant 0 <= mi <= mcs@.len(),
                decreases mcs@.len() - mi,
            {
                let (g, cnt) = mcs[mi];
                s.push_str("\t\t\t\t");
                push_hexip4(&mut s, g);
                s.push(' ');
                push_u64_right(&mut s, cnt as u64, 5);
                s.push_str(" 0:00000000\t\t0\n");
                mi += 1;
            }
        }
        ii += 1;
    }
    s
}

fn proc_net_igmp6(net: &ns::NetNs) -> String {
    let mut s = String::new();
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        invariant 0 <= ii <= all@.len(),
        decreases all@.len() - ii,
    {
        let i = &all[ii];
        let nm = i.name();
        let mut rows: Vec<(u128, u32)> = i.mc6.lock_irqsave().clone();
        {
            let addrs6_g = i.addrs6.lock_irqsave();
            let addrs6 = addrs6_g.borrow();
            let a6_len = addrs6.len();
            let mut ai: usize = 0;
            while ai < a6_len
                invariant 0 <= ai <= a6_len == addrs6@.len(),
                decreases a6_len - ai,
            {
                let sn = ipv6::solicited_node(addrs6[ai].0);
                let mut found = false;
                let mut ri: usize = 0;
                while ri < rows.len()
                    invariant 0 <= ri <= rows@.len(),
                    decreases rows@.len() - ri,
                {
                    if rows[ri].0 == sn { found = true; break; }
                    ri += 1;
                }
                if !found { rows.push((sn, 1)); }
                ai += 1;
            }
        }
        let mut ri: usize = 0;
        while ri < rows.len()
            invariant 0 <= ri <= rows@.len(),
            decreases rows@.len() - ri,
        {
            let (g, cnt) = rows[ri];
            push_u64_left(&mut s, i.index as u64, 4);
            s.push(' ');
            push_str_left(&mut s, nm.as_str(), 15);
            s.push(' ');
            push_u128_hex32(&mut s, g);
            s.push(' ');
            push_u64_right(&mut s, cnt as u64, 5);
            s.push_str(" 00000004 0\n");
            ri += 1;
        }
        ii += 1;
    }
    s
}

fn proc_net_dev_mcast(net: &ns::NetNs) -> String {
    let mut s = String::new();
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        invariant 0 <= ii <= all@.len(),
        decreases all@.len() - ii,
    {
        let i = &all[ii];
        let nm = i.name();
        let macs = i.dev_mcast_macs();
        let mut mi: usize = 0;
        while mi < macs.len()
            invariant 0 <= mi <= macs@.len(),
            decreases macs@.len() - mi,
        {
            let m = macs[mi];
            push_u64_left(&mut s, i.index as u64, 4);
            s.push(' ');
            push_str_left(&mut s, nm.as_str(), 15);
            s.push_str(" 1     0     ");
            let mut bi: usize = 0;
            while bi < 6
                invariant 0 <= bi <= 6,
                decreases 6usize - bi,
            {
                vfs::vops::push_hex_u64_padded(&mut s, m[bi] as u64, 2, false);
                bi += 1;
            }
            s.push('\n');
            mi += 1;
        }
        ii += 1;
    }
    s
}

fn proc_net_vlan_config(net: &ns::NetNs) -> String {
    let mut s = String::from("VLAN Dev name\t | VLAN ID\nName-Type: VLAN_NAME_TYPE_RAW_PLUS_VID_NO_PAD\n");
    let all = net.all();
    let mut ii: usize = 0;
    while ii < all.len()
        invariant 0 <= ii <= all@.len(),
        decreases all@.len() - ii,
    {
        let i = &all[ii];
        if let iface::LinkKind::Vlan { vid, .. } = i.link_kind {
            let par = match i.parent.lock_irqsave().as_ref() {
                Some(w) => match w.upgrade() { Some(p) => p.name(), None => String::from("?") },
                None => String::from("?"),
            };
            let nm = i.name();
            push_str_left(&mut s, nm.as_str(), 15);
            s.push_str("| ");
            push_u64_left(&mut s, vid as u64, 4);
            s.push_str("| ");
            s.push_str(par.as_str());
            s.push('\n');
        }
        ii += 1;
    }
    s
}

fn proc_net_unix(net: &ns::NetNs) -> String {
    let mut s = String::from("Num       RefCount Protocol Flags    Type St Inode Path\n");
    let tbl = unix::table(net);
    let mut k: usize = 0;
    while k < tbl.len()
        invariant 0 <= k <= tbl@.len(),
        decreases tbl@.len() - k,
    {
        let (refcnt, flags, ty, ino, ref path) = tbl[k];
        let (st, p): (u32, &str) = if vfs::vops::str_eq(path.as_str(), "1") {
            (1u32, "")
        } else if vfs::vops::str_eq(path.as_str(), "3") {
            (3u32, "")
        } else {
            (1u32, path.as_str())
        };
        let prod = ino.wrapping_mul(16);
        let slot_addr = if prod > (k as u64) { prod } else { k as u64 };
        vfs::vops::push_hex_u64_padded(&mut s, slot_addr, 16, false);
        s.push_str(": ");
        vfs::vops::push_hex_u64_padded(&mut s, refcnt as u64, 8, true);
        s.push_str(" 00000000 ");
        vfs::vops::push_hex_u64_padded(&mut s, flags as u64, 8, true);
        s.push(' ');
        vfs::vops::push_hex_u64_padded(&mut s, ty as u64, 4, true);
        s.push(' ');
        vfs::vops::push_hex_u64_padded(&mut s, st as u64, 2, true);
        s.push(' ');
        push_u64_right(&mut s, ino, 5);
        if !p.is_empty() {
            s.push(' ');
            s.push_str(p);
        }
        s.push('\n');
        k += 1;
    }
    s
}

pub fn proc_net(name: &str) -> String {
    let net = crate::nsproxy::current().net;
    let nb = name.as_bytes();
    if vfs::vops::bytes_eq(nb, b"dev") { return proc_net_dev(&net); }
    if vfs::vops::bytes_eq(nb, b"route") { return proc_net_route(&net); }
    if vfs::vops::bytes_eq(nb, b"tcp") || vfs::vops::bytes_eq(nb, b"tcp6") {
        return proc_net_tcp(&net, vfs::vops::bytes_eq(nb, b"tcp6"));
    }
    if vfs::vops::bytes_eq(nb, b"udp") || vfs::vops::bytes_eq(nb, b"udp6")
        || vfs::vops::bytes_eq(nb, b"udplite") || vfs::vops::bytes_eq(nb, b"udplite6") {
        return proc_net_udp(&net, name);
    }
    if vfs::vops::bytes_eq(nb, b"raw") || vfs::vops::bytes_eq(nb, b"raw6") {
        return proc_net_raw_or_icmp(&net, vfs::vops::bytes_eq(nb, b"raw6"), false);
    }
    if vfs::vops::bytes_eq(nb, b"icmp") || vfs::vops::bytes_eq(nb, b"icmp6") {
        return proc_net_raw_or_icmp(&net, vfs::vops::bytes_eq(nb, b"icmp6"), true);
    }
    if vfs::vops::bytes_eq(nb, b"xfrm_stat") { return xfrm::format_proc_net_xfrm_stat(); }
    if vfs::vops::bytes_eq(nb, b"if_inet6") { return proc_net_if_inet6(&net); }
    if vfs::vops::bytes_eq(nb, b"ipv6_route") { return proc_net_ipv6_route(&net); }
    if vfs::vops::bytes_eq(nb, b"arp") { return proc_net_arp(&net); }
    if vfs::vops::bytes_eq(nb, b"igmp") { return proc_net_igmp(&net); }
    if vfs::vops::bytes_eq(nb, b"igmp6") { return proc_net_igmp6(&net); }
    if vfs::vops::bytes_eq(nb, b"dev_mcast") { return proc_net_dev_mcast(&net); }
    if vfs::vops::bytes_eq(nb, b"snmp") {
        let st = &net.snmp;
        let tcps = tcp::diag(&net);
        let mut curr_estab: u64 = 0;
        let mut ti: usize = 0;
        while ti < tcps.len()
            invariant 0 <= ti <= tcps@.len(), curr_estab <= ti as u64,
            decreases tcps@.len() - ti,
        {
            if tcps[ti].state == 1 || tcps[ti].state == 8 { curr_estab += 1; }
            ti += 1;
        }
        let mut s = String::from("Ip: Forwarding DefaultTTL InReceives InHdrErrors InAddrErrors ForwDatagrams InUnknownProtos InDiscards InDelivers OutRequests OutDiscards OutNoRoutes ReasmTimeout ReasmReqds ReasmOKs ReasmFails FragOKs FragFails FragCreates\nIp:");
        push_dec_space_i64(&mut s, if net.sysctl.ip_forward.load() != 0 { 1 } else { 2 });
        push_dec_space_i64(&mut s, net.sysctl.ip_default_ttl.load() as i64);
        push_dec_space_u64(&mut s, st.ip_in_receives.load());
        push_dec_space_u64(&mut s, st.ip_in_hdr_errors.load());
        push_dec_space_u64(&mut s, st.ip_in_addr_errors.load());
        push_dec_space_u64(&mut s, st.ip_forw_datagrams.load());
        push_dec_space_u64(&mut s, st.ip_in_unknown_protos.load());
        push_dec_space_u64(&mut s, st.ip_in_discards.load());
        push_dec_space_u64(&mut s, st.ip_in_delivers.load());
        push_dec_space_u64(&mut s, st.ip_out_requests.load());
        push_dec_space_u64(&mut s, st.ip_out_discards.load());
        push_dec_space_u64(&mut s, st.ip_out_no_routes.load());
        push_dec_space_u64(&mut s, st.ip_reasm_timeout.load());
        push_dec_space_u64(&mut s, st.ip_reasm_reqds.load());
        push_dec_space_u64(&mut s, st.ip_reasm_oks.load());
        push_dec_space_u64(&mut s, st.ip_reasm_fails.load());
        push_dec_space_u64(&mut s, st.ip_frag_oks.load());
        push_dec_space_u64(&mut s, st.ip_frag_fails.load());
        push_dec_space_u64(&mut s, st.ip_frag_creates.load());
        s.push_str("\nIcmp: InMsgs InErrors InCsumErrors InDestUnreachs InTimeExcds InParmProbs InSrcQuenchs InRedirects InEchos InEchoReps InTimestamps InTimestampReps InAddrMasks InAddrMaskReps OutMsgs OutErrors OutDestUnreachs OutTimeExcds OutParmProbs OutSrcQuenchs OutRedirects OutEchos OutEchoReps OutTimestamps OutTimestampReps OutAddrMasks OutAddrMaskReps\nIcmp:");
        push_dec_space_u64(&mut s, st.icmp_in_msgs.load());
        push_dec_space_u64(&mut s, st.icmp_in_errors.load());
        s.push_str(" 0");
        push_dec_space_u64(&mut s, st.icmp_in_dest_unreachs.load());
        push_dec_space_u64(&mut s, st.icmp_in_time_excds.load());
        s.push_str(" 0 0");
        push_dec_space_u64(&mut s, st.icmp_in_redirects.load());
        push_dec_space_u64(&mut s, st.icmp_in_echos.load());
        push_dec_space_u64(&mut s, st.icmp_in_echo_reps.load());
        s.push_str(" 0 0 0 0");
        push_dec_space_u64(&mut s, st.icmp_out_msgs.load());
        s.push_str(" 0");
        push_dec_space_u64(&mut s, st.icmp_out_dest_unreachs.load());
        push_dec_space_u64(&mut s, st.icmp_out_time_excds.load());
        s.push_str(" 0 0 0");
        push_dec_space_u64(&mut s, st.icmp_out_echos.load());
        push_dec_space_u64(&mut s, st.icmp_out_echo_reps.load());
        s.push_str(" 0 0 0 0\nIcmpMsg:\nTcp: RtoAlgorithm RtoMin RtoMax MaxConn ActiveOpens PassiveOpens AttemptFails EstabResets CurrEstab InSegs OutSegs RetransSegs InErrs OutRsts InCsumErrors\nTcp: 1 200 120000 -1");
        push_dec_space_u64(&mut s, st.tcp_active_opens.load());
        push_dec_space_u64(&mut s, st.tcp_passive_opens.load());
        push_dec_space_u64(&mut s, st.tcp_attempt_fails.load());
        push_dec_space_u64(&mut s, st.tcp_estab_resets.load());
        push_dec_space_u64(&mut s, curr_estab);
        push_dec_space_u64(&mut s, st.tcp_in_segs.load());
        push_dec_space_u64(&mut s, st.tcp_out_segs.load());
        push_dec_space_u64(&mut s, st.tcp_retrans_segs.load());
        push_dec_space_u64(&mut s, st.tcp_in_errs.load());
        push_dec_space_u64(&mut s, st.tcp_out_rsts.load());
        push_dec_space_u64(&mut s, st.tcp_in_csum_errors.load());
        s.push_str("\nUdp: InDatagrams NoPorts InErrors OutDatagrams RcvbufErrors SndbufErrors InCsumErrors IgnoredMulti MemErrors\nUdp:");
        push_dec_space_u64(&mut s, st.udp_in_datagrams.load());
        push_dec_space_u64(&mut s, st.udp_no_ports.load());
        push_dec_space_u64(&mut s, st.udp_in_errors.load());
        push_dec_space_u64(&mut s, st.udp_out_datagrams.load());
        push_dec_space_u64(&mut s, st.udp_rcvbuf_errors.load());
        s.push_str(" 0");
        push_dec_space_u64(&mut s, st.udp_csum_errors.load());
        s.push_str(" 0 0\nUdpLite: InDatagrams NoPorts InErrors OutDatagrams RcvbufErrors SndbufErrors InCsumErrors IgnoredMulti MemErrors\nUdpLite: 0 0 0 0 0 0 0 0 0\n");
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"netstat") {
        let st = &net.snmp;
        let all = net.all();
        let mut rxb: u64 = 0;
        let mut txb: u64 = 0;
        let mut ii: usize = 0;
        while ii < all.len()
            invariant 0 <= ii <= all@.len(),
            decreases all@.len() - ii,
        {
            rxb = rxb.saturating_add(all[ii].stats.rx_bytes.load());
            txb = txb.saturating_add(all[ii].stats.tx_bytes.load());
            ii += 1;
        }
        let mut s = String::from("TcpExt: SyncookiesSent SyncookiesRecv SyncookiesFailed EmbryonicRsts PruneCalled RcvPruned OfoPruned OutOfWindowIcmps LockDroppedIcmps ArpFilter TW TWRecycled TWKilled PAWSActive PAWSEstab DelayedACKs DelayedACKLocked DelayedACKLost ListenOverflows ListenDrops TCPHPHits TCPPureAcks TCPHPAcks TCPRenoRecovery TCPSackRecovery TCPSACKReneging TCPSACKReorder TCPRenoReorder TCPTSReorder TCPFullUndo TCPPartialUndo TCPDSACKUndo TCPLossUndo TCPLostRetransmit TCPRenoFailures TCPSackFailures TCPLossFailures TCPFastRetrans TCPSlowStartRetrans TCPTimeouts\nTcpExt: 0 0 0 0 0 0 0 0 0 0 0 0 0 0");
        push_dec_space_u64(&mut s, st.tcp_paws_estab.load());
        push_dec_space_u64(&mut s, st.tcp_delayed_acks.load());
        s.push_str(" 0 0");
        push_dec_space_u64(&mut s, st.tcp_listen_overflows.load());
        push_dec_space_u64(&mut s, st.tcp_listen_drops.load());
        s.push_str(" 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0");
        push_dec_space_u64(&mut s, st.tcp_fast_retrans.load());
        s.push_str(" 0");
        push_dec_space_u64(&mut s, st.tcp_timeouts.load());
        s.push_str("\nIpExt: InNoRoutes InTruncatedPkts InMcastPkts OutMcastPkts InBcastPkts OutBcastPkts InOctets OutOctets InMcastOctets OutMcastOctets InBcastOctets OutBcastOctets\nIpExt:");
        push_dec_space_u64(&mut s, st.ip_out_no_routes.load());
        s.push_str(" 0 0 0 0 0");
        push_dec_space_u64(&mut s, rxb);
        push_dec_space_u64(&mut s, txb);
        s.push_str(" 0 0 0 0\n");
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"snmp6") {
        let st = &net.snmp;
        let mut s = String::new();
        push_snmp6_row(&mut s, "Ip6InReceives", st.ip6_in_receives.load());
        push_snmp6_row(&mut s, "Ip6InHdrErrors", st.ip6_in_hdr_errors.load());
        push_snmp6_row(&mut s, "Ip6InTooBigErrors", st.ip6_in_too_big_errors.load());
        push_snmp6_row(&mut s, "Ip6InNoRoutes", st.ip6_in_no_routes.load());
        push_snmp6_row(&mut s, "Ip6InAddrErrors", st.ip6_in_addr_errors.load());
        push_snmp6_row(&mut s, "Ip6InUnknownProtos", st.ip6_in_unknown_protos.load());
        push_snmp6_row(&mut s, "Ip6InTruncatedPkts", 0);
        push_snmp6_row(&mut s, "Ip6InDiscards", st.ip6_in_discards.load());
        push_snmp6_row(&mut s, "Ip6InDelivers", st.ip6_in_delivers.load());
        push_snmp6_row(&mut s, "Ip6OutForwDatagrams", st.ip6_out_forw_datagrams.load());
        push_snmp6_row(&mut s, "Ip6OutRequests", st.ip6_out_requests.load());
        push_snmp6_row(&mut s, "Ip6OutDiscards", st.ip6_out_discards.load());
        push_snmp6_row(&mut s, "Ip6OutNoRoutes", st.ip6_out_no_routes.load());
        push_snmp6_row(&mut s, "Ip6ReasmTimeout", st.ip6_reasm_timeout.load());
        push_snmp6_row(&mut s, "Ip6ReasmReqds", st.ip6_reasm_reqds.load());
        push_snmp6_row(&mut s, "Ip6ReasmOKs", st.ip6_reasm_oks.load());
        push_snmp6_row(&mut s, "Ip6ReasmFails", st.ip6_reasm_fails.load());
        push_snmp6_row(&mut s, "Ip6FragOKs", st.ip6_frag_oks.load());
        push_snmp6_row(&mut s, "Ip6FragFails", st.ip6_frag_fails.load());
        push_snmp6_row(&mut s, "Ip6FragCreates", st.ip6_frag_creates.load());
        push_snmp6_row(&mut s, "Ip6InMcastPkts", st.ip6_in_mcast_pkts.load());
        push_snmp6_row(&mut s, "Ip6OutMcastPkts", st.ip6_out_mcast_pkts.load());
        push_snmp6_row(&mut s, "Icmp6InMsgs", st.icmp6_in_msgs.load());
        push_snmp6_row(&mut s, "Icmp6InErrors", st.icmp6_in_errors.load());
        push_snmp6_row(&mut s, "Icmp6OutMsgs", st.icmp6_out_msgs.load());
        push_snmp6_row(&mut s, "Icmp6InTimeExcds", st.icmp6_in_time_excds.load());
        push_snmp6_row(&mut s, "Icmp6OutTimeExcds", st.icmp6_out_time_excds.load());
        push_snmp6_row(&mut s, "Icmp6InPktTooBigs", st.icmp6_in_pkt_too_bigs.load());
        push_snmp6_row(&mut s, "Icmp6OutPktTooBigs", st.icmp6_out_pkt_too_bigs.load());
        push_snmp6_row(&mut s, "Icmp6InEchos", st.icmp6_in_echos.load());
        push_snmp6_row(&mut s, "Icmp6InEchoReplies", st.icmp6_in_echo_reps.load());
        push_snmp6_row(&mut s, "Icmp6OutEchos", st.icmp6_out_echos.load());
        push_snmp6_row(&mut s, "Icmp6OutEchoReplies", st.icmp6_out_echo_reps.load());
        push_snmp6_row(&mut s, "Udp6InDatagrams", st.udp6_in_datagrams.load());
        push_snmp6_row(&mut s, "Udp6NoPorts", st.udp6_no_ports.load());
        push_snmp6_row(&mut s, "Udp6InErrors", st.udp6_in_errors.load());
        push_snmp6_row(&mut s, "Udp6OutDatagrams", st.udp6_out_datagrams.load());
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"sockstat") {
        let tcps = tcp::diag(&net);
        let mut tcp_tw: u64 = 0;
        let mut tcp4_inuse: u64 = 0;
        let mut tcp_alloc: u64 = 0;
        let mut ti: usize = 0;
        while ti < tcps.len()
            invariant
                0 <= ti <= tcps@.len(),
                tcp_tw <= ti as u64,
                tcp_alloc <= ti as u64,
                tcp4_inuse <= ti as u64,
            decreases tcps@.len() - ti,
        {
            if tcps[ti].state == 6 {
                tcp_tw += 1;
            } else {
                tcp_alloc += 1;
                if tcps[ti].family == AF_INET { tcp4_inuse += 1; }
            }
            ti += 1;
        }
        let udps = udp::diag(&net, ip::PROTO_UDP);
        let mut udp4: u64 = 0;
        let mut ui: usize = 0;
        while ui < udps.len()
            invariant 0 <= ui <= udps@.len(), udp4 <= ui as u64,
            decreases udps@.len() - ui,
        {
            if udps[ui].family == AF_INET { udp4 += 1; }
            ui += 1;
        }
        let raws = raw::table(&net, false);
        let mut raw4: u64 = 0;
        let mut ri: usize = 0;
        while ri < raws.len()
            invariant 0 <= ri <= raws@.len(), raw4 <= ri as u64,
            decreases raws@.len() - ri,
        {
            if !raws[ri].7 { raw4 += 1; }
            ri += 1;
        }
        let used = tcp_alloc.saturating_add(udp4).saturating_add(raw4);
        let mut s = String::from("sockets: used ");
        vfs::vops::push_dec_u64(&mut s, used);
        s.push_str("\nTCP: inuse ");
        vfs::vops::push_dec_u64(&mut s, tcp4_inuse);
        s.push_str(" orphan 0 tw ");
        vfs::vops::push_dec_u64(&mut s, tcp_tw);
        s.push_str(" alloc ");
        vfs::vops::push_dec_u64(&mut s, tcp_alloc);
        s.push_str(" mem 0\nUDP: inuse ");
        vfs::vops::push_dec_u64(&mut s, udp4);
        s.push_str(" mem 0\nRAW: inuse ");
        vfs::vops::push_dec_u64(&mut s, raw4);
        s.push_str("\nFRAG: inuse 0 memory 0\n");
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"sockstat6") {
        let tcps = tcp::diag(&net);
        let mut tcp6_inuse: u64 = 0;
        let mut ti: usize = 0;
        while ti < tcps.len()
            invariant 0 <= ti <= tcps@.len(), tcp6_inuse <= ti as u64,
            decreases tcps@.len() - ti,
        {
            if tcps[ti].family == AF_INET6 && tcps[ti].state != 6 { tcp6_inuse += 1; }
            ti += 1;
        }
        let udps = udp::diag(&net, ip::PROTO_UDP);
        let mut udp6: u64 = 0;
        let mut ui: usize = 0;
        while ui < udps.len()
            invariant 0 <= ui <= udps@.len(), udp6 <= ui as u64,
            decreases udps@.len() - ui,
        {
            if udps[ui].family == AF_INET6 { udp6 += 1; }
            ui += 1;
        }
        let raws = raw::table(&net, true);
        let mut raw6: u64 = 0;
        let mut ri: usize = 0;
        while ri < raws.len()
            invariant 0 <= ri <= raws@.len(), raw6 <= ri as u64,
            decreases raws@.len() - ri,
        {
            if !raws[ri].7 { raw6 += 1; }
            ri += 1;
        }
        let mut s = String::from("TCP6: inuse ");
        vfs::vops::push_dec_u64(&mut s, tcp6_inuse);
        s.push_str("\nUDP6: inuse ");
        vfs::vops::push_dec_u64(&mut s, udp6);
        s.push_str("\nRAW6: inuse ");
        vfs::vops::push_dec_u64(&mut s, raw6);
        s.push_str("\nFRAG6: inuse 0 memory 0\n");
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"protocols") {
        let tcps = tcp::diag(&net);
        let mut tcp6_n: u64 = 0;
        let mut tcp4_n: u64 = 0;
        let mut ti: usize = 0;
        while ti < tcps.len()
            invariant
                0 <= ti <= tcps@.len(),
                tcp6_n <= ti as u64,
                tcp4_n <= ti as u64,
            decreases tcps@.len() - ti,
        {
            if tcps[ti].family == AF_INET6 { tcp6_n += 1; }
            else if tcps[ti].family == AF_INET { tcp4_n += 1; }
            ti += 1;
        }
        let udps = udp::diag(&net, ip::PROTO_UDP);
        let mut udp6_n: u64 = 0;
        let mut udp4_n: u64 = 0;
        let mut ui: usize = 0;
        while ui < udps.len()
            invariant
                0 <= ui <= udps@.len(),
                udp6_n <= ui as u64,
                udp4_n <= ui as u64,
            decreases udps@.len() - ui,
        {
            if udps[ui].family == AF_INET6 { udp6_n += 1; }
            else if udps[ui].family == AF_INET { udp4_n += 1; }
            ui += 1;
        }
        let raws4 = raw::table(&net, false);
        let raws6 = raw::table(&net, true);
        let mut raw_n: u64 = 0;
        let mut ri: usize = 0;
        while ri < raws4.len()
            invariant 0 <= ri <= raws4@.len(), raw_n <= ri as u64,
            decreases raws4@.len() - ri,
        {
            if !raws4[ri].7 { raw_n += 1; }
            ri += 1;
        }
        ri = 0;
        while ri < raws6.len()
            invariant 0 <= ri <= raws6@.len(), (raw_n as int) <= raws4@.len() + (ri as int),
            decreases raws6@.len() - ri,
        {
            if !raws6[ri].7 { raw_n = raw_n.saturating_add(1); }
            ri += 1;
        }
        let udplite_n = udp::diag(&net, ip::PROTO_UDPLITE).len() as u64;
        let unix_n = unix::table(&net).len() as u64;
        let mut s = String::from("protocol  size sockets  memory press maxhdr  slab module     cl co di ac io in de sh ss gs se re sp bi br ha uh gp em\nPACKET     1536      0      -1   NI       0   no   kernel      n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n\nUDPv6      1152 ");
        push_u64_right(&mut s, udp6_n, 6);
        s.push_str("      -1   NI       0   yes  kernel      y  y  y  n  y  y  y  n  y  y  y  y  y  n  n  y  y  y  n\nTCPv6      2432 ");
        push_u64_right(&mut s, tcp6_n, 6);
        s.push_str("      -1   no     320   yes  kernel      y  y  y  y  y  y  y  y  y  y  y  y  y  n  y  y  y  y  y\nUNIX       1024 ");
        push_u64_right(&mut s, unix_n, 6);
        s.push_str("      -1   NI       0   yes  kernel      n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n\nUDP        1024 ");
        push_u64_right(&mut s, udp4_n, 6);
        s.push_str("      -1   NI       0   yes  kernel      y  y  y  n  y  y  y  n  y  y  y  y  y  n  n  y  y  y  n\nTCP        2048 ");
        push_u64_right(&mut s, tcp4_n, 6);
        s.push_str("      -1   no     320   yes  kernel      y  y  y  y  y  y  y  y  y  y  y  y  y  n  y  y  y  y  y\nRAW        1024 ");
        push_u64_right(&mut s, raw_n, 6);
        s.push_str("      -1   NI       0   yes  kernel      y  y  y  n  y  y  y  n  y  y  y  y  n  y  y  y  y  n  n\nUDPLITE    1024 ");
        push_u64_right(&mut s, udplite_n, 6);
        s.push_str("      -1   NI       0   yes  kernel      y  y  y  n  y  y  y  n  y  y  y  y  y  n  n  y  y  y  n\nNETLINK    1024      0      -1   NI       0   no   kernel      n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n\nAF_VSOCK   1024      0      -1   NI       0   no   kernel      n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n  n\n");
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"ip6_flowlabel") {
        let now = crate::time::now_ns();
        let mut fls_lock = net.flowlabels.lock_irqsave();
        let fls = fls_lock.borrow_mut();
        {
            let old = vfs::vops::mem_replace(fls, Vec::new());
            let mut k: usize = 0;
            while k < old.len()
                invariant 0 <= k <= old@.len(),
                decreases old@.len() - k,
            {
                let e = old[k];
                if e.refcnt > 0 || (e.linger_until_ns > now && e.expires_ns > now) {
                    fls.push(e);
                }
                k += 1;
            }
        }
        let mut s = String::from("Label S Owner  Users  Linger Expires  Dst                              Opt\n");
        let mut fi: usize = 0;
        while fi < fls.len()
            invariant 0 <= fi <= fls@.len(),
            decreases fls@.len() - fi,
        {
            let e = &fls[fi];
            let exp_s = e.expires_ns.saturating_sub(now) / 1_000_000_000;
            let ling_raw = e.linger_until_ns.saturating_sub(now) / 1_000_000_000;
            let ling_s = if ling_raw < 60 { ling_raw } else { 60 };
            vfs::vops::push_hex_u64_padded(&mut s, e.label as u64, 5, false);
            s.push(' ');
            vfs::vops::push_dec_u64(&mut s, e.share as u64);
            s.push(' ');
            push_u64_left(&mut s, e.uid as u64, 6);
            s.push(' ');
            push_u64_left(&mut s, e.refcnt as u64, 6);
            s.push(' ');
            push_u64_left(&mut s, ling_s, 6);
            s.push(' ');
            push_u64_left(&mut s, exp_s, 8);
            s.push(' ');
            push_u128_hex32(&mut s, e.dst);
            s.push_str(" 0\n");
            fi += 1;
        }
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"mcfilter") {
        let mut s = String::from("Idx Device        MCA        SRC    INC    EXC\n");
        let all = net.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant 0 <= ii <= all@.len(),
            decreases all@.len() - ii,
        {
            let i = &all[ii];
            let nm = i.name();
            let mc4_g = i.mc4.lock_irqsave();
            let mc4 = mc4_g.borrow();
            let m4len = mc4.len();
            let mut mi: usize = 0;
            while mi < m4len
                invariant 0 <= mi <= m4len == mc4@.len(),
                decreases m4len - mi,
            {
                let g = mc4[mi].0;
                push_u64_right(&mut s, i.index as u64, 3);
                s.push(' ');
                push_str_left(&mut s, nm.as_str(), 10);
                s.push_str(" 0x");
                vfs::vops::push_hex_u64_padded(&mut s, g as u64, 8, true);
                s.push_str(" 0x00000000      0      1\n");
                mi += 1;
            }
            ii += 1;
        }
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"mcfilter6") {
        let mut s = String::from("Idx Device     Multicast Address                Source Address   INC    EXC\n");
        let all = net.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant 0 <= ii <= all@.len(),
            decreases all@.len() - ii,
        {
            let i = &all[ii];
            let nm = i.name();
            let mc6_g = i.mc6.lock_irqsave();
            let mc6 = mc6_g.borrow();
            let m6len = mc6.len();
            let mut mi: usize = 0;
            while mi < m6len
                invariant 0 <= mi <= m6len == mc6@.len(),
                decreases m6len - mi,
            {
                let g = mc6[mi].0;
                push_u64_right(&mut s, i.index as u64, 3);
                s.push(' ');
                push_str_left(&mut s, nm.as_str(), 10);
                s.push(' ');
                push_u128_hex32(&mut s, g);
                s.push_str(" 00000000000000000000000000000000     0      1\n");
                mi += 1;
            }
            ii += 1;
        }
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"fib_trie") {
        let mut s = String::from("Main:\n  +-- 0.0.0.0/0 3 0 5\n");
        let rts = net.routes();
        let mut ri: usize = 0;
        while ri < rts.len()
            invariant 0 <= ri <= rts@.len(),
            decreases rts@.len() - ri,
        {
            let r = &rts[ri];
            let kind = if r.gw == 0 { "link" } else { "unicast" };
            s.push_str("     |-- ");
            vfs::vops::push_ipv4(&mut s, vfs::vops::u32_to_be(r.dst));
            s.push_str("\n        /");
            vfs::vops::push_dec_u64(&mut s, r.prefix as u64);
            s.push(' ');
            s.push_str(if r.scope == 253 { "link" } else { "universe" });
            s.push(' ');
            s.push_str(kind);
            s.push('\n');
            ri += 1;
        }
        s.push_str("Local:\n  +-- 0.0.0.0/0 2 0 1\n");
        let all = net.all();
        let mut ii: usize = 0;
        while ii < all.len()
            invariant 0 <= ii <= all@.len(),
            decreases all@.len() - ii,
        {
            let addrs_g = all[ii].addrs.lock_irqsave();
            let addrs = addrs_g.borrow();
            let alen = addrs.len();
            let mut ai: usize = 0;
            while ai < alen
                invariant 0 <= ai <= alen == addrs@.len(),
                decreases alen - ai,
            {
                s.push_str("     |-- ");
                vfs::vops::push_ipv4(&mut s, vfs::vops::u32_to_be(addrs[ai].addr));
                s.push_str("\n        /32 host LOCAL\n");
                ai += 1;
            }
            ii += 1;
        }
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"fib_triestat") {
        let n_rt = max_usize(net.routes().len(), 1) as u64;
        let mut s = String::from("Basic info: size of leaf: 48 bytes, size of tnode: 40 bytes.\nMain:\n\tAver depth:     1.00\n\tMax depth:      2\n\tLeaves:         ");
        vfs::vops::push_dec_u64(&mut s, n_rt);
        s.push_str("\n\tPrefixes:       ");
        vfs::vops::push_dec_u64(&mut s, n_rt);
        s.push_str("\nLocal:\n\tAver depth:     1.00\n\tMax depth:      2\n\tLeaves:         1\n\tPrefixes:       1\n");
        return s;
    }
    if vfs::vops::bytes_eq(nb, b"pnp") {
        return ip::PNP_TEXT.lock_irqsave().clone();
    }
    if vfs::vops::bytes_eq(nb, b"ipconfig/ntp_servers") {
        return ip::NTP_TEXT.lock_irqsave().clone();
    }
    if vfs::vops::bytes_eq(nb, b"vlan/config") { return proc_net_vlan_config(&net); }
    if vfs::vops::bytes_eq(nb, b"rt_cache") || vfs::vops::bytes_eq(nb, b"stat/rt_cache") {
        return String::from("Iface\tDestination\tGateway \tFlags\t\tRefCnt\tUse\tMetric\tSource\t\tMTU\tWindow\tIRTT\tTOS\tHHRef\tHHUptod\tSpecDst\n");
    }
    if vfs::vops::bytes_eq(nb, b"unix") { return proc_net_unix(&net); }
    String::new()
}

/// sendmmsg(2): sendmsg for each, stopping at the first error after one success.
pub fn sys_sendmmsg(fd: i32, vec: u64, vlen: u32, flags: u32) -> R {
    let n = min_u32(vlen, 1024);
    let mut done = 0u32;
    let mut k: u32 = 0;
    while k < n
        invariant 0 <= k <= n <= 1024, done <= k,
        decreases n - k,
    {
        let Some(m) = vec.checked_add(64 * (k as u64)) else {
            return if done > 0 { Ok(done as i64) } else { Err(EFAULT) };
        };
        match sys_sendmsg(fd, m, flags) {
            Ok(len) => {
                let Some(len_ptr) = m.checked_add(56) else {
                    return if done > 0 { Ok(done as i64) } else { Err(EFAULT) };
                };
                if write_val(len_ptr, &(len as u32)).is_err() { return Err(EFAULT); }
                done += 1;
            }
            Err(e) => return if done > 0 { Ok(done as i64) } else { Err(e) },
        }
        k += 1;
    }
    Ok(done as i64)
}

/// recvmmsg(2): recvmsg for each; MSG_WAITFORONE makes all but the first
/// non-blocking; a timeout is checked between messages, as the C does.
pub fn sys_recvmmsg(fd: i32, vec: u64, vlen: u32, flags: u32, tmo: u64) -> R {
    const MSG_WAITFORONE: u32 = 0x10000;
    let deadline = if tmo != 0 {
        let t: [i64; 2] = match read_val(tmo) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        let ns = timespec_ns_parts(t[0], t[1])?;
        Some(crate::time::now_ns().saturating_add(ns))
    } else { None };
    let n = min_u32(vlen, 1024);
    let mut done = 0u32;
    let mut k: u32 = 0;
    while k < n
        invariant 0 <= k <= n <= 1024, done <= k,
        decreases n - k,
    {
        let Some(m) = vec.checked_add(64 * (k as u64)) else {
            return if done > 0 { Ok(done as i64) } else { Err(EFAULT) };
        };
        let f = if done > 0 && flags & MSG_WAITFORONE != 0 { (flags & !MSG_WAITFORONE) | MSG_DONTWAIT } else { flags & !MSG_WAITFORONE };
        match sys_recvmsg(fd, m, f) {
            Ok(len) => {
                let Some(len_ptr) = m.checked_add(56) else {
                    return if done > 0 { Ok(done as i64) } else { Err(EFAULT) };
                };
                if write_val(len_ptr, &(len as u32)).is_err() { return Err(EFAULT); }
                done += 1;
            }
            Err(e) => return if done > 0 { Ok(done as i64) } else { Err(e) },
        }
        k += 1;
        if let Some(d) = deadline {
            if crate::time::now_ns() >= d { break; }
        }
    }
    Ok(done as i64)
}

// ---- External Subsystem Integration Hooks (procfs / storage / devices / main) ---------

/// Boot-time kernel command line hook for `main.rs` (`tcpmhash_entries=` + `ip=`/`nfsaddrs=` autoconfig).
pub fn boot_net_init(cmdline: &str) {
    tcp::boot_tcpmhash_entries(cmdline);
    ip::boot_ip_auto_config(cmdline);
}

/// Full TUN/TAP feature bitmask (`IFF_TUN | IFF_TAP | IFF_MULTI_QUEUE | IFF_NO_PI | IFF_VNET_HDR`) for `devices.rs`.
pub fn tun_dev_features() -> u32 {
    0x0001 | 0x0002 | 0x0100 | 0x1000 | 0x4000
}

/// Sysfs `/sys/class/net/<dev>/tun_flags` attribute value for `storage.rs`.
pub fn sysfs_tun_flags(i: &iface::Iface) -> Option<String> {
    if i.link_kind != iface::LinkKind::Tun { return None; }
    let fl = match i.tun_q.lock_irqsave().as_ref() { Some(q) => q.flags.load(), None => 0u32 };
    let mut s = String::from("0x");
    vfs::vops::push_hex_u64(&mut s, fl as u64);
    s.push('\n');
    Some(s)
}

fn push_dev_snmp6_row(out: &mut String, label: &str, v: u64) {
    push_str_left(out, label, 32);
    out.push('\t');
    vfs::vops::push_dec_u64(out, v);
    out.push('\n');
}

/// Extended `/proc/net/*` reader including `dev_snmp6/<dev>`, `icmp`, `icmp6`, `fib_trie`, `fib_triestat`, `mcfilter`, `mcfilter6`, `ip6_flowlabel`, `pnp`, `ipconfig/ntp_servers`, `rt_cache`, `stat/rt_cache`.
pub fn proc_net_extra(path: &str) -> Option<String> {
    let pb = path.as_bytes();
    let rel_b = if vfs::vops::bytes_starts_with(pb, b"net/") { &pb[4..] } else { pb };
    let rel_s = match vfs::vops::bytes_slice_to_utf8_string(rel_b) { Ok(s) => s, Err(_) => return None };
    let rel = rel_s.as_str();
    let net = crate::nsproxy::current().net;
    if vfs::vops::bytes_eq(rel_b, b"dev_snmp6") {
        let mut names = String::new();
        let all = net.all();
        let mut ii: usize = 0;
        while ii < all.len()
            decreases all@.len() - ii,
        {
            if all[ii].mtu.load() >= 1280 {
                let nm = all[ii].name();
                names.push_str(nm.as_str());
                names.push('\n');
            }
            ii += 1;
        }
        return Some(names);
    }
    if vfs::vops::bytes_starts_with(rel_b, b"dev_snmp6/") {
        let dev_s = match vfs::vops::bytes_slice_to_utf8_string(&rel_b[10..]) { Ok(s) => s, Err(_) => return None };
        let i = net.by_exact_name(dev_s.as_str())?;
        if i.mtu.load() < 1280 { return None; }
        let st = &net.snmp;
        let mut s = String::new();
        push_dev_snmp6_row(&mut s, "ifIndex", i.index as u64);
        push_dev_snmp6_row(&mut s, "Ip6InReceives", st.ip6_in_receives.load());
        push_dev_snmp6_row(&mut s, "Ip6InHdrErrors", 0);
        push_dev_snmp6_row(&mut s, "Ip6InTooBigErrors", 0);
        push_dev_snmp6_row(&mut s, "Ip6InNoRoutes", 0);
        push_dev_snmp6_row(&mut s, "Ip6InAddrErrors", 0);
        push_dev_snmp6_row(&mut s, "Ip6InUnknownProtos", 0);
        push_dev_snmp6_row(&mut s, "Ip6InTruncatedPkts", 0);
        push_dev_snmp6_row(&mut s, "Ip6InDiscards", 0);
        push_dev_snmp6_row(&mut s, "Ip6InDelivers", st.ip6_in_delivers.load());
        push_dev_snmp6_row(&mut s, "Ip6OutForwDatagrams", st.ip6_out_forw_datagrams.load());
        push_dev_snmp6_row(&mut s, "Ip6OutRequests", st.ip6_out_requests.load());
        push_dev_snmp6_row(&mut s, "Ip6OutDiscards", 0);
        push_dev_snmp6_row(&mut s, "Ip6OutNoRoutes", 0);
        push_dev_snmp6_row(&mut s, "Ip6ReasmTimeout", st.ip6_reasm_timeout.load());
        push_dev_snmp6_row(&mut s, "Ip6ReasmReqds", st.ip6_reasm_reqds.load());
        push_dev_snmp6_row(&mut s, "Ip6ReasmOKs", st.ip6_reasm_oks.load());
        push_dev_snmp6_row(&mut s, "Ip6ReasmFails", st.ip6_reasm_fails.load());
        push_dev_snmp6_row(&mut s, "Ip6FragOKs", st.ip6_frag_oks.load());
        push_dev_snmp6_row(&mut s, "Ip6FragFails", st.ip6_frag_fails.load());
        push_dev_snmp6_row(&mut s, "Ip6FragCreates", st.ip6_frag_creates.load());
        push_dev_snmp6_row(&mut s, "Ip6InMcastPkts", st.ip6_in_mcast_pkts.load());
        push_dev_snmp6_row(&mut s, "Ip6OutMcastPkts", st.ip6_out_mcast_pkts.load());
        push_dev_snmp6_row(&mut s, "Icmp6InMsgs", st.icmp6_in_msgs.load());
        push_dev_snmp6_row(&mut s, "Icmp6InErrors", st.icmp6_in_errors.load());
        push_dev_snmp6_row(&mut s, "Icmp6OutMsgs", st.icmp6_out_msgs.load());
        push_dev_snmp6_row(&mut s, "Icmp6InEchos", st.icmp6_in_echos.load());
        push_dev_snmp6_row(&mut s, "Icmp6InEchoReplies", st.icmp6_in_echo_reps.load());
        push_dev_snmp6_row(&mut s, "Icmp6OutEchos", st.icmp6_out_echos.load());
        push_dev_snmp6_row(&mut s, "Icmp6OutEchoReplies", st.icmp6_out_echo_reps.load());
        return Some(s);
    }
    const PROC_FILES: [&str; 35] = [
        "dev", "route", "tcp", "udp", "udplite", "raw", "arp", "protocols", "unix",
        "tcp6", "udp6", "udplite6", "raw6", "if_inet6", "ipv6_route", "igmp", "igmp6",
        "dev_mcast", "snmp", "netstat", "snmp6", "sockstat", "sockstat6",
        "icmp", "icmp6", "ip6_flowlabel", "mcfilter", "mcfilter6",
        "fib_trie", "fib_triestat", "pnp", "ipconfig/ntp_servers",
        "rt_cache", "stat/rt_cache", "vlan/config",
    ];
    if bytes_in_str_slice(&PROC_FILES, rel_b) {
        Some(proc_net(rel))
    } else {
        None
    }
}

fn svec_from_slice(sl: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < sl.len()
        decreases sl@.len() - i,
    {
        out.push(String::from(sl[i]));
        i += 1;
    }
    out
}

fn sysctl_devs(net: &ns::NetNs) -> Vec<String> {
    let mut out = Vec::new();
    out.push(String::from("all"));
    out.push(String::from("default"));
    let all = net.all();
    let mut i: usize = 0;
    while i < all.len()
        decreases all@.len() - i,
    {
        out.push(all[i].name());
        i += 1;
    }
    out
}

fn sysctl_dev_ok(net: &ns::NetNs, d_b: &[u8]) -> bool {
    if vfs::vops::bytes_eq(d_b, b"all") || vfs::vops::bytes_eq(d_b, b"default") {
        return true;
    }
    match vfs::vops::bytes_slice_to_utf8_string(d_b) {
        Ok(s) => net.by_exact_name(s.as_str()).is_some(),
        Err(_) => false,
    }
}

fn sysctl_mode_v4(f: &[u8], net_id: u32) -> u16 {
    if vfs::vops::bytes_eq(f, b"tcp_available_congestion_control")
        || vfs::vops::bytes_eq(f, b"tcp_available_ulp")
        || vfs::vops::bytes_eq(f, b"tcp_ehash_entries")
        || vfs::vops::bytes_eq(f, b"udp_hash_entries")
    {
        0o444
    } else if vfs::vops::bytes_eq(f, b"tcp_allowed_congestion_control") {
        if net_id == 0 { 0o644 } else { 0o444 }
    } else if vfs::vops::bytes_eq(f, b"tcp_fastopen_key") {
        0o600
    } else {
        0o644
    }
}

/// Complete `/proc/sys/net/*` metadata and directory listing for `procfs.rs`.
pub fn sysctl_net_entry(rel: &str, net: &ns::NetNs) -> Option<(bool, u16, Vec<String>)> {
    const CORE_FILES: [&str; 14] = [
        "bpf_jit_enable", "bpf_jit_harden", "bpf_jit_kallsyms", "bpf_jit_limit",
        "busy_poll", "busy_read", "dev_weight", "netdev_max_backlog",
        "optmem_max", "rmem_default", "rmem_max", "somaxconn", "wmem_default", "wmem_max",
    ];
    const CONF4_PARAMS: [&str; 18] = [
        "accept_local", "accept_redirects", "arp_announce", "arp_ignore",
        "disable_policy", "disable_xfrm", "force_igmp_version", "forwarding",
        "log_martians", "promote_secondaries", "proxy_arp", "route_localnet",
        "rp_filter", "secure_redirects", "send_redirects", "shared_media",
        "src_valid_mark", "tag",
    ];
    const CONF6_PARAMS: [&str; 16] = [
        "accept_dad", "accept_ra", "accept_redirects", "addr_gen_mode",
        "autoconf", "dad_transmits", "disable_ipv6", "force_mld_version",
        "forwarding", "hop_limit", "keep_addr_on_down", "mtu",
        "ndisc_evict_nocarrier", "router_solicitations", "stable_secret",
        "use_tempaddr",
    ];
    const NEIGH_PARAMS: [&str; 6] = [
        "base_reachable_time_ms", "delay_first_probe_time", "gc_stale_time",
        "mcast_solicit", "retrans_time_ms", "ucast_solicit",
    ];
    const IPV4_COMMON: [&str; 93] = [
        "conf", "fib_notify_on_flag_change", "fwmark_reflect", "icmp_echo_enable_probe",
        "icmp_echo_ignore_all", "icmp_echo_ignore_broadcasts", "icmp_errors_extension_mask",
        "icmp_msgs_burst", "icmp_msgs_per_sec", "icmp_ratelimit", "icmp_ratemask",
        "igmp_link_local_mcast_reports", "ip_autobind_reuse", "ip_default_ttl", "ip_dynaddr",
        "ip_early_demux", "ip_forward", "ip_forward_update_priority", "ip_forward_use_pmtu",
        "ip_local_port_range", "ip_local_reserved_ports", "ip_no_pmtu_disc", "ip_nonlocal_bind",
        "ip_unprivileged_port_start", "ipfrag_high_thresh", "ipfrag_low_thresh",
        "ipfrag_max_dist", "ipfrag_time", "neigh", "ping_group_range", "route",
        "tcp_abort_on_overflow", "tcp_adv_win_scale", "tcp_allowed_congestion_control",
        "tcp_app_win", "tcp_available_congestion_control", "tcp_backlog_ack_defer",
        "tcp_child_ehash_entries", "tcp_comp_sack_nr", "tcp_comp_sack_rtt_percent",
        "tcp_congestion_control", "tcp_early_demux", "tcp_early_retrans", "tcp_ecn",
        "tcp_ecn_option", "tcp_ehash_entries", "tcp_fastopen",
        "tcp_fastopen_blackhole_timeout_sec", "tcp_fastopen_key", "tcp_fin_timeout",
        "tcp_invalid_ratelimit", "tcp_keepalive_intvl", "tcp_keepalive_probes",
        "tcp_keepalive_time", "tcp_max_reordering", "tcp_max_tw_buckets", "tcp_min_rtt_wlen",
        "tcp_min_snd_mss", "tcp_mtu_probe_floor", "tcp_mtu_probing", "tcp_no_metrics_save",
        "tcp_no_ssthresh_metrics_save", "tcp_orphan_retries", "tcp_pacing_ca_ratio",
        "tcp_pacing_ss_ratio", "tcp_pingpong_thresh", "tcp_plb_cong_thresh",
        "tcp_plb_enabled", "tcp_plb_idle_rehash_rounds", "tcp_plb_rehash_rounds",
        "tcp_plb_suspend_rto_sec", "tcp_probe_interval", "tcp_recovery", "tcp_reordering",
        "tcp_retries1", "tcp_retries2", "tcp_rfc1337", "tcp_rto_max_ms", "tcp_rto_min_us",
        "tcp_sack", "tcp_shrink_window", "tcp_syn_linear_timeouts", "tcp_syn_retries",
        "tcp_synack_retries", "tcp_timestamps", "tcp_tw_reuse", "tcp_tw_reuse_delay",
        "tcp_window_scaling", "udp_child_hash_entries", "udp_early_demux", "udp_hash_entries",
        "udp_rmem_min", "udp_wmem_min",
    ];
    const IPV4_INIT_ONLY: [&str; 13] = [
        "fib_sync_mem", "igmp_max_memberships", "igmp_max_msf", "igmp_qrv",
        "inet_peer_maxttl", "inet_peer_minttl", "inet_peer_threshold",
        "ipfrag_secret_interval", "tcp_available_ulp", "tcp_low_latency",
        "tcp_max_orphans", "tcp_mem", "udp_mem",
    ];
    const IPV6_COMMON: [&str; 25] = [
        "anycast_src_echo_reply", "auto_flowlabels", "bindv6only", "conf",
        "fib_multipath_hash_fields", "fib_multipath_hash_policy", "fib_notify_on_flag_change",
        "flowlabel_consistency", "flowlabel_reflect", "flowlabel_state_ranges",
        "fwmark_reflect", "icmp", "idgen_delay", "idgen_retries", "ioam6_id",
        "ioam6_id_wide", "ip6frag_high_thresh", "ip6frag_low_thresh", "ip6frag_time",
        "ip_nonlocal_bind", "max_dst_opts_number", "max_hbh_length", "neigh",
        "route", "seg6_flowlabel",
    ];
    const IPV6_INIT_ONLY: [&str; 3] = ["ip6frag_secret_interval", "mld_max_msf", "mld_qrv"];

    let rb = rel.as_bytes();
    if rb.is_empty() {
        return Some((true, 0o555, svec_from_slice(&["core", "ipv4", "ipv6", "unix"])));
    }
    if vfs::vops::bytes_eq(rb, b"unix") {
        return Some((true, 0o555, svec_from_slice(&["max_dgram_qlen"])));
    }
    if vfs::vops::bytes_eq(rb, b"unix/max_dgram_qlen") {
        return Some((false, 0o644, Vec::new()));
    }
    if vfs::vops::bytes_eq(rb, b"core") {
        return Some((true, 0o555, svec_from_slice(&CORE_FILES)));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4") {
        let mut v = svec_from_slice(&IPV4_COMMON);
        if net.id == 0 {
            let ex = svec_from_slice(&IPV4_INIT_ONLY);
            let mut k: usize = 0;
            while k < ex.len()
                decreases ex@.len() - k,
            {
                v.push(ex[k].clone()); k += 1;
            }
        }
        return Some((true, 0o555, v));
    }
    if vfs::vops::bytes_eq(rb, b"ipv6") {
        let mut v = svec_from_slice(&IPV6_COMMON);
        if net.id == 0 {
            let ex = svec_from_slice(&IPV6_INIT_ONLY);
            let mut k: usize = 0;
            while k < ex.len()
                decreases ex@.len() - k,
            {
                v.push(ex[k].clone()); k += 1;
            }
        }
        return Some((true, 0o555, v));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/conf") || vfs::vops::bytes_eq(rb, b"ipv4/neigh")
        || vfs::vops::bytes_eq(rb, b"ipv6/conf") || vfs::vops::bytes_eq(rb, b"ipv6/neigh") {
        return Some((true, 0o555, sysctl_devs(net)));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/route") {
        return Some((true, 0o555, svec_from_slice(&["flush", "min_pmtu", "mtu_expires"])));
    }
    if vfs::vops::bytes_eq(rb, b"ipv6/route") {
        return Some((true, 0o555, svec_from_slice(&["flush", "mtu_expires"])));
    }
    if vfs::vops::bytes_eq(rb, b"ipv6/icmp") {
        return Some((true, 0o555, svec_from_slice(&["echo_ignore_all", "ratelimit"])));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/route/flush") || vfs::vops::bytes_eq(rb, b"ipv6/route/flush") {
        return Some((false, 0o200, Vec::new()));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/route/min_pmtu") || vfs::vops::bytes_eq(rb, b"ipv4/route/mtu_expires")
        || vfs::vops::bytes_eq(rb, b"ipv6/route/mtu_expires") || vfs::vops::bytes_eq(rb, b"ipv6/icmp/echo_ignore_all")
        || vfs::vops::bytes_eq(rb, b"ipv6/icmp/ratelimit") {
        return Some((false, 0o644, Vec::new()));
    }
    if vfs::vops::bytes_starts_with(rb, b"core/") {
        if bytes_in_str_slice(&CORE_FILES, &rb[5..]) {
            return Some((false, 0o644, Vec::new()));
        }
        return None;
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv4/conf/") {
        let r = &rb[10..];
        if let Some((d, p)) = bytes_split_once_byte(r, b'/') {
            if !bytes_contain_byte(p, b'/') && sysctl_dev_ok(net, d) && bytes_in_str_slice(&CONF4_PARAMS, p) {
                return Some((false, 0o644, Vec::new()));
            }
            return None;
        } else if sysctl_dev_ok(net, r) {
            return Some((true, 0o555, svec_from_slice(&CONF4_PARAMS)));
        }
        return None;
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv6/conf/") {
        let r = &rb[10..];
        if let Some((d, p)) = bytes_split_once_byte(r, b'/') {
            if !bytes_contain_byte(p, b'/') && sysctl_dev_ok(net, d) && bytes_in_str_slice(&CONF6_PARAMS, p) {
                let m = if vfs::vops::bytes_eq(p, b"stable_secret") { 0o600 } else { 0o644 };
                return Some((false, m, Vec::new()));
            }
            return None;
        } else if sysctl_dev_ok(net, r) {
            return Some((true, 0o555, svec_from_slice(&CONF6_PARAMS)));
        }
        return None;
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv4/neigh/") || vfs::vops::bytes_starts_with(rb, b"ipv6/neigh/") {
        let r = &rb[11..];
        if let Some((d, p)) = bytes_split_once_byte(r, b'/') {
            if !bytes_contain_byte(p, b'/') && sysctl_dev_ok(net, d) && bytes_in_str_slice(&NEIGH_PARAMS, p) {
                return Some((false, 0o644, Vec::new()));
            }
            return None;
        } else if sysctl_dev_ok(net, r) {
            return Some((true, 0o555, svec_from_slice(&NEIGH_PARAMS)));
        }
        return None;
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv4/") {
        let f = &rb[5..];
        if !bytes_contain_byte(f, b'/')
            && !vfs::vops::bytes_eq(f, b"conf")
            && !vfs::vops::bytes_eq(f, b"neigh")
            && !vfs::vops::bytes_eq(f, b"route")
            && (bytes_in_str_slice(&IPV4_COMMON, f) || (net.id == 0 && bytes_in_str_slice(&IPV4_INIT_ONLY, f))) {
            return Some((false, sysctl_mode_v4(f, net.id), Vec::new()));
        }
        return None;
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv6/") {
        let f = &rb[5..];
        if !bytes_contain_byte(f, b'/')
            && !vfs::vops::bytes_eq(f, b"conf")
            && !vfs::vops::bytes_eq(f, b"neigh")
            && !vfs::vops::bytes_eq(f, b"route")
            && !vfs::vops::bytes_eq(f, b"icmp")
            && (bytes_in_str_slice(&IPV6_COMMON, f) || (net.id == 0 && bytes_in_str_slice(&IPV6_INIT_ONLY, f))) {
            return Some((false, 0o644, Vec::new()));
        }
        return None;
    }
    None
}

fn fmt6_canon(a: u128) -> String {
    let mut w = [0u16; 8];
    let mut k: usize = 0;
    while k < 8
        invariant 0 <= k <= 8,
        decreases 8 - k,
    {
        w[k] = ((a >> (112 - 16 * k)) & 0xffff) as u16;
        k += 1;
    }
    let (mut bs, mut bl, mut cs, mut cl) = (0usize, 0usize, 0usize, 0usize);
    k = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            0 <= cl <= k,
            0 <= bl <= k,
            bl == 0 || bs + bl <= k,
            cl == 0 || cs + cl == k,
        decreases 8 - k,
    {
        if w[k] == 0 {
            if cl == 0 { cs = k; }
            cl += 1;
            if cl > bl { bs = cs; bl = cl; }
        } else {
            cl = 0;
        }
        k += 1;
    }
    let mut out = String::new();
    k = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            bl == 0 || bs + bl <= 8,
        decreases 8 - k,
    {
        if bl > 1 && k == bs {
            out.push_str("::");
            k += bl;
        } else {
            if !out.is_empty() && !vfs::vops::str_ends_with(out.as_str(), ":") {
                out.push(':');
            }
            vfs::vops::push_hex_u64(&mut out, w[k] as u64);
            k += 1;
        }
    }
    out
}

fn sysctl_dflt_extra(rb: &[u8]) -> i32 {
    const DEFAULTS: [(&str, i32); 43] = [
        ("ipv4/tcp_max_tw_buckets", 16384),
        ("ipv4/tcp_max_orphans", 16384),
        ("ipv4/tcp_tw_reuse_delay", 1000),
        ("ipv6/icmp/ratelimit", 1000),
        ("ipv4/tcp_adv_win_scale", 1),
        ("ipv4/tcp_recovery", 1),
        ("ipv4/ip_early_demux", 1),
        ("ipv4/tcp_early_demux", 1),
        ("ipv4/udp_early_demux", 1),
        ("ipv4/ip_forward_update_priority", 1),
        ("ipv4/igmp_link_local_mcast_reports", 1),
        ("ipv6/idgen_delay", 1),
        ("ipv6/flowlabel_consistency", 1),
        ("ipv4/tcp_app_win", 31),
        ("ipv4/tcp_min_snd_mss", 48),
        ("ipv4/tcp_mtu_probe_floor", 48),
        ("ipv4/tcp_probe_interval", 600),
        ("ipv4/inet_peer_maxttl", 600),
        ("ipv4/tcp_rto_max_ms", 120_000),
        ("ipv4/tcp_rto_min_us", 200_000),
        ("ipv4/tcp_min_rtt_wlen", 300),
        ("ipv4/tcp_max_reordering", 300),
        ("ipv4/tcp_early_retrans", 3),
        ("ipv4/tcp_pingpong_thresh", 3),
        ("ipv6/idgen_retries", 3),
        ("ipv4/tcp_invalid_ratelimit", 500),
        ("ipv4/tcp_pacing_ss_ratio", 200),
        ("ipv4/tcp_pacing_ca_ratio", 120),
        ("ipv4/tcp_comp_sack_rtt_percent", 5),
        ("ipv4/tcp_comp_sack_nr", 44),
        ("ipv4/tcp_syn_linear_timeouts", 4),
        ("ipv4/tcp_synack_retries", 5),
        ("ipv4/tcp_keepalive_time", 7200),
        ("ipv4/tcp_keepalive_probes", 9),
        ("ipv4/tcp_keepalive_intvl", 75),
        ("ipv4/udp_rmem_min", 4096),
        ("ipv4/udp_wmem_min", 4096),
        ("ipv6/max_hbh_length", 4096),
        ("ipv6/fib_multipath_hash_fields", 7),
        ("ipv6/max_dst_opts_number", 8),
        ("ipv4/route/min_pmtu", 552),
        ("ipv4/route/mtu_expires", 600),
        ("ipv6/route/mtu_expires", 600),
    ];
    let mut i: usize = 0;
    while i < DEFAULTS.len()
        invariant 0 <= i <= DEFAULTS.len(),
        decreases DEFAULTS.len() - i,
    {
        if vfs::vops::bytes_eq(DEFAULTS[i].0.as_bytes(), rb) {
            return DEFAULTS[i].1;
        }
        i += 1;
    }
    0
}

fn match_key_str(list: &[&'static str], b: &[u8]) -> Option<&'static str> {
    let mut i: usize = 0;
    while i < list.len()
        invariant 0 <= i <= list.len(),
        decreases list.len() - i,
    {
        if vfs::vops::bytes_eq(list[i].as_bytes(), b) {
            return Some(list[i]);
        }
        i += 1;
    }
    None
}

fn parse_i32_ascii(b: &[u8]) -> Option<i32> {
    let v = vfs::vops::parse_i64_dec(b)?;
    if v < i32::MIN as i64 || v > i32::MAX as i64 {
        None
    } else {
        Some(v as i32)
    }
}

fn is_ws(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r' || c == 0x0b || c == 0x0c
}

fn split_ws_tokens(b: &[u8]) -> Vec<&[u8]> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        let _prev_i = i;
        while i < b.len() && is_ws(b[i])
            invariant _prev_i <= i <= b@.len(),
            decreases b@.len() - i,
        {
            i += 1;
        }
        if i >= b.len() { break; }
        let start = i;
        i += 1;
        while i < b.len() && !is_ws(b[i])
            invariant _prev_i <= start < i <= b@.len(),
            decreases b@.len() - i,
        {
            i += 1;
        }
        out.push(&b[start..i]);
    }
    out
}

fn flush_arp_nonperm(net: &ns::NetNs) {
    let mut t_lock = net.arp.lock_irqsave();
    let t = t_lock.borrow_mut();
    let keys = vfs::vops::btree_keys(t);
    let mut drop_keys = Vec::new();
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if let Some(n) = t.get(&k) {
            if (n.state & 0x80) == 0 {
                drop_keys.push(k);
            }
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < drop_keys.len()
        invariant 0 <= i <= drop_keys@.len(),
        decreases drop_keys@.len() - i,
    {
        t.remove(&drop_keys[i]);
        i += 1;
    }
}

fn flush_nd_nonperm(net: &ns::NetNs) {
    let mut t_lock = net.nd.lock_irqsave();
    let t = t_lock.borrow_mut();
    let keys = vfs::vops::btree_keys(t);
    let mut drop_keys = Vec::new();
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if let Some(n) = t.get(&k) {
            if (n.state & 0x80) == 0 {
                drop_keys.push(k);
            }
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < drop_keys.len()
        invariant 0 <= i <= drop_keys@.len(),
        decreases drop_keys@.len() - i,
    {
        t.remove(&drop_keys[i]);
        i += 1;
    }
}

fn fmt_i64_ln(v: i64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_i64(&mut s, v);
    s.push('\n');
    s
}

fn fmt_u64_ln(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

fn push_tfo_quad(out: &mut String, k: &[u32; 4]) {
    vfs::vops::push_hex_u64_padded(out, k[0] as u64, 8, false);
    out.push('-');
    vfs::vops::push_hex_u64_padded(out, k[1] as u64, 8, false);
    out.push('-');
    vfs::vops::push_hex_u64_padded(out, k[2] as u64, 8, false);
    out.push('-');
    vfs::vops::push_hex_u64_padded(out, k[3] as u64, 8, false);
}

const SYSCTL_CONF4_KEYS: [&'static str; 18] = [
    "accept_local", "accept_redirects", "arp_announce", "arp_ignore",
    "disable_policy", "disable_xfrm", "force_igmp_version", "forwarding",
    "log_martians", "promote_secondaries", "proxy_arp", "route_localnet",
    "rp_filter", "secure_redirects", "send_redirects", "shared_media",
    "src_valid_mark", "tag",
];
const SYSCTL_CONF6_KEYS: [&'static str; 15] = [
    "accept_dad", "accept_ra", "accept_redirects", "addr_gen_mode",
    "autoconf", "dad_transmits", "disable_ipv6", "force_mld_version",
    "forwarding", "hop_limit", "keep_addr_on_down", "mtu",
    "ndisc_evict_nocarrier", "router_solicitations", "use_tempaddr",
];
const SYSCTL_NEIGH_KEYS: [&'static str; 6] = [
    "base_reachable_time_ms", "delay_first_probe_time", "gc_stale_time",
    "mcast_solicit", "retrans_time_ms", "ucast_solicit",
];

fn sysctl_net_write(rel: &str, rb: &[u8], net: &ns::NetNs, mode: u16, b: &[u8]) -> Result<(String, usize), i32> {
    if (mode & 0o222) == 0 { return Err(EACCES); }
    if vfs::vops::bytes_starts_with(rb, b"core/") {
        if !crate::perm::has(crate::perm::CAP_NET_ADMIN) { return Err(EPERM); }
    } else if !crate::nsproxy::ns_capable(&net.owner, crate::perm::CAP_NET_ADMIN) {
        return Err(EPERM);
    }
    if !vfs::vops::is_valid_utf8(b) { return Err(EINVAL); }
    let sb = vfs::vops::bytes_trim(b);
    let wlen = b.len();
    if vfs::vops::bytes_starts_with(rb, b"ipv4/conf/") {
        let Some((dev_b, p_b)) = bytes_split_once_byte(&rb[10..], b'/') else { return Err(ENOENT); };
        let dev = vfs::vops::bytes_slice_to_utf8_string(dev_b)?;
        let Some(x) = parse_i32_ascii(sb) else { return Err(EINVAL); };
        let Some(key) = match_key_str(&SYSCTL_CONF4_KEYS, p_b) else { return Err(ENOENT); };
        net.set_conf(dev.as_str(), key, x);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv6/conf/") {
        let Some((dev_b, p_b)) = bytes_split_once_byte(&rb[10..], b'/') else { return Err(ENOENT); };
        let dev = vfs::vops::bytes_slice_to_utf8_string(dev_b)?;
        if vfs::vops::bytes_eq(p_b, b"stable_secret") {
            if vfs::vops::bytes_eq(sb, b"none") {
                net.stable_secret.lock_irqsave().remove(&dev);
            } else {
                let Some(ip6) = image_net::ipv6::parse_ipv6_ascii(sb) else { return Err(EINVAL); };
                net.stable_secret.lock_irqsave().insert(dev, Some(ip6));
            }
            return Ok((String::new(), wlen));
        }
        let Some(x) = parse_i32_ascii(sb) else { return Err(EINVAL); };
        let Some(key) = match_key_str(&SYSCTL_CONF6_KEYS, p_b) else { return Err(ENOENT); };
        if vfs::vops::str_eq(key, "mtu") && (x < 0 || !iface::valid_mtu6(x as u32)) {
            return Err(EINVAL);
        }
        net.set_conf6(dev.as_str(), key, x);
        return Ok((String::new(), wlen));
    }
    let neigh_rest = if vfs::vops::bytes_starts_with(rb, b"ipv4/neigh/") {
        Some((false, &rb[11..]))
    } else if vfs::vops::bytes_starts_with(rb, b"ipv6/neigh/") {
        Some((true, &rb[11..]))
    } else {
        None
    };
    if let Some((is_v6, rest)) = neigh_rest {
        let Some((dev_b, p_b)) = bytes_split_once_byte(rest, b'/') else { return Err(ENOENT); };
        let dev = vfs::vops::bytes_slice_to_utf8_string(dev_b)?;
        let Some(x) = parse_i32_ascii(sb) else { return Err(EINVAL); };
        if x < 0 { return Err(EINVAL); }
        let Some(key) = match_key_str(&SYSCTL_NEIGH_KEYS, p_b) else { return Err(ENOENT); };
        net.set_neigh(is_v6, dev.as_str(), key, x);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/route/flush") {
        net.pmtu4.lock_irqsave().clear();
        flush_arp_nonperm(net);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv6/route/flush") {
        net.pmtu6.lock_irqsave().clear();
        flush_nd_nonperm(net);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/tcp_congestion_control") {
        let (algo, bit) = if vfs::vops::bytes_eq(sb, b"cubic") { (0u8, 1u8) }
        else if vfs::vops::bytes_eq(sb, b"reno") { (1u8, 2u8) }
        else { return Err(ENOENT); };
        if net.id != 0 && (iface::init_ns().tcp_allowed_cc.load() & bit) == 0 {
            return Err(EPERM);
        }
        net.sysctl.tcp_cong_algo.store(algo);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/tcp_allowed_congestion_control") {
        if net.id != 0 { return Err(EACCES); }
        let mut mask = 0u8;
        let toks = split_ws_tokens(sb);
        let mut ti: usize = 0;
        while ti < toks.len()
            decreases toks@.len() - ti,
        {
            if vfs::vops::bytes_eq(toks[ti], b"cubic") { mask |= 1; }
            else if vfs::vops::bytes_eq(toks[ti], b"reno") { mask |= 2; }
            else { return Err(ENOENT); }
            ti += 1;
        }
        iface::init_ns().tcp_allowed_cc.store(mask);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fastopen_key") {
        let Some(parsed) = image_net::tcp::parse_tfo_key_str(sb) else { return Err(EINVAL); };
        *net.sysctl.tcp_fastopen_key.lock_irqsave() = parsed;
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/ip_local_port_range") {
        let Ok((lo, hi)) = image_net::iface::parse_u16_range(sb) else { return Err(EINVAL); };
        *net.sysctl.ip_local_port_range.lock_irqsave() = (lo, hi);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/ip_local_reserved_ports") {
        let Ok(r) = image_net::iface::parse_reserved_ports_spec(sb) else { return Err(EINVAL); };
        net.sysctl.ip_local_reserved_ports_nonempty.store(!r.is_empty());
        *net.sysctl.ip_local_reserved_ports.lock_irqsave() = r;
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/ping_group_range") {
        let Some(r) = image_net::iface::parse_ping_group_range(sb) else { return Err(EINVAL); };
        *net.sysctl.ping_group_range.lock_irqsave() = r;
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv6/ioam6_id_wide") {
        let Some(v) = image_net::iface::parse_ioam6_wide(sb) else { return Err(EINVAL); };
        net.ioam6_id_wide.store(v);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/tcp_mem") || vfs::vops::bytes_eq(rb, b"ipv4/udp_mem") {
        let mut vals = [0i32; 3];
        let toks = split_ws_tokens(sb);
        if toks.len() != 3 { return Err(EINVAL); }
        let mut cnt: usize = 0;
        while cnt < 3
            invariant 0 <= cnt <= 3, toks@.len() == 3,
            decreases 3 - cnt,
        {
            let Some(v) = parse_i32_ascii(toks[cnt]) else { return Err(EINVAL); };
            if v < 0 { return Err(EINVAL); }
            vals[cnt] = v;
            cnt += 1;
        }
        if vfs::vops::bytes_eq(rb, b"ipv4/tcp_mem") { *net.sysctl.tcp_mem.lock_irqsave() = vals; }
        else { *net.sysctl.udp_mem.lock_irqsave() = vals; }
        return Ok((String::new(), wlen));
    }
    let Some(x) = parse_i32_ascii(sb) else { return Err(EINVAL); };
    if vfs::vops::bytes_eq(rb, b"unix/max_dgram_qlen") {
        if x < 0 { return Err(EINVAL); }
        net.sysctl.max_dgram_qlen.store(x);
        return Ok((String::new(), wlen));
    }
    if vfs::vops::bytes_starts_with(rb, b"core/") {
        if x < 0 { return Err(EINVAL); }
        if vfs::vops::bytes_eq(rb, b"core/bpf_jit_enable") {
            if x > 2 { return Err(EINVAL); }
            crate::bpf::BPF_JIT_ENABLE.store(x as u32);
        }
        else if vfs::vops::bytes_eq(rb, b"core/bpf_jit_harden") {
            if x > 2 { return Err(EINVAL); }
            crate::bpf::BPF_JIT_HARDEN.store(x as u32);
        }
        else if vfs::vops::bytes_eq(rb, b"core/bpf_jit_kallsyms") {
            if x > 1 { return Err(EINVAL); }
            crate::bpf::BPF_JIT_KALLSYMS.store(x as u32);
        }
        else if vfs::vops::bytes_eq(rb, b"core/bpf_jit_limit") {
            if x < 4096 { return Err(EINVAL); }
            crate::bpf::BPF_JIT_LIMIT.store(x as u32);
        }
        else if vfs::vops::bytes_eq(rb, b"core/busy_read") { crate::net::iface::BUSY_READ.store(x); }
        else if vfs::vops::bytes_eq(rb, b"core/busy_poll") { crate::net::iface::BUSY_POLL.store(x); }
        else if vfs::vops::bytes_eq(rb, b"core/somaxconn") { net.sysctl.somaxconn.store(max_i32(x, 1)); }
        else if vfs::vops::bytes_eq(rb, b"core/rmem_max") { net.sysctl.rmem_max.store(max_i32(x, 256)); }
        else if vfs::vops::bytes_eq(rb, b"core/wmem_max") { net.sysctl.wmem_max.store(max_i32(x, 2048)); }
        else if vfs::vops::bytes_eq(rb, b"core/rmem_default") { net.sysctl.rmem_default.store(max_i32(x, 256)); }
        else if vfs::vops::bytes_eq(rb, b"core/wmem_default") { net.sysctl.wmem_default.store(max_i32(x, 2048)); }
        else if vfs::vops::bytes_eq(rb, b"core/optmem_max") { net.sysctl.optmem_max.store(x); }
        else if vfs::vops::bytes_eq(rb, b"core/netdev_max_backlog") { net.sysctl.netdev_max_backlog.store(max_i32(x, 1)); }
        else if vfs::vops::bytes_eq(rb, b"core/dev_weight") { net.sysctl.dev_weight.store(max_i32(x, 1)); }
        else { return Err(ENOENT); }
        return Ok((String::new(), wlen));
    }
    let is_v6 = vfs::vops::bytes_starts_with(rb, b"ipv6/");
    let key_b = if is_v6 || vfs::vops::bytes_starts_with(rb, b"ipv4/") { &rb[5..] } else { return Err(ENOENT); };
    let extra_max = if vfs::vops::bytes_eq(key_b, b"tcp_reordering") { net.sysctl.tcp_max_reordering.load() } else { 0 };
    if let Err(e) = image_net::iface::sysctl_net_bounds_check(is_v6, key_b, x, extra_max, net.id == 0) {
        if e != -2 { return Err(if e == i32::MIN { EINVAL } else { -e }); }
    }
    if vfs::vops::bytes_eq(rb, b"ipv4/ip_forward") {
        let v = if x != 0 { 1 } else { 0 };
        net.sysctl.ip_forward.store(v);
        net.set_conf("all", "forwarding", v);
    } else if vfs::vops::bytes_eq(rb, b"ipv4/ip_no_pmtu_disc") { net.sysctl.ip_no_pmtu_disc.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_high_thresh") { if x < 0 { return Err(EINVAL); } net.sysctl.ipfrag_high_thresh.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_low_thresh") { if x < 0 { return Err(EINVAL); } net.sysctl.ipfrag_low_thresh.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_time") { net.sysctl.ipfrag_time.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_max_dist") { net.sysctl.ipfrag_max_dist.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_default_ttl") { net.sysctl.ip_default_ttl.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_forward_use_pmtu") { net.sysctl.ip_forward_use_pmtu.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_forward_update_priority") { net.sysctl.ip_forward_update_priority.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_unprivileged_port_start") { net.sysctl.ip_unprivileged_port_start.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_echo_ignore_all") { net.sysctl.icmp_echo_ignore_all.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_echo_ignore_broadcasts") { net.sysctl.icmp_echo_ignore_broadcasts.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_msgs_burst") { if x < 0 { return Err(EINVAL); } net.sysctl.icmp_msgs_burst.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_msgs_per_sec") { if x < 0 { return Err(EINVAL); } net.sysctl.icmp_msgs_per_sec.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_ratelimit") { if x < 0 { return Err(EINVAL); } net.sysctl.icmp_ratelimit.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_ratemask") { net.sysctl.icmp_ratemask.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/igmp_max_memberships") { if x < 0 { return Err(EINVAL); } net.sysctl.igmp_max_memberships.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/igmp_max_msf") { if x < 0 { return Err(EINVAL); } net.sysctl.igmp_max_msf.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/igmp_qrv") { if x < 1 { return Err(EINVAL); } net.sysctl.igmp_qrv.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fastopen") { if x < 0 { return Err(EINVAL); } net.sysctl.tcp_fastopen.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fastopen_blackhole_timeout_sec") { net.sysctl.tcp_fastopen_blackhole_timeout_sec.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fin_timeout") { net.sysctl.tcp_fin_timeout.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_sack") { net.sysctl.tcp_sack.store(if x != 0 { 1 } else { 0 }); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_syn_retries") { net.sysctl.tcp_syn_retries.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_timestamps") { net.sysctl.tcp_timestamps.store(if x != 0 { 1 } else { 0 }); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_window_scaling") { net.sysctl.tcp_window_scaling.store(if x != 0 { 1 } else { 0 }); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_reordering") { net.sysctl.tcp_reordering.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_max_reordering") { net.sysctl.tcp_max_reordering.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_retries1") { net.sysctl.tcp_retries1.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_retries2") { net.sysctl.tcp_retries2.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_mtu_probing") { net.sysctl.tcp_mtu_probing.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_abort_on_overflow") { net.sysctl.tcp_abort_on_overflow.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_rfc1337") { net.sysctl.tcp_rfc1337.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_ecn") { net.sysctl.tcp_ecn.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_no_metrics_save") { net.sysctl.tcp_no_metrics_save.store(if x != 0 { 1 } else { 0 }); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_no_ssthresh_metrics_save") { net.sysctl.tcp_no_ssthresh_metrics_save.store(if x != 0 { 1 } else { 0 }); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_enabled") { net.sysctl.tcp_plb_enabled.store(x as u8); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_rehash_rounds") { net.sysctl.tcp_plb_rehash_rounds.store(x as u8); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_idle_rehash_rounds") { net.sysctl.tcp_plb_idle_rehash_rounds.store(x as u8); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_suspend_rto_sec") { net.sysctl.tcp_plb_suspend_rto_sec.store(x as u8); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_cong_thresh") { net.sysctl.tcp_plb_cong_thresh.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_tw_reuse") { net.sysctl.tcp_tw_reuse.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_child_ehash_entries") { net.sysctl.tcp_child_ehash_entries.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/fib_sync_mem") { net.sysctl.fib_sync_mem.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/inet_peer_threshold") { net.sysctl.inet_peer_threshold.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/inet_peer_minttl") { net.sysctl.inet_peer_minttl.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv4/inet_peer_maxttl") { net.sysctl.inet_peer_maxttl.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/bindv6only") { net.sysctl.bindv6only.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ip6frag_high_thresh") { if x < 0 { return Err(EINVAL); } net.sysctl.ip6frag_high_thresh.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ip6frag_low_thresh") { if x < 0 { return Err(EINVAL); } net.sysctl.ip6frag_low_thresh.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ip6frag_time") { net.sysctl.ip6frag_time.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/mld_max_msf") { if x < 0 { return Err(EINVAL); } net.sysctl.mld_max_msf.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/mld_qrv") { if x < 1 { return Err(EINVAL); } net.sysctl.mld_qrv.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/flowlabel_state_ranges") { net.sysctl.flowlabel_state_ranges.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/flowlabel_consistency") { net.sysctl.flowlabel_consistency.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/auto_flowlabels") { net.sysctl.auto_flowlabels.store(x); }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ioam6_id") { net.ioam6_id.store(x as u32); }
    else {
        if vfs::vops::bytes_eq(rb, b"ipv4/tcp_max_tw_buckets") {
            let v = if x < 0 { 0usize } else { x as usize };
            net.sysctl.tcp_max_tw_buckets.store(v);
        }
        if (vfs::vops::bytes_eq(rb, b"ipv4/route/min_pmtu")
            || vfs::vops::bytes_eq(rb, b"ipv4/route/mtu_expires")
            || vfs::vops::bytes_eq(rb, b"ipv6/route/mtu_expires")
            || vfs::vops::bytes_eq(rb, b"ipv6/icmp/ratelimit")) && x < 0 {
            return Err(EINVAL);
        }
        let mut xs = String::new();
        vfs::vops::push_dec_i64(&mut xs, x as i64);
        net.extra_sysctls.lock_irqsave().insert(String::from(rel), xs);
    }
    Ok((String::new(), wlen))
}

fn sysctl_net_read(rel: &str, rb: &[u8], net: &ns::NetNs) -> Result<(String, usize), i32> {
    if vfs::vops::bytes_starts_with(rb, b"ipv4/conf/") {
        let Some((dev_b, p_b)) = bytes_split_once_byte(&rb[10..], b'/') else { return Err(ENOENT); };
        let dev = vfs::vops::bytes_slice_to_utf8_string(dev_b)?;
        let Some(key) = match_key_str(&SYSCTL_CONF4_KEYS, p_b) else { return Err(ENOENT); };
        return Ok((fmt_i64_ln(net.conf(dev.as_str(), key) as i64), 0));
    }
    if vfs::vops::bytes_starts_with(rb, b"ipv6/conf/") {
        let Some((dev_b, p_b)) = bytes_split_once_byte(&rb[10..], b'/') else { return Err(ENOENT); };
        let dev = vfs::vops::bytes_slice_to_utf8_string(dev_b)?;
        if vfs::vops::bytes_eq(p_b, b"stable_secret") {
            let g = net.stable_secret.lock_irqsave();
            let ip6 = match g.get(&dev) {
                Some(&Some(a)) => a,
                _ => return Err(EIO),
            };
            let mut s = fmt6_canon(ip6);
            s.push('\n');
            return Ok((s, 0));
        }
        let Some(key) = match_key_str(&SYSCTL_CONF6_KEYS, p_b) else { return Err(ENOENT); };
        return Ok((fmt_i64_ln(net.conf6(dev.as_str(), key) as i64), 0));
    }
    let neigh_rest = if vfs::vops::bytes_starts_with(rb, b"ipv4/neigh/") {
        Some((false, &rb[11..]))
    } else if vfs::vops::bytes_starts_with(rb, b"ipv6/neigh/") {
        Some((true, &rb[11..]))
    } else {
        None
    };
    if let Some((is_v6, rest)) = neigh_rest {
        let Some((dev_b, p_b)) = bytes_split_once_byte(rest, b'/') else { return Err(ENOENT); };
        let dev = vfs::vops::bytes_slice_to_utf8_string(dev_b)?;
        let Some(key) = match_key_str(&SYSCTL_NEIGH_KEYS, p_b) else { return Err(ENOENT); };
        return Ok((fmt_i64_ln(net.neigh(is_v6, dev.as_str(), key) as i64), 0));
    }
    let out = if vfs::vops::bytes_eq(rb, b"core/bpf_jit_enable") { fmt_i64_ln(crate::bpf::BPF_JIT_ENABLE.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/bpf_jit_harden") { fmt_i64_ln(crate::bpf::BPF_JIT_HARDEN.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/bpf_jit_kallsyms") { fmt_i64_ln(crate::bpf::BPF_JIT_KALLSYMS.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/bpf_jit_limit") { fmt_i64_ln(crate::bpf::BPF_JIT_LIMIT.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/busy_read") { fmt_i64_ln(crate::net::iface::BUSY_READ.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/busy_poll") { fmt_i64_ln(crate::net::iface::BUSY_POLL.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/somaxconn") { fmt_i64_ln(net.sysctl.somaxconn.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"unix/max_dgram_qlen") { fmt_i64_ln(net.sysctl.max_dgram_qlen.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/rmem_max") { fmt_i64_ln(net.sysctl.rmem_max.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/wmem_max") { fmt_i64_ln(net.sysctl.wmem_max.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/rmem_default") { fmt_i64_ln(net.sysctl.rmem_default.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/wmem_default") { fmt_i64_ln(net.sysctl.wmem_default.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/optmem_max") { fmt_i64_ln(net.sysctl.optmem_max.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/netdev_max_backlog") { fmt_i64_ln(net.sysctl.netdev_max_backlog.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"core/dev_weight") { fmt_i64_ln(net.sysctl.dev_weight.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_forward") { fmt_i64_ln(net.sysctl.ip_forward.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_no_pmtu_disc") { fmt_i64_ln(net.sysctl.ip_no_pmtu_disc.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_high_thresh") { fmt_i64_ln(net.sysctl.ipfrag_high_thresh.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_low_thresh") { fmt_i64_ln(net.sysctl.ipfrag_low_thresh.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_time") { fmt_i64_ln(net.sysctl.ipfrag_time.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ipfrag_max_dist") { fmt_i64_ln(net.sysctl.ipfrag_max_dist.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_default_ttl") { fmt_i64_ln(net.sysctl.ip_default_ttl.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_forward_use_pmtu") { fmt_i64_ln(net.sysctl.ip_forward_use_pmtu.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_forward_update_priority") { fmt_i64_ln(net.sysctl.ip_forward_update_priority.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_unprivileged_port_start") { fmt_i64_ln(net.sysctl.ip_unprivileged_port_start.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/ip_local_port_range") {
        let (l, h) = *net.sysctl.ip_local_port_range.lock_irqsave();
        let mut s = String::new();
        vfs::vops::push_dec_u64(&mut s, l as u64);
        s.push('\t');
        vfs::vops::push_dec_u64(&mut s, h as u64);
        s.push('\n');
        s
    } else if vfs::vops::bytes_eq(rb, b"ipv4/ip_local_reserved_ports") {
        let r = net.sysctl.ip_local_reserved_ports.lock_irqsave().clone();
        let mut s = String::new();
        let mut idx: usize = 0;
        while idx < r.len()
            decreases r@.len() - idx,
        {
            if idx > 0 { s.push(','); }
            let (lo, hi) = r[idx];
            vfs::vops::push_dec_u64(&mut s, lo as u64);
            if lo != hi {
                s.push('-');
                vfs::vops::push_dec_u64(&mut s, hi as u64);
            }
            idx += 1;
        }
        s.push('\n');
        s
    } else if vfs::vops::bytes_eq(rb, b"ipv4/ping_group_range") {
        let (l, h) = *net.sysctl.ping_group_range.lock_irqsave();
        let mut s = String::new();
        vfs::vops::push_dec_u64(&mut s, l as u64);
        s.push('\t');
        vfs::vops::push_dec_u64(&mut s, h as u64);
        s.push('\n');
        s
    } else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_available_congestion_control") {
        String::from("reno cubic\n")
    } else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_allowed_congestion_control") {
        let m = iface::init_ns().tcp_allowed_cc.load();
        match m & 3 { 3 => String::from("reno cubic\n"), 2 => String::from("reno\n"), 1 => String::from("cubic\n"), _ => String::from("\n") }
    } else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_available_ulp") {
        String::from("\n")
    } else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_congestion_control") {
        String::from(if net.sysctl.tcp_cong_algo.load() == 1 { "reno\n" } else { "cubic\n" })
    } else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fastopen") { fmt_i64_ln(net.sysctl.tcp_fastopen.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fastopen_blackhole_timeout_sec") { fmt_i64_ln(net.sysctl.tcp_fastopen_blackhole_timeout_sec.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fastopen_key") {
        let (k, bk) = *net.sysctl.tcp_fastopen_key.lock_irqsave();
        let mut s = String::new();
        push_tfo_quad(&mut s, &k);
        if let Some(b) = bk {
            s.push(',');
            push_tfo_quad(&mut s, &b);
        }
        s.push('\n');
        s
    } else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_fin_timeout") { fmt_i64_ln(net.sysctl.tcp_fin_timeout.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_sack") { fmt_i64_ln(net.sysctl.tcp_sack.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_syn_retries") { fmt_i64_ln(net.sysctl.tcp_syn_retries.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_timestamps") { fmt_i64_ln(net.sysctl.tcp_timestamps.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_window_scaling") { fmt_i64_ln(net.sysctl.tcp_window_scaling.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_reordering") { fmt_i64_ln(net.sysctl.tcp_reordering.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_max_reordering") { fmt_i64_ln(net.sysctl.tcp_max_reordering.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_retries1") { fmt_i64_ln(net.sysctl.tcp_retries1.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_retries2") { fmt_i64_ln(net.sysctl.tcp_retries2.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_mtu_probing") { fmt_i64_ln(net.sysctl.tcp_mtu_probing.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_abort_on_overflow") { fmt_i64_ln(net.sysctl.tcp_abort_on_overflow.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_rfc1337") { fmt_i64_ln(net.sysctl.tcp_rfc1337.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_ecn") { fmt_i64_ln(net.sysctl.tcp_ecn.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_no_metrics_save") { fmt_i64_ln(net.sysctl.tcp_no_metrics_save.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_no_ssthresh_metrics_save") { fmt_i64_ln(net.sysctl.tcp_no_ssthresh_metrics_save.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_enabled") { fmt_u64_ln(net.sysctl.tcp_plb_enabled.load() as u64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_rehash_rounds") { fmt_u64_ln(net.sysctl.tcp_plb_rehash_rounds.load() as u64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_idle_rehash_rounds") { fmt_u64_ln(net.sysctl.tcp_plb_idle_rehash_rounds.load() as u64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_suspend_rto_sec") { fmt_u64_ln(net.sysctl.tcp_plb_suspend_rto_sec.load() as u64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_plb_cong_thresh") { fmt_i64_ln(net.sysctl.tcp_plb_cong_thresh.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_tw_reuse") { fmt_i64_ln(net.sysctl.tcp_tw_reuse.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_child_ehash_entries") { fmt_i64_ln(net.sysctl.tcp_child_ehash_entries.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_ehash_entries") { fmt_i64_ln(net.sysctl.tcp_ehash_entries.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/udp_hash_entries") { fmt_i64_ln(net.sysctl.udp_hash_entries.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/tcp_mem") {
        let m = *net.sysctl.tcp_mem.lock_irqsave();
        let mut s = String::new();
        vfs::vops::push_dec_i64(&mut s, m[0] as i64); s.push('\t');
        vfs::vops::push_dec_i64(&mut s, m[1] as i64); s.push('\t');
        vfs::vops::push_dec_i64(&mut s, m[2] as i64); s.push('\n');
        s
    } else if vfs::vops::bytes_eq(rb, b"ipv4/udp_mem") {
        let m = *net.sysctl.udp_mem.lock_irqsave();
        let mut s = String::new();
        vfs::vops::push_dec_i64(&mut s, m[0] as i64); s.push('\t');
        vfs::vops::push_dec_i64(&mut s, m[1] as i64); s.push('\t');
        vfs::vops::push_dec_i64(&mut s, m[2] as i64); s.push('\n');
        s
    }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_echo_ignore_all") { fmt_i64_ln(net.sysctl.icmp_echo_ignore_all.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_echo_ignore_broadcasts") { fmt_i64_ln(net.sysctl.icmp_echo_ignore_broadcasts.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_msgs_burst") { fmt_i64_ln(net.sysctl.icmp_msgs_burst.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_msgs_per_sec") { fmt_i64_ln(net.sysctl.icmp_msgs_per_sec.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_ratelimit") { fmt_i64_ln(net.sysctl.icmp_ratelimit.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/icmp_ratemask") { fmt_i64_ln(net.sysctl.icmp_ratemask.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/igmp_max_memberships") { fmt_i64_ln(net.sysctl.igmp_max_memberships.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/igmp_max_msf") { fmt_i64_ln(net.sysctl.igmp_max_msf.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/igmp_qrv") { fmt_i64_ln(net.sysctl.igmp_qrv.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/fib_sync_mem") { fmt_i64_ln(net.sysctl.fib_sync_mem.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/inet_peer_threshold") { fmt_i64_ln(net.sysctl.inet_peer_threshold.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/inet_peer_minttl") { fmt_i64_ln(net.sysctl.inet_peer_minttl.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/inet_peer_maxttl") { fmt_i64_ln(net.sysctl.inet_peer_maxttl.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv4/route/flush") || vfs::vops::bytes_eq(rb, b"ipv6/route/flush") { String::from("0\n") }
    else if vfs::vops::bytes_eq(rb, b"ipv6/bindv6only") { fmt_i64_ln(net.sysctl.bindv6only.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ip6frag_high_thresh") { fmt_i64_ln(net.sysctl.ip6frag_high_thresh.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ip6frag_low_thresh") { fmt_i64_ln(net.sysctl.ip6frag_low_thresh.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ip6frag_time") { fmt_i64_ln(net.sysctl.ip6frag_time.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/mld_max_msf") { fmt_i64_ln(net.sysctl.mld_max_msf.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/mld_qrv") { fmt_i64_ln(net.sysctl.mld_qrv.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/flowlabel_state_ranges") { fmt_i64_ln(net.sysctl.flowlabel_state_ranges.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/flowlabel_consistency") { fmt_i64_ln(net.sysctl.flowlabel_consistency.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/auto_flowlabels") { fmt_i64_ln(net.sysctl.auto_flowlabels.load() as i64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ioam6_id") { fmt_u64_ln(net.ioam6_id.load() as u64) }
    else if vfs::vops::bytes_eq(rb, b"ipv6/ioam6_id_wide") { fmt_u64_ln(net.ioam6_id_wide.load()) }
    else {
        let ex = net.extra_sysctls.lock_irqsave();
        match ex.get(&String::from(rel)) {
            Some(v) => {
                let mut s = String::from(v.as_str());
                s.push('\n');
                s
            }
            None => fmt_i64_ln(sysctl_dflt_extra(rb) as i64),
        }
    };
    Ok((out, 0))
}

/// Complete `/proc/sys/net/*` reader & writer (returns `(read_text, written_len)`).
pub fn sysctl_net_io(rel: &str, net: &ns::NetNs, write: Option<&[u8]>) -> Result<(String, usize), i32> {
    let Some((is_dir, mode, _)) = sysctl_net_entry(rel, net) else { return Err(ENOENT); };
    if is_dir { return Err(EISDIR); }
    let rb = rel.as_bytes();
    if let Some(b) = write {
        return sysctl_net_write(rel, rb, net, mode, b);
    }
    sysctl_net_read(rel, rb, net)
}

} // verus!
