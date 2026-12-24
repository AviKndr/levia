// SPDX-License-Identifier: Apache-2.0
//! AF_UNIX: stream, datagram and seqpacket sockets, bound in the filesystem
//! (an S_IFSOCK node) or in the abstract namespace. Compare net/unix/af_unix.c.
//!
//! Every endpoint has one receive queue of messages. A stream read runs
//! across message boundaries; a datagram or seqpacket read takes exactly one
//! message and drops what does not fit.
extern crate alloc;

use super::*;
use crate::process::File;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_net::unix::*;

verus! {

/// sk_peek_offset_bwd(): a datagram read without MSG_PEEK takes its length
/// off SO_PEEK_OFF; an unset offset (negative) stays unset.
const fn peek_off_after_read(poff: i32, len: usize) -> (v: i32)
    ensures
        poff < 0 ==> v == poff,
        poff >= 0 && (poff as int) > (len as int) ==> v as int == poff as int - len as int,
        poff >= 0 && (poff as int) <= (len as int) ==> v == 0i32,
{
    if poff < 0 {
        poff
    } else if (poff as usize) > len {
        ((poff as usize) - len) as i32
    } else {
        0
    }
}

struct Msg {
    inline: [u8; 128],
    inline_len: u8,
    use_inline: bool,
    data: Vec<u8>,
    off: usize,
    from: Vec<u8>, // the sender's address, for recvfrom on a datagram socket
    right0: Option<Shared<File>>,
    rights_extra: Vec<Shared<File>>,
    cred: Option<(u32, u32, u32)>,
    sec_ctx: Option<String>,
}

fn split_rights_vec(mut v: Vec<Shared<File>>) -> (Option<Shared<File>>, Vec<Shared<File>>) {
    if v.is_empty() {
        (None, Vec::new())
    } else if v.len() == 1 {
        let r0 = v.pop();
        (r0, Vec::new())
    } else {
        (None, v)
    }
}

impl Msg {
    fn from_parts(
        slice: &[u8],
        from: Vec<u8>,
        right0: Option<Shared<File>>,
        rights_extra: Vec<Shared<File>>,
        cred: Option<(u32, u32, u32)>,
        sec_ctx: Option<String>,
    ) -> Msg {
        if slice.len() <= 128 {
            let mut inline = [0u8; 128];
            let sl = slice.len();
            if sl > 0 {
                vfs::vops::slice_copy(&mut inline[..sl], slice);
            }
            Msg {
                inline,
                inline_len: sl as u8,
                use_inline: true,
                data: Vec::new(),
                off: 0,
                from,
                right0,
                rights_extra,
                cred,
                sec_ctx,
            }
        } else {
            Msg {
                inline: [0u8; 128],
                inline_len: 0,
                use_inline: false,
                data: vfs::vops::vec_from_slice(slice),
                off: 0,
                from,
                right0,
                rights_extra,
                cred,
                sec_ctx,
            }
        }
    }

    closed spec fn spec_len(&self) -> int {
        if self.use_inline {
            let l = self.inline_len as int;
            if l <= 128 { l } else { 128 }
        } else {
            self.data@.len() as int
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn len(&self) -> (res: usize)
        ensures
            (res as int) == self.spec_len(),
    {
        if self.use_inline {
            let l = self.inline_len as usize;
            if l <= 128 { l } else { 128 }
        } else {
            self.data.len()
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn payload(&self) -> (res: &[u8])
        ensures
            res@.len() == self.spec_len(),
    {
        if self.use_inline {
            let l = self.inline_len as usize;
            let cl = if l <= 128 { l } else { 128 };
            let s = self.inline.as_slice();
            &s[..cl]
        } else {
            self.data.as_slice()
        }
    }

    fn truncate_payload(&mut self, keep: usize) {
        if self.use_inline {
            let cur = self.len();
            if keep < cur {
                self.inline_len = keep as u8;
            }
        } else if keep < self.data.len() {
            self.data.truncate(keep);
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn has_rights(&self) -> bool {
        self.right0.is_some() || !self.rights_extra.is_empty()
    }

    fn take_rights_split(&mut self) -> (Option<Shared<File>>, Vec<Shared<File>>) {
        (self.right0.take(), vfs::vops::mem_replace(&mut self.rights_extra, Vec::new()))
    }

    fn take_rights_vec(&mut self) -> Vec<Shared<File>> {
        let r0 = self.right0.take();
        let mut ex = vfs::vops::mem_replace(&mut self.rights_extra, Vec::new());
        if let Some(f) = r0 {
            ex.push(f);
        }
        ex
    }
}

#[derive(PartialEq, Eq, Clone, Copy)]
enum State { Unconnected, Listening, Connected, Closed }

struct Inner {
    state: State,
    name: Option<Vec<u8>>,                 // the sockaddr_un it is bound to
    peer: Option<WeakShared<Unix>>,        // connected (stream/seqpacket) or default destination (dgram)
    backlog: VecDeque<Shared<Unix>>,       // listeners: server ends not yet accepted
    max_backlog: usize,
    rx: VecDeque<Msg>,
    stream: crate::process::PipeRing,
    rx_bytes: usize,
    shut_rd: bool,
    shut_wr: bool,
    peer_shut_wr: bool,                    // the peer will send no more
    peer_gone: bool,
    cred: (u32, u32, u32),
    peer_cred: Option<(u32, u32, u32)>,
    bound_at: Option<(usize, u64)>,        // the filesystem node's (mount, inode)
    bound_abstract: Option<Vec<u8>>,       // the abstract namespace key owned by this bound socket
    landlock_domains: Vec<u64>,
    sec_ctx: String,
    peer_sec_ctx: Option<String>,
    last_msg_secctx: Option<String>,
    wr_lim: usize,                         // the stream sender's SO_SNDBUF at its last send
    // Datagram senders whose poll() found this queue full, to wake when it
    // drains (peer_wait in unix_dgram_peer_wake_me()). Each at most once.
    poll_waiters: Vec<WeakShared<Unix>>,
}

pub struct Unix {
    common: Common,
    ty: u32,
    /// net.unix.max_dgram_qlen when this socket was made (sk_max_ack_backlog):
    /// more queued than this from senders other than its peer is full.
    max_qlen: usize,
    inner: SpinLock<Inner>,
    me: WeakShared<Unix>,
    last_corr_id: AtomicU64Cell,
    last_sender_pid: AtomicU32Cell,
}

exec static UNIX_CLASS: LockClass = LockClass::new("unix_sock");
exec static TABLE_CLASS: LockClass = LockClass::new("unix_table");
exec static UNIX_DEFER_CLASS: LockClass = LockClass::new("unix_defer");
exec static NEXT_UNIX_CORR: AtomicU64Cell = AtomicU64Cell::new(1);

enum UnixDropWork {
    Rx(VecDeque<Msg>),
    Backlog(Shared<Unix>),
}

exec static UNIX_DEFER_Q: SpinLock<BTreeMap<u64, VecDeque<UnixDropWork>>> =
    SpinLock::new(&UNIX_DEFER_CLASS, BTreeMap::new());

/// Bound names: the abstract namespace by name, the filesystem by node.
#[allow(dead_code)]
enum Key { Abstract(Vec<u8>), Node(usize, u64) }
/// Abstract names are per network namespace (unix_find_abstract()).
exec static ABSTRACT: SpinLock<BTreeMap<(u32, Vec<u8>), WeakShared<Unix>>> = SpinLock::new(&TABLE_CLASS, BTreeMap::new());
exec static NODES: SpinLock<BTreeMap<(usize, u64), WeakShared<Unix>>> = SpinLock::new(&TABLE_CLASS, BTreeMap::new());
exec static ALL_UNIX: SpinLock<Vec<WeakShared<Unix>>> = SpinLock::new(&TABLE_CLASS, Vec::new());

fn upgrade_peer(slot: &Option<WeakShared<Unix>>) -> Option<Shared<Unix>> {
    match slot { Some(w) => w.upgrade(), None => None }
}

fn unix_is_eof(g: &Inner) -> bool {
    g.shut_rd || g.peer_shut_wr || g.peer_gone || g.state == State::Closed
}

fn new_sock(ty: u32) -> Shared<Unix> {
    let s = Shared::new_cyclic(|me| Unix {
        common: Common::new(),
        ty,
        max_qlen: max_i32(crate::nsproxy::current().net.sysctl.max_dgram_qlen.load(), 0) as usize,
        me,
        last_corr_id: AtomicU64Cell::new(0),
        last_sender_pid: AtomicU32Cell::new(0),
        inner: SpinLock::new(&UNIX_CLASS, Inner {
            state: State::Unconnected,
            name: None,
            peer: None,
            backlog: VecDeque::new(),
            max_backlog: 0,
            rx: VecDeque::new(),
            stream: crate::process::PipeRing::new(),
            rx_bytes: 0,
            shut_rd: false,
            shut_wr: false,
            peer_shut_wr: false,
            peer_gone: false,
            cred: cred(),
            peer_cred: None,
            bound_at: None,
            bound_abstract: None,
            landlock_domains: crate::landlock::current_domain_ids(),
            sec_ctx: crate::selinux::current_sock_ctx(),
            peer_sec_ctx: None,
            last_msg_secctx: None,
            wr_lim: usize::MAX,
            poll_waiters: Vec::new(),
        }),
    });
    // sock_init_data(): sk_sndbuf starts at net.core.wmem_default itself (only
    // setsockopt doubles), so doubling it with SO_SNDBUF frees room.
    let wm_def = s.common.ns.sysctl.wmem_default.load();
    s.common.sndbuf.store(if wm_def < 4608 { 4608u32 } else { wm_def as u32 });
    let mut all = ALL_UNIX.lock_irqsave();
    let mut old = vfs::vops::mem_replace(&mut *all, Vec::new());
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
            if w.strong_count() > 0 { all.push(w); }
        }
    }
    all.push(Shared::downgrade(&s));
    s
}

pub fn create(ty: u32, proto: u32) -> (res: Result<super::SocketHandle, i32>)
    ensures
        (proto != 0u32 && proto != 1u32) ==> res == Err::<super::SocketHandle, i32>(EPROTONOSUPPORT),
        ((proto == 0u32 || proto == 1u32)
            && ty != SOCK_STREAM && ty != SOCK_DGRAM && ty != SOCK_SEQPACKET && ty != SOCK_RAW)
            ==> res == Err::<super::SocketHandle, i32>(ESOCKTNOSUPPORT),
{
    if proto != 0 && proto != 1 { return Err(EPROTONOSUPPORT); }
    match ty {
        SOCK_STREAM | SOCK_DGRAM | SOCK_SEQPACKET => Ok(super::SocketHandle::Unix(new_sock(ty))),
        SOCK_RAW => Ok(super::SocketHandle::Unix(new_sock(SOCK_DGRAM))), // unix_create(): SOCK_RAW is SOCK_DGRAM
        _ => Err(ESOCKTNOSUPPORT),
    }
}

fn connect_pair(a: &Shared<Unix>, b: &Shared<Unix>) {
    let (ca, sa) = {
        let g = a.inner.lock_irqsave();
        (g.cred, g.sec_ctx.clone())
    }; // one socket lock at a time: same class
    let (cb, sb) = {
        let g = b.inner.lock_irqsave();
        (g.cred, g.sec_ctx.clone())
    };
    {
        let mut x = a.inner.lock_irqsave();
        x.peer = Some(Shared::downgrade(b));
        x.state = State::Connected;
        x.peer_cred = Some(cb);
        x.peer_sec_ctx = Some(sb);
    }
    {
        let mut y = b.inner.lock_irqsave();
        y.peer = Some(Shared::downgrade(a));
        y.state = State::Connected;
        y.peer_cred = Some(ca);
        y.peer_sec_ctx = Some(sa);
    }
}

pub fn pair(ty: u32, proto: u32) -> (res: Result<(super::SocketHandle, super::SocketHandle), i32>)
    ensures
        (proto != 0u32 && proto != 1u32) ==> res == Err::<(super::SocketHandle, super::SocketHandle), i32>(EPROTONOSUPPORT),
        ((proto == 0u32 || proto == 1u32)
            && ty != SOCK_STREAM && ty != SOCK_DGRAM && ty != SOCK_SEQPACKET)
            ==> res == Err::<(super::SocketHandle, super::SocketHandle), i32>(EOPNOTSUPP),
{
    if proto != 0 && proto != 1 { return Err(EPROTONOSUPPORT); }
    match ty {
        SOCK_STREAM | SOCK_DGRAM | SOCK_SEQPACKET => {}
        _ => return Err(EOPNOTSUPP),
    }
    let a = new_sock(ty);
    let b = new_sock(ty);
    connect_pair(&a, &b);
    Ok((super::SocketHandle::Unix(a), super::SocketHandle::Unix(b)))
}

/// Parse a sockaddr_un. Ok(None) for an unnamed (autobind) address.
fn parse(addr: &[u8]) -> Result<Option<Key>, i32> {
    match parse_sockaddr_un_kind(addr)? {
        UnAddrKind::Unnamed => Ok(None),
        UnAddrKind::Abstract { start, end } => Ok(Some(Key::Abstract(vfs::vops::vec_from_slice(&addr[start..end])))),
        UnAddrKind::Path { .. } => Err(0), // a path: the caller resolves it
    }
}

fn lookup(net: u32, addr: &[u8]) -> Result<Shared<Unix>, i32> {
    match parse(addr) {
        Ok(Some(Key::Abstract(n))) => {
            let t = ABSTRACT.lock_irqsave();
            match t.get(&(net, n)) {
                Some(w) => match w.upgrade() { Some(s) => Ok(s), None => Err(ECONNREFUSED) },
                None => Err(ECONNREFUSED),
            }
        }
        Ok(Some(Key::Node(..))) | Ok(None) => Err(EINVAL),
        Err(0) => {
            let (st, en) = unix_path_end(addr)?;
            let path = vfs::vops::bytes_slice_to_utf8_string(&addr[st..en])?;
            let ns = crate::storage::ns();
            let cwd = match crate::process::current_process() {
                Some(p) => p.fs.lock_irqsave().cwd,
                None => ns.root(),
            };
            let l = ns.resolve(cwd, path.as_str(), true)?;
            let a = ns.stat(l)?;
            if a.mode & vfs::S_IFMT != vfs::S_IFSOCK { return Err(ECONNREFUSED); }
            crate::perm::check(&a, 2)?; // connecting needs write on the node
            let key = (ns.fs_id(l), l.ino);
            let t = NODES.lock_irqsave();
            match t.get(&key) {
                Some(w) => match w.upgrade() { Some(s) => Ok(s), None => Err(ECONNREFUSED) },
                None => Err(ECONNREFUSED),
            }
        }
        Err(e) => Err(e),
    }
}

fn unix_flush_stream_to_rx(g: &mut Inner) {
    let slen = g.stream.len();
    if slen == 0 {
        return;
    }
    let mut v = vfs::vops::vec_zeroed(slen);
    let n = g.stream.read_slice(v.as_mut_slice());
    v.truncate(n);
    let sc = g.peer_sec_ctx.clone();
    g.rx.push_back(Msg {
        inline: [0u8; 128],
        inline_len: 0,
        use_inline: false,
        data: v,
        off: 0,
        from: Vec::new(),
        right0: None,
        rights_extra: Vec::new(),
        cred: g.peer_cred,
        sec_ctx: sc,
    });
    g.rx_bytes = g.rx_bytes.saturating_add(MSG_OVERHEAD);
}

impl Unix {
    fn note_ipc_send(&self, bytes: usize) {
        let corr = NEXT_UNIX_CORR.fetch_add(1);
        let pid = crate::sched::current_process_fast().map(|p| p.pid).unwrap_or(0);
        self.last_corr_id.store_relaxed(corr);
        self.last_sender_pid.store_relaxed(pid);
        crate::obs::record_wakeup_reason(crate::obs::WAKE_PIPE_SOCK, 0);
        crate::trace::on_ipc_causal(true, "unix", corr, pid, bytes as u64);
    }

    fn note_ipc_recv(&self, bytes: usize) {
        if bytes == 0 {
            return;
        }
        let corr = self.last_corr_id.swap(0);
        if corr != 0 {
            let pid = self.last_sender_pid.load_relaxed();
            crate::trace::on_ipc_causal(false, "unix", corr, pid, bytes as u64);
        }
    }

    fn limit(&self) -> usize { self.common.rcvbuf.load_relaxed() as usize }

    fn is_ready(&self) -> bool {
        let g = self.inner.lock_irqsave();
        (g.stream.len() != 0) || (g.rx.len() != 0) || (self.ty != SOCK_DGRAM && unix_is_eof(&g)) || g.shut_rd
    }

    /// Queue a message on `self` (the receiver). Err (giving it back) when
    /// full: every message is charged its payload plus a truesize-like
    /// overhead, and a datagram socket takes at most max_dgram_qlen (10)
    /// unread -- or a sender of 1-byte datagrams would queue forever.
    fn enqueue(&self, mut m: Msg, force: bool, qlen_max: usize) -> Result<(), Msg> {
        let Some(keep) = self.common.run_filter(m.payload(), 0, 0) else {
            return Ok(());
        };
        if self.ty != SOCK_STREAM && keep < m.len() {
            m.truncate_payload(keep);
        }
        let mut g = self.inner.lock_irqsave();
        if g.stream.len() != 0 {
            unix_flush_stream_to_rx(&mut *g);
        }
        let mlen = m.len();
        let Some(cost) = unix_msg_cost(mlen) else { return Err(m) };
        if !unix_can_enqueue(g.rx_bytes, cost, self.limit(), g.rx.len(), qlen_max, self.ty == SOCK_STREAM, force) {
            return Err(m);
        }
        // a stream's small writes join the last chunk rather than each
        // becoming a message of its own
        if self.ty == SOCK_STREAM && !m.has_rights() && !m.use_inline {
            if let Some(mut last) = g.rx.pop_back() {
                if !last.has_rights() && !last.use_inline && unix_stream_coalesce_ok(last.data.len(), last.off, mlen) {
                    vfs::vops::vec_extend_from_slice(&mut last.data, &m.data);
                    g.rx_bytes = g.rx_bytes.saturating_add(mlen);
                    g.rx.push_back(last);
                    vfs::vops::drop_val(g);
                    self.common.wake();
                    return Ok(());
                }
                g.rx.push_back(last);
            }
        }
        g.rx_bytes = g.rx_bytes.saturating_add(cost);
        g.rx.push_back(m);
        vfs::vops::drop_val(g);
        self.note_ipc_send(cost);
        self.common.wake();
        Ok(())
    }

    fn name_bytes(&self) -> Vec<u8> {
        let g = self.inner.lock_irqsave();
        match &g.name {
            Some(n) => vfs::vops::vec_from_slice(n),
            None => af_unix_unnamed(),
        }
    }

    /// Zero-extra-copy `SOCK_STREAM` send directly from user memory into page-backed
    /// `PipeRing` slots (1 copy outside spinlock, 0 copies under spinlock).
    pub fn send_from_user(&self, ubuf: u64, len: usize, flags: u32) -> Option<Result<usize, i32>> {
        if self.ty != SOCK_STREAM
            || len == 0
            || len > 65536usize
            || (flags & MSG_OOB) != 0
            || super::BPF_SOCKMAP_ACTIVE.load_relaxed()
        {
            return None;
        }
        if !crate::uaccess::access_ok(ubuf, len) {
            return Some(Err(EFAULT));
        }
        let peer = {
            let g = self.inner.lock_irqsave();
            if g.shut_wr {
                return Some(Err(EPIPE));
            }
            if g.state != State::Connected {
                return Some(Err(ENOTCONN));
            }
            upgrade_peer(&g.peer)
        };
        let Some(peer) = peer else { return Some(Err(EPIPE)); };
        if peer.common.passcred.load_relaxed() || peer.common.passsec.load_relaxed() || peer.common.has_filter.load_relaxed() {
            return None;
        }
        let n_pages = (len + 4095usize) >> 12usize;
        if n_pages == 0 || n_pages > 16usize {
            return None;
        }
        let mut pages: [Option<Arc<Vec<u8>>>; 16] = [
            None, None, None, None, None, None, None, None,
            None, None, None, None, None, None, None, None,
        ];
        if n_pages == 1 {
            pages[0] = Some(crate::syscall_fs::take_tmpfs_page());
        } else {
            crate::syscall_fs::take_tmpfs_pages_into(&mut pages[..n_pages]);
        }
        if crate::uaccess::copy_from_user_arc_pages(&mut pages[..n_pages], ubuf, len).is_err() {
            crate::syscall_fs::put_tmpfs_pages_from(&mut pages[..n_pages]);
            return Some(Err(EFAULT));
        }
        {
            let mut pg = peer.inner.lock_irqsave();
            if pg.shut_rd || pg.state == State::Closed {
                vfs::vops::drop_val(pg);
                crate::syscall_fs::put_tmpfs_pages_from(&mut pages[..n_pages]);
                return Some(Err(EPIPE));
            }
            let wlim = self.common.sndbuf.load_relaxed() as usize;
            pg.wr_lim = wlim;
            let room = wlim.saturating_sub(pg.rx_bytes);
            if pg.rx.len() != 0 || !pg.stream.byte_ring_empty() || room < len {
                vfs::vops::drop_val(pg);
                crate::syscall_fs::put_tmpfs_pages_from(&mut pages[..n_pages]);
                return None;
            }
            let mut rem = len;
            let mut pi: usize = 0;
            while pi < n_pages && rem > 0
                invariant 0 <= pi <= n_pages <= 16usize,
                decreases n_pages - pi,
            {
                let step = if rem > 4096usize { 4096usize } else { rem };
                if let Some(p) = vfs::vops::mem_replace(&mut pages[pi], None) {
                    let _ = pg.stream.push_page_direct(p, 0u16, step as u16);
                }
                rem -= step;
                pi += 1;
            }
            pg.rx_bytes = pg.rx_bytes.saturating_add(len);
        }
        peer.note_ipc_send(len);
        peer.common.wake();
        Some(Ok(len))
    }

    /// Zero-extra-copy `SOCK_STREAM` receive directly from page-backed `PipeRing`
    /// slots into user memory (0 copies under spinlock, 1 batched copy outside spinlock).
    pub fn recv_to_user(&self, ubuf: u64, len: usize, flags: u32) -> Option<Result<usize, i32>> {
        if self.ty != SOCK_STREAM
            || len == 0
            || (flags & (MSG_OOB | MSG_PEEK | MSG_WAITALL | MSG_TRUNC)) != 0
            || super::BPF_SOCKMAP_ACTIVE.load_relaxed()
        {
            return None;
        }
        if !crate::uaccess::access_ok(ubuf, len) {
            return Some(Err(EFAULT));
        }
        let mut batch: [(Option<Arc<Vec<u8>>>, usize, usize); 16] = [
            (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
            (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
            (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
            (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
        ];
        let (nb, got, peer_opt) = {
            let mut g = self.inner.lock_irqsave();
            if g.state == State::Listening || g.state == State::Unconnected {
                return Some(Err(EINVAL));
            }
            if g.rx.len() != 0 || !g.stream.has_pages() {
                return None;
            }
            let was_full = g.rx_bytes >= self.limit().min(g.wr_lim);
            let (nb, got) = g.stream.pop_pages_into(&mut batch, len);
            if nb == 0 || got == 0 {
                return None;
            }
            g.rx_bytes = g.rx_bytes.saturating_sub(got);
            let peer_opt = if was_full { upgrade_peer(&g.peer) } else { None };
            (nb, got, peer_opt)
        };
        let ok = crate::uaccess::copy_to_user_arc_slices(ubuf, &batch[..nb], got).is_ok();
        if !ok {
            let mut g = self.inner.lock_irqsave();
            let mut ri = nb;
            while ri > 0
                invariant 0 <= ri <= nb <= 16usize,
                decreases ri,
            {
                ri -= 1;
                let (pg, off, plen) = vfs::vops::mem_replace(&mut batch[ri], (None, 0, 0));
                g.stream.push_page_front(pg, off as u16, plen as u16);
            }
            g.rx_bytes = g.rx_bytes.saturating_add(got);
            return Some(Err(EFAULT));
        }
        let mut ri: usize = 0;
        while ri < nb
            invariant 0 <= ri <= nb <= 16usize,
            decreases nb - ri,
        {
            if let (Some(pg), _, _) = vfs::vops::mem_replace(&mut batch[ri], (None, 0, 0)) {
                crate::syscall_fs::put_tmpfs_page(pg);
            }
            ri += 1;
        }
        self.wake_drained(peer_opt);
        self.note_ipc_recv(got);
        Some(Ok(got))
    }

    pub fn send_fast_scm(
        &self,
        data: &[u8],
        flags: u32,
        nonblock: bool,
        mut right0: Option<Shared<File>>,
        rights_extra: Vec<Shared<File>>,
    ) -> Result<usize, i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        if self.ty == SOCK_DGRAM && rights_extra.is_empty() {
            let (from, peer_opt, has_peer) = {
                let g = self.inner.lock_irqsave();
                if g.shut_wr { return Err(EPIPE); }
                let fr = match &g.name {
                    Some(n) => vfs::vops::vec_from_slice(n),
                    None => Vec::new(),
                };
                (fr, upgrade_peer(&g.peer), g.peer.is_some())
            };
            let target = match peer_opt {
                Some(p) => p,
                None => return Err(if has_peer { ECONNREFUSED } else { ENOTCONN }),
            };
            if target.ty != SOCK_DGRAM { return Err(EPROTOTYPE); }
            if data.len() > self.common.sndbuf.load() as usize { return Err(EMSGSIZE); }
            let Some(keep) = target.common.run_filter(data, 0, 0) else {
                return Ok(data.len());
            };
            let fl = min_usize(keep, data.len());
            let mcred = if target.common.passcred.load_relaxed() { Some(super::cred()) } else { None };
            let msec = if target.common.passsec.load_relaxed() { Some(crate::selinux::current_proc_ctx()) } else { None };
            let mut m = Msg::from_parts(&data[..fl], from, right0.take(), Vec::new(), mcred, msec);
            if let Some(cost) = unix_msg_cost(m.len()) {
                let mut tg = target.inner.lock_irqsave();
                let mut cap = target.max_qlen;
                if let Some(tp) = upgrade_peer(&tg.peer) {
                    let Some(me_s) = self.me.upgrade() else { return Err(EPERM); };
                    if !Shared::ptr_eq(&tp, &me_s) { return Err(EPERM); }
                    cap = usize::MAX;
                }
                let lim = target.limit();
                if tg.state != State::Closed && tg.stream.len() == 0
                    && unix_can_enqueue(tg.rx_bytes, cost, lim, tg.rx.len(), cap, false, false)
                {
                    tg.rx_bytes = tg.rx_bytes.saturating_add(cost);
                    tg.rx.push_back(m);
                    vfs::vops::drop_val(tg);
                    target.note_ipc_send(cost);
                    target.common.wake();
                    return Ok(data.len());
                }
            }
            let rv = m.take_rights_vec();
            return self.send(data, None, flags, nonblock, rv);
        }
        let mut rights = rights_extra;
        if let Some(r0) = right0.take() {
            rights.push(r0);
        }
        self.send(data, None, flags, nonblock, rights)
    }

    pub fn recv_fast_scm(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Shared<File>>, Vec<Shared<File>>), i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        let peek = flags & MSG_PEEK != 0;
        let waitall = flags & MSG_WAITALL != 0;
        if self.ty == SOCK_DGRAM && !peek {
            {
                let mut g = self.inner.lock_irqsave();
                let gref = g.borrow_mut();
                let rx_len = gref.rx.len();
                if rx_len > 0 {
                    // A blocked sender waits for room for a whole message,
                    // which can come well before the queue is near its byte
                    // limit: wake it on every dequeue, as unix_dgram_recvmsg()
                    // wakes peer_wait.
                    if let Some(mut m) = gref.rx.pop_front() {
                        let full = m.len();
                        let n = min_usize(buf.len(), full);
                        if n > 0 {
                            let src = m.payload();
                            vfs::vops::slice_copy(&mut buf[..n], &src[..n]);
                        }
                        let (r0, rex) = m.take_rights_split();
                        if let Some(sc) = m.sec_ctx {
                            gref.last_msg_secctx = Some(sc);
                        }
                        gref.rx_bytes = unix_rx_bytes_sub(gref.rx_bytes, full);
                        vfs::vops::drop_val(g);
                        self.common.peek_off.store(peek_off_after_read(self.common.peek_off.load_relaxed(), full));
                        self.wake_peer();
                        self.note_ipc_recv(n);
                        return Ok((n, full, r0, rex));
                    }
                }
                if gref.shut_rd {
                    return Ok((0, 0, None, Vec::new()));
                }
            }
            self.common.wait(nonblock, false, || {
                let g = self.inner.lock_irqsave();
                g.rx.len() != 0 || g.shut_rd
            })?;
            {
                let mut g = self.inner.lock_irqsave();
                let gref = g.borrow_mut();
                let rx_len = gref.rx.len();
                if rx_len > 0 {
                    // A blocked sender waits for room for a whole message,
                    // which can come well before the queue is near its byte
                    // limit: wake it on every dequeue, as unix_dgram_recvmsg()
                    // wakes peer_wait.
                    if let Some(mut m) = gref.rx.pop_front() {
                        let full = m.len();
                        let n = min_usize(buf.len(), full);
                        if n > 0 {
                            let src = m.payload();
                            vfs::vops::slice_copy(&mut buf[..n], &src[..n]);
                        }
                        let (r0, rex) = m.take_rights_split();
                        if let Some(sc) = m.sec_ctx {
                            gref.last_msg_secctx = Some(sc);
                        }
                        gref.rx_bytes = unix_rx_bytes_sub(gref.rx_bytes, full);
                        vfs::vops::drop_val(g);
                        self.common.peek_off.store(peek_off_after_read(self.common.peek_off.load_relaxed(), full));
                        self.wake_peer();
                        self.note_ipc_recv(n);
                        return Ok((n, full, r0, rex));
                    }
                }
            }
        }
        if self.ty == SOCK_STREAM && !peek && !waitall {
            let mut g = self.inner.lock_irqsave();
            let st = g.state;
            if st == State::Listening || st == State::Unconnected {
                return Err(EINVAL);
            }
            if g.stream.len() != 0 && g.rx.len() == 0 {
                let was_full = g.rx_bytes >= self.limit().min(g.wr_lim);
                let n = g.stream.read_slice(buf);
                g.rx_bytes = g.rx_bytes.saturating_sub(n);
                let peer_opt = if was_full { upgrade_peer(&g.peer) } else { None };
                vfs::vops::drop_val(g);
                self.wake_drained(peer_opt);
                self.note_ipc_recv(n);
                return Ok((n, n, None, Vec::new()));
            }
            if g.rx.len() == 0 && !unix_is_eof(&g) {
                vfs::vops::drop_val(g);
                self.common.wait(nonblock, false, || self.is_ready())?;
                g = self.inner.lock_irqsave();
                if g.stream.len() != 0 && g.rx.len() == 0 {
                    let was_full = g.rx_bytes >= self.limit().min(g.wr_lim);
                    let n = g.stream.read_slice(buf);
                    g.rx_bytes = g.rx_bytes.saturating_sub(n);
                    let peer_opt = if was_full { upgrade_peer(&g.peer) } else { None };
                    vfs::vops::drop_val(g);
                    self.wake_drained(peer_opt);
                    self.note_ipc_recv(n);
                    return Ok((n, n, None, Vec::new()));
                }
            }
            vfs::vops::drop_val(g);
        }
        let (n, full, _from, mut rights, _) = self.recv_with_cred(buf, flags, nonblock)?;
        if rights.len() == 1 {
            let r0 = rights.pop();
            Ok((n, full, r0, Vec::new()))
        } else {
            Ok((n, full, None, rights))
        }
    }
}

impl Socket for Unix {
    fn common(&self) -> &Common { &self.common }
    fn family(&self) -> u16 { AF_UNIX }
    fn sock_type(&self) -> u32 { self.ty }

    fn bind(&self, addr: &[u8]) -> Result<(), i32> {
        if self.inner.lock_irqsave().name.is_some() { return Err(EINVAL); }
        let me = self.me.clone();
        let net = self.common.ns.id;
        match parse(addr) {
            Ok(None) => {
                // autobind: an abstract name of five hex digits
                let mut t = ABSTRACT.lock_irqsave();
                let mut n = 0u32;
                let name: Vec<u8>;
                loop
                    invariant
                        n <= u32::MAX,
                    decreases u32::MAX - n,
                {
                    let mut hex = String::new();
                    vfs::vops::push_hex_u64_padded(&mut hex, n as u64, 5, false);
                    let mut v = Vec::new();
                    v.push(0u8);
                    vfs::vops::vec_extend_from_slice(&mut v, hex.as_str().as_bytes());
                    if !t.contains_key(&(net, v.clone())) {
                        name = v;
                        break;
                    }
                    if n == u32::MAX {
                        return Err(EADDRINUSE);
                    }
                    n += 1;
                }
                t.insert((net, name.clone()), me);
                let mut a = af_unix_unnamed();
                vfs::vops::vec_extend_from_slice(&mut a, &name);
                let mut g = self.inner.lock_irqsave();
                g.name = Some(a);
                g.bound_abstract = Some(name);
                Ok(())
            }
            Ok(Some(Key::Abstract(n))) => {
                let mut t = ABSTRACT.lock_irqsave();
                let in_use = match t.get(&(net, n.clone())) { Some(w) => w.strong_count() > 0, None => false };
                if in_use { return Err(EADDRINUSE); }
                t.insert((net, n.clone()), me);
                let mut a = af_unix_unnamed();
                vfs::vops::vec_extend_from_slice(&mut a, &n);
                let mut g = self.inner.lock_irqsave();
                g.name = Some(a);
                g.bound_abstract = Some(n);
                Ok(())
            }
            Ok(Some(Key::Node(..))) => Err(EINVAL),
            Err(0) => {
                let (st, en) = unix_path_end(addr)?;
                let path = vfs::vops::bytes_slice_to_utf8_string(&addr[st..en])?;
                let ns = crate::storage::ns();
                let proc_cur = crate::process::current_process();
                let cwd = match &proc_cur { Some(p) => p.fs.lock_irqsave().cwd, None => ns.root() };
                let umask = match &proc_cur { Some(p) => p.fs.lock_irqsave().umask, None => 0o022 };
                let l = match crate::perm::mknod_as(&ns, cwd, path.as_str(), vfs::S_IFSOCK | (0o777 & !umask), 0) {
                    Ok(l) => l,
                    Err(EEXIST) => return Err(EADDRINUSE),
                    Err(e) => return Err(e),
                };
                let key = (ns.fs_id(l), l.ino);
                NODES.lock_irqsave().insert(key, me);
                let mut a = af_unix_unnamed();
                vfs::vops::vec_extend_from_slice(&mut a, path.as_str().as_bytes());
                a.push(0);
                let mut g = self.inner.lock_irqsave();
                g.name = Some(a);
                g.bound_at = Some(key);
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    fn listen(&self, backlog: i32) -> Result<(), i32> {
        if self.ty == SOCK_DGRAM { return Err(EOPNOTSUPP); }
        let mut g = self.inner.lock_irqsave();
        if g.name.is_none() { return Err(EINVAL); }
        if g.state != State::Unconnected && g.state != State::Listening { return Err(EINVAL); }
        g.state = State::Listening;
        let lim = max_i32(self.common.ns.sysctl.somaxconn.load(), 1) as usize;
        g.max_backlog = min_usize(max_i32(backlog, 1) as usize, lim);
        Ok(())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn accept(&self, nonblock: bool) -> Result<(super::SocketHandle, Vec<u8>), i32> {
        if self.ty == SOCK_DGRAM { return Err(EOPNOTSUPP); }
        if self.inner.lock_irqsave().state != State::Listening { return Err(EINVAL); }
        loop {
            let next = self.inner.lock_irqsave().backlog.pop_front(); // not in the if-let: its guard would outlive the wake below
            if let Some(s) = next {
                self.common.wake(); // a connector waiting for room
                let peer = upgrade_peer(&s.inner.lock_irqsave().peer);
                let a = match peer { Some(p) => p.name_bytes(), None => af_unix_unnamed() };
                return Ok((super::SocketHandle::Unix(s), a));
            }
            self.common.wait(nonblock, false, || self.inner.lock_irqsave().backlog.len() != 0)?;
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn connect(&self, addr: &[u8], nonblock: bool) -> Result<(), i32> {
        if addr.len() >= 2 && vfs::vops::u16_from_le([addr[0], addr[1]]) == 0 && self.ty == SOCK_DGRAM {
            // AF_UNSPEC: dissolve the association
            let mut g = self.inner.lock_irqsave();
            g.peer = None;
            g.state = State::Unconnected;
            return Ok(());
        }
        if addr.len() < 2 || vfs::vops::u16_from_le([addr[0], addr[1]]) != AF_UNIX { return Err(EINVAL); }
        let target = lookup(self.common.ns.id, addr)?;
        if let Ok(Some(Key::Abstract(_))) = parse(addr) {
            let td = target.inner.lock_irqsave().landlock_domains.clone();
            crate::landlock::check_scope_against(&td, crate::landlock::LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET)?;
        }
        if target.ty != self.ty { return Err(EPROTOTYPE); }
        if crate::selinux::is_enforcing() {
            let me_sec = self.inner.lock_irqsave().sec_ctx.clone();
            let t_sec = target.inner.lock_irqsave().sec_ctx.clone();
            crate::selinux::check_unix_connect(me_sec.as_str(), t_sec.as_str(), self.ty != SOCK_DGRAM)?;
        }
        if self.ty == SOCK_DGRAM {
            // the target's lock first and alone: it may be this socket
            let (cred, t_sec) = {
                let t = target.inner.lock_irqsave();
                (t.cred, t.sec_ctx.clone())
            };
            let mut g = self.inner.lock_irqsave();
            g.peer = Some(Shared::downgrade(&target));
            g.peer_cred = Some(cred);
            g.peer_sec_ctx = Some(t_sec);
            g.state = State::Connected;
            return Ok(());
        }
        {
            let g = self.inner.lock_irqsave();
            match g.state {
                State::Connected => return Err(EISCONN),
                State::Listening => return Err(EINVAL),
                _ => {}
            }
        }
        // a new server-side end, queued on the listener
        loop {
            let (listening, full) = {
                let t = target.inner.lock_irqsave();
                (t.state == State::Listening, t.backlog.len() >= t.max_backlog)
            };
            if !listening { return Err(ECONNREFUSED); }
            if !full { break; }
            target.common.wait(nonblock, true, || {
                let t = target.inner.lock_irqsave();
                t.state != State::Listening || t.backlog.len() < t.max_backlog
            })?;
        }
        let Some(me_s) = self.me.upgrade() else { return Err(EINVAL); };
        let server = new_sock(self.ty);
        server.common.passcred.store_relaxed(target.common.passcred.load_relaxed());
        server.common.passsec.store_relaxed(target.common.passsec.load_relaxed());
        let (tname, tcred, tsec) = {
            let t = target.inner.lock_irqsave();
            let nm = match &t.name { Some(v) => Some(vfs::vops::vec_from_slice(v)), None => None };
            (nm, t.cred, t.sec_ctx.clone())
        };
        { let mut sv = server.inner.lock_irqsave(); sv.name = tname; sv.cred = tcred; sv.sec_ctx = tsec; }
        connect_pair(&me_s, &server);
        target.inner.lock_irqsave().backlog.push_back(server);
        target.common.wake();
        Ok(())
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn send(&self, data: &[u8], to: Option<&[u8]>, flags: u32, nonblock: bool, rights: Vec<Shared<File>>) -> Result<usize, i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        if self.ty == SOCK_STREAM && to.is_some() {
            let st = self.inner.lock_irqsave().state;
            return Err(if st == State::Connected { EISCONN } else { EOPNOTSUPP });
        }
        if self.ty == SOCK_DGRAM {
            let (from, peer_opt, has_peer) = {
                let g = self.inner.lock_irqsave();
                if g.shut_wr { return Err(EPIPE); }
                let fr = match &g.name {
                    Some(n) => vfs::vops::vec_from_slice(n),
                    None => Vec::new(),
                };
                if to.is_none() {
                    (fr, upgrade_peer(&g.peer), g.peer.is_some())
                } else {
                    (fr, None, false)
                }
            };
            let mut target = match to {
                // sendto on a connected datagram socket still goes where it says
                Some(a) => {
                    let t = lookup(self.common.ns.id, a)?;
                    if let Ok(Some(Key::Abstract(_))) = parse(a) {
                        let td = t.inner.lock_irqsave().landlock_domains.clone();
                        crate::landlock::check_scope_against(&td, crate::landlock::LANDLOCK_SCOPE_ABSTRACT_UNIX_SOCKET)?;
                    }
                    t
                }
                None => match peer_opt {
                    Some(p) => p,
                    None => return Err(if has_peer { ECONNREFUSED } else { ENOTCONN }),
                },
            };
            if target.ty != SOCK_DGRAM { return Err(EPROTOTYPE); }
            if data.len() > self.common.sndbuf.load() as usize { return Err(EMSGSIZE); }
            let (r0, rex) = split_rights_vec(rights);
            let mcred = if target.common.passcred.load_relaxed() { Some(super::cred()) } else { None };
            let msec = if target.common.passsec.load_relaxed() { Some(crate::selinux::current_proc_ctx()) } else { None };
            let mut m = if rex.is_empty() && r0.is_none() {
                if let Some(keep) = target.common.run_filter(data, 0, 0) {
                    let fl = min_usize(keep, data.len());
                    let msg = Msg::from_parts(&data[..fl], from, None, Vec::new(), mcred, msec);
                    if let Some(cost) = unix_msg_cost(msg.len()) {
                        let mut tg = target.inner.lock_irqsave();
                        let mut cap = target.max_qlen;
                        if let Some(tp) = upgrade_peer(&tg.peer) {
                            let Some(me_s) = self.me.upgrade() else { return Err(EPERM); };
                            if !Shared::ptr_eq(&tp, &me_s) { return Err(EPERM); }
                            cap = usize::MAX;
                        }
                        let lim = target.limit();
                        if tg.state != State::Closed && tg.stream.len() == 0
                            && unix_can_enqueue(tg.rx_bytes, cost, lim, tg.rx.len(), cap, false, false)
                        {
                            tg.rx_bytes = tg.rx_bytes.saturating_add(cost);
                            tg.rx.push_back(msg);
                            vfs::vops::drop_val(tg);
                            target.note_ipc_send(cost);
                            target.common.wake();
                            return Ok(data.len());
                        }
                    }
                    msg
                } else {
                    return Ok(data.len());
                }
            } else {
                Msg::from_parts(data, from, r0, rex, mcred, msec)
            };
            // the receiver only takes from its peer, if it has one
            if let Some(tp) = upgrade_peer(&target.inner.lock_irqsave().peer) {
                let Some(me_s) = self.me.upgrade() else { return Err(EPERM); };
                if !Shared::ptr_eq(&tp, &me_s) { return Err(EPERM); }
            }
            loop {
                // unix_dgram_sendmsg(): a receiver that has closed (SOCK_DEAD)
                // takes nothing. A sendto() looks its address up again, to
                // whatever is bound there now; a connected sender is refused.
                if target.inner.lock_irqsave().state == State::Closed {
                    let Some(a) = to else { return Err(ECONNREFUSED) };
                    let t = lookup(self.common.ns.id, a)?;
                    if Shared::ptr_eq(&t, &target) { return Err(ECONNREFUSED); }
                    if t.ty != SOCK_DGRAM { return Err(EPROTOTYPE); }
                    if let Some(tp) = upgrade_peer(&t.inner.lock_irqsave().peer) {
                        let Some(me_s) = self.me.upgrade() else { return Err(EPERM); };
                        if !Shared::ptr_eq(&tp, &me_s) { return Err(EPERM); }
                    }
                    target = t;
                    continue;
                }
                // unix_dgram_sendmsg(): only a sender that is not the
                // receiver's peer is held to its max_dgram_qlen.
                let cap = match upgrade_peer(&target.inner.lock_irqsave().peer) {
                    Some(_) => usize::MAX,
                    None => target.max_qlen,
                };
                match target.enqueue(m, false, cap) {
                    Ok(()) => return Ok(data.len()),
                    Err(back) => {
                        m = back;
                        // unix_wait_for_peer(): until there is room, or the
                        // receiver goes (its release wakes this queue).
                        target.common.wait(nonblock, true, || {
                            let t = target.inner.lock_irqsave();
                            let tref = t.borrow();
                            let lim = target.limit();
                            tref.state == State::Closed
                                || (data.len() <= usize::MAX - MSG_OVERHEAD
                                    && (tref.rx_bytes == 0 || (data.len() + MSG_OVERHEAD <= lim && tref.rx_bytes <= lim - (data.len() + MSG_OVERHEAD)))
                                    && tref.rx.len() <= cap)
                        })?;
                    }
                }
            }
        }
        // connection-oriented: single lock on self.inner for shut_wr + state + peer!
        let peer = {
            let g = self.inner.lock_irqsave();
            if g.shut_wr { return Err(EPIPE); }
            if g.state != State::Connected {
                return Err(if to.is_some() && self.ty == SOCK_STREAM { EOPNOTSUPP } else { ENOTCONN });
            }
            upgrade_peer(&g.peer)
        };
        let Some(peer) = peer else { return Err(EPIPE) };
        if self.ty == SOCK_SEQPACKET {
            if data.len() > self.common.sndbuf.load() as usize { return Err(EMSGSIZE); }
            let from = self.name_bytes();
            let (r0, rex) = split_rights_vec(rights);
            let mcred = if peer.common.passcred.load_relaxed() { Some(super::cred()) } else { None };
            let msec = if peer.common.passsec.load_relaxed() { Some(crate::selinux::current_proc_ctx()) } else { None };
            let mut m = Msg::from_parts(data, from, r0, rex, mcred, msec);
            loop {
                { let pg = peer.inner.lock_irqsave(); if pg.shut_rd || pg.state == State::Closed { return Err(EPIPE); } }
                match peer.enqueue(m, false, usize::MAX) {
                    Ok(()) => return Ok(data.len()),
                    Err(back) => {
                        m = back;
                        peer.common.wait(nonblock, true, || {
                            let pg = peer.inner.lock_irqsave();
                            let pgref = pg.borrow();
                            let lim = peer.limit();
                            (data.len() <= usize::MAX - MSG_OVERHEAD
                                && (pgref.rx_bytes == 0 || (data.len() + MSG_OVERHEAD <= lim && pgref.rx_bytes <= lim - (data.len() + MSG_OVERHEAD))))
                                || pgref.state == State::Closed
                        })?;
                    }
                }
            }
        }
        // stream: as much as fits, in chunks; blocks until all is sent
        let mut done = 0;
        let fast_ring_ok = rights.is_empty()
            && !peer.common.passcred.load_relaxed()
            && !peer.common.passsec.load_relaxed()
            && !peer.common.has_filter.load_relaxed()
            && !data.is_empty();
        if fast_ring_ok {
            while done < data.len()
                invariant done <= data@.len(),
            {
                let mut pg = peer.inner.lock_irqsave();
                if pg.shut_rd || pg.state == State::Closed {
                    vfs::vops::drop_val(pg);
                    return if done > 0 { Ok(done) } else { Err(EPIPE) };
                }
                let lim = self.common.sndbuf.load_relaxed() as usize;
                pg.wr_lim = lim;
                let room = lim.saturating_sub(pg.rx_bytes);
                if room == 0 {
                    vfs::vops::drop_val(pg);
                    let r = peer.common.wait(nonblock, true, || {
                        let p = peer.inner.lock_irqsave();
                        p.rx_bytes < (self.common.sndbuf.load_relaxed() as usize) || p.shut_rd || p.state == State::Closed
                    });
                    if let Err(e) = r { return if done > 0 { Ok(done) } else { Err(e) }; }
                    continue;
                }
                if pg.rx.len() == 0 {
                    let want = (data.len() - done).min(room);
                    let max_cap = pg.stream.len().saturating_add(room);
                    let n = pg.stream.write_slice(&data[done..done + want], max_cap);
                    pg.rx_bytes = pg.rx_bytes.saturating_add(n);
                    vfs::vops::drop_val(pg);
                    peer.note_ipc_send(n);
                    peer.common.wake();
                    done += n;
                    continue;
                }
                let n = unix_stream_chunk(lim, pg.rx_bytes, data.len() - done);
                vfs::vops::drop_val(pg);
                let m = Msg::from_parts(&data[done..done + n], Vec::new(), None, Vec::new(), None, None);
                let _ = peer.enqueue(m, true, usize::MAX);
                done += n;
            }
            return Ok(done);
        }
        let mut rights = Some(rights);
        loop {
            let has_rights = match &rights { Some(r) => !r.is_empty(), None => false };
            if !(done < data.len() || (data.is_empty() && done == 0 && has_rights)) {
                break;
            }
            {
                let p = peer.inner.lock_irqsave();
                if p.shut_rd || p.state == State::Closed { vfs::vops::drop_val(p); return if done > 0 { Ok(done) } else { Err(EPIPE) }; }
            }
            let wlim = self.common.sndbuf.load_relaxed() as usize;
            let cur_rx = {
                let mut p = peer.inner.lock_irqsave();
                p.wr_lim = wlim;
                p.rx_bytes
            };
            let room = wlim.saturating_sub(cur_rx);
            if room == 0 {
                let r = peer.common.wait(nonblock, true, || {
                    let p = peer.inner.lock_irqsave();
                    p.rx_bytes < (self.common.sndbuf.load_relaxed() as usize) || p.shut_rd || p.state == State::Closed
                });
                if let Err(e) = r { return if done > 0 { Ok(done) } else { Err(e) }; }
                continue;
            }
            let n = unix_stream_chunk(wlim, cur_rx, data.len() - done);
            let r_chunk = match rights.take() { Some(r) => r, None => Vec::new() };
            let (r0, rex) = split_rights_vec(r_chunk);
            let mcred = if peer.common.passcred.load_relaxed() { Some(super::cred()) } else { None };
            let msec = if peer.common.passsec.load_relaxed() { Some(crate::selinux::current_proc_ctx()) } else { None };
            let m = Msg::from_parts(&data[done..done + n], Vec::new(), r0, rex, mcred, msec);
            let _ = peer.enqueue(m, true, usize::MAX);
            done += n;
            if data.is_empty() { break; }
        }
        Ok(done)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn recv_with_cred(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>, Option<(u32, u32, u32)>), i32> {
        if flags & MSG_OOB != 0 { return Err(EOPNOTSUPP); }
        let peek = flags & MSG_PEEK != 0;
        let waitall = flags & MSG_WAITALL != 0;
        if self.ty == SOCK_STREAM && !peek && !waitall {
            let mut g = self.inner.lock_irqsave();
            let st = g.state;
            if st == State::Listening || st == State::Unconnected {
                return Err(EINVAL);
            }
            if g.stream.len() != 0 && g.rx.len() == 0 {
                let was_full = g.rx_bytes >= self.limit().min(g.wr_lim);
                let n = g.stream.read_slice(buf);
                g.rx_bytes = g.rx_bytes.saturating_sub(n);
                let pcred = g.peer_cred;
                let peer_opt = if was_full { upgrade_peer(&g.peer) } else { None };
                vfs::vops::drop_val(g);
                self.wake_drained(peer_opt);
                self.note_ipc_recv(n);
                return Ok((n, n, None, Vec::new(), pcred));
            }
            if g.rx.len() == 0 && !unix_is_eof(&g) {
                vfs::vops::drop_val(g);
                self.common.wait(nonblock, false, || self.is_ready())?;
                g = self.inner.lock_irqsave();
                if g.stream.len() != 0 && g.rx.len() == 0 {
                    let was_full = g.rx_bytes >= self.limit().min(g.wr_lim);
                    let n = g.stream.read_slice(buf);
                    g.rx_bytes = g.rx_bytes.saturating_sub(n);
                    let pcred = g.peer_cred;
                    g.last_msg_secctx = g.peer_sec_ctx.clone();
                    let peer_opt = if was_full { upgrade_peer(&g.peer) } else { None };
                    vfs::vops::drop_val(g);
                    self.wake_drained(peer_opt);
                    return Ok((n, n, None, Vec::new(), pcred));
                }
            }
            if g.stream.len() != 0 {
                unix_flush_stream_to_rx(&mut *g);
            }
            if g.rx.len() == 0 {
                let pcred = g.peer_cred;
                vfs::vops::drop_val(g);
                let se = self.common.err.swap(0);
                if se != 0 {
                    return Err(se);
                }
                return Ok((0, 0, None, Vec::new(), pcred));
            }
            vfs::vops::drop_val(g);
        } else {
            if self.ty != SOCK_DGRAM {
                let st = self.inner.lock_irqsave().state;
                if st == State::Listening || (st == State::Unconnected && self.ty == SOCK_STREAM) { return Err(EINVAL); }
                if st == State::Unconnected { return Err(ENOTCONN); }
            }
            // wait for data (or, for streams, EOF)
            if !self.is_ready() {
                self.common.wait(nonblock, false, || self.is_ready())?;
            }
        }
        let mut g = self.inner.lock_irqsave();
        if self.ty == SOCK_STREAM && g.stream.len() != 0 {
            unix_flush_stream_to_rx(&mut *g);
        }
        if self.ty != SOCK_STREAM {
            if peek {
                // unix_dgram_recvmsg() with MSG_PEEK. With SO_PEEK_OFF set, skip
                // whole messages while the offset covers them and start that far
                // into the next (EAGAIN past the queue, as udp.rs does). Return
                // clones of the message's fds (unix_peek_fds()): CRIU's fdstore
                // keeps fds queued on a socket and reads fd n back this way. Then
                // move the offset on by the bytes read (sk_peek_offset_fwd()).
                let poff = self.common.peek_off.load_relaxed();
                let (n, full, from_addr, rights, mcred, msec) = {
                    let gref = g.borrow();
                    if gref.rx.len() == 0 {
                        let pcred = gref.peer_cred;
                        vfs::vops::drop_val(g);
                        return Ok((0, 0, None, Vec::new(), pcred));
                    }
                    let mut idx: usize = 0;
                    let mut skip: usize = 0;
                    if poff >= 0 {
                        let mut rem = poff as usize;
                        while idx < gref.rx.len()
                            invariant
                                0 <= idx <= gref.rx@.len(),
                            decreases gref.rx@.len() - idx,
                        {
                            let ml = gref.rx[idx].len();
                            if rem < ml || (rem == 0 && ml == 0) { break; }
                            rem -= ml;
                            idx += 1;
                        }
                        skip = rem;
                    }
                    if idx >= gref.rx.len() {
                        vfs::vops::drop_val(g);
                        return Err(EAGAIN);
                    }
                    let front = &gref.rx[idx];
                    let fl = front.len();
                    let avail = if skip <= fl { fl - skip } else { 0 };
                    let n = min_usize(buf.len(), avail);
                    if n > 0 {
                        let src = front.payload();
                        vfs::vops::slice_copy(&mut buf[..n], &src[skip..skip + n]);
                    }
                    let from_addr = if self.ty == SOCK_DGRAM {
                        Some(if front.from.is_empty() { af_unix_unnamed() } else { vfs::vops::vec_from_slice(&front.from) })
                    } else {
                        None
                    };
                    let mut rights: Vec<Shared<File>> = Vec::new();
                    let mut ri: usize = 0;
                    while ri < front.rights_extra.len()
                        invariant
                            0 <= ri <= front.rights_extra@.len(),
                        decreases front.rights_extra@.len() - ri,
                    {
                        rights.push(front.rights_extra[ri].clone());
                        ri += 1;
                    }
                    if let Some(r) = &front.right0 {
                        rights.push(r.clone());
                    }
                    let res_cred = match front.cred { Some(c) => Some(c), None => gref.peer_cred };
                    (n, avail, from_addr, rights, res_cred, front.sec_ctx.clone())
                };
                if let Some(sc) = msec {
                    g.borrow_mut().last_msg_secctx = Some(sc);
                }
                vfs::vops::drop_val(g);
                if poff >= 0 {
                    let nv = (poff as usize).saturating_add(n);
                    self.common.peek_off.store(if nv > (i32::MAX as usize) { i32::MAX } else { nv as i32 });
                }
                return Ok((n, full, from_addr, rights, mcred));
            } else {
                let Some(mut m) = g.borrow_mut().rx.pop_front() else {
                    let pcred = g.borrow().peer_cred;
                    vfs::vops::drop_val(g);
                    return Ok((0, 0, None, Vec::new(), pcred));
                };
                let full = m.len();
                let n = min_usize(buf.len(), full);
                if n > 0 {
                    let src = m.payload();
                    vfs::vops::slice_copy(&mut buf[..n], &src[..n]);
                }
                let from_addr = if self.ty == SOCK_DGRAM {
                    Some(if m.from.is_empty() { af_unix_unnamed() } else { vfs::vops::vec_from_slice(&m.from) })
                } else {
                    None
                };
                let rights = m.take_rights_vec();
                let mcred = m.cred;
                let msec = m.sec_ctx;
                let res_cred = {
                    let gref = g.borrow_mut();
                    gref.rx_bytes = unix_rx_bytes_sub(gref.rx_bytes, full);
                    if let Some(sc) = msec {
                        gref.last_msg_secctx = Some(sc);
                    }
                    let res_cred = match mcred { Some(c) => Some(c), None => gref.peer_cred };
                    res_cred
                };
                vfs::vops::drop_val(g);
                self.common.peek_off.store(peek_off_after_read(self.common.peek_off.load_relaxed(), full));
                self.wake_peer();
                self.note_ipc_recv(n);
                return Ok((n, full, from_addr, rights, res_cred));
            }
        }
        if g.borrow().rx.len() == 0 {
            let pcred = g.borrow().peer_cred;
            vfs::vops::drop_val(g);
            let se = self.common.err.swap(0);
            if se != 0 {
                return Err(se);
            }
            return Ok((0, 0, None, Vec::new(), pcred));
        }
        // stream: across messages; rights come with the first message read
        let mut n = 0;
        let mut rights = Vec::new();
        let mut mcred = g.borrow().peer_cred;
        let mut i = 0;
        if peek {
            let mut first_sec: Option<String> = None;
            {
                let gref = g.borrow();
                while n < buf.len() && i < gref.rx.len()
                    invariant
                        0 <= n <= buf@.len(),
                        0 <= i <= gref.rx@.len(),
                {
                    let m = &gref.rx[i];
                    if m.has_rights() && n > 0 { break; }
                    if n == 0 {
                        mcred = match m.cred { Some(c) => Some(c), None => gref.peer_cred };
                        first_sec = m.sec_ctx.clone();
                    }
                    let ml = m.len();
                    if m.off > ml { break; }
                    let k = unix_stream_take(buf.len() - n, ml, m.off);
                    let src = m.payload();
                    vfs::vops::slice_copy(&mut buf[n..n + k], &src[m.off..m.off + k]);
                    n += k;
                    i += 1;
                }
            }
            if first_sec.is_some() {
                g.borrow_mut().last_msg_secctx = first_sec;
            }
        } else {
            loop
                invariant
                    0 <= n <= buf@.len(),
            {
                while n < buf.len()
                    invariant
                        0 <= n <= buf@.len(),
                {
                    let Some(mut m) = g.borrow_mut().rx.pop_front() else { break; };
                    if m.has_rights() && n > 0 {
                        g.borrow_mut().rx.push_front(m);
                        break;
                    }
                    if n == 0 {
                        if m.cred.is_some() {
                            mcred = m.cred;
                        }
                        if m.sec_ctx.is_some() {
                            g.borrow_mut().last_msg_secctx = m.sec_ctx.clone();
                        }
                    }
                    let ml = m.len();
                    if m.off > ml {
                        g.borrow_mut().rx.push_front(m);
                        break;
                    }
                    let k = unix_stream_take(buf.len() - n, ml, m.off);
                    let src = m.payload();
                    vfs::vops::slice_copy(&mut buf[n..n + k], &src[m.off..m.off + k]);
                    n += k;
                    m.off += k;
                    if rights.is_empty() {
                        rights = m.take_rights_vec();
                    }
                    if m.off == ml {
                        let gref = g.borrow_mut();
                        gref.rx_bytes = unix_rx_bytes_sub(gref.rx_bytes, ml);
                    } else {
                        g.borrow_mut().rx.push_front(m);
                        break;
                    }
                }
                if !waitall || n == buf.len() || unix_is_eof(g.borrow()) { break; }
                vfs::vops::drop_val(g);
                self.wake_peer();
                if let Err(e) = self.common.wait(nonblock, false, || self.is_ready()) {
                    return if n > 0 { Ok((n, n, None, rights, mcred)) } else { Err(e) };
                }
                g = self.inner.lock_irqsave();
                if g.stream.len() != 0 {
                    unix_flush_stream_to_rx(&mut *g);
                }
            }
        }
        vfs::vops::drop_val(g);
        self.wake_peer();
        Ok((n, n, None, rights, mcred))
    }

    fn recv(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize, Option<Vec<u8>>, Vec<Shared<File>>), i32> {
        let (n, full, from, rights, _) = self.recv_with_cred(buf, flags, nonblock)?;
        Ok((n, full, from, rights))
    }

    fn recv_no_from(&self, buf: &mut [u8], flags: u32, nonblock: bool) -> Result<(usize, usize), i32> {
        let (n, full, _r0, _rex) = self.recv_fast_scm(buf, flags, nonblock)?;
        Ok((n, full))
    }

    fn shutdown(&self, how: u32) -> Result<(), i32> {
        let peer = {
            let mut g = self.inner.lock_irqsave();
            if self.ty != SOCK_DGRAM && g.state != State::Connected { return Err(ENOTCONN); }
            if how == 0 || how == 2 { g.shut_rd = true; }
            if how == 1 || how == 2 { g.shut_wr = true; }
            upgrade_peer(&g.peer)
        };
        if let Some(p) = peer {
            if how != 0 { p.inner.lock_irqsave().peer_shut_wr = true; }
            p.common.wake();
        }
        self.common.wake();
        Ok(())
    }

    fn sockname(&self) -> Result<Vec<u8>, i32> { Ok(self.name_bytes()) }

    fn peername(&self) -> Result<Vec<u8>, i32> {
        let g = self.inner.lock_irqsave();
        if g.state != State::Connected { return Err(ENOTCONN); }
        let p = upgrade_peer(&g.peer);
        vfs::vops::drop_val(g);
        Ok(match p { Some(p) => p.name_bytes(), None => af_unix_unnamed() })
    }

    fn poll(&self) -> u16 {
        let g = self.inner.lock_irqsave();
        let mut r = 0;
        if g.state == State::Listening {
            if g.backlog.len() != 0 { r |= POLLIN; }
            return r | 0x8000;
        }
        if g.stream.len() != 0 || !vfs::vops::vecdeque_is_empty(&g.rx) { r |= POLLIN; }
        let rcv_shut = g.shut_rd || g.peer_shut_wr;
        if rcv_shut { r |= POLLIN | POLLRDHUP; }
        if (g.shut_rd && g.shut_wr) || g.peer_gone { r |= POLLHUP | POLLIN; }
        let own_shut_wr = g.shut_wr;
        let peer = upgrade_peer(&g.peer);
        let connected = g.state == State::Connected;
        vfs::vops::drop_val(g);
        match peer {
            Some(p) => {
                let mut pg = p.inner.lock_irqsave();
                let out_lim = if self.ty == SOCK_STREAM { self.common.sndbuf.load_relaxed() as usize } else { p.limit() };
                // unix_dgram_poll(): not writable while the peer's queue is
                // past its max_dgram_qlen, unless we are that peer's peer.
                let qlen_ok = self.ty != SOCK_DGRAM || pg.rx.len() <= p.max_qlen || match upgrade_peer(&pg.peer) {
                    Some(pp) => match self.me.upgrade() {
                        Some(me_s) => Shared::ptr_eq(&pp, &me_s),
                        None => false,
                    },
                    None => false,
                };
                // unix_writable(): a datagram or seqpacket socket is writable
                // only while at most a quarter of the room is in use, so a
                // full queue is not reported writable after one dequeue.
                let room_ok = if self.ty == SOCK_STREAM { pg.rx_bytes < out_lim } else { pg.rx_bytes <= out_lim / 4 };
                if room_ok && qlen_ok {
                    r |= POLLOUT;
                } else if self.ty == SOCK_DGRAM {
                    // unix_dgram_peer_wake_me(): ask the peer to wake us when
                    // it takes a message; registered under its lock, so a
                    // dequeue after this check finds us.
                    let pgm = pg.borrow_mut();
                    let mut have = false;
                    let mut wi: usize = 0;
                    while wi < pgm.poll_waiters.len()
                        decreases pgm.poll_waiters@.len() - wi,
                    {
                        if WeakShared::ptr_eq(&pgm.poll_waiters[wi], &self.me) { have = true; }
                        wi += 1;
                    }
                    if !have { pgm.poll_waiters.push(self.me.clone()); }
                }
                // unix_shutdown(): the peer's SHUT_RD sets our SEND_SHUTDOWN;
                // with our receive side shut too, sk_shutdown == SHUTDOWN_MASK.
                if self.ty != SOCK_DGRAM && rcv_shut && (own_shut_wr || pg.shut_rd) { r |= POLLHUP; }
            }
            None if self.ty == SOCK_DGRAM => r |= POLLOUT,
            None => if connected { r |= POLLOUT; },
        }
        if self.ty != SOCK_DGRAM && !connected && r & POLLHUP == 0 && self.inner.lock_irqsave().state == State::Unconnected { r |= POLLOUT | POLLHUP; }
        r
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        const SIOCINQ: u32 = 0x541b;
        const SIOCOUTQ: u32 = 0x5411;
        match cmd {
            SIOCINQ => {
                let g = self.inner.lock_irqsave();
                let n = if self.ty == SOCK_STREAM {
                    let gref = g.borrow();
                    let mut sum: usize = gref.stream.len();
                    let mut k: usize = 0;
                    while k < gref.rx.len()
                        invariant 0 <= k <= gref.rx@.len(),
                        decreases gref.rx@.len() - k,
                    {
                        let r = &gref.rx[k];
                        let rl = r.len();
                        if r.off <= rl {
                            sum = sum.saturating_add(rl - r.off);
                        }
                        k += 1;
                    }
                    sum
                } else {
                    match vfs::vops::vecdeque_front(&g.borrow().rx) { Some(m) => m.len(), None => 0 }
                };
                vfs::vops::drop_val(g);
                if write_val(arg, &(n as i32)).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            SIOCOUTQ => {
                if write_val(arg, &0i32).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            _ => super::dev_ioctl_fam(&self.common.ns, super::AF_INET, cmd, arg),
        }
    }

    fn peercred(&self) -> Option<(u32, u32, u32)> { self.inner.lock_irqsave().peer_cred }
    fn peersec(&self) -> Option<String> { self.inner.lock_irqsave().peer_sec_ctx.clone() }
    fn recv_secctx(&self) -> Option<String> { self.inner.lock_irqsave().last_msg_secctx.clone() }

    #[verifier::exec_allows_no_decreases_clause]
    fn release(&self) {
        let (peer, mut backlog, bound_abs, node, rx, had_unread, waiters) = {
            let mut g = self.inner.lock_irqsave();
            let had_unread = g.stream.len() != 0 || !vfs::vops::vecdeque_is_empty(&g.rx);
            g.state = State::Closed;
            g.stream = crate::process::PipeRing::new();
            let rx = vfs::vops::mem_replace(&mut g.rx, VecDeque::new());
            g.rx_bytes = 0;
            let bl = vfs::vops::mem_replace(&mut g.backlog, VecDeque::new());
            let w = vfs::vops::mem_replace(&mut g.poll_waiters, Vec::new());
            (g.peer.take(), bl, g.bound_abstract.take(), g.bound_at.take(), rx, had_unread, w)
        };
        // unix_release_sock(): wake_up_interruptible_all(&u->peer_wait), so a
        // sender polling for room here sees this socket gone.
        let mut wi: usize = 0;
        while wi < waiters.len()
            decreases waiters@.len() - wi,
        {
            if let Some(w) = waiters[wi].upgrade() { w.common.wake(); }
            wi += 1;
        }
        if let Some(p) = upgrade_peer(&peer) {
            if self.ty != SOCK_DGRAM {
                if had_unread {
                    p.common.err.store(ECONNRESET);
                }
                let mut pg = p.inner.lock_irqsave();
                pg.peer_gone = true;
                pg.peer_shut_wr = true;
            }
            p.common.wake();
        }
        if let Some((m, i)) = node {
            let mut nt = NODES.lock_irqsave();
            let remove_it = match nt.get(&(m, i)) {
                Some(w) => WeakShared::ptr_eq(w, &self.me) || w.strong_count() == 0,
                None => false,
            };
            if remove_it {
                nt.remove(&(m, i));
            }
        }
        if let Some(abs_key) = bound_abs {
            let key = (self.common.ns.id, abs_key);
            let mut at = ABSTRACT.lock_irqsave();
            let remove_it = match at.get(&key) {
                Some(w) => WeakShared::ptr_eq(w, &self.me) || w.strong_count() == 0,
                None => false,
            };
            if remove_it {
                at.remove(&key);
            }
        }
        self.common.wake();
        if !vfs::vops::vecdeque_is_empty(&rx) || !vfs::vops::vecdeque_is_empty(&backlog) {
            let tid = crate::sched::current_arc().id;
            let mut rx_opt = Some(rx);
            let is_outer = {
                let mut dq = UNIX_DEFER_Q.lock_irqsave();
                if let Some(q) = dq.get_mut(&tid) {
                    if let Some(r) = rx_opt.take() {
                        if !vfs::vops::vecdeque_is_empty(&r) {
                            q.push_back(UnixDropWork::Rx(r));
                        }
                    }
                    while let Some(s) = backlog.pop_front() {
                        q.push_back(UnixDropWork::Backlog(s));
                    }
                    false
                } else {
                    dq.insert(tid, VecDeque::new());
                    true
                }
            };
            if is_outer {
                // SCM_RIGHTS files still in flight close here, unlocked and iteratively
                // so deeply chained AF_UNIX sockets do not overflow the kernel stack.
                vfs::vops::drop_val(rx_opt);
                while let Some(s) = backlog.pop_front() {
                    s.release();
                }
                loop {
                    let next = {
                        let mut dq = UNIX_DEFER_Q.lock_irqsave();
                        let popped = match dq.get_mut(&tid) {
                            Some(q) => q.pop_front(),
                            None => None,
                        };
                        if popped.is_none() {
                            dq.remove(&tid);
                        }
                        popped
                    };
                    match next {
                        Some(UnixDropWork::Rx(m)) => vfs::vops::drop_val(m),
                        Some(UnixDropWork::Backlog(s)) => s.release(),
                        None => break,
                    }
                }
            }
        }
    }
}

impl Unix {
    /// A stream that was full has room again: wake the sender's pollers, and
    /// the writers, which sleep on this (the receiving) socket's queue.
    fn wake_drained(&self, peer_opt: Option<Shared<Unix>>) {
        if let Some(p) = peer_opt {
            p.common.wake();
            self.common.wq.wake_all();
        }
    }

    fn wake_peer(&self) {
        let (p, waiters) = {
            let mut g = self.inner.lock_irqsave();
            let w = vfs::vops::mem_replace(&mut g.poll_waiters, Vec::new());
            (upgrade_peer(&g.peer), w)
        };
        if let Some(p) = p { p.common.wake(); }
        let mut wi: usize = 0;
        while wi < waiters.len()
            decreases waiters@.len() - wi,
        {
            if let Some(w) = waiters[wi].upgrade() { w.common.wake(); }
            wi += 1;
        }
        self.common.wq.wake_all();
        self.common.hub.notify();
    }
}

pub fn table(net: &super::ns::NetNs) -> Vec<(usize, u32, u32, u64, alloc::string::String)> {
    let mut all = ALL_UNIX.lock_irqsave();
    {
        let mut old = vfs::vops::mem_replace(&mut *all, Vec::new());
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
                if w.strong_count() > 0 { all.push(w); }
            }
        }
    }
    let mut out = Vec::new();
    let all_ref = all.borrow();
    let mut wi: usize = 0;
    while wi < all_ref.len()
        invariant 0 <= wi <= all_ref@.len(),
        decreases all_ref@.len() - wi,
    {
        let Some(s) = all_ref[wi].upgrade() else { wi += 1; continue };
        wi += 1;
        if s.common.ns.id != net.id { continue; }
        let g = s.inner.lock_irqsave();
        let flags = if g.state == State::Listening { 0x10000 } else { 0 };
        let st = match g.state {
            State::Connected => 3,
            _ => 1,
        };
        let path = match &g.name {
            Some(n) if n.len() > 2 && n[2] == 0 => {
                let mut p = String::from("@");
                p.push_str(lossy_utf8(&n[3..]).as_str());
                p
            }
            Some(n) if n.len() > 2 => lossy_utf8(cstr_prefix(&n[2..])),
            _ => String::new(),
        };
        let path_out = if path.is_empty() {
            let mut st_s = String::new();
            vfs::vops::push_dec_u64(&mut st_s, st as u64);
            st_s
        } else {
            path
        };
        out.push((Shared::strong_count(&s), flags, s.ty, super::socket_inode(s.common.cookie), path_out));
    }
    out
}

} // verus!
