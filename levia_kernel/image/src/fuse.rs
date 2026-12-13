// SPDX-License-Identifier: Apache-2.0
//! FUSE character device (/dev/fuse) + FUSE VFS client and fusectl/virtiofs registration.
extern crate alloc;
use crate::process::Kind;
use crate::sched::WaitQueue;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{Attr, CharDevice, CharDeviceNode, DirEntry, FileSystem, FsOp, FsOpReply, Ino, SetAttr, SetAttrExt, StatFs, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_io::fuse::*;

verus! {


struct FuseReply {
    done: bool,
    err: i32,
    payload: Vec<u8>,
}

enum FuseInitPhase {
    NotQueued,
    Pending(u64),
    Ready(#[allow(dead_code)] FuseInitParams),
    Failed(i32),
}

struct FuseConnState {
    next_unique: u64,
    pending: VecDeque<Vec<u8>>,
    waiters: BTreeMap<u64, FuseReply>,
    closed: bool,
    init: FuseInitPhase,
}

exec static FUSE_CONN_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static FUSE_CONNS_CLASS: LockClass = LockClass::new("fuse_conns");
exec static FUSE_CONNS: SpinLock<BTreeMap<u64, WeakShared<FuseConn>>> = SpinLock::new(&FUSE_CONNS_CLASS, BTreeMap::new());
exec static FUSE_CONN_CLASS: LockClass = LockClass::new("fuse_conn");
exec static FUSE_REQ_WQ: LockClass = LockClass::new("fuse_req_wq");
exec static FUSE_REP_WQ: LockClass = LockClass::new("fuse_rep_wq");
exec static FUSE_POLL_WQ_CLASS: LockClass = LockClass::new("fuse_poll_wq");
exec static FUSE_FH_CLASS: LockClass = LockClass::new("fuse_fhs");
exec static FUSE_NODES_CLASS: LockClass = LockClass::new("fuse_nodes");
exec static FUSE_BACKING_CLASS: LockClass = LockClass::new("fuse_backings");

pub struct FuseConn {
    conn_id: u64,
    st: SpinLock<FuseConnState>,
    req_wq: WaitQueue,
    rep_wq: WaitQueue,
    pub edge_gen: AtomicU64Cell,
    pub poll_wq: SpinLock<Option<Arc<WaitQueue>>>,
    init_max_write: AtomicU32Cell,
    init_flags: AtomicU32Cell,
    init_flags2: AtomicU32Cell,
    next_backing_id: AtomicU32Cell,
    backings: SpinLock<BTreeMap<i32, Shared<crate::process::File>>>,
}

#[derive(Clone)]
struct FuseOpenEntry {
    fh: u64,
    writable: bool,
    backing: Option<Shared<crate::process::File>>,
}

struct FuseConnHandle(Shared<FuseConn>);

fn fuse_waiter_done(st: &FuseConnState, unique: u64, default_done: bool) -> bool {
    match st.waiters.get(&unique) {
        Some(r) => r.done,
        None => default_done,
    }
}

fn fuse_init_done_or_closed(st: &FuseConnState) -> bool {
    if st.closed {
        return true;
    }
    match st.init {
        FuseInitPhase::Pending(u) => fuse_waiter_done(st, u, true),
        _ => true,
    }
}

fn fuse_bytes_to_string_lossy(b: &[u8]) -> String {
    if vfs::vops::is_valid_utf8(b) {
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) {
            return s;
        }
    }
    let mut s = String::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < 0x80 {
            s.push(c as char);
        } else {
            s.push('?');
        }
        i += 1;
    }
    s
}

impl FuseConn {
    #[verifier::exec_allows_no_decreases_clause]
    pub fn roundtrip(&self, opcode: u32, nodeid: u64, body: &[u8]) -> Result<Vec<u8>, i32> {
        let cred = crate::perm::current();
        let (uid, gid) = (cred.fsuid, cred.fsgid);
        let pid = match crate::process::current_process() {
            Some(p) => p.pid,
            None => 1,
        };

        if opcode != FUSE_INIT {
            loop {
                let mut wake_reqs = false;
                let mut need_wait = false;
                {
                    let mut gg = self.st.lock_irqsave();
                    let g = gg.borrow_mut();
                    match g.init {
                        FuseInitPhase::Ready(_) => break,
                        FuseInitPhase::Failed(e) => return Err(e),
                        FuseInitPhase::NotQueued => {
                            if g.closed {
                                g.init = FuseInitPhase::Failed(ENOTCONN_ERR);
                                return Err(ENOTCONN_ERR);
                            }
                            let cur_u = if g.next_unique < FUSE_UNIQUE_MIN { FUSE_UNIQUE_MIN } else { g.next_unique };
                            let (u, next_u) = alloc_unique_id(cur_u)?;
                            let init_in = build_init_in();
                            let (hdr, len) = encode_in_header(init_in.len(), FUSE_INIT, u, 0, uid, gid, pid)?;
                            g.next_unique = next_u;
                            let mut msg = Vec::with_capacity(len);
                            vfs::vops::vec_extend_from_slice(&mut msg, &hdr);
                            vfs::vops::vec_extend_from_slice(&mut msg, &init_in);
                            g.waiters.insert(u, FuseReply { done: false, err: 0, payload: Vec::new() });
                            g.pending.push_back(msg);
                            g.init = FuseInitPhase::Pending(u);
                            wake_reqs = true;
                        }
                        FuseInitPhase::Pending(init_u) => {
                            if g.closed {
                                g.init = FuseInitPhase::Failed(ENOTCONN_ERR);
                                return Err(ENOTCONN_ERR);
                            }
                            if fuse_waiter_done(g, init_u, false) {
                                let Some(rep) = g.waiters.remove(&init_u) else { return Err(EIO); };
                                if rep.err != 0 {
                                    let e = if rep.err == i32::MIN { EIO } else if rep.err < 0 { -rep.err } else { rep.err };
                                    g.init = FuseInitPhase::Failed(e);
                                    return Err(e);
                                }
                                match negotiate_fuse_init(rep.payload.as_slice()) {
                                    Ok(params) => {
                                        self.init_max_write.store(params.max_write);
                                        self.init_flags.store(params.flags);
                                        self.init_flags2.store(params.flags2);
                                        g.init = FuseInitPhase::Ready(params);
                                        break;
                                    }
                                    Err(e) => {
                                        g.init = FuseInitPhase::Failed(e);
                                        return Err(e);
                                    }
                                }
                            }
                            need_wait = true;
                        }
                    }
                }
                if wake_reqs {
                    self.edge_gen.fetch_add(1);
                    self.req_wq.wake_all();
                    let pwq = self.poll_wq.lock_irqsave().clone();
                    if let Some(wq) = pwq {
                        wq.wake_all();
                    }
                    crate::anon::global_poll_hub().notify();
                }
                if need_wait {
                    if crate::signal::pending_for_current() {
                        return Err(EINTR);
                    }
                    self.rep_wq.wait_until_interruptible(|| {
                        let gg = self.st.lock_irqsave();
                        fuse_init_done_or_closed(gg.borrow()) || crate::signal::pending_for_current()
                    });
                }
            }
        }

        let expect_reply = opcode != FUSE_FORGET;
        let unique = {
            let mut gg = self.st.lock_irqsave();
            let g = gg.borrow_mut();
            if g.closed { return Err(ENOTCONN_ERR); }
            let cur_u = if g.next_unique < FUSE_UNIQUE_MIN { FUSE_UNIQUE_MIN } else { g.next_unique };
            let (u, next_u) = alloc_unique_id(cur_u)?;
            let (hdr, len) = encode_in_header(body.len(), opcode, u, nodeid, uid, gid, pid)?;
            g.next_unique = next_u;
            let mut msg = Vec::with_capacity(len);
            vfs::vops::vec_extend_from_slice(&mut msg, &hdr);
            vfs::vops::vec_extend_from_slice(&mut msg, body);
            if expect_reply {
                g.waiters.insert(u, FuseReply { done: false, err: 0, payload: Vec::new() });
            }
            g.pending.push_back(msg);
            u
        };
        self.edge_gen.fetch_add(1);
        self.req_wq.wake_all();
        let pwq = self.poll_wq.lock_irqsave().clone();
        if let Some(wq) = pwq {
            wq.wake_all();
        }
        crate::anon::global_poll_hub().notify();
        if !expect_reply {
            return Ok(Vec::new());
        }
        loop {
            {
                let mut gg = self.st.lock_irqsave();
                let g = gg.borrow_mut();
                if g.closed {
                    g.waiters.remove(&unique);
                    return Err(ENOTCONN_ERR);
                }
                if fuse_waiter_done(g, unique, true) {
                    let Some(rep) = g.waiters.remove(&unique) else { return Err(EIO); };
                    return if rep.err == i32::MIN { Err(EIO) } else if rep.err < 0 { Err(-rep.err) } else if rep.err > 0 { Err(rep.err) } else { Ok(rep.payload) };
                }
            }
            if crate::signal::pending_for_current() {
                self.st.lock_irqsave().waiters.remove(&unique);
                return Err(EINTR);
            }
            self.rep_wq.wait_until_interruptible(|| {
                let gg = self.st.lock_irqsave();
                let g = gg.borrow();
                g.closed || fuse_waiter_done(g, unique, true) || crate::signal::pending_for_current()
            });
        }
    }

    fn close_conn(&self) {
        FUSE_CONNS.lock_irqsave().remove(&self.conn_id);
        let old_backings = vfs::vops::mem_replace(&mut *self.backings.lock_irqsave(), BTreeMap::new());
        vfs::vops::drop_val(old_backings);
        self.st.lock_irqsave().closed = true;
        self.edge_gen.fetch_add(1);
        self.req_wq.wake_all();
        self.rep_wq.wake_all();
        let pwq = self.poll_wq.lock_irqsave().clone();
        if let Some(wq) = pwq {
            wq.wake_all();
        }
        crate::anon::global_poll_hub().notify();
    }

    fn poll_conn(&self) -> u16 {
        let g = self.st.lock_irqsave();
        (if g.closed { 0x10 /* POLLHUP */ } else { 4 /* POLLOUT */ })
            | if g.pending.len() == 0 { 0 } else { 1 /* POLLIN */ }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read_conn(&self, _off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        loop {
            {
                let mut g = self.st.lock_irqsave();
                if let Some(msg) = g.pending.pop_front() {
                    if buf.len() < msg.len() {
                        g.pending.push_front(msg);
                        return Err(EINVAL);
                    }
                    self.edge_gen.fetch_add(1);
                    let mlen = msg.len();
                    vfs::vops::slice_copy(&mut buf[..mlen], msg.as_slice());
                    return Ok(mlen);
                }
                if g.closed { return Err(ENODEV); }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(EINTR); }
            self.req_wq.wait_until_interruptible(|| {
                let g = self.st.lock_irqsave();
                (g.pending.len() != 0) || g.closed || crate::signal::pending_for_current()
            });
        }
    }

    fn write_conn(&self, _off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let (len, err, unique) = parse_out_header(buf)?;
        let payload = if FUSE_OUT_HEADER_LEN <= len && len <= buf.len() {
            vfs::vops::vec_from_slice(&buf[FUSE_OUT_HEADER_LEN..len])
        } else {
            return Err(EINVAL);
        };
        {
            let mut g = self.st.lock_irqsave();
            let Some(rep) = g.waiters.get_mut(&unique) else { return Err(ENOENT) };
            rep.done = true;
            rep.err = err;
            rep.payload = payload;
        }
        self.rep_wq.wake_all();
        Ok(buf.len())
    }
    fn ioctl_conn(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        match cmd {
            FUSE_DEV_IOC_BACKING_OPEN => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let mut buf = [0u8; 16];
                if crate::uaccess::copy_from_user(&mut buf, arg).is_err() {
                    return Err(EFAULT);
                }
                let bfd = decode_fuse_backing_map(&buf)?;
                let bf = crate::syscall::file(bfd)?;
                if bf.is_path() || (!bf.readable() && !bf.writable()) {
                    return Err(EBADF);
                }
                match &bf.kind {
                    Kind::Inode { fs, .. } => {
                        if vfs::vops::str_eq(fs.name(), "fuse") {
                            return Err(EINVAL);
                        }
                    }
                    _ => return Err(EINVAL),
                }
                let raw_id = self.next_backing_id.fetch_add(1);
                if raw_id == 0 || raw_id > (i32::MAX as u32) {
                    return Err(ENOSPC);
                }
                let id = raw_id as i32;
                let old_b = self.backings.lock_irqsave().insert(id, bf);
                vfs::vops::drop_val(old_b);
                Ok(id as i64)
            }
            FUSE_DEV_IOC_BACKING_CLOSE => {
                let raw: u32 = match crate::uaccess::read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                if raw == 0 || raw > (i32::MAX as u32) {
                    return Err(EINVAL);
                }
                let id = raw as i32;
                let removed_b = self.backings.lock_irqsave().remove(&id);
                let found = removed_b.is_some();
                vfs::vops::drop_val(removed_b);
                if !found {
                    return Err(ENOENT);
                }
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

const ENOTCONN_ERR: i32 = 107;

impl CharDevice for FuseConnHandle {
    fn fuse_conn_id(&self) -> Option<u64> { Some(self.0.conn_id) }
    fn close(&self) { self.0.close_conn(); }
    fn poll(&self) -> u16 { self.0.poll_conn() }
    fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> { self.0.read_conn(off, buf, nonblock) }
    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> { self.0.write_conn(off, buf) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { self.0.ioctl_conn(cmd, arg) }
}

pub struct FuseDev;

impl CharDevice for FuseDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EPERM) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EPERM) }
}

impl CharDeviceNode for FuseDev {
    fn open(&self, _flags: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        let conn_id = FUSE_CONN_ID.fetch_add(1);
        let conn = Shared::new(FuseConn {
            conn_id,
            st: SpinLock::new(&FUSE_CONN_CLASS, FuseConnState {
                next_unique: 2,
                pending: VecDeque::new(),
                waiters: BTreeMap::new(),
                closed: false,
                init: FuseInitPhase::NotQueued,
            }),
            req_wq: WaitQueue::with_class(&FUSE_REQ_WQ),
            rep_wq: WaitQueue::with_class(&FUSE_REP_WQ),
            edge_gen: AtomicU64Cell::new(0),
            poll_wq: SpinLock::new(&FUSE_POLL_WQ_CLASS, None),
            init_max_write: AtomicU32Cell::new(FUSE_DEFAULT_MAX_WRITE),
            init_flags: AtomicU32Cell::new(0),
            init_flags2: AtomicU32Cell::new(0),
            next_backing_id: AtomicU32Cell::new(1),
            backings: SpinLock::new(&FUSE_BACKING_CLASS, BTreeMap::new()),
        });
        FUSE_CONNS.lock_irqsave().insert(conn_id, Shared::downgrade(&conn));
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(FuseConnHandle(conn)))))
    }
}

pub struct FuseFs {
    sb_id: usize,
    conn: Shared<FuseConn>,
    default_permissions: bool,
    open_fhs: SpinLock<BTreeMap<Ino, FuseOpenEntry>>,
    nodes: SpinLock<BTreeMap<Ino, (Ino, String)>>,
}

impl FuseFs {
    fn record_node(&self, child: Ino, parent: Ino, name: &str) {
        if child != 0 && child != 1 {
            self.nodes.lock_irqsave().insert(child, (parent, String::from(name)));
        }
    }

    fn resolve_open_entry(&self, rep: &[u8], off: usize, writable: bool) -> FuseOpenEntry {
        let (fh, open_flags, backing_id) = decode_fuse_open_out(rep, off);
        let backing = if (open_flags & FOPEN_PASSTHROUGH) != 0
            && backing_id > 0
            && (self.conn.init_flags2.load() & FUSE_PASSTHROUGH_FLAGS2) != 0
        {
            match self.conn.backings.lock_irqsave().get(&backing_id) {
                Some(f) => Some(f.clone()),
                None => None,
            }
        } else {
            None
        };
        FuseOpenEntry { fh, writable, backing }
    }
}

pub fn mount_fuse(opts: &str) -> Result<vfs::FsHandle, i32> {
    let mo = vfs::parse_mount_opts("fuse", opts)?;
    let Some(fd) = mo.fuse_fd else { return Err(EINVAL); };
    let f = crate::syscall::file(fd)?;
    let Kind::Chr { dev, .. } = &f.kind else { return Err(EINVAL) };
    let Some(id) = dev.fuse_conn_id() else { return Err(EINVAL); };
    let conn_opt = {
        let tbl = FUSE_CONNS.lock_irqsave();
        match tbl.get(&id) {
            Some(w) => w.upgrade(),
            None => None,
        }
    };
    let Some(conn) = conn_opt else { return Err(EINVAL); };

    let cred = crate::perm::current();
    let (uid, gid) = (cred.fsuid, cred.fsgid);
    let pid = match crate::process::current_process() {
        Some(p) => p.pid,
        None => 1,
    };
    let mut queued = false;
    {
        let mut gg = conn.st.lock_irqsave();
        let g = gg.borrow_mut();
        if g.closed {
            return Err(ENOTCONN_ERR);
        }
        if matches!(g.init, FuseInitPhase::NotQueued) {
            let cur_u = if g.next_unique < FUSE_UNIQUE_MIN { FUSE_UNIQUE_MIN } else { g.next_unique };
            let (u, next_u) = alloc_unique_id(cur_u)?;
            let init_in = build_init_in();
            let (hdr, len) = encode_in_header(init_in.len(), FUSE_INIT, u, 0, uid, gid, pid)?;
            g.next_unique = next_u;
            let mut msg = Vec::with_capacity(len);
            vfs::vops::vec_extend_from_slice(&mut msg, &hdr);
            vfs::vops::vec_extend_from_slice(&mut msg, &init_in);
            g.waiters.insert(u, FuseReply { done: false, err: 0, payload: Vec::new() });
            g.pending.push_back(msg);
            g.init = FuseInitPhase::Pending(u);
            queued = true;
        }
    }
    if queued {
        conn.edge_gen.fetch_add(1);
        conn.req_wq.wake_all();
        let pwq = conn.poll_wq.lock_irqsave().clone();
        if let Some(wq) = pwq {
            wq.wake_all();
        }
        crate::anon::global_poll_hub().notify();
    }
    Ok(vfs::FsHandle::new(Arc::new(FuseFs {
        sb_id: vfs::alloc_sb_id(),
        conn,
        default_permissions: mo.fuse_default_permissions,
        open_fhs: SpinLock::new(&FUSE_FH_CLASS, BTreeMap::new()),
        nodes: SpinLock::new(&FUSE_NODES_CLASS, BTreeMap::new()),
    })))
}

fn read_le_u64_prefix(b: &[u8], off: usize) -> u64
    requires
        off + 8 <= b@.len(),
{
    vfs::vops::u64_from_le([
        b[off], b[off + 1], b[off + 2], b[off + 3],
        b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

fn read_le_u32_prefix(b: &[u8], off: usize) -> u32
    requires
        off + 4 <= b@.len(),
{
    vfs::vops::u32_from_le([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn write_le_u64_into(dst: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dst_len = dst.len();
    let le = vfs::vops::u64_to_le(v);
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            off + 8 <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            dst@.len() == _dst_len,
            _dst_len <= usize::MAX,
        decreases 8 - i,
    {
        dst[off + i] = le[i];
        i += 1;
    }
}

fn write_le_u32_into(dst: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dst_len = dst.len();
    let le = vfs::vops::u32_to_le(v);
    let mut i: usize = 0;
    while i < 4
        invariant
            0 <= i <= 4,
            off + 4 <= dst@.len(),
            dst@.len() == old(dst)@.len(),
            dst@.len() == _dst_len,
            _dst_len <= usize::MAX,
        decreases 4 - i,
    {
        dst[off + i] = le[i];
        i += 1;
    }
}

impl FileSystem for FuseFs {
    fn name(&self) -> &'static str { "fuse" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { 1 }
    fn default_permissions(&self) -> bool { self.default_permissions }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        if vfs::vops::str_eq(name, ".") {
            return Ok(dir);
        }
        if vfs::vops::str_eq(name, "..") {
            if dir == 1 {
                return Ok(1);
            }
            let g = self.nodes.lock_irqsave();
            return match g.get(&dir) {
                Some((parent, _)) => Ok(*parent),
                None => Err(ENOENT),
            };
        }
        let mut body = Vec::with_capacity(name.len().saturating_add(1));
        vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        let rep = self.conn.roundtrip(FUSE_LOOKUP, dir, body.as_slice())?;
        if rep.len() < 40 { return Err(ENOENT); }
        let nodeid = read_le_u64_prefix(rep.as_slice(), 0);
        if nodeid == 0 { return Err(ENOENT); }
        self.record_node(nodeid, dir, name);
        Ok(nodeid)
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        let body = [0u8; 16];
        let rep = self.conn.roundtrip(FUSE_GETATTR, ino, &body)?;
        let ae = decode_fuse_attr_ext(rep.as_slice(), 16)?;
        let mut attr = ae.attr;
        let pt_backing = {
            let g = self.open_fhs.lock_irqsave();
            match g.get(&ino) {
                Some(e) => match &e.backing {
                    Some(b) => Some(b.clone()),
                    None => None,
                },
                None => None,
            }
        };
        if let Some(bf) = pt_backing {
            if let Kind::Inode { fs: bfs, loc: bloc, .. } = &bf.kind {
                if let Ok(ba) = bfs.getattr(bloc.ino) {
                    attr.size = ba.size;
                    attr.blocks = ba.blocks;
                    attr.mtime = ba.mtime;
                    attr.ctime = ba.ctime;
                }
            }
        }
        Ok(attr)
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        let existing = {
            let g = self.open_fhs.lock_irqsave();
            match g.get(&ino) {
                Some(v) => Some(v.clone()),
                None => None,
            }
        };
        let entry = match existing {
            Some(e) => e,
            None => {
                let rep = self.conn.roundtrip(FUSE_OPEN, ino, &[0u8; 8])?;
                let e = self.resolve_open_entry(rep.as_slice(), 0, false);
                self.open_fhs.lock_irqsave().insert(ino, e.clone());
                e
            }
        };
        if let Some(ref bf) = entry.backing {
            if !bf.readable() {
                return Err(EACCES);
            }
            if let Kind::Inode { fs: bfs, loc: bloc, .. } = &bf.kind {
                return bfs.read(bloc.ino, off, buf);
            }
        }
        let mut rb = [0u8; 40];
        write_le_u64_into(&mut rb, 0, entry.fh);
        write_le_u64_into(&mut rb, 8, off);
        write_le_u32_into(&mut rb, 16, buf.len() as u32);
        let data = self.conn.roundtrip(FUSE_READ, ino, &rb)?;
        let n = if buf.len() < data.len() { buf.len() } else { data.len() };
        vfs::vops::slice_copy(&mut buf[..n], &data.as_slice()[..n]);
        Ok(n)
    }

    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let existing = {
            let g = self.open_fhs.lock_irqsave();
            match g.get(&ino) {
                Some(v) => Some(v.clone()),
                None => None,
            }
        };
        let entry = match existing {
            Some(e) if e.writable => e,
            old => {
                let mut open_in = [0u8; 8];
                write_le_u32_into(&mut open_in, 0, 2);
                let rep = self.conn.roundtrip(FUSE_OPEN, ino, &open_in)?;
                let e = self.resolve_open_entry(rep.as_slice(), 0, true);
                self.open_fhs.lock_irqsave().insert(ino, e.clone());
                if let Some(old_e) = old {
                    let _ = self.conn.roundtrip(FUSE_RELEASE, ino, &encode_release_in(old_e.fh, 0));
                }
                e
            }
        };
        if let Some(ref bf) = entry.backing {
            if !bf.writable() {
                return Err(EROFS);
            }
            if let Kind::Inode { ns: bns, fs: bfs, loc: bloc } = &bf.kind {
                if bns.is_ro(*bloc) {
                    return Err(EROFS);
                }
                return bfs.write(bloc.ino, off, buf);
            }
        }
        let raw_mw = self.conn.init_max_write.load();
        let mw = if raw_mw < FUSE_MIN_MAX_WRITE {
            FUSE_MIN_MAX_WRITE
        } else if raw_mw > FUSE_MAX_MAX_WRITE {
            FUSE_MAX_MAX_WRITE
        } else {
            raw_mw
        };
        let take = clamp_write_len(buf.len(), mw);
        let mut wb = vfs::vops::vec_zeroed(40);
        write_le_u64_into(wb.as_mut_slice(), 0, entry.fh);
        write_le_u64_into(wb.as_mut_slice(), 8, off);
        write_le_u32_into(wb.as_mut_slice(), 16, take as u32);
        vfs::vops::vec_extend_from_slice(&mut wb, &buf[..take]);
        let r = self.conn.roundtrip(FUSE_WRITE, ino, wb.as_slice())?;
        if r.len() < 4 { return Err(EIO); }
        Ok(read_le_u32_prefix(r.as_slice(), 0) as usize)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        let fh = match self.conn.roundtrip(FUSE_OPENDIR, dir, &[0u8; 8]) {
            Ok(r) if r.len() >= 8 => read_le_u64_prefix(r.as_slice(), 0),
            _ => 0,
        };
        let mut out: Vec<DirEntry> = Vec::new();
        out.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        out.push(DirEntry { ino: 1, name: String::from(".."), dtype: 4 });
        let mut off = 0u64;
        loop {
            let mut rb = [0u8; 40];
            write_le_u64_into(&mut rb, 0, fh);
            write_le_u64_into(&mut rb, 8, off);
            write_le_u32_into(&mut rb, 16, 4096);
            let data = self.conn.roundtrip(FUSE_READDIR, dir, &rb)?;
            if data.is_empty() { break; }
            let mut pos = 0usize;
            while let Some((ino, next_off, namelen, dtype, next_pos)) = fuse_dirent_step(data.as_slice(), pos) {
                let Some(dstart) = pos.checked_add(FUSE_DIRENT_HDR_LEN) else { break; };
                let Some(dend) = dstart.checked_add(namelen) else { break; };
                let nm = if dend <= data.len() {
                    match vfs::vops::bytes_slice_to_utf8_string(&data.as_slice()[dstart..dend]) {
                        Ok(s) => s,
                        Err(_) => String::new(),
                    }
                } else {
                    String::new()
                };
                if !vfs::vops::str_eq(&nm, ".") && !vfs::vops::str_eq(&nm, "..") {
                    out.push(DirEntry { ino, name: nm, dtype });
                }
                off = next_off;
                pos = next_pos;
            }
            if data.len() < 4096 { break; }
        }
        let _ = self.conn.roundtrip(FUSE_RELEASEDIR, dir, &encode_release_in(fh, 0));
        Ok(out)
    }

    fn find_child_name(&self, dir: Ino, child: Ino) -> vfs::Result<Option<String>> {
        {
            let g = self.nodes.lock_irqsave();
            if let Some((parent, name)) = g.get(&child) {
                if *parent == dir {
                    return Ok(Some(name.clone()));
                }
            }
        }
        let ents = self.readdir(dir)?;
        let mut i: usize = 0;
        while i < ents.len()
            invariant 0 <= i <= ents@.len(),
            decreases ents@.len() - i,
        {
            let e = &ents[i];
            if e.ino == child && !vfs::vops::str_eq(e.name.as_str(), ".") && !vfs::vops::str_eq(e.name.as_str(), "..") {
                return Ok(Some(e.name.clone()));
            }
            i += 1;
        }
        Ok(None)
    }

    fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> vfs::Result<Ino> {
        if mode & vfs::S_IFMT == 0 || mode & vfs::S_IFMT == S_IFREG {
            let mut body = Vec::with_capacity(16usize.saturating_add(name.len()).saturating_add(1));
            vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u32_to_le(2));
            vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u32_to_le(mode));
            vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u64_to_le(0));
            vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
            body.push(0);
            if let Ok(rep) = self.conn.roundtrip(FUSE_CREATE, dir, body.as_slice()) {
                if rep.len() >= 8 {
                    let nodeid = read_le_u64_prefix(rep.as_slice(), 0);
                    if rep.len() >= FUSE_ENTRY_OUT_LEN + 8 {
                        let e = self.resolve_open_entry(rep.as_slice(), FUSE_ENTRY_OUT_LEN, true);
                        self.open_fhs.lock_irqsave().insert(nodeid, e);
                    }
                    self.record_node(nodeid, dir, name);
                    return Ok(nodeid);
                }
            }
        }
        let mut body = Vec::with_capacity(16usize.saturating_add(name.len()).saturating_add(1));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u32_to_le(mode));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u32_to_le(rdev));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u64_to_le(0));
        vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        let rep = self.conn.roundtrip(FUSE_MKNOD, dir, body.as_slice())?;
        if rep.len() < 8 { return Err(EIO); }
        let nodeid = read_le_u64_prefix(rep.as_slice(), 0);
        self.record_node(nodeid, dir, name);
        Ok(nodeid)
    }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> vfs::Result<Ino> {
        let mut body = Vec::with_capacity(8usize.saturating_add(name.len()).saturating_add(1));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u32_to_le(mode & 0o7777));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u32_to_le(0));
        vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        let rep = self.conn.roundtrip(FUSE_MKDIR, dir, body.as_slice())?;
        if rep.len() < 8 { return Err(EIO); }
        let nodeid = read_le_u64_prefix(rep.as_slice(), 0);
        self.record_node(nodeid, dir, name);
        Ok(nodeid)
    }

    fn unlink(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let mut body = vfs::vops::vec_from_slice(name.as_bytes());
        body.push(0);
        let _ = self.conn.roundtrip(FUSE_UNLINK, dir, body.as_slice())?;
        Ok(())
    }

    fn rmdir(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let mut body = vfs::vops::vec_from_slice(name.as_bytes());
        body.push(0);
        let _ = self.conn.roundtrip(FUSE_RMDIR, dir, body.as_slice())?;
        Ok(())
    }

    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> vfs::Result<()> {
        let mut body = Vec::with_capacity(8usize.saturating_add(oname.len()).saturating_add(nname.len()).saturating_add(2));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u64_to_le(ndir));
        vfs::vops::vec_extend_from_slice(&mut body, oname.as_bytes());
        body.push(0);
        vfs::vops::vec_extend_from_slice(&mut body, nname.as_bytes());
        body.push(0);
        let _ = self.conn.roundtrip(FUSE_RENAME, odir, body.as_slice())?;
        {
            let mut g = self.nodes.lock_irqsave();
            let keys = vfs::vops::btree_keys(&*g);
            let mut i: usize = 0;
            while i < keys.len()
                invariant 0 <= i <= keys@.len(),
                decreases keys@.len() - i,
            {
                let k = keys[i];
                let matches_old = match g.get(&k) {
                    Some((parent, name)) => *parent == odir && vfs::vops::str_eq(name.as_str(), oname),
                    None => false,
                };
                if matches_old {
                    g.insert(k, (ndir, String::from(nname)));
                }
                i += 1;
            }
        }
        Ok(())
    }

    fn symlink(&self, dir: Ino, name: &str, target: &str) -> vfs::Result<Ino> {
        let mut body = Vec::with_capacity(name.len().saturating_add(target.len()).saturating_add(2));
        vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        vfs::vops::vec_extend_from_slice(&mut body, target.as_bytes());
        body.push(0);
        let rep = self.conn.roundtrip(FUSE_SYMLINK, dir, body.as_slice())?;
        if rep.len() < 8 { return Err(EIO); }
        let nodeid = read_le_u64_prefix(rep.as_slice(), 0);
        self.record_node(nodeid, dir, name);
        Ok(nodeid)
    }

    fn readlink(&self, ino: Ino) -> vfs::Result<String> {
        let rep = self.conn.roundtrip(FUSE_READLINK, ino, &[])?;
        Ok(fuse_bytes_to_string_lossy(rep.as_slice()))
    }

    fn link(&self, ino: Ino, dir: Ino, name: &str) -> vfs::Result<()> {
        let mut body = Vec::with_capacity(8usize.saturating_add(name.len()).saturating_add(1));
        vfs::vops::vec_extend_from_slice(&mut body, &vfs::vops::u64_to_le(ino));
        vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
        body.push(0);
        let _ = self.conn.roundtrip(FUSE_LINK, dir, body.as_slice())?;
        Ok(())
    }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        let entry = {
            let g = self.open_fhs.lock_irqsave();
            match g.get(&ino) {
                Some(e) => Some(e.clone()),
                None => None,
            }
        };
        let fh = match &entry {
            Some(e) => Some(e.fh),
            None => None,
        };
        if let Some(ref e) = entry {
            if let Some(ref bf) = e.backing {
                if !bf.writable() {
                    return Err(EROFS);
                }
                if let Kind::Inode { ns: bns, fs: bfs, loc: bloc } = &bf.kind {
                    if bns.is_ro(*bloc) {
                        return Err(EROFS);
                    }
                    let _ = bfs.setattr(bloc.ino, a);
                }
            }
        }
        let se = SetAttrExt { base: *a, atime_ns: None, mtime_ns: None };
        let body = encode_setattr_in(&se, fh);
        let _ = self.conn.roundtrip(FUSE_SETATTR, ino, body.as_slice())?;
        Ok(())
    }

    fn statfs(&self) -> StatFs {
        if let Ok(rep) = self.conn.roundtrip(FUSE_STATFS, 1, &[]) {
            if rep.len() >= 64 {
                let rs = rep.as_slice();
                let raw_bs = read_le_u32_prefix(rs, 40);
                let raw_nl = read_le_u32_prefix(rs, 44);
                return StatFs {
                    fs_type: FUSE_SUPER_MAGIC,
                    bsize: (if raw_bs < 4096 { 4096 } else { raw_bs }) as u64,
                    blocks: read_le_u64_prefix(rs, 0),
                    bfree: read_le_u64_prefix(rs, 8),
                    files: read_le_u64_prefix(rs, 24),
                    ffree: read_le_u64_prefix(rs, 32),
                    namelen: (if raw_nl < 255 { 255 } else { raw_nl }) as u64,
                };
            }
        }
        StatFs {
            fs_type: FUSE_SUPER_MAGIC,
            bsize: 4096,
            blocks: 0,
            bfree: 0,
            files: 0,
            ffree: 0,
            namelen: 255,
        }
    }

    fn release(&self, ino: Ino) {
        let removed = self.open_fhs.lock_irqsave().remove(&ino);
        if let Some(e) = removed {
            let _ = self.conn.roundtrip(FUSE_RELEASE, ino, &encode_release_in(e.fh, 0));
        }
    }

    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> vfs::Result<FsOpReply> {
        match op {
            FsOp::Forget(nlookup) => {
                self.nodes.lock_irqsave().remove(&ino);
                let _ = self.conn.roundtrip(FUSE_FORGET, ino, &encode_forget_in(nlookup));
                Ok(FsOpReply::Ok)
            }
            FsOp::FlushFile(fh) => {
                let use_fh = if fh != 0 {
                    fh
                } else {
                    match self.open_fhs.lock_irqsave().get(&ino) {
                        Some(e) => e.fh,
                        None => 0,
                    }
                };
                let _ = self.conn.roundtrip(FUSE_FLUSH, ino, &encode_flush_in(use_fh, 0))?;
                Ok(FsOpReply::Ok)
            }
            FsOp::FsyncFile(datasync) => {
                let existing = {
                    let g = self.open_fhs.lock_irqsave();
                    match g.get(&ino) {
                        Some(e) => Some(e.clone()),
                        None => None,
                    }
                };
                let use_fh = match &existing {
                    Some(e) => {
                        if let Some(ref bf) = e.backing {
                            if let Kind::Inode { fs: bfs, loc: bloc, .. } = &bf.kind {
                                return bfs.fs_ctl(bloc.ino, FsOp::FsyncFile(datasync));
                            }
                        }
                        e.fh
                    }
                    None => 0,
                };
                let _ = self.conn.roundtrip(FUSE_FSYNC, ino, &encode_fsync_in(use_fh, datasync))?;
                Ok(FsOpReply::Ok)
            }
            FsOp::Fallocate { mode, off, len } => {
                let existing = {
                    let g = self.open_fhs.lock_irqsave();
                    match g.get(&ino) {
                        Some(v) => Some(v.clone()),
                        None => None,
                    }
                };
                let entry = match existing {
                    Some(e) if e.writable => e,
                    old => {
                        let mut open_in = [0u8; 8];
                        write_le_u32_into(&mut open_in, 0, 2);
                        let rep = self.conn.roundtrip(FUSE_OPEN, ino, &open_in)?;
                        let e = self.resolve_open_entry(rep.as_slice(), 0, true);
                        self.open_fhs.lock_irqsave().insert(ino, e.clone());
                        if let Some(old_e) = old {
                            let _ = self.conn.roundtrip(FUSE_RELEASE, ino, &encode_release_in(old_e.fh, 0));
                        }
                        e
                    }
                };
                if let Some(ref bf) = entry.backing {
                    if !bf.writable() {
                        return Err(EROFS);
                    }
                    if let Kind::Inode { ns: bns, fs: bfs, loc: bloc } = &bf.kind {
                        if bns.is_ro(*bloc) {
                            return Err(EROFS);
                        }
                        return bfs.fs_ctl(bloc.ino, FsOp::Fallocate { mode, off, len });
                    }
                }
                let _ = self.conn.roundtrip(FUSE_FALLOCATE, ino, &encode_fallocate_in(entry.fh, off, len, mode))?;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetXattr(name) => {
                let mut body = Vec::with_capacity(8usize.saturating_add(name.len()).saturating_add(1));
                vfs::vops::vec_extend_from_slice(&mut body, &encode_getxattr_in(65536));
                vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
                body.push(0);
                match self.conn.roundtrip(FUSE_GETXATTR, ino, body.as_slice()) {
                    Ok(rep) => Ok(FsOpReply::Bytes(rep)),
                    Err(ERANGE) => {
                        let z = encode_getxattr_in(0);
                        vfs::vops::slice_copy(&mut body.as_mut_slice()[..8], &z);
                        let probe = self.conn.roundtrip(FUSE_GETXATTR, ino, body.as_slice())?;
                        if probe.len() < 4 { return Err(EIO); }
                        let raw_sz = read_u32_le_at(probe.as_slice(), 0);
                        let sz = if raw_sz < FUSE_MAX_REQ_BODY as u32 { raw_sz } else { FUSE_MAX_REQ_BODY as u32 };
                        let g2 = encode_getxattr_in(sz);
                        vfs::vops::slice_copy(&mut body.as_mut_slice()[..8], &g2);
                        Ok(FsOpReply::Bytes(self.conn.roundtrip(FUSE_GETXATTR, ino, body.as_slice())?))
                    }
                    Err(e) => Err(e),
                }
            }
            FsOp::SetXattr { name, val, flags } => {
                let ext = (self.conn.init_flags.load() & FUSE_SETXATTR_EXT) != 0;
                if val.len() > FUSE_MAX_REQ_BODY {
                    return Err(E2BIG);
                }
                let (hdr, hlen) = encode_setxattr_hdr(val.len() as u32, flags, ext);
                let mut body = Vec::with_capacity(hlen.saturating_add(name.len()).saturating_add(1).saturating_add(val.len()));
                vfs::vops::vec_extend_from_slice(&mut body, &hdr[..hlen]);
                vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
                body.push(0);
                vfs::vops::vec_extend_from_slice(&mut body, val);
                let _ = self.conn.roundtrip(FUSE_SETXATTR, ino, body.as_slice())?;
                Ok(FsOpReply::Ok)
            }
            FsOp::ListXattr => {
                let rep = match self.conn.roundtrip(FUSE_LISTXATTR, ino, &encode_getxattr_in(65536)) {
                    Ok(r) => r,
                    Err(ERANGE) => {
                        let probe = self.conn.roundtrip(FUSE_LISTXATTR, ino, &encode_getxattr_in(0))?;
                        if probe.len() < 4 { return Err(EIO); }
                        let raw_sz = read_u32_le_at(probe.as_slice(), 0);
                        let sz = if raw_sz < FUSE_MAX_REQ_BODY as u32 { raw_sz } else { FUSE_MAX_REQ_BODY as u32 };
                        self.conn.roundtrip(FUSE_LISTXATTR, ino, &encode_getxattr_in(sz))?
                    }
                    Err(e) => return Err(e),
                };
                let mut names: Vec<String> = Vec::new();
                let mut start: usize = 0;
                let mut i: usize = 0;
                while i < rep.len()
                    invariant
                        0 <= start <= i <= rep@.len(),
                    decreases rep@.len() - i,
                {
                    if rep[i] == 0 {
                        if i > start {
                            names.push(fuse_bytes_to_string_lossy(&rep.as_slice()[start..i]));
                        }
                        start = i + 1;
                    }
                    i += 1;
                }
                if start < rep.len() {
                    names.push(fuse_bytes_to_string_lossy(&rep.as_slice()[start..]));
                }
                Ok(FsOpReply::Names(names))
            }
            FsOp::RemoveXattr(name) => {
                let mut body = Vec::with_capacity(name.len().saturating_add(1));
                vfs::vops::vec_extend_from_slice(&mut body, name.as_bytes());
                body.push(0);
                let _ = self.conn.roundtrip(FUSE_REMOVEXATTR, ino, body.as_slice())?;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetAttrExt => {
                let rep = self.conn.roundtrip(FUSE_GETATTR, ino, &[0u8; 16])?;
                let mut ae = decode_fuse_attr_ext(rep.as_slice(), 16)?;
                let pt_backing = {
                    let g = self.open_fhs.lock_irqsave();
                    match g.get(&ino) {
                        Some(e) => match &e.backing {
                            Some(b) => Some(b.clone()),
                            None => None,
                        },
                        None => None,
                    }
                };
                if let Some(bf) = pt_backing {
                    if let Kind::Inode { fs: bfs, loc: bloc, .. } = &bf.kind {
                        if let Ok(ba) = bfs.getattr(bloc.ino) {
                            ae.attr.size = ba.size;
                            ae.attr.blocks = ba.blocks;
                            ae.attr.mtime = ba.mtime;
                            ae.attr.ctime = ba.ctime;
                        }
                    }
                }
                Ok(FsOpReply::Attr(ae))
            }
            FsOp::SetAttrExt(se) => {
                let fh = match self.open_fhs.lock_irqsave().get(&ino) {
                    Some(e) => Some(e.fh),
                    None => None,
                };
                let body = encode_setattr_in(&se, fh);
                let _ = self.conn.roundtrip(FUSE_SETATTR, ino, body.as_slice())?;
                Ok(FsOpReply::Ok)
            }
            FsOp::GetIflags | FsOp::SetIflags(_) => Err(ENOTTY),
            FsOp::LinkFollowed { .. } => Ok(FsOpReply::Ok),
        }
    }
}

} // verus!
