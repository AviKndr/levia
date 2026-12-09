// SPDX-License-Identifier: Apache-2.0
//! io_uring subsystem: syscalls 425 (setup), 426 (enter), 427 (register),
//! shared SQ/CQ ring + SQE page mappings, `IORING_FEAT_NODROP` overflow,
//! worker pool + `IORING_SETUP_SQPOLL`, `PollHub`-backed async polling/timeouts,
//! link/hardlink/drain chains, and physical-frame (`Mm`) memory transfers.
extern crate alloc;

use crate::anon::{epoll_watch_hub, global_poll_hub, install_anon, AnonFile, AnonHandle, PollHub, POLLIN, POLLOUT};
use crate::process::{self, File, Kind, O_APPEND, O_CLOEXEC, O_CREAT, O_DIRECT, O_DIRECTORY, O_EXCL, O_NOFOLLOW, O_NONBLOCK, O_PATH, O_RDONLY, O_TRUNC, O_ACCMODE};
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, copy_to_user};
use crate::usermm::{self, Frame, MmRef, PAGE};
use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub use image_io::io_uring::*;

pub(crate) struct ProcCtx {
    pub proc_: Arc<process::Process>,
    pub mm: MmRef,
    pub files: Shared<process::FilesTable>,
}

impl ProcCtx {
    pub(crate) fn capture() -> Result<Self, i32> {
        let p = match process::current_process() {
            Some(proc_arc) => proc_arc,
            None => return Err(EBADF),
        };
        let mm = p.mm.lock_irqsave().clone();
        let files = p.files.lock_irqsave().clone();
        Ok(Self { proc_: p, mm, files })
    }

    pub(crate) fn clone_ctx(&self) -> Self {
        Self {
            proc_: self.proc_.clone(),
            mm: self.mm.clone(),
            files: self.files.clone(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Clone for ProcCtx {
    fn clone(&self) -> Self {
        self.clone_ctx()
    }
}

fn read_u32_le(s: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= s.len(),
{
    vfs::vops::u32_from_le([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

fn read_i32_le(s: &[u8], off: usize) -> (v: i32)
    requires off + 4 <= s.len(),
{
    vfs::vops::i32_from_le([s[off], s[off + 1], s[off + 2], s[off + 3]])
}

fn read_u64_le(s: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= s.len(),
{
    vfs::vops::u64_from_le([
        s[off], s[off + 1], s[off + 2], s[off + 3],
        s[off + 4], s[off + 5], s[off + 6], s[off + 7],
    ])
}

fn read_i64_le(s: &[u8], off: usize) -> (v: i64)
    requires off + 8 <= s.len(),
{
    vfs::vops::i64_from_le([
        s[off], s[off + 1], s[off + 2], s[off + 3],
        s[off + 4], s[off + 5], s[off + 6], s[off + 7],
    ])
}

fn put_u32_le(b: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(b).len(),
{
    let le = vfs::vops::u32_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
    b[off + 2] = le[2];
    b[off + 3] = le[3];
}

/// Transfers bytes to/from user memory via pinned `MmRef`'s physical `Frame` mappings
/// in the kernel linear map (`memory::p2v`), safe on background kthreads without `TTBR0`.
pub(crate) fn mm_xfer(mm: &MmRef, uaddr: u64, dst: Option<&mut [u8]>, src: Option<&[u8]>) -> Result<(), i32> {
    let mut g = mm.lock();
    if let Some(out) = dst {
        if out.is_empty() {
            return Ok(());
        }
        let n = g.read_bytes_user(uaddr, out)?;
        if n != out.len() {
            return Err(EFAULT);
        }
    }
    if let Some(inp) = src {
        if inp.is_empty() {
            return Ok(());
        }
        let n = g.write_bytes_user(uaddr, inp)?;
        if n != inp.len() {
            return Err(EFAULT);
        }
    }
    Ok(())
}

#[derive(Clone)]
pub(crate) enum RegBufSlot {
    Empty,
    Uaddr { base: u64, len: usize },
    DmaBuf { frames: Arc<Vec<Shared<Frame>>>, size: usize },
}

fn dmabuf_xfer(
    frames: &Vec<Shared<Frame>>,
    buf_size: usize,
    off: u64,
    read_out: Option<&mut [u8]>,
    write_in: Option<&[u8]>,
) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EFAULT,
{
    let total = match (&read_out, &write_in) {
        (Some(b), _) => b.len(),
        (_, Some(b)) => b.len(),
        _ => return Ok(()),
    };
    if total == 0 {
        return Ok(());
    }
    let Some(end) = off.checked_add(total as u64) else {
        return Err(EFAULT);
    };
    if end > (buf_size as u64) {
        return Err(EFAULT);
    }
    let mut done: usize = 0;
    let mut ro = read_out;
    while done < total
        invariant
            0 <= done <= total,
            (off as int) + (total as int) <= (buf_size as int),
        decreases total - done,
    {
        let cur = off + (done as u64);
        let pg = (cur / (PAGE_SIZE as u64)) as usize;
        let po = (cur % (PAGE_SIZE as u64)) as usize;
        if pg >= frames.len() {
            return Err(EFAULT);
        }
        let rem_pg = PAGE_SIZE - po;
        let rem_tot = total - done;
        let take = if rem_pg < rem_tot { rem_pg } else { rem_tot };
        if let Some(ref mut dst) = ro {
            if done + take > dst.len() {
                return Err(EFAULT);
            }
            frames[pg].read_bytes(po, &mut dst[done..done + take]);
        } else if let Some(src) = write_in {
            if done + take > src.len() {
                return Err(EFAULT);
            }
            frames[pg].write_bytes(po, &src[done..done + take]);
        }
        done += take;
    }
    Ok(())
}

fn load_regbuf_slot_extended(desc_addr: u64) -> Result<RegBufSlot, i32> {
    let mut raw = [0u8; IO_URING_REGBUF_DESC_SIZE];
    if copy_from_user(&mut raw, desc_addr).is_err() {
        return Err(EFAULT);
    }
    match parse_regbuf_desc(&raw)? {
        RegBufDesc::Empty => Ok(RegBufSlot::Empty),
        RegBufDesc::Uaddr { uaddr, size } => {
            if !crate::uaccess::access_ok(uaddr, size as usize) {
                return Err(EFAULT);
            }
            Ok(RegBufSlot::Uaddr { base: uaddr, len: size as usize })
        }
        RegBufDesc::DmaBuf { dmabuf_fd, target_fd: _, size } => {
            let f = crate::syscall::file(dmabuf_fd)?;
            let process::Kind::Anon(ref a) = f.kind else {
                return Err(EINVAL);
            };
            let Some(db) = a.as_dmabuf() else {
                return Err(EINVAL);
            };
            let db_sz = db.size_aligned() as usize;
            let eff_sz = if size == 0 {
                db_sz
            } else if (size as usize) <= db_sz {
                size as usize
            } else {
                return Err(EINVAL);
            };
            Ok(RegBufSlot::DmaBuf { frames: db.frames(), size: eff_sz })
        }
    }
}

fn load_regbuf_slot_iovec(iov_addr: u64) -> (res: Result<RegBufSlot, i32>)
    ensures
        match res { Err(e) => e == EFAULT, Ok(_) => true },
{
    let mut pair = [0u8; 16];
    if copy_from_user(&mut pair, iov_addr).is_err() {
        return Err(EFAULT);
    }
    let base = read_u64_le(&pair, 0);
    let len = read_u64_le(&pair, 8);
    if base == 0 && len == 0 {
        return Ok(RegBufSlot::Empty);
    }
    if !validate_reg_buf_range(base, len) || !crate::uaccess::access_ok(base, len as usize) {
        return Err(EFAULT);
    }
    Ok(RegBufSlot::Uaddr { base, len: len as usize })
}

pub(crate) struct RegState {
    files: Vec<i32>,
    buffers: Vec<RegBufSlot>,
    eventfd: Option<i32>,
}

impl RegState {
    fn new() -> Self {
        Self {
            files: Vec::new(),
            buffers: Vec::new(),
            eventfd: None,
        }
    }
}

pub(crate) struct CqOverflowState {
    overflow: VecDeque<(u64, i32, u32)>,
    total_pushed: u64,
}

impl CqOverflowState {
    fn new() -> Self {
        Self {
            overflow: VecDeque::new(),
            total_pushed: 0,
        }
    }
}

struct WorkStep {
    sqe: DecodedSqe,
    fixed_fd: Option<i32>,
    canceled: Shared<AtomicBoolCell>,
}

struct WorkChain {
    ctx: ProcCtx,
    drain: bool,
    steps: Vec<WorkStep>,
}

struct PollEntry {
    user_data: u64,
    file: Shared<File>,
    want: u16,
    multishot: bool,
    last_edge: u64,
    canceled: Shared<AtomicBoolCell>,
}

struct TimeoutEntry {
    user_data: u64,
    deadline_ns: AtomicU64Cell,
    target_cq_total: Option<u64>,
    fired: AtomicBoolCell,
    canceled: Shared<AtomicBoolCell>,
}

pub(crate) struct AsyncState {
    work_queue: VecDeque<WorkChain>,
    active_chains: usize,
    in_flight_cancels: Vec<(u64, Shared<AtomicBoolCell>)>,
    polls: Vec<PollEntry>,
    timeouts: Vec<TimeoutEntry>,
    workers_started: bool,
    evt_started: bool,
}

impl AsyncState {
    fn new() -> Self {
        Self {
            work_queue: VecDeque::new(),
            active_chains: 0,
            in_flight_cancels: Vec::new(),
            polls: Vec::new(),
            timeouts: Vec::new(),
            workers_started: false,
            evt_started: false,
        }
    }
}

pub(crate) struct IoUringCore {
    pub(crate) sq_entries: u32,
    pub(crate) cq_entries: u32,
    pub(crate) rings_frames: Arc<Vec<Shared<Frame>>>,
    pub(crate) sqes_frames: Arc<Vec<Shared<Frame>>>,
    pub(crate) reg: SpinLock<RegState>,
    pub(crate) submit_lock: Mutex<()>,
    pub(crate) cq_lock: SpinLock<CqOverflowState>,
    pub(crate) async_st: SpinLock<AsyncState>,
    pub(crate) cq_wq: WaitQueue,
    pub(crate) work_wq: WaitQueue,
    pub(crate) evt_wq: Shared<WaitQueue>,
    pub(crate) sqpoll_wq: WaitQueue,
    pub(crate) drain_wq: WaitQueue,
    pub(crate) cq_seq: AtomicU64Cell,
    pub(crate) work_seq: AtomicU64Cell,
    pub(crate) evt_seq: AtomicU64Cell,
    pub(crate) sq_wakeup_seq: AtomicU64Cell,
    pub(crate) drain_seq: AtomicU64Cell,
    pub(crate) active_chains_n: AtomicUsizeCell,
    pub(crate) timeouts_n: AtomicUsizeCell,
    pub(crate) has_eventfd: AtomicBoolCell,
    pub(crate) has_cq_overflow: AtomicBoolCell,
    pub(crate) closing: AtomicBoolCell,
    pub(crate) sqpoll_enabled: bool,
    pub(crate) edge_gen: AtomicU64Cell,
    pub(crate) hub: PollHub,
    pub(crate) owner_ctx: ProcCtx,
    pub(crate) me: WeakShared<IoUringCore>,
}

pub struct IoUring {
    pub(crate) core: Shared<IoUringCore>,
}

exec static URING_REG_CLASS: LockClass = LockClass::new("io_uring_reg");
exec static URING_SUB_CLASS: LockClass = LockClass::new("io_uring_sub");
exec static URING_CQ_CLASS: LockClass = LockClass::new("io_uring_cq");
exec static URING_ASYNC_CLASS: LockClass = LockClass::new("io_uring_async");
exec static URING_CQ_WQ_CLASS: LockClass = LockClass::new("io_uring_cq_wq");
exec static URING_WORK_WQ_CLASS: LockClass = LockClass::new("io_uring_work_wq");
exec static URING_EVT_WQ_CLASS: LockClass = LockClass::new("io_uring_evt_wq");
exec static URING_SQPOLL_WQ_CLASS: LockClass = LockClass::new("io_uring_sqpoll_wq");
exec static URING_DRAIN_WQ_CLASS: LockClass = LockClass::new("io_uring_drain_wq");

impl IoUring {
    fn drop_inner(&mut self) {
        self.core.closing.store(true);
        self.core.work_wq.wake_all();
        self.core.evt_wq.wake_all();
        self.core.sqpoll_wq.wake_all();
        self.core.cq_wq.wake_all();
        self.core.drain_wq.wake_all();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for IoUring {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl AnonFile for IoUring {
    fn name(&self) -> &'static str { "[io_uring]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.core) }
    fn poll(&self) -> u16 {
        let head = self.core.ring_u32(8, None);
        let tail = self.core.ring_u32(12, None);
        if head != tail { POLLIN | POLLOUT } else { POLLOUT }
    }
}

impl IoUringCore {
    #[inline]
    fn ring_u32(&self, byte_off: usize, write: Option<u32>) -> u32 {
        let nf = self.rings_frames.len();
        if byte_off % 4 != 0 || nf == 0 || nf > 1048576 || byte_off > nf * PAGE_SIZE - 4 {
            return 0;
        }
        let (page_idx, page_off) = ring_u32_loc(byte_off, nf);
        match write {
            Some(v) => {
                self.rings_frames[page_idx].store_u32_release(page_off, v);
                v
            }
            None => self.rings_frames[page_idx].load_u32_acquire(page_off),
        }
    }

    /// Pushes a batch of CQEs and/or flushes `IORING_FEAT_NODROP` overflow entries
    /// into the CQ ring under one lock and one wakeup, returning current CQ `avail`.
    fn push_cqes_batch(&self, cqes: &[(u64, i32, u32)]) -> u32 {
        if cqes.is_empty() && !self.has_cq_overflow.load_relaxed() {
            return self.ring_u32(12, None).wrapping_sub(self.ring_u32(8, None));
        }
        let mut pushed_any = false;
        let cq_ent = self.cq_entries;
        let nf = self.rings_frames.len();
        let cqe_ok = is_pow2_u32(cq_ent)
            && cq_ent >= 1
            && cq_ent <= CQ_MAX_ENTRIES
            && nf >= 1
            && nf <= 1048576
            && CQES_OFFSET + (cq_ent as usize) * CQE_SIZE <= nf * PAGE_SIZE;
        let (total_pushed_now, cq_avail_now) = {
            let mut g = self.cq_lock.lock_irqsave();
            let had_ov = !vfs::vops::vecdeque_is_empty(&g.overflow);
            let head = self.ring_u32(8, None);
            let mut tail = self.ring_u32(12, None);

            if cqe_ok && had_ov {
                let ov = &mut g.overflow;
                while cq_has_space(head, tail, cq_ent)
                    invariant
                        spec_is_pow2(cq_ent),
                        1u32 <= cq_ent <= CQ_MAX_ENTRIES,
                        1usize <= nf <= 1048576usize,
                        nf == self.rings_frames@.len(),
                        CQES_OFFSET + (cq_ent as usize) * CQE_SIZE <= nf * PAGE_SIZE,
                    decreases ov.len(),
                {
                    let (ud, r, f) = match ov.pop_front() {
                        Some(x) => x,
                        None => break,
                    };
                    let (pi, po) = cqe_frame_loc(tail, cq_ent, nf);
                    self.rings_frames[pi].write_bytes(po, &encode_cqe_bytes(ud, r, f));
                    tail = tail.wrapping_add(1);
                    pushed_any = true;
                }
            }

            let clen = cqes.len();
            let mut ci: usize = 0;
            let mut cbuf = [0u8; 512];
            while ci < clen
                invariant
                    0 <= ci <= clen,
                    clen == cqes@.len(),
                    cqe_ok ==> (
                        spec_is_pow2(cq_ent)
                        && 1u32 <= cq_ent <= CQ_MAX_ENTRIES
                        && 1usize <= nf <= 1048576usize
                        && nf == self.rings_frames@.len()
                        && CQES_OFFSET + (cq_ent as usize) * CQE_SIZE <= nf * PAGE_SIZE
                    ),
                decreases clen - ci,
            {
                if cqe_ok && (g.overflow.len() == 0) && cq_has_space(head, tail, cq_ent) {
                    let (pi, po) = cqe_frame_loc(tail, cq_ent, nf);
                    let used = tail.wrapping_sub(head);
                    let free = cq_ent.saturating_sub(used);
                    let mut chunk = (clen - ci).min(32usize);
                    if free > 0 && (chunk as u64) > (free as u64) {
                        chunk = free as usize;
                    }
                    while chunk > 1 && po + chunk * CQE_SIZE > PAGE_SIZE
                        invariant
                            1 <= chunk <= 32usize,
                            ci + chunk <= clen,
                            po + CQE_SIZE <= PAGE_SIZE,
                        decreases chunk,
                    {
                        chunk = chunk - 1;
                    }
                    let mask = cq_ent - 1;
                    let slot = (tail & mask) as usize;
                    let rem_ring = (cq_ent as usize).saturating_sub(slot);
                    if chunk > rem_ring && rem_ring >= 1 {
                        chunk = rem_ring;
                    }
                    let mut bi: usize = 0;
                    while bi < chunk
                        invariant
                            0 <= bi <= chunk <= 32usize,
                            ci + chunk <= clen,
                            clen == cqes@.len(),
                        decreases chunk - bi,
                    {
                        let (ud, r, f) = cqes[ci + bi];
                        let enc = encode_cqe_bytes(ud, r, f);
                        let off = bi * 16;
                        vfs::vops::slice_copy(&mut cbuf[off..off + 16], &enc);
                        bi += 1;
                    }
                    self.rings_frames[pi].write_bytes(po, &cbuf[..chunk * 16]);
                    g.total_pushed = g.total_pushed.saturating_add(chunk as u64);
                    tail = tail.wrapping_add(chunk as u32);
                    ci += chunk;
                    pushed_any = true;
                } else {
                    let (ud, r, f) = cqes[ci];
                    g.total_pushed = g.total_pushed.saturating_add(1);
                    g.overflow.push_back((ud, r, f));
                    ci += 1;
                }
            }

            if pushed_any {
                self.ring_u32(12, Some(tail));
            }
            let has_ov = !vfs::vops::vecdeque_is_empty(&g.overflow);
            self.has_cq_overflow.store_relaxed(has_ov);
            if has_ov || had_ov {
                let ov_len = if g.overflow.len() > u32::MAX as usize { u32::MAX } else { g.overflow.len() as u32 };
                self.ring_u32(44, Some(ov_len));
                let cur_sqf = self.ring_u32(36, None);
                let next_sqf = sq_flags_update(cur_sqf, false, false, has_ov);
                if next_sqf != cur_sqf {
                    self.ring_u32(36, Some(next_sqf));
                }
            }
            if pushed_any || !cqes.is_empty() {
                let _ = self.cq_seq.fetch_add(1);
                if self.hub.sub_count.load_relaxed() != 0 {
                    let _ = self.edge_gen.fetch_add(1);
                }
            }
            (g.total_pushed, tail.wrapping_sub(head))
        };

        // Check count-based timeouts fired when total_pushed reaches target.
        let mut count_timeout_hit = false;
        if !cqes.is_empty() && self.timeouts_n.load_relaxed() > 0 {
            let ast = self.async_st.lock_irqsave();
            let ast_ref = &*ast;
            let tlen = ast_ref.timeouts.len();
            let mut ti: usize = 0;
            while ti < tlen
                invariant
                    0 <= ti <= tlen,
                    tlen == ast_ref.timeouts@.len(),
                decreases tlen - ti,
            {
                let t = &ast_ref.timeouts[ti];
                if !t.canceled.load() && !t.fired.load() {
                    if let Some(target) = t.target_cq_total {
                        if total_pushed_now >= target {
                            t.fired.store(true);
                            count_timeout_hit = true;
                        }
                    }
                }
                ti += 1;
            }
        }
        if count_timeout_hit {
            let _ = self.evt_seq.fetch_add(1);
            self.evt_wq.wake_all();
        }

        if pushed_any || !cqes.is_empty() {
            if self.cq_wq.has_waiters_relaxed() || self.hub.sub_count.load_relaxed() != 0 {
                crate::sysreg::fence_seq_cst();
                self.cq_wq.wake_all_nofence();
                self.hub.notify_mask_nofence(1u32);
            }
            if !cqes.is_empty() && self.has_eventfd.load_relaxed() {
                let efd_opt = self.reg.lock_irqsave().eventfd;
                if let Some(efd) = efd_opt {
                    if let Ok(ef) = self.owner_ctx.files.get_fd(efd) {
                        if let Kind::Anon(a) = &ef.kind {
                            if let Some(ev) = a.as_eventfd() {
                                ev.signal(1);
                            }
                        }
                    }
                }
            }
        }
        cq_avail_now
    }

    /// Pushes a CQE (`Some`) and/or flushes `IORING_FEAT_NODROP` overflow entries (`None`)
    /// into the CQ ring, then drops locks before waking `cq_wq`, `PollHub`, and `eventfd`.
    fn push_cqe(&self, new_cqe: Option<(u64, i32, u32)>) {
        match new_cqe {
            Some(cqe) => {
                let one = [cqe];
                let _ = self.push_cqes_batch(&one);
            }
            None => {
                let _ = self.push_cqes_batch(&[]);
            }
        }
    }

    fn io_get_file(ctx: &ProcCtx, fdi: i32) -> Result<Shared<File>, i32> {
        ctx.files.get_fd(fdi)
    }

    fn io_alloc_fd(ctx: &ProcCtx, file: Shared<File>, cloexec: bool) -> Result<i32, i32> {
        ctx.files.alloc_for_proc(&ctx.proc_, 0, process::Fd { file, cloexec })
    }

    fn io_proc_vfs(ctx: &ProcCtx) -> Arc<vfs::Vfs> {
        let g = ctx.proc_.ns.lock_irqsave();
        match &g.mnt {
            Some(m) => m.vfs.clone(),
            None => crate::storage::init_ns(),
        }
    }

    fn io_base_for(ctx: &ProcCtx, dirfd: i32, path: &str) -> Result<vfs::Loc, i32> {
        if vfs::vops::str_starts_with(path, "/") {
            let root = ctx.proc_.fs.lock_irqsave().root;
            Ok(root)
        } else if dirfd == -100 {
            let cwd = ctx.proc_.fs.lock_irqsave().cwd;
            Ok(cwd)
        } else {
            let f = Self::io_get_file(ctx, dirfd)?;
            match f.loc() {
                Some((_, l)) => Ok(l),
                None => Err(ENOTDIR),
            }
        }
    }

    fn io_mm_cstr(ctx: &ProcCtx, ptr: u64) -> Result<String, i32> {
        let ptr = crate::uaccess::untagged_user_va(ptr);
        if ptr == 0 || ptr >= crate::uaccess::USER_TOP { return Err(EFAULT); }
        let mut out = Vec::new();
        let mut chunk = [0u8; 64];
        let mut off = 0u64;
        while out.len() < 4096
            invariant
                out@.len() <= 4096,
            decreases 4096usize - out.len(),
        {
            let rem = (4096 - out.len()).min(64);
            let n = {
                let mut g = ctx.mm.lock();
                g.read_bytes_user(ptr.wrapping_add(off), &mut chunk[..rem])?
            };
            if n == 0 { return Err(EFAULT); }
            let start_len = out.len();
            let mut j: usize = 0;
            while j < n && j < rem
                invariant
                    0 <= j <= rem,
                    0 <= j <= n,
                    rem <= 64,
                    start_len < 4096,
                    out@.len() == start_len + j,
                    out@.len() < 4096,
                decreases rem - j,
            {
                let b = chunk[j];
                if b == 0 {
                    return match vfs::vops::bytes_to_utf8_string(out) {
                        Ok(s) => Ok(s),
                        Err(_) => Err(EINVAL),
                    };
                }
                out.push(b);
                if out.len() >= 4096 {
                    return Err(ENAMETOOLONG);
                }
                j += 1;
            }
            if out.len() <= start_len {
                return Err(EFAULT);
            }
            off = off.saturating_add(n as u64);
        }
        Err(ENAMETOOLONG)
    }

    fn io_read_iov(ctx: &ProcCtx, iov_ptr: u64, cnt: u32) -> Result<Vec<(u64, usize)>, i32> {
        let n = cnt as usize;
        if n > 1024 { return Err(EINVAL); }
        let mut raw_iov = vfs::vops::vec_zeroed(n * 16);
        mm_xfer(&ctx.mm, iov_ptr, Some(&mut raw_iov), None)?;
        if raw_iov.len() != n * 16 { return Err(EFAULT); }
        let mut vecs = Vec::with_capacity(n);
        let mut tot = 0usize;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n <= 1024,
                raw_iov@.len() == n * 16,
            decreases n - i,
        {
            let base = read_u64_le(&raw_iov, i * 16);
            let len = read_u64_le(&raw_iov, i * 16 + 8) as usize;
            tot = match tot.checked_add(len) {
                Some(t) => t,
                None => return Err(EINVAL),
            };
            vecs.push((base, len));
            i += 1;
        }
        let _ = tot;
        Ok(vecs)
    }

    fn io_direct_align(f: &File, ubuf: u64, count: usize, at: Option<u64>, is_write: bool) -> Result<(), i32> {
        if count == 0 || f.flags.load() & O_DIRECT == 0 { return Ok(()); }
        if let Kind::Inode { fs, loc, .. } = &f.kind {
            if vfs::vops::str_eq(fs.name(), "ext4") {
                let st = fs.getattr(loc.ino)?;
                if (st.mode & vfs::S_IFMT) == vfs::S_IFREG {
                    let off = if let Some(p) = at {
                        p
                    } else if is_write && f.flags.load() & O_APPEND != 0 {
                        st.size
                    } else {
                        f.off.load()
                    };
                    return crate::syscall::check_direct_io_align(off, ubuf, count);
                }
            }
        }
        Ok(())
    }

    fn io_read_sockaddr(ctx: &ProcCtx, ptr: u64, alen: u32) -> Result<Vec<u8>, i32> {
        if alen > 128 { return Err(EINVAL); }
        let mut v = vfs::vops::vec_zeroed(alen as usize);
        mm_xfer(&ctx.mm, ptr, Some(&mut v), None)?;
        Ok(v)
    }

    fn io_write_sockaddr(ctx: &ProcCtx, a: &[u8], ptr: u64, lenp: u64) -> Result<(), i32> {
        if ptr == 0 || lenp == 0 { return Ok(()); }
        let mut lb = [0u8; 4];
        mm_xfer(&ctx.mm, lenp, Some(&mut lb), None)?;
        let l = vfs::vops::i32_from_le(lb);
        if l < 0 { return Err(EINVAL); }
        let n = (l as usize).min(a.len());
        mm_xfer(&ctx.mm, ptr, None, Some(&a[..n]))?;
        let alen_le = vfs::vops::u32_to_le(a.len() as u32);
        mm_xfer(&ctx.mm, lenp, None, Some(&alen_le))
    }

    fn io_do_open(ctx: &ProcCtx, dfd: i32, path_ptr: u64, flags: u32, mode: u32, resolve: u64) -> Result<i64, i32> {
        let p = Self::io_mm_cstr(ctx, path_ptr)?;
        if p.is_empty() { return Err(ENOENT); }
        let v = Self::io_proc_vfs(ctx);
        let umask = ctx.proc_.fs.lock_irqsave().umask;
        let b = if resolve & 0x18 != 0 {
            Self::io_base_for(ctx, dfd, "")?
        } else {
            Self::io_base_for(ctx, dfd, &p)?
        };
        let create = if flags & O_CREAT != 0 { Some(mode & 0o7777 & !umask) } else { None };
        let (l, _, _, created) = v.open_with_info_parent_resolve(
            b, &p, create, flags & O_EXCL != 0, flags & O_NOFOLLOW == 0, resolve,
        )?;
        let a = v.stat(l)?;
        if flags & O_NOFOLLOW != 0 && vfs::is_lnk(a.mode) && flags & O_PATH == 0 { return Err(ELOOP); }
        if flags & O_DIRECTORY != 0 && !vfs::is_dir(a.mode) { return Err(ENOTDIR); }
        if vfs::is_dir(a.mode) && (flags & O_ACCMODE != O_RDONLY || (!created && flags & O_CREAT != 0) || flags & O_TRUNC != 0) {
            return Err(EISDIR);
        }
        let cred = ctx.proc_.cred();
        if !created && flags & O_PATH == 0 && !vfs::is_lnk(a.mode) {
            let mut mask = match flags & O_ACCMODE {
                O_RDONLY => vfs::MAY_READ,
                1 => vfs::MAY_WRITE,
                _ => vfs::MAY_READ | vfs::MAY_WRITE,
            };
            if flags & O_TRUNC != 0 { mask |= vfs::MAY_WRITE; }
            crate::perm::permission(&cred, &a, mask, cred.fsuid, cred.in_group(a.gid))?;
        }
        if !created && flags & O_TRUNC != 0 && (a.mode & vfs::S_IFMT == vfs::S_IFREG) {
            let _ = v.fs(l).setattr(l.ino, &vfs::SetAttr { size: Some(0), ..Default::default() });
            crate::usermm::page_cache_truncate(&v.fs(l), l.ino, 0);
        } else if created && (a.mode & vfs::S_IFMT == vfs::S_IFREG) {
            crate::usermm::page_cache_truncate(&v.fs(l), l.ino, 0);
        }
        let fmt = a.mode & vfs::S_IFMT;
        let kind = if (fmt == vfs::S_IFCHR || fmt == vfs::S_IFBLK) && flags & O_PATH == 0 {
            let dev_key = if fmt == vfs::S_IFBLK { a.rdev | 0x8000_0000 } else { a.rdev };
            let base_dev = match v.chrdev(dev_key) {
                Some(bd) => bd,
                None => return Err(ENXIO),
            };
            let dev = base_dev.open_dev(flags)?;
            Kind::Chr { dev, ns: v.clone(), loc: l }
        } else {
            Kind::Inode { ns: v.clone(), loc: l, fs: v.fs(l) }
        };
        let keep = flags & (O_ACCMODE | O_APPEND | O_NONBLOCK | O_DIRECT | O_PATH | O_DIRECTORY | O_NOFOLLOW);
        let file = File::new_full(kind, keep, Some(p), false, None);
        let nfd = Self::io_alloc_fd(ctx, file, flags & O_CLOEXEC != 0)?;
        Ok(nfd as i64)
    }

    fn exec_op_rw(&self, ctx: &ProcCtx, sqe: &DecodedSqe, fd: i32, rw_at: Option<u64>, rwf_nowait: bool) -> Result<i64, i32> {
        let f = Self::io_get_file(ctx, fd)?;
        match sqe.opcode {
            IORING_OP_READ | IORING_OP_READ_FIXED => {
                if !f.readable() { return Err(EBADF); }
                if sqe.opcode == IORING_OP_READ_FIXED {
                    let slot = {
                        let rg = self.reg.lock_irqsave();
                        rg.buffers.get(sqe.buf_index as usize).cloned()
                    };
                    match slot {
                        Some(RegBufSlot::Uaddr { base, len: blen }) => {
                            if !fixed_buf_contains(base, blen, sqe.addr, sqe.len) { return Err(EFAULT); }
                        }
                        Some(RegBufSlot::DmaBuf { frames, size }) => {
                            if !dmabuf_subrange_ok(size, sqe.addr, sqe.len) { return Err(EFAULT); }
                            let mut k = vfs::vops::vec_zeroed((sqe.len as usize).min(MAX_IO_URING_BUF));
                            let nb = f.nonblock() || rwf_nowait;
                            let n = (crate::syscall::do_read_with_nb(&f, &mut k, rw_at, nb, false)? as usize).min(k.len());
                            dmabuf_xfer(&*frames, size, sqe.addr, None, Some(&k[..n]))?;
                            return Ok(n as i64);
                        }
                        _ => return Err(EFAULT),
                    }
                }
                Self::io_direct_align(&f, sqe.addr, sqe.len as usize, rw_at, false)?;
                let mut k = vfs::vops::vec_zeroed((sqe.len as usize).min(MAX_IO_URING_BUF));
                let nb = f.nonblock() || rwf_nowait;
                let n = (crate::syscall::do_read_with_nb(&f, &mut k, rw_at, nb, false)? as usize).min(k.len());
                mm_xfer(&ctx.mm, sqe.addr, None, Some(&k[..n]))?;
                Ok(n as i64)
            }
            IORING_OP_WRITE | IORING_OP_WRITE_FIXED => {
                if !f.writable() { return Err(EBADF); }
                if sqe.opcode == IORING_OP_WRITE_FIXED {
                    let slot = {
                        let rg = self.reg.lock_irqsave();
                        rg.buffers.get(sqe.buf_index as usize).cloned()
                    };
                    match slot {
                        Some(RegBufSlot::Uaddr { base, len: blen }) => {
                            if !fixed_buf_contains(base, blen, sqe.addr, sqe.len) { return Err(EFAULT); }
                        }
                        Some(RegBufSlot::DmaBuf { frames, size }) => {
                            if !dmabuf_subrange_ok(size, sqe.addr, sqe.len) { return Err(EFAULT); }
                            let mut k = vfs::vops::vec_zeroed((sqe.len as usize).min(MAX_IO_URING_BUF));
                            dmabuf_xfer(&*frames, size, sqe.addr, Some(&mut k), None)?;
                            let nb = f.nonblock() || rwf_nowait;
                            return crate::syscall::do_write_with_nb(&f, &k, rw_at, false, nb, false);
                        }
                        _ => return Err(EFAULT),
                    }
                }
                Self::io_direct_align(&f, sqe.addr, sqe.len as usize, rw_at, true)?;
                let mut k = vfs::vops::vec_zeroed((sqe.len as usize).min(MAX_IO_URING_BUF));
                mm_xfer(&ctx.mm, sqe.addr, Some(&mut k), None)?;
                let nb = f.nonblock() || rwf_nowait;
                crate::syscall::do_write_with_nb(&f, &k, rw_at, false, nb, false)
            }
            IORING_OP_READV => {
                if !f.readable() { return Err(EBADF); }
                let iovs = Self::io_read_iov(ctx, sqe.addr, sqe.len)?;
                let mut total = 0usize;
                let nb = f.nonblock() || rwf_nowait;
                let n_iov = iovs.len();
                let mut ii: usize = 0;
                while ii < n_iov
                    invariant
                        0 <= ii <= n_iov,
                        n_iov == iovs@.len(),
                    decreases n_iov - ii,
                {
                    let (b, l) = iovs[ii];
                    ii += 1;
                    if l == 0 { continue; }
                    let at = match rw_at { Some(o) => Some(o.saturating_add(total as u64)), None => None };
                    Self::io_direct_align(&f, b, l, at, false)?;
                    let mut k = vfs::vops::vec_zeroed(l.min(MAX_IO_URING_BUF));
                    let n = (crate::syscall::do_read_with_nb(&f, &mut k, at, nb, false)? as usize).min(k.len());
                    mm_xfer(&ctx.mm, b, None, Some(&k[..n]))?;
                    total = total.saturating_add(n);
                    if n < l { break; }
                }
                Ok(total as i64)
            }
            _ => {
                if !f.writable() { return Err(EBADF); }
                let iovs = Self::io_read_iov(ctx, sqe.addr, sqe.len)?;
                let mut total = 0usize;
                let nb = f.nonblock() || rwf_nowait;
                let n_iov = iovs.len();
                let mut ii: usize = 0;
                while ii < n_iov
                    invariant
                        0 <= ii <= n_iov,
                        n_iov == iovs@.len(),
                    decreases n_iov - ii,
                {
                    let (b, l) = iovs[ii];
                    ii += 1;
                    if l == 0 { continue; }
                    let at = match rw_at { Some(o) => Some(o.saturating_add(total as u64)), None => None };
                    Self::io_direct_align(&f, b, l, at, true)?;
                    let mut k = vfs::vops::vec_zeroed(l.min(MAX_IO_URING_BUF));
                    mm_xfer(&ctx.mm, b, Some(&mut k), None)?;
                    match crate::syscall::do_write_with_nb(&f, &k, at, false, nb, false) {
                        Ok(n) => {
                            let nu = (n as usize).min(k.len());
                            total = total.saturating_add(nu);
                            if nu < l { break; }
                        }
                        Err(e) => return if total > 0 { Ok(total as i64) } else { Err(e) },
                    }
                }
                Ok(total as i64)
            }
        }
    }

    fn exec_op_fs(&self, ctx: &ProcCtx, sqe: &DecodedSqe, fd: i32) -> Result<i64, i32> {
        match sqe.opcode {
            IORING_OP_FSYNC => {
                let f = Self::io_get_file(ctx, fd)?;
                if f.is_path() { return Err(EBADF); }
                if let Some((v, l)) = f.loc() { v.fs(l).sync()?; }
                Ok(0)
            }
            IORING_OP_SYNC_FILE_RANGE => {
                let f = Self::io_get_file(ctx, fd)?;
                if f.is_path() { return Err(EBADF); }
                let off_i = sqe.off as i64;
                let nbytes_i = sqe.len as i64;
                if off_i < 0 || nbytes_i < 0 || (sqe.op_flags & !7) != 0 || off_i.checked_add(nbytes_i).is_none() {
                    return Err(EINVAL);
                }
                match &f.kind {
                    Kind::Inode { ns, fs, loc } => {
                        let fmt = ns.stat(*loc)?.mode & vfs::S_IFMT;
                        if fmt != vfs::S_IFREG && fmt != vfs::S_IFBLK { return Err(ESPIPE); }
                        if sqe.op_flags & 6 != 0 { let _ = fs.sync(); }
                        Ok(0)
                    }
                    Kind::Chr { ns, loc, .. } => {
                        if ns.stat(*loc)?.mode & vfs::S_IFMT == vfs::S_IFBLK { Ok(0) } else { Err(ESPIPE) }
                    }
                    _ => Err(ESPIPE),
                }
            }
            IORING_OP_FALLOCATE => {
                let f = Self::io_get_file(ctx, fd)?;
                if !f.writable() { return Err(EBADF); }
                let mode = sqe.len;
                let off_i = sqe.off as i64;
                let len_i = sqe.addr as i64;
                if off_i < 0 || len_i <= 0 { return Err(EINVAL); }
                let end_i64 = match off_i.checked_add(len_i) {
                    Some(v) => v,
                    None => return Err(EFBIG),
                };
                let (fs, loc) = match &f.kind {
                    Kind::Inode { fs, loc, .. } => (fs, loc),
                    _ => return Err(ENODEV),
                };
                let a = fs.getattr(loc.ino)?;
                if vfs::is_dir(a.mode) { return Err(EISDIR); }
                if a.mode & vfs::S_IFMT != vfs::S_IFREG { return Err(ENODEV); }
                fs.fs_ctl(loc.ino, vfs::FsOp::Fallocate { mode, off: off_i as u64, len: len_i as u64 })?;
                if mode & 0x08 != 0 {
                    crate::usermm::punch_file_cache_and_unmap(fs, loc.ino, off_i as u64, u64::MAX);
                    if let Ok(na) = fs.getattr(loc.ino) {
                        crate::usermm::page_cache_truncate(fs, loc.ino, na.size);
                    }
                } else if mode & 0x20 != 0 {
                    crate::usermm::punch_file_cache_and_unmap(fs, loc.ino, off_i as u64, u64::MAX);
                } else if mode & (0x02 | 0x10) != 0 {
                    crate::usermm::punch_file_cache_and_unmap(fs, loc.ino, off_i as u64, end_i64 as u64);
                } else if (mode & 0x01) == 0 {
                    crate::usermm::page_cache_clear_cached_size(fs, loc.ino);
                }
                Ok(0)
            }
            IORING_OP_FADVISE => {
                let f = Self::io_get_file(ctx, fd)?;
                if f.is_path() { return Err(EBADF); }
                if matches!(f.kind, Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_)) { return Err(ESPIPE); }
                let len_i = sqe.len as i64;
                let advice = sqe.op_flags;
                if len_i < 0 || advice > 5 { return Err(EINVAL); }
                if advice == 4 {
                    if let Kind::Inode { fs, loc, .. } = &f.kind {
                        if f.writable() {
                            let _ = usermm::page_cache_fsync(fs, loc.ino);
                        }
                        let off_u = (sqe.off as i64).max(0) as u64;
                        let start = off_u & !(PAGE - 1);
                        let end = if len_i == 0 { u64::MAX } else { off_u.saturating_add(len_i as u64) };
                        usermm::evict_file_cache(fs, loc.ino, start, end);
                    }
                }
                Ok(0)
            }
            IORING_OP_MADVISE => {
                let advice = sqe.op_flags;
                let addr = sqe.addr;
                let len = sqe.len as u64;
                if (addr & (PAGE - 1)) != 0 { return Err(EINVAL); }
                let aligned = match len.checked_add(PAGE - 1) {
                    Some(v) => v & !(PAGE - 1),
                    None => return Err(EINVAL),
                };
                if aligned == 0 { return Ok(0); }
                let end = match addr.checked_add(aligned) {
                    Some(v) => v,
                    None => return Err(ENOMEM),
                };
                let mut g = ctx.mm.lock();
                if !g.is_mapped(addr, end) { return Err(ENOMEM); }
                match advice {
                    0..=3 => Ok(0),
                    4 | 8 | 9 => { g.discard(addr, end); Ok(0) }
                    16 | 17 => { let b = advice == 16; g.set_vma_flag(addr, end, |v| v.dontdump = b); Ok(0) }
                    18 | 19 => { let b = advice == 18; g.set_vma_flag(addr, end, |v| v.wipe_on_fork = b); Ok(0) }
                    100 => {
                        if !ctx.proc_.cred().has(crate::perm::CAP_SYS_ADMIN) { return Err(EPERM); }
                        g.poison_range(addr, end);
                        Ok(0)
                    }
                    102 | 103 => { g.set_guard(addr, end, advice == 102); Ok(0) }
                    _ => Err(EINVAL),
                }
            }
            IORING_OP_OPENAT => Self::io_do_open(ctx, fd, sqe.addr, sqe.op_flags, sqe.len, 0),
            IORING_OP_OPENAT2 => {
                let sz = sqe.len as usize;
                if sz < 24 || sz > 4096 { return Err(EINVAL); }
                let mut how = [0u8; 24];
                mm_xfer(&ctx.mm, sqe.off, Some(&mut how), None)?;
                if sz > 24 {
                    let mut tail = vfs::vops::vec_zeroed(sz - 24);
                    mm_xfer(&ctx.mm, sqe.off.saturating_add(24), Some(&mut tail), None)?;
                    let tlen = tail.len();
                    let mut ti: usize = 0;
                    while ti < tlen
                        invariant
                            0 <= ti <= tlen,
                            tlen == tail@.len(),
                        decreases tlen - ti,
                    {
                        if tail[ti] != 0 { return Err(E2BIG); }
                        ti += 1;
                    }
                }
                let oflags = read_u64_le(&how, 0);
                let mode = read_u64_le(&how, 8);
                let resolve = read_u64_le(&how, 16);
                validate_open_how(oflags, mode, resolve)?;
                Self::io_do_open(ctx, fd, sqe.addr, oflags as u32, mode as u32, resolve)
            }
            IORING_OP_CLOSE => {
                match ctx.files.close(fd) {
                    Ok(_) => Ok(0),
                    Err(e) => Err(e),
                }
            }
            IORING_OP_STATX => {
                let p = Self::io_mm_cstr(ctx, sqe.addr)?;
                let v = Self::io_proc_vfs(ctx);
                let (l, a) = if p.is_empty() && (sqe.op_flags & 0x1000 != 0) && fd >= 0 {
                    let f = Self::io_get_file(ctx, fd)?;
                    let (fv, fl) = match f.loc() {
                        Some(pair) => pair,
                        None => return Err(EBADF),
                    };
                    (fl, fv.stat(fl)?)
                } else {
                    if p.is_empty() { return Err(ENOENT); }
                    let l = v.resolve(Self::io_base_for(ctx, fd, &p)?, &p, sqe.op_flags & 0x100 == 0)?;
                    (l, v.stat(l)?)
                };
                let dst = if sqe.off != 0 { sqe.off } else { sqe.addr3 };
                let is_mount_root = match v.mount_root(l.mnt) {
                    Some(mr) => mr == l.ino,
                    None => false,
                };
                let fsn = v.fs(l).name();
                let is_mem_fs = vfs::vops::str_eq(fsn, "tmpfs")
                    || vfs::vops::str_eq(fsn, "ramfs")
                    || vfs::vops::str_eq(fsn, "memfd");
                let sdev = v.mount_dev(l) as u32;
                let mnt_id = if sqe.len & 0x4000 != 0 { v.mount_unique_id(l.mnt) } else { (l.mnt as u64).saturating_add(1) };
                let raw = crate::syscall::statx_encode_raw(&a, sqe.len, is_mount_root, is_mem_fs, 0, sdev, mnt_id);
                mm_xfer(&ctx.mm, dst, None, Some(&raw))?;
                Ok(0)
            }
            IORING_OP_UNLINKAT => {
                if sqe.op_flags & !0x200 != 0 { return Err(EINVAL); }
                let p = Self::io_mm_cstr(ctx, sqe.addr)?;
                if p.is_empty() { return Err(ENOENT); }
                let v = Self::io_proc_vfs(ctx);
                let b = Self::io_base_for(ctx, fd, &p)?;
                let cred = ctx.proc_.cred();
                if let Ok((par, _)) = v.resolve_parent(b, &p) {
                    let da = v.stat(par)?;
                    crate::perm::permission(&cred, &da, vfs::MAY_WRITE | vfs::MAY_EXEC, cred.fsuid, cred.in_group(da.gid))?;
                }
                if sqe.op_flags & 0x200 != 0 { v.rmdir(b, &p)?; } else { v.unlink(b, &p)?; }
                Ok(0)
            }
            IORING_OP_MKDIRAT => {
                let p = Self::io_mm_cstr(ctx, sqe.addr)?;
                if p.is_empty() { return Err(ENOENT); }
                let v = Self::io_proc_vfs(ctx);
                let b = Self::io_base_for(ctx, fd, &p)?;
                let umask = ctx.proc_.fs.lock_irqsave().umask;
                v.mkdir(b, &p, vfs::S_IFDIR | (sqe.len & 0o7777 & !umask))?;
                Ok(0)
            }
            IORING_OP_SYMLINKAT => {
                let t = Self::io_mm_cstr(ctx, sqe.addr)?;
                let p = Self::io_mm_cstr(ctx, sqe.off)?;
                if p.is_empty() { return Err(ENOENT); }
                let v = Self::io_proc_vfs(ctx);
                let b = Self::io_base_for(ctx, fd, &p)?;
                v.symlink(b, &t, &p)?;
                Ok(0)
            }
            IORING_OP_LINKAT => {
                if sqe.op_flags & !0x1400 != 0 { return Err(EINVAL); }
                let op = Self::io_mm_cstr(ctx, sqe.addr)?;
                let np = Self::io_mm_cstr(ctx, sqe.off)?;
                if np.is_empty() { return Err(ENOENT); }
                let v = Self::io_proc_vfs(ctx);
                let new_dfd = sqe.len as i32;
                let nb = Self::io_base_for(ctx, new_dfd, &np)?;
                let follow = (sqe.op_flags & 0x400) != 0;
                if op.is_empty() {
                    if (sqe.op_flags & 0x1000 == 0) || fd < 0 { return Err(ENOENT); }
                    let f = Self::io_get_file(ctx, fd)?;
                    let (_, ol) = match f.loc() {
                        Some(pair) => pair,
                        None => return Err(ENOENT),
                    };
                    v.link_loc(ol, nb, &np)?;
                } else {
                    let ob = Self::io_base_for(ctx, fd, &op)?;
                    let ol = v.resolve(ob, &op, follow)?;
                    v.link_loc(ol, nb, &np)?;
                }
                Ok(0)
            }
            _ => {
                if (sqe.op_flags & !3) != 0 || (sqe.op_flags & 3 == 3) { return Err(EINVAL); }
                let op = Self::io_mm_cstr(ctx, sqe.addr)?;
                let np = Self::io_mm_cstr(ctx, sqe.off)?;
                if op.is_empty() || np.is_empty() { return Err(ENOENT); }
                let v = Self::io_proc_vfs(ctx);
                let new_dfd = sqe.len as i32;
                let ob = Self::io_base_for(ctx, fd, &op)?;
                let nb = Self::io_base_for(ctx, new_dfd, &np)?;
                let n_abs = if vfs::vops::str_starts_with(&np, "/") || nb == ob {
                    np
                } else {
                    let mut s = v.path_of(nb)?;
                    s.push('/');
                    s.push_str(&np);
                    s
                };
                if sqe.op_flags & 1 != 0 && v.resolve(ob, &n_abs, false).is_ok() { return Err(EEXIST); }
                if sqe.op_flags & 2 != 0 { v.rename_exchange(ob, &op, &n_abs)?; } else { v.rename(ob, &op, &n_abs)?; }
                Ok(0)
            }
        }
    }

    fn exec_op_net(&self, ctx: &ProcCtx, sqe: &DecodedSqe, fd: i32, rwf_nowait: bool) -> Result<i64, i32> {
        match sqe.opcode {
            IORING_OP_SOCKET => {
                let family = fd as u16;
                let stype = sqe.off as u32;
                let proto = sqe.len;
                let kind = stype & 0xf;
                if !matches!(kind, 1 | 2 | 3 | 5 | 6 | 10) { return Err(EINVAL); }
                let sk = crate::net::create(family, kind, proto)?;
                let file = File::new(Kind::Socket(crate::net::SockFile(sk)), process::O_RDWR | (stype & 0o4000));
                let nfd = Self::io_alloc_fd(ctx, file, stype & 0o2000000 != 0)?;
                Ok(nfd as i64)
            }
            IORING_OP_SHUTDOWN => {
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                if sqe.len > 2 { return Err(EINVAL); }
                match s.shutdown(sqe.len) {
                    Ok(_) => Ok(0),
                    Err(e) => Err(e),
                }
            }
            IORING_OP_ACCEPT => {
                if sqe.op_flags & !(0o4000 | 0o2000000) != 0 { return Err(EINVAL); }
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                let (ns, peer) = s.accept(f.nonblock() || rwf_nowait)?;
                let file = File::new(Kind::Socket(crate::net::SockFile(ns)), process::O_RDWR | (sqe.op_flags & 0o4000));
                let nfd = Self::io_alloc_fd(ctx, file, sqe.op_flags & 0o2000000 != 0)?;
                if let Err(e) = Self::io_write_sockaddr(ctx, &peer, sqe.addr, sqe.off) {
                    let _ = ctx.files.close(nfd);
                    return Err(e);
                }
                Ok(nfd as i64)
            }
            IORING_OP_CONNECT => {
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                let a = Self::io_read_sockaddr(ctx, sqe.addr, sqe.off as u32)?;
                match s.connect(&a, f.nonblock() || rwf_nowait) {
                    Ok(_) => Ok(0),
                    Err(e) => Err(e),
                }
            }
            IORING_OP_SEND => {
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                let mut k = vfs::vops::vec_zeroed((sqe.len as usize).min(MAX_IO_URING_BUF));
                mm_xfer(&ctx.mm, sqe.addr, Some(&mut k), None)?;
                let nb = f.nonblock() || (sqe.op_flags & crate::net::MSG_DONTWAIT != 0) || rwf_nowait;
                match s.send(&k, None, sqe.op_flags, nb, Vec::new()) {
                    Ok(n) => Ok(n as i64),
                    Err(e) => Err(e),
                }
            }
            IORING_OP_RECV => {
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                let mut k = vfs::vops::vec_zeroed((sqe.len as usize).min(MAX_IO_URING_BUF));
                let nb = f.nonblock() || (sqe.op_flags & crate::net::MSG_DONTWAIT != 0) || rwf_nowait;
                let (n_raw, full, _, _) = s.recv(&mut k, sqe.op_flags, nb)?;
                let n = n_raw.min(k.len());
                mm_xfer(&ctx.mm, sqe.addr, None, Some(&k[..n]))?;
                Ok(if sqe.op_flags & crate::net::MSG_TRUNC != 0 { full } else { n } as i64)
            }
            IORING_OP_SENDMSG => {
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                let mut mh = [0u8; 56];
                mm_xfer(&ctx.mm, sqe.addr, Some(&mut mh), None)?;
                let m_name = read_u64_le(&mh, 0);
                let m_namelen = if m_name == 0 { 0 } else { read_u32_le(&mh, 8) };
                let m_iov = read_u64_le(&mh, 16);
                let m_iovlen = read_u64_le(&mh, 24) as u32;
                let to = if m_name != 0 { Some(Self::io_read_sockaddr(ctx, m_name, m_namelen)?) } else { None };
                let iovs = Self::io_read_iov(ctx, m_iov, m_iovlen)?;
                let mut data = Vec::new();
                let n_iov = iovs.len();
                let mut ii: usize = 0;
                while ii < n_iov
                    invariant
                        0 <= ii <= n_iov,
                        n_iov == iovs@.len(),
                    decreases n_iov - ii,
                {
                    let (b, l) = iovs[ii];
                    let take = l.min(MAX_IO_URING_BUF.saturating_sub(data.len()));
                    let off = data.len();
                    if take <= usize::MAX - off {
                        vfs::vops::vec_resize(&mut data, off + take, 0u8);
                        mm_xfer(&ctx.mm, b, Some(&mut data[off..]), None)?;
                    }
                    ii += 1;
                }
                let nb = f.nonblock() || (sqe.op_flags & crate::net::MSG_DONTWAIT != 0) || rwf_nowait;
                let to_slice = match &to {
                    Some(v) => Some(v.as_slice()),
                    None => None,
                };
                match s.send(&data, to_slice, sqe.op_flags, nb, Vec::new()) {
                    Ok(n) => Ok(n as i64),
                    Err(e) => Err(e),
                }
            }
            _ => {
                let f = Self::io_get_file(ctx, fd)?;
                let s = crate::net::socket_of(&f)?;
                let mut mh = [0u8; 56];
                mm_xfer(&ctx.mm, sqe.addr, Some(&mut mh), None)?;
                let m_name = read_u64_le(&mh, 0);
                let m_namelen = if m_name == 0 { 0 } else { read_u32_le(&mh, 8) };
                let m_iov = read_u64_le(&mh, 16);
                let m_iovlen = read_u64_le(&mh, 24) as u32;
                let iovs = Self::io_read_iov(ctx, m_iov, m_iovlen)?;
                let n_iov = iovs.len();
                let mut sum_tot: usize = 0;
                let mut si: usize = 0;
                while si < n_iov
                    invariant
                        0 <= si <= n_iov,
                        n_iov == iovs@.len(),
                    decreases n_iov - si,
                {
                    sum_tot = sum_tot.saturating_add(iovs[si].1);
                    si += 1;
                }
                let total = sum_tot.min(1usize << 22);
                let mut k = vfs::vops::vec_zeroed(total);
                let nb = f.nonblock() || (sqe.op_flags & crate::net::MSG_DONTWAIT != 0) || rwf_nowait;
                let (n_raw, full, from, _) = s.recv(&mut k, sqe.op_flags, nb)?;
                let n = n_raw.min(k.len());
                let mut done = 0usize;
                let mut ii: usize = 0;
                while ii < n_iov
                    invariant
                        0 <= ii <= n_iov,
                        n_iov == iovs@.len(),
                        done <= n,
                        n <= k@.len(),
                    decreases n_iov - ii,
                {
                    let (b, l) = iovs[ii];
                    if done >= n { break; }
                    let c = l.min(n - done);
                    mm_xfer(&ctx.mm, b, None, Some(&k[done..done + c]))?;
                    done += c;
                    ii += 1;
                }
                if m_name != 0 {
                    let a = match from {
                        Some(v) => v,
                        None => Vec::new(),
                    };
                    let nl = (m_namelen as usize).min(a.len());
                    mm_xfer(&ctx.mm, m_name, None, Some(&a[..nl]))?;
                    let alen_le = vfs::vops::u32_to_le(a.len() as u32);
                    mm_xfer(&ctx.mm, sqe.addr.saturating_add(8), None, Some(&alen_le))?;
                }
                Ok(if sqe.op_flags & crate::net::MSG_TRUNC != 0 { full } else { n } as i64)
            }
        }
    }

    fn exec_sqe_mm(&self, ctx: &ProcCtx, sqe: &DecodedSqe, resolved_fd: Option<i32>, cancel: Option<&Shared<AtomicBoolCell>>) -> i32 {
        let fd = if let Some(rfd) = resolved_fd {
            rfd
        } else if sqe.flags & IOSQE_FIXED_FILE != 0 {
            let reg = self.reg.lock_irqsave();
            match reg.files.get(sqe.fd as usize).copied() {
                Some(f) if f >= 0 => f,
                _ => return -EBADF,
            }
        } else {
            sqe.fd
        };

        if let Some(cf) = cancel {
            if cf.load() {
                return -ECANCELED_VAL;
            }
        }

        let rwf_nowait = (sqe.op_flags & 8) != 0;
        let rw_at = io_uring_rw_offset(sqe.off);

        let res: Result<i64, i32> = match sqe.opcode {
            IORING_OP_NOP => Ok(0),
            IORING_OP_READ | IORING_OP_READ_FIXED | IORING_OP_WRITE | IORING_OP_WRITE_FIXED | IORING_OP_READV | IORING_OP_WRITEV => {
                self.exec_op_rw(ctx, sqe, fd, rw_at, rwf_nowait)
            }
            IORING_OP_FSYNC | IORING_OP_SYNC_FILE_RANGE | IORING_OP_FALLOCATE | IORING_OP_FADVISE | IORING_OP_MADVISE
            | IORING_OP_OPENAT | IORING_OP_OPENAT2 | IORING_OP_CLOSE | IORING_OP_STATX | IORING_OP_UNLINKAT
            | IORING_OP_MKDIRAT | IORING_OP_SYMLINKAT | IORING_OP_LINKAT | IORING_OP_RENAMEAT => {
                self.exec_op_fs(ctx, sqe, fd)
            }
            IORING_OP_SOCKET | IORING_OP_SHUTDOWN | IORING_OP_ACCEPT | IORING_OP_CONNECT | IORING_OP_SEND
            | IORING_OP_RECV | IORING_OP_SENDMSG | IORING_OP_RECVMSG => {
                self.exec_op_net(ctx, sqe, fd, rwf_nowait)
            }
            IORING_OP_SPLICE => {
                let sflags = sqe.op_flags & !SPLICE_F_FD_IN_FIXED;
                let fd_in_res = if sqe.op_flags & SPLICE_F_FD_IN_FIXED != 0 {
                    let reg = self.reg.lock_irqsave();
                    match reg.files.get(sqe.splice_fd_in as usize).copied() {
                        Some(x) if x >= 0 => Ok(x),
                        _ => Err(EBADF),
                    }
                } else {
                    Ok(sqe.splice_fd_in)
                };
                match fd_in_res {
                    Err(e) => Err(e),
                    Ok(fd_in) => self.exec_op_splice(ctx, sqe, fd, fd_in, sflags),
                }
            }
            IORING_OP_POLL_ADD => match Self::io_get_file(ctx, fd) {
                Err(e) => Err(e),
                Ok(f) => {
                    let want = (sqe.op_flags as u16) & 0x3fff;
                    let rev = crate::syscall::poll_file_ex(&f, want, false);
                    if rev != 0 { Ok(rev as i64) } else { Err(EAGAIN) }
                }
            },
            IORING_OP_POLL_REMOVE => {
                let removed = {
                    let mut ast_g = self.async_st.lock_irqsave();
                    let ast = &mut *ast_g;
                    let plen = ast.polls.len();
                    let mut pi: usize = 0;
                    let mut found: Option<usize> = None;
                    while pi < plen
                        invariant
                            0 <= pi <= plen,
                            plen == ast.polls@.len(),
                            found.is_some() ==> found.unwrap() < plen,
                        decreases plen - pi,
                    {
                        if ast.polls[pi].user_data == sqe.addr {
                            found = Some(pi);
                            break;
                        }
                        pi += 1;
                    }
                    if let Some(pos) = found {
                        let p = ast.polls.remove(pos);
                        p.canceled.store(true);
                        true
                    } else {
                        false
                    }
                };
                if removed {
                    self.push_cqe(Some((sqe.addr, -ECANCELED_VAL, 0)));
                    Ok(0)
                } else {
                    Err(ENOENT)
                }
            }
            IORING_OP_TIMEOUT => {
                if sqe.addr == 0 {
                    Err(EINVAL)
                } else {
                    let mut ts = [0u8; 16];
                    match mm_xfer(&ctx.mm, sqe.addr, Some(&mut ts), None) {
                        Err(e) => Err(e),
                        Ok(()) => {
                            let sec = read_i64_le(&ts, 0);
                            let nsec = read_i64_le(&ts, 8);
                            match timeout_timespec_to_ns(sec, nsec) {
                                Err(e) => Err(e),
                                Ok(val_ns) => {
                                    let now = crate::time::now_ns();
                                    let deadline = if sqe.op_flags & IORING_TIMEOUT_ABS != 0 {
                                        val_ns
                                    } else {
                                        now.saturating_add(val_ns)
                                    };
                                    if deadline > now {
                                        crate::time::sleep_until_interruptible(deadline);
                                    }
                                    Err(ETIMEDOUT_VAL)
                                }
                            }
                        }
                    }
                }
            }
            IORING_OP_TIMEOUT_REMOVE => {
                let mut canceled_ud = None;
                let tr = {
                    let mut ast_g = self.async_st.lock_irqsave();
                    let ast = &mut *ast_g;
                    let tlen = ast.timeouts.len();
                    let mut ti: usize = 0;
                    let mut found: Option<usize> = None;
                    while ti < tlen
                        invariant
                            0 <= ti <= tlen,
                            tlen == ast.timeouts@.len(),
                            found.is_some() ==> found.unwrap() < tlen,
                        decreases tlen - ti,
                    {
                        if ast.timeouts[ti].user_data == sqe.addr && !ast.timeouts[ti].canceled.load() {
                            found = Some(ti);
                            break;
                        }
                        ti += 1;
                    }
                    if let Some(pos) = found {
                        if sqe.op_flags & IORING_TIMEOUT_UPDATE != 0 {
                            ast.timeouts[pos].deadline_ns.store(sqe.off);
                            Ok(0)
                        } else {
                            let t = ast.timeouts.remove(pos);
                            self.timeouts_n.store_relaxed(ast.timeouts.len());
                            t.canceled.store(true);
                            canceled_ud = Some(t.user_data);
                            Ok(0)
                        }
                    } else {
                        Err(ENOENT)
                    }
                };
                if let Some(cud) = canceled_ud {
                    self.push_cqe(Some((cud, -ECANCELED_VAL, 0)));
                }
                tr
            }
            IORING_OP_ASYNC_CANCEL => self.exec_op_async_cancel(sqe.addr),
            _ => Err(EINVAL),
        };
        match res {
            Ok(v) => {
                #[verifier::truncate]
                let iv = v as i32;
                iv
            }
            Err(e) => if e == i32::MIN { -EINVAL } else { -e },
        }
    }

    fn exec_op_splice(&self, ctx: &ProcCtx, sqe: &DecodedSqe, fd: i32, fd_in: i32, sflags: u32) -> Result<i64, i32> {
        let fi = Self::io_get_file(ctx, fd_in)?;
        let fo = Self::io_get_file(ctx, fd)?;
        if !fi.readable() || !fo.writable() { return Err(EBADF); }
        let pipe_in = match &fi.kind { Kind::PipeRead(p) | Kind::PipeRW(p) => Some(p.clone()), _ => None };
        let pipe_out = match &fo.kind { Kind::PipeWrite(p) | Kind::PipeRW(p) => Some(p.clone()), _ => None };
        if pipe_in.is_none() && pipe_out.is_none() { return Err(EINVAL); }
        if sqe.len == 0 { return Ok(0); }
        let len = (sqe.len as usize).min(MAX_IO_URING_BUF);
        let nb = (sflags & 2 != 0) || fi.nonblock() || fo.nonblock();
        let off_in = if (sqe.addr as i64) < 0 { None } else { Some(sqe.addr) };
        let off_out = if (sqe.off as i64) < 0 { None } else { Some(sqe.off) };
        match (pipe_in, pipe_out) {
            (Some(a), Some(b)) => {
                let mut k = vfs::vops::vec_zeroed(len.min(b.room().max(1)));
                let n = a.read(&mut k, nb)?.min(k.len());
                if n == 0 { return Ok(0); }
                match b.write(&k[..n], nb) {
                    Ok(w) => Ok(w as i64),
                    Err(e) => Err(e),
                }
            }
            (Some(a), None) => {
                let mut k = vfs::vops::vec_zeroed(len);
                let n = a.read(&mut k, nb)?.min(k.len());
                if n == 0 { return Ok(0); }
                crate::syscall::do_write_with_nb(&fo, &k[..n], off_out, false, nb, false)
            }
            (None, Some(b)) => {
                let mut k = vfs::vops::vec_zeroed(len.min(b.room().max(1)));
                let n = (crate::syscall::do_read_with_nb(&fi, &mut k, off_in, nb, false)? as usize).min(k.len());
                if n == 0 { return Ok(0); }
                match b.write(&k[..n], nb) {
                    Ok(w) => Ok(w as i64),
                    Err(e) => Err(e),
                }
            }
            (None, None) => Err(EINVAL),
        }
    }

    fn exec_op_async_cancel(&self, target_ud: u64) -> Result<i64, i32> {
        let mut canceled_list = Vec::new();
        {
            let mut ast_g = self.async_st.lock_irqsave();
            let ast = &mut *ast_g;
            let plen = ast.polls.len();
            let mut pi: usize = 0;
            let mut found_poll: Option<usize> = None;
            while pi < plen
                invariant
                    0 <= pi <= plen,
                    plen == ast.polls@.len(),
                    found_poll.is_some() ==> found_poll.unwrap() < plen,
                decreases plen - pi,
            {
                if ast.polls[pi].user_data == target_ud {
                    found_poll = Some(pi);
                    break;
                }
                pi += 1;
            }
            if let Some(pos) = found_poll {
                let p = ast.polls.remove(pos);
                p.canceled.store(true);
                canceled_list.push(p.user_data);
            } else {
                let tlen = ast.timeouts.len();
                let mut ti: usize = 0;
                let mut found_to: Option<usize> = None;
                while ti < tlen
                    invariant
                        0 <= ti <= tlen,
                        tlen == ast.timeouts@.len(),
                        found_to.is_some() ==> found_to.unwrap() < tlen,
                    decreases tlen - ti,
                {
                    if ast.timeouts[ti].user_data == target_ud {
                        found_to = Some(ti);
                        break;
                    }
                    ti += 1;
                }
                if let Some(pos) = found_to {
                    let t = ast.timeouts.remove(pos);
                    self.timeouts_n.store_relaxed(ast.timeouts.len());
                    t.canceled.store(true);
                    canceled_list.push(t.user_data);
                } else {
                    let mut removed_chain_idx: Option<usize> = None;
                    let wlen = ast.work_queue.len();
                    let mut ci: usize = 0;
                    while ci < wlen
                        invariant
                            0 <= ci <= wlen,
                            wlen == ast.work_queue@.len(),
                            removed_chain_idx.is_some() ==> removed_chain_idx.unwrap() < wlen,
                        decreases wlen - ci,
                    {
                        let ch = &ast.work_queue[ci];
                        let slen = ch.steps.len();
                        let mut si: usize = 0;
                        let mut hit = false;
                        while si < slen
                            invariant
                                0 <= si <= slen,
                                slen == ch.steps@.len(),
                            decreases slen - si,
                        {
                            if ch.steps[si].sqe.user_data == target_ud && !ch.steps[si].canceled.load() {
                                ch.steps[si].canceled.store(true);
                                canceled_list.push(target_ud);
                                hit = true;
                                break;
                            }
                            si += 1;
                        }
                        if hit {
                            let mut all_c = true;
                            let mut ai: usize = 0;
                            while ai < slen
                                invariant
                                    0 <= ai <= slen,
                                    slen == ch.steps@.len(),
                                decreases slen - ai,
                            {
                                if !ch.steps[ai].canceled.load() {
                                    all_c = false;
                                    break;
                                }
                                ai += 1;
                            }
                            if all_c {
                                removed_chain_idx = Some(ci);
                            }
                            break;
                        }
                        ci += 1;
                    }
                    if let Some(ci) = removed_chain_idx {
                        if let Some(_ch) = ast.work_queue.remove(ci) {
                            ast.active_chains = ast.active_chains.saturating_sub(1);
                            self.active_chains_n.store_relaxed(ast.active_chains);
                        }
                    }
                }
            }
        }
        if !canceled_list.is_empty() {
            let clen = canceled_list.len();
            let mut ci: usize = 0;
            while ci < clen
                invariant
                    0 <= ci <= clen,
                    clen == canceled_list@.len(),
                decreases clen - ci,
            {
                self.push_cqe(Some((canceled_list[ci], -ECANCELED_VAL, 0)));
                ci += 1;
            }
            let _ = self.drain_seq.fetch_add(1);
            self.drain_wq.wake_all();
            Ok(0)
        } else {
            let already = {
                let ast_g = self.async_st.lock_irqsave();
                let ast = &*ast_g;
                let ilen = ast.in_flight_cancels.len();
                let mut ii: usize = 0;
                let mut found = false;
                while ii < ilen
                    invariant
                        0 <= ii <= ilen,
                        ilen == ast.in_flight_cancels@.len(),
                    decreases ilen - ii,
                {
                    if ast.in_flight_cancels[ii].0 == target_ud {
                        ast.in_flight_cancels[ii].1.store(true);
                        found = true;
                    }
                    ii += 1;
                }
                found
            };
            if already { Err(crate::net::EALREADY) } else { Err(ENOENT) }
        }
    }

    fn ensure_workers_and_evt(&self, need_workers: bool, need_evt: bool) {
        let (spawn_w, spawn_e) = {
            let mut ast = self.async_st.lock_irqsave();
            let w = need_workers && !ast.workers_started;
            if w { ast.workers_started = true; }
            let e = need_evt && !ast.evt_started;
            if e { ast.evt_started = true; }
            (w, e)
        };
        if spawn_w {
            let mut wid: usize = 0;
            while wid < 2usize
                decreases 2usize - wid,
            {
                let weak = self.me.clone();
                let wname = if wid == 0 { "io_uring-wrk0" } else { "io_uring-wrk1" };
                crate::sched::spawn(wname, 0, move || io_uring_worker_loop(weak));
                wid += 1;
            }
        }
        if spawn_e {
            let weak = self.me.clone();
            crate::sched::spawn("io_uring-evt", 0, move || io_uring_evt_loop(weak));
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn drain_sq(&self, ctx_opt: Option<&ProcCtx>, max_cnt: u32, force_worker: bool) -> (u32, u32) {
        let _guard = self.submit_lock.lock();
        let tail = self.ring_u32(4, None);
        let mut head = self.ring_u32(0, None);
        let avail = tail.wrapping_sub(head);
        let cnt = max_cnt.min(avail);
        if cnt == 0 {
            return (0, 0);
        }

        let sq_ent = self.sq_entries;
        let cq_ent = self.cq_entries;
        let nf = self.rings_frames.len();
        let sf = self.sqes_frames.len();
        if !is_pow2_u32(sq_ent) || sq_ent == 0 || sq_ent > SQ_MAX_ENTRIES
            || !is_pow2_u32(cq_ent) || cq_ent == 0 || cq_ent > CQ_MAX_ENTRIES
            || nf > 1048576 || sf > 1048576
            || CQES_OFFSET + (cq_ent as usize) * CQE_SIZE + (sq_ent as usize) * 4 > nf * PAGE_SIZE
            || (sq_ent as usize) * SQE_SIZE > sf * PAGE_SIZE
        {
            return (0, 0);
        }

        if cnt <= 32 {
            let mut sq_idxs = [0u32; 32];
            let mut idx_raw = [0u8; 128];
            let mut ri: usize = 0;
            let cnt_us = cnt as usize;
            let mut cur_head = head;
            while ri < cnt_us
                invariant
                    0 <= ri <= cnt_us <= 32,
                    spec_is_pow2(sq_ent),
                    1u32 <= sq_ent <= SQ_MAX_ENTRIES,
                    spec_is_pow2(cq_ent),
                    1u32 <= cq_ent <= CQ_MAX_ENTRIES,
                    nf <= 1048576usize,
                    nf == self.rings_frames@.len(),
                    CQES_OFFSET + (cq_ent as usize) * CQE_SIZE + (sq_ent as usize) * 4usize <= nf * PAGE_SIZE,
                decreases cnt_us - ri,
            {
                let (sqa_page, sqa_off) = sq_array_u32_loc(cur_head, sq_ent, cq_ent, nf);
                let mut chunk = cnt_us - ri;
                let mask = sq_ent - 1;
                let slot = (cur_head & mask) as usize;
                let rem_ring = (sq_ent as usize).saturating_sub(slot);
                if chunk > rem_ring && rem_ring >= 1 {
                    chunk = rem_ring;
                }
                while chunk > 1 && sqa_off + chunk * 4 > PAGE_SIZE
                    invariant
                        1 <= chunk <= 32usize,
                        chunk <= cnt_us - ri,
                        sqa_off + 4usize <= PAGE_SIZE,
                    decreases chunk,
                {
                    chunk = chunk - 1;
                }
                self.rings_frames[sqa_page].read_bytes(sqa_off, &mut idx_raw[..chunk * 4]);
                let mut j: usize = 0;
                while j < chunk
                    invariant
                        0 <= j <= chunk,
                        ri + chunk <= 32usize,
                    decreases chunk - j,
                {
                    sq_idxs[ri + j] = read_u32_le(&idx_raw, j * 4);
                    j += 1;
                }
                cur_head = cur_head.wrapping_add(chunk as u32);
                ri += chunk;
            }

            let mut start_bi: usize = 0;
            let mut cq_avail_fast: u32 = 0;
            if !force_worker && self.active_chains_n.load_relaxed() == 0 && crate::sched::current_syscall_fast_flags() != 0 {
                let mut raw = [0u8; 64];
                let mut sqe_page_buf = [0u8; 2048];
                let mut contig_sqe_ok = false;
                if cnt_us >= 2 && cnt_us <= 32 && sq_idxs[0] < sq_ent {
                    let base_idx = sq_idxs[0];
                    if (base_idx as usize) + cnt_us <= (sq_ent as usize) {
                        let (pi0, po0) = sqe_frame_loc(base_idx, sq_ent, sf);
                        if po0 + cnt_us * 64usize <= PAGE_SIZE {
                            let mut ci: usize = 1;
                            let mut is_seq = true;
                            while ci < cnt_us
                                invariant
                                    1 <= ci <= cnt_us <= 32,
                                    (base_idx as usize) + cnt_us <= (sq_ent as usize),
                                    sq_ent <= SQ_MAX_ENTRIES,
                                decreases cnt_us - ci,
                            {
                                if (sq_idxs[ci] as usize) != (base_idx as usize) + ci {
                                    is_seq = false;
                                    break;
                                }
                                ci += 1;
                            }
                            if is_seq {
                                self.sqes_frames[pi0].read_bytes(po0, &mut sqe_page_buf[..cnt_us * 64usize]);
                                contig_sqe_ok = true;
                            }
                        }
                    }
                }
                if contig_sqe_ok
                    && nf >= 1
                    && !self.has_cq_overflow.load_relaxed()
                    && self.timeouts_n.load_relaxed() == 0
                    && self.hub.sub_count.load_relaxed() == 0
                    && !self.has_eventfd.load_relaxed()
                    && (cq_ent as usize) >= cnt_us
                {
                    let mut cqe_buf = [0u8; 512];
                    let mut all_nop = true;
                    let mut ni: usize = 0;
                    while ni < cnt_us
                        invariant
                            0 <= ni <= cnt_us <= 32,
                            cqe_buf@.len() == 512usize,
                            sqe_page_buf@.len() == 2048usize,
                        decreases cnt_us - ni,
                    {
                        let sbase = ni * 64usize;
                        if sqe_page_buf[sbase] != IORING_OP_NOP || sqe_page_buf[sbase + 1usize] != 0 {
                            all_nop = false;
                            break;
                        }
                        let cbase = ni * 16usize;
                        vfs::vops::slice_copy(&mut cqe_buf[cbase..cbase + 8usize], &sqe_page_buf[sbase + 32usize..sbase + 40usize]);
                        ni += 1;
                    }
                    if all_nop {
                        let mut cq_fast_avail: Option<u32> = None;
                        {
                            let mut g = self.cq_lock.lock_irqsave();
                            if vfs::vops::vecdeque_is_empty(&g.overflow) {
                                let head_cq = self.ring_u32(8, None);
                                let tail_cq = self.ring_u32(12, None);
                                let used = tail_cq.wrapping_sub(head_cq);
                                let free = cq_ent.saturating_sub(used);
                                let (pi, po) = cqe_frame_loc(tail_cq, cq_ent, nf);
                                let mask = cq_ent - 1u32;
                                let slot = (tail_cq & mask) as usize;
                                let rem_ring = (cq_ent as usize).saturating_sub(slot);
                                if free >= cnt && rem_ring >= cnt_us && po + cnt_us * 16usize <= PAGE_SIZE {
                                    self.rings_frames[pi].write_bytes(po, &cqe_buf[..cnt_us * 16usize]);
                                    g.total_pushed = g.total_pushed.saturating_add(cnt as u64);
                                    let new_tail = tail_cq.wrapping_add(cnt);
                                    self.ring_u32(12, Some(new_tail));
                                    let _ = self.cq_seq.fetch_add(1);
                                    cq_fast_avail = Some(new_tail.wrapping_sub(head_cq));
                                }
                            }
                        }
                        if let Some(av) = cq_fast_avail {
                            self.ring_u32(0, Some(head.wrapping_add(cnt)));
                            if self.cq_wq.has_waiters_seqcst() {
                                let _ = self.cq_wq.wake_all_nofence();
                            }
                            return (cnt, av);
                        }
                    }
                }
                let mut fast_cqes = [(0u64, 0i32, 0u32); 32];
                let mut fast_n: usize = 0;
                let mut cached_fd: i32 = -1;
                let mut cached_file: Option<Shared<File>> = None;
                let mut si: usize = 0;
                while si < cnt_us
                    invariant
                        0 <= si <= cnt_us <= 32,
                        0 <= fast_n <= si,
                        spec_is_pow2(sq_ent),
                        1u32 <= sq_ent <= SQ_MAX_ENTRIES,
                        sf <= 1048576usize,
                        sf == self.sqes_frames@.len(),
                        (sq_ent as usize) * SQE_SIZE <= sf * PAGE_SIZE,
                    decreases cnt_us - si,
                {
                    let sqe_idx = sq_idxs[si];
                    if sqe_idx >= sq_ent {
                        break;
                    }
                    if contig_sqe_ok {
                        let base = si * 64usize;
                        let op = sqe_page_buf[base];
                        let fl = sqe_page_buf[base + 1usize];
                        if op == IORING_OP_NOP && (fl & !IOSQE_CQE_SKIP_SUCCESS) == 0 {
                            if (fl & IOSQE_CQE_SKIP_SUCCESS) == 0 {
                                fast_cqes[fast_n] = (read_u64_le(&sqe_page_buf, base + 32usize), 0, 0);
                                fast_n += 1;
                            }
                            si += 1;
                            continue;
                        }
                        vfs::vops::slice_copy(&mut raw, &sqe_page_buf[base..base + 64usize]);
                    } else {
                        let (pi, po) = sqe_frame_loc(sqe_idx, sq_ent, sf);
                        self.sqes_frames[pi].read_bytes(po, &mut raw);
                    }
                    let op = raw[0];
                    let fl = raw[1];
                    if (fl & !IOSQE_CQE_SKIP_SUCCESS) != 0 || (op != IORING_OP_NOP && op != IORING_OP_READ) {
                        break;
                    }
                    if op == IORING_OP_NOP {
                        if (fl & IOSQE_CQE_SKIP_SUCCESS) == 0 {
                            fast_cqes[fast_n] = (read_u64_le(&raw, 32), 0, 0);
                            fast_n += 1;
                        }
                        si += 1;
                        continue;
                    }
                    if (read_u32_le(&raw, 28) & 8) != 0 {
                        break;
                    }
                    let fd = read_i32_le(&raw, 4);
                    let off = read_u64_le(&raw, 8);
                    let addr = read_u64_le(&raw, 16);
                    let len = read_u32_le(&raw, 24);
                    let ud = read_u64_le(&raw, 32);
                    let f_ref = if fd == cached_fd && cached_file.is_some() {
                        match &cached_file {
                            Some(f) => f,
                            None => break,
                        }
                    } else {
                        match crate::syscall::file(fd) {
                            Ok(nf_arc) => {
                                cached_fd = fd;
                                cached_file = Some(nf_arc);
                                match &cached_file {
                                    Some(f) => f,
                                    None => break,
                                }
                            }
                            Err(e) => {
                                if (fl & IOSQE_CQE_SKIP_SUCCESS) == 0 {
                                    let neg_e = if e == i32::MIN { -EINVAL } else { -e };
                                    fast_cqes[fast_n] = (ud, neg_e, 0);
                                    fast_n += 1;
                                }
                                si += 1;
                                continue;
                            }
                        }
                    };
                    if !matches!(&f_ref.kind, Kind::Inode { .. }) {
                        break;
                    }
                    if len == 4096 && off != u64::MAX && (off & 4095) == 0 && fl == 0 && si + 1 < cnt_us {
                        let mut raw2 = [0u8; 64];
                        let mut uaddrs = [0u64; 16];
                        let mut uds = [0u64; 16];
                        uaddrs[0] = addr;
                        uds[0] = ud;
                        let mut run: usize = 1;
                        while run < 16 && si + run < cnt_us
                            invariant
                                1 <= run <= 16usize,
                                si + run <= cnt_us <= 32,
                                spec_is_pow2(sq_ent),
                                1u32 <= sq_ent <= SQ_MAX_ENTRIES,
                                sf <= 1048576usize,
                                sf == self.sqes_frames@.len(),
                                (sq_ent as usize) * SQE_SIZE <= sf * PAGE_SIZE,
                            decreases 16usize - run,
                        {
                            let idx_n = sq_idxs[si + run];
                            if idx_n >= sq_ent {
                                break;
                            }
                            let (pi2, po2) = sqe_frame_loc(idx_n, sq_ent, sf);
                            self.sqes_frames[pi2].read_bytes(po2, &mut raw2);
                            if raw2[0] != IORING_OP_READ
                                || raw2[1] != 0
                                || read_i32_le(&raw2, 4) != fd
                                || read_u32_le(&raw2, 24) != 4096
                                || (read_u32_le(&raw2, 28) & 8) != 0
                                || read_u64_le(&raw2, 8) != off.saturating_add((run as u64) * 4096u64)
                            {
                                break;
                            }
                            uaddrs[run] = read_u64_le(&raw2, 16);
                            uds[run] = read_u64_le(&raw2, 32);
                            run += 1;
                        }
                        if run >= 2 {
                            let mut out_r = [0i32; 16];
                            if crate::syscall_fs::io_uring_fast_read_batch_pages(f_ref, off, &uaddrs[..run], &mut out_r) {
                                let mut rk: usize = 0;
                                while rk < run
                                    invariant
                                        0 <= rk <= run <= 16usize,
                                        fast_n <= si + rk,
                                        si + run <= cnt_us <= 32,
                                    decreases run - rk,
                                {
                                    fast_cqes[fast_n] = (uds[rk], out_r[rk], 0);
                                    fast_n += 1;
                                    rk += 1;
                                }
                                si += run;
                                continue;
                            }
                        }
                    }
                    let rw_at = io_uring_rw_offset(off);
                    let res = match crate::syscall_fs::sys_read_file_pub(f_ref, addr, len as usize, rw_at) {
                        Ok(n) => n as i32,
                        Err(e) => if e == i32::MIN { -EINVAL } else { -e },
                    };
                    if !(res >= 0 && (fl & IOSQE_CQE_SKIP_SUCCESS) != 0) {
                        fast_cqes[fast_n] = (ud, res, 0);
                        fast_n += 1;
                    }
                    si += 1;
                }
                if si == cnt_us {
                    self.ring_u32(0, Some(head.wrapping_add(cnt)));
                    let cq_avail = self.push_cqes_batch(&fast_cqes[..fast_n]);
                    return (cnt, cq_avail);
                }
                if si > 0 {
                    head = head.wrapping_add(si as u32);
                    if fast_n > 0 {
                        cq_avail_fast = self.push_cqes_batch(&fast_cqes[..fast_n]);
                    }
                    start_bi = si;
                }
            }

            let z = DecodedSqe {
                opcode: 0, flags: 0, ioprio: 0, fd: 0, off: 0, addr: 0, len: 0,
                op_flags: 0, user_data: 0, buf_index: 0, splice_fd_in: 0, addr3: 0,
            };
            let mut sbatch = [z; 32];
            let mut s_len: usize = 0;
            let mut bi: usize = start_bi;
            while bi < cnt_us
                invariant
                    0 <= bi <= cnt_us <= 32,
                    0 <= s_len <= bi,
                    spec_is_pow2(sq_ent),
                    1u32 <= sq_ent <= SQ_MAX_ENTRIES,
                    sf <= 1048576usize,
                    sf == self.sqes_frames@.len(),
                    (sq_ent as usize) * SQE_SIZE <= sf * PAGE_SIZE,
                decreases cnt_us - bi,
            {
                let sqe_idx = sq_idxs[bi];
                head = head.wrapping_add(1);
                if sqe_idx < sq_ent {
                    let (pi, po) = sqe_frame_loc(sqe_idx, sq_ent, sf);
                    let mut raw = [0u8; 64];
                    self.sqes_frames[pi].read_bytes(po, &mut raw);
                    sbatch[s_len] = sqe_decode_header(&raw);
                    s_len += 1;
                } else {
                    let ov = self.ring_u32(32, None);
                    self.ring_u32(32, Some(ov.wrapping_add(1)));
                }
                bi += 1;
            }
            self.ring_u32(0, Some(head));
            let ctx_owned;
            let ctx = match ctx_opt {
                Some(c) => c,
                None => match ProcCtx::capture() {
                    Ok(c) => { ctx_owned = c; &ctx_owned }
                    Err(_) => &self.owner_ctx,
                },
            };
            let cq_avail = if s_len > 0 {
                self.drain_sq_slice(ctx, &sbatch[..s_len], force_worker)
            } else {
                cq_avail_fast
            };
            return (cnt, cq_avail);
        }

        let mut batch: Vec<DecodedSqe> = Vec::with_capacity(cnt as usize);
        let mut bi: u32 = 0;
        while bi < cnt
            invariant
                0 <= bi <= cnt,
                batch@.len() <= bi,
                spec_is_pow2(sq_ent),
                1u32 <= sq_ent <= SQ_MAX_ENTRIES,
                spec_is_pow2(cq_ent),
                1u32 <= cq_ent <= CQ_MAX_ENTRIES,
                nf <= 1048576usize,
                sf <= 1048576usize,
                nf == self.rings_frames@.len(),
                sf == self.sqes_frames@.len(),
                CQES_OFFSET + (cq_ent as usize) * CQE_SIZE + (sq_ent as usize) * 4usize <= nf * PAGE_SIZE,
                (sq_ent as usize) * SQE_SIZE <= sf * PAGE_SIZE,
            decreases cnt - bi,
        {
            let (sqa_page, sqa_off) = sq_array_u32_loc(head, sq_ent, cq_ent, nf);
            let sqe_idx = self.rings_frames[sqa_page].load_u32_acquire(sqa_off);
            head = head.wrapping_add(1);
            if sqe_idx < sq_ent {
                let (pi, po) = sqe_frame_loc(sqe_idx, sq_ent, sf);
                let mut raw = [0u8; 64];
                self.sqes_frames[pi].read_bytes(po, &mut raw);
                batch.push(sqe_decode_header(&raw));
            } else {
                let ov = self.ring_u32(32, None);
                self.ring_u32(32, Some(ov.wrapping_add(1)));
            }
            bi += 1;
        }
        self.ring_u32(0, Some(head));
        if batch.len() > u32::MAX as usize {
            return (0, 0);
        }
        let ctx_owned;
        let ctx = match ctx_opt {
            Some(c) => c,
            None => match ProcCtx::capture() {
                Ok(c) => { ctx_owned = c; &ctx_owned }
                Err(_) => &self.owner_ctx,
            },
        };
        let cq_avail = self.drain_sq_slice(ctx, batch.as_slice(), force_worker);
        (cnt, cq_avail)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn drain_sq_slice(&self, ctx: &ProcCtx, batch: &[DecodedSqe], force_worker: bool) -> u32 {
        let mut last_cq_avail: u32 = 0;
        let blen = batch.len();
        if blen > u32::MAX as usize {
            return last_cq_avail;
        }
        let mut pending_cqes = [(0u64, 0i32, 0u32); 32];
        let mut pending_n: usize = 0;
        let mut i = 0usize;
        while i < blen
            invariant
                0 <= i <= blen,
                blen == batch@.len(),
                blen <= u32::MAX as usize,
                0 <= pending_n <= 32,
            decreases blen - i,
        {
            let start = i;
            let mut end = i;
            while end < blen - 1 && sqe_is_linked(batch[end].flags)
                invariant
                    start <= end < blen,
                    blen == batch@.len(),
                    blen <= u32::MAX as usize,
                decreases blen - 1 - end,
            {
                end += 1;
            }
            i = end + 1;
            let chain_len = end - start + 1;
            let drain = (batch[start].flags & IOSQE_IO_DRAIN) != 0;

            // Fast inline batching for standalone synchronous NOPs.
            if chain_len == 1 && !drain && !force_worker
                && (batch[start].flags & IOSQE_ASYNC) == 0
                && batch[start].opcode == IORING_OP_NOP
                && self.active_chains_n.load_relaxed() == 0
            {
                if (batch[start].flags & IOSQE_CQE_SKIP_SUCCESS) == 0 {
                    if pending_n == 32 {
                        last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                        pending_n = 0;
                    }
                    pending_cqes[pending_n] = (batch[start].user_data, 0, 0);
                    pending_n += 1;
                }
                continue;
            }

            // Standalone non-blocking TIMEOUT or unready POLL_ADD
            if chain_len == 1 && !drain && (batch[start].flags & IOSQE_ASYNC) == 0 {
                let sqe = batch[start];
                if sqe.opcode == IORING_OP_TIMEOUT {
                    if pending_n > 0 {
                        last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                        pending_n = 0;
                    }
                    if sqe.addr == 0 {
                        self.push_cqe(Some((sqe.user_data, -EINVAL, 0)));
                        continue;
                    }
                    let mut ts = [0u8; 16];
                    if mm_xfer(&ctx.mm, sqe.addr, Some(&mut ts), None).is_err() {
                        self.push_cqe(Some((sqe.user_data, -EFAULT, 0)));
                        continue;
                    }
                    let sec = read_i64_le(&ts, 0);
                    let nsec = read_i64_le(&ts, 8);
                    let val_ns = match timeout_timespec_to_ns(sec, nsec) {
                        Ok(ns) => ns,
                        Err(e) => {
                            let err_i = if e == i32::MIN { -EINVAL } else { -e };
                            self.push_cqe(Some((sqe.user_data, err_i, 0)));
                            continue;
                        }
                    };
                    let now = crate::time::now_ns();
                    let deadline_ns = if sqe.op_flags & IORING_TIMEOUT_ABS != 0 { val_ns } else { now.saturating_add(val_ns) };
                    let target_cq = if sqe.off > 0 {
                        Some(self.cq_lock.lock_irqsave().total_pushed.saturating_add(sqe.off))
                    } else {
                        None
                    };
                    if deadline_ns <= now {
                        self.push_cqe(Some((sqe.user_data, -ETIMEDOUT_VAL, 0)));
                        continue;
                    }
                    self.ensure_workers_and_evt(false, true);
                    let cancel_flag = Shared::new(AtomicBoolCell::new(false));
                    {
                        let mut ast = self.async_st.lock_irqsave();
                        ast.timeouts.push(TimeoutEntry {
                            user_data: sqe.user_data,
                            deadline_ns: AtomicU64Cell::new(deadline_ns),
                            target_cq_total: target_cq,
                            fired: AtomicBoolCell::new(false),
                            canceled: cancel_flag.clone(),
                        });
                        self.timeouts_n.store_relaxed(ast.timeouts.len());
                    }
                    let delay = deadline_ns.saturating_sub(now);
                    let w = self.me.clone();
                    let ud = sqe.user_data;
                    let cf = cancel_flag;
                    crate::time::start_timer(delay, crate::time::Action::call(move || {
                        io_uring_timeout_cb(cf, w, ud);
                    }));
                    let _ = self.evt_seq.fetch_add(1);
                    self.evt_wq.wake_all();
                    continue;
                } else if sqe.opcode == IORING_OP_POLL_ADD {
                    if pending_n > 0 {
                        last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                        pending_n = 0;
                    }
                    let fdi = if sqe.flags & IOSQE_FIXED_FILE != 0 {
                        match self.reg.lock_irqsave().files.get(sqe.fd as usize).copied() {
                            Some(x) if x >= 0 => x,
                            _ => { self.push_cqe(Some((sqe.user_data, -EBADF, 0))); continue; }
                        }
                    } else { sqe.fd };
                    let file = match ctx.files.get_fd(fdi) {
                        Ok(f) => f,
                        Err(_) => {
                            self.push_cqe(Some((sqe.user_data, -EBADF, 0)));
                            continue;
                        }
                    };
                    let want = (sqe.op_flags as u16) & 0x3fff;
                    let multi = (sqe.len & IORING_POLL_ADD_MULTI) != 0;
                    let rev = crate::syscall::poll_file_ex(&file, want, false);
                    if rev != 0 && !multi {
                        self.push_cqe(Some((sqe.user_data, rev as i32, 0)));
                        continue;
                    }
                    self.ensure_workers_and_evt(false, true);
                    {
                        let mut ast = self.async_st.lock_irqsave();
                        ast.polls.push(PollEntry {
                            user_data: sqe.user_data,
                            file,
                            want,
                            multishot: multi,
                            last_edge: 0,
                            canceled: Shared::new(AtomicBoolCell::new(false)),
                        });
                    }
                    let _ = self.evt_seq.fetch_add(1);
                    self.evt_wq.wake_all();
                    continue;
                }
            }

            let mut any_async = false;
            if end < batch.len() && start <= end {
                let mut ai: usize = start;
                while ai <= end
                    invariant
                        start <= ai <= end + 1,
                        end < batch@.len(),
                    decreases (end as int) + 1 - (ai as int),
                {
                    if (batch[ai].flags & IOSQE_ASYNC) != 0 {
                        any_async = true;
                        break;
                    }
                    if ai == end { break; }
                    ai += 1;
                }
            }
            let mut need_worker = force_worker || drain || any_async;
            if !need_worker && chain_len == 1 && start < batch.len() {
                let s = batch[start];
                if matches!(s.opcode, IORING_OP_READ | IORING_OP_RECV | IORING_OP_ACCEPT) {
                    let fdi = if s.flags & IOSQE_FIXED_FILE != 0 {
                        match self.reg.lock_irqsave().files.get(s.fd as usize).copied() {
                            Some(x) => x,
                            None => -1,
                        }
                    } else { s.fd };
                    if let Ok(f) = ctx.files.get_fd(fdi) {
                        if !f.nonblock() && (s.op_flags & 8 == 0)
                            && matches!(&f.kind, Kind::PipeRead(_) | Kind::PipeRW(_) | Kind::Socket(_))
                            && crate::syscall::poll_file_ex(&f, POLLIN, false) == 0
                        {
                            need_worker = true;
                        }
                    }
                }
            }

            if !need_worker {
                if self.active_chains_n.load_relaxed() > 0 {
                    if pending_n > 0 {
                        last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                        pending_n = 0;
                    }
                    loop {
                        let busy = self.async_st.lock_irqsave().active_chains > 0;
                        if !busy || self.closing.load() { break; }
                        let dseq = self.drain_seq.load();
                        self.drain_wq.wait_until(|| self.closing.load() || self.drain_seq.load() != dseq);
                    }
                }
                let mut broken = false;
                if end < batch.len() && start <= end {
                    let mut si: usize = start;
                    while si <= end
                        invariant
                            start <= si <= end + 1,
                            end < batch@.len(),
                            0 <= pending_n <= 32,
                        decreases (end as int) + 1 - (si as int),
                    {
                        let sqe = &batch[si];
                        let hardlink = (sqe.flags & IOSQE_IO_HARDLINK) != 0;
                        if broken {
                            if pending_n == 32 {
                                last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                                pending_n = 0;
                            }
                            pending_cqes[pending_n] = (sqe.user_data, -ECANCELED_VAL, 0);
                            pending_n += 1;
                        } else {
                            let r = if crate::process::current_thread().is_none() {
                                let ktid = crate::sched::current().id;
                                {
                                    let _prev = crate::process::KTHREAD_PROC.lock_irqsave().insert(ktid, ctx.proc_.clone());
                                }
                                let res = self.exec_sqe_mm(ctx, sqe, None, None);
                                let _prev = { crate::process::KTHREAD_PROC.lock_irqsave().remove(&ktid) };
                                res
                            } else {
                                self.exec_sqe_mm(ctx, sqe, None, None)
                            };
                            if link_should_cancel(hardlink, r < 0) && sqe_is_linked(sqe.flags) {
                                broken = true;
                            }
                            if !(r >= 0 && (sqe.flags & IOSQE_CQE_SKIP_SUCCESS != 0)) {
                                if pending_n == 32 {
                                    last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                                    pending_n = 0;
                                }
                                pending_cqes[pending_n] = (sqe.user_data, r, 0);
                                pending_n += 1;
                            }
                        }
                        if si == end { break; }
                        si += 1;
                    }
                }
            } else if end < batch.len() && start <= end {
                if pending_n > 0 {
                    last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
                    pending_n = 0;
                }
                self.ensure_workers_and_evt(true, false);
                let mut steps = Vec::with_capacity(chain_len);
                let mut si: usize = start;
                while si <= end
                    invariant
                        start <= si <= end + 1,
                        end < batch@.len(),
                    decreases (end as int) + 1 - (si as int),
                {
                    let sqe = batch[si];
                    let fixed_fd = if sqe.flags & IOSQE_FIXED_FILE != 0 {
                        let fv = match self.reg.lock_irqsave().files.get(sqe.fd as usize).copied() {
                            Some(x) if x >= 0 => x,
                            _ => -1,
                        };
                        Some(fv)
                    } else {
                        None
                    };
                    steps.push(WorkStep { sqe, fixed_fd, canceled: Shared::new(AtomicBoolCell::new(false)) });
                    if si == end { break; }
                    si += 1;
                }
                let () = {
                    let mut ast = self.async_st.lock_irqsave();
                    ast.active_chains = ast.active_chains.saturating_add(1);
                    self.active_chains_n.store_relaxed(ast.active_chains);
                    ast.work_queue.push_back(WorkChain { ctx: ctx.clone_ctx(), drain, steps });
                };
                let _ = self.work_seq.fetch_add(1);
                self.work_wq.wake_all();
            }
        }
        if pending_n > 0 {
            last_cq_avail = self.push_cqes_batch(&pending_cqes[..pending_n]);
        }
        last_cq_avail
    }
}

fn io_uring_timeout_cb(cf: Shared<AtomicBoolCell>, w: WeakShared<IoUringCore>, ud: u64) {
    if cf.load() { return; }
    if let Some(ring) = w.upgrade() {
        {
            let ast_g = ring.async_st.lock_irqsave();
            let ast = &*ast_g;
            let tlen = ast.timeouts.len();
            let mut ti: usize = 0;
            while ti < tlen
                invariant
                    0 <= ti <= tlen,
                    tlen == ast.timeouts@.len(),
                decreases tlen - ti,
            {
                if ast.timeouts[ti].user_data == ud {
                    ast.timeouts[ti].fired.store(true);
                }
                ti += 1;
            }
        }
        let _ = ring.evt_seq.fetch_add(1);
        ring.evt_wq.wake_all();
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn io_uring_worker_loop(weak: WeakShared<IoUringCore>) {
    loop {
        let ring = match weak.upgrade() {
            Some(r) => r,
            None => break,
        };
        if ring.closing.load() { break; }
        let chain_opt = {
            let mut ast = ring.async_st.lock_irqsave();
            let can_pop = match vfs::vops::vecdeque_front(&ast.work_queue) {
                Some(ch) => !(ch.drain && ast.active_chains > ast.work_queue.len()),
                None => false,
            };
            if can_pop {
                ast.work_queue.pop_front()
            } else {
                None
            }
        };
        let mut chain = match chain_opt {
            Some(c) => c,
            None => {
                let seq = ring.work_seq.load();
                let dseq = ring.drain_seq.load();
                ring.work_wq.wait_until(|| {
                    ring.closing.load()
                        || ring.work_seq.load() != seq
                        || ring.drain_seq.load() != dseq
                });
                continue;
            }
        };
        if chain.drain {
            loop {
                let waiting = {
                    let ast = ring.async_st.lock_irqsave();
                    ast.active_chains > ast.work_queue.len().saturating_add(1)
                };
                if !waiting || ring.closing.load() { break; }
                let dseq = ring.drain_seq.load();
                ring.drain_wq.wait_until(|| ring.closing.load() || ring.drain_seq.load() != dseq);
            }
        }
        let mut broken = false;
        while !chain.steps.is_empty()
            decreases chain.steps.len(),
        {
            let step = chain.steps.remove(0);
            let ud = step.sqe.user_data;
            let sflags = step.sqe.flags;
            let hardlink = sflags & IOSQE_IO_HARDLINK != 0;
            if broken || step.canceled.load() {
                ring.push_cqe(Some((ud, -ECANCELED_VAL, 0)));
                continue;
            }
            {
                let mut ast = ring.async_st.lock_irqsave();
                ast.in_flight_cancels.push((ud, step.canceled.clone()));
            }
            let ktid = crate::sched::current().id;
            {
                let _prev = crate::process::KTHREAD_PROC.lock_irqsave().insert(ktid, chain.ctx.proc_.clone());
            }
            let r = ring.exec_sqe_mm(&chain.ctx, &step.sqe, step.fixed_fd, Some(&step.canceled));
            let _prev = { crate::process::KTHREAD_PROC.lock_irqsave().remove(&ktid) };
            {
                let mut ast = ring.async_st.lock_irqsave();
                let canc = &mut ast.in_flight_cancels;
                let mut ci: usize = 0;
                while ci < canc.len()
                    decreases canc.len() - ci,
                {
                    if canc[ci].0 == ud {
                        let _ = canc.remove(ci);
                    } else {
                        ci += 1;
                    }
                }
            }
            if link_should_cancel(hardlink, r < 0) && sqe_is_linked(sflags) {
                broken = true;
            }
            if !(r >= 0 && (sflags & IOSQE_CQE_SKIP_SUCCESS != 0)) {
                ring.push_cqe(Some((ud, r, 0)));
            }
        }
        let () = {
            let mut ast = ring.async_st.lock_irqsave();
            ast.active_chains = ast.active_chains.saturating_sub(1);
            ring.active_chains_n.store_relaxed(ast.active_chains);
            let _ = ring.drain_seq.fetch_add(1);
        };
        ring.drain_wq.wake_all();
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn io_uring_evt_loop(weak: WeakShared<IoUringCore>) {
    loop {
        let ring = match weak.upgrade() {
            Some(r) => r,
            None => break,
        };
        if ring.closing.load() { break; }
        let mut poll_ready: Vec<(u64, i32, u32)> = Vec::new();
        let mut tm_ready: Vec<(u64, i32)> = Vec::new();
        let mut sub_files: Vec<Shared<File>> = Vec::new();
        let mut has_non_hub = false;

        let mut polls_snap: Vec<(u64, Shared<File>, u16, bool, u64, Shared<AtomicBoolCell>)> = Vec::new();
        {
            let ast_g = ring.async_st.lock_irqsave();
            let ast = &*ast_g;
            let plen = ast.polls.len();
            let mut pi: usize = 0;
            while pi < plen
                invariant
                    0 <= pi <= plen,
                    plen == ast.polls@.len(),
                decreases plen - pi,
            {
                let p = &ast.polls[pi];
                polls_snap.push((p.user_data, p.file.clone(), p.want, p.multishot, p.last_edge, p.canceled.clone()));
                pi += 1;
            }
        }
        let mut remove_polls = Vec::new();
        while !polls_snap.is_empty()
            decreases polls_snap.len(),
        {
            let (ud, f, want, multi, last_edge, cf) = polls_snap.remove(0);
            if cf.load() {
                remove_polls.push(ud);
                continue;
            }
            let rev = crate::syscall::poll_file_ex(&f, want, false);
            let cur_gen = if epoll_watch_hub(&f).is_some() { 1 } else { 0 };
            if cur_gen == 0 { has_non_hub = true; }
            let _ = last_edge;
            if rev != 0 {
                poll_ready.push((ud, rev as i32, if multi { IORING_CQE_F_MORE } else { 0 }));
                if !multi {
                    remove_polls.push(ud);
                }
            } else {
                sub_files.push(f);
            }
        }

        let () = {
            let mut ast = ring.async_st.lock_irqsave();
            let rlen = remove_polls.len();
            let mut ri: usize = 0;
            while ri < rlen
                invariant
                    0 <= ri <= rlen,
                    rlen == remove_polls@.len(),
                decreases rlen - ri,
            {
                let ud = remove_polls[ri];
                let polls = &mut ast.polls;
                let mut pi: usize = 0;
                while pi < polls.len()
                    invariant
                        0 <= pi <= polls@.len(),
                    decreases polls.len() - pi,
                {
                    if polls[pi].user_data == ud {
                        let _ = polls.remove(pi);
                    } else {
                        pi += 1;
                    }
                }
                ri += 1;
            }
            let now = crate::time::now_ns();
            let total_cq = ring.cq_lock.lock_irqsave().total_pushed;
            let mut old_to = vfs::vops::mem_replace(&mut ast.timeouts, Vec::new());
            let mut keep = Vec::new();
            while !old_to.is_empty()
                decreases old_to.len(),
            {
                let t = old_to.remove(0);
                if t.canceled.load() {
                    continue;
                }
                let hit_cq = match t.target_cq_total {
                    Some(tgt) => total_cq >= tgt,
                    None => false,
                };
                if t.fired.load() || hit_cq || now >= t.deadline_ns.load() {
                    tm_ready.push((t.user_data, if hit_cq { 0 } else { -ETIMEDOUT_VAL }));
                } else {
                    t.fired.store(false);
                    keep.push(t);
                }
            }
            ast.timeouts = keep;
            ring.timeouts_n.store_relaxed(ast.timeouts.len());
        };

        let prlen = poll_ready.len();
        let mut pri: usize = 0;
        while pri < prlen
            invariant
                0 <= pri <= prlen,
                prlen == poll_ready@.len(),
            decreases prlen - pri,
        {
            let (ud, r, f) = poll_ready[pri];
            ring.push_cqe(Some((ud, r, f)));
            pri += 1;
        }
        let trlen = tm_ready.len();
        let mut tri: usize = 0;
        while tri < trlen
            invariant
                0 <= tri <= trlen,
                trlen == tm_ready@.len(),
            decreases trlen - tri,
        {
            let (ud, r) = tm_ready[tri];
            ring.push_cqe(Some((ud, r, 0)));
            tri += 1;
        }

        let has_work = {
            let ast = ring.async_st.lock_irqsave();
            !ast.polls.is_empty() || !ast.timeouts.is_empty()
        };
        if has_non_hub {
            global_poll_hub().set_sub(&ring.evt_wq, true);
        }
        let sflen = sub_files.len();
        let mut sfi: usize = 0;
        while sfi < sflen
            invariant
                0 <= sfi <= sflen,
                sflen == sub_files@.len(),
            decreases sflen - sfi,
        {
            if let Some(h) = epoll_watch_hub(&sub_files[sfi]) {
                h.set_sub(&ring.evt_wq, true);
            }
            sfi += 1;
        }
        let eseq = ring.evt_seq.load();
        let gseq = if has_non_hub { global_poll_hub().seq.load() } else { 0 };
        let step = if !has_work {
            None
        } else if has_non_hub {
            Some(crate::time::now_ns().saturating_add(2_000_000))
        } else {
            None
        };
        if !ring.closing.load() {
            ring.evt_wq.wait_until_deadline(
                || {
                    ring.closing.load()
                        || ring.evt_seq.load() != eseq
                        || (has_non_hub && global_poll_hub().seq.load() != gseq)
                },
                step,
                false,
            );
        }
        if has_non_hub {
            global_poll_hub().set_sub(&ring.evt_wq, false);
        }
        let mut sfi2: usize = 0;
        while sfi2 < sflen
            invariant
                0 <= sfi2 <= sflen,
                sflen == sub_files@.len(),
            decreases sflen - sfi2,
        {
            if let Some(h) = epoll_watch_hub(&sub_files[sfi2]) {
                h.set_sub(&ring.evt_wq, false);
            }
            sfi2 += 1;
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn io_uring_sqpoll_loop(weak: WeakShared<IoUringCore>, idle_ns: u64) {
    let mut last_active = crate::time::now_ns();
    loop {
        let r = match weak.upgrade() {
            Some(ring) => ring,
            None => break,
        };
        if r.closing.load() { break; }
        r.push_cqe(None);
        let (drained, _) = r.drain_sq(Some(&r.owner_ctx), u32::MAX, true);
        if drained > 0 {
            last_active = crate::time::now_ns();
            let cur_sqf = r.ring_u32(36, None);
            let has_ov = r.cq_lock.lock_irqsave().overflow.len() != 0;
            let nxt = sq_flags_update(cur_sqf, false, true, has_ov);
            if nxt != cur_sqf { r.ring_u32(36, Some(nxt)); }
            crate::sched::schedule();
            continue;
        }
        let now = crate::time::now_ns();
        if now.saturating_sub(last_active) >= idle_ns {
            let cur_sqf = r.ring_u32(36, None);
            let has_ov = !vfs::vops::vecdeque_is_empty(&r.cq_lock.lock_irqsave().overflow);
            r.ring_u32(36, Some(sq_flags_update(cur_sqf, true, false, has_ov)));
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if r.ring_u32(4, None) != r.ring_u32(0, None) {
                let cur_sqf2 = r.ring_u32(36, None);
                r.ring_u32(36, Some(sq_flags_update(cur_sqf2, false, true, has_ov)));
                continue;
            }
            let wseq = r.sq_wakeup_seq.load();
            r.sqpoll_wq.wait_until(|| {
                r.closing.load()
                    || r.sq_wakeup_seq.load() != wseq
                    || r.ring_u32(4, None) != r.ring_u32(0, None)
            });
            let cur_sqf3 = r.ring_u32(36, None);
            let has_ov3 = !vfs::vops::vecdeque_is_empty(&r.cq_lock.lock_irqsave().overflow);
            r.ring_u32(36, Some(sq_flags_update(cur_sqf3, false, true, has_ov3)));
            last_active = crate::time::now_ns();
        } else {
            let wseq = r.sq_wakeup_seq.load();
            r.sqpoll_wq.wait_until_deadline(
                || {
                    r.closing.load()
                        || r.sq_wakeup_seq.load() != wseq
                        || r.ring_u32(4, None) != r.ring_u32(0, None)
                },
                Some(now.saturating_add(1_000_000)),
                false,
            );
        }
    }
}

pub fn mmap_ring(ring: &IoUring, off: u64, len: u64) -> Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize), i32> {
    let rp = ring.core.rings_frames.len();
    let sp = ring.core.sqes_frames.len();
    if rp > 1048576 || sp > 1048576 {
        return Err(EINVAL);
    }
    let region = validate_mmap_region(off, len, rp, sp)?;
    let frames = if region == 0 { &ring.core.rings_frames } else { &ring.core.sqes_frames };
    Ok(("[io_uring]", frames.clone(), 0))
}

pub fn sys_io_uring_setup(entries: u32, params_ptr: u64) -> Result<i64, i32> {
    let ctx = ProcCtx::capture()?;
    let mut params = [0u8; 120];
    if copy_from_user(&mut params, params_ptr).is_err() {
        return Err(EFAULT);
    }
    let flags = read_u32_le(&params, 8);
    if !validate_setup_flags(flags) {
        return Err(EINVAL);
    }
    let clamp = flags & IORING_SETUP_CLAMP != 0;
    proof {
        lemma_ring_max_constants();
    }
    let sq_entries = round_pow2_clamped(entries, SQ_MAX_ENTRIES, clamp)?;
    let req_cq = read_u32_le(&params, 4);
    let cq_entries = compute_cq_entries(sq_entries, (flags & IORING_SETUP_CQSIZE) != 0, req_cq, clamp)?;
    let sq_idle_ms = {
        let v = read_u32_le(&params, 16);
        if v == 0 { 1000 } else { v }
    };

    let (sq_array_off, rings_pages, sqes_pages) = compute_ring_layout(sq_entries, cq_entries);

    let mut rings_frames = Vec::with_capacity(rings_pages);
    let mut ri: usize = 0;
    while ri < rings_pages
        decreases rings_pages - ri,
    {
        let fr = match Frame::new_zeroed() {
            Some(f) => f,
            None => return Err(ENOMEM),
        };
        rings_frames.push(Shared::new(fr));
        ri += 1;
    }
    let mut sqes_frames = Vec::with_capacity(sqes_pages);
    let mut si: usize = 0;
    while si < sqes_pages
        decreases sqes_pages - si,
    {
        let fr = match Frame::new_zeroed() {
            Some(f) => f,
            None => return Err(ENOMEM),
        };
        sqes_frames.push(Shared::new(fr));
        si += 1;
    }

    let sqpoll_enabled = flags & IORING_SETUP_SQPOLL != 0;
    let (core_slot, me) = Shared::<IoUringCore>::new_slot();
    let core = core_slot.finish(IoUringCore {
        sq_entries,
        cq_entries,
        rings_frames: Arc::new(rings_frames),
        sqes_frames: Arc::new(sqes_frames),
        reg: SpinLock::new(&URING_REG_CLASS, RegState::new()),
        submit_lock: Mutex::new(&URING_SUB_CLASS, ()),
        cq_lock: SpinLock::new(&URING_CQ_CLASS, CqOverflowState::new()),
        async_st: SpinLock::new(&URING_ASYNC_CLASS, AsyncState::new()),
        cq_wq: WaitQueue::with_class(&URING_CQ_WQ_CLASS),
        work_wq: WaitQueue::with_class(&URING_WORK_WQ_CLASS),
        evt_wq: Shared::new(WaitQueue::with_class(&URING_EVT_WQ_CLASS)),
        sqpoll_wq: WaitQueue::with_class(&URING_SQPOLL_WQ_CLASS),
        drain_wq: WaitQueue::with_class(&URING_DRAIN_WQ_CLASS),
        cq_seq: AtomicU64Cell::new(0),
        work_seq: AtomicU64Cell::new(0),
        evt_seq: AtomicU64Cell::new(0),
        sq_wakeup_seq: AtomicU64Cell::new(0),
        drain_seq: AtomicU64Cell::new(0),
        active_chains_n: AtomicUsizeCell::new(0),
        timeouts_n: AtomicUsizeCell::new(0),
        has_eventfd: AtomicBoolCell::new(false),
        has_cq_overflow: AtomicBoolCell::new(false),
        closing: AtomicBoolCell::new(false),
        sqpoll_enabled,
        edge_gen: AtomicU64Cell::new(0),
        hub: PollHub::new(),
        owner_ctx: ctx,
        me,
    });
    let ring = IoUring { core };
    ring.core.ring_u32(16, Some(sq_entries - 1));
    ring.core.ring_u32(20, Some(cq_entries - 1));
    ring.core.ring_u32(24, Some(sq_entries));
    ring.core.ring_u32(28, Some(cq_entries));

    if sqpoll_enabled {
        let weak = ring.core.me.clone();
        let idle_ns = (sq_idle_ms as u64).saturating_mul(1_000_000);
        crate::sched::spawn("io_uring-sqpoll", 0, move || io_uring_sqpoll_loop(weak, idle_ns));
    }

    put_u32_le(&mut params, 0, sq_entries);
    put_u32_le(&mut params, 4, cq_entries);
    put_u32_le(
        &mut params,
        20,
        IORING_FEAT_SINGLE_MMAP | IORING_FEAT_NODROP | IORING_FEAT_SUBMIT_STABLE | IORING_FEAT_RW_CUR_POS | IORING_FEAT_EXT_ARG,
    );
    // sq_off
    put_u32_le(&mut params, 40, 0);                 // head
    put_u32_le(&mut params, 44, 4);                 // tail
    put_u32_le(&mut params, 48, 16);                // ring_mask
    put_u32_le(&mut params, 52, 24);                // ring_entries
    put_u32_le(&mut params, 56, 36);                // flags
    put_u32_le(&mut params, 60, 32);                // dropped
    put_u32_le(&mut params, 64, sq_array_off as u32); // array
    // cq_off
    put_u32_le(&mut params, 80, 8);                 // head
    put_u32_le(&mut params, 84, 12);                // tail
    put_u32_le(&mut params, 88, 20);                // ring_mask
    put_u32_le(&mut params, 92, 28);                // ring_entries
    put_u32_le(&mut params, 96, 44);                // overflow
    put_u32_le(&mut params, 100, CQES_OFFSET as u32); // cqes
    put_u32_le(&mut params, 104, 40);               // flags

    if copy_to_user(params_ptr, &params).is_err() {
        return Err(EFAULT);
    }
    install_anon(AnonHandle::IoUring(Arc::new(ring)), process::O_CLOEXEC)
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_io_uring_enter(
    fd: i32,
    to_submit: u32,
    min_complete: u32,
    flags: u32,
    sig: u64,
    sigsz: usize,
) -> Result<i64, i32> {
    if !validate_enter_flags(flags) {
        return Err(EINVAL);
    }
    let f = crate::syscall::file(fd)?;
    let a = match &f.kind {
        process::Kind::Anon(a) => a,
        _ => return Err(EBADF),
    };
    let ring = match a.as_io_uring() {
        Some(r) => &r.core,
        None => return Err(EBADF),
    };

    let ext_timeout_ns = if flags & IORING_ENTER_EXT_ARG != 0 {
        if sigsz != 24 || sig == 0 { return Err(EINVAL); }
        let mut arg_b = [0u8; 24];
        if copy_from_user(&mut arg_b, sig).is_err() {
            return Err(EFAULT);
        }
        let ts_ptr = read_u64_le(&arg_b, 16);
        if ts_ptr != 0 {
            let mut ts = [0u8; 16];
            if copy_from_user(&mut ts, ts_ptr).is_err() {
                return Err(EFAULT);
            }
            let sec = read_i64_le(&ts, 0);
            let nsec = read_i64_le(&ts, 8);
            Some(timeout_timespec_to_ns(sec, nsec)?)
        } else {
            None
        }
    } else {
        None
    };

    if flags & IORING_ENTER_SQ_WAKEUP != 0 && ring.sqpoll_enabled {
        let _ = ring.sq_wakeup_seq.fetch_add(1);
        let cur_sqf = ring.ring_u32(36, None);
        let has_ov = ring.cq_lock.lock_irqsave().overflow.len() != 0;
        ring.ring_u32(36, Some(sq_flags_update(cur_sqf, false, true, has_ov)));
        ring.sqpoll_wq.wake_all();
    }

    let (submitted, cq_avail_fast) = if ring.sqpoll_enabled {
        (to_submit.min(ring.ring_u32(4, None).wrapping_sub(ring.ring_u32(0, None))), 0u32)
    } else if to_submit > 0 {
        ring.drain_sq(None, to_submit, false)
    } else {
        (0u32, 0u32)
    };

    if flags & IORING_ENTER_GETEVENTS != 0 && min_complete > 0 {
        let target = min_complete.min(ring.cq_entries);
        if cq_avail_fast >= target && !ring.has_cq_overflow.load_relaxed() {
            return Ok(submitted as i64);
        }
        let deadline = match ext_timeout_ns {
            Some(ns) => Some(crate::time::now_ns().saturating_add(ns)),
            None => None,
        };
        loop {
            if ring.has_cq_overflow.load_relaxed() {
                ring.push_cqe(None);
            }
            let avail = ring.ring_u32(12, None).wrapping_sub(ring.ring_u32(8, None));
            if avail >= target {
                break;
            }
            let expired = match deadline {
                Some(d) => crate::time::now_ns() >= d,
                None => false,
            };
            if expired {
                break;
            }
            if crate::signal::pending_for_current() {
                break;
            }
            let seq = ring.cq_seq.load();
            ring.cq_wq.wait_until_deadline(
                || ring.closing.load() || ring.cq_seq.load() != seq,
                deadline,
                true,
            );
        }
    } else if ring.has_cq_overflow.load_relaxed() {
        ring.push_cqe(None);
    }
    Ok(submitted as i64)
}

pub fn sys_io_uring_register(fd: i32, opcode: u32, arg: u64, nr_args: u32) -> Result<i64, i32> {
    let f = crate::syscall::file(fd)?;
    let a = match &f.kind {
        process::Kind::Anon(a) => a,
        _ => return Err(EBADF),
    };
    let ring = match a.as_io_uring() {
        Some(r) => &r.core,
        None => return Err(EBADF),
    };

    match opcode {
        IORING_REGISTER_BUFFERS => {
            if nr_args == 0 || nr_args > 1024 {
                return Err(EINVAL);
            }
            let mut bufs = Vec::with_capacity(nr_args as usize);
            let mut pair = [0u8; 16];
            let nr = nr_args as u64;
            let mut i: u64 = 0;
            while i < nr
                decreases nr - i,
            {
                let ua = match arg.checked_add(16u64.saturating_mul(i)) {
                    Some(v) => v,
                    None => return Err(EFAULT),
                };
                if copy_from_user(&mut pair, ua).is_err() {
                    return Err(EFAULT);
                }
                let base = read_u64_le(&pair, 0);
                let len = read_u64_le(&pair, 8);
                if !validate_reg_buf_range(base, len) || !crate::uaccess::access_ok(base, len as usize) {
                    return Err(EFAULT);
                }
                bufs.push(RegBufSlot::Uaddr { base, len: len as usize });
                i += 1;
            }
            ring.reg.lock_irqsave().buffers = bufs;
            Ok(0)
        }
        IORING_REGISTER_BUFFERS2 => {
            if (nr_args as usize) < IO_URING_RSRC_REGISTER_SIZE {
                return Err(EINVAL);
            }
            let mut hdr = [0u8; IO_URING_RSRC_REGISTER_SIZE];
            if copy_from_user(&mut hdr, arg).is_err() {
                return Err(EFAULT);
            }
            let nr = read_u32_le(&hdr, 0);
            let flags = read_u32_le(&hdr, 4);
            let resv2 = read_u64_le(&hdr, 8);
            let data = read_u64_le(&hdr, 16);
            if resv2 != 0 || nr == 0 || nr > 1024 {
                return Err(EINVAL);
            }
            if (flags & !(IORING_RSRC_REGISTER_SPARSE | IORING_RSRC_UPDATE_EXTENDED)) != 0 {
                return Err(EINVAL);
            }
            let sparse = (flags & IORING_RSRC_REGISTER_SPARSE) != 0;
            let extended = (flags & IORING_RSRC_UPDATE_EXTENDED) != 0;
            if sparse && data != 0 {
                return Err(EINVAL);
            }
            let mut bufs = Vec::with_capacity(nr as usize);
            let stride: u64 = if extended { IO_URING_REGBUF_DESC_SIZE as u64 } else { 16u64 };
            let nr64 = nr as u64;
            let mut i: u64 = 0;
            while i < nr64
                decreases nr64 - i,
            {
                if sparse {
                    bufs.push(RegBufSlot::Empty);
                } else {
                    let Some(ua) = data.checked_add(stride.saturating_mul(i)) else {
                        return Err(EFAULT);
                    };
                    let slot = if extended {
                        load_regbuf_slot_extended(ua)?
                    } else {
                        load_regbuf_slot_iovec(ua)?
                    };
                    bufs.push(slot);
                }
                i += 1;
            }
            ring.reg.lock_irqsave().buffers = bufs;
            Ok(0)
        }
        IORING_REGISTER_BUFFERS_UPDATE => {
            if (nr_args as usize) < IO_URING_RSRC_UPDATE2_SIZE {
                return Err(EINVAL);
            }
            let mut hdr = [0u8; IO_URING_RSRC_UPDATE2_SIZE];
            if copy_from_user(&mut hdr, arg).is_err() {
                return Err(EFAULT);
            }
            let offset = read_u32_le(&hdr, 0) as usize;
            let flags = read_u32_le(&hdr, 4);
            let data = read_u64_le(&hdr, 8);
            let nr = read_u32_le(&hdr, 24);
            let resv2 = read_u32_le(&hdr, 28);
            if resv2 != 0 || (flags & !IORING_RSRC_UPDATE_EXTENDED) != 0 || nr > 1024 {
                return Err(EINVAL);
            }
            if nr == 0 {
                return Ok(0);
            }
            let cur_len = ring.reg.lock_irqsave().buffers.len();
            if cur_len == 0 {
                return Err(ENXIO);
            }
            if offset > cur_len || (nr as usize) > cur_len - offset {
                return Err(EINVAL);
            }
            let extended = (flags & IORING_RSRC_UPDATE_EXTENDED) != 0;
            let stride: u64 = if extended { IO_URING_REGBUF_DESC_SIZE as u64 } else { 16u64 };
            let mut updates: Vec<RegBufSlot> = Vec::with_capacity(nr as usize);
            let nr64 = nr as u64;
            let mut i: u64 = 0;
            while i < nr64
                decreases nr64 - i,
            {
                let Some(ua) = data.checked_add(stride.saturating_mul(i)) else {
                    return Err(EFAULT);
                };
                let slot = if extended {
                    load_regbuf_slot_extended(ua)?
                } else {
                    load_regbuf_slot_iovec(ua)?
                };
                updates.push(slot);
                i += 1;
            }
            let mut rg = ring.reg.lock_irqsave();
            let bufs = &mut rg.buffers;
            let mut ui: usize = 0;
            while ui < updates.len()
                invariant 0 <= ui <= updates@.len(),
                decreases updates@.len() - ui,
            {
                if let Some(idx) = offset.checked_add(ui) {
                    if idx < bufs.len() {
                        vfs::vops::vec_set(bufs, idx, updates[ui].clone());
                    }
                }
                ui += 1;
            }
            vfs::vops::drop_val(rg);
            Ok(nr as i64)
        }
        IORING_UNREGISTER_BUFFERS => {
            ring.reg.lock_irqsave().buffers.clear();
            Ok(0)
        }
        IORING_REGISTER_FILES => {
            if nr_args > 4096 {
                return Err(EINVAL);
            }
            let mut raw = vfs::vops::vec_zeroed(nr_args as usize * 4);
            if copy_from_user(&mut raw, arg).is_err() {
                return Err(EFAULT);
            }
            let nr = nr_args as usize;
            let mut fds = Vec::with_capacity(nr);
            let mut i: usize = 0;
            while i < nr
                invariant
                    0 <= i <= nr,
                    nr <= 4096,
                    raw@.len() == nr * 4,
                decreases nr - i,
            {
                fds.push(read_i32_le(&raw, i * 4));
                i += 1;
            }
            ring.reg.lock_irqsave().files = fds;
            Ok(0)
        }
        IORING_UNREGISTER_FILES => {
            ring.reg.lock_irqsave().files.clear();
            Ok(0)
        }
        IORING_REGISTER_EVENTFD => {
            let mut eb = [0u8; 4];
            if copy_from_user(&mut eb, arg).is_err() {
                return Err(EFAULT);
            }
            ring.reg.lock_irqsave().eventfd = Some(vfs::vops::i32_from_le(eb));
            ring.has_eventfd.store_relaxed(true);
            Ok(0)
        }
        IORING_UNREGISTER_EVENTFD => {
            ring.reg.lock_irqsave().eventfd = None;
            ring.has_eventfd.store_relaxed(false);
            Ok(0)
        }
        IORING_REGISTER_PROBE => {
            let buf = encode_probe_response(nr_args);
            if copy_to_user(arg, &buf).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

} // verus!
