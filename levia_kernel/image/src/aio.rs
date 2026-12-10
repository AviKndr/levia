// SPDX-License-Identifier: Apache-2.0
//! Linux asynchronous I/O (fs/aio.c): io_setup, io_destroy, io_submit, io_cancel,
//! io_getevents, io_pgetevents, with async worker execution via pinned `MmRef`.
extern crate alloc;
use crate::anon::epoll_watch_hub;
use crate::io_uring::{mm_xfer, ProcCtx};
use crate::process::{self, File, Kind, O_APPEND, O_DIRECT};
use crate::sched::WaitQueue;
use crate::uaccess::{access_ok, read_val, write_val};
use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;


pub use image_io::aio::*;

verus! {

pub exec static AIO_MAX_NR: AtomicU32Cell = AtomicU32Cell::new(65536);
pub exec static AIO_NR: AtomicU32Cell = AtomicU32Cell::new(0);
exec static AIO_CTX_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);

exec static AIO_CLASS: LockClass = LockClass::new("aio_ctx");
exec static AIO_WQ_CLASS: LockClass = LockClass::new("aio_wq");
exec static AIO_WORK_WQ_CLASS: LockClass = LockClass::new("aio_work_wq");
exec static AIO_POLL_WQ_CLASS: LockClass = LockClass::new("aio_poll_wq");


struct AioWorkItem {
    ptr: u64,
    cb: Iocb,
    file: Shared<File>,
    resfd: Option<Shared<File>>,
    vecs: Option<Vec<(u64, usize)>>,
    proc_ctx: ProcCtx,
}

struct AioPollActive {
    ptr: u64,
    cb: Iocb,
    resfd: Option<Shared<File>>,
    canceled: Shared<AtomicBoolCell>,
    wq: Shared<WaitQueue>,
}

struct AioQueueState {
    pending: VecDeque<AioWorkItem>,
    active_polls: Vec<AioPollActive>,
    events: VecDeque<IoEvent>,
    in_flight: usize,
    workers_started: bool,
}

impl AioQueueState {
    fn empty() -> Self {
        AioQueueState {
            pending: VecDeque::new(),
            active_polls: Vec::new(),
            events: VecDeque::new(),
            in_flight: 0,
            workers_started: false,
        }
    }
}

struct AioInner {
    max_events: u32,
    state: SpinLock<AioQueueState>,
    wq: WaitQueue,
    work_wq: WaitQueue,
    closing: AtomicBoolCell,
}

pub struct AioCtx {
    inner: Arc<AioInner>,
}

impl AioCtx {
    fn drop_inner(&mut self) {
        self.inner.closing.store(true);
        let mut poll_wqs: Vec<Shared<WaitQueue>> = Vec::new();
        {
            let q = self.inner.state.lock_irqsave();
            let active = &q.active_polls;
            let n = active.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == active@.len(),
                decreases n - i,
            {
                active[i].canceled.store(true);
                poll_wqs.push(active[i].wq.clone());
                i += 1;
            }
        }
        let pn = poll_wqs.len();
        let mut pi: usize = 0;
        while pi < pn
            invariant
                0 <= pi <= pn,
                pn == poll_wqs@.len(),
            decreases pn - pi,
        {
            poll_wqs[pi].wake_all();
            pi += 1;
        }
        self.inner.work_wq.wake_all();
        self.inner.wq.wake_all();
        let _ = AIO_NR.fetch_sub(self.inner.max_events);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for AioCtx {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

fn current_aio_ctx(ctx_id: u64) -> Result<Arc<AioCtx>, i32> {
    let p = match process::current_process() {
        Some(proc_arc) => proc_arc,
        None => return Err(EINVAL),
    };
    let a = p.aio.lock_irqsave();
    match a.get(&ctx_id) {
        Some(c) => Ok(c.clone()),
        None => Err(EINVAL),
    }
}

fn signal_resfd(resfd: &Option<Shared<File>>) {
    if let Some(ref rf) = *resfd {
        if let Kind::Anon(a) = &rf.kind {
            if let Some(ev) = a.as_eventfd() {
                ev.signal(1);
            }
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_io_setup(nr_events: u32, ctxp: u64) -> R {
    let cur: u64 = match read_val(ctxp) {
        Ok(v) => v,
        Err(()) => return Err(EFAULT),
    };
    validate_io_setup_args(cur, nr_events)?;
    let mut cur_nr = AIO_NR.load();
    loop
        invariant
            nr_events >= 1u32,
    {
        let max = AIO_MAX_NR.load();
        let next = try_reserve_aio_nr(cur_nr, nr_events, max)?;
        match AIO_NR.compare_exchange_weak(cur_nr, next) {
            Ok(_) => break,
            Err(v) => cur_nr = v,
        }
    }
    let p = match process::current_process() {
        Some(p) => p,
        None => {
            let _ = AIO_NR.fetch_sub(nr_events);
            return Err(EINVAL);
        }
    };
    let ring_frame = match crate::usermm::Frame::new_zeroed() {
        Some(f) => f,
        None => {
            let _ = AIO_NR.fetch_sub(nr_events);
            return Err(ENOMEM);
        }
    };
    let seq = AIO_CTX_SEQ.fetch_add(1);
    let seq_id = if seq >= 1 && seq < (1u64 << 52) {
        aio_ctx_id_from_seq(seq)
    } else {
        seq << 12
    };
    #[verifier::truncate]
    let ring_id = (seq_id >> 12) as u32;
    let mut hdr = [0u8; AIO_RING_HEADER_SIZE];
    vfs::vops::slice_copy(&mut hdr[0..4], &vfs::vops::u32_to_le(ring_id));
    vfs::vops::slice_copy(&mut hdr[4..8], &vfs::vops::u32_to_le(nr_events));
    // Leave magic [16..20] == 0 (!= AIO_RING_MAGIC) and set incompat_features [24..28] = 1
    // so libaio always falls back to SYS_io_getevents without dereferencing unmapped ctx IDs.
    vfs::vops::slice_copy(&mut hdr[24..28], &vfs::vops::u32_to_le(1u32));
    vfs::vops::slice_copy(&mut hdr[28..32], &vfs::vops::u32_to_le(AIO_RING_HEADER_SIZE as u32));
    ring_frame.write_bytes(0, &hdr);
    let mut frames_vec: Vec<Shared<crate::usermm::Frame>> = Vec::new();
    frames_vec.push(Shared::new(ring_frame));
    let frames = Arc::new(frames_vec);
    let mm = p.mm.lock_irqsave().clone();
    let ring_va = {
        let mut g = mm.lock();
        let va = match g.find_free(crate::usermm::PAGE) {
            Some(v) => v,
            None => {
                vfs::vops::drop_val(g);
                let _ = AIO_NR.fetch_sub(nr_events);
                return Err(ENOMEM);
            }
        };
        let ring_end = match va.checked_add(crate::usermm::PAGE) {
            Some(e) => e,
            None => {
                vfs::vops::drop_val(g);
                let _ = AIO_NR.fetch_sub(nr_events);
                return Err(ENOMEM);
            }
        };
        g.insert(crate::usermm::Vma {
            start: va,
            end: ring_end,
            prot: crate::usermm::PROT_READ | crate::usermm::PROT_WRITE,
            shared: true,
            file: None,
            grows_down: false,
            is_brk: false,
            file_end: 0,
            sysv: None,
            special: Some(("[aio]", frames, 0)),
            locked: false,
            may_write: true,
            wipe_on_fork: false,
            dontdump: false,
            sealed: false,
            hugetlb: false,
            anon_name: None,
            wr_guard: None,
        });
        let _ = g.madvise(va, ring_end, 10);
        (va, ring_end)
    };
    let ring_end = ring_va.1;
    let ring_va = ring_va.0;
    if write_val(ctxp, &ring_va).is_err() {
        mm.lock().remove_range(ring_va, ring_end);
        let _ = AIO_NR.fetch_sub(nr_events);
        return Err(EFAULT);
    }
    let ctx = Arc::new(AioCtx {
        inner: Arc::new(AioInner {
            max_events: nr_events,
            state: SpinLock::new(&AIO_CLASS, AioQueueState::empty()),
            wq: WaitQueue::with_class(&AIO_WQ_CLASS),
            work_wq: WaitQueue::with_class(&AIO_WORK_WQ_CLASS),
            closing: AtomicBoolCell::new(false),
        }),
    });
    p.aio.lock_irqsave().insert(ring_va, ctx);
    Ok(0)
}

pub fn sys_io_destroy(ctx_id: u64) -> R {
    let p = match process::current_process() {
        Some(proc_arc) => proc_arc,
        None => return Err(EINVAL),
    };
    let ctx = match p.aio.lock_irqsave().remove(&ctx_id) {
        Some(c) => c,
        None => return Err(EINVAL),
    };
    ctx.inner.closing.store(true);
    let mut poll_wqs: Vec<Shared<WaitQueue>> = Vec::new();
    {
        let mut q = ctx.inner.state.lock_irqsave();
        q.pending.clear();
        let active = &q.active_polls;
        let n = active.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == active@.len(),
            decreases n - i,
        {
            active[i].canceled.store(true);
            poll_wqs.push(active[i].wq.clone());
            i += 1;
        }
    }
    let pn = poll_wqs.len();
    let mut pi: usize = 0;
    while pi < pn
        invariant
            0 <= pi <= pn,
            pn == poll_wqs@.len(),
        decreases pn - pi,
    {
        poll_wqs[pi].wake_all();
        pi += 1;
    }
    ctx.inner.work_wq.wake_all();
    ctx.inner.wq.wake_all();
    ctx.inner.wq.wait_until(|| ctx.inner.state.lock_irqsave().in_flight == 0);
    let mm = p.mm.lock_irqsave().clone();
    if let Some(ctx_end) = ctx_id.checked_add(crate::usermm::PAGE) {
        mm.lock().remove_range(ctx_id, ctx_end);
    }
    vfs::vops::drop_val(ctx);
    Ok(0)
}

fn aio_direct_align(
    f: &File,
    ubuf: u64,
    count: usize,
    at: Option<u64>,
    is_write: bool,
) -> Result<(), i32> {
    if count == 0 || (f.flags.load() & O_DIRECT == 0) {
        return Ok(());
    }
    if let Kind::Inode { fs, loc, .. } = &f.kind {
        if vfs::vops::str_eq(fs.name(), "ext4") {
            let st = fs.getattr(loc.ino)?;
            if (st.mode & vfs::S_IFMT) == vfs::S_IFREG {
                let cur_off = match at {
                    Some(pos) => pos,
                    None => {
                        if is_write && (f.flags.load() & O_APPEND != 0) {
                            st.size
                        } else {
                            f.off.load()
                        }
                    }
                };
                return crate::syscall::check_direct_io_align(cur_off, ubuf, count);
            }
        }
    }
    Ok(())
}

fn aio_opt_off(off: Option<u64>, delta: usize) -> Option<u64> {
    match off {
        Some(o) => Some(o.saturating_add(delta as u64)),
        None => None,
    }
}

fn aio_run_segs(
    f: &Shared<File>,
    proc_ctx: &ProcCtx,
    off: Option<u64>,
    rw_flags: u32,
    segs: &[(u64, usize)],
    is_write: bool,
) -> i64 {
    let nb = (rw_flags & RWF_NOWAIT != 0) || f.nonblock();
    let mut total: usize = 0;
    let mut err: Option<i32> = None;
    let mut si: usize = 0;
    let mut aborted = false;
    while si < segs.len() && !aborted
        invariant
            0 <= si <= segs@.len(),
        decreases segs@.len() - si,
    {
        let b = segs[si].0;
        let l = segs[si].1;
        si += 1;
        if l == 0 {
            continue;
        }
        let seg_off = aio_opt_off(off, total);
        if let Err(e) = aio_direct_align(&*f, b, l, seg_off, is_write) {
            if total == 0 {
                err = Some(e);
            }
            break;
        }
        let mut seg_done: usize = 0;
        while seg_done < l
            invariant
                0 <= seg_done <= l,
            decreases l - seg_done,
        {
            let n = aio_xfer_chunk_len(l - seg_done);
            if n == 0 || n > l - seg_done {
                break;
            }
            let cur_b = b.saturating_add(seg_done as u64);
            let cur_off = aio_opt_off(off, total);
            let mut k = vfs::vops::vec_zeroed(n);
            if is_write {
                if let Err(e) = mm_xfer(&proc_ctx.mm, cur_b, Some(&mut k), None) {
                    if total == 0 {
                        err = Some(e);
                    }
                    aborted = true;
                    break;
                }
                match crate::syscall::do_write_with_nb(f, &k, cur_off, false, nb, false) {
                    Ok(wrote) => {
                        if wrote <= 0 {
                            aborted = true;
                            break;
                        }
                        #[verifier::truncate]
                        let wrote = (wrote as usize).min(n);
                        seg_done += wrote;
                        total = total.saturating_add(wrote);
                        if wrote < n {
                            aborted = true;
                            break;
                        }
                    }
                    Err(e) => {
                        if total == 0 {
                            err = Some(e);
                        }
                        aborted = true;
                        break;
                    }
                }
            } else {
                match crate::syscall::do_read_with_nb(f, &mut k, cur_off, nb, false) {
                    Ok(got) => {
                        if got <= 0 {
                            aborted = true;
                            break;
                        }
                        #[verifier::truncate]
                        let klen = k.len();
                        let got = (got as usize).min(n).min(klen);
                        if got > 0 && got <= k.len() {
                            if let Err(e) = mm_xfer(&proc_ctx.mm, cur_b, None, Some(&k[..got])) {
                                if total == 0 {
                                    err = Some(e);
                                }
                                aborted = true;
                                break;
                            }
                            seg_done += got;
                            total = total.saturating_add(got);
                        }
                        if got < n {
                            aborted = true;
                            break;
                        }
                    }
                    Err(e) => {
                        if total == 0 {
                            err = Some(e);
                        }
                        aborted = true;
                        break;
                    }
                }
            }
        }
    }
    if is_write && err.is_none() && (rw_flags & (RWF_DSYNC_FLAG | RWF_SYNC_FLAG) != 0) {
        if let Kind::Inode { fs, .. } = &f.kind {
            if let Err(e) = fs.sync() {
                return -(e as i64);
            }
        }
    }
    match err {
        Some(e) => -(e as i64),
        None => total as i64,
    }
}

fn aio_find_active_poll_by_token(
    active: &Vec<AioPollActive>,
    ptr: u64,
    canceled: &Shared<AtomicBoolCell>,
) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < active@.len(),
{
    let mut i: usize = 0;
    while i < active.len()
        invariant
            0 <= i <= active@.len(),
        decreases active@.len() - i,
    {
        if active[i].ptr == ptr && Shared::ptr_eq(&active[i].canceled, canceled) {
            return Some(i);
        }
        i += 1;
    }
    None
}

#[verifier::exec_allows_no_decreases_clause]
fn aio_worker_loop(inner: Arc<AioInner>) {
    loop {
        let item;
        loop {
            if inner.closing.load() {
                return;
            }
            {
                let mut q = inner.state.lock_irqsave();
                if let Some(it) = q.pending.pop_front() {
                    q.in_flight = q.in_flight.saturating_add(1);
                    item = it;
                    break;
                }
            }
            inner.work_wq.wait_until(
                || inner.closing.load() || inner.state.lock_irqsave().pending.len() != 0,
            );
        }
        let AioWorkItem { ptr, cb, file: f, resfd, vecs, proc_ctx } = item;
        let _cg = crate::sched::override_creds(
            proc_ctx.proc_.clone(),
            proc_ctx.cred,
            proc_ctx.userns.clone(),
        );
        let off = if matches!(f.kind, Kind::Inode { .. }) {
            Some(cb.aio_offset as u64)
        } else {
            None
        };
        let mut skipped_emit = false;
        let res: i64 = match cb.aio_lio_opcode {
            IOCB_CMD_PREAD => {
                let single = [(cb.aio_buf, cb.aio_nbytes as usize)];
                aio_run_segs(&f, &proc_ctx, off, cb.aio_rw_flags, &single, false)
            }
            IOCB_CMD_PWRITE => {
                let single = [(cb.aio_buf, cb.aio_nbytes as usize)];
                aio_run_segs(&f, &proc_ctx, off, cb.aio_rw_flags, &single, true)
            }
            IOCB_CMD_PREADV => match vecs {
                Some(ref v) => aio_run_segs(&f, &proc_ctx, off, cb.aio_rw_flags, &v[..], false),
                None => aio_run_segs(&f, &proc_ctx, off, cb.aio_rw_flags, &[], false),
            },
            IOCB_CMD_PWRITEV => match vecs {
                Some(ref v) => aio_run_segs(&f, &proc_ctx, off, cb.aio_rw_flags, &v[..], true),
                None => aio_run_segs(&f, &proc_ctx, off, cb.aio_rw_flags, &[], true),
            },
            IOCB_CMD_FSYNC | IOCB_CMD_FDSYNC => match &f.kind {
                Kind::Inode { fs, .. } => match fs.sync() {
                    Ok(()) => 0,
                    Err(e) => -(e as i64),
                },
                _ => -(EINVAL as i64),
            },
            IOCB_CMD_POLL => {
                let want = validate_aio_poll_mask(cb.aio_buf);
                let rev0 = crate::syscall::poll_file_ex(&f, want, false);
                if rev0 != 0 {
                    rev0 as i64
                } else if cb.aio_rw_flags & RWF_NOWAIT != 0 {
                    -(EAGAIN as i64)
                } else {
                    let canceled = Shared::new(AtomicBoolCell::new(false));
                    let poll_wq = Shared::new(WaitQueue::with_class(&AIO_POLL_WQ_CLASS));
                    {
                        let mut q = inner.state.lock_irqsave();
                        q.active_polls.push(AioPollActive {
                            ptr,
                            cb,
                            resfd: resfd.clone(),
                            canceled: canceled.clone(),
                            wq: poll_wq.clone(),
                        });
                    }
                    let mut rev = 0u16;
                    while !canceled.load() && !inner.closing.load() {
                        if let Some(hub) = epoll_watch_hub(&f) {
                            hub.set_sub(&poll_wq, true);
                            let hseq = hub.seq.load();
                            rev = crate::syscall::poll_file_ex(&f, want, false);
                            if rev != 0 {
                                hub.set_sub(&poll_wq, false);
                                break;
                            }
                            poll_wq.wait_until(|| {
                                canceled.load()
                                    || inner.closing.load()
                                    || hub.seq.load() != hseq
                            });
                            hub.set_sub(&poll_wq, false);
                        } else {
                            rev = crate::syscall::poll_file_ex(&f, want, false);
                            if rev != 0 {
                                break;
                            }
                            let step = crate::time::now_ns().saturating_add(2_000_000);
                            match &f.kind {
                                Kind::Socket(sk) => {
                                    sk.0.common().wq.wait_until_deadline(
                                        || {
                                            canceled.load()
                                                || inner.closing.load()
                                                || crate::syscall::poll_file_ex(&f, want, false) != 0
                                        },
                                        Some(step),
                                        false,
                                    );
                                }
                                Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => {
                                    p.wq.wait_until_deadline(
                                        || {
                                            canceled.load()
                                                || inner.closing.load()
                                                || crate::syscall::poll_file_ex(&f, want, false) != 0
                                        },
                                        Some(step),
                                        false,
                                    );
                                }
                                _ => {
                                    poll_wq.wait_until_deadline(
                                        || canceled.load() || inner.closing.load(),
                                        Some(step),
                                        false,
                                    );
                                }
                            }
                        }
                    }
                    let emit = {
                        let mut q = inner.state.lock_irqsave();
                        let st = &mut *q;
                        let still_active = match aio_find_active_poll_by_token(&st.active_polls, ptr, &canceled) {
                            Some(pos) => {
                                let _ = st.active_polls.remove(pos);
                                !canceled.load()
                            }
                            None => false,
                        };
                        if still_active {
                            let res_val = if rev != 0 { rev as i64 } else { -(ECANCELED_VAL as i64) };
                            st.events.push_back(IoEvent {
                                data: cb.aio_data,
                                obj: ptr,
                                res: res_val,
                                res2: 0,
                            });
                        }
                        st.in_flight = st.in_flight.saturating_sub(1);
                        still_active
                    };
                    skipped_emit = true;
                    inner.wq.wake_all();
                    if emit {
                        signal_resfd(&resfd);
                    }
                    0
                }
            }
            IOCB_CMD_NOOP => 0,
            _ => -(EINVAL as i64),
        };
        if !skipped_emit {
            {
                let mut q = inner.state.lock_irqsave();
                q.in_flight = q.in_flight.saturating_sub(1);
                q.events.push_back(IoEvent {
                    data: cb.aio_data,
                    obj: ptr,
                    res,
                    res2: 0,
                });
            }
            inner.wq.wake_all();
            signal_resfd(&resfd);
        }
    }
}

fn aio_submit_one(
    ctx: &Arc<AioCtx>,
    proc_ctx: &ProcCtx,
    ptr: u64,
    cb: Iocb,
) -> Result<(), i32> {
    if cb.aio_reserved2 != 0 {
        return Err(EINVAL);
    }
    if (cb.aio_rw_flags & !RWF_SUPPORTED) != 0 {
        return Err(EOPNOTSUPP);
    }
    let file = crate::syscall::file(cb.aio_fildes as i32)?;
    validate_iocb_fields(&cb, file.readable(), file.writable())?;
    if matches!(cb.aio_lio_opcode, IOCB_CMD_PREAD | IOCB_CMD_PWRITE) && cb.aio_nbytes > 0 {
        if !access_ok(cb.aio_buf, cb.aio_nbytes as usize) {
            return Err(EFAULT);
        }
    }
    let vecs = if matches!(cb.aio_lio_opcode, IOCB_CMD_PREADV | IOCB_CMD_PWRITEV) {
        let cnt = cb.aio_nbytes as usize;
        validate_iovec_count(cnt)?;
        let mut out = Vec::with_capacity(cnt);
        let mut total: usize = 0;
        let mut j: usize = 0;
        while j < cnt
            invariant
                0 <= j <= cnt,
                total <= isize::MAX as usize,
            decreases cnt - j,
        {
            let a0 = match (j as u64).checked_mul(16).and_then(|o| cb.aio_buf.checked_add(o)) {
                Some(a) => a,
                None => return Err(EFAULT),
            };
            let a1 = match a0.checked_add(8) {
                Some(a) => a,
                None => return Err(EFAULT),
            };
            let base: u64 = match read_val(a0) {
                Ok(v) => v,
                Err(()) => return Err(EFAULT),
            };
            let len: u64 = match read_val(a1) {
                Ok(v) => v,
                Err(()) => return Err(EFAULT),
            };
            total = validate_iovec_entry(total, len)?;
            if len > 0 && !access_ok(base, len as usize) {
                return Err(EFAULT);
            }
            out.push((base, len as usize));
            j += 1;
        }
        Some(out)
    } else {
        None
    };
    let resfd = if cb.aio_flags & IOCB_FLAG_RESFD != 0 {
        let rf = crate::syscall::file(cb.aio_resfd as i32)?;
        let ok = match &rf.kind {
            Kind::Anon(a) => a.as_eventfd().is_some(),
            _ => false,
        };
        if !ok {
            return Err(EINVAL);
        }
        Some(rf)
    } else {
        None
    };
    let spawn_workers = {
        let mut q = ctx.inner.state.lock_irqsave();
        if ctx.inner.closing.load() {
            return Err(EINVAL);
        }
        if aio_capacity_full(q.pending.len(), q.in_flight, q.events.len(), ctx.inner.max_events) {
            return Err(EAGAIN);
        }
        q.pending.push_back(AioWorkItem {
            ptr,
            cb,
            file,
            resfd,
            vecs,
            proc_ctx: proc_ctx.clone_ctx(),
        });
        let start = !q.workers_started;
        if start {
            q.workers_started = true;
        }
        start
    };
    if spawn_workers {
        let mut wi: usize = 0;
        while wi < 2
            invariant 0 <= wi <= 2,
            decreases 2 - wi,
        {
            let inner = ctx.inner.clone();
            if crate::sched::spawn("aio_wrk", 0, move || aio_worker_loop(inner)).is_err() && wi == 0 {
                ctx.inner.state.lock_irqsave().workers_started = false;
                return Err(ENOMEM);
            }
            wi += 1;
        }
    }
    ctx.inner.work_wq.wake_all();
    Ok(())
}

pub fn sys_io_submit(ctx_id: u64, nr: i64, iocbpp: u64) -> R {
    if nr < 0 {
        return Err(EINVAL);
    }
    let ctx = current_aio_ctx(ctx_id)?;
    if nr == 0 {
        return Ok(0);
    }
    let proc_ctx = match ProcCtx::capture() {
        Ok(c) => c,
        Err(_) => return Err(EINVAL),
    };
    let mut submitted: i64 = 0;
    let mut i: i64 = 0;
    while i < nr
        invariant
            0 <= i <= nr,
            0 <= submitted <= i,
        decreases nr - i,
    {
        let ptr_addr = match user_iocb_ptr_addr(iocbpp, i as usize) {
            Some(a) => a,
            None => return if submitted == 0 { Err(EFAULT) } else { Ok(submitted) },
        };
        let ptr: u64 = match read_val(ptr_addr) {
            Ok(v) => v,
            Err(()) => return if submitted == 0 { Err(EFAULT) } else { Ok(submitted) },
        };
        let cb: Iocb = match read_val(ptr) {
            Ok(v) => v,
            Err(()) => return if submitted == 0 { Err(EFAULT) } else { Ok(submitted) },
        };
        match aio_submit_one(&ctx, &proc_ctx, ptr, cb) {
            Ok(()) => submitted += 1,
            Err(e) => return if submitted == 0 { Err(e) } else { Ok(submitted) },
        }
        i += 1;
    }
    Ok(submitted)
}

fn aio_find_pending(pending: &VecDeque<AioWorkItem>, iocb: u64) -> Option<usize> {
    let mut i: usize = 0;
    while i < pending.len()
        decreases pending@.len() - i,
    {
        if pending[i].ptr == iocb {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn aio_find_active_poll(active: &Vec<AioPollActive>, iocb: u64) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < active@.len(),
{
    let mut i: usize = 0;
    while i < active.len()
        invariant
            0 <= i <= active@.len(),
        decreases active@.len() - i,
    {
        if active[i].ptr == iocb {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn sys_io_cancel(ctx_id: u64, iocb: u64, result: u64) -> R {
    if read_val::<Iocb>(iocb).is_err() {
        return Err(EFAULT);
    }
    if result == 0 || !access_ok(result, IO_EVENT_SIZE) {
        return Err(EFAULT);
    }
    let ctx = current_aio_ctx(ctx_id)?;

    let canceled = {
        let mut q = ctx.inner.state.lock_irqsave();
        let st = &mut *q;
        if let Some(pos) = aio_find_pending(&st.pending, iocb) {
            match st.pending.remove(pos) {
                Some(item) => {
                    let ev = IoEvent {
                        data: item.cb.aio_data,
                        obj: iocb,
                        res: -(ECANCELED_VAL as i64),
                        res2: 0,
                    };
                    st.events.push_back(ev);
                    Some((ev, None, item.resfd))
                }
                None => None,
            }
        } else if let Some(pos) = aio_find_active_poll(&st.active_polls, iocb) {
            let ap = st.active_polls.remove(pos);
            ap.canceled.store(true);
            let ev = IoEvent {
                data: ap.cb.aio_data,
                obj: iocb,
                res: -(ECANCELED_VAL as i64),
                res2: 0,
            };
            st.events.push_back(ev);
            Some((ev, Some(ap.wq), ap.resfd))
        } else {
            None
        }
    };

    let (ev, poll_wq, resfd) = match canceled {
        Some(t) => t,
        None => return Err(EAGAIN),
    };
    if let Some(pwq) = poll_wq {
        pwq.wake_all();
    }
    ctx.inner.wq.wake_all();
    signal_resfd(&resfd);
    if write_val(result, &ev).is_err() {
        return Err(EFAULT);
    }
    Ok(0)
}

pub fn sys_io_getevents(ctx_id: u64, min_nr: i64, nr: i64, events: u64, timeout: u64) -> R {
    sys_io_pgetevents(ctx_id, min_nr, nr, events, timeout, 0)
}

pub fn sys_io_pgetevents(
    ctx_id: u64,
    min_nr: i64,
    nr: i64,
    events: u64,
    timeout: u64,
    usig: u64,
) -> R {
    let ctx = current_aio_ctx(ctx_id)?;
    validate_getevents_args(min_nr, nr)?;
    let deadline = if timeout != 0 {
        let ts: [i64; 2] = match read_val(timeout) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        let rel_ns = validate_timespec_rel_ns(ts[0], ts[1])?;
        Some(crate::time::now_ns().saturating_add(rel_ns))
    } else {
        None
    };
    let old_mask = if usig != 0 {
        let sig: AioSigset = match read_val(usig) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        if validate_aio_sigset(sig.sigmask, sig.sigsetsize)? {
            let m: u64 = match read_val(sig.sigmask) {
                Ok(v) => v,
                Err(()) => return Err(EFAULT),
            };
            let t = match process::current_thread() {
                Some(th) => th,
                None => return Err(EINVAL),
            };
            Some(t.sigmask.swap(sanitize_aio_sigmask(m)))
        } else {
            None
        }
    } else {
        None
    };

    let mut intr = false;
    if nr > 0 && min_nr > 0 {
        let ok = ctx.inner.wq.wait_until_deadline(
            || ctx.inner.closing.load()
                || ctx.inner.state.lock_irqsave().events.len() >= min_nr as usize,
            deadline,
            true,
        );
        if !ok
            && crate::signal::pending_for_current()
            && (ctx.inner.state.lock_irqsave().events.len() == 0)
        {
            intr = true;
        }
    }
    if let (Some(old), Some(t)) = (old_mask, process::current_thread()) {
        if intr {
            *t.saved_mask.lock_irqsave() = Some(old);
            t.has_saved_mask.store(true);
        } else {
            t.sigmask.store(old);
        }
    }
    if intr {
        return Err(EINTR);
    }
    if nr == 0 {
        return Ok(0);
    }
    let mut drained = Vec::new();
    let max_take = nr as usize;
    {
        let mut q = ctx.inner.state.lock_irqsave();
        let mut taken: usize = 0;
        while taken < max_take
            invariant
                0 <= taken <= max_take,
            decreases max_take - taken,
        {
            match q.events.pop_front() {
                Some(ev) => drained.push(ev),
                None => break,
            }
            taken += 1;
        }
    }
    let dlen = drained.len();
    let mut di: usize = 0;
    while di < dlen
        invariant
            0 <= di <= dlen,
            dlen == drained@.len(),
        decreases dlen - di,
    {
        let dst = match user_event_addr(events, di) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        if write_val(dst, &drained[di]).is_err() {
            return Err(EFAULT);
        }
        di += 1;
    }
    Ok(dlen as i64)
}

} // verus!

