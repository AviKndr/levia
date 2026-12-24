// SPDX-License-Identifier: Apache-2.0
//! Android Binder IPC driver (`binderfs`, `/dev/{binder,hwbinder,vndbinder}`)
//! with Verus-verified 1-copy mmap allocator, priority + uclamp inheritance,
//! fine-grained per-process locking, and cgroup/explicit BINDER_FREEZE integration.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::anon::{PollHub, POLLIN};
use crate::process::{current_process, current_thread, File};
use crate::sched::{self, Task, WaitQueue};
use crate::signal::ERESTARTSYS;
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use crate::usermm::{Frame, PAGE};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_io::drm::{r32, r64, w32, w64};
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::mutex::{LockInv, Mutex};
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::ramfs::RamFs;
use vfs::{Attr, CharDevice, CharDeviceNode, DirEntry, FileSystem, FsOp, FsOpReply, Ino, Result as VfsResult, SetAttr, StatFs, S_IFCHR};

pub use image_io::binder::*;

verus! {

const BINDER_DEV_ID_TAG: u64 = 1u64 << 60;
const TAG_BITS_MASK: u64 = 0xfu64 << 60;
const BINDER_CTL_DEV_ID_TAG: u64 = 2u64 << 60;

exec static BINDER_FILES_CLASS: LockClass = LockClass::new("binder_files");
exec static BINDER_ALL_PROCS_CLASS: LockClass = LockClass::new("binder_all_procs");
exec static BINDER_CTL_FS_CLASS: LockClass = LockClass::new("binder_ctl_fs");
exec static BINDER_CTX_CLASS: LockClass = LockClass::new("binder_ctx");
exec static BINDER_REFS_CLASS: LockClass = LockClass::new("binder_refs");
exec static BINDER_NODE_CLASS: LockClass = LockClass::new("binder_node");
exec static BINDER_ALLOC_CLASS: LockClass = LockClass::new("binder_alloc");
exec static BINDER_WORK_CLASS: LockClass = LockClass::new("binder_work");
exec static BINDER_WQ_CLASS: LockClass = LockClass::new("binder_wq");
exec static BINDER_FREEZE_WQ_CLASS: LockClass = LockClass::new("binder_freeze_wq");
exec static BINDER_FS_CTL_CLASS: LockClass = LockClass::new("binder_fs_ctl");

exec static NEXT_BINDER_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static NEXT_BINDER_TXN_ID: AtomicU32Cell = AtomicU32Cell::new(1);
exec static NEXT_BINDER_MINOR: AtomicU32Cell = AtomicU32Cell::new(16);

struct BinderNodeInner {
    dead: bool,
    internal_strong_refs: u32,
    local_strong_refs: u32,
    local_weak_refs: u32,
    remote_refs: u32,
    has_strong_ref: bool,
    pending_strong_ref: bool,
    has_weak_ref: bool,
    pending_weak_ref: bool,
    work_queued: bool,
    death_listeners: Vec<(WeakShared<BinderProc>, u64)>,
}

struct BinderNode {
    id: u64,
    owner: WeakShared<BinderProc>,
    ptr: u64,
    cookie: u64,
    flags: u32,
    dead_fast: AtomicBoolCell,
    inner: SpinLock<BinderNodeInner>,
}

struct BinderRef {
    node: Shared<BinderNode>,
    strong: u32,
    weak: u32,
}

struct BinderRefTable {
    nodes_by_ptr: BTreeMap<u64, Shared<BinderNode>>,
    handles_by_desc: BTreeMap<u32, BinderRef>,
    desc_by_node: BTreeMap<u64, u32>,
    next_desc: u32,
}

enum BufRef {
    LocalNode { node: Shared<BinderNode>, is_strong: bool },
    RemoteHandle { desc: u32, is_strong: bool },
    /// A descriptor installed from an fd array: the receiver borrows it, and
    /// freeing the buffer closes it.
    ArrayFd(i32),
}

struct BufRefs {
    target: Option<Shared<BinderNode>>,
    objs: Vec<BufRef>,
}

pub struct BinderMmap {
    pub frames: Option<Arc<Vec<Shared<Frame>>>>,
    pub user_va: u64,
    pub arena: BinderAlloc,
    pub cg_pid: u32,
}

pub struct BinderMmapInv;

impl LockInv<BinderMmap> for BinderMmapInv {
    open spec fn inv(m: &BinderMmap) -> bool {
        m.arena.wf()
    }
}

#[derive(Clone)]
struct BinderActiveTxn {
    from_proc_id: u64,
    from_proc: WeakShared<BinderProc>,
    from_tid: u32,
    saved_sched: Option<BinderSchedState>,
}

enum BinderWork {
    Complete,
    DeadReply(bool),
    FailedReply(bool),
    FrozenReply,
    PendingFrozen,
    NodeRef(Shared<BinderNode>),
    DeadBinder(u64),
    ClearDeathDone(u64),
    Transaction {
        cmd: u32,
        target_ptr: u64,
        target_cookie: u64,
        code: u32,
        flags: u32,
        sender_pid: i32,
        sender_euid: u32,
        data_size: u64,
        offsets_size: u64,
        buf_off: usize,
        offsets_off: usize,
        secctx_off: Option<usize>,
        from_proc: Option<WeakShared<BinderProc>>,
        from_tid: u32,
        min_priority: u32,
        sender_sched: Option<BinderSchedState>,
        /// Offset in the buffer, file, and whether it came in an fd array.
        deferred_fds: Vec<(usize, Shared<File>, bool)>,
        debug_id: u32,
        pre_boosted_tid: u32,
        saved_pre_boost: Option<BinderSchedState>,
    },
}

struct BinderThread {
    tid: u32,
    task: Option<Arc<Task>>,
    wq: Shared<WaitQueue>,
    looper_entered: bool,
    looper_registered: bool,
    exited: bool,
    waiting: bool,
    outbound_sync: u32,
    todo: VecDeque<BinderWork>,
    txn_stack: Vec<BinderActiveTxn>,
}

struct BinderWorkQueue {
    todo: VecDeque<BinderWork>,
    async_todo: VecDeque<BinderWork>,
    node_async_busy: BTreeMap<u64, VecDeque<BinderWork>>,
    async_buf_node: BTreeMap<usize, u64>,
    buf_refs: BTreeMap<usize, BufRefs>,
    dead_notifs_inflight: BTreeMap<u64, bool>,
    threads: BTreeMap<u32, BinderThread>,
    waiting_loopers: Vec<u32>,
    reg_loopers: u32,
    max_threads: u32,
    requested_threads: u32,
    is_frozen: bool,
    cg_frozen: bool,
    sync_recv: bool,
    async_recv: bool,
    outstanding_txns: u32,
    last_ext_err: (u32, u32, i32),
}

struct BinderProc {
    id: u64,
    pid: u32,
    uid: u32,
    ctx: Shared<BinderContext>,
    dead: AtomicBoolCell,
    frozen_fast: AtomicBoolCell,
    user_va: AtomicU64Cell,
    buf_refs_len: AtomicU32Cell,
    async_buf_len: AtomicU32Cell,
    refs: SpinLock<BinderRefTable>,
    alloc: Mutex<BinderMmap, BinderMmapInv>,
    work: SpinLock<BinderWorkQueue>,
    freeze_wq: WaitQueue,
    hub: Shared<PollHub>,
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn sync_buf_meta_counts(proc: &BinderProc, q: &BinderWorkQueue) {
    let brn = q.buf_refs.len();
    let abn = q.async_buf_node.len();
    proc.buf_refs_len.store(if brn <= u32::MAX as usize { brn as u32 } else { u32::MAX });
    proc.async_buf_len.store(if abn <= u32::MAX as usize { abn as u32 } else { u32::MAX });
}

struct BinderCtxState {
    context_mgr: Option<Shared<BinderNode>>,
    context_mgr_uid: Option<u32>,
    procs: BTreeMap<u32, WeakShared<BinderProc>>,
}

pub struct BinderContext {
    state: SpinLock<BinderCtxState>,
}

struct BinderFile {
    proc: Shared<BinderProc>,
    /// The open file's O_NONBLOCK: as it was opened, then as FIONBIO says.
    nonblock: AtomicBoolCell,
}

exec static BINDER_FILES: SpinLock<BTreeMap<usize, WeakShared<BinderProc>>> =
    SpinLock::new(&BINDER_FILES_CLASS, BTreeMap::new());
exec static BINDER_ALL_PROCS: SpinLock<Vec<WeakShared<BinderProc>>> =
    SpinLock::new(&BINDER_ALL_PROCS_CLASS, Vec::new());
exec static BINDER_PROCS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static BINDER_CTL_FS_MAP: SpinLock<BTreeMap<usize, WeakShared<BinderFsInner>>> =
    SpinLock::new(&BINDER_CTL_FS_CLASS, BTreeMap::new());

impl BinderContext {
    fn new() -> Shared<Self> {
        Shared::new(BinderContext {
            state: SpinLock::new(&BINDER_CTX_CLASS, BinderCtxState {
                context_mgr: None,
                context_mgr_uid: None,
                procs: BTreeMap::new(),
            }),
        })
    }
}

fn current_tid() -> u32 {
    match current_thread() {
        Some(t) => t.tid,
        None => 0,
    }
}

fn current_pid_uid() -> (u32, u32) {
    match current_process() {
        Some(p) => (p.pid, crate::perm::current_euid()),
        None => (0, 0),
    }
}

fn may_become_context_mgr(caller_uid: u32) -> bool {
    if crate::perm::has(crate::perm::CAP_SYS_ADMIN) || caller_uid == 0 {
        return true;
    }
    if caller_uid == 1000 {
        let ctx = crate::selinux::current_proc_ctx();
        if vfs::vops::str_starts_with(&ctx, "u:r:servicemanager:")
            || vfs::vops::str_starts_with(&ctx, "u:r:hwservicemanager:")
            || vfs::vops::str_starts_with(&ctx, "u:r:vndservicemanager:")
        {
            return true;
        }
        if let Some(p) = current_process() {
            let exe = p.exe.lock_irqsave().clone();
            if vfs::vops::str_eq(&exe, "/system/bin/servicemanager")
                || vfs::vops::str_eq(&exe, "/system/bin/hwservicemanager")
                || vfs::vops::str_eq(&exe, "/system_ext/bin/hwservicemanager")
                || vfs::vops::str_eq(&exe, "/vendor/bin/vndservicemanager")
                || vfs::vops::str_eq(&exe, "/system/bin/vndservicemanager")
            {
                return true;
            }
        }
    }
    false
}

fn current_task_arc() -> Option<Arc<Task>> {
    match current_thread() {
        Some(t) => t.task_get(),
        None => None,
    }
}

fn binder_sender_sec_ctx_bytes() -> Vec<u8> {
    crate::selinux::current_proc_ctx_nul()
}

fn copy_user_bytes(ptr: u64, dst: &mut [u8]) -> Result<(), i32> {
    match copy_from_user(dst, ptr) {
        Ok(()) => Ok(()),
        Err(_) => Err(EFAULT),
    }
}

fn copy_to_user_bytes(ptr: u64, src: &[u8]) -> Result<(), i32> {
    match copy_to_user(ptr, src) {
        Ok(()) => Ok(()),
        Err(_) => Err(EFAULT),
    }
}

fn write_frames(frames: &Arc<Vec<Shared<Frame>>>, off: usize, data: &[u8]) {
    let total = data.len();
    let mut done: usize = 0;
    while done < total
        invariant
            0usize <= done <= total,
            total == data@.len(),
        decreases total - done,
    {
        let cur = off.saturating_add(done);
        let pgoff = cur / (PAGE as usize);
        if pgoff >= frames.len() { break; }
        let in_pg = cur % (PAGE as usize);
        let room = (PAGE as usize) - in_pg;
        let rem = total - done;
        let take = if rem < room { rem } else { room };
        frames[pgoff].write_bytes(in_pg, &data[done..done + take]);
        done += take;
    }
}

fn zero_frames(frames: &Arc<Vec<Shared<Frame>>>, off: usize, len: usize) {
    let mut done: usize = 0;
    while done < len
        invariant
            0usize <= done <= len,
        decreases len - done,
    {
        let cur = off.saturating_add(done);
        let pgoff = cur / (PAGE as usize);
        if pgoff >= frames.len() { break; }
        let in_pg = cur % (PAGE as usize);
        let room = (PAGE as usize) - in_pg;
        let rem = len - done;
        let take = if rem < room { rem } else { room };
        frames[pgoff].write_bytes(in_pg, &crate::syscall_fs::ZERO_4K[..take]);
        done += take;
    }
}

fn ensure_thread_exists(q: &mut BinderWorkQueue, tid: u32) {
    if !q.threads.contains_key(&tid) {
        q.threads.insert(tid, BinderThread {
            tid,
            task: current_task_arc(),
            wq: Shared::new(WaitQueue::with_class(&BINDER_WQ_CLASS)),
            looper_entered: false,
            looper_registered: false,
            exited: false,
            waiting: false,
            outbound_sync: 0,
            todo: VecDeque::new(),
            txn_stack: Vec::new(),
        });
    }
}

fn wake_thread_wq(wq: Option<Shared<WaitQueue>>, sync: bool) {
    if let Some(w) = wq {
        if sync {
            w.wake_all_sync();
        } else {
            w.wake_all();
        }
    }
}

fn wake_thread_wqs(wqs: &Vec<Shared<WaitQueue>>) {
    let mut wi: usize = 0;
    while wi < wqs.len()
        invariant 0usize <= wi <= wqs@.len(),
        decreases wqs@.len() - wi,
    {
        wqs[wi].wake_all();
        wi += 1;
    }
}

fn take_thread_wq(q: &BinderWorkQueue, tid: u32) -> Option<Shared<WaitQueue>> {
    match q.threads.get(&tid) {
        Some(th) => Some(th.wq.clone()),
        None => None,
    }
}

fn remove_waiting_looper(wl: &mut Vec<u32>, tid: u32) {
    let mut wi: usize = 0;
    while wi < wl.len()
        invariant 0usize <= wi <= wl@.len(),
        decreases wl@.len() - wi,
    {
        if wl[wi] == tid {
            wl.remove(wi);
        } else {
            wi += 1;
        }
    }
}

fn push_waiting_looper(wl: &mut Vec<u32>, tid: u32) {
    let mut wi: usize = 0;
    while wi < wl.len()
        invariant 0usize <= wi <= wl@.len(),
        decreases wl@.len() - wi,
    {
        if wl[wi] == tid {
            return;
        }
        wi += 1;
    }
    wl.push(tid);
}

fn pop_one_looper_wq(q: &mut BinderWorkQueue) -> Option<Shared<WaitQueue>> {
    let mut tries: usize = q.waiting_loopers.len();
    while tries > 0
        invariant 0usize <= tries,
        decreases tries,
    {
        tries -= 1;
        let Some(tid) = q.waiting_loopers.pop() else {
            return None;
        };
        if let Some(th) = q.threads.get(&tid) {
            if th.waiting
                && !th.exited
                && th.txn_stack.is_empty()
                && th.outbound_sync == 0
                && (th.looper_entered || th.looper_registered)
            {
                return Some(th.wq.clone());
            }
        }
    }
    None
}

fn collect_all_thread_wqs(q: &mut BinderWorkQueue) -> Vec<Shared<WaitQueue>> {
    q.waiting_loopers.clear();
    let mut out: Vec<Shared<WaitQueue>> = Vec::with_capacity(q.threads.len());
    let tids = vfs::vops::btree_keys(&q.threads);
    let mut ti: usize = 0;
    while ti < tids.len()
        invariant 0usize <= ti <= tids@.len(),
        decreases tids@.len() - ti,
    {
        if let Some(th) = q.threads.get(&tids[ti]) {
            out.push(th.wq.clone());
        }
        ti += 1;
    }
    out
}

fn any_thread_has_todo(q: &BinderWorkQueue) -> bool {
    let tids = vfs::vops::btree_keys(&q.threads);
    let mut ti: usize = 0;
    while ti < tids.len()
        invariant 0usize <= ti <= tids@.len(),
        decreases tids@.len() - ti,
    {
        if let Some(th) = q.threads.get(&tids[ti]) {
            if th.todo.len() > 0 {
                return true;
            }
        }
        ti += 1;
    }
    false
}

fn push_thread_todo(q: &mut BinderWorkQueue, tid: u32, w: BinderWork) {
    ensure_thread_exists(q, tid);
    if let Some(t) = q.threads.get_mut(&tid) {
        t.todo.push_back(w);
    }
}

fn push_thread_todo_front(q: &mut BinderWorkQueue, tid: u32, w: BinderWork) {
    ensure_thread_exists(q, tid);
    if let Some(t) = q.threads.get_mut(&tid) {
        t.todo.push_front(w);
    }
}

fn remove_queued_dead_binder(dq: &mut VecDeque<BinderWork>, cookie: u64) -> bool {
    let mut rem = dq.len();
    let mut found = false;
    while rem > 0
        decreases rem,
    {
        rem -= 1;
        if let Some(w) = dq.pop_front() {
            let is_match = if !found {
                match &w {
                    BinderWork::DeadBinder(c) => *c == cookie,
                    _ => false,
                }
            } else {
                false
            };
            if is_match {
                found = true;
            } else {
                dq.push_back(w);
            }
        }
    }
    found
}

fn cancel_queued_dead_binder(q: &mut BinderWorkQueue, cookie: u64) -> bool {
    if remove_queued_dead_binder(&mut q.todo, cookie) {
        return true;
    }
    let tids = vfs::vops::btree_keys(&q.threads);
    let mut ti: usize = 0;
    while ti < tids.len()
        invariant 0usize <= ti <= tids@.len(),
        decreases tids@.len() - ti,
    {
        if let Some(th) = q.threads.get_mut(&tids[ti]) {
            if remove_queued_dead_binder(&mut th.todo, cookie) {
                return true;
            }
        }
        ti += 1;
    }
    false
}

fn node_strong_wanted(inner: &BinderNodeInner) -> bool {
    inner.internal_strong_refs > 0 || inner.local_strong_refs > 0
}

fn node_weak_wanted(inner: &BinderNodeInner) -> bool {
    node_strong_wanted(inner) || inner.remote_refs > 0 || inner.local_weak_refs > 0
}

fn node_needs_work(inner: &BinderNodeInner) -> bool {
    if inner.dead {
        return false;
    }
    let strong = node_strong_wanted(inner);
    let weak = node_weak_wanted(inner);
    if weak && !inner.has_weak_ref {
        return true;
    }
    if strong && !inner.has_strong_ref {
        return true;
    }
    if !strong && inner.has_strong_ref && !inner.pending_strong_ref {
        return true;
    }
    if !weak && inner.has_weak_ref && !inner.pending_weak_ref && !inner.has_strong_ref && !inner.pending_strong_ref {
        return true;
    }
    false
}

fn schedule_node_work(node: &Shared<BinderNode>, preferred_tid: Option<u32>) {
    if node.ptr == 0 {
        return;
    }
    let owner = match node.owner.upgrade() {
        Some(o) => o,
        None => return,
    };
    if owner.dead.load() {
        return;
    }
    let (notify_hub, wake_wq): (bool, Option<Shared<WaitQueue>>) = {
        let mut inner = node.inner.lock_irqsave();
        let need_acquire = !inner.dead
            && ((node_weak_wanted(&inner) && !inner.has_weak_ref)
                || (node_strong_wanted(&inner) && !inner.has_strong_ref));
        if let Some(t) = preferred_tid {
            if need_acquire {
                inner.work_queued = true;
                let mut q = owner.work.lock_irqsave();
                push_thread_todo(&mut q, t, BinderWork::NodeRef(node.clone()));
            } else if node_needs_work(&inner) && !inner.work_queued {
                inner.work_queued = true;
                let mut q = owner.work.lock_irqsave();
                push_thread_todo(&mut q, t, BinderWork::NodeRef(node.clone()));
            }
            (false, None)
        } else if node_needs_work(&inner) && !inner.work_queued {
            inner.work_queued = true;
            let mut q = owner.work.lock_irqsave();
            q.todo.push_back(BinderWork::NodeRef(node.clone()));
            let wwq = if !q.is_frozen && !q.cg_frozen {
                pop_one_looper_wq(&mut q)
            } else {
                None
            };
            (true, wwq)
        } else {
            (false, None)
        }
    };
    wake_thread_wq(wake_wq, false);
    if notify_hub {
        owner.hub.notify();
    }
}

fn proc_lookup_or_create_node_pinned(
    proc: &Shared<BinderProc>,
    ptr: u64,
    cookie: u64,
    flags: u32,
    is_strong: bool,
) -> Shared<BinderNode> {
    let mut r = proc.refs.lock_irqsave();
    let existing = match r.nodes_by_ptr.get(&ptr) {
        Some(n) => Some(n.clone()),
        None => None,
    };
    if let Some(n) = existing {
        let alive = {
            let mut inner = n.inner.lock_irqsave();
            if inner.dead || n.cookie != cookie {
                false
            } else {
                if n.ptr != 0 {
                    if is_strong {
                        inner.local_strong_refs = inner.local_strong_refs.saturating_add(1);
                    } else {
                        inner.local_weak_refs = inner.local_weak_refs.saturating_add(1);
                    }
                }
                true
            }
        };
        if alive {
            return n;
        }
        r.nodes_by_ptr.remove(&ptr);
    }
    let nid = NEXT_BINDER_ID.fetch_add(1);
    let node = Shared::new(BinderNode {
        id: nid,
        owner: Shared::downgrade(proc),
        ptr,
        cookie,
        flags,
        dead_fast: AtomicBoolCell::new(false),
        inner: SpinLock::new(&BINDER_NODE_CLASS, BinderNodeInner {
            dead: false,
            internal_strong_refs: 0,
            local_strong_refs: if ptr != 0 && is_strong { 1 } else { 0 },
            local_weak_refs: if ptr != 0 && !is_strong { 1 } else { 0 },
            remote_refs: 0,
            has_strong_ref: false,
            pending_strong_ref: false,
            has_weak_ref: false,
            pending_weak_ref: false,
            work_queued: false,
            death_listeners: Vec::new(),
        }),
    });
    r.nodes_by_ptr.insert(ptr, node.clone());
    node
}

fn proc_inc_ref_for_node(proc: &Shared<BinderProc>, node: &Shared<BinderNode>, is_strong: bool) -> Option<u32> {
    let mut r = proc.refs.lock_irqsave();
    if proc.dead.load() {
        return None;
    }
    let (desc, is_new) = if let Some(&d) = r.desc_by_node.get(&node.id) {
        (d, false)
    } else {
        if r.next_desc == 0 {
            r.next_desc = 1;
        }
        let mut d = r.next_desc;
        let mut tries: usize = 0;
        while r.handles_by_desc.contains_key(&d) && tries < 65536
            decreases 65536usize - tries,
        {
            d = d.wrapping_add(1);
            if d == 0 { d = 1; }
            tries += 1;
        }
        if r.handles_by_desc.contains_key(&d) {
            return None;
        }
        r.next_desc = d.wrapping_add(1);
        r.handles_by_desc.insert(d, BinderRef {
            node: node.clone(),
            strong: 0,
            weak: 0,
        });
        r.desc_by_node.insert(node.id, d);
        (d, true)
    };
    let mut inc_internal_strong = false;
    if let Some(bref) = r.handles_by_desc.get_mut(&desc) {
        if is_strong {
            if bref.strong == 0 {
                inc_internal_strong = true;
            }
            bref.strong = bref.strong.saturating_add(1);
        } else {
            bref.weak = bref.weak.saturating_add(1);
        }
    }
    if is_new || inc_internal_strong {
        let mut inner = node.inner.lock_irqsave();
        if is_new {
            inner.remote_refs = inner.remote_refs.saturating_add(1);
        }
        if inc_internal_strong {
            inner.internal_strong_refs = inner.internal_strong_refs.saturating_add(1);
        }
    }
    Some(desc)
}

fn proc_inc_ref_by_desc(proc: &Shared<BinderProc>, desc: u32, is_strong: bool) {
    if desc == 0 {
        return;
    }
    let node_opt: Option<Shared<BinderNode>> = {
        let mut r = proc.refs.lock_irqsave();
        let mut inc_internal_strong = false;
        let mut found_node: Option<Shared<BinderNode>> = None;
        if let Some(bref) = r.handles_by_desc.get_mut(&desc) {
            if is_strong {
                if bref.strong == 0 {
                    inc_internal_strong = true;
                }
                bref.strong = bref.strong.saturating_add(1);
            } else {
                bref.weak = bref.weak.saturating_add(1);
            }
            found_node = Some(bref.node.clone());
        }
        if let Some(ref nd) = found_node {
            if inc_internal_strong {
                let mut inner = nd.inner.lock_irqsave();
                inner.internal_strong_refs = inner.internal_strong_refs.saturating_add(1);
            }
        }
        if inc_internal_strong { found_node } else { None }
    };
    if let Some(nd) = node_opt {
        schedule_node_work(&nd, None);
    }
}

fn proc_dec_ref_by_desc(proc: &Shared<BinderProc>, desc: u32, is_strong: bool) {
    if desc == 0 {
        return;
    }
    let node_opt: Option<Shared<BinderNode>> = {
        let mut r = proc.refs.lock_irqsave();
        let mut dec_internal_strong = false;
        let mut remove_ref = false;
        let mut node_id_rm: u64 = 0;
        let mut found_node: Option<Shared<BinderNode>> = None;
        if let Some(bref) = r.handles_by_desc.get_mut(&desc) {
            if is_strong {
                if bref.strong > 0 {
                    bref.strong -= 1;
                    if bref.strong == 0 {
                        dec_internal_strong = true;
                    }
                }
            } else if bref.weak > 0 {
                bref.weak -= 1;
            }
            if bref.strong == 0 && bref.weak == 0 {
                remove_ref = true;
                node_id_rm = bref.node.id;
            }
            found_node = Some(bref.node.clone());
        }
        if remove_ref {
            r.handles_by_desc.remove(&desc);
            if let Some(&cur_d) = r.desc_by_node.get(&node_id_rm) {
                if cur_d == desc {
                    r.desc_by_node.remove(&node_id_rm);
                }
            }
        }
        if let Some(ref nd) = found_node {
            if dec_internal_strong || remove_ref {
                let mut inner = nd.inner.lock_irqsave();
                if dec_internal_strong {
                    let cur = inner.internal_strong_refs;
                    if cur > 0 {
                        inner.internal_strong_refs = cur - 1;
                    }
                }
                if remove_ref {
                    let cur = inner.remote_refs;
                    if cur > 0 {
                        inner.remote_refs = cur - 1;
                    }
                }
            }
        }
        if dec_internal_strong || remove_ref { found_node } else { None }
    };
    if let Some(nd) = node_opt {
        schedule_node_work(&nd, None);
    }
}

fn node_dec_local_no_schedule(node: &Shared<BinderNode>, is_strong: bool) {
    if node.ptr == 0 {
        return;
    }
    let mut inner = node.inner.lock_irqsave();
    if is_strong {
        let cur = inner.local_strong_refs;
        if cur > 0 {
            inner.local_strong_refs = cur - 1;
        }
    } else {
        let cur = inner.local_weak_refs;
        if cur > 0 {
            inner.local_weak_refs = cur - 1;
        }
    }
}

fn release_target_pin(target_pin: &Option<Shared<BinderNode>>) {
    if let Some(ref tn) = target_pin {
        node_dec_local(tn, true);
    }
}

fn node_dec_local(node: &Shared<BinderNode>, is_strong: bool) {
    if node.ptr == 0 {
        return;
    }
    let changed = {
        let mut inner = node.inner.lock_irqsave();
        if is_strong {
            let cur = inner.local_strong_refs;
            if cur > 0 {
                inner.local_strong_refs = cur - 1;
                cur == 1
            } else {
                false
            }
        } else {
            let cur = inner.local_weak_refs;
            if cur > 0 {
                inner.local_weak_refs = cur - 1;
                cur == 1
            } else {
                false
            }
        }
    };
    if changed {
        schedule_node_work(node, None);
    }
}

fn release_buf_refs(proc: &Shared<BinderProc>, br: BufRefs) {
    if let Some(ref tn) = br.target {
        node_dec_local(tn, true);
    }
    let mut i: usize = 0;
    while i < br.objs.len()
        invariant 0usize <= i <= br.objs@.len(),
        decreases br.objs@.len() - i,
    {
        match &br.objs[i] {
            BufRef::LocalNode { node, is_strong } => {
                node_dec_local(node, *is_strong);
            }
            BufRef::RemoteHandle { desc, is_strong } => {
                proc_dec_ref_by_desc(proc, *desc, *is_strong);
            }
            BufRef::ArrayFd(fd) => {
                // binder_transaction_buffer_release(): only in the receiver,
                // whose descriptor it is. Without this every descriptor sent
                // over hwbinder leaked, and `dumpsys` waited for the end of
                // a pipe the audio service still held.
                let mine = match current_process() {
                    Some(p) => p.pid == proc.pid,
                    None => false,
                };
                if mine {
                    let _ = crate::syscall::close_fd(*fd);
                }
            }
        }
        i += 1;
    }
}

fn handle_node_ref_done(proc: &Shared<BinderProc>, ptr: u64, is_strong: bool) {
    let node_opt = proc.refs.lock_irqsave().nodes_by_ptr.get(&ptr).cloned();
    if let Some(node) = node_opt {
        {
            let mut inner = node.inner.lock_irqsave();
            if is_strong {
                inner.pending_strong_ref = false;
            } else {
                inner.pending_weak_ref = false;
            }
        }
        schedule_node_work(&node, None);
    }
}

fn proc_lookup_handle(proc: &Shared<BinderProc>, handle: u32) -> Option<Shared<BinderNode>> {
    if handle == 0 {
        return proc.ctx.state.lock_irqsave().context_mgr.clone();
    }
    let r = proc.refs.lock_irqsave();
    match r.handles_by_desc.get(&handle) {
        Some(bref) => Some(bref.node.clone()),
        None => None,
    }
}

fn proc_lookup_handle_pinned(proc: &Shared<BinderProc>, handle: u32, is_strong: bool) -> Option<Shared<BinderNode>> {
    if handle == 0 {
        return proc.ctx.state.lock_irqsave().context_mgr.clone();
    }
    let r = proc.refs.lock_irqsave();
    let Some(bref) = r.handles_by_desc.get(&handle) else {
        return None;
    };
    if is_strong && bref.strong == 0 {
        return None;
    }
    // A node whose owner died still resolves: a call to it is answered with
    // BR_DEAD_REPLY, and its handle can be passed on.
    let mut inner = bref.node.inner.lock_irqsave();
    if bref.node.ptr != 0 {
        if is_strong {
            if !inner.has_strong_ref && inner.internal_strong_refs == 0 && inner.local_strong_refs == 0 {
                return None;
            }
            inner.local_strong_refs = inner.local_strong_refs.saturating_add(1);
        } else {
            inner.local_weak_refs = inner.local_weak_refs.saturating_add(1);
        }
    }
    Some(bref.node.clone())
}

fn cleanup_proc_death(proc: &Shared<BinderProc>) {
    if proc.dead.swap(true) {
        return;
    }
    {
        let mut c = proc.ctx.state.lock_irqsave();
        if let Some(ref mgr) = c.context_mgr {
            if let Some(ow) = mgr.owner.upgrade() {
                if Shared::ptr_eq(&ow, proc) {
                    c.context_mgr = None;
                }
            }
        }
        c.procs.remove(&proc.pid);
    }
    let (nodes, remote_refs): (Vec<Shared<BinderNode>>, Vec<BinderRef>) = {
        let mut r = proc.refs.lock_irqsave();
        let mut v = Vec::new();
        let ks = vfs::vops::btree_keys(&r.nodes_by_ptr);
        let mut ki: usize = 0;
        while ki < ks.len()
            invariant 0usize <= ki <= ks@.len(),
            decreases ks@.len() - ki,
        {
            if let Some(n) = r.nodes_by_ptr.get(&ks[ki]) {
                v.push(n.clone());
            }
            ki += 1;
        }
        let mut rv: Vec<BinderRef> = Vec::new();
        let hks = vfs::vops::btree_keys(&r.handles_by_desc);
        let mut hi: usize = 0;
        while hi < hks.len()
            invariant 0usize <= hi <= hks@.len(),
            decreases hks@.len() - hi,
        {
            if let Some(br) = r.handles_by_desc.remove(&hks[hi]) {
                rv.push(br);
            }
            hi += 1;
        }
        r.nodes_by_ptr.clear();
        r.handles_by_desc.clear();
        r.desc_by_node.clear();
        (v, rv)
    };
    let mut ni: usize = 0;
    while ni < nodes.len()
        invariant 0usize <= ni <= nodes@.len(),
        decreases nodes@.len() - ni,
    {
        let n = &nodes[ni];
        let mut to_wake: Vec<(Shared<BinderProc>, Vec<Shared<WaitQueue>>)> = Vec::new();
        {
            let mut inner = n.inner.lock_irqsave();
            inner.dead = true;
            n.dead_fast.store(true);
            let listeners = vfs::vops::mem_replace(&mut inner.death_listeners, Vec::new());
            let mut li: usize = 0;
            while li < listeners.len()
                invariant 0usize <= li <= listeners@.len(),
                decreases listeners@.len() - li,
            {
                let (ref wp, cookie) = listeners[li];
                if let Some(lp) = wp.upgrade() {
                    if !lp.dead.load() {
                        let lwqs = {
                            let mut lq = lp.work.lock_irqsave();
                            lq.dead_notifs_inflight.insert(cookie, false);
                            lq.todo.push_back(BinderWork::DeadBinder(cookie));
                            collect_all_thread_wqs(&mut lq)
                        };
                        to_wake.push((lp, lwqs));
                    }
                }
                li += 1;
            }
        }
        let mut wi: usize = 0;
        while wi < to_wake.len()
            invariant 0usize <= wi <= to_wake@.len(),
            decreases to_wake@.len() - wi,
        {
            let (ref lp, ref lwqs) = to_wake[wi];
            wake_thread_wqs(lwqs);
            lp.hub.notify();
            wi += 1;
        }
        ni += 1;
    }
    // Release all remote node handles held by this dying process so owners receive
    // BR_RELEASE / BR_DECREFS (e.g., hwcomposer ComposerClient, media.swcodec, SurfaceFlinger).
    let mut ri: usize = 0;
    while ri < remote_refs.len()
        invariant 0usize <= ri <= remote_refs@.len(),
        decreases remote_refs@.len() - ri,
    {
        let bref = &remote_refs[ri];
        {
            let mut inner = bref.node.inner.lock_irqsave();
            if bref.strong > 0 {
                let cur = inner.internal_strong_refs;
                if cur > 0 {
                    inner.internal_strong_refs = cur - 1;
                }
            }
            {
                let cur = inner.remote_refs;
                if cur > 0 {
                    inner.remote_refs = cur - 1;
                }
            }
            let old_dl = vfs::vops::mem_replace(&mut inner.death_listeners, Vec::new());
            let mut dli: usize = 0;
            while dli < old_dl.len()
                invariant 0usize <= dli <= old_dl@.len(),
                decreases old_dl@.len() - dli,
            {
                let (ref wp, ck) = old_dl[dli];
                let keep = match wp.upgrade() {
                    Some(lp) => !Shared::ptr_eq(&lp, proc) && !lp.dead.load(),
                    None => false,
                };
                if keep {
                    inner.death_listeners.push((wp.clone(), ck));
                }
                dli += 1;
            }
        }
        schedule_node_work(&bref.node, None);
        ri += 1;
    }
    // Fail any pending sync waiters waiting on replies from this dead proc.
    let mut pending_weak_replies: Vec<(WeakShared<BinderProc>, u32)> = Vec::new();
    let mut dropped_work: Vec<BinderWork> = Vec::new();
    let (self_wqs, dropped_todo, dropped_async, dropped_busy) = {
        let mut w = proc.work.lock_irqsave();
        let tids = vfs::vops::btree_keys(&w.threads);
        let mut ti: usize = 0;
        while ti < tids.len()
            invariant 0usize <= ti <= tids@.len(),
            decreases tids@.len() - ti,
        {
            if let Some(th) = w.threads.get_mut(&tids[ti]) {
                while let Some(act) = th.txn_stack.pop()
                    decreases th.txn_stack@.len(),
                {
                    pending_weak_replies.push((act.from_proc, act.from_tid));
                }
                let mut n_td = th.todo.len();
                while n_td > 0
                    invariant 0usize <= n_td,
                    decreases n_td,
                {
                    n_td -= 1;
                    if let Some(wi) = th.todo.pop_front() {
                        if let BinderWork::Transaction { cmd, flags, ref from_proc, from_tid, .. } = wi {
                            if let Some(ref wp) = *from_proc {
                                if (cmd == BR_TRANSACTION || cmd == BR_TRANSACTION_SEC_CTX) && (flags & TF_ONE_WAY) == 0 {
                                    pending_weak_replies.push((wp.clone(), from_tid));
                                }
                            }
                        }
                        dropped_work.push(wi);
                    }
                }
            }
            ti += 1;
        }
        let mut n_wt = w.todo.len();
        while n_wt > 0
            invariant 0usize <= n_wt,
            decreases n_wt,
        {
            n_wt -= 1;
            if let Some(wi) = w.todo.pop_front() {
                if let BinderWork::Transaction { cmd, flags, ref from_proc, from_tid, .. } = wi {
                    if let Some(ref wp) = *from_proc {
                        if (cmd == BR_TRANSACTION || cmd == BR_TRANSACTION_SEC_CTX) && (flags & TF_ONE_WAY) == 0 {
                            pending_weak_replies.push((wp.clone(), from_tid));
                        }
                    }
                }
                dropped_work.push(wi);
            }
        }
        w.outstanding_txns = 0;
        let dropped_todo = vfs::vops::mem_replace(&mut w.todo, VecDeque::new());
        let dropped_async = vfs::vops::mem_replace(&mut w.async_todo, VecDeque::new());
        let dropped_busy = vfs::vops::mem_replace(&mut w.node_async_busy, BTreeMap::new());
        w.async_buf_node.clear();
        w.buf_refs.clear();
        sync_buf_meta_counts(proc, &w);
        (collect_all_thread_wqs(&mut w), dropped_todo, dropped_async, dropped_busy)
    };
    vfs::vops::drop_val(dropped_work);
    vfs::vops::drop_val(dropped_todo);
    vfs::vops::drop_val(dropped_async);
    vfs::vops::drop_val(dropped_busy);
    let mut to_wake: Vec<(Shared<BinderProc>, u32)> = Vec::new();
    let mut pwi: usize = 0;
    while pwi < pending_weak_replies.len()
        invariant 0usize <= pwi <= pending_weak_replies@.len(),
        decreases pending_weak_replies@.len() - pwi,
    {
        let (ref wp, ftid) = pending_weak_replies[pwi];
        if let Some(fp) = wp.upgrade() {
            to_wake.push((fp, ftid));
        }
        pwi += 1;
    }
    let mut wi: usize = 0;
    while wi < to_wake.len()
        invariant 0usize <= wi <= to_wake@.len(),
        decreases to_wake@.len() - wi,
    {
        let (ref fp, ftid) = to_wake[wi];
        if !fp.dead.load() {
            let fwq = {
                let mut fq = fp.work.lock_irqsave();
                push_thread_todo(&mut fq, ftid, BinderWork::DeadReply(true));
                take_thread_wq(&fq, ftid)
            };
            wake_thread_wq(fwq, false);
            fp.hub.notify();
        }
        wi += 1;
    }
    wake_thread_wqs(&self_wqs);
    proc.hub.notify();
    proc.freeze_wq.wake_all();
    {
        let mut al = proc.alloc.lock_inv();
        {
            let alr = al.borrow_mut();
            if let Some(ref f) = alr.frames {
                let sz = (f.len() as u64).saturating_mul(PAGE);
                if alr.cg_pid != 0 && sz > 0 {
                    crate::cgroup::uncharge_anon(alr.cg_pid, sz);
                }
            }
            alr.frames = None;
            proof { assert((0usize & 7usize) == 0usize) by (bit_vector); }
            alr.arena = BinderAlloc::new(0);
        }
        al.unlock();
    }
    BINDER_FILES.lock_irqsave().remove(&(proc.id as usize));
}

fn lookup_proc_by_id(id: u64) -> Option<Shared<BinderProc>> {
    let m = BINDER_FILES.lock_irqsave();
    match m.get(&(id as usize)) {
        Some(w) => w.upgrade(),
        None => None,
    }
}

fn find_idle_looper_task(proc: &Shared<BinderProc>) -> Option<(u32, Arc<Task>, BinderSchedState)> {
    let picked = {
        let q = proc.work.lock_irqsave();
        let mut best: Option<(u32, Arc<Task>)> = None;
        let wl = &q.waiting_loopers;
        let mut wi: usize = wl.len();
        while wi > 0
            invariant 0usize <= wi <= wl@.len(),
            decreases wi,
        {
            wi -= 1;
            let wtid = wl[wi];
            if let Some(th) = q.threads.get(&wtid) {
                if !th.exited
                    && th.waiting
                    && th.txn_stack.is_empty()
                    && th.outbound_sync == 0
                    && (th.looper_entered || th.looper_registered)
                {
                    if let Some(ref tk) = th.task {
                        best = Some((th.tid, tk.clone()));
                        break;
                    }
                }
            }
        }
        if best.is_none() {
            let tids = vfs::vops::btree_keys(&q.threads);
            let mut ti: usize = 0;
            while ti < tids.len()
                invariant 0usize <= ti <= tids@.len(),
                decreases tids@.len() - ti,
            {
                if let Some(th) = q.threads.get(&tids[ti]) {
                    if !th.exited && th.txn_stack.is_empty() && th.outbound_sync == 0 && (th.waiting || th.looper_entered || th.looper_registered) {
                        if let Some(ref tk) = th.task {
                            if th.waiting {
                                best = Some((th.tid, tk.clone()));
                                break;
                            }
                            if best.is_none() {
                                best = Some((th.tid, tk.clone()));
                            }
                        }
                    }
                }
                ti += 1;
            }
        }
        best
    };
    let (tid, tk) = picked?;
    let pre = sched::snapshot_task_sched(&tk);
    Some((tid, tk, pre))
}

fn deliver_reply_work_mode(caller: &Shared<BinderProc>, tid: u32, w: BinderWork, wake_mode: u8) {
    let twq = {
        let mut q = caller.work.lock_irqsave();
        push_thread_todo(&mut q, tid, w);
        if wake_mode != 0 {
            take_thread_wq(&q, tid)
        } else {
            None
        }
    };
    if wake_mode != 0 {
        wake_thread_wq(twq, wake_mode == 2);
    }
    caller.hub.notify();
}

fn deliver_reply_work(caller: &Shared<BinderProc>, tid: u32, w: BinderWork) {
    deliver_reply_work_mode(caller, tid, w, 1);
}

fn fail_txn(
    sender: &Shared<BinderProc>,
    tid: u32,
    target: &Shared<BinderProc>,
    act: &Option<BinderActiveTxn>,
    _why: u32,
) {
    deliver_reply_work_mode(sender, tid, BinderWork::FailedReply(false), 1);
    if let Some(a) = act {
        deliver_reply_work_mode(target, a.from_tid, BinderWork::FailedReply(true), 1);
    }
}

fn find_nested_target_tid(sender: &Shared<BinderProc>, tid: u32, target_proc_id: u64) -> Option<u32> {
    let mut cur_proc: Option<Shared<BinderProc>> = Some(sender.clone());
    let mut cur_tid: u32 = tid;
    let mut hop: usize = 0;
    while hop < 16usize
        invariant 0usize <= hop <= 16usize,
        decreases 16usize - hop,
    {
        hop += 1;
        let Some(cp) = cur_proc else {
            return None;
        };
        let next_step: Option<(WeakShared<BinderProc>, u32)> = {
            let cq = cp.work.lock_irqsave();
            match cq.threads.get(&cur_tid) {
                Some(th) if !th.txn_stack.is_empty() => {
                    let mut idx: usize = th.txn_stack.len();
                    let mut matched_tid: Option<u32> = None;
                    while idx > 0
                        invariant 0usize <= idx <= th.txn_stack@.len(),
                        decreases idx,
                    {
                        idx -= 1;
                        let e = &th.txn_stack[idx];
                        if e.from_proc_id == target_proc_id {
                            matched_tid = Some(e.from_tid);
                            break;
                        }
                    }
                    if let Some(mtid) = matched_tid {
                        return Some(mtid);
                    }
                    let top = &th.txn_stack[th.txn_stack.len() - 1];
                    Some((top.from_proc.clone(), top.from_tid))
                }
                _ => None,
            }
        };
        match next_step {
            Some((wp, next_tid)) => {
                cur_proc = wp.upgrade();
                cur_tid = next_tid;
            }
            None => return None,
        }
    }
    None
}

fn proc_has_work_for_tid(proc: &Shared<BinderProc>, tid: u32) -> bool {
    if proc.dead.load() {
        return true;
    }
    let q = proc.work.lock_irqsave();
    let mut can_proc = false;
    if let Some(th) = q.threads.get(&tid) {
        if th.todo.len() > 0 {
            return true;
        }
        can_proc = (th.looper_entered || th.looper_registered) && th.txn_stack.is_empty() && th.outbound_sync == 0;
    }
    if !can_proc || q.is_frozen || q.cg_frozen {
        return false;
    }
    q.todo.len() > 0
}

fn proc_prepare_wait_or_has_work(proc: &Shared<BinderProc>, tid: u32) -> bool {
    if proc.dead.load() {
        return true;
    }
    let mut q = proc.work.lock_irqsave();
    let mut can_proc = false;
    let mut is_looper_idle = false;
    if let Some(th) = q.threads.get(&tid) {
        if th.todo.len() > 0 {
            return true;
        }
        can_proc = (th.looper_entered || th.looper_registered)
            && th.txn_stack.is_empty()
            && th.outbound_sync == 0;
        is_looper_idle = th.waiting && !th.exited && can_proc;
    }
    if can_proc && !q.is_frozen && !q.cg_frozen && q.todo.len() > 0 {
        return true;
    }
    if is_looper_idle {
        push_waiting_looper(&mut q.waiting_loopers, tid);
    }
    false
}

fn process_transaction(
    sender: &Shared<BinderProc>,
    raw: &[u8],
    is_reply: bool,
    extra_buffers_size: u64,
) -> Result<(), i32> {
    if raw.len() < 64 {
        return Err(EINVAL);
    }
    let tid = current_tid();
    let target_val = r64(raw, 0);
    let cookie = r64(raw, 8);
    let code = r32(raw, 16);
    let mut flags = r32(raw, 20);
    let data_size = r64(raw, 32);
    let offsets_size = r64(raw, 40);
    let data_ptr = r64(raw, 48);
    let offsets_ptr = r64(raw, 56);

    if data_size > (BINDER_MAX_MMAP_SIZE as u64)
        || offsets_size > (BINDER_MAX_MMAP_SIZE as u64)
        || (offsets_size & 7) != 0
        || extra_buffers_size > (BINDER_MAX_MMAP_SIZE as u64)
    {
        deliver_reply_work(sender, tid, BinderWork::FailedReply(false));
        return Ok(());
    }

    let (target_proc, target_node_opt, active_reply_meta, target_pin): (
        Shared<BinderProc>,
        Option<Shared<BinderNode>>,
        Option<BinderActiveTxn>,
        Option<Shared<BinderNode>>,
    ) = if is_reply {
        let (top, wake_freeze) = {
            let mut q = sender.work.lock_irqsave();
            ensure_thread_exists(&mut q, tid);
            let popped = match q.threads.get_mut(&tid) {
                Some(th) => th.txn_stack.pop(),
                None => None,
            };
            let wf = if popped.is_some() {
                let cur_out = q.outstanding_txns;
                if cur_out > 0 {
                    q.outstanding_txns = cur_out - 1;
                    cur_out == 1
                } else {
                    false
                }
            } else {
                false
            };
            (popped, wf)
        };
        let Some(act) = top else {
            deliver_reply_work(sender, tid, BinderWork::FailedReply(false));
            return Ok(());
        };
        if wake_freeze {
            sender.freeze_wq.wake_all();
        }
        if let Some(saved) = act.saved_sched {
            if let Some(cur_tk) = current_task_arc() {
                sched::apply_binder_boost(&cur_tk, saved);
            }
        }
        let Some(tp) = act.from_proc.upgrade() else {
            deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
            return Ok(());
        };
        if tp.dead.load() {
            deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
            return Ok(());
        }
        (tp, None, Some(act), None)
    } else {
        let handle = (target_val & 0xffff_ffffu64) as u32;
        let Some(node) = proc_lookup_handle_pinned(sender, handle, true) else {
            // No context manager is a dead target; any other handle is a bad one.
            let why = if handle == 0 { BinderWork::DeadReply(false) } else { BinderWork::FailedReply(false) };
            deliver_reply_work(sender, tid, why);
            return Ok(());
        };
        let tpin = if node.ptr != 0 { Some(node.clone()) } else { None };
        let Some(tp) = node.owner.upgrade() else {
            release_target_pin(&tpin);
            deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
            return Ok(());
        };
        if tp.dead.load_relaxed() || node.dead_fast.load_relaxed() {
            release_target_pin(&tpin);
            deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
            return Ok(());
        }
        (tp, Some(node), None, tpin)
    };

    if !is_reply && crate::selinux::is_enforcing() {
        let src_ctx = crate::selinux::current_proc_ctx();
        let dst_ctx = match crate::process::find_process(target_proc.pid) {
            Some(p) => p.selinux.lock_irqsave().current.clone(),
            None => String::from("u:r:kernel:s0"),
        };
        if crate::selinux::check_binder_call(src_ctx.as_str(), dst_ctx.as_str()).is_err() {
            release_target_pin(&target_pin);
            deliver_reply_work(sender, tid, BinderWork::FailedReply(false));
            return Ok(());
        }
    }

    let accepts_fds = match &target_node_opt {
        Some(n) => (n.flags & FLAT_BINDER_FLAG_ACCEPTS_FDS) != 0,
        None => true,
    };
    let wants_secctx = match &target_node_opt {
        Some(n) => (n.flags & FLAT_BINDER_FLAG_TXN_SECURITY_CTX) != 0,
        None => false,
    };
    let min_prio = match &target_node_opt {
        Some(n) => n.flags & FLAT_BINDER_FLAG_PRIORITY_MASK,
        None => 0,
    };
    let is_oneway = !is_reply && (flags & TF_ONE_WAY) != 0;
    let clear_on_free = (flags & TF_CLEAR_BUF) != 0;

    let mut sec_buf = [0u8; 128];
    let sec_len = if wants_secctx && !is_reply {
        match crate::selinux::copy_current_proc_ctx_nul(&mut sec_buf) {
            Some(n) => n,
            None => 0usize,
        }
    } else {
        0usize
    };
    let need_sec_slow = wants_secctx && !is_reply && sec_len == 0usize;

    let (user_va, layout, deferred_fds, pending_ref_nodes, buf_obj_refs, secctx_rel_extra): (
        u64,
        BinderBufLayout,
        Vec<(usize, Shared<File>, bool)>,
        Vec<Shared<BinderNode>>,
        Vec<BufRef>,
        Option<usize>,
    ) = if offsets_size == 0 && extra_buffers_size == 0 && !need_sec_slow && data_size <= 256 {
        let ds = data_size as usize;
        let mut small_buf = [0u8; 256];
        if ds > 0 {
            if let Err(e) = copy_user_bytes(data_ptr, &mut small_buf[..ds]) {
                release_target_pin(&target_pin);
                return Err(e);
            }
        }
        if !is_reply && !is_oneway && target_proc.frozen_fast.load_relaxed() {
            let is_frz = {
                let mut tq = target_proc.work.lock_irqsave();
                if tq.is_frozen || tq.cg_frozen {
                    tq.sync_recv = true;
                    true
                } else {
                    false
                }
            };
            if is_frz {
                release_target_pin(&target_pin);
                deliver_reply_work(sender, tid, BinderWork::FrozenReply);
                return Ok(());
            }
        }
        let (frames_opt, uva, lay_res) = {
            let mut tal = target_proc.alloc.lock_inv();
            let fopt = tal.borrow().frames.clone();
            if fopt.is_none() {
                tal.unlock();
                (None, 0u64, Err(ENOENT))
            } else {
                let u = tal.borrow().user_va;
                let res = tal.borrow_mut().arena.alloc(ds, 0, sec_len, is_oneway, clear_on_free);
                tal.unlock();
                (fopt, u, res)
            }
        };
        let Some(frames) = frames_opt else {
            release_target_pin(&target_pin);
            deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
            return Ok(());
        };
        let Ok(lay) = lay_res else {
            release_target_pin(&target_pin);
            fail_txn(sender, tid, &target_proc, &active_reply_meta, 1);
            return Ok(());
        };
        if ds > 0 {
            write_frames(&frames, lay.offset, &small_buf[..ds]);
        }
        let sec_rel = if sec_len > 0 && sec_len <= sec_buf.len() {
            write_frames(&frames, lay.offset.saturating_add(lay.extra_off), &sec_buf[..sec_len]);
            Some(0usize)
        } else {
            None
        };
        (uva, lay, Vec::new(), Vec::new(), Vec::new(), sec_rel)
    } else {
    let mut payload = vfs::vops::vec_zeroed(data_size as usize);
    if data_size > 0 {
        if let Err(e) = copy_user_bytes(data_ptr, &mut payload) {
            release_target_pin(&target_pin);
            return Err(e);
        }
    }
    let n_offs = (offsets_size / 8) as usize;
    let mut offsets: Vec<u64> = Vec::with_capacity(n_offs);
    if n_offs > 0 {
        let mut off_raw = vfs::vops::vec_zeroed(offsets_size as usize);
        if let Err(e) = copy_user_bytes(offsets_ptr, &mut off_raw) {
            release_target_pin(&target_pin);
            return Err(e);
        }
        if off_raw.len() != (offsets_size as usize) {
            release_target_pin(&target_pin);
            return Err(EINVAL);
        }
        let mut oi: usize = 0;
        while oi < n_offs
            invariant
                0usize <= oi <= n_offs,
                offsets@.len() == oi,
                off_raw@.len() == offsets_size as usize,
                (offsets_size / 8) as usize == n_offs,
            decreases n_offs - oi,
        {
            offsets.push(r64(&off_raw, oi * 8));
            oi += 1;
        }
        if validate_binder_offsets(data_size as usize, &offsets).is_err() {
            release_target_pin(&target_pin);
            fail_txn(sender, tid, &target_proc, &active_reply_meta, 2);
            return Ok(());
        }
    }

    let mut deferred_fds: Vec<(usize, Shared<File>, bool)> = Vec::new();
    let mut extra_buf: Vec<u8> = Vec::new();
    let mut ptr_fixups: Vec<(usize, usize, usize)> = Vec::new(); // (obj_idx, extra_off, len)
    let mut deferred_ptr_patches: Vec<(usize, u64)> = Vec::new(); // (off_in_extra, value_u64)
    let mut pending_ref_nodes: Vec<Shared<BinderNode>> = Vec::new();
    let mut buf_obj_refs: Vec<BufRef> = Vec::new();

    let mut oi: usize = 0;
    while oi < offsets.len()
        invariant 0usize <= oi <= offsets@.len(),
        decreases offsets@.len() - oi,
    {
        let obj_off = offsets[oi] as usize;
        if obj_off > payload.len() || payload.len() - obj_off < 24 {
            release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
            fail_txn(sender, tid, &target_proc, &active_reply_meta, 3);
            return Ok(());
        }
        let ty = r32(&payload, obj_off);
        if ty == BINDER_TYPE_BINDER || ty == BINDER_TYPE_WEAK_BINDER {
            let is_strong = ty == BINDER_TYPE_BINDER;
            let nflags = r32(&payload, obj_off + 4);
            let nptr = r64(&payload, obj_off + 8);
            let ncookie = r64(&payload, obj_off + 16);
            if !Shared::ptr_eq(sender, &target_proc) {
                let node = proc_lookup_or_create_node_pinned(sender, nptr, ncookie, nflags, is_strong);
                let Some(desc) = proc_inc_ref_for_node(&target_proc, &node, is_strong) else {
                    node_dec_local(&node, is_strong);
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
                    return Ok(());
                };
                node_dec_local_no_schedule(&node, is_strong);
                buf_obj_refs.push(BufRef::RemoteHandle { desc, is_strong });
                pending_ref_nodes.push(node);
                w32(&mut payload, obj_off, if is_strong { BINDER_TYPE_HANDLE } else { BINDER_TYPE_WEAK_HANDLE });
                w32(&mut payload, obj_off + 4, nflags);
                w64(&mut payload, obj_off + 8, desc as u64);
                w64(&mut payload, obj_off + 16, 0);
            }
        } else if ty == BINDER_TYPE_HANDLE || ty == BINDER_TYPE_WEAK_HANDLE {
            let is_strong = ty == BINDER_TYPE_HANDLE;
            let nflags = r32(&payload, obj_off + 4);
            let desc = r32(&payload, obj_off + 8);
            let Some(node) = proc_lookup_handle_pinned(sender, desc, is_strong) else {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 4);
                return Ok(());
            };
            let is_self = match node.owner.upgrade() {
                Some(ow) => Shared::ptr_eq(&ow, &target_proc),
                None => false,
            };
            if is_self {
                buf_obj_refs.push(BufRef::LocalNode { node: node.clone(), is_strong });
                pending_ref_nodes.push(node.clone());
                w32(&mut payload, obj_off, if is_strong { BINDER_TYPE_BINDER } else { BINDER_TYPE_WEAK_BINDER });
                w64(&mut payload, obj_off + 8, node.ptr);
                w64(&mut payload, obj_off + 16, node.cookie);
            } else {
                let Some(ndesc) = proc_inc_ref_for_node(&target_proc, &node, is_strong) else {
                    node_dec_local(&node, is_strong);
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
                    return Ok(());
                };
                node_dec_local_no_schedule(&node, is_strong);
                buf_obj_refs.push(BufRef::RemoteHandle { desc: ndesc, is_strong });
                pending_ref_nodes.push(node);
                w32(&mut payload, obj_off + 4, nflags);
                w64(&mut payload, obj_off + 8, ndesc as u64);
                w64(&mut payload, obj_off + 16, 0);
            }
        } else if ty == BINDER_TYPE_FD {
            if !accepts_fds {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 5);
                return Ok(());
            }
            let fd = r32(&payload, obj_off + 8) as i32;
            let Ok(f) = crate::syscall::file(fd) else {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 6);
                return Ok(());
            };
            deferred_fds.push((obj_off + 8, f, false));
        } else if ty == BINDER_TYPE_PTR {
            if payload.len() < 40 || obj_off > payload.len() - 40 {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 7);
                return Ok(());
            }
            let bflags = r32(&payload, obj_off + 4);
            let ubuf = r64(&payload, obj_off + 8);
            let blen_u64 = r64(&payload, obj_off + 16);
            if blen_u64 > (BINDER_MAX_MMAP_SIZE as u64) {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 8);
                return Ok(());
            }
            let blen = blen_u64 as usize;
            let cur_off = match binder_align8(extra_buf.len()) {
                Some(v) => v,
                None => {
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    fail_txn(sender, tid, &target_proc, &active_reply_meta, 9);
                    return Ok(());
                }
            };
            while extra_buf.len() < cur_off
                decreases cur_off.saturating_sub(extra_buf.len()),
            {
                extra_buf.push(0);
            }
            let new_end = match cur_off.checked_add(blen) {
                Some(v) if (v as u64) <= extra_buffers_size => v,
                _ => {
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    fail_txn(sender, tid, &target_proc, &active_reply_meta, 10);
                    return Ok(());
                }
            };
            let mut seg = vfs::vops::vec_zeroed(blen);
            if blen > 0 {
                if let Err(e) = copy_user_bytes(ubuf, &mut seg) {
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    return Err(e);
                }
            }
            vfs::vops::vec_extend_from_slice(&mut extra_buf, &seg);
            ptr_fixups.push((oi, cur_off, blen));
            if (bflags & BINDER_BUFFER_FLAG_HAS_PARENT) != 0 {
                let parent_idx = r64(&payload, obj_off + 24) as usize;
                let parent_off = r64(&payload, obj_off + 32) as usize;
                let mut found_p: Option<(usize, usize)> = None;
                let mut pfi: usize = 0;
                while pfi < ptr_fixups.len()
                    invariant 0usize <= pfi <= ptr_fixups@.len(),
                    decreases ptr_fixups@.len() - pfi,
                {
                    if ptr_fixups[pfi].0 == parent_idx {
                        found_p = Some((ptr_fixups[pfi].1, ptr_fixups[pfi].2));
                        break;
                    }
                    pfi += 1;
                }
                if let Some((poff, plen)) = found_p {
                    if let Some(end_p) = parent_off.checked_add(8) {
                        if let Some(patch_off) = poff.checked_add(parent_off) {
                            if end_p <= plen && new_end <= extra_buf.len() {
                                deferred_ptr_patches.push((patch_off, cur_off as u64));
                            }
                        }
                    }
                }
            }
        } else if ty == BINDER_TYPE_FDA {
            if !accepts_fds || payload.len() < 32 || obj_off > payload.len() - 32 {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 11);
                return Ok(());
            }
            let num_fds = r64(&payload, obj_off + 8) as usize;
            let parent_idx = r64(&payload, obj_off + 16) as usize;
            let parent_off = r64(&payload, obj_off + 24) as usize;
            let mut found_p: Option<(usize, usize)> = None;
            let mut pfi: usize = 0;
            while pfi < ptr_fixups.len()
                invariant 0usize <= pfi <= ptr_fixups@.len(),
                decreases ptr_fixups@.len() - pfi,
            {
                if ptr_fixups[pfi].0 == parent_idx {
                    found_p = Some((ptr_fixups[pfi].1, ptr_fixups[pfi].2));
                    break;
                }
                pfi += 1;
            }
            let Some((poff, plen)) = found_p else {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 12);
                return Ok(());
            };
            let Some(fda_bytes) = num_fds.checked_mul(4) else {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 13);
                return Ok(());
            };
            let fda_ok = match parent_off.checked_add(fda_bytes) {
                Some(e) => e <= plen,
                None => false,
            };
            let base_off = match poff.checked_add(parent_off) {
                Some(b) => b,
                None => {
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    fail_txn(sender, tid, &target_proc, &active_reply_meta, 14);
                    return Ok(());
                }
            };
            let _end_extra = match base_off.checked_add(fda_bytes) {
                Some(e) if e <= extra_buf.len() && e <= BINDER_MAX_MMAP_SIZE => e,
                _ => {
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    fail_txn(sender, tid, &target_proc, &active_reply_meta, 15);
                    return Ok(());
                }
            };
            if !fda_ok || fda_bytes / 4 != num_fds {
                release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                fail_txn(sender, tid, &target_proc, &active_reply_meta, 16);
                return Ok(());
            }
            let mut fdi: usize = 0;
            while fdi < num_fds
                invariant
                    0usize <= fdi <= num_fds,
                    fda_bytes == num_fds * 4,
                    base_off + fda_bytes == _end_extra,
                    _end_extra <= extra_buf@.len(),
                    _end_extra <= BINDER_MAX_MMAP_SIZE,
                decreases num_fds - fdi,
            {
                let e_off = base_off + fdi * 4;
                let fd = r32(&extra_buf, e_off) as i32;
                let Ok(f) = crate::syscall::file(fd) else {
                    release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
                    fail_txn(sender, tid, &target_proc, &active_reply_meta, 17);
                    return Ok(());
                };
                // Negative sentinel offset encodes extra-area offset: handle below cleanly!
                deferred_fds.push((usize::MAX / 2 + e_off, f, true));
                fdi += 1;
            }
        }
        oi += 1;
    }

    let secctx_rel_extra = if wants_secctx && !is_reply {
        let aligned = match binder_align8(extra_buf.len()) {
            Some(v) => v,
            None => extra_buf.len(),
        };
        while extra_buf.len() < aligned
            decreases aligned.saturating_sub(extra_buf.len()),
        {
            extra_buf.push(0);
        }
        let sb = binder_sender_sec_ctx_bytes();
        let soff = extra_buf.len();
        vfs::vops::vec_extend_from_slice(&mut extra_buf, &sb);
        Some(soff)
    } else {
        None
    };

    // Check frozen status BEFORE allocating in target buffer.
    if !is_reply && !is_oneway && target_proc.frozen_fast.load_relaxed() {
        let is_frz = {
            let mut tq = target_proc.work.lock_irqsave();
            if tq.is_frozen || tq.cg_frozen {
                tq.sync_recv = true;
                true
            } else {
                false
            }
        };
        if is_frz {
            release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
            deliver_reply_work(sender, tid, BinderWork::FrozenReply);
            return Ok(());
        }
    }

    // Re-pack offsets bytes after rewriting object structs in `payload`.
    let mut off_bytes = vfs::vops::vec_zeroed(offsets_size as usize);
    let mut oki: usize = 0;
    while oki < offsets.len()
        invariant
            0usize <= oki <= offsets@.len(),
            off_bytes@.len() == (offsets_size as usize),
        decreases offsets@.len() - oki,
    {
        if oki <= BINDER_MAX_MMAP_SIZE / 8 && oki * 8 + 8 <= off_bytes.len() {
            w64(&mut off_bytes, oki * 8, offsets[oki]);
        }
        oki += 1;
    }

    // 1-copy allocate and write directly into target's mmap frames.
    let (uva_slow, lay_slow) = {
        let (frames_opt, uva, lay_res) = {
            let mut tal = target_proc.alloc.lock_inv();
            let fopt = tal.borrow().frames.clone();
            if fopt.is_none() {
                tal.unlock();
                (None, 0u64, Err(ENOENT))
            } else {
                let u = tal.borrow().user_va;
                let res = tal.borrow_mut().arena.alloc(
                    payload.len(),
                    off_bytes.len(),
                    extra_buf.len(),
                    is_oneway,
                    clear_on_free,
                );
                tal.unlock();
                (fopt, u, res)
            }
        };
        let Some(frames) = frames_opt else {
            release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
            deliver_reply_work(sender, tid, BinderWork::DeadReply(false));
            return Ok(());
        };
        let Ok(lay) = lay_res else {
            release_buf_refs(&target_proc, BufRefs { target: target_pin, objs: buf_obj_refs });
            fail_txn(sender, tid, &target_proc, &active_reply_meta, 18);
            return Ok(());
        };
        // Patch BINDER_TYPE_PTR and parent-child pointer offsets with final target UVA!
        let mut pfi: usize = 0;
        while pfi < ptr_fixups.len()
            invariant 0usize <= pfi <= ptr_fixups@.len(),
            decreases ptr_fixups@.len() - pfi,
        {
            let (obj_idx, e_off, _len) = ptr_fixups[pfi];
            if obj_idx < offsets.len() {
                let obj_off = offsets[obj_idx] as usize;
                let base_rel = lay.offset.saturating_add(lay.extra_off).saturating_add(e_off);
                let tptr = uva.wrapping_add(base_rel as u64);
                if payload.len() >= 16 && obj_off <= payload.len() - 16 {
                    w64(&mut payload, obj_off + 8, tptr);
                }
            }
            pfi += 1;
        }
        let mut dpi: usize = 0;
        while dpi < deferred_ptr_patches.len()
            invariant 0usize <= dpi <= deferred_ptr_patches@.len(),
            decreases deferred_ptr_patches@.len() - dpi,
        {
            let (ext_pos, child_rel) = deferred_ptr_patches[dpi];
            if extra_buf.len() >= 8 && ext_pos <= extra_buf.len() - 8 {
                let base_rel = lay.offset.saturating_add(lay.extra_off);
                let cptr = uva.wrapping_add(base_rel as u64).wrapping_add(child_rel);
                w64(&mut extra_buf, ext_pos, cptr);
            }
            dpi += 1;
        }
        // Normalize deferred_fds extra offsets to relative offsets within the buffer!
        let mut fpi: usize = 0;
        while fpi < deferred_fds.len()
            invariant 0usize <= fpi <= deferred_fds@.len(),
            decreases deferred_fds@.len() - fpi,
        {
            let old_o = deferred_fds[fpi].0;
            if old_o >= usize::MAX / 2 {
                let rel_extra = old_o - usize::MAX / 2;
                deferred_fds[fpi].0 = lay.extra_off.saturating_add(rel_extra);
            }
            fpi += 1;
        }

        write_frames(&frames, lay.offset, &payload);
        if !off_bytes.is_empty() {
            write_frames(&frames, lay.offset + lay.offsets_off, &off_bytes);
        }
        if !extra_buf.is_empty() {
            write_frames(&frames, lay.offset + lay.extra_off, &extra_buf);
        }
        (uva, lay)
    };
        (uva_slow, lay_slow, deferred_fds, pending_ref_nodes, buf_obj_refs, secctx_rel_extra)
    };

    let _ = user_va;
    let debug_id = NEXT_BINDER_TXN_ID.fetch_add(1);
    crate::trace::on_binder_transaction(debug_id, target_proc.pid as i32);
    crate::trace::on_ipc_causal(true, "binder", debug_id as u64, target_proc.pid, data_size);

    let caller_sched = if !is_reply && !is_oneway {
        let ct = sched::current();
        if min_prio != 0
            || ct.policy.load_relaxed() != 0
            || ct.pi_prio.load_relaxed() != 0
            || ct.nice.load_relaxed() < 0
            || ct.uclamp_min.load_relaxed() > 0
            || ct.uclamp_max.load_relaxed() < 1024
            || (crate::cgroup::UCLAMP_ACTIVE.load_relaxed()
                && crate::cgroup::cg_has_uclamp(crate::sched::current_cg_v2_raw()))
        {
            match current_task_arc() {
                Some(cta) => Some(sched::snapshot_task_sched(&cta)),
                None => None,
            }
        } else {
            None
        }
    } else {
        None
    };

    // Emit any newly created node ref work to node owners before queueing txn.
    // Deliver self-owned ref work to sender's current thread todo before
    // BR_TRANSACTION_COMPLETE so non-looper callers retain strong refs before
    // dropping temporary BBinder objects.
    let mut rci: usize = 0;
    while rci < pending_ref_nodes.len()
        invariant 0usize <= rci <= pending_ref_nodes@.len(),
        decreases pending_ref_nodes@.len() - rci,
    {
        let nd = &pending_ref_nodes[rci];
        let is_sender_owner = match nd.owner.upgrade() {
            Some(ow) => Shared::ptr_eq(&ow, sender),
            None => false,
        };
        schedule_node_work(nd, if is_sender_owner { Some(tid) } else { None });
        rci += 1;
    }

    let buf_refs = BufRefs { target: target_pin, objs: buf_obj_refs };

    // Record BR_TRANSACTION_COMPLETE and outbound_sync on `sender` BEFORE exposing
    // `txn_work` to `target_proc`, and read whether `txn_stack` is non-empty in
    // the same lock acquisition so non-nested calls skip `find_nested_target_tid`.
    let nested_target_tid = if !is_reply {
        let has_txn_stack = {
            let mut sq = sender.work.lock_irqsave();
            ensure_thread_exists(&mut sq, tid);
            let mut hts = false;
            if let Some(th) = sq.threads.get_mut(&tid) {
                if !is_oneway {
                    th.outbound_sync = th.outbound_sync.saturating_add(1);
                }
                th.todo.push_back(BinderWork::Complete);
                hts = !th.txn_stack.is_empty();
            }
            hts
        };
        if !is_oneway && has_txn_stack {
            find_nested_target_tid(sender, tid, target_proc.id)
        } else {
            None
        }
    } else {
        None
    };

    // Apply Verus-verified PI + uclamp boost BEFORE waking an idle target thread!
    let mut pre_boosted_tid: u32 = 0;
    let mut saved_pre_boost: Option<BinderSchedState> = None;
    if nested_target_tid.is_none() && !target_proc.frozen_fast.load_relaxed() {
        if let Some(cs) = caller_sched {
            if min_prio != 0
                || cs.policy != 0
                || cs.pi_prio != 0
                || cs.nice < 0
                || cs.uclamp_min > 0
                || cs.uclamp_max < crate::sched::UCLAMP_MAX_VAL
            {
                if let Some((btid, btask, pre)) = find_idle_looper_task(&target_proc) {
                    let boosted = compute_binder_inherited_boost(cs, pre, min_prio, true);
                    sched::apply_binder_boost(&btask, boosted);
                    pre_boosted_tid = btid;
                    saved_pre_boost = Some(pre);
                }
            }
        }
    }

    if let Some(ref node) = target_node_opt {
        if (node.flags & FLAT_BINDER_FLAG_ACCEPTS_FDS) == 0 {
            flags &= !TF_ACCEPT_FDS;
        }
    } else if !is_reply {
        // never reached
    }

    let secctx_abs_off = match secctx_rel_extra {
        Some(ro) => Some(layout.offset.saturating_add(layout.extra_off).saturating_add(ro)),
        None => None,
    };

    let mut txn_work: Option<BinderWork> = Some(BinderWork::Transaction {
        cmd: if is_reply {
            BR_REPLY
        } else if wants_secctx {
            BR_TRANSACTION_SEC_CTX
        } else {
            BR_TRANSACTION
        },
        target_ptr: match &target_node_opt {
            Some(n) => n.ptr,
            None => 0,
        },
        target_cookie: match &target_node_opt {
            Some(n) => n.cookie,
            None => cookie,
        },
        code,
        flags,
        sender_pid: if is_oneway { 0 } else { sender.pid as i32 },
        sender_euid: sender.uid,
        data_size,
        offsets_size,
        buf_off: layout.offset,
        offsets_off: layout.offset + layout.offsets_off,
        secctx_off: secctx_abs_off,
        from_proc: if !is_reply && !is_oneway {
            Some(Shared::downgrade(sender))
        } else {
            None
        },
        from_tid: tid,
        min_priority: min_prio,
        sender_sched: caller_sched,
        deferred_fds,
        debug_id,
        pre_boosted_tid,
        saved_pre_boost,
    });

    if is_reply {
        let reply_tid = match active_reply_meta {
            Some(a) => a.from_tid,
            None => 0,
        };
        deliver_reply_work_mode(sender, tid, BinderWork::Complete, 0);
        let (dead_buf_refs, reply_wq): (Option<BufRefs>, Option<Shared<WaitQueue>>) = {
            let mut tq = target_proc.work.lock_irqsave();
            if target_proc.dead.load() {
                (Some(buf_refs), None)
            } else {
                if buf_refs.target.is_some() || !buf_refs.objs.is_empty() {
                    tq.buf_refs.insert(layout.offset, buf_refs);
                    sync_buf_meta_counts(&target_proc, &tq);
                }
                if let Some(tw) = txn_work.take() {
                    push_thread_todo(&mut tq, reply_tid, tw);
                }
                (None, take_thread_wq(&tq, reply_tid))
            }
        };
        vfs::vops::drop_val(txn_work);
        if let Some(br) = dead_buf_refs {
            release_buf_refs(&target_proc, br);
            let mut tal = target_proc.alloc.lock_inv();
            let _ = tal.borrow_mut().arena.free(layout.offset);
            tal.unlock();
        } else {
            wake_thread_wq(reply_wq, true);
            target_proc.hub.notify();
        }
    } else {
        let target_node_id: u64 = match &target_node_opt {
            Some(n) => n.id,
            None => 0,
        };
        let (queued_state, rejected_buf_refs, wake_wq): (u8, Option<BufRefs>, Option<Shared<WaitQueue>>) = {
            let mut tq = target_proc.work.lock_irqsave();
            if target_proc.dead.load() {
                (4u8, Some(buf_refs), None) // target died after initial check
            } else if is_oneway {
                let is_frz = tq.is_frozen || tq.cg_frozen;
                if is_frz {
                    tq.async_recv = true;
                }
                let had_buf_refs = buf_refs.target.is_some() || !buf_refs.objs.is_empty();
                if had_buf_refs {
                    tq.buf_refs.insert(layout.offset, buf_refs);
                }
                let (pushed_live, inserted_abn) = if let Some(dq) = tq.node_async_busy.get_mut(&target_node_id) {
                    if let Some(tw) = txn_work.take() {
                        dq.push_back(tw);
                    }
                    (false, false)
                } else {
                    tq.node_async_busy.insert(target_node_id, VecDeque::new());
                    tq.async_buf_node.insert(layout.offset, target_node_id);
                    if is_frz {
                        if let Some(tw) = txn_work.take() {
                            tq.async_todo.push_back(tw);
                        }
                        (false, true)
                    } else {
                        if let Some(tw) = txn_work.take() {
                            tq.todo.push_back(tw);
                        }
                        (true, true)
                    }
                };
                if had_buf_refs || inserted_abn {
                    sync_buf_meta_counts(&target_proc, &tq);
                }
                if is_frz {
                    (1u8, None, None) // oneway deferred while frozen
                } else if pushed_live {
                    let wwq = pop_one_looper_wq(&mut tq);
                    (0u8, None, wwq) // queued live in todo
                } else {
                    (3u8, None, None) // queued behind active per-node async txn
                }
            } else if tq.is_frozen || tq.cg_frozen {
                tq.sync_recv = true;
                (2u8, Some(buf_refs), None) // sync rejected because frozen
            } else {
                if buf_refs.target.is_some() || !buf_refs.objs.is_empty() {
                    tq.buf_refs.insert(layout.offset, buf_refs);
                    sync_buf_meta_counts(&target_proc, &tq);
                }
                tq.outstanding_txns = tq.outstanding_txns.saturating_add(1);
                let wwq = if let Some(ttid) = nested_target_tid {
                    if let Some(tw) = txn_work.take() {
                        push_thread_todo(&mut tq, ttid, tw);
                    }
                    take_thread_wq(&tq, ttid)
                } else {
                    if let Some(tw) = txn_work.take() {
                        tq.todo.push_back(tw);
                    }
                    pop_one_looper_wq(&mut tq)
                };
                (0u8, None, wwq) // queued live
            }
        };
        vfs::vops::drop_val(txn_work);
        if queued_state == 4u8 || queued_state == 2u8 {
            if let Some(br) = rejected_buf_refs {
                release_buf_refs(&target_proc, br);
            }
            {
                let mut tal = target_proc.alloc.lock_inv();
                let _ = tal.borrow_mut().arena.free(layout.offset);
                tal.unlock();
            }
            let popped_sender_work = {
                let mut sq = sender.work.lock_irqsave();
                if let Some(th) = sq.threads.get_mut(&tid) {
                    let pw = th.todo.pop_back();
                    if !is_oneway && th.outbound_sync > 0 {
                        th.outbound_sync -= 1;
                    }
                    pw
                } else {
                    None
                }
            };
            vfs::vops::drop_val(popped_sender_work);
            let rw = if queued_state == 4u8 {
                BinderWork::DeadReply(false)
            } else {
                BinderWork::FrozenReply
            };
            deliver_reply_work(sender, tid, rw);
            return Ok(());
        }
        if queued_state == 1u8 {
            let popped_sender_work = {
                let mut sq = sender.work.lock_irqsave();
                if let Some(th) = sq.threads.get_mut(&tid) {
                    th.todo.pop_back()
                } else {
                    None
                }
            };
            vfs::vops::drop_val(popped_sender_work);
            deliver_reply_work(sender, tid, BinderWork::PendingFrozen);
            return Ok(());
        }
        sender.hub.notify();
        if queued_state == 0u8 {
            wake_thread_wq(wake_wq, !is_oneway);
            target_proc.hub.notify();
        }
    }
    Ok(())
}

fn process_write_slice(proc: &Shared<BinderProc>, tid: u32, kbuf: &[u8]) -> Result<u64, i32> {
    let mut consumed: usize = 0;
    while kbuf.len() - consumed >= 4
        invariant 0usize <= consumed <= kbuf@.len(),
        decreases kbuf@.len() - consumed,
    {
        let cmd = r32(&kbuf, consumed);
        consumed += 4;
        if cmd == BC_TRANSACTION || cmd == BC_REPLY {
            if kbuf.len() - consumed < 64 { return Err(EINVAL); }
            process_transaction(proc, &kbuf[consumed..consumed + 64], cmd == BC_REPLY, 0)?;
            consumed += 64;
        } else if cmd == BC_TRANSACTION_SG || cmd == BC_REPLY_SG {
            if kbuf.len() - consumed < 72 { return Err(EINVAL); }
            let extra_sz = r64(&kbuf, consumed + 64);
            process_transaction(proc, &kbuf[consumed..consumed + 64], cmd == BC_REPLY_SG, extra_sz)?;
            consumed += 72;
        } else if cmd == BC_FREE_BUFFER {
            if kbuf.len() - consumed < 8 { return Err(EINVAL); }
            let uptr = r64(&kbuf, consumed);
            consumed += 8;
            let (wake_next, wake_wq, freed_refs): (bool, Option<Shared<WaitQueue>>, Option<BufRefs>) = {
                let mut al = proc.alloc.lock_inv();
                let uva = al.borrow().user_va;
                let fopt = al.borrow().frames.clone();
                let res = if uptr >= uva {
                    let off = (uptr - uva) as usize;
                    al.borrow_mut().arena.free(off)
                } else {
                    Err(EINVAL)
                };
                let triple = if let Ok((free_off, total_len, clear)) = res {
                    if clear {
                        if let Some(ref f) = fopt {
                            zero_frames(f, free_off, total_len);
                        }
                    }
                    let (wk, wwq, frefs) = if proc.buf_refs_len.load() == 0 && proc.async_buf_len.load() == 0 {
                        (false, None, None)
                    } else {
                        // Remove buf_refs & async_buf_node BEFORE unlocking `proc.alloc`
                        // so another CPU cannot allocate `free_off` and have its BufRefs
                        // clobbered or prematurely released!
                        let mut q = proc.work.lock_irqsave();
                        let frefs = q.buf_refs.remove(&free_off);
                        let (wk, wwq) = if let Some(nid) = q.async_buf_node.remove(&free_off) {
                            let mut next_opt: Option<BinderWork> = None;
                            if let Some(dq) = q.node_async_busy.get_mut(&nid) {
                                next_opt = dq.pop_front();
                            }
                            match next_opt {
                                Some(nw) => {
                                    let next_off = match &nw {
                                        BinderWork::Transaction { buf_off, .. } => *buf_off,
                                        _ => 0usize,
                                    };
                                    q.async_buf_node.insert(next_off, nid);
                                    if q.is_frozen || q.cg_frozen {
                                        q.async_todo.push_back(nw);
                                        (false, None)
                                    } else {
                                        q.todo.push_back(nw);
                                        (true, pop_one_looper_wq(&mut q))
                                    }
                                }
                                None => {
                                    q.node_async_busy.remove(&nid);
                                    (false, None)
                                }
                            }
                        } else {
                            (false, None)
                        };
                        sync_buf_meta_counts(proc, &q);
                        (wk, wwq, frefs)
                    };
                    (wk, wwq, frefs)
                } else {
                    (false, None, None)
                };
                al.unlock();
                triple
            };
            if let Some(br) = freed_refs {
                release_buf_refs(proc, br);
            }
            if wake_next {
                wake_thread_wq(wake_wq, false);
                proc.hub.notify();
            }
        } else if cmd == BC_INCREFS || cmd == BC_ACQUIRE || cmd == BC_RELEASE || cmd == BC_DECREFS {
            if kbuf.len() - consumed < 4 { return Err(EINVAL); }
            let handle = r32(&kbuf, consumed);
            consumed += 4;
            if cmd == BC_INCREFS {
                proc_inc_ref_by_desc(proc, handle, false);
            } else if cmd == BC_ACQUIRE {
                proc_inc_ref_by_desc(proc, handle, true);
            } else if cmd == BC_RELEASE {
                proc_dec_ref_by_desc(proc, handle, true);
            } else {
                proc_dec_ref_by_desc(proc, handle, false);
            }
        } else if cmd == BC_INCREFS_DONE || cmd == BC_ACQUIRE_DONE {
            if kbuf.len() - consumed < 16 { return Err(EINVAL); }
            let ptr = r64(&kbuf, consumed);
            consumed += 16;
            handle_node_ref_done(proc, ptr, cmd == BC_ACQUIRE_DONE);
        } else if cmd == BC_ENTER_LOOPER || cmd == BC_REGISTER_LOOPER || cmd == BC_EXIT_LOOPER {
            let (wake_looper, exit_relay) = {
                let mut q = proc.work.lock_irqsave();
                ensure_thread_exists(&mut q, tid);
                let cur_req = q.requested_threads;
                if cmd == BC_REGISTER_LOOPER && cur_req > 0 {
                    q.requested_threads = cur_req - 1;
                }
                let mut reg_delta: i32 = 0;
                if let Some(th) = q.threads.get_mut(&tid) {
                    if cmd == BC_ENTER_LOOPER {
                        if th.exited && th.looper_registered {
                            reg_delta = 1;
                        }
                        th.looper_entered = true;
                        th.exited = false;
                    }
                    if cmd == BC_REGISTER_LOOPER {
                        if !th.looper_registered || th.exited {
                            reg_delta = 1;
                        }
                        th.looper_registered = true;
                        th.exited = false;
                    }
                    if cmd == BC_EXIT_LOOPER {
                        if !th.exited && th.looper_registered {
                            reg_delta = -1;
                        }
                        th.exited = true;
                    }
                }
                let cur_rl = q.reg_loopers;
                if reg_delta > 0 {
                    q.reg_loopers = cur_rl.saturating_add(1);
                } else if reg_delta < 0 && cur_rl > 0 {
                    q.reg_loopers = cur_rl - 1;
                }
                if cmd == BC_EXIT_LOOPER {
                    remove_waiting_looper(&mut q.waiting_loopers, tid);
                }
                let er = if cmd == BC_EXIT_LOOPER && !q.is_frozen && !q.cg_frozen && q.todo.len() > 0 {
                    pop_one_looper_wq(&mut q)
                } else {
                    None
                };
                let wl = (cmd == BC_ENTER_LOOPER || cmd == BC_REGISTER_LOOPER) && !q.is_frozen && !q.cg_frozen && q.todo.len() > 0;
                (wl, er)
            };
            wake_thread_wq(exit_relay, false);
            if wake_looper {
                proc.hub.notify();
            }
        } else if cmd == BC_REQUEST_DEATH_NOTIFICATION || cmd == BC_CLEAR_DEATH_NOTIFICATION {
            // packed struct binder_handle_cookie: handle @ 0 (4B), cookie @ 4 (8B) = 12 bytes
            if kbuf.len() - consumed < 12 { return Err(EINVAL); }
            let handle = r32(&kbuf, consumed);
            let cookie = r64(&kbuf, consumed + 4);
            consumed += 12;
            if let Some(node) = proc_lookup_handle(proc, handle) {
                let mut wake_wq: Option<Shared<WaitQueue>> = None;
                {
                    let mut inner = node.inner.lock_irqsave();
                    if cmd == BC_REQUEST_DEATH_NOTIFICATION {
                        if inner.dead {
                            let mut q = proc.work.lock_irqsave();
                            q.dead_notifs_inflight.insert(cookie, false);
                            q.todo.push_back(BinderWork::DeadBinder(cookie));
                            wake_wq = pop_one_looper_wq(&mut q);
                        } else {
                            inner.death_listeners.push((Shared::downgrade(proc), cookie));
                        }
                    } else {
                        let mut removed_from_node = false;
                        let dls = &mut inner.death_listeners;
                        let mut di: usize = 0;
                        while di < dls.len()
                            invariant 0usize <= di <= dls@.len(),
                            decreases dls@.len() - di,
                        {
                            if let Some(lp) = dls[di].0.upgrade() {
                                if Shared::ptr_eq(&lp, proc) && dls[di].1 == cookie {
                                    dls.remove(di);
                                    removed_from_node = true;
                                    break;
                                }
                            }
                            di += 1;
                        }
                        let mut q = proc.work.lock_irqsave();
                        if removed_from_node {
                            push_thread_todo(&mut q, tid, BinderWork::ClearDeathDone(cookie));
                            wake_wq = take_thread_wq(&q, tid);
                        } else if q.dead_notifs_inflight.contains_key(&cookie) {
                            if cancel_queued_dead_binder(&mut q, cookie) {
                                q.dead_notifs_inflight.remove(&cookie);
                                push_thread_todo(&mut q, tid, BinderWork::ClearDeathDone(cookie));
                                wake_wq = take_thread_wq(&q, tid);
                            } else {
                                q.dead_notifs_inflight.insert(cookie, true);
                            }
                        } else {
                            push_thread_todo(&mut q, tid, BinderWork::ClearDeathDone(cookie));
                            wake_wq = take_thread_wq(&q, tid);
                        }
                    }
                }
                if let Some(w) = wake_wq {
                    w.wake_all();
                }
                proc.hub.notify();
            }
        } else if cmd == BC_DEAD_BINDER_DONE {
            if kbuf.len() - consumed < 8 { return Err(EINVAL); }
            let cookie = r64(&kbuf, consumed);
            consumed += 8;
            let wake_wq = {
                let mut q = proc.work.lock_irqsave();
                let need_clear = match q.dead_notifs_inflight.remove(&cookie) {
                    Some(v) => v,
                    None => false,
                };
                if need_clear {
                    push_thread_todo(&mut q, tid, BinderWork::ClearDeathDone(cookie));
                    take_thread_wq(&q, tid)
                } else {
                    None
                }
            };
            if let Some(w) = wake_wq {
                w.wake_all();
                proc.hub.notify();
            }
        } else {
            return Err(EINVAL);
        }
    }
    Ok(consumed as u64)
}

fn process_write_buffer(proc: &Shared<BinderProc>, ubuf: u64, size: u64) -> Result<u64, i32> {
    if size == 0 {
        return Ok(0);
    }
    if size > (BINDER_MAX_MMAP_SIZE as u64) {
        return Err(EINVAL);
    }
    let tid = current_tid();
    if size <= 128u64 {
        let sz = size as usize;
        let mut sbuf = [0u8; 128];
        copy_user_bytes(ubuf, &mut sbuf[..sz])?;
        return process_write_slice(proc, tid, &sbuf[..sz]);
    }
    let mut kbuf = vfs::vops::vec_zeroed(size as usize);
    copy_user_bytes(ubuf, &mut kbuf)?;
    process_write_slice(proc, tid, &kbuf)
}

struct BinderOutBuf {
    stack: [u8; 256],
    slen: usize,
    heap: Vec<u8>,
    spilled: bool,
}

impl BinderOutBuf {
    fn new() -> (res: Self)
        ensures
            !res.spilled,
            res.slen == 0usize,
            res.heap@.len() == 0usize,
    {
        BinderOutBuf { stack: [0u8; 256], slen: 0, heap: Vec::new(), spilled: false }
    }

    #[verifier::inline]
    spec fn wf(&self) -> bool {
        self.slen <= 256usize
    }

    #[verifier::inline]
    spec fn spec_len(&self) -> nat {
        if self.spilled { self.heap@.len() } else { self.slen as nat }
    }

    fn len(&self) -> (res: usize)
        requires self.wf(),
        ensures res as nat == self.spec_len(),
    {
        if self.spilled { self.heap.len() } else { self.slen }
    }

    fn is_empty(&self) -> (res: bool)
        requires self.wf(),
        ensures res == (self.spec_len() == 0),
    {
        self.len() == 0usize
    }

    fn push_bytes(&mut self, src: &[u8])
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if !self.spilled {
            if src.len() <= 256usize && self.slen <= 256usize - src.len() {
                vfs::vops::slice_copy(&mut self.stack[self.slen..self.slen + src.len()], src);
                self.slen += src.len();
                return;
            }
            self.heap = Vec::with_capacity(self.slen.saturating_add(src.len()).saturating_add(64));
            vfs::vops::vec_extend_from_slice(&mut self.heap, &self.stack[..self.slen]);
            self.spilled = true;
        }
        vfs::vops::vec_extend_from_slice(&mut self.heap, src);
    }

    fn push_u32_le(&mut self, v: u32)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut b = [0u8; 4];
        w32(&mut b, 0, v);
        self.push_bytes(&b);
    }

    fn push_u64_le(&mut self, v: u64)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut b = [0u8; 8];
        w64(&mut b, 0, v);
        self.push_bytes(&b);
    }

    fn as_slice(&self) -> &[u8]
        requires self.wf(),
    {
        if self.spilled { self.heap.as_slice() } else { &self.stack[..self.slen] }
    }
}

/// Whether a read may take work queued for the whole process, as Linux's
/// binder_available_for_proc_work_ilocked() decides it: once, before the read
/// takes anything. A thread with work of its own is in the middle of a call. A
/// request added behind that call's BR_TRANSACTION_COMPLETE would run at the
/// thread's next binder call, under whatever locks it holds by then.
fn read_takes_proc_work(looper: bool, stack: usize, outbound_sync: usize, own_work: usize) -> (r: bool)
    ensures
        r <==> looper && stack == 0 && outbound_sync == 0 && own_work == 0,
{
    looper && stack == 0 && outbound_sync == 0 && own_work == 0
}

fn process_read_buffer(
    proc: &Shared<BinderProc>,
    ubuf: u64,
    read_size: u64,
    read_consumed: u64,
    nonblock: bool,
) -> Result<u64, i32> {
    if read_consumed >= read_size {
        return Ok(read_consumed);
    }
    let tid = current_tid();
    let max_bytes = (read_size - read_consumed) as usize;
    let mut out = BinderOutBuf::new();
    let mut put_noop = read_consumed == 0;
    if put_noop && max_bytes >= 4 {
        out.push_u32_le(BR_NOOP);
        put_noop = false;
    }
    let _ = put_noop;

    let mut wait_iter: usize = 0;
    while wait_iter < 65536usize
        invariant
            0usize <= wait_iter <= 65536usize,
            out.wf(),
        decreases 65536usize - wait_iter,
    {
        wait_iter += 1;
        let mut got_any = false;
        let mut todo_empty = false;
        let mut did_relay = false;
        let mut sleep_wq: Option<Shared<WaitQueue>> = None;
        let mut takes_proc = false;
        let mut batch: usize = 0;
        while batch < 256usize
            invariant
                0usize <= batch <= 256usize,
                out.wf(),
            decreases 256usize - batch,
        {
            batch += 1;
            if max_bytes < out.len() || max_bytes - out.len() < 4 {
                break;
            }
            let (next_opt, from_thread_todo, reply_wake_poll, empty_sleep_wq): (
                Option<BinderWork>,
                bool,
                bool,
                Option<Shared<WaitQueue>>,
            ) = {
                let mut q = proc.work.lock_irqsave();
                let mut picked = None;
                let mut from_th = false;
                let mut wq_empty: Option<Shared<WaitQueue>> = None;
                if let Some(th) = q.threads.get_mut(&tid) {
                    if batch == 1 {
                        takes_proc = read_takes_proc_work(
                            th.looper_entered || th.looper_registered,
                            th.txn_stack.len(),
                            th.outbound_sync as usize,
                            th.todo.len(),
                        );
                    }
                    picked = th.todo.pop_front();
                    if picked.is_some() {
                        from_th = true;
                    }
                }
                if picked.is_none() && takes_proc && !q.is_frozen && !q.cg_frozen {
                    picked = q.todo.pop_front();
                }
                let rwp = if let Some(ref pitem) = picked {
                    let completes_sync = match pitem {
                        BinderWork::Transaction { cmd, .. } => *cmd == BR_REPLY,
                        BinderWork::DeadReply(c) | BinderWork::FailedReply(c) => *c,
                        _ => false,
                    };
                    if completes_sync {
                        let mut became_ready = false;
                        if let Some(th) = q.threads.get_mut(&tid) {
                            if th.outbound_sync > 0 {
                                th.outbound_sync -= 1;
                            }
                            if th.outbound_sync == 0
                                && th.txn_stack.is_empty()
                                && (th.looper_entered || th.looper_registered)
                            {
                                became_ready = true;
                            }
                        }
                        became_ready && !q.is_frozen && !q.cg_frozen && q.todo.len() > 0
                    } else {
                        false
                    }
                } else {
                    if !got_any && !nonblock && !proc.dead.load() {
                        ensure_thread_exists(&mut q, tid);
                        let mut idle_looper = false;
                        if let Some(th) = q.threads.get_mut(&tid) {
                            th.waiting = true;
                            wq_empty = Some(th.wq.clone());
                            idle_looper = !th.exited
                                && (th.looper_entered || th.looper_registered)
                                && th.txn_stack.is_empty()
                                && th.outbound_sync == 0;
                        }
                        if idle_looper {
                            push_waiting_looper(&mut q.waiting_loopers, tid);
                        }
                    }
                    false
                };
                todo_empty = picked.is_none() && (q.todo.len() == 0 || takes_proc);
                (picked, from_th, rwp, wq_empty)
            };
            let Some(item) = next_opt else {
                sleep_wq = empty_sleep_wq;
                break;
            };
            match item {
                BinderWork::Complete => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    out.push_u32_le(BR_TRANSACTION_COMPLETE);
                    got_any = true;
                }
                BinderWork::DeadReply(completes) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        if completes {
                            if let Some(th) = q.threads.get_mut(&tid) {
                                th.outbound_sync = th.outbound_sync.saturating_add(1);
                            }
                        }
                        push_thread_todo_front(&mut q, tid, BinderWork::DeadReply(completes));
                        break;
                    }
                    if reply_wake_poll {
                        proc.hub.notify();
                    }
                    out.push_u32_le(BR_DEAD_REPLY);
                    got_any = true;
                }
                BinderWork::FailedReply(completes) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        if completes {
                            if let Some(th) = q.threads.get_mut(&tid) {
                                th.outbound_sync = th.outbound_sync.saturating_add(1);
                            }
                        }
                        push_thread_todo_front(&mut q, tid, BinderWork::FailedReply(completes));
                        break;
                    }
                    if reply_wake_poll {
                        proc.hub.notify();
                    }
                    out.push_u32_le(BR_FAILED_REPLY);
                    got_any = true;
                }
                BinderWork::FrozenReply => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    out.push_u32_le(BR_FROZEN_REPLY);
                    got_any = true;
                }
                BinderWork::PendingFrozen => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    out.push_u32_le(BR_TRANSACTION_PENDING_FROZEN);
                    got_any = true;
                }
                BinderWork::NodeRef(node) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 20 {
                        let mut q = proc.work.lock_irqsave();
                        if from_thread_todo {
                            push_thread_todo_front(&mut q, tid, BinderWork::NodeRef(node));
                        } else {
                            q.todo.push_front(BinderWork::NodeRef(node));
                        }
                        break;
                    }
                    let room = max_bytes - out.len();
                    let (c1, c2, still_needs): (u32, u32, bool) = {
                        let mut refs = proc.refs.lock_irqsave();
                        let mut inner = node.inner.lock_irqsave();
                        let mut cmd1: u32 = 0;
                        let mut cmd2: u32 = 0;
                        if !inner.dead {
                            let strong = node_strong_wanted(&inner);
                            let weak = node_weak_wanted(&inner);
                            if weak && !inner.has_weak_ref {
                                cmd1 = BR_INCREFS;
                                inner.has_weak_ref = true;
                                inner.pending_weak_ref = true;
                                if strong && !inner.has_strong_ref && room >= 40 {
                                    cmd2 = BR_ACQUIRE;
                                    inner.has_strong_ref = true;
                                    inner.pending_strong_ref = true;
                                }
                            } else if strong && !inner.has_strong_ref {
                                cmd1 = BR_ACQUIRE;
                                inner.has_strong_ref = true;
                                inner.pending_strong_ref = true;
                            } else if !strong && inner.has_strong_ref && !inner.pending_strong_ref {
                                cmd1 = BR_RELEASE;
                                inner.has_strong_ref = false;
                                if !weak && inner.has_weak_ref && !inner.pending_weak_ref && room >= 40 {
                                    cmd2 = BR_DECREFS;
                                    inner.has_weak_ref = false;
                                    inner.dead = true;
                                    node.dead_fast.store(true);
                                    let same_node = match refs.nodes_by_ptr.get(&node.ptr) {
                                        Some(cur) => cur.id == node.id,
                                        None => false,
                                    };
                                    if same_node {
                                        refs.nodes_by_ptr.remove(&node.ptr);
                                    }
                                }
                            } else if !weak
                                && !inner.pending_weak_ref
                                && !inner.has_strong_ref
                                && !inner.pending_strong_ref
                            {
                                if inner.has_weak_ref {
                                    cmd1 = BR_DECREFS;
                                    inner.has_weak_ref = false;
                                }
                                inner.dead = true;
                                node.dead_fast.store(true);
                                let same_node = match refs.nodes_by_ptr.get(&node.ptr) {
                                    Some(cur) => cur.id == node.id,
                                    None => false,
                                };
                                if same_node {
                                    refs.nodes_by_ptr.remove(&node.ptr);
                                }
                            }
                        }
                        let more = node_needs_work(&inner);
                        inner.work_queued = more;
                        (cmd1, cmd2, more)
                    };
                    if c1 != 0 {
                        out.push_u32_le(c1);
                        out.push_u64_le(node.ptr);
                        out.push_u64_le(node.cookie);
                        got_any = true;
                    }
                    if c2 != 0 {
                        out.push_u32_le(c2);
                        out.push_u64_le(node.ptr);
                        out.push_u64_le(node.cookie);
                        got_any = true;
                    }
                    if still_needs {
                        let mut q = proc.work.lock_irqsave();
                        if from_thread_todo {
                            push_thread_todo_front(&mut q, tid, BinderWork::NodeRef(node));
                        } else {
                            q.todo.push_front(BinderWork::NodeRef(node));
                        }
                        if max_bytes < out.len() || max_bytes - out.len() < 20 {
                            break;
                        }
                    }
                }
                BinderWork::DeadBinder(cookie) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 12 {
                        let mut q = proc.work.lock_irqsave();
                        if from_thread_todo {
                            push_thread_todo_front(&mut q, tid, item);
                        } else {
                            q.todo.push_front(item);
                        }
                        break;
                    }
                    out.push_u32_le(BR_DEAD_BINDER);
                    out.push_u64_le(cookie);
                    got_any = true;
                    // One notice ends the read: its handler makes calls, and
                    // libbinder would run a second notice from this buffer
                    // inside them, under the handler's locks.
                    break;
                }
                BinderWork::ClearDeathDone(cookie) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 12 {
                        let mut q = proc.work.lock_irqsave();
                        if from_thread_todo {
                            push_thread_todo_front(&mut q, tid, item);
                        } else {
                            q.todo.push_front(item);
                        }
                        break;
                    }
                    out.push_u32_le(BR_CLEAR_DEATH_NOTIFICATION_DONE);
                    out.push_u64_le(cookie);
                    got_any = true;
                }
                BinderWork::Transaction {
                    cmd,
                    target_ptr,
                    target_cookie,
                    code,
                    flags,
                    sender_pid,
                    sender_euid,
                    data_size,
                    offsets_size,
                    buf_off,
                    offsets_off,
                    secctx_off,
                    from_proc,
                    from_tid,
                    min_priority,
                    sender_sched,
                    deferred_fds,
                    debug_id,
                    pre_boosted_tid,
                    saved_pre_boost,
                } => {
                    let need = if cmd == BR_TRANSACTION_SEC_CTX { 76 } else { 68 };
                    if max_bytes < out.len() || max_bytes - out.len() < need {
                        let mut q = proc.work.lock_irqsave();
                        let back = BinderWork::Transaction {
                            cmd, target_ptr, target_cookie, code, flags, sender_pid, sender_euid,
                            data_size, offsets_size, buf_off, offsets_off, secctx_off, from_proc,
                            from_tid, min_priority, sender_sched, deferred_fds, debug_id,
                            pre_boosted_tid, saved_pre_boost,
                        };
                        if cmd == BR_REPLY {
                            if let Some(th) = q.threads.get_mut(&tid) {
                                th.outbound_sync = th.outbound_sync.saturating_add(1);
                            }
                        }
                        if from_thread_todo || cmd == BR_REPLY {
                            push_thread_todo_front(&mut q, tid, back);
                        } else {
                            q.todo.push_front(back);
                        }
                        break;
                    }
                    // Install deferred FDs into THIS process's FilesTable and patch mmap frames.
                    if !deferred_fds.is_empty() {
                        if let Some(p) = current_process() {
                            let ft = match current_thread() {
                                Some(th) => crate::process::thread_files(&th),
                                None => p.files.lock_irqsave().clone(),
                            };
                            let al_frames = {
                                let al = proc.alloc.lock_inv();
                                let f = al.borrow().frames.clone();
                                al.unlock();
                                f
                            };
                            if let Some(ref frames) = al_frames {
                                let mut array_fds: Vec<BufRef> = Vec::new();
                                let mut fi: usize = 0;
                                while fi < deferred_fds.len()
                                    invariant 0usize <= fi <= deferred_fds@.len(),
                                    decreases deferred_fds@.len() - fi,
                                {
                                    let (rel_off, ref fref, in_array) = deferred_fds[fi];
                                    let fd_val: u32 = match ft.alloc(0, crate::process::Fd { file: fref.clone(), cloexec: true }) {
                                        Ok(new_fd) => {
                                            if in_array {
                                                array_fds.push(BufRef::ArrayFd(new_fd as i32));
                                            }
                                            new_fd as u32
                                        }
                                        Err(_) => 0xffff_ffffu32,
                                    };
                                    let mut fdb = [0u8; 4];
                                    w32(&mut fdb, 0, fd_val);
                                    write_frames(frames, buf_off.saturating_add(rel_off), &fdb);
                                    fi += 1;
                                }
                                if !array_fds.is_empty() {
                                    // The buffer cannot be freed yet: its address is not out.
                                    let mut q = proc.work.lock_irqsave();
                                    let mut br = match q.buf_refs.remove(&buf_off) {
                                        Some(b) => b,
                                        None => BufRefs { target: None, objs: Vec::new() },
                                    };
                                    while let Some(a) = array_fds.pop()
                                        decreases array_fds@.len(),
                                    {
                                        br.objs.push(a);
                                    }
                                    let _ = q.buf_refs.insert(buf_off, br);
                                    sync_buf_meta_counts(proc, &q);
                                }
                            }
                        }
                    }
                    let uva = proc.user_va.load_relaxed();
                    if reply_wake_poll {
                        proc.hub.notify();
                    }
                    let is_txn_cmd = cmd == BR_TRANSACTION || cmd == BR_TRANSACTION_SEC_CTX;
                    let mut saved_sched: Option<BinderSchedState> = None;
                    let fp_opt = if is_txn_cmd && (flags & TF_ONE_WAY) == 0 {
                        if pre_boosted_tid == tid && saved_pre_boost.is_some() {
                            saved_sched = saved_pre_boost;
                        } else if let Some(cs) = sender_sched {
                            if let Some(cur_tk) = current_task_arc() {
                                let pre = sched::snapshot_task_sched(&cur_tk);
                                let boosted = compute_binder_inherited_boost(cs, pre, min_priority, true);
                                sched::apply_binder_boost(&cur_tk, boosted);
                                saved_sched = Some(pre);
                            }
                        }
                        from_proc.and_then(|w| w.upgrade())
                    } else {
                        None
                    };
                    let after_txn = out.len().saturating_add(need);
                    let check_spawn = !from_thread_todo
                        && is_txn_cmd
                        && max_bytes >= after_txn
                        && max_bytes - after_txn >= 4;
                    let mut spawn = false;
                    let mut relay_wq: Option<Shared<WaitQueue>> = None;
                    if fp_opt.is_some() || check_spawn || !from_thread_todo {
                        let mut q = proc.work.lock_irqsave();
                        if let Some(ref fp) = fp_opt {
                            ensure_thread_exists(&mut q, tid);
                            if let Some(th) = q.threads.get_mut(&tid) {
                                th.txn_stack.push(BinderActiveTxn {
                                    from_proc_id: fp.id,
                                    from_proc: Shared::downgrade(fp),
                                    from_tid,
                                    saved_sched,
                                });
                            }
                        }
                        if !q.is_frozen && !q.cg_frozen && q.todo.len() > 0 && !q.waiting_loopers.is_empty() {
                            relay_wq = pop_one_looper_wq(&mut q);
                        }
                        did_relay = true;
                        if check_spawn && q.requested_threads == 0 && q.max_threads > 0 {
                            let cur_is_looper = match q.threads.get(&tid) {
                                Some(th) => th.looper_entered || th.looper_registered,
                                None => false,
                            };
                            if cur_is_looper && q.waiting_loopers.is_empty() && q.reg_loopers < q.max_threads {
                                q.requested_threads = q.requested_threads.saturating_add(1);
                                spawn = true;
                            }
                        }
                    }
                    wake_thread_wq(relay_wq, false);
                    crate::trace::on_ipc_causal(false, "binder", debug_id as u64, proc.pid, data_size);
                    out.push_u32_le(cmd);
                    out.push_u64_le(target_ptr);
                    out.push_u64_le(target_cookie);
                    out.push_u32_le(code);
                    out.push_u32_le(flags);
                    out.push_u32_le(sender_pid as u32);
                    out.push_u32_le(sender_euid);
                    out.push_u64_le(data_size);
                    out.push_u64_le(offsets_size);
                    out.push_u64_le(uva.wrapping_add(buf_off as u64));
                    out.push_u64_le(uva.wrapping_add(offsets_off as u64));
                    if cmd == BR_TRANSACTION_SEC_CTX {
                        let sc_ptr = match secctx_off {
                            Some(so) => uva.wrapping_add(so as u64),
                            None => 0,
                        };
                        out.push_u64_le(sc_ptr);
                    }
                    got_any = true;
                    if spawn {
                        out.push_u32_le(BR_SPAWN_LOOPER);
                    }
                    break;
                }
            }
            if got_any && (max_bytes < out.len() || max_bytes - out.len() < 68) {
                break;
            }
        }

        if got_any {
            if !todo_empty && !did_relay {
                let rwq = {
                    let mut q = proc.work.lock_irqsave();
                    if !q.is_frozen && !q.cg_frozen && q.todo.len() > 0 && !q.waiting_loopers.is_empty() {
                        pop_one_looper_wq(&mut q)
                    } else {
                        None
                    }
                };
                wake_thread_wq(rwq, false);
            }
            break;
        }
        if nonblock {
            return Err(EAGAIN);
        }
        if proc.dead.load() {
            if sleep_wq.is_some() {
                let mut q = proc.work.lock_irqsave();
                if let Some(th) = q.threads.get_mut(&tid) {
                    th.waiting = false;
                }
                remove_waiting_looper(&mut q.waiting_loopers, tid);
            }
            return Err(EBADF);
        }
        if crate::signal::pending_for_current() {
            if sleep_wq.is_some() {
                let mut q = proc.work.lock_irqsave();
                if let Some(th) = q.threads.get_mut(&tid) {
                    th.waiting = false;
                }
                remove_waiting_looper(&mut q.waiting_loopers, tid);
            }
            return Err(ERESTARTSYS);
        }
        let th_wq = if sleep_wq.is_some() {
            sleep_wq
        } else {
            let mut q = proc.work.lock_irqsave();
            ensure_thread_exists(&mut q, tid);
            let mut res_wq = None;
            let mut idle_looper = false;
            if let Some(th) = q.threads.get_mut(&tid) {
                th.waiting = true;
                res_wq = Some(th.wq.clone());
                idle_looper = !th.exited
                    && (th.looper_entered || th.looper_registered)
                    && th.txn_stack.is_empty()
                    && th.outbound_sync == 0;
            }
            if idle_looper {
                push_waiting_looper(&mut q.waiting_loopers, tid);
            }
            res_wq
        };
        if let Some(ref wq) = th_wq {
            let _ = wq.wait_until_interruptible(|| crate::signal::pending_for_current() || proc_prepare_wait_or_has_work(proc, tid));
        }
        {
            let mut q = proc.work.lock_irqsave();
            ensure_thread_exists(&mut q, tid);
            if let Some(th) = q.threads.get_mut(&tid) {
                th.waiting = false;
            }
            remove_waiting_looper(&mut q.waiting_loopers, tid);
        }
        if crate::signal::pending_for_current() && !proc_has_work_for_tid(proc, tid) {
            let relay_wq = {
                let mut q = proc.work.lock_irqsave();
                if !q.is_frozen && !q.cg_frozen && q.todo.len() > 0 && !q.waiting_loopers.is_empty() {
                    pop_one_looper_wq(&mut q)
                } else {
                    None
                }
            };
            wake_thread_wq(relay_wq, false);
            return Err(ERESTARTSYS);
        }
        if proc.dead.load() {
            return Err(EBADF);
        }
    }

    if !out.is_empty() {
        copy_to_user_bytes(ubuf.wrapping_add(read_consumed), out.as_slice())?;
    }
    Ok(read_consumed.saturating_add(out.len() as u64))
}

impl CharDevice for BinderFile {
    fn close(&self) {
        cleanup_proc_death(&self.proc);
    }
    fn dev_id(&self) -> Option<u64> {
        Some(BINDER_DEV_ID_TAG | (self.proc.id & 0x0fff_ffff_ffff_ffffu64))
    }
    fn poll(&self) -> u16 {
        if proc_has_work_for_tid(&self.proc, current_tid()) { POLLIN } else { 0 }
    }
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> VfsResult<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> VfsResult<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> VfsResult<i64> {
        let tid = current_tid();
        if cmd == crate::syscall_fs::DEV_FIONBIO {
            self.nonblock.store(arg != 0);
            return Ok(0);
        }
        if cmd == BINDER_VERSION {
            let ver = BINDER_CURRENT_PROTOCOL_VERSION;
            if write_val(arg, &ver).is_err() { return Err(EFAULT); }
            return Ok(0);
        }
        if cmd == BINDER_SET_MAX_THREADS {
            let max_th: u32 = match read_val(arg) {
                Ok(v) => v,
                Err(_) => return Err(EFAULT),
            };
            self.proc.work.lock_irqsave().max_threads = max_th;
            return Ok(0);
        }
        if cmd == BINDER_SET_IDLE_TIMEOUT || cmd == BINDER_SET_IDLE_PRIORITY || cmd == BINDER_ENABLE_ONEWAY_SPAM_DETECTION {
            return Ok(0);
        }
        if cmd == BINDER_SET_CONTEXT_MGR || cmd == BINDER_SET_CONTEXT_MGR_EXT {
            let caller_uid = current_pid_uid().1;
            if !may_become_context_mgr(caller_uid) {
                return Err(EPERM);
            }
            if crate::selinux::is_enforcing() {
                let ctx = crate::selinux::current_proc_ctx();
                crate::selinux::check_access_ctx(
                    ctx.as_str(),
                    ctx.as_str(),
                    crate::selinux::SECCLASS_BINDER,
                    crate::selinux::BINDER_PERM_SET_CONTEXT_MGR,
                )?;
            }
            let (flags, ptr, cookie) = if cmd == BINDER_SET_CONTEXT_MGR_EXT {
                let mut fbo = [0u8; 24];
                copy_user_bytes(arg, &mut fbo)?;
                (r32(&fbo, 4), r64(&fbo, 8), r64(&fbo, 16))
            } else {
                (FLAT_BINDER_FLAG_ACCEPTS_FDS, 0, 0)
            };
            let mut cs = self.proc.ctx.state.lock_irqsave();
            if let Some(pinned_uid) = cs.context_mgr_uid {
                if pinned_uid != caller_uid {
                    return Err(EPERM);
                }
            }
            if let Some(ref existing) = cs.context_mgr {
                if let Some(ow) = existing.owner.upgrade() {
                    if !ow.dead.load() {
                        return Err(EBUSY);
                    }
                }
            }
            cs.context_mgr_uid = Some(caller_uid);
            let node = Shared::new(BinderNode {
                id: NEXT_BINDER_ID.fetch_add(1),
                owner: Shared::downgrade(&self.proc),
                ptr,
                cookie,
                flags,
                dead_fast: AtomicBoolCell::new(false),
                inner: SpinLock::new(&BINDER_NODE_CLASS, BinderNodeInner {
                    dead: false,
                    internal_strong_refs: 1,
                    local_strong_refs: 0,
                    local_weak_refs: 0,
                    remote_refs: 0,
                    has_strong_ref: true,
                    pending_strong_ref: false,
                    has_weak_ref: ptr == 0,
                    pending_weak_ref: false,
                    work_queued: false,
                    death_listeners: Vec::new(),
                }),
            });
            cs.context_mgr = Some(node);
            return Ok(0);
        }
        if cmd == BINDER_THREAD_EXIT {
            let (removed_th, restored, exit_relay) = {
                let mut q = self.proc.work.lock_irqsave();
                remove_waiting_looper(&mut q.waiting_loopers, tid);
                let mut removed = q.threads.remove(&tid);
                let top = match removed {
                    Some(ref mut th) => {
                        if !th.exited && th.looper_registered {
                            let cur_rl = q.reg_loopers;
                            if cur_rl > 0 {
                                q.reg_loopers = cur_rl - 1;
                            }
                        }
                        th.txn_stack.pop()
                    }
                    None => None,
                };
                let er = if !q.is_frozen && !q.cg_frozen && q.todo.len() > 0 {
                    pop_one_looper_wq(&mut q)
                } else {
                    None
                };
                (removed, top, er)
            };
            vfs::vops::drop_val(removed_th);
            wake_thread_wq(exit_relay, false);
            if let Some(act) = restored {
                if let Some(saved) = act.saved_sched {
                    if let Some(tk) = current_task_arc() {
                        sched::apply_binder_boost(&tk, saved);
                    }
                }
            }
            return Ok(0);
        }
        if cmd == BINDER_GET_NODE_DEBUG_INFO {
            let mut req = [0u8; 24];
            copy_user_bytes(arg, &mut req)?;
            let ptr = r64(&req, 0);
            let node_opt = self.proc.refs.lock_irqsave().nodes_by_ptr.get(&ptr).cloned();
            let Some(node) = node_opt else { return Err(EINVAL); };
            let inner = node.inner.lock_irqsave();
            w64(&mut req, 8, node.cookie);
            w32(&mut req, 16, if inner.has_strong_ref { 1 } else { 0 });
            w32(&mut req, 20, if inner.has_weak_ref { 1 } else { 0 });
            copy_to_user_bytes(arg, &req)?;
            return Ok(0);
        }
        if cmd == BINDER_FREEZE {
            let mut bfi = [0u8; 12];
            copy_user_bytes(arg, &mut bfi)?;
            let tpid = r32(&bfi, 0);
            let enable = r32(&bfi, 4) != 0;
            let timeout_ms = r32(&bfi, 8);
            let target_opt = {
                let cs = self.proc.ctx.state.lock_irqsave();
                cs.procs.get(&tpid).and_then(|w| w.upgrade())
            };
            let Some(tp) = target_opt else { return Err(ESRCH); };
            if enable {
                let deadline = if timeout_ms > 0 {
                    Some(crate::time::now_ns().saturating_add((timeout_ms as u64).saturating_mul(1_000_000)))
                } else {
                    None
                };
                if tp.work.lock_irqsave().outstanding_txns > 0 {
                    if timeout_ms == 0 {
                        return Err(EAGAIN);
                    }
                    let ok = tp.freeze_wq.wait_until_deadline(
                        || tp.work.lock_irqsave().outstanding_txns == 0 || tp.dead.load(),
                        deadline,
                        true,
                    );
                    if !ok || tp.work.lock_irqsave().outstanding_txns > 0 {
                        return Err(EAGAIN);
                    }
                }
                let mut tq = tp.work.lock_irqsave();
                tq.is_frozen = true;
                tq.sync_recv = false;
                tq.async_recv = false;
                tp.frozen_fast.store_relaxed(true);
            } else {
                let (wake_wqs, notify_hub) = {
                    let mut tq = tp.work.lock_irqsave();
                    tq.is_frozen = false;
                    tp.frozen_fast.store_relaxed(tq.cg_frozen);
                    if !tq.cg_frozen {
                        let mut n_at = tq.async_todo.len();
                        while n_at > 0
                            invariant 0usize <= n_at,
                            decreases n_at,
                        {
                            n_at -= 1;
                            if let Some(w) = tq.async_todo.pop_front() {
                                tq.todo.push_back(w);
                            }
                        }
                        if tq.todo.len() > 0 || any_thread_has_todo(&tq) {
                            (collect_all_thread_wqs(&mut tq), true)
                        } else {
                            (Vec::new(), false)
                        }
                    } else {
                        (Vec::new(), false)
                    }
                };
                wake_thread_wqs(&wake_wqs);
                if notify_hub {
                    tp.hub.notify();
                }
            }
            return Ok(0);
        }
        if cmd == BINDER_GET_FROZEN_INFO {
            let mut req = [0u8; 12];
            copy_user_bytes(arg, &mut req)?;
            let tpid = r32(&req, 0);
            let target_opt = {
                let cs = self.proc.ctx.state.lock_irqsave();
                cs.procs.get(&tpid).and_then(|w| w.upgrade())
            };
            let Some(tp) = target_opt else { return Err(ESRCH); };
            let (s_recv, a_recv) = {
                let tq = tp.work.lock_irqsave();
                (if tq.sync_recv { 1u32 } else { 0u32 }, if tq.async_recv { 1u32 } else { 0u32 })
            };
            w32(&mut req, 4, s_recv);
            w32(&mut req, 8, a_recv);
            copy_to_user_bytes(arg, &req)?;
            return Ok(0);
        }
        if cmd == BINDER_GET_EXTENDED_ERROR {
            let (eid, ecmd, eparam) = self.proc.work.lock_irqsave().last_ext_err;
            let mut req = [0u8; 12];
            w32(&mut req, 0, eid);
            w32(&mut req, 4, ecmd);
            w32(&mut req, 8, eparam as u32);
            copy_to_user_bytes(arg, &req)?;
            return Ok(0);
        }
        if cmd == BINDER_WRITE_READ {
            let mut bwr = [0u8; 48];
            copy_user_bytes(arg, &mut bwr)?;
            let write_size = r64(&bwr, 0);
            let write_consumed = r64(&bwr, 8);
            let write_buffer = r64(&bwr, 16);
            let read_size = r64(&bwr, 24);
            let read_consumed = r64(&bwr, 32);
            let read_buffer = r64(&bwr, 40);

            let mut new_wc = write_consumed;
            if write_size > write_consumed {
                let slice_sz = write_size - write_consumed;
                let w_done = process_write_buffer(&self.proc, write_buffer.wrapping_add(write_consumed), slice_sz)?;
                new_wc = write_consumed.saturating_add(w_done);
            }
            let mut new_rc = read_consumed;
            let mut rc_err: i32 = 0;
            if read_size > read_consumed {
                match process_read_buffer(&self.proc, read_buffer, read_size, read_consumed, self.nonblock.load()) {
                    Ok(v) => new_rc = v,
                    Err(e) => rc_err = e,
                }
            }
            w64(&mut bwr, 8, new_wc);
            w64(&mut bwr, 32, new_rc);
            copy_to_user_bytes(arg, &bwr)?;
            if rc_err != 0 {
                return Err(rc_err);
            }
            return Ok(0);
        }
        Err(ENOTTY)
    }
}

pub struct BinderDev {
    ctx: Shared<BinderContext>,
}

impl BinderDev {
    pub fn new_shared() -> Arc<Self> {
        Arc::new(BinderDev {
            ctx: BinderContext::new(),
        })
    }
}

impl CharDeviceNode for BinderDev {
    fn open(&self, flags: u32) -> VfsResult<Option<vfs::CharDeviceHandle>> {
        let (pid, uid) = current_pid_uid();
        let pid_id = NEXT_BINDER_ID.fetch_add(1);
        let proc = Shared::new(BinderProc {
            id: pid_id,
            pid,
            uid,
            ctx: self.ctx.clone(),
            dead: AtomicBoolCell::new(false),
            frozen_fast: AtomicBoolCell::new(false),
            user_va: AtomicU64Cell::new(0),
            buf_refs_len: AtomicU32Cell::new(0),
            async_buf_len: AtomicU32Cell::new(0),
            refs: SpinLock::new(&BINDER_REFS_CLASS, BinderRefTable {
                nodes_by_ptr: BTreeMap::new(),
                handles_by_desc: BTreeMap::new(),
                desc_by_node: BTreeMap::new(),
                next_desc: 1,
            }),
            alloc: {
                proof { assert((0usize & 7usize) == 0usize) by (bit_vector); }
                Mutex::new_inv(&BINDER_ALLOC_CLASS, BinderMmap {
                    frames: None,
                    user_va: 0,
                    arena: BinderAlloc::new(0),
                    cg_pid: 0,
                })
            },
            work: SpinLock::new(&BINDER_WORK_CLASS, BinderWorkQueue {
                todo: VecDeque::new(),
                async_todo: VecDeque::new(),
                node_async_busy: BTreeMap::new(),
                async_buf_node: BTreeMap::new(),
                buf_refs: BTreeMap::new(),
                dead_notifs_inflight: BTreeMap::new(),
                threads: BTreeMap::new(),
                waiting_loopers: Vec::new(),
                reg_loopers: 0,
                max_threads: 0,
                requested_threads: 0,
                is_frozen: false,
                cg_frozen: false,
                sync_recv: false,
                async_recv: false,
                outstanding_txns: 0,
                last_ext_err: (0, 0, 0),
            }),
            freeze_wq: WaitQueue::with_class(&BINDER_FREEZE_WQ_CLASS),
            hub: Shared::new(PollHub::new()),
        });
        self.ctx.state.lock_irqsave().procs.insert(pid, Shared::downgrade(&proc));
        BINDER_FILES.lock_irqsave().insert(pid_id as usize, Shared::downgrade(&proc));
        {
            let mut all = BINDER_ALL_PROCS.lock_irqsave();
            all.push(Shared::downgrade(&proc));
            BINDER_PROCS_ACTIVE.store(true);
        }
        let nonblock = (flags & crate::process::O_NONBLOCK) != 0;
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(BinderFile { proc, nonblock: AtomicBoolCell::new(nonblock) }))))
    }
}

impl CharDevice for BinderDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> VfsResult<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> VfsResult<usize> { Err(EINVAL) }
}

pub fn mmap_chr(
    dev: &vfs::CharDeviceHandle,
    off: u64,
    len: u64,
    prot: u32,
) -> Option<Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize), i32>> {
    let id = dev.dev_id()?;
    if (id & TAG_BITS_MASK) != BINDER_DEV_ID_TAG {
        return None;
    }
    if (prot & 2) != 0 {
        return Some(Err(EPERM)); // Binder mmap must not include PROT_WRITE
    }
    if off != 0 || len == 0 || (len & (PAGE - 1)) != 0 || ((len as usize) & 7usize) != 0 || len > (BINDER_MAX_MMAP_SIZE as u64) {
        return Some(Err(EINVAL));
    }
    let key = (id & 0x0fff_ffff_ffff_ffffu64) as usize;
    let Some(proc) = lookup_proc_by_id(key as u64) else {
        return Some(Err(EBADF));
    };
    let already_mapped = {
        let al = proc.alloc.lock_inv();
        let b = al.borrow().frames.is_some();
        al.unlock();
        b
    };
    if already_mapped {
        return Some(Err(EBUSY));
    }
    let npages = (len / PAGE) as usize;
    let cg_pid = proc.pid;
    if cg_pid != 0 {
        if let Err(e) = crate::cgroup::charge_anon(cg_pid, len) {
            return Some(Err(e));
        }
    }
    let mut frames = Vec::with_capacity(npages);
    let mut pi: usize = 0;
    while pi < npages
        invariant
            0usize <= pi <= npages,
            frames@.len() == pi,
        decreases npages - pi,
    {
        let Some(f) = Frame::new_zeroed() else {
            if cg_pid != 0 {
                crate::cgroup::uncharge_anon(cg_pid, len);
            }
            return Some(Err(ENOMEM));
        };
        frames.push(Shared::new(f));
        pi += 1;
    }
    let arc_frames = Arc::new(frames);
    let mut al = proc.alloc.lock_inv();
    if al.borrow().frames.is_some() {
        al.unlock();
        if cg_pid != 0 {
            crate::cgroup::uncharge_anon(cg_pid, len);
        }
        return Some(Err(EBUSY));
    }
    {
        let alr = al.borrow_mut();
        alr.frames = Some(arc_frames.clone());
        alr.arena = BinderAlloc::new(len as usize);
        alr.cg_pid = cg_pid;
    }
    al.unlock();
    Some(Ok(("[binder]", arc_frames, 0)))
}

pub(crate) fn poll_hub_for_dev(dev: &vfs::CharDeviceHandle) -> Option<Shared<PollHub>> {
    let id = dev.dev_id()?;
    if (id & TAG_BITS_MASK) != BINDER_DEV_ID_TAG {
        return None;
    }
    let key = (id & 0x0fff_ffff_ffff_ffffu64) as usize;
    match lookup_proc_by_id(key as u64) {
        Some(proc) => Some(proc.hub.clone()),
        None => None,
    }
}

pub fn set_mmap_va(dev: &vfs::CharDeviceHandle, start: u64) {
    let Some(id) = dev.dev_id() else { return; };
    if (id & TAG_BITS_MASK) != BINDER_DEV_ID_TAG {
        return;
    }
    let key = (id & 0x0fff_ffff_ffff_ffffu64) as usize;
    if let Some(proc) = lookup_proc_by_id(key as u64) {
        proc.user_va.store_relaxed(start);
        let mut al = proc.alloc.lock_inv();
        al.borrow_mut().user_va = start;
        al.unlock();
    }
}

pub fn on_cgroup_freeze(pid: u32, frozen: bool) {
    if !BINDER_PROCS_ACTIVE.load_relaxed() {
        return;
    }
    let matched: Vec<Shared<BinderProc>> = {
        let mut all = BINDER_ALL_PROCS.lock_irqsave();
        let mut prev = vfs::vops::mem_replace(&mut *all, Vec::new());
        let mut alive = Vec::new();
        let mut hits = Vec::new();
        while prev.len() > 0
            decreases prev@.len(),
        {
            if let Some(w) = prev.pop() {
                if let Some(p) = w.upgrade() {
                    if p.pid == pid {
                        hits.push(p.clone());
                    }
                    alive.push(w);
                }
            }
        }
        *all = alive;
        hits
    };
    let mut i: usize = 0;
    while i < matched.len()
        invariant 0usize <= i <= matched@.len(),
        decreases matched@.len() - i,
    {
        let p = &matched[i];
        let (wake_wqs, notify_hub) = {
            let mut q = p.work.lock_irqsave();
            q.cg_frozen = frozen;
            p.frozen_fast.store_relaxed(q.is_frozen || frozen);
            if !frozen && !q.is_frozen {
                let mut n_at = q.async_todo.len();
                while n_at > 0
                    invariant 0usize <= n_at,
                    decreases n_at,
                {
                    n_at -= 1;
                    if let Some(w) = q.async_todo.pop_front() {
                        q.todo.push_back(w);
                    }
                }
                if q.todo.len() > 0 || any_thread_has_todo(&q) {
                    (collect_all_thread_wqs(&mut q), true)
                } else {
                    (Vec::new(), false)
                }
            } else {
                (Vec::new(), false)
            }
        };
        if !wake_wqs.is_empty() {
            wake_thread_wqs(&wake_wqs);
        }
        if notify_hub {
            p.hub.notify();
        }
        i += 1;
    }
}

pub fn on_process_exit(pid: u32) {
    if !BINDER_PROCS_ACTIVE.load_relaxed() {
        return;
    }
    let matched: Vec<Shared<BinderProc>> = {
        let mut all = BINDER_ALL_PROCS.lock_irqsave();
        let mut prev = vfs::vops::mem_replace(&mut *all, Vec::new());
        let mut alive = Vec::new();
        let mut hits = Vec::new();
        while prev.len() > 0
            decreases prev@.len(),
        {
            if let Some(w) = prev.pop() {
                if let Some(p) = w.upgrade() {
                    if p.pid == pid {
                        hits.push(p.clone());
                    } else {
                        alive.push(w);
                    }
                }
            }
        }
        *all = alive;
        hits
    };
    let mut i: usize = 0;
    while i < matched.len()
        invariant 0usize <= i <= matched@.len(),
        decreases matched@.len() - i,
    {
        cleanup_proc_death(&matched[i]);
        i += 1;
    }
}

struct BinderFsInner {
    ram: Arc<RamFs>,
    ns: Arc<vfs::Vfs>,
    ctl: Mutex<BTreeMap<String, u32>>,
}

struct BinderControlDev {
    fs_id: u64,
}

impl CharDeviceNode for BinderControlDev {}
impl CharDevice for BinderControlDev {
    fn dev_id(&self) -> Option<u64> {
        Some(BINDER_CTL_DEV_ID_TAG | (self.fs_id & 0x0fff_ffff_ffff_ffffu64))
    }
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> VfsResult<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> VfsResult<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> VfsResult<i64> {
        if cmd != BINDER_CTL_ADD {
            return Err(ENOTTY);
        }
        let mut req = [0u8; 264];
        copy_user_bytes(arg, &mut req)?;
        let nlen = validate_binderfs_name(&req[..256])?;
        let name = vfs::vops::bytes_slice_to_utf8_string(&req[..nlen])?;
        let fs_opt = {
            let m = BINDER_CTL_FS_MAP.lock_irqsave();
            m.get(&(self.fs_id as usize)).and_then(|w| w.upgrade())
        };
        let Some(inner) = fs_opt else { return Err(ENODEV); };
        let mut cg = inner.ctl.lock();
        if cg.contains_key(&name) {
            return Err(EEXIST);
        }
        let minor = NEXT_BINDER_MINOR.fetch_add(1);
        let rdev = vfs::mkdev(BINDER_MAJOR, minor);
        inner.ns.register_chrdev(rdev, vfs::CharDeviceNodeHandle::new(BinderDev::new_shared()));
        if let Err(e) = inner.ram.create(inner.ram.root(), name.as_str(), S_IFCHR | 0o666, rdev) {
            return Err(e);
        }
        cg.insert(name, minor);
        w32(&mut req, 256, BINDER_MAJOR);
        w32(&mut req, 260, minor);
        copy_to_user_bytes(arg, &req)?;
        Ok(0)
    }
}

pub struct BinderFs {
    sb_id: usize,
    inner: Shared<BinderFsInner>,
}

pub fn new_binderfs(ns: Arc<vfs::Vfs>) -> Arc<BinderFs> {
    let fs_id = NEXT_BINDER_ID.fetch_add(1);
    let ram = Arc::new(RamFs::with_clock("binder", crate::storage::clock));
    let inner = Shared::new(BinderFsInner {
        ram: ram.clone(),
        ns: ns.clone(),
        ctl: Mutex::new(&BINDER_FS_CTL_CLASS, BTreeMap::new()),
    });
    BINDER_CTL_FS_MAP.lock_irqsave().insert(fs_id as usize, Shared::downgrade(&inner));
    let ctl_minor = NEXT_BINDER_MINOR.fetch_add(1);
    let ctl_rdev = vfs::mkdev(BINDER_MAJOR, ctl_minor);
    ns.register_chrdev(ctl_rdev, vfs::CharDeviceNodeHandle::new(Arc::new(BinderControlDev { fs_id })));
    let _ = ram.create(ram.root(), "binder-control", S_IFCHR | 0o600, ctl_rdev);
    Arc::new(BinderFs {
        sb_id: vfs::alloc_sb_id(),
        inner,
    })
}

impl FileSystem for BinderFs {
    fn name(&self) -> &'static str { "binder" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { self.inner.ram.root() }
    fn has_atime(&self) -> bool { false }
    fn lookup(&self, dir: Ino, name: &str) -> VfsResult<Ino> { self.inner.ram.lookup(dir, name) }
    fn getattr(&self, ino: Ino) -> VfsResult<Attr> { self.inner.ram.getattr(ino) }
    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> VfsResult<usize> { self.inner.ram.read(ino, off, buf) }
    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> VfsResult<usize> { self.inner.ram.write(ino, off, buf) }
    fn readdir(&self, dir: Ino) -> VfsResult<Vec<DirEntry>> { self.inner.ram.readdir(dir) }
    fn unlink(&self, dir: Ino, name: &str) -> VfsResult<()> {
        if vfs::vops::str_eq(name, "binder-control") {
            return Err(EPERM);
        }
        self.inner.ctl.lock().remove(&String::from(name));
        self.inner.ram.unlink(dir, name)
    }
    fn setattr(&self, ino: Ino, a: &SetAttr) -> VfsResult<()> { self.inner.ram.setattr(ino, a) }
    fn statfs(&self) -> StatFs {
        StatFs { fs_type: BINDERFS_SUPER_MAGIC, bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255 }
    }
    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> VfsResult<FsOpReply> { self.inner.ram.fs_ctl(ino, op) }
}

} // verus!
