// SPDX-License-Identifier: Apache-2.0
//! Android Binder IPC driver (`binderfs`, `/dev/{binder,hwbinder,vndbinder}`)
//! with Verus-verified 1-copy mmap allocator, priority + uclamp inheritance,
//! fine-grained per-process locking, and cgroup/explicit BINDER_FREEZE integration.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::anon::{global_poll_hub, POLLIN};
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

exec static BINDER_GLOBAL_CLASS: LockClass = LockClass::new("binder_global");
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
    strong_refs: u32,
    weak_refs: u32,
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

struct BinderRefTable {
    nodes_by_ptr: BTreeMap<u64, Shared<BinderNode>>,
    handles_by_desc: BTreeMap<u32, Shared<BinderNode>>,
    desc_by_node: BTreeMap<u64, u32>,
    next_desc: u32,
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

#[derive(Clone, Copy)]
struct BinderActiveTxn {
    from_proc_id: u64,
    from_tid: u32,
    saved_sched: Option<BinderSchedState>,
}

enum BinderWork {
    Complete,
    DeadReply,
    FailedReply,
    FrozenReply,
    PendingFrozen,
    RefCmd { cmd: u32, ptr: u64, cookie: u64 },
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
        deferred_fds: Vec<(usize, Shared<File>)>,
        debug_id: u32,
        pre_boosted_tid: u32,
        saved_pre_boost: Option<BinderSchedState>,
    },
}

struct BinderThread {
    tid: u32,
    task: Option<Arc<Task>>,
    looper_entered: bool,
    looper_registered: bool,
    exited: bool,
    waiting: bool,
    todo: VecDeque<BinderWork>,
    txn_stack: Vec<BinderActiveTxn>,
}

struct BinderWorkQueue {
    todo: VecDeque<BinderWork>,
    async_todo: VecDeque<BinderWork>,
    threads: BTreeMap<u32, BinderThread>,
    max_threads: u32,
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
    poll_used: AtomicBoolCell,
    user_va: AtomicU64Cell,
    refs: SpinLock<BinderRefTable>,
    alloc: Mutex<BinderMmap, BinderMmapInv>,
    work: SpinLock<BinderWorkQueue>,
    wq: WaitQueue,
    freeze_wq: WaitQueue,
}

struct BinderCtxState {
    context_mgr: Option<Shared<BinderNode>>,
    procs: BTreeMap<u32, WeakShared<BinderProc>>,
}

pub struct BinderContext {
    state: SpinLock<BinderCtxState>,
}

struct BinderFile {
    proc: Shared<BinderProc>,
    nonblock: bool,
}

exec static BINDER_FILES: Mutex<BTreeMap<usize, WeakShared<BinderProc>>> =
    Mutex::new(&BINDER_GLOBAL_CLASS, BTreeMap::new());
exec static BINDER_ALL_PROCS: Mutex<Vec<WeakShared<BinderProc>>> =
    Mutex::new(&BINDER_GLOBAL_CLASS, Vec::new());
exec static BINDER_PROCS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static BINDER_CTL_FS_MAP: Mutex<BTreeMap<usize, WeakShared<BinderFsInner>>> =
    Mutex::new(&BINDER_GLOBAL_CLASS, BTreeMap::new());

impl BinderContext {
    fn new() -> Shared<Self> {
        Shared::new(BinderContext {
            state: SpinLock::new(&BINDER_CTX_CLASS, BinderCtxState {
                context_mgr: None,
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
        Some(p) => (p.pid, p.cred().euid),
        None => (0, 0),
    }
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
    let z = [0u8; 4096];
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
        frames[pgoff].write_bytes(in_pg, &z[..take]);
        done += take;
    }
}

fn ensure_thread_exists(q: &mut BinderWorkQueue, tid: u32) {
    if !q.threads.contains_key(&tid) {
        q.threads.insert(tid, BinderThread {
            tid,
            task: current_task_arc(),
            looper_entered: false,
            looper_registered: false,
            exited: false,
            waiting: false,
            todo: VecDeque::new(),
            txn_stack: Vec::new(),
        });
    }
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

fn proc_lookup_or_create_node(proc: &Shared<BinderProc>, ptr: u64, cookie: u64, flags: u32) -> Shared<BinderNode> {
    let mut r = proc.refs.lock_irqsave();
    if let Some(n) = r.nodes_by_ptr.get(&ptr) {
        return n.clone();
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
            strong_refs: 0,
            weak_refs: 0,
            death_listeners: Vec::new(),
        }),
    });
    r.nodes_by_ptr.insert(ptr, node.clone());
    node
}

fn proc_get_or_create_handle(proc: &Shared<BinderProc>, node: &Shared<BinderNode>) -> (u32, bool) {
    let mut r = proc.refs.lock_irqsave();
    if let Some(&desc) = r.desc_by_node.get(&node.id) {
        return (desc, false);
    }
    if r.next_desc == 0 {
        r.next_desc = 1;
    }
    let mut desc = r.next_desc;
    let mut tries: usize = 0;
    while r.handles_by_desc.contains_key(&desc) && tries < 65536
        decreases 65536usize - tries,
    {
        desc = desc.wrapping_add(1);
        if desc == 0 { desc = 1; }
        tries += 1;
    }
    r.next_desc = desc.wrapping_add(1);
    r.handles_by_desc.insert(desc, node.clone());
    r.desc_by_node.insert(node.id, desc);
    (desc, true)
}

fn proc_lookup_handle(proc: &Shared<BinderProc>, handle: u32) -> Option<Shared<BinderNode>> {
    if handle == 0 {
        return proc.ctx.state.lock_irqsave().context_mgr.clone();
    }
    proc.refs.lock_irqsave().handles_by_desc.get(&handle).cloned()
}

fn emit_ref_cmd(node: &Shared<BinderNode>, cmd: u32) {
    let owner = match node.owner.upgrade() {
        Some(o) => o,
        None => return,
    };
    if owner.dead.load() {
        return;
    }
    {
        let mut q = owner.work.lock_irqsave();
        q.todo.push_back(BinderWork::RefCmd {
            cmd,
            ptr: node.ptr,
            cookie: node.cookie,
        });
    }
    owner.wq.wake_all();
    if owner.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
        global_poll_hub().notify();
    }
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
    let nodes: Vec<Shared<BinderNode>> = {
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
        r.nodes_by_ptr.clear();
        r.handles_by_desc.clear();
        r.desc_by_node.clear();
        v
    };
    let mut ni: usize = 0;
    while ni < nodes.len()
        invariant 0usize <= ni <= nodes@.len(),
        decreases nodes@.len() - ni,
    {
        let n = &nodes[ni];
        let listeners = {
            let mut inner = n.inner.lock_irqsave();
            inner.dead = true;
            n.dead_fast.store(true);
            vfs::vops::mem_replace(&mut inner.death_listeners, Vec::new())
        };
        let mut li: usize = 0;
        while li < listeners.len()
            invariant 0usize <= li <= listeners@.len(),
            decreases listeners@.len() - li,
        {
            let (ref wp, cookie) = listeners[li];
            if let Some(lp) = wp.upgrade() {
                if !lp.dead.load() {
                    {
                        let mut lq = lp.work.lock_irqsave();
                        lq.todo.push_back(BinderWork::DeadBinder(cookie));
                    }
                    lp.wq.wake_all();
                    if lp.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
                        global_poll_hub().notify();
                    }
                }
            }
            li += 1;
        }
        ni += 1;
    }
    // Fail any pending sync waiters waiting on replies from this dead proc.
    let mut to_wake: Vec<(Shared<BinderProc>, u32)> = Vec::new();
    {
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
                    if let Some(fp) = lookup_proc_by_id(act.from_proc_id) {
                        to_wake.push((fp, act.from_tid));
                    }
                }
            }
            ti += 1;
        }
        w.outstanding_txns = 0;
        w.todo.clear();
        w.async_todo.clear();
    }
    let mut wi: usize = 0;
    while wi < to_wake.len()
        invariant 0usize <= wi <= to_wake@.len(),
        decreases to_wake@.len() - wi,
    {
        let (ref fp, ftid) = to_wake[wi];
        if !fp.dead.load() {
            {
                let mut fq = fp.work.lock_irqsave();
                push_thread_todo(&mut fq, ftid, BinderWork::DeadReply);
            }
            fp.wq.wake_all();
            if fp.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
                global_poll_hub().notify();
            }
        }
        wi += 1;
    }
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
    BINDER_FILES.lock().remove(&(proc.id as usize));
}

fn lookup_proc_by_id(id: u64) -> Option<Shared<BinderProc>> {
    let m = BINDER_FILES.lock();
    match m.get(&(id as usize)) {
        Some(w) => w.upgrade(),
        None => None,
    }
}

fn find_idle_looper_task(proc: &Shared<BinderProc>) -> Option<(u32, Arc<Task>, BinderSchedState)> {
    let picked = {
        let q = proc.work.lock_irqsave();
        let tids = vfs::vops::btree_keys(&q.threads);
        let mut best: Option<(u32, Arc<Task>)> = None;
        let mut ti: usize = 0;
        while ti < tids.len()
            invariant 0usize <= ti <= tids@.len(),
            decreases tids@.len() - ti,
        {
            if let Some(th) = q.threads.get(&tids[ti]) {
                if !th.exited && (th.waiting || th.looper_entered || th.looper_registered) {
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
        best
    };
    let (tid, tk) = picked?;
    let pre = sched::snapshot_task_sched(&tk);
    Some((tid, tk, pre))
}

fn deliver_reply_work_mode(caller: &Shared<BinderProc>, tid: u32, w: BinderWork, wake_mode: u8) {
    {
        let mut q = caller.work.lock_irqsave();
        push_thread_todo(&mut q, tid, w);
    }
    if wake_mode == 2 {
        caller.wq.wake_all_sync();
    } else if wake_mode != 0 {
        caller.wq.wake_all();
    }
    if wake_mode != 0 && caller.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
        global_poll_hub().notify();
    }
}

fn deliver_reply_work(caller: &Shared<BinderProc>, tid: u32, w: BinderWork) {
    deliver_reply_work_mode(caller, tid, w, 1);
}

fn proc_has_work_for_tid(proc: &Shared<BinderProc>, tid: u32) -> bool {
    if proc.dead.load() {
        return true;
    }
    let q = proc.work.lock_irqsave();
    if let Some(th) = q.threads.get(&tid) {
        if th.todo.len() > 0 {
            return true;
        }
    }
    if q.is_frozen || q.cg_frozen {
        return false;
    }
    q.todo.len() > 0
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
        deliver_reply_work(sender, tid, BinderWork::FailedReply);
        return Ok(());
    }

    let (target_proc, target_node_opt, active_reply_meta): (
        Shared<BinderProc>,
        Option<Shared<BinderNode>>,
        Option<BinderActiveTxn>,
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
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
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
        let Some(tp) = lookup_proc_by_id(act.from_proc_id) else {
            deliver_reply_work(sender, tid, BinderWork::DeadReply);
            return Ok(());
        };
        if tp.dead.load() {
            deliver_reply_work(sender, tid, BinderWork::DeadReply);
            return Ok(());
        }
        (tp, None, Some(act))
    } else {
        let handle = (target_val & 0xffff_ffffu64) as u32;
        let Some(node) = proc_lookup_handle(sender, handle) else {
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
            return Ok(());
        };
        let Some(tp) = node.owner.upgrade() else {
            deliver_reply_work(sender, tid, BinderWork::DeadReply);
            return Ok(());
        };
        if tp.dead.load_relaxed() || node.dead_fast.load_relaxed() {
            deliver_reply_work(sender, tid, BinderWork::DeadReply);
            return Ok(());
        }
        (tp, Some(node), None)
    };

    if !is_reply && crate::selinux::is_enforcing() {
        let src_ctx = crate::selinux::current_proc_ctx();
        let dst_ctx = match crate::process::find_process(target_proc.pid) {
            Some(p) => p.selinux.lock_irqsave().current.clone(),
            None => String::from("u:r:kernel:s0"),
        };
        if crate::selinux::check_binder_call(src_ctx.as_str(), dst_ctx.as_str()).is_err() {
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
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

    let (user_va, layout, deferred_fds, pending_ref_cmds, secctx_rel_extra): (
        u64,
        BinderBufLayout,
        Vec<(usize, Shared<File>)>,
        Vec<(Shared<BinderNode>, u32)>,
        Option<usize>,
    ) = if offsets_size == 0 && extra_buffers_size == 0 && !wants_secctx && data_size <= 64 {
        let ds = data_size as usize;
        let mut small_buf = [0u8; 64];
        if ds > 0 {
            copy_user_bytes(data_ptr, &mut small_buf[..ds])?;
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
                let res = tal.borrow_mut().arena.alloc(ds, 0, 0, is_oneway, clear_on_free);
                tal.unlock();
                (fopt, u, res)
            }
        };
        let Some(frames) = frames_opt else {
            deliver_reply_work(sender, tid, BinderWork::DeadReply);
            return Ok(());
        };
        let Ok(lay) = lay_res else {
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
            return Ok(());
        };
        if ds > 0 {
            write_frames(&frames, lay.offset, &small_buf[..ds]);
        }
        (uva, lay, Vec::new(), Vec::new(), None)
    } else {
    let mut payload = vfs::vops::vec_zeroed(data_size as usize);
    if data_size > 0 {
        copy_user_bytes(data_ptr, &mut payload)?;
    }
    let n_offs = (offsets_size / 8) as usize;
    let mut offsets: Vec<u64> = Vec::with_capacity(n_offs);
    if n_offs > 0 {
        let mut off_raw = vfs::vops::vec_zeroed(offsets_size as usize);
        copy_user_bytes(offsets_ptr, &mut off_raw)?;
        if off_raw.len() != (offsets_size as usize) {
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
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
            return Ok(());
        }
    }

    let mut deferred_fds: Vec<(usize, Shared<File>)> = Vec::new();
    let mut extra_buf: Vec<u8> = Vec::new();
    let mut ptr_fixups: Vec<(usize, usize, usize)> = Vec::new(); // (obj_idx, extra_off, len)
    let mut deferred_ptr_patches: Vec<(usize, u64)> = Vec::new(); // (off_in_extra, value_u64)
    let mut pending_ref_cmds: Vec<(Shared<BinderNode>, u32)> = Vec::new();

    let mut oi: usize = 0;
    while oi < offsets.len()
        invariant 0usize <= oi <= offsets@.len(),
        decreases offsets@.len() - oi,
    {
        let obj_off = offsets[oi] as usize;
        if obj_off > payload.len() || payload.len() - obj_off < 24 {
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
            return Ok(());
        }
        let ty = r32(&payload, obj_off);
        if ty == BINDER_TYPE_BINDER || ty == BINDER_TYPE_WEAK_BINDER {
            let is_strong = ty == BINDER_TYPE_BINDER;
            let nflags = r32(&payload, obj_off + 4);
            let nptr = r64(&payload, obj_off + 8);
            let ncookie = r64(&payload, obj_off + 16);
            let node = proc_lookup_or_create_node(sender, nptr, ncookie, nflags);
            let (desc, is_new) = proc_get_or_create_handle(&target_proc, &node);
            if is_new {
                pending_ref_cmds.push((node, if is_strong { BR_ACQUIRE } else { BR_INCREFS }));
            }
            w32(&mut payload, obj_off, if is_strong { BINDER_TYPE_HANDLE } else { BINDER_TYPE_WEAK_HANDLE });
            w32(&mut payload, obj_off + 4, nflags);
            w64(&mut payload, obj_off + 8, desc as u64);
            w64(&mut payload, obj_off + 16, 0);
        } else if ty == BINDER_TYPE_HANDLE || ty == BINDER_TYPE_WEAK_HANDLE {
            let is_strong = ty == BINDER_TYPE_HANDLE;
            let nflags = r32(&payload, obj_off + 4);
            let desc = r32(&payload, obj_off + 8);
            let Some(node) = proc_lookup_handle(sender, desc) else {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            };
            let is_self = match node.owner.upgrade() {
                Some(ow) => Shared::ptr_eq(&ow, &target_proc),
                None => false,
            };
            if is_self {
                w32(&mut payload, obj_off, if is_strong { BINDER_TYPE_BINDER } else { BINDER_TYPE_WEAK_BINDER });
                w64(&mut payload, obj_off + 8, node.ptr);
                w64(&mut payload, obj_off + 16, node.cookie);
            } else {
                let (ndesc, is_new) = proc_get_or_create_handle(&target_proc, &node);
                if is_new {
                    pending_ref_cmds.push((node, if is_strong { BR_ACQUIRE } else { BR_INCREFS }));
                }
                w32(&mut payload, obj_off + 4, nflags);
                w64(&mut payload, obj_off + 8, ndesc as u64);
                w64(&mut payload, obj_off + 16, 0);
            }
        } else if ty == BINDER_TYPE_FD {
            if !accepts_fds {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            }
            let fd = r32(&payload, obj_off + 8) as i32;
            let Ok(f) = crate::syscall::file(fd) else {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            };
            deferred_fds.push((obj_off + 8, f));
        } else if ty == BINDER_TYPE_PTR {
            if payload.len() < 40 || obj_off > payload.len() - 40 {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            }
            let bflags = r32(&payload, obj_off + 4);
            let ubuf = r64(&payload, obj_off + 8);
            let blen_u64 = r64(&payload, obj_off + 16);
            if blen_u64 > (BINDER_MAX_MMAP_SIZE as u64) {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            }
            let blen = blen_u64 as usize;
            let cur_off = match binder_align8(extra_buf.len()) {
                Some(v) => v,
                None => {
                    deliver_reply_work(sender, tid, BinderWork::FailedReply);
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
                    deliver_reply_work(sender, tid, BinderWork::FailedReply);
                    return Ok(());
                }
            };
            let mut seg = vfs::vops::vec_zeroed(blen);
            if blen > 0 {
                copy_user_bytes(ubuf, &mut seg)?;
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
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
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
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            };
            let Some(fda_bytes) = num_fds.checked_mul(4) else {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
                return Ok(());
            };
            let fda_ok = match parent_off.checked_add(fda_bytes) {
                Some(e) => e <= plen,
                None => false,
            };
            let base_off = match poff.checked_add(parent_off) {
                Some(b) => b,
                None => {
                    deliver_reply_work(sender, tid, BinderWork::FailedReply);
                    return Ok(());
                }
            };
            let _end_extra = match base_off.checked_add(fda_bytes) {
                Some(e) if e <= extra_buf.len() && e <= BINDER_MAX_MMAP_SIZE => e,
                _ => {
                    deliver_reply_work(sender, tid, BinderWork::FailedReply);
                    return Ok(());
                }
            };
            if !fda_ok || fda_bytes / 4 != num_fds {
                deliver_reply_work(sender, tid, BinderWork::FailedReply);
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
                    deliver_reply_work(sender, tid, BinderWork::FailedReply);
                    return Ok(());
                };
                // Negative sentinel offset encodes extra-area offset: handle below cleanly!
                deferred_fds.push((usize::MAX / 2 + e_off, f));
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
            deliver_reply_work(sender, tid, BinderWork::DeadReply);
            return Ok(());
        };
        let Ok(lay) = lay_res else {
            deliver_reply_work(sender, tid, BinderWork::FailedReply);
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
        (uva_slow, lay_slow, deferred_fds, pending_ref_cmds, secctx_rel_extra)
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
            || crate::cgroup::UCLAMP_ACTIVE.load_relaxed()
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

    // Emit any newly created refcommands to node owners before queueing txn.
    let mut rci: usize = 0;
    while rci < pending_ref_cmds.len()
        invariant 0usize <= rci <= pending_ref_cmds@.len(),
        decreases pending_ref_cmds@.len() - rci,
    {
        emit_ref_cmd(&pending_ref_cmds[rci].0, pending_ref_cmds[rci].1);
        rci += 1;
    }

    // Apply Verus-verified PI + uclamp boost BEFORE waking an idle target thread!
    let mut pre_boosted_tid: u32 = 0;
    let mut saved_pre_boost: Option<BinderSchedState> = None;
    if !target_proc.frozen_fast.load_relaxed() {
        if let Some(cs) = caller_sched {
            if let Some((btid, btask, pre)) = find_idle_looper_task(&target_proc) {
                let boosted = compute_binder_inherited_boost(cs, pre, min_prio, true);
                sched::apply_binder_boost(&btask, boosted);
                pre_boosted_tid = btid;
                saved_pre_boost = Some(pre);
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

    let txn_work = BinderWork::Transaction {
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
    };

    if is_reply {
        let reply_tid = match active_reply_meta {
            Some(a) => a.from_tid,
            None => 0,
        };
        deliver_reply_work_mode(sender, tid, BinderWork::Complete, 0);
        deliver_reply_work_mode(&target_proc, reply_tid, txn_work, 2);
    } else {
        let queued_state = {
            let mut tq = target_proc.work.lock_irqsave();
            if tq.is_frozen || tq.cg_frozen {
                if is_oneway {
                    tq.async_recv = true;
                    tq.async_todo.push_back(txn_work);
                    1u8 // oneway deferred while frozen
                } else {
                    tq.sync_recv = true;
                    2u8 // sync rejected because frozen
                }
            } else {
                if !is_oneway {
                    tq.outstanding_txns = tq.outstanding_txns.saturating_add(1);
                }
                tq.todo.push_back(txn_work);
                0u8 // queued live
            }
        };
        if queued_state == 2u8 {
            {
                let mut tal = target_proc.alloc.lock_inv();
                let _ = tal.borrow_mut().arena.free(layout.offset);
                tal.unlock();
            }
            deliver_reply_work(sender, tid, BinderWork::FrozenReply);
            return Ok(());
        }
        if queued_state == 1u8 {
            deliver_reply_work(sender, tid, BinderWork::PendingFrozen);
            return Ok(());
        }
        deliver_reply_work_mode(sender, tid, BinderWork::Complete, 0);
        if is_oneway {
            target_proc.wq.wake_all();
        } else {
            target_proc.wq.wake_all_sync();
        }
        if target_proc.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
            global_poll_hub().notify();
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
            let (frames_opt, free_res) = {
                let mut al = proc.alloc.lock_inv();
                let uva = al.borrow().user_va;
                let fopt = al.borrow().frames.clone();
                let res = if uptr >= uva {
                    let off = (uptr - uva) as usize;
                    al.borrow_mut().arena.free(off)
                } else {
                    Err(EINVAL)
                };
                al.unlock();
                (fopt, res)
            };
            if let Ok((free_off, total_len, clear)) = free_res {
                if clear {
                    if let Some(ref f) = frames_opt {
                        zero_frames(f, free_off, total_len);
                    }
                }
            }
        } else if cmd == BC_INCREFS || cmd == BC_ACQUIRE || cmd == BC_RELEASE || cmd == BC_DECREFS {
            if kbuf.len() - consumed < 4 { return Err(EINVAL); }
            let handle = r32(&kbuf, consumed);
            consumed += 4;
            if let Some(node) = proc_lookup_handle(proc, handle) {
                let mut inner = node.inner.lock_irqsave();
                if cmd == BC_INCREFS {
                    inner.weak_refs = inner.weak_refs.saturating_add(1);
                } else if cmd == BC_ACQUIRE {
                    inner.strong_refs = inner.strong_refs.saturating_add(1);
                } else if cmd == BC_RELEASE {
                    let sr = inner.strong_refs;
                    if sr > 0 { inner.strong_refs = sr - 1; }
                } else {
                    let wr = inner.weak_refs;
                    if wr > 0 { inner.weak_refs = wr - 1; }
                }
            }
        } else if cmd == BC_INCREFS_DONE || cmd == BC_ACQUIRE_DONE {
            if kbuf.len() - consumed < 16 { return Err(EINVAL); }
            consumed += 16;
        } else if cmd == BC_ENTER_LOOPER || cmd == BC_REGISTER_LOOPER || cmd == BC_EXIT_LOOPER {
            let mut q = proc.work.lock_irqsave();
            ensure_thread_exists(&mut q, tid);
            if let Some(th) = q.threads.get_mut(&tid) {
                if cmd == BC_ENTER_LOOPER { th.looper_entered = true; }
                if cmd == BC_REGISTER_LOOPER { th.looper_registered = true; }
                if cmd == BC_EXIT_LOOPER { th.exited = true; }
            }
        } else if cmd == BC_REQUEST_DEATH_NOTIFICATION || cmd == BC_CLEAR_DEATH_NOTIFICATION {
            // packed struct binder_handle_cookie: handle @ 0 (4B), cookie @ 4 (8B) = 12 bytes
            if kbuf.len() - consumed < 12 { return Err(EINVAL); }
            let handle = r32(&kbuf, consumed);
            let cookie = r64(&kbuf, consumed + 4);
            consumed += 12;
            if let Some(node) = proc_lookup_handle(proc, handle) {
                let mut emit_dead_now = false;
                let mut emit_clear_done = false;
                {
                    let mut inner = node.inner.lock_irqsave();
                    if cmd == BC_REQUEST_DEATH_NOTIFICATION {
                        if inner.dead {
                            emit_dead_now = true;
                        } else {
                            inner.death_listeners.push((Shared::downgrade(proc), cookie));
                        }
                    } else {
                        let dls = &mut inner.death_listeners;
                        let mut di: usize = 0;
                        while di < dls.len()
                            invariant 0usize <= di <= dls@.len(),
                            decreases dls@.len() - di,
                        {
                            if let Some(lp) = dls[di].0.upgrade() {
                                if Shared::ptr_eq(&lp, proc) && dls[di].1 == cookie {
                                    dls.remove(di);
                                    break;
                                }
                            }
                            di += 1;
                        }
                        emit_clear_done = true;
                    }
                }
                if emit_dead_now {
                    deliver_reply_work(proc, tid, BinderWork::DeadBinder(cookie));
                }
                if emit_clear_done {
                    deliver_reply_work(proc, tid, BinderWork::ClearDeathDone(cookie));
                }
            }
        } else if cmd == BC_DEAD_BINDER_DONE {
            if kbuf.len() - consumed < 8 { return Err(EINVAL); }
            consumed += 8;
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

fn push_u32_le(dst: &mut Vec<u8>, v: u32) {
    let mut b = [0u8; 4];
    w32(&mut b, 0, v);
    vfs::vops::vec_extend_from_slice(dst, &b);
}

fn push_u64_le(dst: &mut Vec<u8>, v: u64) {
    let mut b = [0u8; 8];
    w64(&mut b, 0, v);
    vfs::vops::vec_extend_from_slice(dst, &b);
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
    let mut out: Vec<u8> = Vec::with_capacity(if max_bytes < 128 { max_bytes } else { 128 });
    let mut put_noop = read_consumed == 0;
    if put_noop && max_bytes >= 4 {
        push_u32_le(&mut out, BR_NOOP);
        put_noop = false;
    }
    let _ = put_noop;

    let mut wait_iter: usize = 0;
    while wait_iter < 65536usize
        invariant 0usize <= wait_iter <= 65536usize,
        decreases 65536usize - wait_iter,
    {
        wait_iter += 1;
        let mut got_any = false;
        let mut batch: usize = 0;
        while batch < 256usize
            invariant 0usize <= batch <= 256usize,
            decreases 256usize - batch,
        {
            batch += 1;
            if max_bytes < out.len() || max_bytes - out.len() < 4 {
                break;
            }
            let next_opt: Option<BinderWork> = {
                let mut q = proc.work.lock_irqsave();
                let mut picked = None;
                if let Some(th) = q.threads.get_mut(&tid) {
                    picked = th.todo.pop_front();
                }
                if picked.is_none() && !q.is_frozen && !q.cg_frozen {
                    picked = q.todo.pop_front();
                }
                picked
            };
            let Some(item) = next_opt else {
                break;
            };
            match item {
                BinderWork::Complete => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    push_u32_le(&mut out, BR_TRANSACTION_COMPLETE);
                    got_any = true;
                }
                BinderWork::DeadReply => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    push_u32_le(&mut out, BR_DEAD_REPLY);
                    got_any = true;
                }
                BinderWork::FailedReply => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    push_u32_le(&mut out, BR_FAILED_REPLY);
                    got_any = true;
                }
                BinderWork::FrozenReply => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    push_u32_le(&mut out, BR_FROZEN_REPLY);
                    got_any = true;
                }
                BinderWork::PendingFrozen => {
                    if max_bytes < out.len() || max_bytes - out.len() < 4 {
                        let mut q = proc.work.lock_irqsave();
                        push_thread_todo_front(&mut q, tid, item);
                        break;
                    }
                    push_u32_le(&mut out, BR_TRANSACTION_PENDING_FROZEN);
                    got_any = true;
                }
                BinderWork::RefCmd { cmd, ptr, cookie } => {
                    if max_bytes < out.len() || max_bytes - out.len() < 20 {
                        let mut q = proc.work.lock_irqsave();
                        q.todo.push_front(item);
                        break;
                    }
                    push_u32_le(&mut out, cmd);
                    push_u64_le(&mut out, ptr);
                    push_u64_le(&mut out, cookie);
                    got_any = true;
                }
                BinderWork::DeadBinder(cookie) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 12 {
                        let mut q = proc.work.lock_irqsave();
                        q.todo.push_front(item);
                        break;
                    }
                    push_u32_le(&mut out, BR_DEAD_BINDER);
                    push_u64_le(&mut out, cookie);
                    got_any = true;
                }
                BinderWork::ClearDeathDone(cookie) => {
                    if max_bytes < out.len() || max_bytes - out.len() < 12 {
                        let mut q = proc.work.lock_irqsave();
                        q.todo.push_front(item);
                        break;
                    }
                    push_u32_le(&mut out, BR_CLEAR_DEATH_NOTIFICATION_DONE);
                    push_u64_le(&mut out, cookie);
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
                            push_thread_todo_front(&mut q, tid, back);
                        } else {
                            q.todo.push_front(back);
                        }
                        break;
                    }
                    // Install deferred FDs into THIS process's FilesTable and patch mmap frames.
                    if !deferred_fds.is_empty() {
                        if let Some(p) = current_process() {
                            let ft = p.files.lock_irqsave().clone();
                            let al_frames = {
                                let al = proc.alloc.lock_inv();
                                let f = al.borrow().frames.clone();
                                al.unlock();
                                f
                            };
                            if let Some(ref frames) = al_frames {
                                let mut fi: usize = 0;
                                while fi < deferred_fds.len()
                                    invariant 0usize <= fi <= deferred_fds@.len(),
                                    decreases deferred_fds@.len() - fi,
                                {
                                    let (rel_off, ref fref) = deferred_fds[fi];
                                    if let Ok(new_fd) = ft.alloc(0, crate::process::Fd { file: fref.clone(), cloexec: true }) {
                                        let mut fdb = [0u8; 4];
                                        w32(&mut fdb, 0, new_fd as u32);
                                        write_frames(frames, buf_off.saturating_add(rel_off), &fdb);
                                    }
                                    fi += 1;
                                }
                            }
                        }
                    }
                    let uva = proc.user_va.load_relaxed();
                    if (cmd == BR_TRANSACTION || cmd == BR_TRANSACTION_SEC_CTX) && (flags & TF_ONE_WAY) == 0 {
                        let mut saved_sched: Option<BinderSchedState> = None;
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
                        if let Some(ref fp) = from_proc.and_then(|w| w.upgrade()) {
                            let mut q = proc.work.lock_irqsave();
                            ensure_thread_exists(&mut q, tid);
                            if let Some(th) = q.threads.get_mut(&tid) {
                                th.txn_stack.push(BinderActiveTxn {
                                    from_proc_id: fp.id,
                                    from_tid,
                                    saved_sched,
                                });
                            }
                        }
                    }
                    crate::trace::on_ipc_causal(false, "binder", debug_id as u64, proc.pid, data_size);
                    push_u32_le(&mut out, cmd);
                    push_u64_le(&mut out, target_ptr);
                    push_u64_le(&mut out, target_cookie);
                    push_u32_le(&mut out, code);
                    push_u32_le(&mut out, flags);
                    push_u32_le(&mut out, sender_pid as u32);
                    push_u32_le(&mut out, sender_euid);
                    push_u64_le(&mut out, data_size);
                    push_u64_le(&mut out, offsets_size);
                    push_u64_le(&mut out, uva.wrapping_add(buf_off as u64));
                    push_u64_le(&mut out, uva.wrapping_add(offsets_off as u64));
                    if cmd == BR_TRANSACTION_SEC_CTX {
                        let sc_ptr = match secctx_off {
                            Some(so) => uva.wrapping_add(so as u64),
                            None => 0,
                        };
                        push_u64_le(&mut out, sc_ptr);
                    }
                    got_any = true;
                }
            }
            if got_any && (max_bytes < out.len() || max_bytes - out.len() < 68) {
                break;
            }
        }

        if got_any {
            break;
        }
        if nonblock {
            if !out.is_empty() {
                break;
            }
            return Err(EAGAIN);
        }
        if proc.dead.load() {
            return Err(EBADF);
        }
        if crate::signal::pending_for_current() {
            return Err(ERESTARTSYS);
        }
        {
            let mut q = proc.work.lock_irqsave();
            ensure_thread_exists(&mut q, tid);
            if let Some(th) = q.threads.get_mut(&tid) {
                th.waiting = true;
            }
        }
        let woke = proc.wq.wait_until(|| proc_has_work_for_tid(proc, tid) || crate::signal::pending_for_current());
        let _ = woke;
        {
            let mut q = proc.work.lock_irqsave();
            ensure_thread_exists(&mut q, tid);
            if let Some(th) = q.threads.get_mut(&tid) {
                th.waiting = false;
            }
        }
        if crate::signal::pending_for_current() && !proc_has_work_for_tid(proc, tid) {
            return Err(ERESTARTSYS);
        }
        if proc.dead.load() {
            return Err(EBADF);
        }
    }

    if !out.is_empty() {
        copy_to_user_bytes(ubuf.wrapping_add(read_consumed), &out)?;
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
        self.proc.poll_used.store_relaxed(true);
        if proc_has_work_for_tid(&self.proc, current_tid()) { POLLIN } else { 0 }
    }
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> VfsResult<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> VfsResult<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> VfsResult<i64> {
        let tid = current_tid();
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
            let (flags, ptr, cookie) = if cmd == BINDER_SET_CONTEXT_MGR_EXT {
                let mut fbo = [0u8; 24];
                copy_user_bytes(arg, &mut fbo)?;
                (r32(&fbo, 4), r64(&fbo, 8), r64(&fbo, 16))
            } else {
                (FLAT_BINDER_FLAG_ACCEPTS_FDS, 0, 0)
            };
            let mut cs = self.proc.ctx.state.lock_irqsave();
            if let Some(ref existing) = cs.context_mgr {
                if let Some(ow) = existing.owner.upgrade() {
                    if !ow.dead.load() {
                        return Err(EBUSY);
                    }
                }
            }
            let node = Shared::new(BinderNode {
                id: NEXT_BINDER_ID.fetch_add(1),
                owner: Shared::downgrade(&self.proc),
                ptr,
                cookie,
                flags,
                dead_fast: AtomicBoolCell::new(false),
                inner: SpinLock::new(&BINDER_NODE_CLASS, BinderNodeInner {
                    dead: false,
                    strong_refs: 1,
                    weak_refs: 0,
                    death_listeners: Vec::new(),
                }),
            });
            cs.context_mgr = Some(node);
            return Ok(0);
        }
        if cmd == BINDER_THREAD_EXIT {
            let restored = {
                let mut q = self.proc.work.lock_irqsave();
                let top = q.threads.remove(&tid).and_then(|mut th| th.txn_stack.pop());
                top
            };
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
            w32(&mut req, 16, if inner.strong_refs > 0 { 1 } else { 0 });
            w32(&mut req, 20, if inner.weak_refs > 0 { 1 } else { 0 });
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
                {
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
                    }
                }
                tp.wq.wake_all();
                if tp.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
                    global_poll_hub().notify();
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
                match process_read_buffer(&self.proc, read_buffer, read_size, read_consumed, self.nonblock) {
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
            poll_used: AtomicBoolCell::new(false),
            user_va: AtomicU64Cell::new(0),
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
                threads: BTreeMap::new(),
                max_threads: 15,
                is_frozen: false,
                cg_frozen: false,
                sync_recv: false,
                async_recv: false,
                outstanding_txns: 0,
                last_ext_err: (0, 0, 0),
            }),
            wq: WaitQueue::with_class(&BINDER_WQ_CLASS),
            freeze_wq: WaitQueue::with_class(&BINDER_FREEZE_WQ_CLASS),
        });
        self.ctx.state.lock_irqsave().procs.insert(pid, Shared::downgrade(&proc));
        BINDER_FILES.lock().insert(pid_id as usize, Shared::downgrade(&proc));
        {
            let mut all = BINDER_ALL_PROCS.lock();
            all.push(Shared::downgrade(&proc));
            BINDER_PROCS_ACTIVE.store(true);
        }
        let nonblock = (flags & crate::process::O_NONBLOCK) != 0;
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(BinderFile { proc, nonblock }))))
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
        let mut all = BINDER_ALL_PROCS.lock();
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
        let should_wake = {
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
                true
            } else {
                false
            }
        };
        if should_wake {
            p.wq.wake_all();
            if p.poll_used.load_relaxed() && global_poll_hub().sub_count.load_relaxed() != 0 {
                global_poll_hub().notify();
            }
        }
        i += 1;
    }
}

pub fn on_process_exit(pid: u32) {
    if !BINDER_PROCS_ACTIVE.load_relaxed() {
        return;
    }
    let matched: Vec<Shared<BinderProc>> = {
        let mut all = BINDER_ALL_PROCS.lock();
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
            let m = BINDER_CTL_FS_MAP.lock();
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
    BINDER_CTL_FS_MAP.lock().insert(fs_id as usize, Shared::downgrade(&inner));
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
