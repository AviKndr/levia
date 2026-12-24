// SPDX-License-Identifier: Apache-2.0
//! System V IPC -- semaphores, message queues, shared memory -- in one IPC
//! namespace, transcribed from ipc/util.c, ipc/sem.c, ipc/msg.c and
//! ipc/shm.c: the same limits, identifiers (sequence * 32768 + index,
//! allocated cyclically), permission rules and check order, so each errno
//! comes out where Linux's does.
//!
//! One spinlock guards all three tables. A sleeper (semop, msgsnd, msgrcv)
//! records the table's generation and waits for it to move; every change
//! bumps it and wakes the type's queue, and the sleeper retries from the
//! top, as Linux's wakeups make its waiters do.
use crate::perm;
use crate::process;
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use crate::usermm::{self, FileRef, Vma, PAGE, PROT_EXEC, PROT_READ, PROT_WRITE, TASK_SIZE};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;

pub use image_proc::ipc::*;

verus! {

// ipc/msg.c and include/uapi/linux/msg.h
exec static IPC_UNDO_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static MSGMNI: AtomicUsizeCell = AtomicUsizeCell::new(32000);
exec static MSGMAX: AtomicUsizeCell = AtomicUsizeCell::new(8192);
exec static MSGMNB: AtomicUsizeCell = AtomicUsizeCell::new(16384);
// ipc/shm.c and include/uapi/linux/shm.h
exec static SHMMNI: AtomicUsizeCell = AtomicUsizeCell::new(4096);
exec static SHMMAX: AtomicU64Cell = AtomicU64Cell::new(0xffff_ffff_feff_ffffu64);
exec static SHMALL: AtomicU64Cell = AtomicU64Cell::new(0xffff_ffff_feff_ffffu64);
fn msgmni() -> usize { MSGMNI.load() }
fn msgmax() -> usize { MSGMAX.load() }
fn msgmnb() -> usize { MSGMNB.load() }
fn shmmni() -> usize { SHMMNI.load() }
fn shmmax() -> u64 { SHMMAX.load() }
fn shmall() -> u64 { SHMALL.load() }
fn msgpool() -> i32 {
    let kb = msgmni().saturating_mul(msgmnb()) / 1024;
    let cap = i32::MAX as usize;
    if kb < cap { kb as i32 } else { i32::MAX }
}


/// ipcperms(): owner, then group, then other bits; CAP_IPC_OWNER bypasses.
fn ipcperms(p: &Perm, flag: u32) -> bool {
    let c = perm::current();
    ipcperms_cred(p, &c, flag)
}

/// ipcctl_obtain_check()'s rule for IPC_SET and IPC_RMID.
fn owner_or_admin(p: &Perm) -> bool {
    let c = perm::current();
    owner_or_admin_cred(p, &c)
}

fn now_s() -> i64 { (crate::time::realtime_ns() / 1_000_000_000) as i64 }

fn tgid() -> i32 {
    match process::current_process() {
        Some(p) => p.pid as i32,
        None => 0,
    }
}

fn ceil_div_u64(n: u64, d: u64) -> (r: u64)
    ensures
        d == 0 || n == 0 ==> r == 0,
        d != 0 && n != 0 ==> r == (n - 1) / (d as int) + 1,
{
    if d == 0 || n == 0 {
        0
    } else {
        ((n - 1) / d) + 1
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn ipc_unreachable_loop() -> ! {
    loop {}
}

/// One kind's identifiers (struct ipc_ids).
struct Ids<T> {
    slots: BTreeMap<usize, (Perm, T)>,
    last: Option<usize>,
    seq: u32,
    in_use: usize,
}

impl<T> Ids<T> {
    fn new() -> Ids<T> {
        Ids { slots: BTreeMap::new(), last: None, seq: 0, in_use: 0 }
    }

    fn id_of(&self, idx: usize) -> i32 {
        let p = match self.slots.get(&idx) {
            Some((perm, _)) => perm,
            None => return 0,
        };
        if p.seq <= IPCID_SEQ_MAX && idx < IPCMNI {
            encode_ipc_id(p.seq, idx)
        } else {
            #[verifier::truncate]
            let raw = (p.seq as usize).saturating_mul(IPCMNI).saturating_add(idx) as i32;
            raw
        }
    }

    /// ipc_idr_alloc(): cyclic from the last index used; the sequence
    /// number moves on each time the search wraps, or honor *_next_id if set.
    fn alloc(&mut self, mni: usize, next_id: &mut i32, mut p: Perm, obj: T) -> Result<i32, (i32, T)> {
        let req = vfs::vops::mem_replace(next_id, -1i32);
        if self.in_use >= mni {
            return Err((ENOSPC, obj));
        }
        if let Some((seq, idx)) = decode_ipc_id(req) {
            if !self.slots.contains_key(&idx) {
                p.seq = seq;
                self.slots.insert(idx, (p, obj));
                self.in_use += 1;
                return Ok(self.id_of(idx));
            }
        }
        let start = match self.last {
            Some(l) => l.saturating_add(1),
            None => 0,
        };
        let mut found: Option<usize> = None;
        let mut i: usize = if start < mni { start } else { mni };
        while i < mni
            invariant
                0 <= i <= mni,
            decreases mni - i,
        {
            if !self.slots.contains_key(&i) {
                found = Some(i);
                break;
            }
            i += 1;
        }
        if found.is_none() {
            let wrap_end = if start < mni { start } else { mni };
            let mut j: usize = 0;
            while j < wrap_end
                invariant
                    0 <= j <= wrap_end,
                decreases wrap_end - j,
            {
                if !self.slots.contains_key(&j) {
                    found = Some(j);
                    break;
                }
                j += 1;
            }
        }
        let idx = match found {
            Some(ix) => ix,
            None => return Err((ENOSPC, obj)),
        };
        if let Some(l) = self.last {
            if idx <= l {
                self.seq = next_ipc_seq(self.seq);
            }
        }
        self.last = Some(idx);
        p.seq = self.seq;
        self.slots.insert(idx, (p, obj));
        self.in_use += 1;
        Ok(self.id_of(idx))
    }

    /// ipc_obtain_object_check(): the index must hold an object of the
    /// same sequence number.
    fn idx(&self, id: i32) -> Result<usize, i32> {
        let (seq, idx) = match decode_ipc_id(id) {
            Some(pair) => pair,
            None => return Err(EINVAL),
        };
        match self.slots.get(&idx) {
            Some((p, _)) if p.seq == seq => Ok(idx),
            _ => Err(EINVAL),
        }
    }

    /// ipc_obtain_object(): by index alone (the *_STAT commands).
    fn at(&self, idx: i32) -> Result<usize, i32> {
        if idx >= 0 && self.slots.contains_key(&(idx as usize)) {
            Ok(idx as usize)
        } else {
            Err(EINVAL)
        }
    }

    fn get(&mut self, idx: usize) -> &mut (Perm, T) {
        match self.slots.get_mut(&idx) {
            Some(v) => v,
            None => ipc_unreachable_loop(),
        }
    }

    fn by_key(&self, key: i32) -> Option<usize> {
        let keys = vfs::vops::btree_keys(&self.slots);
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            let i = keys[ki];
            if let Some((p, _)) = self.slots.get(&i) {
                if p.key == key {
                    return Some(i);
                }
            }
            ki += 1;
        }
        None
    }

    fn remove(&mut self, idx: usize) -> Option<(Perm, T)> {
        let o = self.slots.remove(&idx);
        if o.is_some() {
            self.in_use = self.in_use.saturating_sub(1);
        }
        o
    }

    /// ipc_get_maxidx(), as the *_INFO commands return it.
    fn max_idx(&self) -> i64 {
        let mut max_i: i64 = 0;
        let keys = vfs::vops::btree_keys(&self.slots);
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            max_i = keys[ki] as i64;
            ki += 1;
        }
        max_i
    }
}

struct SemSet {
    sems: Vec<Sem>,
    otime: i64,
    ctime: i64,
}

struct MsgQ {
    msgs: VecDeque<(i64, Vec<u8>)>,
    cbytes: usize,
    qbytes: usize,
    stime: i64,
    rtime: i64,
    ctime: i64,
    lspid: i32,
    lrpid: i32,
}

struct Shm {
    size: u64,
    huge_pages: u64,
    file: Arc<FileRef>,
    /// Live-attach token shared across `ShmAttach` handles (weak count is active attachments).
    att: WeakShared<u64>,
    atime: i64,
    dtime: i64,
    ctime: i64,
    cpid: i32,
    lpid: i32,
}

/// Carried by every VMA of an attached segment; forks and splits clone it.
/// The last one gone drops its `Shared<u64>` token and may destroy the segment.
pub struct ShmAttach {
    id: i32,
    seq: u64,
    ipc: Arc<IpcNs>,
    tok: Option<Shared<u64>>,
}

impl Clone for ShmAttach {
    fn clone(&self) -> Self {
        let tok = match self.tok {
            Some(ref t) => Some(t.clone()),
            None => None,
        };
        ShmAttach {
            id: self.id,
            seq: self.seq,
            ipc: self.ipc.clone(),
            tok,
        }
    }
}

pub(crate) struct State {
    sem: Ids<SemSet>,
    msg: Ids<MsgQ>,
    shm: Ids<Shm>,
    sem_next_id: i32,
    msg_next_id: i32,
    shm_next_id: i32,
    /// SEM_UNDO adjustments, per (process, semaphore set id).
    undo: BTreeMap<(i32, i32), Vec<i32>>,
    used_sems: usize,
    shm_tot: u64,
    msg_hdrs: usize,
    msg_bytes: usize,
    sem_gen: u64,
    msg_gen: u64,
}

exec static SHM_ATT_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);
exec static IPC_CLASS: LockClass = LockClass::new("sysv_ipc");
exec static INIT_IPC_CLASS: LockClass = LockClass::new("init_ipc_ns");

pub struct IpcNs {
    pub id: u32,
    pub owner: Arc<crate::nsproxy::UserNs>,
    pub(crate) state: SpinLock<State>,
}

exec static INIT_IPC: SpinLock<Option<Arc<IpcNs>>> = SpinLock::new(&INIT_IPC_CLASS, None);

impl IpcNs {
    fn new_state() -> State {
        State {
            sem: Ids::new(),
            msg: Ids::new(),
            shm: Ids::new(),
            sem_next_id: -1,
            msg_next_id: -1,
            shm_next_id: -1,
            undo: BTreeMap::new(),
            used_sems: 0,
            shm_tot: 0,
            msg_hdrs: 0,
            msg_bytes: 0,
            sem_gen: 0,
            msg_gen: 0,
        }
    }
}

pub fn init_ns(owner: Arc<crate::nsproxy::UserNs>) -> Arc<IpcNs> {
    let mut g = INIT_IPC.lock_irqsave();
    if let Some(ref existing) = *g {
        return existing.clone();
    }
    let ns = Arc::new(IpcNs {
        id: 0,
        owner,
        state: SpinLock::new(&IPC_CLASS, IpcNs::new_state()),
    });
    *g = Some(ns.clone());
    ns
}

pub fn new_ns(id: u32, owner: Arc<crate::nsproxy::UserNs>) -> Arc<IpcNs> {
    Arc::new(IpcNs {
        id,
        owner,
        state: SpinLock::new(&IPC_CLASS, IpcNs::new_state()),
    })
}

fn current_ipc() -> Arc<IpcNs> {
    crate::nsproxy::current().ipc
}

exec static SEM_WQ_CLASS: LockClass = LockClass::new("sysv_sem_wq");
exec static SEM_WQ: WaitQueue = WaitQueue::with_class(&SEM_WQ_CLASS);
exec static MSG_WQ_CLASS: LockClass = LockClass::new("sysv_msg_wq");
exec static MSG_WQ: WaitQueue = WaitQueue::with_class(&MSG_WQ_CLASS);

fn deadline_of(timeout: Option<u64>) -> Option<u64> {
    match timeout {
        Some(t) => Some(crate::time::now_ns().saturating_add(t)),
        None => None,
    }
}

/// Sleep until the generation moves on (true), or a signal or the deadline.
fn sleep(ipc: &Arc<IpcNs>, wq: &WaitQueue, is_sem: bool, seen: u64, deadline: Option<u64>) -> bool {
    wq.wait_until_deadline(
        || {
            let st = ipc.state.lock_irqsave();
            let cur = if is_sem { st.sem_gen } else { st.msg_gen };
            cur != seen
        },
        deadline,
        true,
    )
}

// ---- semaphores -----------------------------------------------------------

pub fn sys_semget(key: i32, nsems: i32, flg: u32) -> R {
    if nsems < 0 || nsems as usize > SEMMSL {
        return Err(EINVAL);
    }
    let c = perm::current();
    let ipc = current_ipc();
    let mut st = ipc.state.lock_irqsave();
    if key != IPC_PRIVATE {
        if let Some(idx) = st.sem.by_key(key) {
            if flg & IPC_CREAT != 0 && flg & IPC_EXCL != 0 {
                return Err(EEXIST);
            }
            let used_sems = st.used_sems;
            let in_use = st.sem.in_use;
            let (p, s) = st.sem.get(idx);
            validate_semget_args(nsems, Some(s.sems.len()), used_sems, in_use)?; // sem_more_checks()
            if !ipcperms(p, flg) {
                return Err(EACCES);
            }
            return Ok(st.sem.id_of(idx) as i64);
        }
        if flg & IPC_CREAT == 0 {
            return Err(ENOENT);
        }
    }
    // newary()
    validate_semget_args(nsems, None, st.used_sems, st.sem.in_use)?;
    let n = nsems as usize;
    let mut sems: Vec<Sem> = Vec::new();
    let mut si: usize = 0;
    while si < n
        invariant
            0 <= si <= n,
        decreases n - si,
    {
        sems.push(Sem { val: 0, pid: 0, ncnt: 0, zcnt: 0 });
        si += 1;
    }
    let set = SemSet { sems, otime: 0, ctime: now_s() };
    let st = &mut *st;
    let id = match st.sem.alloc(SEMMNI, &mut st.sem_next_id, Perm::new(key, flg, &c), set) {
        Ok(i) => i,
        Err((e, _)) => return Err(e),
    };
    st.used_sems = st.used_sems.saturating_add(nsems as usize);
    Ok(id as i64)
}

fn semid64(p: &Perm, s: &SemSet) -> Vec<u8> {
    let mut b = Vec::new();
    p.put(&mut b);
    vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(s.otime as u64));
    vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(s.ctime as u64));
    vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(s.sems.len() as u64));
    vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(0u64));
    vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(0u64));
    b
}

fn sem_changed(st: &mut State) {
    st.sem_gen = st.sem_gen.wrapping_add(1);
}

fn zero_undo_for_semid(undo: &mut BTreeMap<(i32, i32), Vec<i32>>, semid: i32, idx_only: Option<usize>) {
    let all_keys = vfs::vops::btree_keys(undo);
    let mut keys: Vec<(i32, i32)> = Vec::new();
    let mut ai: usize = 0;
    while ai < all_keys.len()
        invariant 0 <= ai <= all_keys@.len(),
        decreases all_keys@.len() - ai,
    {
        let k = all_keys[ai];
        if k.1 == semid {
            keys.push(k);
        }
        ai += 1;
    }
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant
            0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        ki += 1;
        if let Some(adj) = undo.get_mut(&k) {
            match idx_only {
                Some(si) => {
                    if si < adj.len() {
                        vfs::vops::vec_set(adj, si, 0i32);
                    }
                }
                None => {
                    let alen = adj.len();
                    let mut j: usize = 0;
                    while j < alen
                        invariant
                            0 <= j <= alen,
                            alen == adj@.len(),
                        decreases alen - j,
                    {
                        vfs::vops::vec_set(adj, j, 0i32);
                        j += 1;
                    }
                }
            }
        }
    }
}

fn remove_undo_for_semid(undo: &mut BTreeMap<(i32, i32), Vec<i32>>, semid: i32) {
    let all_keys = vfs::vops::btree_keys(undo);
    let mut ki: usize = 0;
    while ki < all_keys.len()
        invariant 0 <= ki <= all_keys@.len(),
        decreases all_keys@.len() - ki,
    {
        let k = all_keys[ki];
        if k.1 == semid {
            let _ = undo.remove(&k);
        }
        ki += 1;
    }
}

pub fn sys_semctl(semid: i32, semnum: i32, cmd: i32, arg: u64) -> R {
    if semid < 0 {
        return Err(EINVAL);
    }
    let ipc = current_ipc();
    match cmd {
        IPC_INFO | SEM_INFO => {
            let st = ipc.state.lock_irqsave();
            let (usz, aem) = if cmd == SEM_INFO {
                (st.sem.in_use as i32, st.used_sems as i32)
            } else {
                (SEMUSZ, SEMAEM)
            };
            let semmns = SEMMNS as i32;
            // struct seminfo: semmap semmni semmns semmnu semmsl semopm semume semusz semvmx semaem
            let info: [i32; 10] = [
                semmns,
                SEMMNI as i32,
                semmns,
                semmns,
                SEMMSL as i32,
                SEMOPM as i32,
                SEMUME,
                usz,
                SEMVMX,
                aem,
            ];
            let max = st.sem.max_idx();
            vfs::vops::drop_val(st);
            if write_val(arg, &info).is_err() {
                return Err(EFAULT);
            }
            Ok(max)
        }
        IPC_STAT | SEM_STAT | SEM_STAT_ANY => {
            let mut st = ipc.state.lock_irqsave();
            let idx = if cmd == IPC_STAT { st.sem.idx(semid)? } else { st.sem.at(semid)? };
            let id = st.sem.id_of(idx);
            let (p, s) = st.sem.get(idx);
            if cmd != SEM_STAT_ANY && !ipcperms(p, S_IRUGO) {
                return Err(EACCES);
            }
            let b = semid64(p, s);
            vfs::vops::drop_val(st);
            if copy_to_user(arg, &b).is_err() {
                return Err(EFAULT);
            }
            Ok(if cmd == IPC_STAT { 0 } else { id as i64 })
        }
        GETALL | GETVAL | GETPID | GETNCNT | GETZCNT | SETALL => {
            // semctl_main()
            let nsems = {
                let mut st = ipc.state.lock_irqsave();
                let idx = st.sem.idx(semid)?;
                let (p, s) = st.sem.get(idx);
                if !ipcperms(p, if cmd == SETALL { S_IWUGO } else { S_IRUGO }) {
                    return Err(EACCES);
                }
                s.sems.len()
            };
            match cmd {
                GETALL => {
                    let vals = {
                        let mut st = ipc.state.lock_irqsave();
                        let idx = match st.sem.idx(semid) {
                            Ok(i) => i,
                            Err(_) => return Err(EIDRM),
                        };
                        let s = &st.sem.get(idx).1;
                        let mut out: Vec<u8> = Vec::new();
                        let sn = s.sems.len();
                        let mut si: usize = 0;
                        while si < sn
                            invariant
                                0 <= si <= sn,
                                sn == s.sems@.len(),
                            decreases sn - si,
                        {
                            #[verifier::truncate]
                            let v16 = s.sems[si].val as u16;
                            vfs::vops::vec_extend_from_slice(&mut out, &vfs::vops::u16_to_le(v16));
                            si += 1;
                        }
                        out
                    };
                    if copy_to_user(arg, &vals).is_err() {
                        return Err(EFAULT);
                    }
                    return Ok(0);
                }
                SETALL => {
                    if nsems > SEMMSL * 16 {
                        return Err(EINVAL);
                    }
                    let mut raw = vfs::vops::vec_zeroed(nsems * 2);
                    if copy_from_user(&mut raw, arg).is_err() {
                        return Err(EFAULT);
                    }
                    let mut vals: Vec<u16> = Vec::new();
                    let rlen = raw.len();
                    let mut vi: usize = 0;
                    if rlen >= 2 {
                        let lim = rlen - 2;
                        while vi <= lim
                            invariant
                                0 <= vi <= rlen,
                                rlen == raw@.len(),
                                lim == rlen - 2,
                            decreases rlen - vi,
                        {
                            let v = vfs::vops::u16_from_le([raw[vi], raw[vi + 1]]);
                            if (v as i32) > SEMVMX {
                                return Err(ERANGE);
                            }
                            vals.push(v);
                            vi += 2;
                        }
                    }
                    let pid = tgid();
                    let mut st = ipc.state.lock_irqsave();
                    let idx = match st.sem.idx(semid) {
                        Ok(i) => i,
                        Err(_) => return Err(EIDRM),
                    };
                    {
                        let s = &mut st.sem.get(idx).1;
                        let vn = vals.len();
                        let sn = s.sems.len();
                        let cnt = if vn < sn { vn } else { sn };
                        let mut i: usize = 0;
                        while i < cnt
                            invariant
                                0 <= i <= cnt,
                                cnt <= vals@.len(),
                                cnt <= s.sems@.len(),
                            decreases cnt - i,
                        {
                            let mut sm = s.sems[i];
                            sm.val = vals[i] as i32;
                            sm.pid = pid;
                            vfs::vops::vec_set(&mut s.sems, i, sm);
                            i += 1;
                        }
                        s.ctime = now_s();
                    }
                    zero_undo_for_semid(&mut st.undo, semid, None);
                    sem_changed(&mut st);
                    vfs::vops::drop_val(st);
                    SEM_WQ.wake_all();
                    return Ok(0);
                }
                _ => {}
            }
            if semnum < 0 || semnum as usize >= nsems {
                return Err(EINVAL);
            }
            let mut st = ipc.state.lock_irqsave();
            let idx = match st.sem.idx(semid) {
                Ok(i) => i,
                Err(_) => return Err(EIDRM),
            };
            let s_vec = &st.sem.get(idx).1.sems;
            if (semnum as usize) >= s_vec.len() {
                return Err(EINVAL);
            }
            let s = s_vec[semnum as usize];
            Ok(match cmd {
                GETVAL => s.val,
                GETPID => s.pid,
                GETNCNT => s.ncnt as i32,
                _ => s.zcnt as i32,
            } as i64)
        }
        SETVAL => {
            // semctl_setval(): the int is the union's low half on little-endian
            #[verifier::truncate]
            let val32 = arg as u32;
            #[verifier::truncate]
            let val = val32 as i32;
            validate_semctl_setval(val)?;
            let pid = tgid();
            let mut st = ipc.state.lock_irqsave();
            let idx = st.sem.idx(semid)?;
            let (p, s) = st.sem.get(idx);
            if semnum < 0 || semnum as usize >= s.sems.len() {
                return Err(EINVAL);
            }
            if !ipcperms(p, S_IWUGO) {
                return Err(EACCES);
            }
            let sidx = semnum as usize;
            let mut sm = s.sems[sidx];
            sm.val = val;
            sm.pid = pid;
            vfs::vops::vec_set(&mut s.sems, sidx, sm);
            s.ctime = now_s();
            zero_undo_for_semid(&mut st.undo, semid, Some(sidx));
            sem_changed(&mut st);
            vfs::vops::drop_val(st);
            SEM_WQ.wake_all();
            Ok(0)
        }
        IPC_SET | IPC_RMID => {
            let mut buf = [0u8; 88];
            if cmd == IPC_SET {
                if copy_from_user(&mut buf, arg).is_err() {
                    return Err(EFAULT);
                }
            }
            let mut st = ipc.state.lock_irqsave();
            let idx = st.sem.idx(semid)?;
            let (p, s) = st.sem.get(idx);
            if !owner_or_admin(p) {
                return Err(EPERM);
            }
            if cmd == IPC_SET {
                p.update(&buf[..48])?;
                s.ctime = now_s();
                return Ok(0);
            }
            // freeary(): sleepers see EIDRM, undo structures die with it
            let set_len = match st.sem.remove(idx) {
                Some((_, set)) => set.sems.len(),
                None => 0,
            };
            st.used_sems = st.used_sems.saturating_sub(set_len);
            remove_undo_for_semid(&mut st.undo, semid);
            sem_changed(&mut st);
            vfs::vops::drop_val(st);
            SEM_WQ.wake_all();
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

/// perform_atomic_semop_slow(): in order, undone on the first that cannot
/// go now (with IPC_NOWAIT: EAGAIN) or would leave the range (ERANGE).
fn perform(s: &mut SemSet, ops: &Vec<SemOp>, un: Option<&mut Vec<i32>>, pid: i32) -> (res: Op)
    ensures
        match res {
            Op::Block(bi) => bi < ops@.len(),
            _ => true,
        },
{
    let has_undo = un.is_some();
    let slen = s.sems.len();
    let olen = ops.len();
    let mut oi: usize = 0;
    while oi < olen
        invariant
            0 <= oi <= olen,
            olen == ops@.len(),
            slen == s.sems@.len(),
            forall|j: int| 0 <= j < oi ==> ((#[trigger] ops@[j]).num as usize) < slen,
            forall|j: int| 0 <= j < oi && ((#[trigger] ops@[j]).flg & SEM_UNDO) != 0i16 ==> has_undo,
        decreases olen - oi,
    {
        let o = ops[oi];
        if (o.num as usize) >= slen || ((o.flg & SEM_UNDO) != 0 && !has_undo) {
            return Op::Err(EINVAL);
        }
        oi += 1;
    }
    let mut si: usize = 0;
    while si < slen
        invariant
            0 <= si <= slen,
            slen == s.sems@.len(),
            forall|j: int| 0 <= j < olen ==> ((#[trigger] ops@[j]).num as usize) < slen,
            forall|j: int| 0 <= j < olen && ((#[trigger] ops@[j]).flg & SEM_UNDO) != 0i16 ==> has_undo,
            forall|k: int| 0 <= k < si ==> spec_valid_semval((#[trigger] s.sems@[k]).val),
        decreases slen - si,
    {
        if s.sems[si].val < 0 || s.sems[si].val > SEMVMX {
            return Op::Err(EINVAL);
        }
        si += 1;
    }
    let mut dummy_undo = Vec::new();
    let undo_ref = match un {
        Some(u) => u,
        None => &mut dummy_undo,
    };
    if has_undo {
        if undo_ref.len() != slen {
            return Op::Err(EINVAL);
        }
        let ulen = undo_ref.len();
        let mut ui: usize = 0;
        while ui < ulen
            invariant
                0 <= ui <= ulen,
                ulen == slen,
                ulen == undo_ref@.len(),
                forall|k: int| 0 <= k < ui ==> spec_valid_undo(#[trigger] undo_ref@[k]),
            decreases ulen - ui,
        {
            let a = undo_ref[ui];
            if a < (-SEMAEM - 1) || a > SEMAEM {
                return Op::Err(EINVAL);
            }
            ui += 1;
        }
    }
    perform_semops(&mut s.sems, ops, undo_ref, has_undo, pid)
}

fn sem_uncount(st: &mut State, semid: i32, counted: &mut Option<(usize, bool)>) {
    if let Some((n, zero)) = counted.take() {
        if let Ok(idx) = st.sem.idx(semid) {
            let s = &mut st.sem.get(idx).1;
            if n < s.sems.len() {
                let mut sm = s.sems[n];
                if zero {
                    sm.zcnt = sm.zcnt.saturating_sub(1);
                } else {
                    sm.ncnt = sm.ncnt.saturating_sub(1);
                }
                vfs::vops::vec_set(&mut s.sems, n, sm);
            }
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_semtimedop(semid: i32, sops: u64, nsops: u32, timeout: u64) -> R {
    // ksys_semtimedop(): the timespec is fetched before anything is checked
    let t: Option<[i64; 2]> = if timeout != 0 {
        let ts: [i64; 2] = match read_val(timeout) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        Some(ts)
    } else {
        None
    };
    validate_semop_args(semid, nsops)?;
    let mut raw = vfs::vops::vec_zeroed(nsops as usize * 6);
    if copy_from_user(&mut raw, sops).is_err() {
        return Err(EFAULT);
    }
    let mut ops: Vec<SemOp> = Vec::new();
    let mut max: usize = 0;
    let mut undos = false;
    let mut alter = false;
    let mut ri: usize = 0;
    let rlen = raw.len();
    if rlen >= 6 {
        let lim = rlen - 6;
        while ri <= lim
            invariant
                0 <= ri <= rlen,
                rlen == raw@.len(),
                lim == rlen - 6,
            decreases rlen - ri,
        {
            let num = vfs::vops::u16_from_le([raw[ri], raw[ri + 1]]);
            let op = vfs::vops::i16_from_le([raw[ri + 2], raw[ri + 3]]);
            let flg = vfs::vops::i16_from_le([raw[ri + 4], raw[ri + 5]]);
            if (num as usize) > max {
                max = num as usize;
            }
            if flg & SEM_UNDO != 0 {
                undos = true;
            }
            if op != 0 {
                alter = true;
            }
            ops.push(SemOp { num, op, flg });
            ri += 6;
        }
    }
    let deadline = match t {
        Some([s, ns]) => {
            if s < 0 || ns < 0 || ns >= 1_000_000_000 {
                return Err(EINVAL);
            }
            deadline_of(Some((s as u64).saturating_mul(1_000_000_000).saturating_add(ns as u64)))
        }
        None => None,
    };
    let pid = tgid();
    let mut first = true;
    // the semaphore this task is counted as waiting on (GETNCNT/GETZCNT)
    let mut counted: Option<(usize, bool)> = None;
    let ipc = current_ipc();
    loop {
        let seen = {
            let mut st = ipc.state.lock_irqsave();
            let idx = match st.sem.idx(semid) {
                Ok(i) => i,
                Err(e) => return Err(if first { e } else { EIDRM }),
            };
            let (p, s) = st.sem.get(idx);
            if first {
                if max >= s.sems.len() {
                    return Err(EFBIG);
                }
                if !ipcperms(p, if alter { S_IWUGO } else { S_IRUGO }) {
                    return Err(EACCES);
                }
            }
            let nsems = s.sems.len();
            // find_alloc_undo(): made on first use, kept whatever the outcome
            let mut un = if undos {
                match st.undo.remove(&(pid, semid)) {
                    Some(v) => Some(v),
                    None => {
                        let mut v: Vec<i32> = Vec::new();
                        let mut ui: usize = 0;
                        while ui < nsems
                            invariant
                                0 <= ui <= nsems,
                            decreases nsems - ui,
                        {
                            v.push(0i32);
                            ui += 1;
                        }
                        Some(v)
                    }
                }
            } else {
                None
            };
            let r = {
                let s = &mut st.sem.get(idx).1;
                let res = perform(s, &ops, un.as_mut(), pid);
                if let Op::Done = res {
                    s.otime = now_s();
                }
                res
            };
            if let Some(u) = un {
                st.undo.insert((pid, semid), u);
                IPC_UNDO_ACTIVE.store(true);
            }
            match r {
                Op::Done => {
                    sem_uncount(&mut st, semid, &mut counted);
                    sem_changed(&mut st);
                    vfs::vops::drop_val(st);
                    SEM_WQ.wake_all();
                    return Ok(0);
                }
                Op::Err(e) => {
                    sem_uncount(&mut st, semid, &mut counted);
                    return Err(e);
                }
                Op::Block(i) => {
                    if i >= ops.len() {
                        return Err(EINVAL);
                    }
                    let n = ops[i].num as usize;
                    let op = ops[i].op;
                    let same = match counted {
                        Some((cn, cz)) => cn == n && cz == (op == 0),
                        None => false,
                    };
                    if !same {
                        sem_uncount(&mut st, semid, &mut counted);
                        let s = &mut st.sem.get(idx).1;
                        if n < s.sems.len() {
                            let mut sm = s.sems[n];
                            if op == 0 {
                                sm.zcnt = sm.zcnt.saturating_add(1);
                            } else {
                                sm.ncnt = sm.ncnt.saturating_add(1);
                            }
                            vfs::vops::vec_set(&mut s.sems, n, sm);
                        }
                        counted = Some((n, op == 0));
                    }
                }
            }
            st.sem_gen
        };
        first = false;
        if !sleep(&ipc, &SEM_WQ, true, seen, deadline) {
            let mut st = ipc.state.lock_irqsave();
            if st.sem_gen != seen {
                continue; // it moved as the wait ended: retry first
            }
            sem_uncount(&mut st, semid, &mut counted);
            if st.sem.idx(semid).is_err() {
                return Err(EIDRM);
            }
            return Err(if crate::signal::pending_for_current() { crate::signal::EINTR } else { EAGAIN });
        }
    }
}

pub fn sys_semop(semid: i32, sops: u64, nsops: u32) -> R {
    sys_semtimedop(semid, sops, nsops, 0)
}

/// exit_sem(): a process's SEM_UNDO adjustments are applied as it goes,
/// clamped into range.
pub fn exit(pid: u32) {
    if !IPC_UNDO_ACTIVE.load_relaxed() {
        return;
    }
    let pid = pid as i32;
    let ipc = current_ipc();
    let mut st = ipc.state.lock_irqsave();
    let all_keys = vfs::vops::btree_keys(&st.undo);
    let mut keys: Vec<(i32, i32)> = Vec::new();
    let mut ai: usize = 0;
    while ai < all_keys.len()
        invariant 0 <= ai <= all_keys@.len(),
        decreases all_keys@.len() - ai,
    {
        let k = all_keys[ai];
        if k.0 == pid {
            keys.push(k);
        }
        ai += 1;
    }
    if keys.is_empty() {
        return;
    }
    let kn = keys.len();
    let mut ki: usize = 0;
    while ki < kn
        invariant
            0 <= ki <= kn,
            kn == keys@.len(),
        decreases kn - ki,
    {
        let k = keys[ki];
        ki += 1;
        let adj = match st.undo.remove(&k) {
            Some(v) => v,
            None => continue,
        };
        let idx = match st.sem.idx(k.1) {
            Ok(i) => i,
            Err(_) => continue,
        };
        let s = &mut st.sem.get(idx).1;
        let an = adj.len();
        let sn = s.sems.len();
        let cnt = if an < sn { an } else { sn };
        let mut i: usize = 0;
        while i < cnt
            invariant
                0 <= i <= cnt,
                cnt <= adj@.len(),
                cnt <= s.sems@.len(),
            decreases cnt - i,
        {
            let a = adj[i];
            if a != 0 {
                let mut sm = s.sems[i];
                if sm.val >= 0 && sm.val <= SEMVMX && a >= (-SEMAEM - 1) && a <= SEMAEM {
                    sm.val = apply_exit_undo_val(sm.val, a);
                } else {
                    let sum = (sm.val as i64) + (a as i64);
                    sm.val = if sum < 0 { 0 } else if sum > SEMVMX as i64 { SEMVMX } else { sum as i32 };
                }
                sm.pid = pid;
                vfs::vops::vec_set(&mut s.sems, i, sm);
            }
            i += 1;
        }
    }
    sem_changed(&mut st);
    vfs::vops::drop_val(st);
    SEM_WQ.wake_all();
}

// ---- message queues -------------------------------------------------------

pub fn sys_msgget(key: i32, flg: u32) -> R {
    let c = perm::current();
    let ipc = current_ipc();
    let mut st = ipc.state.lock_irqsave();
    if key != IPC_PRIVATE {
        if let Some(idx) = st.msg.by_key(key) {
            if flg & IPC_CREAT != 0 && flg & IPC_EXCL != 0 {
                return Err(EEXIST);
            }
            if !ipcperms(&st.msg.get(idx).0, flg) {
                return Err(EACCES);
            }
            return Ok(st.msg.id_of(idx) as i64);
        }
        if flg & IPC_CREAT == 0 {
            return Err(ENOENT);
        }
    }
    let q = MsgQ {
        msgs: VecDeque::new(),
        cbytes: 0,
        qbytes: msgmnb(),
        stime: 0,
        rtime: 0,
        ctime: now_s(),
        lspid: 0,
        lrpid: 0,
    };
    let st = &mut *st;
    let id = match st.msg.alloc(msgmni(), &mut st.msg_next_id, Perm::new(key, flg, &c), q) {
        Ok(i) => i,
        Err((e, _)) => return Err(e),
    };
    Ok(id as i64)
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_msgsnd(id: i32, msgp: u64, sz: u64, flg: u32) -> R {
    let mtype: i64 = match read_val(msgp) {
        Ok(v) => v,
        Err(()) => return Err(EFAULT),
    };
    let sz_usize = validate_msgsnd_args(sz, id, mtype, msgmax())?;
    let mut text = vfs::vops::vec_zeroed(sz_usize);
    if copy_from_user(&mut text, msgp + 8).is_err() {
        return Err(EFAULT);
    }
    let pid = tgid();
    let mut first = true;
    let mut text = Some(text);
    let ipc = current_ipc();
    loop {
        let seen = {
            let mut st = ipc.state.lock_irqsave();
            let idx = match st.msg.idx(id) {
                Ok(i) => i,
                Err(e) => return Err(if first { e } else { EIDRM }),
            };
            let (p, q) = st.msg.get(idx);
            if !ipcperms(p, S_IWUGO) {
                return Err(EACCES);
            }
            // msg_fits_inqueue()
            if msg_fits_in_queue(sz_usize, q.cbytes, q.msgs.len(), q.qbytes) {
                if let Some(tvec) = text.take() {
                    q.msgs.push_back((mtype, tvec));
                }
                q.cbytes = q.cbytes.saturating_add(sz_usize);
                q.lspid = pid;
                q.stime = now_s();
                st.msg_hdrs = st.msg_hdrs.saturating_add(1);
                st.msg_bytes = st.msg_bytes.saturating_add(sz_usize);
                st.msg_gen = st.msg_gen.wrapping_add(1);
                vfs::vops::drop_val(st);
                MSG_WQ.wake_all();
                return Ok(0);
            }
            if flg & IPC_NOWAIT != 0 {
                return Err(EAGAIN);
            }
            st.msg_gen
        };
        first = false;
        if !sleep(&ipc, &MSG_WQ, false, seen, None) && crate::signal::pending_for_current() {
            return Err(crate::signal::EINTR);
        }
    }
}

/// find_msg() under convert_mode()'s search modes.
fn find_msg(q: &MsgQ, typ: i64, flg: u32) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < q.msgs@.len(),
{
    let n = q.msgs.len();
    let mut types: Vec<i64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == q.msgs@.len(),
            types@.len() == i,
        decreases n - i,
    {
        types.push(q.msgs[i].0);
        i += 1;
    }
    find_msg_idx(&types, typ, flg)
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_msgrcv(id: i32, msgp: u64, sz: u64, typ: i64, flg: u32) -> R {
    let sz_usize = validate_msgrcv_args(id, sz, flg)?;
    let pid = tgid();
    let mut first = true;
    let ipc = current_ipc();
    #[allow(unused_assignments)]
    let mut msg_opt: Option<(i64, Vec<u8>)> = None;
    loop {
        let seen = {
            let mut st = ipc.state.lock_irqsave();
            let idx = match st.msg.idx(id) {
                Ok(i) => i,
                Err(e) => return Err(if first { e } else { EIDRM }),
            };
            let (p, q) = st.msg.get(idx);
            if !ipcperms(p, S_IRUGO) {
                return Err(EACCES);
            }
            if let Some(i) = find_msg(q, typ, flg) {
                let len = q.msgs[i].1.len();
                if sz_usize < len && flg & MSG_NOERROR == 0 {
                    return Err(E2BIG);
                }
                if flg & MSG_COPY != 0 {
                    // copy_msg() into a buffer of min(bufsz, msgmax)
                    if !msg_copy_len_ok(len, sz_usize, msgmax()) {
                        return Err(EINVAL);
                    }
                    msg_opt = Some((q.msgs[i].0, q.msgs[i].1.clone()));
                    break;
                }
                let m = match q.msgs.remove(i) {
                    Some(pair) => pair,
                    None => {
                        msg_opt = Some((0, Vec::new()));
                        break;
                    }
                };
                q.cbytes = q.cbytes.saturating_sub(len);
                q.rtime = now_s();
                q.lrpid = pid;
                st.msg_hdrs = st.msg_hdrs.saturating_sub(1);
                st.msg_bytes = st.msg_bytes.saturating_sub(len);
                st.msg_gen = st.msg_gen.wrapping_add(1);
                vfs::vops::drop_val(st);
                MSG_WQ.wake_all();
                msg_opt = Some(m);
                break;
            }
            if flg & IPC_NOWAIT != 0 {
                return Err(ENOMSG);
            }
            st.msg_gen
        };
        first = false;
        if !sleep(&ipc, &MSG_WQ, false, seen, None) && crate::signal::pending_for_current() {
            return Err(crate::signal::EINTR);
        }
    }
    let (mtype, text) = match msg_opt {
        Some(pair) => pair,
        None => return Err(EINVAL),
    };
    let n = if text.len() < (sz as usize) { text.len() } else { sz as usize };
    if write_val(msgp, &mtype).is_err() {
        return Err(EFAULT);
    }
    if copy_to_user(msgp + 8, &text[..n]).is_err() {
        return Err(EFAULT);
    }
    Ok(n as i64)
}

pub fn sys_msgctl(id: i32, cmd: i32, buf: u64) -> R {
    if id < 0 || cmd < 0 {
        return Err(EINVAL);
    }
    let ipc = current_ipc();
    match cmd {
        IPC_INFO | MSG_INFO => {
            let st = ipc.state.lock_irqsave();
            let (pool, map, tql) = if cmd == MSG_INFO {
                let cap = i32::MAX as usize;
                let h = if st.msg_hdrs < cap { st.msg_hdrs as i32 } else { i32::MAX };
                let b = if st.msg_bytes < cap { st.msg_bytes as i32 } else { i32::MAX };
                (st.msg.in_use as i32, h, b)
            } else {
                (msgpool(), msgmnb() as i32, msgmnb() as i32)
            };
            let max = st.msg.max_idx();
            vfs::vops::drop_val(st);
            // struct msginfo: msgpool msgmap msgmax msgmnb msgmni msgssz msgtql msgseg
            let mut b: Vec<u8> = Vec::new();
            let vals = [pool, map, msgmax() as i32, msgmnb() as i32, msgmni() as i32, MSGSSZ, tql];
            let mut vi: usize = 0;
            while vi < 7
                invariant 0 <= vi <= 7,
                decreases 7 - vi,
            {
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::i32_to_le(vals[vi]));
                vi += 1;
            }
            vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u16_to_le(MSGSEG));
            b.push(0);
            b.push(0);
            if copy_to_user(buf, &b).is_err() {
                return Err(EFAULT);
            }
            Ok(max)
        }
        IPC_STAT | MSG_STAT | MSG_STAT_ANY => {
            let mut st = ipc.state.lock_irqsave();
            let idx = if cmd == IPC_STAT { st.msg.idx(id)? } else { st.msg.at(id)? };
            let full = st.msg.id_of(idx);
            let (p, q) = st.msg.get(idx);
            if cmd != MSG_STAT_ANY && !ipcperms(p, S_IRUGO) {
                return Err(EACCES);
            }
            let mut b: Vec<u8> = Vec::new();
            p.put(&mut b);
            let u64_vals = [q.stime as u64, q.rtime as u64, q.ctime as u64, q.cbytes as u64, q.msgs.len() as u64, q.qbytes as u64];
            let mut ui: usize = 0;
            while ui < 6
                invariant 0 <= ui <= 6,
                decreases 6 - ui,
            {
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(u64_vals[ui]));
                ui += 1;
            }
            vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::i32_to_le(q.lspid));
            vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::i32_to_le(q.lrpid));
            let zeros = [0u8; 16];
            vfs::vops::vec_extend_from_slice(&mut b, &zeros);
            vfs::vops::drop_val(st);
            if copy_to_user(buf, &b).is_err() {
                return Err(EFAULT);
            }
            Ok(if cmd == IPC_STAT { 0 } else { full as i64 })
        }
        IPC_SET | IPC_RMID => {
            let mut b = [0u8; 120];
            if cmd == IPC_SET {
                if copy_from_user(&mut b, buf).is_err() {
                    return Err(EFAULT);
                }
            }
            let mut st = ipc.state.lock_irqsave();
            let idx = st.msg.idx(id)?;
            let (p, q) = st.msg.get(idx);
            if !owner_or_admin(p) {
                return Err(EPERM);
            }
            if cmd == IPC_SET {
                let qbytes = vfs::vops::u64_from_le([b[88], b[89], b[90], b[91], b[92], b[93], b[94], b[95]]);
                if qbytes > msgmnb() as u64 && !perm::has(perm::CAP_SYS_RESOURCE) {
                    return Err(EPERM);
                }
                p.update(&b[..48])?;
                q.qbytes = qbytes as usize;
                q.ctime = now_s();
            } else {
                if let Some((_, q)) = st.msg.remove(idx) {
                    st.msg_hdrs = st.msg_hdrs.saturating_sub(q.msgs.len());
                    st.msg_bytes = st.msg_bytes.saturating_sub(q.cbytes);
                }
            }
            st.msg_gen = st.msg_gen.wrapping_add(1);
            vfs::vops::drop_val(st);
            MSG_WQ.wake_all();
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

// ---- shared memory --------------------------------------------------------

fn nattch(s: &Shm) -> u64 {
    s.att.strong_count() as u64
}

fn shm_find_existing(st: &mut State, key: i32, size: u64, flg: u32) -> Option<R> {
    if key == IPC_PRIVATE {
        return None;
    }
    let idx = match st.shm.by_key(key) {
        Some(i) => i,
        None => return if flg & IPC_CREAT == 0 { Some(Err(ENOENT)) } else { None },
    };
    if flg & IPC_CREAT != 0 && flg & IPC_EXCL != 0 {
        return Some(Err(EEXIST));
    }
    let (p, s) = st.shm.get(idx);
    if s.size < size {
        return Some(Err(EINVAL)); // shm_more_checks()
    }
    if !ipcperms(p, flg) {
        return Some(Err(EACCES));
    }
    Some(Ok(st.shm.id_of(idx) as i64))
}

pub fn sys_shmget(key: i32, size: u64, flg: u32) -> R {
    let c = perm::current();
    let ipc = current_ipc();
    if let Some(r) = shm_find_existing(&mut ipc.state.lock_irqsave(), key, size, flg) {
        return r;
    }
    // newseg()
    if size < SHMMIN || size > shmmax() {
        return Err(EINVAL);
    }
    let (pages, rounded_bytes) = match shm_round_pages(size) {
        Some(pair) => pair,
        None => return Err(EINVAL),
    };
    let mut huge_pages = 0u64;
    let file = if flg & SHM_HUGETLB != 0 {
        let shift = (flg >> 26) & 0x3f;
        if shift != 0 && shift != usermm::HUGE_PAGE_SHIFT {
            return Err(EINVAL);
        }
        if !c.has(CAP_IPC_LOCK) {
            return Err(EPERM);
        }
        let n_huge = ceil_div_u64(size, usermm::HUGE_PAGE_SIZE);
        huge_pages = n_huge;
        match usermm::hugetlb_anon_mapping(n_huge.saturating_mul(usermm::HUGE_PAGE_SIZE), n_huge) {
            Some(f) => f,
            None => return Err(ENOMEM),
        }
    } else {
        let (fs, ino) = match usermm::shm_file(rounded_bytes, "SYSV") {
            Some(pair) => pair,
            None => return Err(ENOSPC),
        };
        let mut p = String::from("/SYSV");
        #[verifier::truncate]
        let key32 = key as u32;
        vfs::vops::push_hex_u64_padded(&mut p, key32 as u64, 8, false);
        p.push_str(" (deleted)");
        let f = FileRef::new(fs.clone(), ino, 0, p, true);
        fs.release(ino);
        f
    };
    let mut st = ipc.state.lock_irqsave();
    if let Some(r) = shm_find_existing(&mut st, key, size, flg) {
        vfs::vops::drop_val(st);
        vfs::vops::drop_val(file);
        return r; // made meanwhile
    }
    if validate_shmget_new(size, shmmax(), shmall(), st.shm_tot, st.shm.in_use, shmmni()).is_err() {
        vfs::vops::drop_val(st);
        vfs::vops::drop_val(file);
        return Err(ENOSPC);
    }
    let seg = Shm {
        size,
        huge_pages,
        file,
        att: WeakShared::new(),
        atime: 0,
        dtime: 0,
        ctime: now_s(),
        cpid: tgid(),
        lpid: 0,
    };
    let st_ref = &mut *st;
    let id = match st_ref.shm.alloc(shmmni(), &mut st_ref.shm_next_id, Perm::new(key, flg, &c), seg) {
        Ok(id) => id,
        Err((e, seg)) => {
            vfs::vops::drop_val(st);
            vfs::vops::drop_val(seg);
            return Err(e);
        }
    };
    st.shm_tot = st.shm_tot.saturating_add(pages);
    Ok(id as i64)
}

fn vmas_overlap_shmat(vmas: &BTreeMap<u64, Vma>, start: u64, end: u64) -> bool {
    let keys = vfs::vops::btree_keys(vmas);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(v) = vmas.get(&keys[ki]) {
            if v.start >= end {
                break;
            }
            if v.end > start {
                return true;
            }
        }
        ki += 1;
    }
    false
}

fn shmdt_find_first(vmas: &BTreeMap<u64, Vma>, addr: u64) -> Option<(i32, u64, Arc<IpcNs>, u64)> {
    let keys = vfs::vops::btree_keys(vmas);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        ki += 1;
        let Some(v) = vmas.get(&k) else { continue; };
        if v.end <= addr {
            continue;
        }
        if let Some(ref att) = v.sysv {
            if let Some((ref f, off)) = v.file {
                if v.start >= addr && off == v.start - addr {
                    let sz = match f.fs.getattr(f.ino) {
                        Ok(a) => a.size,
                        Err(_) => 0,
                    };
                    return Some((att.id, att.seq, att.ipc.clone(), sz));
                }
            }
        }
    }
    None
}

fn shmdt_collect_doomed(
    vmas: &BTreeMap<u64, Vma>,
    addr: u64,
    end: u64,
    att_seq: u64,
) -> Vec<(u64, u64)> {
    let mut doomed: Vec<(u64, u64)> = Vec::new();
    let keys = vfs::vops::btree_keys(vmas);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        ki += 1;
        let Some(v) = vmas.get(&k) else { continue; };
        if v.start >= end {
            break;
        }
        if v.start < addr {
            continue;
        }
        let seq_ok = match v.sysv {
            Some(ref a) => a.seq == att_seq,
            None => false,
        };
        if seq_ok {
            if let Some((_, off)) = v.file {
                if off == v.start - addr {
                    let hi = if v.end < end { v.end } else { end };
                    doomed.push((v.start, hi));
                }
            }
        }
    }
    doomed
}

fn shm_make_attach(s: &mut Shm, full: i32, ipc: &Arc<IpcNs>) -> ShmAttach {
    let tok = match s.att.upgrade() {
        Some(t) => t,
        None => {
            let t = Shared::new(full as u64);
            s.att = Shared::downgrade(&t);
            t
        }
    };
    let seq = SHM_ATT_SEQ.fetch_add(1);
    ShmAttach {
        id: full,
        seq,
        ipc: ipc.clone(),
        tok: Some(tok),
    }
}

pub fn sys_shmat(id: i32, addr: u64, flg: u32) -> R {
    if id < 0 {
        return Err(EINVAL);
    }
    let mut addr = addr;
    if addr != 0 {
        if addr & (SHMLBA - 1) != 0 {
            if flg & SHM_RND == 0 {
                return Err(EINVAL);
            }
            addr &= !(SHMLBA - 1);
            if addr == 0 && flg & SHM_REMAP != 0 {
                return Err(EINVAL);
            }
        }
    } else if flg & SHM_REMAP != 0 {
        return Err(EINVAL);
    }
    let (mut prot, mut acc) = if flg & SHM_RDONLY != 0 {
        (PROT_READ, S_IRUGO)
    } else {
        (PROT_READ | PROT_WRITE, S_IRUGO | S_IWUGO)
    };
    if flg & SHM_EXEC != 0 {
        prot |= PROT_EXEC;
        acc |= S_IXUGO;
    }
    let ipc = current_ipc();
    let (file, att, size, is_hugetlb) = {
        let mut st = ipc.state.lock_irqsave();
        let idx = st.shm.idx(id)?;
        let full = st.shm.id_of(idx);
        let ipc_clone = ipc.clone();
        let (p, s) = st.shm.get(idx);
        if !ipcperms(p, acc) {
            return Err(EACCES);
        }
        let att = shm_make_attach(s, full, &ipc_clone);
        s.atime = now_s();
        s.lpid = tgid();
        let is_huge = s.huge_pages > 0;
        let sz = if is_huge {
            ceil_div_u64(s.size, usermm::HUGE_PAGE_SIZE).saturating_mul(usermm::HUGE_PAGE_SIZE)
        } else {
            ceil_div_u64(s.size, PAGE).saturating_mul(PAGE)
        };
        (s.file.clone(), att, sz, is_huge)
    };
    if addr != 0 && is_hugetlb && (addr & (usermm::HUGE_PAGE_SIZE - 1)) != 0 {
        if flg & SHM_RND == 0 {
            return Err(EINVAL);
        }
        addr &= !(usermm::HUGE_PAGE_SIZE - 1);
        if addr == 0 && flg & SHM_REMAP != 0 {
            return Err(EINVAL);
        }
    }
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    let mut g = mm.lock();
    let start = if addr != 0 {
        let end = match addr.checked_add(size) {
            Some(e) if e <= TASK_SIZE => e,
            _ => return Err(ENOMEM),
        };
        let overlaps = vmas_overlap_shmat(&g.vmas, addr, end);
        if overlaps {
            if flg & SHM_REMAP == 0 {
                return Err(EINVAL);
            }
            g.remove_range(addr, end);
        }
        addr
    } else if is_hugetlb {
        match g.find_free_aligned(size, usermm::HUGE_PAGE_SIZE) {
            Some(a) => a,
            None => return Err(ENOMEM),
        }
    } else {
        match g.find_free(size) {
            Some(a) => a,
            None => return Err(ENOMEM),
        }
    };
    let end_vma = match start.checked_add(size) {
        Some(e) => e,
        None => return Err(ENOMEM),
    };
    g.insert(Vma {
        start,
        end: end_vma,
        prot,
        shared: true,
        file: Some((file, 0)),
        grows_down: false,
        is_brk: false,
        file_end: u64::MAX,
        sysv: Some(att),
        special: None,
        locked: false,
        may_write: (prot & PROT_WRITE) != 0,
        wipe_on_fork: false,
        dontdump: false,
        sealed: false,
        hugetlb: is_hugetlb,
        anon_name: None,
        wr_guard: None,
    });
    Ok(start as i64)
}

pub fn sys_shmdt(addr: u64) -> R {
    if addr & (PAGE - 1) != 0 {
        return Err(EINVAL);
    }
    let mm = match process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    let (id, ipc) = {
        let mut g = mm.lock();
        // the first segment VMA at or after addr that was attached at addr
        let (id, att_seq, ipc, size) = match shmdt_find_first(&g.vmas, addr) {
            Some(found) => found,
            None => return Err(EINVAL),
        };
        let end = addr.saturating_add(ceil_div_u64(size, PAGE).saturating_mul(PAGE));
        let doomed = shmdt_collect_doomed(&g.vmas, addr, end, att_seq);
        let dn = doomed.len();
        let mut di: usize = 0;
        while di < dn
            invariant
                0 <= di <= dn,
                dn == doomed@.len(),
            decreases dn - di,
        {
            g.remove_range(doomed[di].0, doomed[di].1);
            di += 1;
        }
        (id, ipc)
    };
    let mut st = ipc.state.lock_irqsave();
    if let Ok(idx) = st.shm.idx(id) {
        let s = &mut st.shm.get(idx).1;
        s.dtime = now_s();
        s.lpid = tgid();
    }
    Ok(0)
}

impl ShmAttach {
    pub fn id(&self) -> i32 {
        self.id
    }

    fn drop_inner(&mut self) {
        // Release the `Shared<u64>` token BEFORE acquiring `ipc.state` so
        // `s.att.strong_count()` immediately reflects this detach.
        vfs::vops::drop_val(self.tok.take());
        let gone = {
            let mut st = self.ipc.state.lock_irqsave();
            let idx = match st.shm.idx(self.id) {
                Ok(i) => i,
                Err(_) => return,
            };
            let (p, s) = st.shm.get(idx);
            s.dtime = now_s();
            if p.mode & SHM_DEST == 0 || s.att.strong_count() != 0 {
                return;
            }
            let seg = st.shm.remove(idx);
            if let Some((_, ref s)) = seg {
                st.shm_tot = st.shm_tot.saturating_sub(ceil_div_u64(s.size, PAGE));
            }
            seg
        };
        vfs::vops::drop_val(gone); // the file's last reference, outside the lock
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for ShmAttach {
    /// shm_close() of the last attach: a segment marked for destruction goes.
    fn drop(&mut self) {
        self.drop_inner();
    }
}

/// __shm_open() for a new mapping of a segment already mapped (a
/// remap_file_pages() emulation): EINVAL once the segment is gone.
pub fn shm_reattach(id: i32) -> Option<ShmAttach> {
    let ipc = current_ipc();
    let mut st = ipc.state.lock_irqsave();
    let idx = match st.shm.idx(id) {
        Ok(i) => i,
        Err(_) => return None,
    };
    let ipc_clone = ipc.clone();
    let s = &mut st.shm.get(idx).1;
    Some(shm_make_attach(s, id, &ipc_clone))
}

fn shm_total_rss(slots: &BTreeMap<usize, (Perm, Shm)>) -> u64 {
    let mut rss: u64 = 0;
    let keys = vfs::vops::btree_keys(slots);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some((_, s)) = slots.get(&keys[ki]) {
            rss = rss.saturating_add(ceil_div_u64(s.size, PAGE));
        }
        ki += 1;
    }
    rss
}

pub fn sys_shmctl(id: i32, cmd: i32, buf: u64) -> R {
    if cmd < 0 || id < 0 {
        return Err(EINVAL);
    }
    let ipc = current_ipc();
    match cmd {
        IPC_INFO => {
            let max = ipc.state.lock_irqsave().shm.max_idx();
            let mni = shmmni() as u64;
            let info: [u64; 9] = [shmmax(), SHMMIN, mni, mni, shmall(), 0, 0, 0, 0];
            if write_val(buf, &info).is_err() {
                return Err(EFAULT);
            }
            Ok(max)
        }
        SHM_INFO => {
            let st = ipc.state.lock_irqsave();
            let rss = shm_total_rss(&st.shm.slots);
            let used = st.shm.in_use as u64;
            let tot = st.shm_tot;
            let max = st.shm.max_idx();
            vfs::vops::drop_val(st);
            // struct shm_info: used_ids (int, padded), shm_tot, shm_rss, shm_swp, swap_attempts, swap_successes
            let info: [u64; 6] = [used, tot, rss, 0, 0, 0];
            if write_val(buf, &info).is_err() {
                return Err(EFAULT);
            }
            Ok(max)
        }
        IPC_STAT | SHM_STAT | SHM_STAT_ANY => {
            let mut st = ipc.state.lock_irqsave();
            let idx = if cmd == IPC_STAT { st.shm.idx(id)? } else { st.shm.at(id)? };
            let full = st.shm.id_of(idx);
            let (p, s) = st.shm.get(idx);
            if cmd != SHM_STAT_ANY && !ipcperms(p, S_IRUGO) {
                return Err(EACCES);
            }
            let mut b: Vec<u8> = Vec::new();
            p.put(&mut b);
            let u64_vals = [s.size, s.atime as u64, s.dtime as u64, s.ctime as u64];
            let mut ui: usize = 0;
            while ui < 4
                invariant 0 <= ui <= 4,
                decreases 4 - ui,
            {
                vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(u64_vals[ui]));
                ui += 1;
            }
            vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::i32_to_le(s.cpid));
            vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::i32_to_le(s.lpid));
            vfs::vops::vec_extend_from_slice(&mut b, &vfs::vops::u64_to_le(nattch(s)));
            let zeros = [0u8; 16];
            vfs::vops::vec_extend_from_slice(&mut b, &zeros);
            vfs::vops::drop_val(st);
            if copy_to_user(buf, &b).is_err() {
                return Err(EFAULT);
            }
            Ok(if cmd == IPC_STAT { 0 } else { full as i64 })
        }
        IPC_SET | IPC_RMID => {
            let mut b = [0u8; 112];
            if cmd == IPC_SET {
                if copy_from_user(&mut b, buf).is_err() {
                    return Err(EFAULT);
                }
            }
            let gone = {
                let mut st = ipc.state.lock_irqsave();
                let idx = st.shm.idx(id)?;
                let (p, s) = st.shm.get(idx);
                if !owner_or_admin(p) {
                    return Err(EPERM);
                }
                if cmd == IPC_SET {
                    p.update(&b[..48])?;
                    s.ctime = now_s();
                    None
                } else if nattch(s) > 0 {
                    // do_shm_rmid(): destroyed at the last detach, unfindable by key now
                    p.mode |= SHM_DEST;
                    p.key = IPC_PRIVATE;
                    None
                } else {
                    let seg = st.shm.remove(idx);
                    if let Some((_, ref s)) = seg {
                        st.shm_tot = st.shm_tot.saturating_sub(ceil_div_u64(s.size, PAGE));
                    }
                    seg
                }
            };
            vfs::vops::drop_val(gone);
            Ok(0)
        }
        SHM_LOCK | SHM_UNLOCK => {
            let mut st = ipc.state.lock_irqsave();
            let idx = st.shm.idx(id)?;
            let (p, _) = st.shm.get(idx);
            let c = perm::current();
            if !c.has(CAP_IPC_LOCK) && c.euid != p.uid && c.euid != p.cuid {
                return Err(EPERM);
            }
            if cmd == SHM_LOCK {
                p.mode |= SHM_LOCKED;
            } else {
                p.mode &= !SHM_LOCKED;
            }
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

// ---- /proc/sysvipc --------------------------------------------------------

fn push_spaces(out: &mut alloc::string::String, n: usize) {
    let mut i: usize = 0;
    while i < n
        invariant 0 <= i <= n,
        decreases n - i,
    {
        out.push(' ');
        i += 1;
    }
}

fn push_right_i64(out: &mut alloc::string::String, v: i64, width: usize) {
    let mut tmp = alloc::string::String::new();
    vfs::vops::push_dec_i64(&mut tmp, v);
    if tmp.as_str().len() < width {
        push_spaces(out, width - tmp.as_str().len());
    }
    out.push_str(tmp.as_str());
}

fn push_right_u64(out: &mut alloc::string::String, v: u64, width: usize) {
    let mut tmp = alloc::string::String::new();
    vfs::vops::push_dec_u64(&mut tmp, v);
    if tmp.as_str().len() < width {
        push_spaces(out, width - tmp.as_str().len());
    }
    out.push_str(tmp.as_str());
}

fn push_right_oct_u32(out: &mut alloc::string::String, mut v: u32, width: usize) {
    let mut rev: Vec<u8> = Vec::new();
    if v == 0 {
        rev.push(b'0');
    } else {
        while v > 0
            decreases v,
        {
            rev.push(b'0' + (v % 8) as u8);
            v /= 8;
        }
    }
    if rev.len() < width {
        push_spaces(out, width - rev.len());
    }
    while let Some(ch) = rev.pop()
        decreases rev.len(),
    {
        out.push(ch as char);
    }
}

fn format_sem_proc(slots: &BTreeMap<usize, (Perm, SemSet)>, s: &mut alloc::string::String) {
    s.push_str("       key      semid perms      nsems   uid   gid  cuid  cgid      otime      ctime\n");
    let keys = vfs::vops::btree_keys(slots);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let i = keys[ki];
        ki += 1;
        let Some((p, x)) = slots.get(&i) else { continue; };
        push_right_i64(s, p.key as i64, 10);
        s.push(' ');
        push_right_u64(s, (p.seq as usize).saturating_mul(IPCMNI).saturating_add(i) as u64, 10);
        s.push_str("  ");
        push_right_oct_u32(s, p.mode, 4);
        s.push(' ');
        push_right_u64(s, x.sems.len() as u64, 10);
        s.push(' ');
        push_right_u64(s, p.uid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.gid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.cuid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.cgid as u64, 5);
        s.push(' ');
        push_right_i64(s, x.otime, 10);
        s.push(' ');
        push_right_i64(s, x.ctime, 10);
        s.push('\n');
    }
}

fn format_msg_proc(slots: &BTreeMap<usize, (Perm, MsgQ)>, s: &mut alloc::string::String) {
    s.push_str("       key      msqid perms      cbytes       qnum lspid lrpid   uid   gid  cuid  cgid      stime      rtime      ctime\n");
    let keys = vfs::vops::btree_keys(slots);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let i = keys[ki];
        ki += 1;
        let Some((p, q)) = slots.get(&i) else { continue; };
        push_right_i64(s, p.key as i64, 10);
        s.push(' ');
        push_right_u64(s, (p.seq as usize).saturating_mul(IPCMNI).saturating_add(i) as u64, 10);
        s.push_str("  ");
        push_right_oct_u32(s, p.mode, 4);
        s.push_str("  ");
        push_right_u64(s, q.cbytes as u64, 10);
        s.push(' ');
        push_right_u64(s, q.msgs.len() as u64, 10);
        s.push(' ');
        push_right_i64(s, q.lspid as i64, 5);
        s.push(' ');
        push_right_i64(s, q.lrpid as i64, 5);
        s.push(' ');
        push_right_u64(s, p.uid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.gid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.cuid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.cgid as u64, 5);
        s.push(' ');
        push_right_i64(s, q.stime, 10);
        s.push(' ');
        push_right_i64(s, q.rtime, 10);
        s.push(' ');
        push_right_i64(s, q.ctime, 10);
        s.push('\n');
    }
}

fn format_shm_proc(slots: &BTreeMap<usize, (Perm, Shm)>, s: &mut alloc::string::String) {
    s.push_str("       key      shmid perms                  size  cpid  lpid nattch   uid   gid  cuid  cgid      atime      dtime      ctime                   rss                  swap\n");
    let keys = vfs::vops::btree_keys(slots);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let i = keys[ki];
        ki += 1;
        let Some((p, x)) = slots.get(&i) else { continue; };
        push_right_i64(s, p.key as i64, 10);
        s.push(' ');
        push_right_u64(s, (p.seq as usize).saturating_mul(IPCMNI).saturating_add(i) as u64, 10);
        s.push_str("  ");
        push_right_oct_u32(s, p.mode, 4);
        s.push(' ');
        push_right_u64(s, x.size, 21);
        s.push(' ');
        push_right_i64(s, x.cpid as i64, 5);
        s.push(' ');
        push_right_i64(s, x.lpid as i64, 5);
        s.push_str("  ");
        push_right_u64(s, nattch(x), 5);
        s.push(' ');
        push_right_u64(s, p.uid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.gid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.cuid as u64, 5);
        s.push(' ');
        push_right_u64(s, p.cgid as u64, 5);
        s.push(' ');
        push_right_i64(s, x.atime, 10);
        s.push(' ');
        push_right_i64(s, x.dtime, 10);
        s.push(' ');
        push_right_i64(s, x.ctime, 10);
        s.push(' ');
        push_right_u64(s, ceil_div_u64(x.size, PAGE).saturating_mul(PAGE), 21);
        s.push(' ');
        push_right_u64(s, 0, 21);
        s.push('\n');
    }
}

/// /proc/sysvipc/{sem,msg,shm}, in sysvipc_*_proc_show()'s columns.
pub fn proc_sysvipc(which: &str) -> Vec<u8> {
    let mut s = alloc::string::String::new();
    let ipc = current_ipc();
    let st = ipc.state.lock_irqsave();
    if vfs::vops::str_eq(which, "sem") {
        format_sem_proc(&st.sem.slots, &mut s);
    } else if vfs::vops::str_eq(which, "msg") {
        format_msg_proc(&st.msg.slots, &mut s);
    } else {
        format_shm_proc(&st.shm.slots, &mut s);
    }
    vfs::vops::vec_from_slice(s.as_str().as_bytes())
}

fn fmt_u64_line(v: u64) -> alloc::string::String {
    let mut s = alloc::string::String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

fn fmt_i64_line(v: i64) -> alloc::string::String {
    let mut s = alloc::string::String::new();
    vfs::vops::push_dec_i64(&mut s, v);
    s.push('\n');
    s
}

/// /proc/sys/kernel's IPC limits.
pub fn proc_limit(name: &str) -> Option<alloc::string::String> {
    if vfs::vops::str_eq(name, "sem") {
        let mut s = alloc::string::String::new();
        vfs::vops::push_dec_u64(&mut s, SEMMSL as u64);
        s.push('\t');
        vfs::vops::push_dec_u64(&mut s, SEMMNS as u64);
        s.push('\t');
        vfs::vops::push_dec_u64(&mut s, SEMOPM as u64);
        s.push('\t');
        vfs::vops::push_dec_u64(&mut s, SEMMNI as u64);
        s.push('\n');
        Some(s)
    } else if vfs::vops::str_eq(name, "msgmax") {
        Some(fmt_u64_line(msgmax() as u64))
    } else if vfs::vops::str_eq(name, "msgmnb") {
        Some(fmt_u64_line(msgmnb() as u64))
    } else if vfs::vops::str_eq(name, "msgmni") {
        Some(fmt_u64_line(msgmni() as u64))
    } else if vfs::vops::str_eq(name, "shmmax") {
        Some(fmt_u64_line(shmmax()))
    } else if vfs::vops::str_eq(name, "shmall") {
        Some(fmt_u64_line(shmall()))
    } else if vfs::vops::str_eq(name, "shmmni") {
        Some(fmt_u64_line(shmmni() as u64))
    } else if vfs::vops::str_eq(name, "sem_next_id") {
        Some(fmt_i64_line(current_ipc().state.lock_irqsave().sem_next_id as i64))
    } else if vfs::vops::str_eq(name, "msg_next_id") {
        Some(fmt_i64_line(current_ipc().state.lock_irqsave().msg_next_id as i64))
    } else if vfs::vops::str_eq(name, "shm_next_id") {
        Some(fmt_i64_line(current_ipc().state.lock_irqsave().shm_next_id as i64))
    } else {
        None
    }
}

pub fn set_limit(name: &str, b: &[u8]) -> vfs::Result<usize> {
    if vfs::vops::str_eq(name, "sem_next_id")
        || vfs::vops::str_eq(name, "msg_next_id")
        || vfs::vops::str_eq(name, "shm_next_id")
    {
        let ipc = current_ipc();
        if !crate::nsproxy::ns_capable(&ipc.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        let tb = vfs::vops::bytes_trim(b);
        let iv = match vfs::vops::parse_i64_dec(tb) {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        if iv < -1 || iv > i32::MAX as i64 {
            return Err(EINVAL);
        }
        let v = iv as i32;
        let mut st = ipc.state.lock_irqsave();
        if vfs::vops::str_eq(name, "sem_next_id") {
            st.sem_next_id = v;
        } else if vfs::vops::str_eq(name, "msg_next_id") {
            st.msg_next_id = v;
        } else {
            st.shm_next_id = v;
        }
        return Ok(b.len());
    }
    if !perm::has(perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let tb = vfs::vops::bytes_trim(b);
    let parsed_u64 = vfs::vops::parse_u64_dec(tb);
    if vfs::vops::str_eq(name, "msgmax") {
        let raw = match parsed_u64 {
            Some(x) if x <= usize::MAX as u64 => x as usize,
            _ => return Err(EINVAL),
        };
        let v = validate_msg_byte_limit(raw)?;
        MSGMAX.store(v);
    } else if vfs::vops::str_eq(name, "msgmnb") {
        let raw = match parsed_u64 {
            Some(x) if x <= usize::MAX as u64 => x as usize,
            _ => return Err(EINVAL),
        };
        let v = validate_msg_byte_limit(raw)?;
        MSGMNB.store(v);
    } else if vfs::vops::str_eq(name, "msgmni") {
        let raw = match parsed_u64 {
            Some(x) if x <= usize::MAX as u64 => x as usize,
            _ => return Err(EINVAL),
        };
        let v = validate_mni_limit(raw)?;
        MSGMNI.store(v);
    } else if vfs::vops::str_eq(name, "shmmni") {
        let raw = match parsed_u64 {
            Some(x) if x <= usize::MAX as u64 => x as usize,
            _ => return Err(EINVAL),
        };
        let v = validate_mni_limit(raw)?;
        SHMMNI.store(v);
    } else if vfs::vops::str_eq(name, "shmmax") {
        let v = match parsed_u64 {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        SHMMAX.store(v);
    } else if vfs::vops::str_eq(name, "shmall") {
        let v = match parsed_u64 {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        SHMALL.store(v);
    } else {
        return Err(ENOENT);
    }
    Ok(b.len())
}

} // verus!
