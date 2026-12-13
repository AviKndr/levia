// SPDX-License-Identifier: Apache-2.0
//! File locks (`fs/locks.c`): POSIX advisory byte-range locks (`F_GETLK`,
//! `F_SETLK`, `F_SETLKW`), Open File Description locks (`F_OFD_*`), BSD
//! `flock(2)`, and file leases (`F_SETLEASE`, `F_GETLEASE`).
extern crate alloc;
use crate::process::{self, File, Kind};
use crate::sched::WaitQueue;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_fs::locks::*;

verus! {

pub const fn track_open_update(readers: u32, writers: u32, writable: bool) -> (out: (u32, u32)) {
    let r = if readers == u32::MAX { u32::MAX } else { readers + 1 };
    let w = if writable {
        if writers == u32::MAX { u32::MAX } else { writers + 1 }
    } else {
        writers
    };
    (r, w)
}

pub const fn untrack_open_update(readers: u32, writers: u32, writable: bool) -> (out: (u32, u32, bool))
    ensures
        out.2 <==> (out.0 == 0u32 && out.1 == 0u32),
{
    let r = if readers > 0 { readers - 1 } else { 0 };
    let w = if writable && writers > 0 { writers - 1 } else { writers };
    (r, w, r == 0 && w == 0)
}

pub const fn normalize_seek_base(whence: i16, cur_off: u64, end_size: u64) -> (res: Result<i64, i32>)
    ensures
        res.is_ok() ==> res.unwrap() >= 0i64,
        (whence != SEEK_SET && whence != SEEK_CUR && whence != SEEK_END) ==> res == Err::<i64, i32>(EINVAL),
{
    let max_pos = i64::MAX as u64;
    if whence == SEEK_SET {
        Ok(0)
    } else if whence == SEEK_CUR {
        Ok(if cur_off > max_pos { i64::MAX } else { cur_off as i64 })
    } else if whence == SEEK_END {
        Ok(if end_size > max_pos { i64::MAX } else { end_size as i64 })
    } else {
        Err(EINVAL)
    }
}

pub const fn validate_getlk_req(is_path: bool, ofd: bool, l_pid: i32, l_type: i16) -> (res: Result<(), i32>)
    ensures
        is_path ==> res == Err::<(), i32>(EBADF),
        (!is_path && ofd && l_pid != 0i32) ==> res == Err::<(), i32>(EINVAL),
        res.is_ok() ==> (l_type == F_RDLCK || l_type == F_WRLCK),
{
    if is_path {
        Err(EBADF)
    } else if ofd && l_pid != 0 {
        Err(EINVAL)
    } else if l_type != F_RDLCK && l_type != F_WRLCK {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn apply_getlk_conflict(fl: &mut FlockArg, conflict: Option<RangeLock>, translated_pid: i32)
    ensures
        conflict.is_none() ==> final(fl).l_type == F_UNLCK,
        conflict.is_some() ==> (
            final(fl).l_type == conflict.unwrap().ltype
            && final(fl).l_whence == SEEK_SET
            && final(fl).l_start == conflict.unwrap().start
        ),
{
    match conflict {
        Some(c) => {
            fl.l_type = c.ltype;
            fl.l_whence = SEEK_SET;
            fl.l_start = c.start;
            fl.l_len = if c.start >= 0 && c.start <= c.end {
                range_to_flock_len(c.start, c.end)
            } else {
                0
            };
            fl.l_pid = if c.pid > 0 { translated_pid } else { c.pid };
        }
        None => {
            fl.l_type = F_UNLCK;
        }
    }
}

pub const fn validate_setlk_req(
    is_path: bool,
    ofd: bool,
    l_pid: i32,
    l_type: i16,
    readable: bool,
    writable: bool,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> (!is_path && (l_type == F_RDLCK || l_type == F_WRLCK || l_type == F_UNLCK)),
        (res.is_ok() && l_type == F_RDLCK) ==> readable,
        (res.is_ok() && l_type == F_WRLCK) ==> writable,
{
    if is_path {
        Err(EBADF)
    } else if ofd && l_pid != 0 {
        Err(EINVAL)
    } else if l_type == F_RDLCK {
        if !readable { Err(EBADF) } else { Ok(()) }
    } else if l_type == F_WRLCK {
        if !writable { Err(EBADF) } else { Ok(()) }
    } else if l_type == F_UNLCK {
        Ok(())
    } else {
        Err(EINVAL)
    }
}

pub const fn validate_flock_op(is_path: bool, op: u32) -> (res: Result<(bool, u32), i32>)
    ensures
        is_path ==> res == Err::<(bool, u32), i32>(EBADF),
        res.is_ok() ==> (res.unwrap().1 == LOCK_SH || res.unwrap().1 == LOCK_EX || res.unwrap().1 == LOCK_UN),
{
    if is_path {
        return Err(EBADF);
    }
    let nb = (op & LOCK_NB) != 0;
    let base = op & !LOCK_NB;
    if base != LOCK_SH && base != LOCK_EX && base != LOCK_UN {
        Err(EINVAL)
    } else {
        Ok((nb, base))
    }
}

pub const fn resolve_file_signal_params(
    f_sig: u32,
    default_sig: u32,
    owner_pid: i32,
    owner_type: u32,
) -> (out: Option<(u32, u32, u32)>)
    ensures
        owner_pid <= 0i32 ==> out.is_none(),
        owner_pid > 0i32 ==> (out.is_some() && out.unwrap().1 == owner_pid as u32),
{
    if owner_pid <= 0 {
        None
    } else {
        let sig = if f_sig == 0 { default_sig } else { f_sig };
        Some((sig, owner_pid as u32, owner_type))
    }
}

pub const fn validate_lease_arg(is_path: bool, arg: i64) -> (res: Result<i16, i32>)
    ensures
        is_path ==> res == Err::<i16, i32>(EBADF),
        res.is_ok() ==> (res.unwrap() == F_RDLCK || res.unwrap() == F_WRLCK || res.unwrap() == F_UNLCK),
{
    if is_path {
        return Err(EBADF);
    }
    #[verifier::truncate]
    let ltype = (arg as i32) as i16;
    if ltype != F_RDLCK && ltype != F_WRLCK && ltype != F_UNLCK {
        Err(EINVAL)
    } else {
        Ok(ltype)
    }
}

pub const fn check_lease_access(
    is_reg: bool,
    attr_uid: u32,
    cred_fsuid: u32,
    has_cap_lease: bool,
) -> (res: Result<(), i32>)
    ensures
        !is_reg ==> res == Err::<(), i32>(EINVAL),
        (is_reg && attr_uid != cred_fsuid && !has_cap_lease) ==> res == Err::<(), i32>(EACCES),
        (is_reg && (attr_uid == cred_fsuid || has_cap_lease)) ==> res == Ok::<(), i32>(()),
{
    if !is_reg {
        Err(EINVAL)
    } else if attr_uid != cred_fsuid && !has_cap_lease {
        Err(EACCES)
    } else {
        Ok(())
    }
}

pub const fn check_lease_grant_rdlck(
    writable: bool,
    write_opens: u32,
    has_other_wrlck: bool,
    own_breaking_unlk: bool,
) -> (res: Result<(), i32>) {
    if writable || write_opens > 0 || has_other_wrlck || own_breaking_unlk {
        Err(EAGAIN)
    } else {
        Ok(())
    }
}

pub const fn check_lease_grant_wrlck(total_opens: u32, has_conflict: bool) -> (res: Result<(), i32>) {
    if total_opens > 1 || has_conflict {
        Err(EAGAIN)
    } else {
        Ok(())
    }
}

pub const fn lease_effective_type(ltype: i16, breaking: bool, break_to: i16) -> (out: i64) {
    if breaking { break_to as i64 } else { ltype as i64 }
}

pub const fn lease_break_conflict(ltype: i16, want_write: bool) -> (yes: bool) {
    want_write || ltype == F_WRLCK
}

pub const fn lease_break_deadline(want_write: bool, now: u64, secs: u32) -> (out: (i16, u64)) {
    let break_to = if want_write { F_UNLCK } else { F_RDLCK };
    let s = if secs < 1 { 1u64 } else { secs as u64 };
    let deadline = now.saturating_add(s.saturating_mul(1_000_000_000u64));
    (break_to, deadline)
}

pub const fn lease_wait_slice_deadline(next_deadline: u64, now: u64) -> (out: Option<u64>) {
    let rem = next_deadline.saturating_sub(now);
    if rem == 0 {
        None
    } else {
        let slice = if rem < 200_000_000u64 { rem } else { 200_000_000u64 };
        Some(now.saturating_add(slice))
    }
}

pub exec static LEASE_BREAK_TIME: AtomicU32Cell = AtomicU32Cell::new(45);
pub exec static LEASES_ENABLE: AtomicU32Cell = AtomicU32Cell::new(1);

pub type InodeKey = (usize, u64);

pub fn inode_key(f: &File) -> Option<InodeKey> {
    match &f.kind {
        Kind::Inode { fs, loc, .. } => Some((fs.sb_id(), loc.ino)),
        Kind::Chr { ns, loc, .. } => Some((ns.fs_id(*loc), loc.ino)),
        Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => Some((1, p.ino)),
        Kind::Socket(sk) => {
            Some((2, sk.0.common().cookie))
        }
        Kind::Anon(a) => {
            Some((3, a.anon_id()))
        }
    }
}

pub fn file_id_of(f: &File) -> usize {
    f.file_id as usize
}

#[derive(Clone)]
pub struct LeaseEntry {
    pub file_id: usize,
    pub file: WeakShared<File>,
    pub pid: u32,
    pub ltype: i16,
    pub breaking: bool,
    pub break_to: i16,
    pub deadline_ns: u64,
}

struct OpenCount {
    readers: u32,
    writers: u32,
}

pub struct LockState {
    pub core: FileLocks,
    pub leases: Vec<LeaseEntry>,
}

pub struct LockStateInv;
impl LockInv<LockState> for LockStateInv {
    open spec fn inv(v: &LockState) -> bool {
        v.core.spec_wf()
    }
}

pub(crate) struct InodeLocks {
    pub(crate) state: SpinLock<LockState, LockStateInv>,
    pub(crate) wq: WaitQueue,
}

exec static LOCK_TBL_CLASS: LockClass = LockClass::new("file_locks_tbl");
exec static INODE_LOCK_CLASS: LockClass = LockClass::new("inode_locks");
exec static LOCK_WQ_CLASS: LockClass = LockClass::new("file_locks_wq");
exec static WAIT_GRAPH_CLASS: LockClass = LockClass::new("posix_lock_graph");
exec static OPEN_CNT_CLASS: LockClass = LockClass::new("open_counts");

exec static LOCK_TBL: SpinLock<BTreeMap<InodeKey, Arc<InodeLocks>>> =
    SpinLock::new(&LOCK_TBL_CLASS, BTreeMap::new());
pub exec static LOCK_TBL_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub exec static LEASES_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static POSIX_WAITS: SpinLock<Vec<(u32, u32)>> = SpinLock::new(&WAIT_GRAPH_CLASS, Vec::new());
exec static OPEN_COUNTS: SpinLock<BTreeMap<InodeKey, OpenCount>> =
    SpinLock::new(&OPEN_CNT_CLASS, BTreeMap::new());
exec static OPEN_WRITERS_TOTAL: AtomicU32Cell = AtomicU32Cell::new(0);

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_any_locks() -> bool {
    LOCK_TBL_ACTIVE.load_relaxed()
}

fn get_inode_locks(key: InodeKey) -> Arc<InodeLocks> {
    let mut tbl = LOCK_TBL.lock_irqsave();
    if let Some(il) = tbl.get(&key) {
        return il.clone();
    }
    let il = Arc::new(InodeLocks {
        state: SpinLock::new_inv(
            &INODE_LOCK_CLASS,
            LockState {
                core: FileLocks::new(),
                leases: Vec::new(),
            },
        ),
        wq: WaitQueue::with_class(&LOCK_WQ_CLASS),
    });
    tbl.insert(key, il.clone());
    LOCK_TBL_ACTIVE.store(true);
    il
}

pub fn track_open(key: InodeKey, writable: bool) {
    if !writable {
        return;
    }
    let _ = OPEN_WRITERS_TOTAL.fetch_add(1);
    let mut g = OPEN_COUNTS.lock_irqsave();
    if let Some(e) = g.get_mut(&key) {
        let (r, w) = track_open_update(e.readers, e.writers, true);
        e.readers = r;
        e.writers = w;
    } else {
        let (r, w) = track_open_update(0, 0, true);
        g.insert(key, OpenCount { readers: r, writers: w });
    }
}

pub fn untrack_open(key: InodeKey, writable: bool) {
    if !writable {
        return;
    }
    let mut g = OPEN_COUNTS.lock_irqsave();
    if let Some(e) = g.get_mut(&key) {
        let (r, w, empty) = untrack_open_update(e.readers, e.writers, true);
        e.readers = r;
        e.writers = w;
        if empty {
            g.remove(&key);
        }
    }
    let _ = OPEN_WRITERS_TOTAL.fetch_sub(1);
}

pub fn has_open_writers(key: InodeKey) -> bool {
    if OPEN_WRITERS_TOTAL.load_relaxed() == 0 {
        return false;
    }
    match OPEN_COUNTS.lock_irqsave().get(&key) {
        Some(e) => e.writers > 0,
        None => false,
    }
}

fn vec_u64_contains(v: &Vec<u64>, x: u64) -> bool {
    let mut i: usize = 0;
    let n = v.len();
    while i < n
        invariant
            0 <= i <= n,
            n == v@.len(),
        decreases n - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// Count exact live open file descriptions `(total_opens, write_opens)` for `key`
/// on the cold `fcntl(F_SETLEASE)` path by scanning process FD tables.
fn count_open_handles_for_lease(key: InodeKey, cur_fid: u64, cur_writable: bool) -> (u32, u32) {
    let mut tables: Vec<Shared<process::FilesTable>> = Vec::new();
    let mut seen_tbl: Vec<u64> = Vec::new();
    {
        let procs = process::PROCS.lock_irqsave();
        let pids = vfs::vops::btree_keys(&*procs);
        let mut pi: usize = 0;
        while pi < pids.len()
            invariant
                0 <= pi <= pids@.len(),
            decreases pids@.len() - pi,
        {
            if let Some(p) = procs.get(&pids[pi]) {
                let ft = p.files.lock_irqsave().clone();
                let tid = Shared::id(&ft);
                if !vec_u64_contains(&seen_tbl, tid) {
                    seen_tbl.push(tid);
                    tables.push(ft);
                }
            }
            pi += 1;
        }
    }
    let mut seen_fids: Vec<u64> = Vec::new();
    let mut total: u32 = 0;
    let mut writers: u32 = 0;
    let mut ti: usize = 0;
    while ti < tables.len()
        invariant
            0 <= ti <= tables@.len(),
        decreases tables@.len() - ti,
    {
        let snap = tables[ti].snapshot_files();
        let n_fds = snap.len();
        let mut fi: usize = 0;
        while fi < n_fds
            invariant
                0 <= fi <= n_fds,
                n_fds == snap@.len(),
            decreases n_fds - fi,
        {
            let f = &snap[fi];
            if !f.is_path() {
                if let Kind::Inode { fs, loc, .. } = &f.kind {
                    if fs.sb_id() == key.0 && loc.ino == key.1 {
                        let fid = f.file_id;
                        if !vec_u64_contains(&seen_fids, fid) {
                            seen_fids.push(fid);
                            total = total.saturating_add(1);
                            if f.writable() {
                                writers = writers.saturating_add(1);
                            }
                        }
                    }
                }
            }
            fi += 1;
        }
        ti += 1;
    }
    if !vec_u64_contains(&seen_fids, cur_fid) {
        total = total.saturating_add(1);
        if cur_writable {
            writers = writers.saturating_add(1);
        }
    }
    (total, writers)
}

pub fn proc_locks() -> String {
    let items: Vec<(InodeKey, Arc<InodeLocks>)> = {
        let tbl = LOCK_TBL.lock_irqsave();
        vfs::vops::btree_entries(&*tbl)
    };
    let mut out = String::new();
    let mut idx = 1usize;
    let mut ii: usize = 0;
    while ii < items.len()
        invariant
            0 <= ii <= items@.len(),
        decreases items@.len() - ii,
    {
        let ((fsid, ino), ref il) = items[ii];
        let stg = il.state.lock_irqsave_inv();
        let st = stg.borrow();
        let mut ri: usize = 0;
        while ri < st.core.ranges.len()
            invariant
                0 <= ri <= st.core.ranges@.len(),
            decreases st.core.ranges@.len() - ri,
        {
            let r = &st.core.ranges[ri];
            let kind = match r.owner {
                LockOwner::Posix(_) => "POSIX  ADVISORY",
                LockOwner::Ofd(_) => "OFDLCK ADVISORY",
            };
            let rw = if r.ltype == F_WRLCK { "WRITE" } else { "READ " };
            vfs::vops::push_dec_u64(&mut out, idx as u64);
            out.push_str(": ");
            out.push_str(kind);
            out.push_str("  ");
            out.push_str(rw);
            out.push_str(" ");
            vfs::vops::push_dec_i64(&mut out, r.pid as i64);
            out.push_str(" ");
            vfs::vops::push_hex_u64_padded(&mut out, (fsid & 0xff) as u64, 2, false);
            out.push_str(":00:");
            vfs::vops::push_dec_u64(&mut out, ino);
            out.push_str(" ");
            vfs::vops::push_dec_i64(&mut out, r.start);
            out.push_str(" ");
            if r.end == i64::MAX {
                out.push_str("EOF");
            } else {
                vfs::vops::push_dec_i64(&mut out, r.end);
            }
            out.push_str("\n");
            idx = idx.saturating_add(1);
            ri += 1;
        }
        let mut fi: usize = 0;
        while fi < st.core.flocks.len()
            invariant
                0 <= fi <= st.core.flocks@.len(),
            decreases st.core.flocks@.len() - fi,
        {
            let fl = &st.core.flocks[fi];
            let rw = if fl.exclusive { "WRITE" } else { "READ " };
            vfs::vops::push_dec_u64(&mut out, idx as u64);
            out.push_str(": FLOCK  ADVISORY  ");
            out.push_str(rw);
            out.push_str(" -1 ");
            vfs::vops::push_hex_u64_padded(&mut out, (fsid & 0xff) as u64, 2, false);
            out.push_str(":00:");
            vfs::vops::push_dec_u64(&mut out, ino);
            out.push_str(" 0 EOF\n");
            idx = idx.saturating_add(1);
            fi += 1;
        }
        let mut li: usize = 0;
        while li < st.leases.len()
            invariant
                0 <= li <= st.leases@.len(),
            decreases st.leases@.len() - li,
        {
            let ls = &st.leases[li];
            let rw = if ls.ltype == F_WRLCK { "WRITE" } else { "READ " };
            vfs::vops::push_dec_u64(&mut out, idx as u64);
            out.push_str(": LEASE  ACTIVE    ");
            out.push_str(rw);
            out.push_str(" ");
            vfs::vops::push_dec_u64(&mut out, ls.pid as u64);
            out.push_str(" ");
            vfs::vops::push_hex_u64_padded(&mut out, (fsid & 0xff) as u64, 2, false);
            out.push_str(":00:");
            vfs::vops::push_dec_u64(&mut out, ino);
            out.push_str(" 0 EOF\n");
            idx = idx.saturating_add(1);
            li += 1;
        }
        stg.unlock();
        ii += 1;
    }
    out
}

fn resolve_range(f: &File, fl: &FlockArg) -> (res: Result<(i64, i64), i32>)
    ensures
        res.is_ok() ==> spec_valid_range(res.unwrap().0, res.unwrap().1),
{
    let cur_off = f.off.load();
    let end_size = if fl.l_whence == SEEK_END {
        match &f.kind {
            Kind::Inode { fs, loc, .. } => fs.getattr(loc.ino)?.size,
            Kind::Chr { dev, .. } => match dev.seek_size() {
                Some(s) => s,
                None => 0,
            },
            _ => 0,
        }
    } else {
        0
    };
    let base = normalize_seek_base(fl.l_whence, cur_off, end_size)?;
    resolve_range_from_base(base, fl.l_start, fl.l_len)
}

pub fn fcntl_getlk(f: &File, fl: &mut FlockArg, ofd: bool) -> Result<(), i32> {
    validate_getlk_req(f.is_path(), ofd, fl.l_pid, fl.l_type)?;
    let Some(key) = inode_key(f) else { return Err(EINVAL); };
    let (start, end) = resolve_range(f, fl)?;
    let pid = match process::current_process() {
        Some(p) => p.pid,
        None => 1,
    };
    let owner = if ofd { LockOwner::Ofd(file_id_of(f)) } else { LockOwner::Posix(pid) };
    let il = get_inode_locks(key);
    let sg = il.state.lock_irqsave_inv();
    let conflict = sg.borrow().core.getlk(owner, fl.l_type, start, end);
    sg.unlock();
    let vpid = match conflict {
        Some(c) if c.pid > 0 => crate::nsproxy::vpid_for_current(c.pid as u32) as i32,
        _ => 0,
    };
    apply_getlk_conflict(fl, conflict, vpid);
    Ok(())
}

#[verifier::exec_allows_no_decreases_clause]
pub fn fcntl_setlk(f: &File, fl: &FlockArg, ofd: bool, wait: bool) -> Result<(), i32> {
    validate_setlk_req(f.is_path(), ofd, fl.l_pid, fl.l_type, f.readable(), f.writable())?;
    let Some(key) = inode_key(f) else { return Err(EINVAL); };
    let (start, end) = resolve_range(f, fl)?;
    let pid = match process::current_process() {
        Some(p) => p.pid,
        None => 1,
    };
    let owner = if ofd { LockOwner::Ofd(file_id_of(f)) } else { LockOwner::Posix(pid) };
    #[verifier::truncate]
    let rec_pid = if ofd { -1 } else { pid as i32 };
    let il = get_inode_locks(key);

    if fl.l_type == F_UNLCK {
        {
            let mut sg = il.state.lock_irqsave_inv();
            sg.borrow_mut().core.unlock(owner, start, end, rec_pid);
            sg.unlock();
        }
        il.wq.wake_all();
        return Ok(());
    }

    loop
        invariant
            fl.l_type == F_RDLCK || fl.l_type == F_WRLCK || fl.l_type == F_UNLCK,
            spec_valid_range(start, end),
    {
        let (seen_gen, blockers) = {
            let mut sg = il.state.lock_irqsave_inv();
            let g = sg.borrow_mut();
            let gen_before = g.core.gen;
            match g.core.setlk(owner, fl.l_type, start, end, rec_pid) {
                Ok(()) => {
                    sg.unlock();
                    if ofd {
                        f.has_file_lock.store_relaxed(true);
                    } else if let Some(p) = process::current_process() {
                        let _ = p.posix_lock_bloom.fetch_or(posix_bloom_bit(key));
                    }
                    il.wq.wake_all();
                    return Ok(());
                }
                Err(bpids) => {
                    sg.unlock();
                    if !wait {
                        return Err(EAGAIN);
                    }
                    (gen_before, bpids)
                }
            }
        };
        if !ofd && !blockers.is_empty() {
            let mut pw = POSIX_WAITS.lock_irqsave();
            if !update_wait_edges(pw.borrow_mut(), pid, blockers.as_slice()) {
                return Err(EDEADLK);
            }
        }
        if crate::signal::pending_for_current() {
            if !ofd {
                let mut pw = POSIX_WAITS.lock_irqsave();
                clear_wait_edges(pw.borrow_mut(), pid);
            }
            return Err(EINTR);
        }
        il.wq.wait_until_interruptible(|| {
            let sg = il.state.lock_irqsave_inv();
            let ok = sg.borrow().core.gen != seen_gen || crate::signal::pending_for_current();
            sg.unlock();
            ok
        });
        if !ofd {
            let mut pw = POSIX_WAITS.lock_irqsave();
            clear_wait_edges(pw.borrow_mut(), pid);
        }
        if crate::signal::pending_for_current() {
            return Err(EINTR);
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_flock(fd: i32, op: u32) -> Result<i64, i32> {
    let f = crate::syscall::file(fd)?;
    let (nb, base) = validate_flock_op(f.is_path(), op)?;
    let Some(key) = inode_key(&*f) else { return Err(EINVAL); };
    let fid = file_id_of(&*f);
    let il = get_inode_locks(key);
    if base == LOCK_UN {
        let changed = {
            let mut sg = il.state.lock_irqsave_inv();
            let ch = sg.borrow_mut().core.flock_unlock(fid);
            sg.unlock();
            ch
        };
        if changed {
            il.wq.wake_all();
        }
        return Ok(0);
    }
    let want_excl = base == LOCK_EX;
    loop {
        {
            let mut sg = il.state.lock_irqsave_inv();
            let ok = sg.borrow_mut().core.flock_try_lock(fid, want_excl);
            sg.unlock();
            if ok {
                f.has_file_lock.store_relaxed(true);
                il.wq.wake_all();
                return Ok(0);
            }
        }
        if nb {
            return Err(EAGAIN);
        }
        if crate::signal::pending_for_current() {
            return Err(EINTR);
        }
        il.wq.wait_until_interruptible(|| {
            let sg = il.state.lock_irqsave_inv();
            let ok = sg.borrow().core.flock_can_acquire(fid, want_excl) || crate::signal::pending_for_current();
            sg.unlock();
            ok
        });
        if crate::signal::pending_for_current() {
            return Err(EINTR);
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn posix_bloom_bit(key: InodeKey) -> u64 {
    let h = (key.0 as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15u64) ^ key.1;
    let bit = h & 63u64;
    proof {
        assert(bit < 64u64) by (bit_vector)
            requires bit == (h & 63u64);
    }
    1u64 << bit
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn release_posix_locks_for_proc(p: &process::Process, key: InodeKey) {
    let bm = p.posix_lock_bloom.load_relaxed();
    if bm != 0 && (bm & posix_bloom_bit(key)) != 0 {
        release_posix_locks(p.pid, key);
    }
}

pub fn release_posix_locks(pid: u32, key: InodeKey) {
    if !LOCK_TBL_ACTIVE.load_relaxed() {
        return;
    }
    let il = {
        let tbl = LOCK_TBL.lock_irqsave();
        tbl.get(&key).cloned()
    };
    let Some(il) = il else { return };
    let changed = {
        let mut sg = il.state.lock_irqsave_inv();
        let ch = sg.borrow_mut().core.release_owner(LockOwner::Posix(pid));
        sg.unlock();
        ch
    };
    if changed {
        il.wq.wake_all();
    }
}

fn retain_leases_not_expired(leases: &mut Vec<LeaseEntry>, now: u64) {
    let mut kept: Vec<LeaseEntry> = Vec::new();
    let mut i: usize = 0;
    while i < leases.len()
        invariant
            0 <= i <= leases@.len(),
        decreases leases@.len() - i,
    {
        if !leases[i].breaking || now < leases[i].deadline_ns {
            kept.push(leases[i].clone());
        }
        i += 1;
    }
    *leases = kept;
}

fn remove_leases_for_file(leases: &mut Vec<LeaseEntry>, fid: usize) -> bool {
    let before = leases.len();
    let mut kept: Vec<LeaseEntry> = Vec::new();
    let mut i: usize = 0;
    while i < leases.len()
        invariant
            0 <= i <= leases@.len(),
        decreases leases@.len() - i,
    {
        if leases[i].file_id != fid {
            kept.push(leases[i].clone());
        }
        i += 1;
    }
    *leases = kept;
    leases.len() != before
}

pub fn release_file_locks(f: &File) {
    if !LOCK_TBL_ACTIVE.load_relaxed() {
        return;
    }
    let Some(key) = inode_key(f) else { return };
    let fid = file_id_of(f);
    let il = {
        let tbl = LOCK_TBL.lock_irqsave();
        tbl.get(&key).cloned()
    };
    let Some(il) = il else { return };
    let changed = {
        let mut sg = il.state.lock_irqsave_inv();
        let g = sg.borrow_mut();
        let core_changed = g.core.release_file(fid);
        let lease_changed = remove_leases_for_file(&mut g.leases, fid);
        sg.unlock();
        core_changed || lease_changed
    };
    if changed {
        il.wq.wake_all();
    }
}

// ---- F_SETOWN / O_ASYNC notifications & File Leases ------------------------------------

pub(crate) fn owner_may_signal(ouid: u32, oeuid: u32, ouns: u32, target: &process::Process) -> bool {
    let tc = target.cred();
    if ouns == 0 && (ouid == 0 || oeuid == 0) {
        return true;
    }
    if ouns != tc.userns {
        return false;
    }
    ouid == tc.uid || ouid == tc.suid || oeuid == tc.uid || oeuid == tc.suid
}

pub(crate) fn file_signal_owner_may_kill(f: &File, target: &process::Process) -> bool {
    if !f.owner_cred_set.load() {
        return false;
    }
    owner_may_signal(f.owner_uid.load(), f.owner_euid.load(), f.owner_userns.load(), target)
}

pub fn send_file_signal(f: &File, default_sig: u32, reason: i32) {
    let f_sig = f.f_sig.load();
    let Some((sig, id, otype)) = resolve_file_signal_params(
        f_sig,
        default_sig,
        f.owner_pid.load(),
        f.owner_type.load(),
    ) else {
        return;
    };
    // send_sigio_to_task(): with F_SETSIG set, the signal carries si_code = the POLL_*
    // reason, si_band = its poll bits and si_fd = fa_fd; otherwise a plain SIGIO.
    let mut sinfo = crate::signal::info(sig, crate::signal::SI_KERNEL);
    if f_sig != 0 {
        sinfo = crate::signal::info(sig, reason);
        let band = vfs::vops::u64_to_le(crate::signal::poll_reason_band(reason));
        let fdb = vfs::vops::i32_to_le(f.async_fd.load());
        let mut bi: usize = 0;
        while bi < 8usize
            invariant
                0 <= bi <= 8usize,
            decreases 8usize - bi,
        {
            sinfo[16 + bi] = band[bi];
            if bi < 4 {
                sinfo[24 + bi] = fdb[bi];
            }
            bi += 1;
        }
    }
    match otype {
        0 => {
            if let Some(t) = process::TIDS.lock_irqsave().get(&id).cloned() {
                if file_signal_owner_may_kill(f, &t.process) {
                    crate::signal::send_thread_info(&t, sig, sinfo);
                }
            }
        }
        2 => {
            let mut procs: Vec<Arc<process::Process>> = Vec::new();
            {
                let tbl = process::PROCS.lock_irqsave();
                let pids = vfs::vops::btree_keys(&*tbl);
                let mut pki: usize = 0;
                while pki < pids.len()
                    invariant 0 <= pki <= pids@.len(),
                    decreases pids@.len() - pki,
                {
                    if let Some(p) = tbl.get(&pids[pki]) {
                        if p.pgid.load() == id {
                            procs.push(p.clone());
                        }
                    }
                    pki += 1;
                }
            }
            let mut pi: usize = 0;
            while pi < procs.len()
                invariant
                    0 <= pi <= procs@.len(),
                decreases procs@.len() - pi,
            {
                if file_signal_owner_may_kill(f, &procs[pi]) {
                    crate::signal::send_process_info(&procs[pi], sig, sinfo);
                }
                pi += 1;
            }
        }
        _ => {
            if let Some(p) = process::find_process(id) {
                if file_signal_owner_may_kill(f, &p) {
                    crate::signal::send_process_info(&p, sig, sinfo);
                }
            }
        }
    }
}

pub fn fcntl_getlease(f: &File) -> Result<i64, i32> {
    if f.is_path() {
        return Err(EBADF);
    }
    let Kind::Inode { fs, loc, .. } = &f.kind else { return Err(EINVAL) };
    if !LOCK_TBL_ACTIVE.load_relaxed() {
        return Ok(F_UNLCK as i64);
    }
    let key = (fs.sb_id(), loc.ino);
    let fid = file_id_of(f);
    let il = {
        let tbl = LOCK_TBL.lock_irqsave();
        tbl.get(&key).cloned()
    };
    let Some(il) = il else { return Ok(F_UNLCK as i64) };
    let now = crate::time::now_ns();
    let mut sg = il.state.lock_irqsave_inv();
    let g = sg.borrow_mut();
    retain_leases_not_expired(&mut g.leases, now);
    let mut ans: i64 = F_UNLCK as i64;
    let mut i: usize = 0;
    while i < g.leases.len()
        invariant
            0 <= i <= g.leases@.len(),
        decreases g.leases@.len() - i,
    {
        let l = &g.leases[i];
        if l.file_id == fid {
            ans = lease_effective_type(l.ltype, l.breaking, l.break_to);
            break;
        }
        i += 1;
    }
    sg.unlock();
    Ok(ans)
}

pub fn fcntl_setlease(f: &Shared<File>, arg: i64) -> Result<i64, i32> {
    let ltype = validate_lease_arg(f.is_path(), arg)?;
    let Kind::Inode { fs, loc, .. } = &f.kind else { return Err(EINVAL) };
    let a = fs.getattr(loc.ino)?;
    let cred = crate::perm::current();
    check_lease_access(
        (a.mode & vfs::S_IFMT) == vfs::S_IFREG,
        a.uid,
        cred.fsuid,
        crate::perm::has(crate::perm::CAP_LEASE),
    )?;
    let key = (fs.sb_id(), loc.ino);
    if ltype != F_UNLCK && LEASES_ENABLE.load() == 0 {
        return Err(EINVAL);
    }
    let fid = file_id_of(&**f);
    let pid = match process::current_process() {
        Some(p) => p.pid,
        None => 1,
    };
    if ltype != F_UNLCK && f.owner_pid.load() == 0 {
        f.owner_type.store(1);
        #[verifier::truncate]
        let opid = pid as i32;
        f.owner_pid.store(opid);
        let sc = crate::perm::current();
        f.owner_uid.store(sc.uid);
        f.owner_euid.store(sc.euid);
        f.owner_userns.store(sc.userns);
        f.owner_cred_set.store(true);
    }
    let il = get_inode_locks(key);
    let (total_opens, write_opens) = count_open_handles_for_lease(key, f.file_id, f.writable());
    let now = crate::time::now_ns();
    let mut sg = il.state.lock_irqsave_inv();
    let g = sg.borrow_mut();
    retain_leases_not_expired(&mut g.leases, now);
    match ltype {
        F_UNLCK => {
            let changed = remove_leases_for_file(&mut g.leases, fid);
            sg.unlock();
            if changed {
                il.wq.wake_all();
            }
            Ok(0)
        }
        F_RDLCK => {
            let mut has_other_wrlck = false;
            let mut own_breaking_unlk = false;
            let mut existing_idx: Option<usize> = None;
            let mut i: usize = 0;
            while i < g.leases.len()
                invariant
                    0 <= i <= g.leases@.len(),
                    existing_idx.is_some() ==> existing_idx.unwrap() < g.leases@.len(),
                decreases g.leases@.len() - i,
            {
                let l = &g.leases[i];
                if l.file_id != fid && l.ltype == F_WRLCK {
                    has_other_wrlck = true;
                }
                if l.file_id == fid {
                    if l.breaking && l.break_to == F_UNLCK {
                        own_breaking_unlk = true;
                    }
                    if existing_idx.is_none() {
                        existing_idx = Some(i);
                    }
                }
                i += 1;
            }
            if let Err(e) = check_lease_grant_rdlck(f.writable(), write_opens, has_other_wrlck, own_breaking_unlk) {
                sg.unlock();
                return Err(e);
            }
            if let Some(idx) = existing_idx {
                g.leases[idx].ltype = F_RDLCK;
                g.leases[idx].breaking = false;
                g.leases[idx].break_to = F_UNLCK;
            } else {
                g.leases.push(LeaseEntry {
                    file_id: fid,
                    file: Shared::downgrade(f),
                    pid,
                    ltype: F_RDLCK,
                    breaking: false,
                    break_to: F_UNLCK,
                    deadline_ns: 0,
                });
            }
            sg.unlock();
            f.has_file_lock.store_relaxed(true);
            LEASES_ACTIVE.store(true);
            il.wq.wake_all();
            Ok(0)
        }
        F_WRLCK => {
            let mut has_conflict = false;
            let mut existing_idx: Option<usize> = None;
            let mut i: usize = 0;
            while i < g.leases.len()
                invariant
                    0 <= i <= g.leases@.len(),
                    existing_idx.is_some() ==> existing_idx.unwrap() < g.leases@.len(),
                decreases g.leases@.len() - i,
            {
                let l = &g.leases[i];
                if l.file_id != fid || (l.file_id == fid && l.breaking) {
                    has_conflict = true;
                }
                if l.file_id == fid && existing_idx.is_none() {
                    existing_idx = Some(i);
                }
                i += 1;
            }
            if let Err(e) = check_lease_grant_wrlck(total_opens, has_conflict) {
                sg.unlock();
                return Err(e);
            }
            if let Some(idx) = existing_idx {
                g.leases[idx].ltype = F_WRLCK;
                g.leases[idx].breaking = false;
                g.leases[idx].break_to = F_UNLCK;
            } else {
                g.leases.push(LeaseEntry {
                    file_id: fid,
                    file: Shared::downgrade(f),
                    pid,
                    ltype: F_WRLCK,
                    breaking: false,
                    break_to: F_UNLCK,
                    deadline_ns: 0,
                });
            }
            sg.unlock();
            f.has_file_lock.store_relaxed(true);
            LEASES_ACTIVE.store(true);
            il.wq.wake_all();
            Ok(0)
        }
        _ => {
            sg.unlock();
            Err(EINVAL)
        }
    }
}

/// Break conflicting leases when opening `key` with `want_write` or `trunc`.
#[verifier::exec_allows_no_decreases_clause]
pub fn break_leases(key: InodeKey, want_write: bool, nonblock: bool) -> Result<(), i32> {
    if !LEASES_ACTIVE.load_relaxed() || !LOCK_TBL_ACTIVE.load_relaxed() {
        return Ok(());
    }
    let il = {
        let tbl = LOCK_TBL.lock_irqsave();
        tbl.get(&key).cloned()
    };
    let Some(il) = il else { return Ok(()) };
    let secs = LEASE_BREAK_TIME.load();
    loop {
        let now = crate::time::now_ns();
        let mut notify: Vec<(Option<Shared<File>>, u32)> = Vec::new();
        let mut has_conflict = false;
        let mut next_deadline = u64::MAX;
        {
            let mut sg = il.state.lock_irqsave_inv();
            let g = sg.borrow_mut();
            retain_leases_not_expired(&mut g.leases, now);
            let mut i: usize = 0;
            while i < g.leases.len()
                invariant
                    0 <= i <= g.leases@.len(),
                    g.core.spec_wf(),
                decreases g.leases@.len() - i,
            {
                if lease_break_conflict(g.leases[i].ltype, want_write) {
                    has_conflict = true;
                    if !g.leases[i].breaking {
                        let (break_to, deadline) = lease_break_deadline(want_write, now, secs);
                        g.leases[i].breaking = true;
                        g.leases[i].break_to = break_to;
                        g.leases[i].deadline_ns = deadline;
                        let up = g.leases[i].file.upgrade();
                        let lpid = g.leases[i].pid;
                        notify.push((up, lpid));
                    }
                    if g.leases[i].deadline_ns < next_deadline {
                        next_deadline = g.leases[i].deadline_ns;
                    }
                }
                i += 1;
            }
            sg.unlock();
        }
        let mut ni: usize = 0;
        while ni < notify.len()
            invariant
                0 <= ni <= notify@.len(),
            decreases notify@.len() - ni,
        {
            let (ref fo, pid) = notify[ni];
            if let Some(ref f) = *fo {
                send_file_signal(&**f, crate::signal::SIGIO, crate::signal::POLL_MSG);
            } else if let Some(p) = process::find_process(pid) {
                crate::signal::send_process(&p, crate::signal::SIGIO);
            }
            ni += 1;
        }
        if !has_conflict {
            return Ok(());
        }
        if nonblock {
            return Err(EAGAIN);
        }
        if crate::signal::pending_for_current() {
            return Err(crate::signal::ERESTARTSYS);
        }
        let Some(slice_deadline) = lease_wait_slice_deadline(next_deadline, crate::time::now_ns()) else {
            continue;
        };
        il.wq.wait_until_deadline(
            || {
                let n = crate::time::now_ns();
                let sg = il.state.lock_irqsave_inv();
                let g = sg.borrow();
                let mut found = false;
                let mut li: usize = 0;
                while li < g.leases.len()
                    invariant
                        0 <= li <= g.leases@.len(),
                    decreases g.leases@.len() - li,
                {
                    let l = &g.leases[li];
                    if lease_break_conflict(l.ltype, want_write) && (!l.breaking || n < l.deadline_ns) {
                        found = true;
                        break;
                    }
                    li += 1;
                }
                sg.unlock();
                !found || crate::signal::pending_for_current()
            },
            Some(slice_deadline),
            true,
        );
    }
}

} // verus!
