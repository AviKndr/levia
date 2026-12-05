// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Fanotify filesystem notification and access-permission interface
//! (fs/notify/fanotify/fanotify_user.c, fanotify.c).
extern crate alloc;
use crate::process::{self, current_process, current_thread, File, Kind, O_ACCMODE, O_CLOEXEC, O_CREAT, O_DIRECTORY, O_EXCL, O_NOFOLLOW, O_NONBLOCK, O_PATH, O_RDONLY, O_TRUNC};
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
use vfs::{Loc, Vfs};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;

verus! {

pub use image_io::fanotify::*;

exec static GROUPS_CLASS: LockClass = LockClass::new("fanotify_groups");
exec static NAMES_CLASS: LockClass = LockClass::new("fanotify_names");
exec static GROUP_ST_CLASS: LockClass = LockClass::new("fanotify_state");
exec static GROUP_WQ_CLASS: LockClass = LockClass::new("fanotify_wq");
exec static PERM_ST_CLASS: LockClass = LockClass::new("fanotify_perm");
exec static PERM_WQ_CLASS: LockClass = LockClass::new("fanotify_perm_wq");

exec static FANOTIFY_GROUPS: SpinLock<Vec<WeakShared<FanotifyCore>>> = SpinLock::new(&GROUPS_CLASS, Vec::new());
exec static FANOTIFY_NAMES: SpinLock<Option<BTreeMap<(usize, u64), (u64, String)>>> = SpinLock::new(&NAMES_CLASS, None);
exec static FANOTIFY_MARK_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static FANOTIFY_PERM_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static FANOTIFY_GROUP_ID: AtomicU64Cell = AtomicU64Cell::new(1);

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_marks() -> bool {
    FANOTIFY_MARK_COUNT.load_relaxed() > 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_perm_marks() -> bool {
    FANOTIFY_PERM_COUNT.load_relaxed() > 0
}

/// Deterministic non-zero 64-bit filesystem identifier shared by `statfs(2)` and FID events.
pub fn fsid_for_fs(fs_id: usize) -> [i32; 2] {
    if fs_id == 0 {
        return [0, 0];
    }
    let h = (fs_id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ ((fs_id as u64) >> 17);
    #[verifier::truncate]
    let hi0 = (h as u32) | 1u32;
    #[verifier::truncate]
    let hi1 = ((h >> 32) as u32) ^ 0x5a5a_a5a5u32;
    #[verifier::truncate]
    let a = hi0 as i32;
    #[verifier::truncate]
    let b = hi1 as i32;
    [a, b]
}

pub fn record_live_name(fs_id: usize, ino: u64, parent_ino: u64, name: &str) {
    if !has_marks() || name.is_empty() || vfs::vops::str_eq(name, ".") || vfs::vops::str_eq(name, "..") {
        return;
    }
    let mut g = FANOTIFY_NAMES.lock_irqsave();
    if g.is_none() {
        *g = Some(BTreeMap::new());
    }
    if let Some(ref mut map) = *g {
        if map.len() > 8192 {
            map.clear();
        }
        map.insert((fs_id, ino), (parent_ino, String::from(name)));
    }
}

pub fn remove_live_name(fs_id: usize, ino: u64) {
    let mut g = FANOTIFY_NAMES.lock_irqsave();
    if let Some(ref mut map) = *g {
        if map.is_empty() {
            return;
        }
        map.remove(&(fs_id, ino));
    }
}

pub fn lookup_live_name(fs_id: usize, ino: u64) -> Option<(u64, String)> {
    let g = FANOTIFY_NAMES.lock_irqsave();
    match *g {
        Some(ref map) => match map.get(&(fs_id, ino)) {
            Some(pair) => Some((pair.0, pair.1.clone())),
            None => None,
        },
        None => None,
    }
}

// ---- data structures --------------------------------------------------------------------

#[derive(Clone, PartialEq, Eq)]
struct FidInfo {
    info_type: u8,
    fsid: [i32; 2],
    ino: u64,
    name: String,
}

impl FidInfo {
    fn wire_len(&self) -> (len: usize)
        ensures
            len >= 28,
    {
        let nlen = self.name.as_str().as_bytes().len();
        if nlen <= MAX_FID_NAME_LEN {
            fid_info_wire_len(nlen)
        } else {
            let name_bytes = nlen.saturating_add(1);
            let len = 28usize.saturating_add(name_bytes).saturating_add(3) & !3usize;
            if len < 28 { 28 } else { len }
        }
    }

    fn write_to(&self, dst: &mut [u8]) {
        let nb = self.name.as_str().as_bytes();
        if nb.len() <= MAX_FID_NAME_LEN {
            let need = fid_info_wire_len(nb.len());
            if dst.len() >= need {
                let _ = pack_fid_info_bytes(
                    dst,
                    0,
                    self.info_type,
                    self.fsid[0],
                    self.fsid[1],
                    self.ino,
                    nb,
                );
            }
            return;
        }
        let len = self.wire_len();
        if len < 28 || dst.len() < len {
            return;
        }
        vfs::vops::slice_fill(&mut dst[..len], 0u8);
        dst[0] = self.info_type;
        dst[1] = 0;
        #[verifier::truncate]
        let len16 = len as u16;
        vfs::vops::slice_copy(&mut dst[2..4], &vfs::vops::u16_to_le(len16));
        vfs::vops::slice_copy(&mut dst[4..8], &vfs::vops::i32_to_le(self.fsid[0]));
        vfs::vops::slice_copy(&mut dst[8..12], &vfs::vops::i32_to_le(self.fsid[1]));
        // struct file_handle { handle_bytes = 8, handle_type = 1, f_handle = ino }
        vfs::vops::slice_copy(&mut dst[12..16], &vfs::vops::u32_to_le(8u32));
        vfs::vops::slice_copy(&mut dst[16..20], &vfs::vops::i32_to_le(1i32));
        vfs::vops::slice_copy(&mut dst[20..28], &vfs::vops::u64_to_le(self.ino));
        if !nb.is_empty() && dst.len() >= 29 && nb.len() <= dst.len() - 29 {
            vfs::vops::slice_copy(&mut dst[28..28 + nb.len()], nb);
            dst[28 + nb.len()] = 0;
        }
    }
}

struct PermWait {
    state: SpinLock<Option<u32>>,
    wq: WaitQueue,
}

impl PermWait {
    fn new() -> Arc<Self> {
        Arc::new(Self {
            state: SpinLock::new(&PERM_ST_CLASS, None),
            wq: WaitQueue::with_class(&PERM_WQ_CLASS),
        })
    }
}

struct FanEvent {
    id: u64,
    mask: u64,
    host_id: u32,
    origin_pid_ns: Arc<crate::nsproxy::PidNs>,
    open_target: Option<(Arc<Vfs>, Loc, Option<String>)>,
    infos: Vec<FidInfo>,
    perm: Option<Arc<PermWait>>,
}

fn fid_infos_eq(a: &Vec<FidInfo>, b: &Vec<FidInfo>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let n = a.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == a@.len(),
            n == b@.len(),
        decreases n - i,
    {
        let ia = &a[i];
        let ib = &b[i];
        if ia.info_type != ib.info_type
            || ia.fsid[0] != ib.fsid[0]
            || ia.fsid[1] != ib.fsid[1]
            || ia.ino != ib.ino
            || !vfs::vops::str_eq(ia.name.as_str(), ib.name.as_str())
        {
            return false;
        }
        i += 1;
    }
    true
}

impl FanEvent {
    fn wire_len(&self, has_pidfd: bool) -> (w: usize)
        ensures
            w >= FAN_EVENT_METADATA_LEN,
    {
        let mut infos_len: usize = 0;
        let n = self.infos.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.infos@.len(),
            decreases n - i,
        {
            infos_len = infos_len.saturating_add(self.infos[i].wire_len());
            i += 1;
        }
        if infos_len <= (u32::MAX as usize) - FAN_EVENT_METADATA_LEN - FAN_EVENT_INFO_PIDFD_LEN {
            match total_event_wire_len(infos_len, has_pidfd) {
                Ok(w) => w,
                Err(_) => FAN_EVENT_METADATA_LEN,
            }
        } else {
            let extra = if has_pidfd { FAN_EVENT_INFO_PIDFD_LEN } else { 0usize };
            FAN_EVENT_METADATA_LEN.saturating_add(infos_len).saturating_add(extra)
        }
    }

    fn is_overflow(&self) -> bool {
        self.mask == FAN_Q_OVERFLOW
    }
}

struct GroupInner {
    inode_marks: BTreeMap<(usize, u64), MarkMask>,
    mount_marks: BTreeMap<usize, MarkMask>,
    fs_marks: BTreeMap<usize, MarkMask>,
    events: VecDeque<FanEvent>,
    awaiting_response: Vec<(i32, Arc<PermWait>)>,
    reported_total: u32,
    reported_perm: u32,
    next_event_id: u64,
    closed: bool,
}

fn marks_has_perm<K: Ord + Clone>(map: &BTreeMap<K, MarkMask>) -> bool {
    let keys = vfs::vops::btree_keys(map);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(m) = map.get(&keys[ki]) {
            if m.perm_bits() != 0 {
                return true;
            }
        }
        ki += 1;
    }
    false
}

struct FanotifyCore {
    #[allow(dead_code)]
    id: u64,
    init_flags: u32,
    event_f_flags: u32,
    st: SpinLock<GroupInner>,
    wq: WaitQueue,
}

pub struct FanotifyGroup {
    core: Shared<FanotifyCore>,
}

fn prune_groups_locked(list: &mut Vec<WeakShared<FanotifyCore>>) {
    let mut kept: Vec<WeakShared<FanotifyCore>> = Vec::new();
    let n = list.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == list@.len(),
        decreases n - i,
    {
        if list[i].strong_count() > 0 {
            kept.push(list[i].clone());
        }
        i += 1;
    }
    *list = kept;
}

impl FanotifyCore {
    fn new(init_flags: u32, event_f_flags: u32) -> Shared<Self> {
        let id = FANOTIFY_GROUP_ID.fetch_add(1);
        let core = Shared::new(Self {
            id,
            init_flags,
            event_f_flags,
            st: SpinLock::new(
                &GROUP_ST_CLASS,
                GroupInner {
                    inode_marks: BTreeMap::new(),
                    mount_marks: BTreeMap::new(),
                    fs_marks: BTreeMap::new(),
                    events: VecDeque::new(),
                    awaiting_response: Vec::new(),
                    reported_total: 0,
                    reported_perm: 0,
                    next_event_id: 1,
                    closed: false,
                },
            ),
            wq: WaitQueue::with_class(&GROUP_WQ_CLASS),
        });
        let mut list = FANOTIFY_GROUPS.lock_irqsave();
        prune_groups_locked(&mut *list);
        list.push(Shared::downgrade(&core));
        core
    }

    fn fid_mode(&self) -> u32 {
        self.init_flags & (FAN_REPORT_FID | FAN_REPORT_DIR_FID)
    }

    fn update_global_counts(&self, inner: &mut GroupInner) {
        let total_sz = inner.inode_marks.len()
            .saturating_add(inner.mount_marks.len())
            .saturating_add(inner.fs_marks.len());
        #[verifier::truncate]
        let new_total = total_sz as u32;
        let has_perm = marks_has_perm(&inner.inode_marks)
            || marks_has_perm(&inner.mount_marks)
            || marks_has_perm(&inner.fs_marks);
        let new_perm: u32 = if has_perm { 1u32 } else { 0u32 };
        if new_total > inner.reported_total {
            let _ = FANOTIFY_MARK_COUNT.fetch_add(new_total - inner.reported_total);
        } else if inner.reported_total > new_total {
            let _ = FANOTIFY_MARK_COUNT.fetch_sub(inner.reported_total - new_total);
        }
        if new_perm > inner.reported_perm {
            let _ = FANOTIFY_PERM_COUNT.fetch_add(new_perm - inner.reported_perm);
        } else if inner.reported_perm > new_perm {
            let _ = FANOTIFY_PERM_COUNT.fetch_sub(inner.reported_perm - new_perm);
        }
        inner.reported_total = new_total;
        inner.reported_perm = new_perm;
    }

    fn try_merge_tail(&self, inner: &mut GroupInner, ev: &FanEvent) -> bool {
        let n = inner.events.len();
        let take = if n < MAX_MERGE_SCAN { n } else { MAX_MERGE_SCAN };
        if take == 0 {
            return false;
        }
        let mut tmp: Vec<FanEvent> = Vec::new();
        let mut i: usize = 0;
        let mut merged = false;
        while i < take
            invariant
                0 <= i <= take,
            decreases take - i,
        {
            match inner.events.pop_back() {
                Some(mut old) => {
                    if !merged
                        && old.perm.is_none()
                        && !old.is_overflow()
                        && (old.mask & FAN_RENAME == 0)
                        && old.host_id == ev.host_id
                        && (old.mask & FAN_ONDIR) == (ev.mask & FAN_ONDIR)
                    {
                        let same_target = if self.fid_mode() == 0 {
                            match (&old.open_target, &ev.open_target) {
                                (Some((ov, ol, _)), Some((nv, nl, _))) => {
                                    ov.id() == nv.id() && ol.mnt == nl.mnt && ol.ino == nl.ino
                                }
                                _ => false,
                            }
                        } else {
                            fid_infos_eq(&old.infos, &ev.infos)
                        };
                        if same_target {
                            old.mask |= ev.mask;
                            merged = true;
                        }
                    }
                    tmp.push(old);
                    if merged {
                        break;
                    }
                }
                None => break,
            }
            i += 1;
        }
        while let Some(item) = tmp.pop()
            decreases tmp.len(),
        {
            inner.events.push_back(item);
        }
        merged
    }

    fn queue_or_merge(&self, inner: &mut GroupInner, mut ev: FanEvent) {
        if ev.perm.is_none() && (ev.mask & FAN_RENAME == 0) {
            if self.try_merge_tail(inner, &ev) {
                return;
            }
        }
        let unlimited = self.init_flags & FAN_UNLIMITED_QUEUE != 0;
        let back_ov = match vfs::vops::vecdeque_back(&inner.events) {
            Some(e) => e.is_overflow(),
            None => false,
        };
        match decide_queue_action(inner.events.len(), unlimited, ev.perm.is_some(), back_ov) {
            FanQueueDecision::EnqueueOverflow => {
                let origin_pid_ns = match crate::nsproxy::find_pid_ns(0) {
                    Some(n) => n,
                    None => crate::nsproxy::current().pid,
                };
                inner.events.push_back(FanEvent {
                    id: 0,
                    mask: FAN_Q_OVERFLOW,
                    host_id: 0,
                    origin_pid_ns,
                    open_target: None,
                    infos: Vec::new(),
                    perm: None,
                });
                return;
            }
            FanQueueDecision::DropAlreadyOverflowed => return,
            FanQueueDecision::EnqueueNormal => {}
        }
        let id = inner.next_event_id;
        inner.next_event_id = inner.next_event_id.wrapping_add(1);
        ev.id = id;
        inner.events.push_back(ev);
    }
}

impl FanotifyGroup {
    fn new(init_flags: u32, event_f_flags: u32) -> Arc<Self> {
        Arc::new(Self {
            core: FanotifyCore::new(init_flags, event_f_flags),
        })
    }

    fn drop_inner(&mut self) {
        let mut waiters: Vec<Arc<PermWait>> = Vec::new();
        {
            let mut st_g = self.core.st.lock_irqsave();
            let st = st_g.borrow_mut();
            st.closed = true;
            while let Some(ev) = st.events.pop_front()
                decreases st.events@.len(),
            {
                if let Some(p) = ev.perm {
                    waiters.push(p);
                }
            }
            while let Some((_, p)) = st.awaiting_response.pop()
                decreases st.awaiting_response@.len(),
            {
                waiters.push(p);
            }
            st.inode_marks.clear();
            st.mount_marks.clear();
            st.fs_marks.clear();
            self.core.update_global_counts(st);
        }
        let wn = waiters.len();
        let mut wi: usize = 0;
        while wi < wn
            invariant
                0 <= wi <= wn,
                wn == waiters@.len(),
            decreases wn - wi,
        {
            *waiters[wi].state.lock_irqsave() = Some(FAN_ALLOW);
            waiters[wi].wq.wake_all();
            wi += 1;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for FanotifyGroup {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

fn current_origin() -> (u32, Arc<crate::nsproxy::PidNs>) {
    let tid = match current_thread() {
        Some(t) => t.tid,
        None => 0,
    };
    let pid = match current_process() {
        Some(p) => p.pid,
        None => 0,
    };
    let pns = crate::nsproxy::current().pid;
    let host_id = if tid != 0 { tid } else { pid };
    (host_id, pns)
}

fn live_groups() -> Vec<Shared<FanotifyCore>> {
    let mut list = FANOTIFY_GROUPS.lock_irqsave();
    prune_groups_locked(&mut *list);
    let list_ref = &*list;
    let mut out: Vec<Shared<FanotifyCore>> = Vec::new();
    let n = list_ref.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == list_ref@.len(),
        decreases n - i,
    {
        if let Some(c) = list_ref[i].upgrade() {
            out.push(c);
        }
        i += 1;
    }
    out
}

fn resolve_origin_host_id(grp: &FanotifyCore) -> (u32, Arc<crate::nsproxy::PidNs>) {
    if grp.init_flags & FAN_REPORT_TID != 0 {
        current_origin()
    } else {
        let pid = match current_process() {
            Some(p) => p.pid,
            None => 0,
        };
        let pns = crate::nsproxy::current().pid;
        (pid, pns)
    }
}

fn open_event_fd(ns: &Arc<Vfs>, loc: Loc, flags: u32, path_hint: Option<String>) -> Result<i32, i32> {
    let acc = flags & O_ACCMODE;
    if acc != O_RDONLY && ns.is_ro(loc) {
        return Err(EROFS);
    }
    let _a = ns.stat(loc)?;
    let kind = Kind::Inode {
        ns: ns.clone(),
        loc,
        fs: ns.fs(loc),
    };
    let path = match ns.path_of(loc) {
        Ok(p) => Some(p),
        Err(_) => path_hint,
    };
    let f = File::new_with_path(kind, flags & !O_CLOEXEC, path);
    f.no_fanotify.store(true);
    let t = crate::syscall::files()?;
    t.alloc(
        0,
        process::Fd {
            file: f,
            cloexec: flags & O_CLOEXEC != 0,
        },
    )
}

fn remove_awaiting_response(awaiting: &mut Vec<(i32, Arc<PermWait>)>, fd: i32) -> Option<Arc<PermWait>> {
    let mut i: usize = 0;
    while i < awaiting.len()
        decreases awaiting@.len() - i,
    {
        if awaiting[i].0 == fd {
            return Some(awaiting.remove(i).1);
        }
        i += 1;
    }
    None
}

fn remove_event_by_id(events: &mut VecDeque<FanEvent>, ev_id: u64) {
    let mut kept: Vec<FanEvent> = Vec::new();
    while let Some(e) = events.pop_front()
        decreases events@.len(),
    {
        if e.id != ev_id {
            kept.push(e);
        }
    }
    let mut rev: Vec<FanEvent> = Vec::new();
    while let Some(e) = kept.pop()
        decreases kept@.len(),
    {
        rev.push(e);
    }
    while let Some(e) = rev.pop()
        decreases rev@.len(),
    {
        events.push_back(e);
    }
}

impl crate::anon::AnonFile for FanotifyGroup {
    fn name(&self) -> &'static str {
        "[fanotify]"
    }

    fn anon_id(&self) -> u64 {
        Shared::id(&self.core)
    }

    fn poll(&self) -> u16 {
        if self.core.st.lock_irqsave().events.len() != 0 {
            crate::anon::POLLIN
        } else {
            0
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, buf: &mut [u8], nonblock: bool) -> R {
        loop {
            {
                if self.core.st.lock_irqsave().events.len() != 0 {
                    break;
                }
            }
            if nonblock {
                return Err(EAGAIN);
            }
            let woke = self.core.wq.wait_until_deadline(
                || !vfs::vops::vecdeque_is_empty(&self.core.st.lock_irqsave().events) || crate::signal::pending_for_current(),
                None,
                true,
            );
            if !woke && crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
            if crate::signal::pending_for_current() && vfs::vops::vecdeque_is_empty(&self.core.st.lock_irqsave().events) {
                return Err(crate::signal::ERESTARTSYS);
            }
        }

        let has_pidfd = self.core.init_flags & FAN_REPORT_PIDFD != 0;
        let report_fd_err = self.core.init_flags & FAN_REPORT_FD_ERROR != 0;
        let is_tid = self.core.init_flags & FAN_REPORT_TID != 0;
        let fid_mode = self.core.fid_mode();
        let reader_pns = crate::nsproxy::current().pid;
        let mut written: usize = 0;

        loop
            invariant
                written <= buf@.len(),
        {
            let ev_opt = {
                let mut st = self.core.st.lock_irqsave();
                let need = match vfs::vops::vecdeque_front(&st.events) {
                    Some(front) => front.wire_len(has_pidfd),
                    None => break,
                };
                if buf.len().saturating_sub(written) < need {
                    if written == 0 {
                        return Err(EINVAL);
                    }
                    break;
                }
                st.events.pop_front()
            };
            let ev = match ev_opt {
                Some(e) => e,
                None => break,
            };
            let ev_len = ev.wire_len(has_pidfd);
            if buf.len().saturating_sub(written) < ev_len {
                if written == 0 {
                    return Err(EINVAL);
                }
                break;
            }

            #[verifier::truncate]
            let vpid: i32 = if ev.host_id == 0 {
                0
            } else if ev.origin_pid_ns.descends_from(&reader_pns) {
                reader_pns.vpid_of(ev.host_id) as i32
            } else {
                0
            };

            let ev_fd: i32 = if ev.is_overflow() || fid_mode != 0 {
                FAN_NOFD
            } else if let Some((ref v, loc, ref ph)) = ev.open_target {
                match open_event_fd(v, loc, self.core.event_f_flags, ph.clone()) {
                    Ok(fd) => fd,
                    Err(e) => {
                        if report_fd_err {
                            if e == i32::MIN { -EINVAL } else { -e }
                        } else if written > 0 {
                            self.core.st.lock_irqsave().events.push_front(ev);
                            break;
                        } else {
                            if let Some(perm) = ev.perm {
                                *perm.state.lock_irqsave() = Some(FAN_ALLOW);
                                perm.wq.wake_all();
                            }
                            return Err(e);
                        }
                    }
                }
            } else {
                FAN_NOFD
            };

            let pidfd_val: i32 = if has_pidfd {
                if vpid == 0 {
                    if report_fd_err { -ESRCH } else { FAN_NOPIDFD }
                } else {
                    match crate::anon::alloc_pidfd_for_fanotify(ev.host_id, is_tid) {
                        Ok(fd) => fd,
                        Err(e) => {
                            if report_fd_err {
                                if e == i32::MIN { -EINVAL } else { -e }
                            } else if e == ESRCH {
                                FAN_NOPIDFD
                            } else {
                                FAN_EPIDFD
                            }
                        }
                    }
                }
            } else {
                FAN_NOPIDFD
            };

            if let Some(perm) = ev.perm {
                let mut st = self.core.st.lock_irqsave();
                if st.closed {
                    vfs::vops::drop_val(st);
                    *perm.state.lock_irqsave() = Some(FAN_ALLOW);
                    perm.wq.wake_all();
                } else {
                    st.awaiting_response.push((ev_fd, perm));
                }
            }

            let out = &mut buf[written..written + ev_len];
            if ev_len >= FAN_EVENT_METADATA_LEN && ev_len <= u32::MAX as usize {
                pack_event_metadata(out, ev_len, ev.mask, ev_fd, vpid);
            } else {
                vfs::vops::slice_fill(out, 0u8);
                #[verifier::truncate]
                let ev_len32 = ev_len as u32;
                vfs::vops::slice_copy(&mut out[0..4], &vfs::vops::u32_to_le(ev_len32));
                out[4] = FANOTIFY_METADATA_VERSION;
                out[5] = 0;
                vfs::vops::slice_copy(&mut out[6..8], &vfs::vops::u16_to_le(FAN_EVENT_METADATA_LEN as u16));
                vfs::vops::slice_copy(&mut out[8..16], &vfs::vops::u64_to_le(ev.mask));
                vfs::vops::slice_copy(&mut out[16..20], &vfs::vops::i32_to_le(ev_fd));
                vfs::vops::slice_copy(&mut out[20..24], &vfs::vops::i32_to_le(vpid));
            }

            let mut off = FAN_EVENT_METADATA_LEN;
            let inum = ev.infos.len();
            let mut ii: usize = 0;
            while ii < inum
                invariant
                    0 <= ii <= inum,
                    inum == ev.infos@.len(),
                    off <= out@.len(),
                decreases inum - ii,
            {
                let ilen = ev.infos[ii].wire_len();
                if ilen > out.len() - off {
                    break;
                }
                ev.infos[ii].write_to(&mut out[off..off + ilen]);
                off += ilen;
                ii += 1;
            }
            if has_pidfd {
                if out.len() >= off && out.len() - off >= FAN_EVENT_INFO_PIDFD_LEN {
                    pack_pidfd_info(out, off, pidfd_val);
                }
            }

            written += ev_len;
        }

        if written == 0 {
            Err(EINVAL)
        } else {
            Ok(written as i64)
        }
    }

    fn write(&self, buf: &[u8], _nonblock: bool) -> R {
        let blen = buf.len();
        if blen < 8 {
            return Err(EINVAL);
        }
        let lim = blen - 8;
        let mut count: usize = 0;
        let mut wake_list: Vec<(Arc<PermWait>, u32)> = Vec::new();
        let mut pos: usize = 0;
        while pos <= lim
            invariant
                0 <= pos <= blen,
                blen == buf@.len(),
                lim == blen - 8,
                count <= pos,
            decreases blen - pos,
        {
            let chunk = &buf[pos..pos + 8];
            pos += 8;
            let (fd, resp) = match perm_write_pair_decode(chunk) {
                Ok(pair) => pair,
                Err(_) => {
                    if count == 0 {
                        return Err(EINVAL);
                    }
                    break;
                }
            };
            let perm = {
                let mut st = self.core.st.lock_irqsave();
                match remove_awaiting_response(&mut st.awaiting_response, fd) {
                    Some(p) => p,
                    None => {
                        if count == 0 {
                            return Err(ENOENT);
                        }
                        break;
                    }
                }
            };
            wake_list.push((perm, resp));
            count = count.saturating_add(8);
        }
        let wn = wake_list.len();
        let mut wi: usize = 0;
        while wi < wn
            invariant
                0 <= wi <= wn,
                wn == wake_list@.len(),
            decreases wn - wi,
        {
            *wake_list[wi].0.state.lock_irqsave() = Some(wake_list[wi].1);
            wake_list[wi].0.wq.wake_all();
            wi += 1;
        }
        if count == 0 { Err(EINVAL) } else { Ok(count as i64) }
    }
}

// ---- syscalls ---------------------------------------------------------------------------

pub fn sys_fanotify_init(flags: u32, event_f_flags: u32) -> R {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    let bad_f_flags = O_CREAT | O_EXCL | O_TRUNC | O_DIRECTORY | O_NOFOLLOW | O_PATH;
    validate_fanotify_init(flags, event_f_flags & O_ACCMODE, (event_f_flags & bad_f_flags) != 0)?;

    let grp = FanotifyGroup::new(flags, event_f_flags);
    let anon_flags = (if flags & FAN_NONBLOCK != 0 { O_NONBLOCK } else { 0 })
        | (if flags & FAN_CLOEXEC != 0 { O_CLOEXEC } else { 0 });
    crate::anon::install_anon(crate::anon::AnonHandle::Fanotify(grp), anon_flags)
}

pub fn sys_fanotify_mark(fd: i32, flags: u32, mask: u64, dirfd: i32, pathname: u64) -> R {
    let f = crate::syscall::file(fd)?;
    let grp: Shared<FanotifyCore> = match &f.kind {
        Kind::Anon(a) => match a.as_fanotify() {
            Some(fg) => fg.core.clone(),
            None => return Err(EINVAL),
        },
        _ => return Err(EINVAL),
    };

    let (action, mtype) = validate_fanotify_mark_flags(flags)?;

    if action == FAN_MARK_FLUSH {
        let mut st = grp.st.lock_irqsave();
        match mtype {
            FAN_MARK_MOUNT => st.mount_marks.clear(),
            FAN_MARK_FILESYSTEM => st.fs_marks.clear(),
            _ => st.inode_marks.clear(),
        }
        grp.update_global_counts(&mut st);
        return Ok(0);
    }

    validate_fanotify_mark_mask_and_class(flags, grp.init_flags, mask, mtype)?;
    let is_add = action == FAN_MARK_ADD;
    let is_new_ignore = flags & FAN_MARK_IGNORE != 0;
    let is_ignore = is_new_ignore || (flags & FAN_MARK_IGNORED_MASK != 0);
    let surv_modify = flags & FAN_MARK_IGNORED_SURV_MODIFY != 0;

    let follow = flags & FAN_MARK_DONT_FOLLOW == 0;
    let (v, loc) = if pathname == 0 {
        let tf = crate::syscall::file(dirfd)?;
        match &tf.kind {
            Kind::Inode { ns, loc, .. } | Kind::Chr { ns, loc, .. } => (ns.clone(), *loc),
            _ => {
                if mtype != 0 {
                    return Err(EINVAL);
                }
                return Err(EBADF);
            }
        }
    } else {
        let p = crate::syscall::read_cstr_pub(pathname)?;
        if p.is_empty() {
            return Err(ENOENT);
        }
        let v = crate::storage::ns();
        let b = if vfs::vops::str_starts_with(p.as_str(), "/") {
            let proc_arc = match current_process() {
                Some(pa) => pa,
                None => return Err(EBADF),
            };
            let root = proc_arc.fs.lock_irqsave().root;
            root
        } else if dirfd == -100 {
            let proc_arc = match current_process() {
                Some(pa) => pa,
                None => return Err(EBADF),
            };
            let cwd = proc_arc.fs.lock_irqsave().cwd;
            cwd
        } else {
            let df = crate::syscall::file(dirfd)?;
            let (_, dl) = match df.loc() {
                Some(pair) => pair,
                None => return Err(ENOTDIR),
            };
            dl
        };
        let l = v.resolve(b, p.as_str(), follow)?;
        (v, l)
    };

    let attr = v.stat(loc)?;
    let is_dir = vfs::is_dir(attr.mode);
    validate_fanotify_mark_target(flags, grp.init_flags, mask, mtype, is_dir)?;

    let fs_id = v.fs_id(loc);
    let mut st = grp.st.lock_irqsave();
    let map_res = match mtype {
        FAN_MARK_MOUNT => update_mark_entry(&mut st.mount_marks, loc.mnt, mask, is_add, is_ignore, surv_modify),
        FAN_MARK_FILESYSTEM => update_mark_entry(&mut st.fs_marks, fs_id, mask, is_add, is_ignore, surv_modify),
        _ => update_mark_entry(&mut st.inode_marks, (fs_id, loc.ino), mask, is_add, is_ignore, surv_modify),
    };
    grp.update_global_counts(&mut st);
    match map_res {
        Ok(()) => Ok(0),
        Err(e) => Err(e),
    }
}

fn update_mark_entry<K: Ord + Copy>(
    map: &mut BTreeMap<K, MarkMask>,
    key: K,
    mask: u64,
    is_add: bool,
    is_ignore: bool,
    surv_modify: bool,
) -> Result<(), i32> {
    if is_add {
        match map.get_mut(&key) {
            Some(entry) => {
                if is_ignore {
                    entry.ignored_mask |= mask;
                    if surv_modify {
                        entry.surv_modify = true;
                    }
                } else {
                    entry.mask |= mask;
                }
            }
            None => {
                let mut entry = MarkMask::empty();
                if is_ignore {
                    entry.ignored_mask |= mask;
                    if surv_modify {
                        entry.surv_modify = true;
                    }
                } else {
                    entry.mask |= mask;
                }
                map.insert(key, entry);
            }
        }
        Ok(())
    } else {
        let should_remove = {
            let entry = match map.get_mut(&key) {
                Some(e) => e,
                None => return Err(ENOENT),
            };
            if is_ignore {
                entry.ignored_mask &= !mask;
            } else {
                entry.mask &= !mask;
            }
            (!is_ignore && entry.mask == 0) || (entry.mask == 0 && entry.ignored_mask == 0)
        };
        if should_remove {
            map.remove(&key);
        }
        Ok(())
    }
}

// ---- notification helpers ---------------------------------------------------------------

fn applicable_mask(m: MarkMask, is_dir: bool) -> u64 {
    mark_applicable_mask(m, is_dir)
}

fn applicable_ignore(m: MarkMask, is_dir: bool) -> u64 {
    mark_applicable_ignore(m, is_dir)
}

fn clear_ignore_on_modify_if_needed(m: &mut MarkMask) {
    mark_clear_ignore_on_modify(m);
}

fn collect_file_mask_and_clear_modify(
    st: &mut GroupInner,
    fs_id: usize,
    ino: u64,
    mnt: Option<usize>,
    parent_ino: Option<u64>,
    event_mask: u64,
    is_dir: bool,
) -> u64 {
    let mut watch_mask = 0u64;
    let mut ignore_mask = 0u64;

    if let Some(m) = st.inode_marks.get_mut(&(fs_id, ino)) {
        watch_mask |= applicable_mask(*m, is_dir);
        ignore_mask |= applicable_ignore(*m, is_dir);
        if (event_mask & FAN_MODIFY != 0) && !is_dir {
            clear_ignore_on_modify_if_needed(m);
        }
    }
    if let Some(p_ino) = parent_ino {
        if p_ino != ino {
            if let Some(pm) = st.inode_marks.get_mut(&(fs_id, p_ino)) {
                if !is_dir || (pm.mask & FAN_ONDIR != 0) {
                    if pm.mask & FAN_EVENT_ON_CHILD != 0 {
                        watch_mask |= applicable_mask(*pm, is_dir);
                    }
                    if pm.ignored_mask & FAN_EVENT_ON_CHILD != 0 {
                        ignore_mask |= applicable_ignore(*pm, is_dir);
                    }
                }
                if (event_mask & FAN_MODIFY != 0) && !is_dir {
                    clear_ignore_on_modify_if_needed(pm);
                }
            }
        }
    }
    if let Some(mnt_id) = mnt {
        if let Some(mm) = st.mount_marks.get_mut(&mnt_id) {
            watch_mask |= applicable_mask(*mm, is_dir);
            ignore_mask |= applicable_ignore(*mm, is_dir);
            if (event_mask & FAN_MODIFY != 0) && !is_dir {
                clear_ignore_on_modify_if_needed(mm);
            }
        }
    }
    if let Some(fm) = st.fs_marks.get_mut(&fs_id) {
        watch_mask |= applicable_mask(*fm, is_dir);
        ignore_mask |= applicable_ignore(*fm, is_dir);
        if (event_mask & FAN_MODIFY != 0) && !is_dir {
            clear_ignore_on_modify_if_needed(fm);
        }
    }

    combine_mark_event_mask(event_mask, watch_mask, ignore_mask)
}

fn build_file_infos(
    grp: &FanotifyCore,
    fsid: [i32; 2],
    ino: u64,
    parent: &Option<(u64, String)>,
    is_dir: bool,
) -> Option<Vec<FidInfo>> {
    let fid_mode = grp.fid_mode();
    if fid_mode == 0 {
        return Some(Vec::new());
    }
    let report_name = grp.init_flags & FAN_REPORT_NAME != 0;
    let mut infos = Vec::new();
    if is_dir {
        if grp.init_flags & FAN_REPORT_DIR_FID != 0 {
            infos.push(FidInfo {
                info_type: if report_name { FAN_EVENT_INFO_TYPE_DFID_NAME } else { FAN_EVENT_INFO_TYPE_DFID },
                fsid,
                ino,
                name: if report_name { String::from(".") } else { String::new() },
            });
        } else {
            infos.push(FidInfo {
                info_type: FAN_EVENT_INFO_TYPE_FID,
                fsid,
                ino,
                name: String::new(),
            });
        }
    } else {
        if grp.init_flags & FAN_REPORT_DIR_FID != 0 {
            if let Some((dino, nm)) = parent {
                infos.push(FidInfo {
                    info_type: if report_name { FAN_EVENT_INFO_TYPE_DFID_NAME } else { FAN_EVENT_INFO_TYPE_DFID },
                    fsid,
                    ino: *dino,
                    name: if report_name { nm.clone() } else { String::new() },
                });
            } else if grp.init_flags & FAN_REPORT_FID == 0 {
                return None;
            }
        }
        if grp.init_flags & FAN_REPORT_FID != 0 {
            infos.push(FidInfo {
                info_type: FAN_EVENT_INFO_TYPE_FID,
                fsid,
                ino,
                name: String::new(),
            });
        }
    }
    Some(infos)
}

fn deliver_file_one(
    v: &Arc<Vfs>,
    fs_id: usize,
    ino: u64,
    mnt: Option<usize>,
    parent: Option<(u64, String)>,
    mask: u64,
    is_dir: bool,
    open_loc: Option<Loc>,
) {
    let groups = live_groups();
    if groups.is_empty() {
        return;
    }
    let fsid = fsid_for_fs(fs_id);
    let p_ino = match parent {
        Some((d, _)) => Some(d),
        None => None,
    };

    let gn = groups.len();
    let mut gi: usize = 0;
    while gi < gn
        invariant
            0 <= gi <= gn,
            gn == groups@.len(),
        decreases gn - gi,
    {
        let grp = &groups[gi];
        gi += 1;
        let (host_id, origin_pid_ns) = resolve_origin_host_id(&**grp);
        {
            let mut st = grp.st.lock_irqsave();
            if st.closed {
                continue;
            }
            let matched = collect_file_mask_and_clear_modify(
                &mut st,
                fs_id,
                ino,
                mnt,
                p_ino,
                mask,
                is_dir,
            );
            if matched == 0 {
                continue;
            }
            if grp.fid_mode() == 0 && open_loc.is_none() {
                continue;
            }
            let infos = match build_file_infos(&**grp, fsid, ino, &parent, is_dir) {
                Some(v) => v,
                None => continue,
            };
            let out_mask = if grp.fid_mode() != 0 && is_dir {
                matched | FAN_ONDIR
            } else {
                matched & !FAN_ONDIR
            };
            let open_target = if grp.fid_mode() == 0 {
                match open_loc {
                    Some(l) => Some((v.clone(), l, None)),
                    None => None,
                }
            } else {
                None
            };
            grp.queue_or_merge(
                &mut st,
                FanEvent {
                    id: 0,
                    mask: out_mask,
                    host_id,
                    origin_pid_ns,
                    open_target,
                    infos,
                    perm: None,
                },
            );
        }
        grp.wq.wake_all();
        crate::anon::global_poll_hub().notify();
    }
}

pub fn notify_file(v: &Arc<Vfs>, loc: Loc, parent: Option<(u64, String)>, mask: u64, is_dir: bool) {
    if !has_marks() {
        return;
    }
    let fs = v.fs(loc);
    let fs_id = v.fs_id(loc);
    deliver_file_one(v, fs_id, loc.ino, Some(loc.mnt), parent, mask, is_dir, Some(loc));

    if let Some((real_fs_id, real_ino)) = fs.backing_fs(loc.ino) {
        deliver_file_one(v, real_fs_id, real_ino, None, None, mask, is_dir, None);
    }
}

pub fn notify_dirent(v: &Arc<Vfs>, dir_loc: Loc, child_ino: u64, name: &str, mask: u64, child_is_dir: bool) {
    if !has_marks() {
        return;
    }
    let groups = live_groups();
    if groups.is_empty() {
        return;
    }
    let fs_id = v.fs_id(dir_loc);
    let fsid = fsid_for_fs(fs_id);

    let gn = groups.len();
    let mut gi: usize = 0;
    while gi < gn
        invariant
            0 <= gi <= gn,
            gn == groups@.len(),
        decreases gn - gi,
    {
        let grp = &groups[gi];
        gi += 1;
        if grp.fid_mode() == 0 {
            continue;
        }
        let report_name = grp.init_flags & FAN_REPORT_NAME != 0;
        let report_target = grp.init_flags & FAN_REPORT_TARGET_FID != 0;
        let (host_id, origin_pid_ns) = resolve_origin_host_id(&**grp);
        {
            let mut st = grp.st.lock_irqsave();
            if st.closed {
                continue;
            }
            let mut watch_mask = 0u64;
            let mut ignore_mask = 0u64;
            if let Some(m) = st.inode_marks.get(&(fs_id, dir_loc.ino)) {
                watch_mask |= applicable_mask(*m, child_is_dir);
                ignore_mask |= applicable_ignore(*m, child_is_dir);
            }
            if let Some(fm) = st.fs_marks.get(&fs_id) {
                watch_mask |= applicable_mask(*fm, child_is_dir);
                ignore_mask |= applicable_ignore(*fm, child_is_dir);
            }
            let matched = mask & watch_mask & !ignore_mask;
            if matched == 0 {
                continue;
            }
            let out_mask = matched | if child_is_dir { FAN_ONDIR } else { 0 };
            let mut infos = Vec::new();
            if grp.init_flags & FAN_REPORT_DIR_FID != 0 {
                infos.push(FidInfo {
                    info_type: if report_name { FAN_EVENT_INFO_TYPE_DFID_NAME } else { FAN_EVENT_INFO_TYPE_DFID },
                    fsid,
                    ino: dir_loc.ino,
                    name: if report_name { String::from(name) } else { String::new() },
                });
                if report_target && child_ino != 0 {
                    infos.push(FidInfo {
                        info_type: FAN_EVENT_INFO_TYPE_FID,
                        fsid,
                        ino: child_ino,
                        name: String::new(),
                    });
                }
            } else {
                infos.push(FidInfo {
                    info_type: FAN_EVENT_INFO_TYPE_FID,
                    fsid,
                    ino: dir_loc.ino,
                    name: String::new(),
                });
            }
            grp.queue_or_merge(
                &mut st,
                FanEvent {
                    id: 0,
                    mask: out_mask,
                    host_id,
                    origin_pid_ns,
                    open_target: None,
                    infos,
                    perm: None,
                },
            );
        }
        grp.wq.wake_all();
        crate::anon::global_poll_hub().notify();
    }
}

pub fn notify_self(v: &Arc<Vfs>, loc: Loc, mask: u64, is_dir: bool) {
    if !has_marks() {
        return;
    }
    let groups = live_groups();
    if groups.is_empty() {
        return;
    }
    let fs_id = v.fs_id(loc);
    let fsid = fsid_for_fs(fs_id);

    let gn = groups.len();
    let mut gi: usize = 0;
    while gi < gn
        invariant
            0 <= gi <= gn,
            gn == groups@.len(),
        decreases gn - gi,
    {
        let grp = &groups[gi];
        gi += 1;
        let fid_mode = grp.fid_mode();
        if fid_mode == 0 {
            continue;
        }
        if !is_dir && (grp.init_flags & FAN_REPORT_FID == 0) {
            if mask & FAN_DELETE_SELF != 0 {
                let mut st = grp.st.lock_irqsave();
                if st.inode_marks.remove(&(fs_id, loc.ino)).is_some() {
                    grp.update_global_counts(&mut st);
                }
            }
            continue;
        }
        let report_name = grp.init_flags & FAN_REPORT_NAME != 0;
        let mut wake = false;
        let (host_id, origin_pid_ns) = resolve_origin_host_id(&**grp);
        {
            let mut st = grp.st.lock_irqsave();
            if st.closed {
                continue;
            }
            let mut watch_mask = 0u64;
            let mut ignore_mask = 0u64;
            if let Some(m) = st.inode_marks.get(&(fs_id, loc.ino)) {
                watch_mask |= applicable_mask(*m, is_dir);
                ignore_mask |= applicable_ignore(*m, is_dir);
            }
            if let Some(fm) = st.fs_marks.get(&fs_id) {
                watch_mask |= applicable_mask(*fm, is_dir);
                ignore_mask |= applicable_ignore(*fm, is_dir);
            }
            let matched = mask & watch_mask & !ignore_mask;
            if matched != 0 {
                let out_mask = matched | if is_dir { FAN_ONDIR } else { 0 };
                let info = if is_dir && (grp.init_flags & FAN_REPORT_DIR_FID != 0) {
                    FidInfo {
                        info_type: if report_name { FAN_EVENT_INFO_TYPE_DFID_NAME } else { FAN_EVENT_INFO_TYPE_DFID },
                        fsid,
                        ino: loc.ino,
                        name: if report_name { String::from(".") } else { String::new() },
                    }
                } else {
                    FidInfo {
                        info_type: FAN_EVENT_INFO_TYPE_FID,
                        fsid,
                        ino: loc.ino,
                        name: String::new(),
                    }
                };
                let mut infos = Vec::new();
                infos.push(info);
                grp.queue_or_merge(
                    &mut st,
                    FanEvent {
                        id: 0,
                        mask: out_mask,
                        host_id,
                        origin_pid_ns,
                        open_target: None,
                        infos,
                        perm: None,
                    },
                );
                wake = true;
            }
            if mask & FAN_DELETE_SELF != 0 {
                if st.inode_marks.remove(&(fs_id, loc.ino)).is_some() {
                    grp.update_global_counts(&mut st);
                }
            }
        }
        if wake {
            grp.wq.wake_all();
        crate::anon::global_poll_hub().notify();
        }
    }
}

pub fn notify_rename(
    v: &Arc<Vfs>,
    old_dir: Loc,
    old_name: &str,
    new_dir: Loc,
    new_name: &str,
    child_ino: u64,
    is_dir: bool,
) {
    if !has_marks() {
        return;
    }
    let groups = live_groups();
    if groups.is_empty() {
        return;
    }
    let fs_id = v.fs_id(old_dir);
    let fsid = fsid_for_fs(fs_id);

    let gn = groups.len();
    let mut gi: usize = 0;
    while gi < gn
        invariant
            0 <= gi <= gn,
            gn == groups@.len(),
        decreases gn - gi,
    {
        let grp = &groups[gi];
        gi += 1;
        if grp.init_flags & FAN_REPORT_NAME == 0 {
            continue;
        }
        let report_target = grp.init_flags & FAN_REPORT_TARGET_FID != 0;
        let (host_id, origin_pid_ns) = resolve_origin_host_id(&**grp);
        {
            let mut st = grp.st.lock_irqsave();
            if st.closed {
                continue;
            }
            let fm_ign = match st.fs_marks.get(&fs_id) {
                Some(m) => applicable_ignore(*m, is_dir),
                None => 0,
            };
            let old_ign = match st.inode_marks.get(&(fs_id, old_dir.ino)) {
                Some(m) => applicable_ignore(*m, is_dir),
                None => 0,
            };
            let new_ign = match st.inode_marks.get(&(fs_id, new_dir.ino)) {
                Some(m) => applicable_ignore(*m, is_dir),
                None => 0,
            };
            let ignored = fm_ign | old_ign | new_ign;
            if ignored & FAN_RENAME != 0 {
                continue;
            }

            let fs_watches = match st.fs_marks.get(&fs_id) {
                Some(m) => applicable_mask(*m, is_dir) & FAN_RENAME != 0,
                None => false,
            };
            let old_watches = fs_watches || match st.inode_marks.get(&(fs_id, old_dir.ino)) {
                Some(m) => applicable_mask(*m, is_dir) & FAN_RENAME != 0,
                None => false,
            };
            let new_watches = fs_watches || match st.inode_marks.get(&(fs_id, new_dir.ino)) {
                Some(m) => applicable_mask(*m, is_dir) & FAN_RENAME != 0,
                None => false,
            };
            if !old_watches && !new_watches {
                continue;
            }

            let mut infos = Vec::new();
            if old_watches {
                infos.push(FidInfo {
                    info_type: FAN_EVENT_INFO_TYPE_OLD_DFID_NAME,
                    fsid,
                    ino: old_dir.ino,
                    name: String::from(old_name),
                });
            }
            if new_watches {
                infos.push(FidInfo {
                    info_type: FAN_EVENT_INFO_TYPE_NEW_DFID_NAME,
                    fsid,
                    ino: new_dir.ino,
                    name: String::from(new_name),
                });
            }
            if report_target && child_ino != 0 {
                infos.push(FidInfo {
                    info_type: FAN_EVENT_INFO_TYPE_FID,
                    fsid,
                    ino: child_ino,
                    name: String::new(),
                });
            }
            let out_mask = FAN_RENAME | if is_dir { FAN_ONDIR } else { 0 };
            grp.queue_or_merge(
                &mut st,
                FanEvent {
                    id: 0,
                    mask: out_mask,
                    host_id,
                    origin_pid_ns,
                    open_target: None,
                    infos,
                    perm: None,
                },
            );
        }
        grp.wq.wake_all();
        crate::anon::global_poll_hub().notify();
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn notify_perm(v: &Arc<Vfs>, loc: Loc, is_dir: bool, mask: u64) -> Result<(), i32> {
    if !has_perm_marks() {
        return Ok(());
    }
    let groups = live_groups();
    if groups.is_empty() {
        return Ok(());
    }
    let fs_id = v.fs_id(loc);
    let parent_ino = match lookup_live_name(fs_id, loc.ino) {
        Some((d, _)) => Some(d),
        None => None,
    };

    let gn = groups.len();
    let mut gi: usize = 0;
    while gi < gn
        invariant
            0 <= gi <= gn,
            gn == groups@.len(),
        decreases gn - gi,
    {
        let grp = &groups[gi];
        gi += 1;
        let class = grp.init_flags & FAN_ALL_CLASS_BITS;
        if class == FAN_CLASS_NOTIF {
            continue;
        }
        let (host_id, origin_pid_ns) = resolve_origin_host_id(&**grp);
        let perm = PermWait::new();
        let ev_id: u64;
        {
            let mut st = grp.st.lock_irqsave();
            if st.closed {
                continue;
            }
            let matched = collect_file_mask_and_clear_modify(
                &mut st,
                fs_id,
                loc.ino,
                Some(loc.mnt),
                parent_ino,
                mask,
                is_dir,
            );
            if matched == 0 {
                continue;
            }
            let next_id = st.next_event_id;
            ev_id = next_id;
            grp.queue_or_merge(
                &mut st,
                FanEvent {
                    id: 0,
                    mask: matched,
                    host_id,
                    origin_pid_ns,
                    open_target: Some((v.clone(), loc, None)),
                    infos: Vec::new(),
                    perm: Some(perm.clone()),
                },
            );
        }
        grp.wq.wake_all();
        crate::anon::global_poll_hub().notify();

        loop {
            if let Some(resp) = *perm.state.lock_irqsave() {
                if resp & FAN_DENY != 0 {
                    return Err(perm_deny_errno(resp, EPERM));
                }
                break;
            }
            if crate::signal::fatal_pending_for_current() {
                let mut st = grp.st.lock_irqsave();
                remove_event_by_id(&mut st.events, ev_id);
                return Err(crate::signal::ERESTARTSYS);
            }
            let _ = perm.wq.wait_until_deadline(
                || perm.state.lock_irqsave().is_some() || crate::signal::fatal_pending_for_current(),
                None,
                false,
            );
        }
    }
    Ok(())
}

pub fn on_umount(mnt: usize) {
    if !has_marks() {
        return;
    }
    let groups = live_groups();
    let gn = groups.len();
    let mut gi: usize = 0;
    while gi < gn
        invariant
            0 <= gi <= gn,
            gn == groups@.len(),
        decreases gn - gi,
    {
        let mut st = groups[gi].st.lock_irqsave();
        if st.mount_marks.remove(&mnt).is_some() {
            groups[gi].update_global_counts(&mut st);
        }
        gi += 1;
    }
}

} // verus!
