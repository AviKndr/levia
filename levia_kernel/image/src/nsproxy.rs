// SPDX-License-Identifier: Apache-2.0
//! The namespaces a process holds (kernel/nsproxy.c): user
//! (kernel/user_namespace.c), UTS (kernel/utsname.c) and network (the
//! net::ns half). PID, mount, IPC, cgroup and time namespaces are not built;
//! asking for one is EINVAL, which is what a kernel configured without them
//! answers (copy_utsname() and friends under !CONFIG_*_NS).
//!
//! Capabilities follow cap_capable(): a user namespace gives its creator a
//! full set, valid in that namespace and those it owns. `Cred::has()` is
//! capable() -- the initial namespace -- so nothing gained in a child
//! namespace reaches files, ids or devices of the host. Resources a
//! namespace owns (its network interfaces and sockets, its hostname) ask
//! `ns_capable()` instead.
//!
//! What is not done: ids are translated only where a process reads its
//! own (getuid() and friends); files, /proc and signals still show host ids
//! (bug M7-5).
extern crate alloc;
use crate::perm::{self, Cred};
use crate::process;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use image_mm_sched::cgroup::{can_nest_userns, can_write_unpriv_id_map, check_clone_userns_flags};

pub use image_proc::nsproxy::*;

verus! {

/// /proc/sys/user/max_user_namespaces (writable); USER_NS nesting stops at 32.
pub exec static MAX_USER_NAMESPACES: AtomicU32Cell = AtomicU32Cell::new(7789);
/// Last supported Linux capability id (/proc/sys/kernel/cap_last_cap).
#[allow(dead_code)]
pub const CAP_LAST_CAP: u32 = perm::CAP_LAST_CAP;
pub const CAP_LAST_CAP_PROC: &str = "40\n";

exec static NS_SEQ: AtomicU32Cell = AtomicU32Cell::new(1);
pub exec static NON_INIT_PID_NS: AtomicU32Cell = AtomicU32Cell::new(0);
pub exec static NON_INIT_MNT_NS: AtomicU32Cell = AtomicU32Cell::new(0);

} // verus!


verus! {

// ---- user namespaces --------------------------------------------------------

pub struct UserNs {
    pub id: u32,
    pub inum: u64,
    pub level: u32,
    pub parent: Option<Arc<UserNs>>,
    /// The creator's effective ids (in the parent namespace's terms).
    pub owner: u32,
    pub group: u32,
    pub uid_map: SpinLock<Option<Vec<Extent>>>,
    pub gid_map: SpinLock<Option<Vec<Extent>>>,
    /// /proc/<pid>/setgroups: "allow" until "deny" is written.
    pub setgroups_allowed: AtomicBoolCell,
}

exec static USERNS_CLASS: LockClass = LockClass::new("user_ns_maps");
exec static COUNT: AtomicU32Cell = AtomicU32Cell::new(0);

fn user_ns_chain_find(start: Arc<UserNs>, id: u32) -> Option<Arc<UserNs>> {
    let mut cur = start;
    loop
        decreases cur.level,
    {
        if cur.id == id {
            return Some(cur);
        }
        match cur.parent.clone() {
            Some(p) if p.level < cur.level => cur = p,
            _ => return None,
        }
    }
}

fn pid_ns_chain_find(start: Arc<PidNs>, id: u32) -> Option<Arc<PidNs>> {
    let mut cur = start;
    loop
        decreases cur.level,
    {
        if cur.id == id {
            return Some(cur);
        }
        match cur.parent.clone() {
            Some(p) if p.level < cur.level => cur = p,
            _ => return None,
        }
    }
}

impl UserNs {
    /// Is `ancestor` this namespace or one of its parents?
    pub fn descends_from(self: &Arc<UserNs>, ancestor: &UserNs) -> bool {
        user_ns_chain_find(self.clone(), ancestor.id).is_some()
    }

    /// from_kuid(): a host id as seen in this namespace.
    pub fn from_host(&self, id: u32, gid: bool) -> u32
        decreases self.level,
    {
        let lower = match &self.parent {
            Some(p) => {
                if p.level < self.level {
                    p.from_host(id, gid)
                } else {
                    return OVERFLOW_ID;
                }
            }
            None => return id,
        };
        if lower == OVERFLOW_ID && id != OVERFLOW_ID {
            return OVERFLOW_ID;
        }
        let m = if gid { self.gid_map.lock_irqsave() } else { self.uid_map.lock_irqsave() };
        match m.as_ref() {
            Some(v) => match map_id_up_checked(v, lower) {
                Some(mapped) => mapped,
                None => OVERFLOW_ID,
            },
            None => OVERFLOW_ID,
        }
    }

    /// map_id_down() all the way: an id of this namespace as a host id.
    pub fn to_host(&self, id: u32, gid: bool) -> Option<u32>
        decreases self.level,
    {
        let Some(ref p) = self.parent else { return Some(id) };
        if p.level >= self.level {
            return None;
        }
        let lower = {
            let m = if gid { self.gid_map.lock_irqsave() } else { self.uid_map.lock_irqsave() };
            let v = match m.as_ref() {
                Some(x) => x,
                None => return None,
            };
            map_id_down_checked(v, id)?
        };
        p.to_host(lower, gid)
    }

    fn drop_inner(&mut self) {
        if self.id != 0 {
            let _ = COUNT.fetch_sub(1);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for UserNs {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

// ---- UTS namespaces ---------------------------------------------------------

pub struct UtsNs {
    pub id: u32,
    pub inum: u64,
    pub owner: Arc<UserNs>,
    pub hostname: SpinLock<String>,
    pub domainname: SpinLock<String>,
}
exec static UTS_CLASS: LockClass = LockClass::new("uts_ns");

pub struct MntNs {
    pub id: u32,
    pub inum: u64,
    pub owner: Arc<UserNs>,
    pub vfs: Arc<vfs::Vfs>,
}

// ---- Cgroup namespaces ------------------------------------------------------

pub struct CgroupNs {
    pub id: u32,
    pub inum: u64,
    pub owner: Arc<UserNs>,
    pub root_cg: u64,
}

// ---- PID namespaces ---------------------------------------------------------

pub(crate) struct PidMapInv;
impl sync::spin::LockInv<PidMap> for PidMapInv {
    open spec fn inv(v: &PidMap) -> bool {
        v.spec_wf()
    }
}

pub struct PidNs {
    pub id: u32,
    pub inum: u64,
    pub level: u32,
    pub parent: Option<Arc<PidNs>>,
    pub owner: Arc<UserNs>,
    pub(crate) map: SpinLock<PidMap, PidMapInv>,
}

exec static PIDNS_CLASS: LockClass = LockClass::new("pid_ns");

impl PidNs {
    pub fn new_child(parent: Arc<PidNs>, owner: Arc<UserNs>) -> Result<Arc<PidNs>, i32> {
        let level = can_nest_ns(parent.level)?;
        let _ = NON_INIT_PID_NS.fetch_add(1);
        let id = NS_SEQ.fetch_add(1);
        Ok(Arc::new(PidNs {
            id,
            inum: inum("pid", id),
            level,
            parent: Some(parent),
            owner,
            map: SpinLock::new_inv(&PIDNS_CLASS, PidMap::new()),
        }))
    }

    pub fn descends_from(self: &Arc<PidNs>, ancestor: &PidNs) -> bool {
        pid_ns_chain_find(self.clone(), ancestor.id).is_some()
    }

    /// Gives `host_id` a number in this namespace and each one above it up to the
    /// root (whose number is the host id). clone3's set_tid: `want[i]` is the number
    /// asked for `i` levels above this one; levels past the list take the next free.
    pub fn register_host_id(self: &Arc<PidNs>, host_id: u32, want: &[u32]) -> Result<u32, i32> {
        if self.id == 0 {
            return Ok(host_id);
        }
        let mut chain: Vec<Arc<PidNs>> = Vec::new();
        let mut cur = self.clone();
        loop
            decreases cur.level,
        {
            if cur.id == 0 {
                break;
            }
            chain.push(cur.clone());
            match cur.parent.clone() {
                Some(p) if p.level < cur.level => cur = p,
                _ => break,
            }
        }
        let mut allocated: Vec<Arc<PidNs>> = Vec::new();
        let mut own_vpid = host_id;
        while chain.len() > 0
            decreases chain.len(),
        {
            let Some(ns) = chain.pop() else { break };
            let depth: usize = if self.level >= ns.level { (self.level - ns.level) as usize } else { usize::MAX };
            let res = {
                let mut g = ns.map.lock_irqsave_inv();
                let r = if depth < want.len() {
                    match g.borrow_mut().register_id_at(host_id, want[depth]) {
                        Ok(vp) => Ok((vp, true)),
                        Err(e) => Err(e),
                    }
                } else {
                    g.borrow_mut().register_id(host_id)
                };
                g.unlock();
                r
            };
            match res {
                Ok((vp, true)) => {
                    own_vpid = vp;
                    allocated.push(ns);
                }
                Ok((existing, false)) => {
                    own_vpid = existing;
                }
                Err(e) => {
                    while allocated.len() > 0
                        decreases allocated.len(),
                    {
                        if let Some(prev) = allocated.pop() {
                            let mut pg = prev.map.lock_irqsave_inv();
                            pg.borrow_mut().unregister_id(host_id);
                            pg.unlock();
                        }
                    }
                    return Err(e);
                }
            }
        }
        Ok(own_vpid)
    }

    pub fn unregister_host_id(self: &Arc<PidNs>, host_id: u32) {
        let mut cur = self.clone();
        loop
            decreases cur.level,
        {
            if cur.id == 0 {
                break;
            }
            {
                let mut g = cur.map.lock_irqsave_inv();
                g.borrow_mut().unregister_id(host_id);
                g.unlock();
            }
            match cur.parent.clone() {
                Some(p) if p.level < cur.level => cur = p,
                _ => break,
            }
        }
    }

    pub fn mark_init_dead(&self) -> Vec<u32> {
        if self.id == 0 {
            return Vec::new();
        }
        let mut g = self.map.lock_irqsave_inv();
        let res = g.borrow_mut().mark_dead_collect_others();
        g.unlock();
        res
    }

    pub fn is_ns_init(&self, host_id: u32) -> bool {
        self.id != 0 && self.vpid_of(host_id) == 1
    }

    pub fn vpid_of(&self, host_id: u32) -> u32 {
        if host_id == 0 || self.id == 0 {
            return host_id;
        }
        let g = self.map.lock_irqsave_inv();
        let res = g.borrow().vpid_of(host_id);
        g.unlock();
        res
    }

    pub fn host_of(&self, vpid: u32) -> Option<u32> {
        if vpid == 0 {
            return None;
        }
        if self.id == 0 {
            return Some(vpid);
        }
        let g = self.map.lock_irqsave_inv();
        let res = g.borrow().host_of(vpid);
        g.unlock();
        res
    }

    pub fn all_vpids(&self) -> Vec<(u32, u32)> {
        if self.id == 0 {
            return Vec::new();
        }
        let g = self.map.lock_irqsave_inv();
        let res = g.borrow().all_vpids();
        g.unlock();
        res
    }

    pub fn get_last_pid(&self) -> u32 {
        let g = self.map.lock_irqsave_inv();
        let res = g.borrow().get_last_pid();
        g.unlock();
        res
    }

    pub fn set_last_pid(&self, val: u32, max_pid: u32) -> Result<(), i32> {
        let mut g = self.map.lock_irqsave_inv();
        let res = g.borrow_mut().set_last_pid(val, max_pid);
        g.unlock();
        res
    }
}

// ---- Time namespaces --------------------------------------------------------

pub struct TimeNs {
    pub id: u32,
    pub inum: u64,
    pub owner: Arc<UserNs>,
    pub offsets: SpinLock<TimeOffsets>,
    pub vvar_page: Option<Shared<crate::usermm::Frame>>,
}

exec static TIMENS_CLASS: LockClass = LockClass::new("time_ns");

impl TimeNs {
    fn new_clone(old: &TimeNs, owner: Arc<UserNs>) -> Result<Arc<TimeNs>, i32> {
        let mut o = *old.offsets.lock_irqsave();
        o.frozen = false;
        let frame = Shared::new(crate::usermm::Frame::new_zeroed().ok_or(ENOMEM)?);
        let id = NS_SEQ.fetch_add(1);
        Ok(Arc::new(TimeNs {
            id,
            inum: inum("time", id),
            owner,
            offsets: SpinLock::new(&TIMENS_CLASS, o),
            vvar_page: Some(frame),
        }))
    }

    pub fn freeze_and_init_vvar(&self) {
        if self.id == 0 {
            return;
        }
        let mut o = self.offsets.lock_irqsave();
        if !o.frozen {
            o.frozen = true;
            if let Some(ref f) = self.vvar_page {
                crate::vdso::setup_timens_page(&**f, o.mono_sec, o.mono_nsec, o.boot_sec, o.boot_nsec);
            }
        }
    }
}

pub fn timens_offset_ns(clock: u32) -> i128 {
    let t = current().time;
    if t.id == 0 {
        return 0;
    }
    let o = *t.offsets.lock_irqsave();
    if 0 <= o.mono_nsec
        && o.mono_nsec < TIMENS_NSEC_PER_SEC
        && -TIMENS_MAX_ABS_SEC <= o.mono_sec
        && o.mono_sec <= TIMENS_MAX_ABS_SEC
        && 0 <= o.boot_nsec
        && o.boot_nsec < TIMENS_NSEC_PER_SEC
        && -TIMENS_MAX_ABS_SEC <= o.boot_sec
        && o.boot_sec <= TIMENS_MAX_ABS_SEC
    {
        timens_offsets_to_ns(o, clock)
    } else {
        match clock {
            1 | 4 | 6 => (o.mono_sec as i128) * 1_000_000_000 + (o.mono_nsec as i128),
            7 | 9 => (o.boot_sec as i128) * 1_000_000_000 + (o.boot_nsec as i128),
            _ => 0,
        }
    }
}

// ---- the proxy ----------------------------------------------------------------

pub struct NsProxy {
    pub user: Arc<UserNs>,
    pub uts: Arc<UtsNs>,
    pub ipc: Arc<crate::ipc::IpcNs>,
    pub net: Shared<crate::net::ns::NetNs>,
    pub mnt: Option<Arc<MntNs>>,
    pub pid: Arc<PidNs>,
    pub pid_for_children: Arc<PidNs>,
    pub time: Arc<TimeNs>,
    pub time_for_children: Arc<TimeNs>,
    pub cgroup: Arc<CgroupNs>,
}

impl Clone for NsProxy {
    fn clone(&self) -> Self {
        NsProxy {
            user: self.user.clone(),
            uts: self.uts.clone(),
            ipc: self.ipc.clone(),
            net: self.net.clone(),
            mnt: self.mnt.clone(),
            pid: self.pid.clone(),
            pid_for_children: self.pid_for_children.clone(),
            time: self.time.clone(),
            time_for_children: self.time_for_children.clone(),
            cgroup: self.cgroup.clone(),
        }
    }
}

pub enum PinnedNs {
    Mnt(Option<Arc<MntNs>>),
    Uts(Arc<UtsNs>),
    Ipc(Arc<crate::ipc::IpcNs>),
    Net(Shared<crate::net::ns::NetNs>),
    User(Arc<UserNs>),
    Cgroup(Arc<CgroupNs>),
    Pid(Arc<PidNs>),
    Time(Arc<TimeNs>),
}

impl Clone for PinnedNs {
    fn clone(&self) -> Self {
        match self {
            PinnedNs::Mnt(m) => PinnedNs::Mnt(m.clone()),
            PinnedNs::Uts(u) => PinnedNs::Uts(u.clone()),
            PinnedNs::Ipc(i) => PinnedNs::Ipc(i.clone()),
            PinnedNs::Net(n) => PinnedNs::Net(n.clone()),
            PinnedNs::User(u) => PinnedNs::User(u.clone()),
            PinnedNs::Cgroup(c) => PinnedNs::Cgroup(c.clone()),
            PinnedNs::Pid(p) => PinnedNs::Pid(p.clone()),
            PinnedNs::Time(t) => PinnedNs::Time(t.clone()),
        }
    }
}

exec static INIT_CLASS: LockClass = LockClass::new("init_nsproxy");
exec static INIT: SpinLock<Option<NsProxy>> = SpinLock::new(&INIT_CLASS, None);

impl NsProxy {
    /// The initial namespaces (init_nsproxy), made on first use.
    pub fn init() -> NsProxy {
        let mut g = INIT.lock_irqsave();
        if let Some(ref p) = *g {
            return p.clone();
        }
        let all = Some(init_root_id_map());
        let user = Arc::new(UserNs {
            id: 0,
            inum: inum("user", 0),
            level: 0,
            parent: None,
            owner: 0,
            group: 0,
            uid_map: SpinLock::new(&USERNS_CLASS, all.clone()),
            gid_map: SpinLock::new(&USERNS_CLASS, all),
            setgroups_allowed: AtomicBoolCell::new(true),
        });
        let uts = Arc::new(UtsNs {
            id: 0,
            inum: inum("uts", 0),
            owner: user.clone(),
            hostname: SpinLock::new(&UTS_CLASS, String::from("(none)")),
            domainname: SpinLock::new(&UTS_CLASS, String::from("(none)")),
        });
        let ipc = crate::ipc::init_ns(user.clone());
        let net = crate::net::ns::init_net(user.clone());
        let pid = Arc::new(PidNs {
            id: 0,
            inum: inum("pid", 0),
            level: 0,
            parent: None,
            owner: user.clone(),
            map: SpinLock::new_inv(&PIDNS_CLASS, PidMap::new()),
        });
        let time = Arc::new(TimeNs {
            id: 0,
            inum: inum("time", 0),
            owner: user.clone(),
            offsets: SpinLock::new(&TIMENS_CLASS, TimeOffsets {
                mono_sec: 0,
                mono_nsec: 0,
                boot_sec: 0,
                boot_nsec: 0,
                frozen: true,
            }),
            vvar_page: None,
        });
        let cgroup = Arc::new(CgroupNs {
            id: 0,
            inum: inum("cgroup", 0),
            owner: user.clone(),
            root_cg: 0,
        });
        let p = NsProxy {
            user,
            uts,
            ipc,
            net,
            mnt: None,
            pid: pid.clone(),
            pid_for_children: pid,
            time: time.clone(),
            time_for_children: time,
            cgroup,
        };
        *g = Some(p.clone());
        p
    }
}

pub fn current() -> NsProxy {
    match process::current_process() {
        Some(p) => {
            if p.ns_is_all_init.load_relaxed() {
                NsProxy::init()
            } else {
                p.ns.lock_irqsave().clone()
            }
        }
        None => NsProxy::init(),
    }
}

pub fn find_user_ns(id: u32) -> Option<Arc<UserNs>> {
    if id == 0 {
        return Some(NsProxy::init().user);
    }
    let procs = process::all_processes();
    let mut pi: usize = 0;
    while pi < procs.len()
        decreases procs.len() - pi,
    {
        let start = procs[pi].ns.lock_irqsave().user.clone();
        if let Some(u) = user_ns_chain_find(start, id) {
            return Some(u);
        }
        pi += 1;
    }
    None
}

pub fn find_pid_ns(id: u32) -> Option<Arc<PidNs>> {
    if id == 0 {
        return Some(NsProxy::init().pid);
    }
    let procs = process::all_processes();
    let mut pi: usize = 0;
    while pi < procs.len()
        decreases procs.len() - pi,
    {
        let (p1, p2) = {
            let g = procs[pi].ns.lock_irqsave();
            (g.pid.clone(), g.pid_for_children.clone())
        };
        if let Some(ns) = pid_ns_chain_find(p1, id) {
            return Some(ns);
        }
        if let Some(ns) = pid_ns_chain_find(p2, id) {
            return Some(ns);
        }
        pi += 1;
    }
    None
}

pub fn proc_ns_id(p: &process::Process, kind: &str) -> u32 {
    let n = p.ns.lock_irqsave();
    if vfs::vops::str_eq(kind, "net") {
        n.net.id
    } else if vfs::vops::str_eq(kind, "ipc") {
        n.ipc.id
    } else if vfs::vops::str_eq(kind, "user") {
        n.user.id
    } else if vfs::vops::str_eq(kind, "uts") {
        n.uts.id
    } else if vfs::vops::str_eq(kind, "pid") {
        n.pid.id
    } else if vfs::vops::str_eq(kind, "pid_for_children") {
        n.pid_for_children.id
    } else if vfs::vops::str_eq(kind, "time") {
        n.time.id
    } else if vfs::vops::str_eq(kind, "time_for_children") {
        n.time_for_children.id
    } else if vfs::vops::str_eq(kind, "mnt") {
        match &n.mnt {
            Some(m) => m.id,
            None => 0,
        }
    } else if vfs::vops::str_eq(kind, "cgroup") {
        n.cgroup.id
    } else {
        0
    }
}

pub fn owner_of_ns(kind: &str, id: u32) -> Option<Arc<UserNs>> {
    if id == 0 {
        return if vfs::vops::str_eq(kind, "user") {
            None
        } else {
            Some(NsProxy::init().user)
        };
    }
    if vfs::vops::str_eq(kind, "user") {
        let u = find_user_ns(id)?;
        return u.parent.clone();
    }
    if vfs::vops::str_eq(kind, "pid") || vfs::vops::str_eq(kind, "pid_for_children") {
        let p = find_pid_ns(id)?;
        return Some(p.owner.clone());
    }
    if vfs::vops::str_eq(kind, "time") || vfs::vops::str_eq(kind, "time_for_children") {
        let procs = process::all_processes();
        let mut i: usize = 0;
        while i < procs.len()
            decreases procs.len() - i,
        {
            let g = procs[i].ns.lock_irqsave();
            if g.time.id == id {
                return Some(g.time.owner.clone());
            } else if g.time_for_children.id == id {
                return Some(g.time_for_children.owner.clone());
            }
            i += 1;
        }
        return None;
    }
    if vfs::vops::str_eq(kind, "uts")
        || vfs::vops::str_eq(kind, "ipc")
        || vfs::vops::str_eq(kind, "net")
        || vfs::vops::str_eq(kind, "mnt")
        || vfs::vops::str_eq(kind, "cgroup")
    {
        let procs = process::all_processes();
        let mut i: usize = 0;
        while i < procs.len()
            decreases procs.len() - i,
        {
            let g = procs[i].ns.lock_irqsave();
            if vfs::vops::str_eq(kind, "uts") && g.uts.id == id {
                return Some(g.uts.owner.clone());
            }
            if vfs::vops::str_eq(kind, "ipc") && g.ipc.id == id {
                return Some(g.ipc.owner.clone());
            }
            if vfs::vops::str_eq(kind, "net") && g.net.id == id {
                return Some(g.net.owner.clone());
            }
            if vfs::vops::str_eq(kind, "mnt") {
                if let Some(ref m) = g.mnt {
                    if m.id == id {
                        return Some(m.owner.clone());
                    }
                }
            }
            if vfs::vops::str_eq(kind, "cgroup") && g.cgroup.id == id {
                return Some(g.cgroup.owner.clone());
            }
            i += 1;
        }
        return None;
    }
    Some(NsProxy::init().user)
}

pub fn vpid_for_current(host_id: u32) -> u32 {
    if host_id == 0 {
        return 0;
    }
    if NON_INIT_PID_NS.load_relaxed() == 0 {
        return host_id;
    }
    if let Some(p) = process::current_process() {
        if p.ns_is_init_pid.load_relaxed() {
            return host_id;
        }
        return p.ns.lock_irqsave().pid.vpid_of(host_id);
    }
    host_id
}

pub fn host_pid_for_current(vpid: u32) -> Option<u32> {
    if vpid == 0 {
        return None;
    }
    if NON_INIT_PID_NS.load_relaxed() == 0 {
        return Some(vpid);
    }
    current().pid.host_of(vpid)
}

/// cap_capable(): may the caller use `cap` over something `target` owns?
/// Its own namespace's effective set decides there; in a namespace below
/// it, created by its effective uid, it holds everything.
pub fn ns_capable(target: &Arc<UserNs>, cap: u32) -> bool {
    if cap >= 64 {
        return false;
    }
    if crate::landlock::landlock_may_capability(cap).is_err() {
        return false;
    }
    let c = perm::current();
    let mine = match crate::sched::current_override_userns() {
        Some(u) => u,
        None => current().user,
    };
    let has_cap = (c.cap_eff & (1u64 << (cap as u64))) != 0;
    let mut ns = target.clone();
    loop
        invariant
            cap < 64u32,
        decreases ns.level,
    {
        let parent = match &ns.parent {
            Some(p) => Some((p.id, p.level)),
            None => None,
        };
        match ns_cap_step(ns.id, ns.level, ns.owner, parent, mine.id, mine.level, c.euid, has_cap) {
            Some(r) => return r,
            None => {}
        }
        match ns.parent.clone() {
            Some(p) if p.level < ns.level => {
                ns = p;
            }
            _ => return false,
        }
    }
}

/// One level of cap_capable()'s walk up from the target's user namespace
/// `ns`: Some(answer) once decided, None to go on to its parent. In the
/// caller's own namespace its effective set decides; a namespace at or above
/// the caller's level that is not the caller's gives nothing; a child of the
/// caller's namespace created by the caller's euid gives everything.
pub fn ns_cap_step(
    ns_id: u32,
    ns_level: u32,
    ns_owner: u32,
    parent: Option<(u32, u32)>,
    mine_id: u32,
    mine_level: u32,
    euid: u32,
    has_cap: bool,
) -> (r: Option<bool>)
    ensures
        ns_id == mine_id ==> r == Some(has_cap),
        (ns_id != mine_id && ns_level <= mine_level) ==> r == Some(false),
        r == Some(true) ==> (ns_id == mine_id && has_cap) || (ns_id != mine_id && ns_level > mine_level
            && parent.is_some() && parent.unwrap().0 == mine_id && parent.unwrap().1 < ns_level && ns_owner == euid),
        r.is_none() ==> ns_id != mine_id && ns_level > mine_level && parent.is_some()
            && parent.unwrap().1 < ns_level && !(parent.unwrap().0 == mine_id && ns_owner == euid),
{
    if ns_id == mine_id {
        return Some(has_cap);
    }
    if ns_level <= mine_level {
        return Some(false);
    }
    match parent {
        Some((pid, plevel)) => {
            if plevel >= ns_level {
                Some(false)
            } else if pid == mine_id && ns_owner == euid {
                Some(true)
            } else {
                None
            }
        }
        None => Some(false),
    }
}

/// create_new_namespaces(): the proxy a clone or unshare with `flags` gets,
/// and the credentials that go with it.
pub fn copy(flags: u64, old: &NsProxy, cred: &Cred, chrooted: bool, is_unshare: bool) -> Result<(NsProxy, Cred), i32> {
    if (flags & ALL_NS) != 0 {
        crate::landlock::landlock_may_namespace(flags & ALL_NS)?;
    }
    let mut c = *cred;
    let mut n = old.clone();
    let need_admin_ns: u64 = CLONE_NEWNS | CLONE_NEWUTS | CLONE_NEWIPC | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWCGROUP | CLONE_NEWTIME;
    if (flags & need_admin_ns) != 0 && (flags & CLONE_NEWUSER) == 0 && !ns_capable(&old.user, perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    if (flags & ALL_NS & !BUILT) != 0 {
        return Err(EINVAL);
    }
    if !is_unshare {
        check_clone_userns_flags(flags)?;
    }
    if (flags & CLONE_NEWUSER) != 0 {
        let parent = &old.user;
        let level = can_nest_userns(parent.level)?;
        if chrooted {
            return Err(EPERM);
        }
        let uid_ok = parent.parent.is_none() || parent.from_host(c.euid, false) != OVERFLOW_ID;
        let gid_ok = parent.parent.is_none() || parent.from_host(c.egid, true) != OVERFLOW_ID;
        if !uid_ok || !gid_ok {
            return Err(EPERM);
        }
        let prev = COUNT.fetch_add(1);
        if try_admit_user_ns(prev, MAX_USER_NAMESPACES.load()).is_err() {
            let _ = COUNT.fetch_sub(1);
            return Err(ENOSPC);
        }
        let id = NS_SEQ.fetch_add(1);
        let ns = Arc::new(UserNs {
            id,
            inum: inum("user", id),
            level,
            parent: Some(parent.clone()),
            owner: c.euid,
            group: c.egid,
            uid_map: SpinLock::new(&USERNS_CLASS, None),
            gid_map: SpinLock::new(&USERNS_CLASS, None),
            setgroups_allowed: AtomicBoolCell::new(parent.setgroups_allowed.load()),
        });
        c.userns = ns.id;
        c.cap_inh = 0;
        c.cap_prm = perm::CAP_FULL;
        c.cap_eff = perm::CAP_FULL;
        c.cap_bnd = perm::CAP_FULL;
        n.user = ns;
    }
    if (flags & (CLONE_NEWNS | CLONE_NEWUTS | CLONE_NEWIPC | CLONE_NEWNET | CLONE_NEWPID | CLONE_NEWCGROUP | CLONE_NEWTIME)) == 0 {
        if !is_unshare {
            n.pid = old.pid_for_children.clone();
            n.pid_for_children = old.pid_for_children.clone();
            n.time = old.time_for_children.clone();
            n.time_for_children = old.time_for_children.clone();
        }
        return Ok((n, c));
    }
    // the other namespaces need CAP_SYS_ADMIN in the (new) user namespace
    let admin = if (flags & CLONE_NEWUSER) != 0 {
        true
    } else {
        ns_capable(&n.user, perm::CAP_SYS_ADMIN)
    };
    if !admin {
        return Err(EPERM);
    }
    if (flags & CLONE_NEWNS) != 0 {
        let _ = NON_INIT_MNT_NS.fetch_add(1);
        let (base_vfs, old_owner_id) = match &old.mnt {
            Some(m) => (m.vfs.clone(), m.owner.id),
            None => (crate::storage::init_ns(), 0u32),
        };
        let lock_flags = n.user.id != old_owner_id;
        let id = NS_SEQ.fetch_add(1);
        n.mnt = Some(Arc::new(MntNs {
            id,
            inum: inum("mnt", id),
            owner: n.user.clone(),
            vfs: Arc::new(base_vfs.clone_ns_with_lock(lock_flags)),
        }));
    }
    if (flags & CLONE_NEWUTS) != 0 {
        let h = old.uts.hostname.lock_irqsave().clone();
        let d = old.uts.domainname.lock_irqsave().clone();
        let id = NS_SEQ.fetch_add(1);
        n.uts = Arc::new(UtsNs {
            id,
            inum: inum("uts", id),
            owner: n.user.clone(),
            hostname: SpinLock::new(&UTS_CLASS, h),
            domainname: SpinLock::new(&UTS_CLASS, d),
        });
    }
    if (flags & CLONE_NEWIPC) != 0 {
        n.ipc = crate::ipc::new_ns(NS_SEQ.fetch_add(1), n.user.clone());
    }
    if (flags & CLONE_NEWNET) != 0 {
        n.net = crate::net::ns::NetNs::new(NS_SEQ.fetch_add(1), n.user.clone());
    }
    if (flags & CLONE_NEWPID) != 0 {
        let pns = PidNs::new_child(old.pid_for_children.clone(), n.user.clone())?;
        if is_unshare {
            n.pid = old.pid.clone();
            n.pid_for_children = pns;
        } else {
            n.pid = pns.clone();
            n.pid_for_children = pns;
        }
    } else if !is_unshare {
        n.pid = old.pid_for_children.clone();
        n.pid_for_children = old.pid_for_children.clone();
    }
    if (flags & CLONE_NEWTIME) != 0 {
        let tns = TimeNs::new_clone(&old.time_for_children, n.user.clone())?;
        if is_unshare {
            n.time = old.time.clone();
            n.time_for_children = tns;
        } else {
            n.time = tns.clone();
            n.time_for_children = tns;
        }
    } else if !is_unshare {
        n.time = old.time_for_children.clone();
        n.time_for_children = old.time_for_children.clone();
    }
    if (flags & CLONE_NEWCGROUP) != 0 {
        let cur_cg = match process::current_process() {
            Some(p) => match crate::cgroup::cgroup_of_ino(crate::cgroup::cgroup_id_of_pid(p.pid)) {
                Some(cg_id) => cg_id,
                None => 0,
            },
            None => 0,
        };
        let id = NS_SEQ.fetch_add(1);
        n.cgroup = Arc::new(CgroupNs {
            id,
            inum: inum("cgroup", id),
            owner: n.user.clone(),
            root_cg: cur_cg,
        });
    }
    Ok((n, c))
}

/// unshare(2) (ksys_unshare()).
pub fn sys_unshare(flags: u64) -> Result<i64, i32> {
    let clone_vm: u64 = 0x100;
    let clone_fs: u64 = 0x200;
    let clone_files: u64 = 0x400;
    let clone_sighand: u64 = 0x800;
    let clone_thread: u64 = 0x10000;
    let f = normalize_unshare_flags(flags)?;
    let p = process::current_process().ok_or(EINVAL)?;
    if (f & (clone_thread | clone_sighand | clone_vm)) != 0 && p.threads.lock_irqsave().len() > 1 {
        return Err(EINVAL);
    }
    if (f & (clone_sighand | clone_vm)) != 0 && Shared::strong_count(&p.sighand.lock_irqsave()) > 1 {
        return Err(EINVAL);
    }
    // the namespaces first: nothing is changed if they fail
    let vroot = crate::storage::ns().root(); // it sleeps: not under the fs lock
    let chrooted = p.fs.lock_irqsave().root != vroot;
    let old = p.ns.lock_irqsave().clone();
    let cred = crate::perm::current();
    let (n, c) = copy(f & ALL_NS, &old, &cred, chrooted, true)?;
    if (f & clone_files) != 0 {
        process::unshare_files(&p)?;
    }
    if (f & (clone_fs | CLONE_NEWNS)) != 0 {
        p.fs_id.store(process::alloc_kcmp_id());
        if let Some(th) = process::current_thread() {
            th.fs_unshared.store(true);
        }
    }
    if (f & CLONE_SYSVSEM) != 0 {
        p.sysvsem_id.store(process::alloc_kcmp_id());
    }
    let is_init_mnt = n.mnt.is_none();
    let is_init_pid = n.pid.id == 0;
    let is_all_init = is_init_mnt
        && n.uts.id == 0
        && n.ipc.id == 0
        && n.net.id == 0
        && is_init_pid
        && n.pid_for_children.id == 0
        && n.cgroup.id == 0
        && n.user.id == 0
        && n.time.id == 0
        && n.time_for_children.id == 0;
    *p.ns.lock_irqsave() = n;
    p.ns_is_init_mnt.store(is_init_mnt);
    p.ns_is_init_pid.store(is_init_pid);
    p.ns_is_all_init.store(is_all_init);
    {
        let me = process::current_thread();
        let ths = p.threads.lock_irqsave().clone();
        let mut g = p.cred.lock_irqsave();
        let _ = p.commit_cred_locked(&mut *g, &me, &ths, c, false);
    }
    Ok(0)
}

pub fn net_by_fd(fd: i32) -> Result<Shared<crate::net::ns::NetNs>, i32> {
    let f = crate::syscall::file(fd)?;
    let (_, loc) = f.loc().ok_or(EINVAL)?;
    let (kind, id) = crate::procfs::ns_inode_info(loc.ino).ok_or(EINVAL)?;
    if !vfs::vops::str_eq(kind, "net") {
        return Err(EINVAL);
    }
    crate::net::iface::net_by_id(id).ok_or(EINVAL)
}

pub fn net_by_pid(pid: u32) -> Result<Shared<crate::net::ns::NetNs>, i32> {
    let cur = process::current_process().ok_or(ESRCH)?;
    let pid_ns = cur.ns.lock_irqsave().pid.clone();
    let host = pid_ns.host_of(pid).ok_or(ESRCH)?;
    let p = process::find_process(host).ok_or(ESRCH)?;
    let net = p.ns.lock_irqsave().net.clone();
    Ok(net)
}

fn check_setns_other(old_user: &Arc<UserNs>, owner: &Arc<UserNs>, joining_user: bool) -> Result<(), i32> {
    if (!joining_user && !ns_capable(old_user, perm::CAP_SYS_ADMIN))
        || !ns_capable(owner, perm::CAP_SYS_ADMIN)
    {
        Err(EPERM)
    } else {
        Ok(())
    }
}

pub fn sys_setns(fd: i32, nstype: u64) -> (res: Result<i64, i32>)
    ensures
        (nstype & !ALL_NS) != 0u64 ==> res == Err::<i64, i32>(EINVAL),
{
    if (nstype & !ALL_NS) != 0 {
        return Err(EINVAL);
    }
    let f = crate::syscall::file(fd)?;
    if let process::Kind::Anon(ref a) = f.kind {
        if let Some(pf) = a.as_pidfd() {
            if nstype == 0 || (nstype & !BUILT) != 0 {
                return Err(EINVAL);
            }
            crate::landlock::landlock_may_namespace(nstype)?;
            let tp = process::find_process(pf.pid).ok_or(ESRCH)?;
            if tp.pidfd_id != pf.pidfd_id || tp.zombie.load() {
                return Err(ESRCH);
            }
            let me = process::current_process().ok_or(EINVAL)?;
            let old = me.ns.lock_irqsave().clone();
            let tgt = tp.ns.lock_irqsave().clone();
            let multi = me.threads.lock_irqsave().len() > 1;
            let fs_shared = multi && match process::current_thread() {
                Some(th) => !th.fs_unshared.load(),
                None => true,
            };
            if ((nstype & CLONE_NEWUSER) != 0 && multi) || ((nstype & CLONE_NEWNS) != 0 && fs_shared) {
                return Err(EINVAL);
            }
            if (nstype & CLONE_NEWTIME) != 0 && multi {
                return Err(EUSERS);
            }
            let joining_user = (nstype & CLONE_NEWUSER) != 0;
            if joining_user && !ns_capable(&tgt.user, perm::CAP_SYS_ADMIN) {
                return Err(EPERM);
            }
            if (nstype & CLONE_NEWNS) != 0 {
                let owner = match &tgt.mnt {
                    Some(m) => m.owner.clone(),
                    None => NsProxy::init().user,
                };
                check_setns_other(&old.user, &owner, joining_user)?;
            }
            if (nstype & CLONE_NEWUTS) != 0 {
                check_setns_other(&old.user, &tgt.uts.owner, joining_user)?;
            }
            if (nstype & CLONE_NEWIPC) != 0 {
                check_setns_other(&old.user, &tgt.ipc.owner, joining_user)?;
            }
            if (nstype & CLONE_NEWNET) != 0 {
                check_setns_other(&old.user, &tgt.net.owner, joining_user)?;
            }
            if (nstype & CLONE_NEWCGROUP) != 0 {
                check_setns_other(&old.user, &tgt.cgroup.owner, joining_user)?;
            }
            if (nstype & CLONE_NEWPID) != 0 {
                check_setns_other(&old.user, &tgt.pid.owner, joining_user)?;
                if !tgt.pid.descends_from(&old.pid) {
                    return Err(EINVAL);
                }
            }
            if (nstype & CLONE_NEWTIME) != 0 {
                check_setns_other(&old.user, &tgt.time.owner, joining_user)?;
                tgt.time.freeze_and_init_vvar();
            }
            {
                let mut g = me.ns.lock_irqsave();
                if joining_user {
                    g.user = tgt.user.clone();
                }
                if (nstype & CLONE_NEWNS) != 0 {
                    me.ns_is_init_mnt.store(tgt.mnt.is_none());
                    g.mnt = tgt.mnt.clone();
                }
                if (nstype & CLONE_NEWUTS) != 0 {
                    g.uts = tgt.uts.clone();
                }
                if (nstype & CLONE_NEWIPC) != 0 {
                    g.ipc = tgt.ipc.clone();
                }
                if (nstype & CLONE_NEWNET) != 0 {
                    g.net = tgt.net.clone();
                }
                if (nstype & CLONE_NEWCGROUP) != 0 {
                    g.cgroup = tgt.cgroup.clone();
                }
                if (nstype & CLONE_NEWPID) != 0 {
                    g.pid_for_children = tgt.pid.clone();
                }
                if (nstype & CLONE_NEWTIME) != 0 {
                    g.time = tgt.time.clone();
                    g.time_for_children = tgt.time.clone();
                }
                let all_init = g.mnt.is_none()
                    && g.uts.id == 0
                    && g.ipc.id == 0
                    && g.net.id == 0
                    && g.pid.id == 0
                    && g.pid_for_children.id == 0
                    && g.cgroup.id == 0
                    && g.user.id == 0
                    && g.time.id == 0
                    && g.time_for_children.id == 0;
                me.ns_is_all_init.store(all_init);
            }
            if joining_user {
                let mut c = perm::current();
                c.userns = tgt.user.id;
                c.cap_inh = 0;
                c.cap_prm = perm::CAP_FULL;
                c.cap_eff = perm::CAP_FULL;
                c.cap_bnd = perm::CAP_FULL;
                let me_t = process::current_thread();
                let ths = me.threads.lock_irqsave().clone();
                let mut g = me.cred.lock_irqsave();
                let _ = me.commit_cred_locked(&mut *g, &me_t, &ths, c, false);
            }
            if (nstype & CLONE_NEWTIME) != 0 {
                let mm = me.mm.lock_irqsave().clone();
                mm.lock().set_timens_vvar(tgt.time.vvar_page.clone());
            }
            return Ok(0);
        }
    }
    let (_, loc) = f.loc().ok_or(EINVAL)?;
    let (kind, id) = crate::procfs::ns_inode_info(loc.ino).ok_or(EINVAL)?;
    let flag = if vfs::vops::str_eq(kind, "mnt") {
        CLONE_NEWNS
    } else if vfs::vops::str_eq(kind, "uts") {
        CLONE_NEWUTS
    } else if vfs::vops::str_eq(kind, "ipc") {
        CLONE_NEWIPC
    } else if vfs::vops::str_eq(kind, "net") {
        CLONE_NEWNET
    } else if vfs::vops::str_eq(kind, "user") {
        CLONE_NEWUSER
    } else if vfs::vops::str_eq(kind, "cgroup") {
        CLONE_NEWCGROUP
    } else if vfs::vops::str_eq(kind, "pid") || vfs::vops::str_eq(kind, "pid_for_children") {
        CLONE_NEWPID
    } else if vfs::vops::str_eq(kind, "time") || vfs::vops::str_eq(kind, "time_for_children") {
        CLONE_NEWTIME
    } else {
        return Err(EINVAL);
    };
    if nstype != 0 && nstype != flag {
        return Err(EINVAL);
    }
    crate::landlock::landlock_may_namespace(flag)?;
    let me = process::current_process().ok_or(EINVAL)?;
    let old = me.ns.lock_irqsave().clone();
    let procs = process::all_processes();
    if vfs::vops::str_eq(kind, "mnt") {
        let target = if let Some(PinnedNs::Mnt(ref m)) = f.pinned_ns {
            m.clone()
        } else if id == 0 {
            None
        } else {
            let mut found: Option<Arc<MntNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                if let Some(m) = procs[pi].ns.lock_irqsave().mnt.clone() {
                    if m.id == id {
                        found = Some(m);
                        break;
                    }
                }
                pi += 1;
            }
            Some(found.ok_or(EINVAL)?)
        };
        let owner = match &target {
            Some(m) => m.owner.clone(),
            None => NsProxy::init().user,
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        let fs_shared = me.threads.lock_irqsave().len() > 1 && match process::current_thread() {
            Some(th) => !th.fs_unshared.load(),
            None => true,
        };
        if fs_shared {
            return Err(EINVAL);
        }
        me.ns_is_init_mnt.store(target.is_none());
        me.ns.lock_irqsave().mnt = target;
    } else if vfs::vops::str_eq(kind, "uts") {
        let target = if let Some(PinnedNs::Uts(ref u)) = f.pinned_ns {
            u.clone()
        } else if id == 0 {
            NsProxy::init().uts
        } else {
            let mut found: Option<Arc<UtsNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let u = procs[pi].ns.lock_irqsave().uts.clone();
                if u.id == id {
                    found = Some(u);
                    break;
                }
                pi += 1;
            }
            found.ok_or(EINVAL)?
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&target.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        me.ns.lock_irqsave().uts = target;
    } else if vfs::vops::str_eq(kind, "ipc") {
        let target = if let Some(PinnedNs::Ipc(ref ic)) = f.pinned_ns {
            ic.clone()
        } else if id == 0 {
            NsProxy::init().ipc
        } else {
            let mut found: Option<Arc<crate::ipc::IpcNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let ic = procs[pi].ns.lock_irqsave().ipc.clone();
                if ic.id == id {
                    found = Some(ic);
                    break;
                }
                pi += 1;
            }
            found.ok_or(EINVAL)?
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&target.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        me.ns.lock_irqsave().ipc = target;
    } else if vfs::vops::str_eq(kind, "net") {
        let target = if let Some(PinnedNs::Net(ref n)) = f.pinned_ns {
            n.clone()
        } else {
            crate::net::iface::net_by_id(id).ok_or(EINVAL)?
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&target.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        me.ns.lock_irqsave().net = target;
    } else if vfs::vops::str_eq(kind, "cgroup") {
        let target = if let Some(PinnedNs::Cgroup(ref cg)) = f.pinned_ns {
            cg.clone()
        } else if id == 0 {
            NsProxy::init().cgroup
        } else {
            let mut found: Option<Arc<CgroupNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let cg = procs[pi].ns.lock_irqsave().cgroup.clone();
                if cg.id == id {
                    found = Some(cg);
                    break;
                }
                pi += 1;
            }
            found.ok_or(EINVAL)?
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&target.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        me.ns.lock_irqsave().cgroup = target;
    } else if vfs::vops::str_eq(kind, "user") {
        let fs_shared = me.threads.lock_irqsave().len() > 1 && match process::current_thread() {
            Some(th) => !th.fs_unshared.load(),
            None => true,
        };
        if fs_shared {
            return Err(EINVAL);
        }
        let target = if let Some(PinnedNs::User(ref u)) = f.pinned_ns {
            u.clone()
        } else if id == 0 {
            NsProxy::init().user
        } else {
            let mut found: Option<Arc<UserNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let u = procs[pi].ns.lock_irqsave().user.clone();
                if u.id == id {
                    found = Some(u);
                    break;
                }
                pi += 1;
            }
            found.ok_or(EINVAL)?
        };
        if !ns_capable(&target, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        me.ns.lock_irqsave().user = target.clone();
        let mut c = perm::current();
        c.userns = target.id;
        c.cap_inh = 0;
        c.cap_prm = perm::CAP_FULL;
        c.cap_eff = perm::CAP_FULL;
        c.cap_bnd = perm::CAP_FULL;
        let me_t = process::current_thread();
        let ths = me.threads.lock_irqsave().clone();
        let mut g = me.cred.lock_irqsave();
        let _ = me.commit_cred_locked(&mut *g, &me_t, &ths, c, false);
    } else if vfs::vops::str_eq(kind, "pid") || vfs::vops::str_eq(kind, "pid_for_children") {
        let target = if let Some(PinnedNs::Pid(ref p)) = f.pinned_ns {
            p.clone()
        } else if id == 0 {
            NsProxy::init().pid
        } else {
            let mut found: Option<Arc<PidNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let ns = procs[pi].ns.lock_irqsave().clone();
                if ns.pid.id == id {
                    found = Some(ns.pid);
                    break;
                } else if ns.pid_for_children.id == id {
                    found = Some(ns.pid_for_children);
                    break;
                }
                pi += 1;
            }
            found.ok_or(EINVAL)?
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&target.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        if !target.descends_from(&old.pid) {
            return Err(EINVAL);
        }
        me.ns.lock_irqsave().pid_for_children = target;
    } else if vfs::vops::str_eq(kind, "time") || vfs::vops::str_eq(kind, "time_for_children") {
        if me.threads.lock_irqsave().len() > 1 {
            return Err(EUSERS);
        }
        let target = if let Some(PinnedNs::Time(ref t)) = f.pinned_ns {
            t.clone()
        } else if id == 0 {
            NsProxy::init().time
        } else {
            let mut found: Option<Arc<TimeNs>> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let ns = procs[pi].ns.lock_irqsave().clone();
                if ns.time.id == id {
                    found = Some(ns.time);
                    break;
                } else if ns.time_for_children.id == id {
                    found = Some(ns.time_for_children);
                    break;
                }
                pi += 1;
            }
            found.ok_or(EINVAL)?
        };
        if !ns_capable(&old.user, perm::CAP_SYS_ADMIN) || !ns_capable(&target.owner, perm::CAP_SYS_ADMIN) {
            return Err(EPERM);
        }
        target.freeze_and_init_vvar();
        {
            let mut g = me.ns.lock_irqsave();
            g.time = target.clone();
            g.time_for_children = target.clone();
        }
        let mm = me.mm.lock_irqsave().clone();
        mm.lock().set_timens_vvar(target.vvar_page.clone());
    } else {
        return Err(EINVAL);
    }
    {
        let g = me.ns.lock_irqsave();
        let all_init = g.mnt.is_none()
            && g.uts.id == 0
            && g.ipc.id == 0
            && g.net.id == 0
            && g.pid.id == 0
            && g.pid_for_children.id == 0
            && g.cgroup.id == 0
            && g.user.id == 0
            && g.time.id == 0
            && g.time_for_children.id == 0;
        me.ns_is_all_init.store(all_init);
    }
    Ok(0)
}

fn push_dec_i64_width(out: &mut String, v: i64, width: usize) {
    let mut tmp = String::new();
    vfs::vops::push_dec_i64(&mut tmp, v);
    let len = tmp.as_str().len();
    let mut p = len;
    while p < width
        decreases width - p,
    {
        out.push(' ');
        p += 1;
    }
    out.push_str(tmp.as_str());
}

fn push_dec_u64_width(out: &mut String, v: u64, width: usize) {
    let mut tmp = String::new();
    vfs::vops::push_dec_u64(&mut tmp, v);
    let len = tmp.as_str().len();
    let mut p = len;
    while p < width
        decreases width - p,
    {
        out.push(' ');
        p += 1;
    }
    out.push_str(tmp.as_str());
}

spec fn spec_is_ws_byte(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

fn is_ws_byte(c: u8) -> (ok: bool)
    ensures
        ok == spec_is_ws_byte(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

fn split_line_ranges(b: &[u8]) -> (res: Vec<(usize, usize)>)
    ensures
        forall|k: int| 0 <= k < res@.len() ==> (#[trigger] res@[k]).0 <= res@[k].1 && res@[k].1 <= b@.len(),
{
    let mut lines: Vec<(usize, usize)> = Vec::new();
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= start <= i <= b@.len(),
            forall|k: int| 0 <= k < lines@.len() ==> (#[trigger] lines@[k]).0 <= lines@[k].1 && lines@[k].1 <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == b'\n' {
            let mut end = i;
            if end > start && b[end - 1] == b'\r' {
                end -= 1;
            }
            lines.push((start, end));
            start = i + 1;
        }
        i += 1;
    }
    if start < b.len() {
        let mut end = b.len();
        if end > start && b[end - 1] == b'\r' {
            end -= 1;
        }
        lines.push((start, end));
    }
    lines
}

fn split_ws_ranges(b: &[u8]) -> (res: Vec<(usize, usize)>)
    ensures
        forall|k: int| 0 <= k < res@.len() ==> (#[trigger] res@[k]).0 <= res@[k].1 && res@[k].1 <= b@.len(),
{
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            0 <= i <= n,
            n == b@.len(),
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).0 <= out@[k].1 && out@[k].1 <= b@.len(),
        decreases n - i,
    {
        let ghost i0 = i;
        while i < n && is_ws_byte(b[i])
            invariant
                i0 <= i <= n,
                n == b@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            break;
        }
        let s = i;
        while i < n && !is_ws_byte(b[i])
            invariant
                i0 <= s <= i <= n,
                n == b@.len(),
                i == s ==> (s < n && !spec_is_ws_byte(b[s as int])),
            decreases n - i,
        {
            i += 1;
        }
        out.push((s, i));
    }
    out
}

pub fn show_timens_offsets(p: &process::Process) -> String {
    let tns = p.ns.lock_irqsave().time_for_children.clone();
    let o = *tns.offsets.lock_irqsave();
    let mut out = String::from("monotonic ");
    push_dec_i64_width(&mut out, o.mono_sec, 10);
    out.push(' ');
    push_dec_i64_width(&mut out, o.mono_nsec, 9);
    out.push_str("\nboottime  ");
    push_dec_i64_width(&mut out, o.boot_sec, 10);
    out.push(' ');
    push_dec_i64_width(&mut out, o.boot_nsec, 9);
    out.push('\n');
    out
}

pub fn write_timens_offsets(p: &process::Process, data: &[u8]) -> Result<usize, i32> {
    let tns = p.ns.lock_irqsave().time_for_children.clone();
    if !ns_capable(&tns.owner, perm::CAP_SYS_TIME) {
        return Err(EPERM);
    }
    if !vfs::vops::is_valid_utf8(data) {
        return Err(EINVAL);
    }
    let lines = split_line_ranges(data);
    let mut updates: Vec<(u32, i64, i64)> = Vec::new();
    let mut li: usize = 0;
    while li < lines.len()
        invariant
            0 <= li <= lines@.len(),
            forall|k: int| 0 <= k < lines@.len() ==> (#[trigger] lines@[k]).0 <= lines@[k].1 && lines@[k].1 <= data@.len(),
        decreases lines@.len() - li,
    {
        proof {
            assert(lines@[li as int].0 <= lines@[li as int].1 && lines@[li as int].1 <= data@.len());
        }
        let (ls, le) = lines[li];
        let line = vfs::vops::bytes_trim(&data[ls..le]);
        li += 1;
        if line.is_empty() {
            continue;
        }
        let w = split_ws_ranges(line);
        if w.len() != 3 {
            return Err(EINVAL);
        }
        proof {
            assert(w@[0].0 <= w@[0].1 && w@[0].1 <= line@.len());
            assert(w@[1].0 <= w@[1].1 && w@[1].1 <= line@.len());
            assert(w@[2].0 <= w@[2].1 && w@[2].1 <= line@.len());
        }
        let w0 = &line[w[0].0..w[0].1];
        let w1 = &line[w[1].0..w[1].1];
        let w2 = &line[w[2].0..w[2].1];
        let clk = if vfs::vops::bytes_eq(w0, b"monotonic") || vfs::vops::bytes_eq(w0, b"1") {
            1u32
        } else if vfs::vops::bytes_eq(w0, b"boottime") || vfs::vops::bytes_eq(w0, b"7") {
            7u32
        } else {
            return Err(EINVAL);
        };
        let sec = vfs::vops::parse_i64_dec(w1).ok_or(EINVAL)?;
        let nsec = vfs::vops::parse_i64_dec(w2).ok_or(EINVAL)?;
        validate_timens_offset(sec, nsec)?;
        updates.push((clk, sec, nsec));
    }
    if updates.is_empty() {
        return Err(EINVAL);
    }
    let mut o = tns.offsets.lock_irqsave();
    if o.frozen {
        return Err(EACCES);
    }
    let mut ui: usize = 0;
    while ui < updates.len()
        decreases updates.len() - ui,
    {
        let (clk, sec, nsec) = updates[ui];
        match clk {
            1 => {
                o.mono_sec = sec;
                o.mono_nsec = nsec;
            }
            7 => {
                o.boot_sec = sec;
                o.boot_nsec = nsec;
            }
            _ => {}
        }
        ui += 1;
    }
    Ok(data.len())
}

// ---- ids as a process sees them ------------------------------------------------

/// A host id, as the calling process's user namespace sees it.
pub fn uid_to_ns(id: u32) -> u32 {
    if process::current_process().is_some() {
        if crate::sched::current_cred_userns_fast() == 0 {
            return id;
        }
    }
    let u = current().user;
    if u.id == 0 { id } else { u.from_host(id, false) }
}
pub fn gid_to_ns(id: u32) -> u32 {
    if process::current_process().is_some() {
        if crate::sched::current_cred_userns_fast() == 0 {
            return id;
        }
    }
    let u = current().user;
    if u.id == 0 { id } else { u.from_host(id, true) }
}
pub fn gid_from_ns(id: u32) -> Option<u32> {
    if process::current_process().is_some() {
        if crate::sched::current_cred_userns_fast() == 0 {
            return Some(id);
        }
    }
    let u = current().user;
    if u.id == 0 { Some(id) } else { u.to_host(id, true) }
}

// ---- /proc/<pid>/uid_map, gid_map, setgroups --------------------------------

pub fn show_map(ns: &UserNs, gid: bool) -> String {
    let caller = current().user;
    let same = caller.id == ns.id;
    let extents = {
        let m = if gid { ns.gid_map.lock_irqsave() } else { ns.uid_map.lock_irqsave() };
        match m.as_ref() {
            Some(v) => v.clone(),
            None => Vec::new(),
        }
    };
    let mut s = String::new();
    let mut ei: usize = 0;
    while ei < extents.len()
        decreases extents.len() - ei,
    {
        let e = extents[ei];
        let lower = if same {
            e.lower
        } else {
            let host = match &ns.parent {
                Some(p) => p.to_host(e.lower, gid),
                None => Some(e.lower),
            };
            match host {
                Some(h) => if caller.id == 0 { h } else { caller.from_host(h, gid) },
                None => OVERFLOW_ID,
            }
        };
        push_dec_u64_width(&mut s, e.first as u64, 10);
        s.push(' ');
        push_dec_u64_width(&mut s, lower as u64, 10);
        s.push(' ');
        push_dec_u64_width(&mut s, e.count as u64, 10);
        s.push('\n');
        ei += 1;
    }
    s
}

/// map_write() behind proc_uid_map_write(): written once, by a process of
/// the namespace or of its parent, holding CAP_SYS_ADMIN over it; the
/// lower ids must all be mapped in the parent; and new_idmap_permitted():
/// the writer's own id alone (a gid only once setgroups is denied), or
/// CAP_SETUID / CAP_SETGID over the parent.
pub fn write_map(ns: &Arc<UserNs>, gid: bool, data: &[u8]) -> Result<usize, i32> {
    let parent = ns.parent.clone().ok_or(EPERM)?;
    let me = current().user;
    if me.id != ns.id && me.id != parent.id {
        return Err(EPERM);
    }
    let mapped = if gid { ns.gid_map.lock_irqsave().is_some() } else { ns.uid_map.lock_irqsave().is_some() };
    if mapped {
        return Err(EPERM);
    }
    if !ns_capable(ns, perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    if !vfs::vops::is_valid_utf8(data) {
        return Err(EINVAL);
    }
    let lines = split_line_ranges(data);
    let mut v: Vec<Extent> = Vec::new();
    let mut li: usize = 0;
    while li < lines.len()
        invariant
            0 <= li <= lines@.len(),
            spec_valid_id_map(v@),
            forall|k: int| 0 <= k < lines@.len() ==> (#[trigger] lines@[k]).0 <= lines@[k].1 && lines@[k].1 <= data@.len(),
        decreases lines@.len() - li,
    {
        proof {
            assert(lines@[li as int].0 <= lines@[li as int].1 && lines@[li as int].1 <= data@.len());
        }
        let (ls, le) = lines[li];
        let line = vfs::vops::bytes_trim(&data[ls..le]);
        li += 1;
        if line.is_empty() {
            continue;
        }
        let w = split_ws_ranges(line);
        if w.len() != 3 {
            return Err(EINVAL);
        }
        proof {
            assert(w@[0].0 <= w@[0].1 && w@[0].1 <= line@.len());
            assert(w@[1].0 <= w@[1].1 && w@[1].1 <= line@.len());
            assert(w@[2].0 <= w@[2].1 && w@[2].1 <= line@.len());
        }
        let n0 = vfs::vops::parse_u64_dec(&line[w[0].0..w[0].1]).ok_or(EINVAL)?;
        let n1 = vfs::vops::parse_u64_dec(&line[w[1].0..w[1].1]).ok_or(EINVAL)?;
        let n2 = vfs::vops::parse_u64_dec(&line[w[2].0..w[2].1]).ok_or(EINVAL)?;
        if n0 > (u32::MAX as u64) || n1 > (u32::MAX as u64) || n2 > (u32::MAX as u64) {
            return Err(EINVAL);
        }
        let e = validate_extent(n0 as u32, n1 as u32, n2 as u32)?;
        push_id_map_extent(&mut v, e)?;
    }
    if v.is_empty() {
        return Err(EINVAL);
    }
    // map_id_range_down() in the parent: every lower id must be mapped there
    let mut vi: usize = 0;
    while vi < v.len()
        invariant
            0 <= vi <= v@.len(),
            spec_valid_id_map(v@),
        decreases v@.len() - vi,
    {
        proof {
            assert(spec_valid_extent(v@[vi as int]));
        }
        let e = v[vi];
        if parent.to_host(e.lower, gid).is_none() || parent.to_host(e.lower + (e.count - 1), gid).is_none() {
            return Err(EPERM);
        }
        vi += 1;
    }
    let c = perm::current();
    let id_matches = match parent.to_host(v[0].lower, gid) {
        Some(h) if gid => h == c.egid,
        Some(h) => h == c.euid,
        None => false,
    };
    let has_parent_cap = ns_capable(&parent, if gid { perm::CAP_SETGID } else { perm::CAP_SETUID });
    if !can_write_unpriv_id_map(
        gid,
        ns.setgroups_allowed.load(),
        v.len(),
        v[0].count,
        ns.owner == c.euid,
        id_matches,
        has_parent_cap,
    ) {
        return Err(EPERM);
    }
    let mut m = if gid { ns.gid_map.lock_irqsave() } else { ns.uid_map.lock_irqsave() };
    if m.is_some() {
        return Err(EPERM);
    }
    *m = Some(v);
    Ok(data.len())
}

/// proc_setgroups_write(): "deny" or "allow", only before the gid map.
pub fn write_setgroups(ns: &Arc<UserNs>, data: &[u8]) -> Result<usize, i32> {
    if !vfs::vops::is_valid_utf8(data) {
        return Err(EINVAL);
    }
    let s = vfs::vops::bytes_trim(data);
    let allow = if vfs::vops::bytes_eq(s, b"allow") {
        true
    } else if vfs::vops::bytes_eq(s, b"deny") {
        false
    } else {
        return Err(EINVAL);
    };
    if ns.gid_map.lock_irqsave().is_some() {
        return Err(EPERM);
    }
    let parent_disallows = match &ns.parent {
        Some(p) => !p.setgroups_allowed.load(),
        None => false,
    };
    if allow && parent_disallows {
        return Err(EPERM);
    }
    if allow && !ns.setgroups_allowed.load() {
        return Err(EPERM);
    }
    ns.setgroups_allowed.store(allow);
    Ok(data.len())
}

} // verus!
