// SPDX-License-Identifier: Apache-2.0
//! Processes and threads: what a task is when it has a user half. Compare
//! kernel/fork.c (copy_process), fs/exec.c, kernel/exit.c (do_exit,
//! wait_consider_task), fs/file.c (the fd table) and fs/pipe.c.
extern crate alloc;
use crate::sched::{self, Task, WaitQueue};
use crate::usermm::{Mm, MmRef};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{
    AtomicBoolCell, AtomicI32Cell, AtomicU16Cell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell,
};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops;
use vfs::{Loc, Vfs};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_proc::process::*;

verus! {




exec static KCMP_SEQ: sync::hooks::AtomicU64Cell = sync::hooks::AtomicU64Cell::new(1);

pub fn alloc_kcmp_id() -> u64 {
    KCMP_SEQ.fetch_add(1)
}

pub fn empty_sighand() -> [uapi::Sigaction; 65] {
    [uapi::Sigaction { sa_handler: 0, sa_flags: 0, sa_restorer: 0, sa_mask: uapi::SigsetT { sig: [0] } }; 65]
}

pub enum Kind {
    Inode { ns: Arc<Vfs>, loc: Loc, fs: vfs::FsHandle },
    Chr { dev: vfs::CharDeviceHandle, ns: Arc<Vfs>, loc: Loc },
    PipeRead(Arc<Pipe>),
    PipeWrite(Arc<Pipe>),
    /// A FIFO opened O_RDWR: both ends in one file.
    PipeRW(Arc<Pipe>),
    Socket(crate::net::SockFile),
    Anon(crate::anon::AnonHandle),
}

/// An open file description (`struct file`).
pub struct File {
    pub file_id: u64,
    pub kind: Kind,
    pub off: AtomicU64Cell,
    pub pos_lock: Mutex<()>,
    pub flags: AtomicU32Cell,
    /// A directory stream's position is an entry index; this caches the
    /// listing between getdents64 calls.
    pub dir: SpinLock<Option<Vec<vfs::DirEntry>>>,
    pub poll_gen: AtomicU64Cell,
    pub path: Option<String>,
    pub created: bool,
    pub owner_type: AtomicU32Cell,
    pub owner_pid: AtomicI32Cell,
    pub owner_uid: AtomicU32Cell,
    pub owner_euid: AtomicU32Cell,
    pub owner_userns: AtomicU32Cell,
    pub owner_cred_set: AtomicBoolCell,
    /// f_cred: the opener's credential generation (0: none) and user
    /// namespace, for linkat(AT_EMPTY_PATH).
    pub opener_cred_gen: u64,
    pub opener_userns: u32,
    pub f_sig: AtomicU32Cell,
    /// fasync's fa_fd: the fd F_SETFL used to turn O_ASYNC on, reported as si_fd.
    pub async_fd: AtomicI32Cell,
    pub ll_trunc_denied: AtomicBoolCell,
    pub ll_ioctl_dev_denied: AtomicBoolCell,
    pub tmpfile_excl: AtomicBoolCell,
    pub no_fanotify: AtomicBoolCell,
    pub parent_inotify: SpinLock<Option<((usize, u64), String, bool)>>,
    pub pinned_ns: Option<crate::nsproxy::PinnedNs>,
    pub psi: Option<Shared<crate::psi::PsiTriggerState>>,
    pub chr_hub: Option<Shared<crate::anon::PollHub>>,
    pub has_file_lock: AtomicBoolCell,
    pub has_dir_cache: AtomicBoolCell,
    pub atime_skip_sec: AtomicU64Cell,
    pub inotify_clean_gen: AtomicU64Cell,
}

/// The id the next open file gets: every file open now has a lower one.
pub exec static NEXT_FILE_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static FILE_POS_LOCK_CLASS: LockClass = LockClass::new("file_pos_lock");
exec static DIR_CLASS: LockClass = LockClass::new("file_dir");
exec static FILE_INO_CLASS: LockClass = LockClass::new("file_parent_ino");

fn find_proc_pinned_ns(ns_kind: &str, ns_id: u32) -> Option<crate::nsproxy::PinnedNs> {
    let procs = all_processes();
    let mut i: usize = 0;
    while i < procs.len()
        decreases procs@.len() - i,
    {
        let x = &procs[i];
        if vops::str_eq(ns_kind, "mnt") {
            let m_opt = x.ns.lock_irqsave().mnt.clone();
            if let Some(m) = m_opt {
                if m.id == ns_id {
                    return Some(crate::nsproxy::PinnedNs::Mnt(Some(m)));
                }
            }
        } else if vops::str_eq(ns_kind, "uts") {
            let u = x.ns.lock_irqsave().uts.clone();
            if u.id == ns_id {
                return Some(crate::nsproxy::PinnedNs::Uts(u));
            }
        } else if vops::str_eq(ns_kind, "ipc") {
            let ic = x.ns.lock_irqsave().ipc.clone();
            if ic.id == ns_id {
                return Some(crate::nsproxy::PinnedNs::Ipc(ic));
            }
        } else if vops::str_eq(ns_kind, "cgroup") {
            let cg = x.ns.lock_irqsave().cgroup.clone();
            if cg.id == ns_id {
                return Some(crate::nsproxy::PinnedNs::Cgroup(cg));
            }
        } else if vops::str_eq(ns_kind, "time") || vops::str_eq(ns_kind, "time_for_children") {
            let g = x.ns.lock_irqsave().clone();
            if g.time.id == ns_id {
                return Some(crate::nsproxy::PinnedNs::Time(g.time));
            } else if g.time_for_children.id == ns_id {
                return Some(crate::nsproxy::PinnedNs::Time(g.time_for_children));
            }
        }
        i += 1;
    }
    None
}

impl File {
    pub fn new(kind: Kind, flags: u32) -> Shared<File> {
        Self::new_full_inner(kind, flags, None, false, None, None)
    }

    pub fn new_with_path(kind: Kind, flags: u32, path: Option<String>) -> Shared<File> {
        Self::new_full_inner(kind, flags, path, false, None, None)
    }

    pub fn new_with_pinned_ns(
        kind: Kind,
        flags: u32,
        pinned_ns: Option<crate::nsproxy::PinnedNs>,
    ) -> Shared<File> {
        Self::new_full_inner(kind, flags, None, false, None, pinned_ns)
    }

    pub fn new_full(
        kind: Kind,
        flags: u32,
        path: Option<String>,
        created: bool,
        parent_inotify: Option<((usize, u64), String, bool)>,
    ) -> Shared<File> {
        Self::new_full_inner(kind, flags, path, created, parent_inotify, None)
    }

    /// Fast constructor for an existing non-procfs regular/dir inode whose `open_ref`
    /// may already have been incremented inside `walk_same_fs`.
    pub fn new_fast_inode(
        ns: Arc<Vfs>,
        loc: Loc,
        fs: vfs::FsHandle,
        flags: u32,
        path: Option<String>,
        open_ref_done: bool,
        parent_inotify: Option<((usize, u64), String, bool)>,
        created: bool,
    ) -> Shared<File> {
        if !open_ref_done {
            fs.open_ref(loc.ino);
        }
        if (flags & O_PATH == 0) && (flags & O_ACCMODE != O_RDONLY) {
            crate::locks::track_open((fs.sb_id(), loc.ino), true);
        }
        let psi = if flags & O_PATH == 0 {
            crate::psi::open_psi_for_inode(fs.name(), loc.ino)
        } else {
            None
        };
        let ev = match crate::procfs::proc_event_of(fs.name(), loc.ino) {
            Some(ev) => crate::procfs::proc_event_gen(&ns, ev),
            None => match crate::cgroup::cgroup_event_gen(fs.name(), loc.ino) {
                Some(g) => g,
                None => 0,
            },
        };
        // The opener's credential identity (f_cred): its generation and user
        // namespace. An override (kernel worker) has no generation.
        let (opener_cred_gen, opener_userns) = {
            let mut tk: Option<&'static sched::Task> = None;
            let mut th: Option<&'static Thread> = None;
            let _ = sched::arch_sched_op(sched::ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
            let ovr = match tk {
                Some(t) => t.override_cred_active.load(),
                None => false,
            };
            if ovr {
                match tk {
                    Some(t) => (0u64, t.override_cred_userns.load_relaxed()),
                    None => (0u64, 0u32),
                }
            } else {
                match th {
                    Some(x) => if x.own_cred_active.load() {
                        (x.own_cred_gen.load(), x.own_cred_userns.load_relaxed())
                    } else {
                        (x.process.cred_gen.load(), x.process.cred_userns.load_relaxed())
                    },
                    None => (0u64, 0u32),
                }
            }
        };
        Shared::new(File {
            file_id: NEXT_FILE_ID.fetch_add(1),
            kind: Kind::Inode { ns, loc, fs },
            off: AtomicU64Cell::new(0),
            pos_lock: Mutex::new(&FILE_POS_LOCK_CLASS, ()),
            flags: AtomicU32Cell::new(flags),
            dir: SpinLock::new(&DIR_CLASS, None),
            poll_gen: AtomicU64Cell::new(ev),
            path,
            created,
            owner_type: AtomicU32Cell::new(1),
            owner_pid: AtomicI32Cell::new(0),
            owner_uid: AtomicU32Cell::new(u32::MAX),
            owner_euid: AtomicU32Cell::new(u32::MAX),
            owner_userns: AtomicU32Cell::new(0),
            owner_cred_set: AtomicBoolCell::new(false),
            opener_cred_gen,
            opener_userns,
            f_sig: AtomicU32Cell::new(0),
            async_fd: AtomicI32Cell::new(-1),
            ll_trunc_denied: AtomicBoolCell::new(false),
            ll_ioctl_dev_denied: AtomicBoolCell::new(false),
            tmpfile_excl: AtomicBoolCell::new(false),
            no_fanotify: AtomicBoolCell::new(false),
            parent_inotify: SpinLock::new(&FILE_INO_CLASS, parent_inotify),
            pinned_ns: None,
            psi,
            chr_hub: None,
            has_file_lock: AtomicBoolCell::new(false),
            has_dir_cache: AtomicBoolCell::new(false),
            atime_skip_sec: AtomicU64Cell::new(0),
            inotify_clean_gen: AtomicU64Cell::new(0),
        })
    }

    fn new_full_inner(
        kind: Kind,
        flags: u32,
        path: Option<String>,
        created: bool,
        parent_inotify: Option<((usize, u64), String, bool)>,
        pinned_ns_override: Option<crate::nsproxy::PinnedNs>,
    ) -> Shared<File> {
        let (poll_gen, derived_pns, psi_st, chr_hub) = match &kind {
            Kind::Inode { ns, fs, loc } => {
                fs.open_ref(loc.ino);
                let fs_id = fs.sb_id();
                if flags & O_PATH == 0 {
                    crate::locks::track_open((fs_id, loc.ino), flags & O_ACCMODE != O_RDONLY);
                }
                let ev = match crate::procfs::proc_event_of(fs.name(), loc.ino) {
                    Some(ev) => crate::procfs::proc_event_gen(ns, ev),
                    None => match crate::cgroup::cgroup_event_gen(fs.name(), loc.ino) {
                        Some(g) => g,
                        None => 0,
                    },
                };
                let psi = if flags & O_PATH == 0 {
                    crate::psi::open_psi_for_inode(fs.name(), loc.ino)
                } else {
                    None
                };
                let pns = if pinned_ns_override.is_none() && vops::str_eq(fs.name(), "proc") {
                    if let Some((ns_kind, ns_id)) = crate::procfs::ns_inode_info(loc.ino) {
                        if vops::str_eq(ns_kind, "user") {
                            match crate::nsproxy::find_user_ns(ns_id) {
                                Some(u) => Some(crate::nsproxy::PinnedNs::User(u)),
                                None => None,
                            }
                        } else if vops::str_eq(ns_kind, "pid") || vops::str_eq(ns_kind, "pid_for_children") {
                            match crate::nsproxy::find_pid_ns(ns_id) {
                                Some(p) => Some(crate::nsproxy::PinnedNs::Pid(p)),
                                None => None,
                            }
                        } else if vops::str_eq(ns_kind, "net") {
                            match crate::net::iface::net_by_id(ns_id) {
                                Some(n) => Some(crate::nsproxy::PinnedNs::Net(n)),
                                None => None,
                            }
                        } else if vops::str_eq(ns_kind, "mnt") {
                            if ns_id == 0 {
                                Some(crate::nsproxy::PinnedNs::Mnt(None))
                            } else {
                                find_proc_pinned_ns("mnt", ns_id)
                            }
                        } else if vops::str_eq(ns_kind, "uts") {
                            if ns_id == 0 {
                                Some(crate::nsproxy::PinnedNs::Uts(crate::nsproxy::NsProxy::init().uts))
                            } else {
                                find_proc_pinned_ns("uts", ns_id)
                            }
                        } else if vops::str_eq(ns_kind, "ipc") {
                            if ns_id == 0 {
                                Some(crate::nsproxy::PinnedNs::Ipc(crate::nsproxy::NsProxy::init().ipc))
                            } else {
                                find_proc_pinned_ns("ipc", ns_id)
                            }
                        } else if vops::str_eq(ns_kind, "cgroup") {
                            if ns_id == 0 {
                                Some(crate::nsproxy::PinnedNs::Cgroup(crate::nsproxy::NsProxy::init().cgroup))
                            } else {
                                find_proc_pinned_ns("cgroup", ns_id)
                            }
                        } else if vops::str_eq(ns_kind, "time") || vops::str_eq(ns_kind, "time_for_children") {
                            if ns_id == 0 {
                                Some(crate::nsproxy::PinnedNs::Time(crate::nsproxy::NsProxy::init().time))
                            } else {
                                find_proc_pinned_ns("time", ns_id)
                            }
                        } else {
                            None
                        }
                    } else {
                        None
                    }
                } else {
                    None
                };
                (ev, pns, psi, None)
            }
            Kind::Chr { dev, .. } => (0, None, None, crate::binder::poll_hub_for_dev(dev)),
            _ => (0, None, None, None),
        };
        let pinned_ns = match pinned_ns_override {
            Some(pns) => Some(pns),
            None => derived_pns,
        };
        // The opener's credential identity (f_cred): its generation and user
        // namespace. An override (kernel worker) has no generation.
        let (opener_cred_gen, opener_userns) = {
            let mut tk: Option<&'static sched::Task> = None;
            let mut th: Option<&'static Thread> = None;
            let _ = sched::arch_sched_op(sched::ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
            let ovr = match tk {
                Some(t) => t.override_cred_active.load(),
                None => false,
            };
            if ovr {
                match tk {
                    Some(t) => (0u64, t.override_cred_userns.load_relaxed()),
                    None => (0u64, 0u32),
                }
            } else {
                match th {
                    Some(x) => if x.own_cred_active.load() {
                        (x.own_cred_gen.load(), x.own_cred_userns.load_relaxed())
                    } else {
                        (x.process.cred_gen.load(), x.process.cred_userns.load_relaxed())
                    },
                    None => (0u64, 0u32),
                }
            }
        };
        Shared::new(File {
            file_id: NEXT_FILE_ID.fetch_add(1),
            kind,
            off: AtomicU64Cell::new(0),
            pos_lock: Mutex::new(&FILE_POS_LOCK_CLASS, ()),
            flags: AtomicU32Cell::new(flags),
            dir: SpinLock::new(&DIR_CLASS, None),
            poll_gen: AtomicU64Cell::new(poll_gen),
            path,
            created,
            owner_type: AtomicU32Cell::new(1), // F_OWNER_PID
            owner_pid: AtomicI32Cell::new(0),
            owner_uid: AtomicU32Cell::new(u32::MAX),
            owner_euid: AtomicU32Cell::new(u32::MAX),
            owner_userns: AtomicU32Cell::new(0),
            owner_cred_set: AtomicBoolCell::new(false),
            opener_cred_gen,
            opener_userns,
            f_sig: AtomicU32Cell::new(0),
            async_fd: AtomicI32Cell::new(-1),
            ll_trunc_denied: AtomicBoolCell::new(false),
            ll_ioctl_dev_denied: AtomicBoolCell::new(false),
            tmpfile_excl: AtomicBoolCell::new(false),
            no_fanotify: AtomicBoolCell::new(false),
            parent_inotify: SpinLock::new(&FILE_INO_CLASS, parent_inotify),
            pinned_ns,
            psi: psi_st,
            chr_hub,
            has_file_lock: AtomicBoolCell::new(false),
            has_dir_cache: AtomicBoolCell::new(false),
            atime_skip_sec: AtomicU64Cell::new(0),
            inotify_clean_gen: AtomicU64Cell::new(0),
        })
    }
    /// An O_PATH descriptor can be neither: it names a file, nothing more.
    pub fn readable(&self) -> bool { let f = self.flags.load(); f & O_PATH == 0 && (f & O_ACCMODE == O_RDONLY || f & O_ACCMODE == O_RDWR) }
    pub fn writable(&self) -> bool { let f = self.flags.load(); f & O_PATH == 0 && (f & O_ACCMODE == O_WRONLY || f & O_ACCMODE == O_RDWR) }
    pub fn is_path(&self) -> bool { self.flags.load() & O_PATH != 0 }
    pub fn nonblock(&self) -> bool { self.flags.load() & O_NONBLOCK != 0 }
    pub fn loc(&self) -> Option<(Arc<Vfs>, Loc)> {
        match &self.kind {
            Kind::Inode { ns, loc, .. } | Kind::Chr { ns, loc, .. } => Some((ns.clone(), *loc)),
            _ => None,
        }
    }

    fn drop_inner(&mut self) {
        if self.has_file_lock.load_relaxed() && crate::locks::has_any_locks() {
            crate::locks::release_file_locks(self);
        }
        match &self.kind {
            Kind::Inode { ns, fs, loc } => {
                let is_path = self.is_path();
                if !is_path {
                    let writable = self.writable();
                    let close_mask = if writable { 0x8 } else { 0x10 }; // IN_CLOSE_WRITE | IN_CLOSE_NOWRITE
                    let in_gen = crate::anon::INOTIFY_GEN.load();
                    let want_in = crate::anon::has_inotify_mask(close_mask)
                        && self.inotify_clean_gen.load_relaxed() != in_gen;
                    let want_fan = !self.no_fanotify.load_relaxed() && crate::fanotify::has_marks();
                    if writable || want_in || want_fan {
                        let fs_id = fs.sb_id();
                        if writable {
                            crate::locks::untrack_open((fs_id, loc.ino), true);
                        }
                        let parent = if want_in || want_fan {
                            self.parent_inotify.lock_irqsave().clone()
                        } else {
                            None
                        };
                        let pkey = match &parent {
                            Some((k, _, _)) => Some(*k),
                            None => None,
                        };
                        if want_in && crate::anon::inotify_may_match((fs_id, loc.ino), pkey, close_mask) {
                            let (is_dir, unlinked) = if crate::anon::has_inotify_excl_unlink() || parent.is_none() {
                                match fs.getattr(loc.ino) {
                                    Ok(a) => (vfs::is_dir(a.mode), a.nlink == 0),
                                    Err(_) => (
                                        match &parent { Some(x) => x.2, None => false },
                                        true,
                                    ),
                                }
                            } else {
                                (
                                    match &parent { Some(x) => x.2, None => false },
                                    false,
                                )
                            };
                            let pname = match &parent {
                                Some((_, n, _)) => n.as_str(),
                                None => "",
                            };
                            crate::anon::inotify_notify_pair_unlinked(
                                pkey,
                                (fs_id, loc.ino),
                                pname,
                                close_mask,
                                is_dir,
                                0,
                                unlinked,
                            );
                        }
                        if want_fan {
                            let is_dir = match fs.getattr(loc.ino) {
                                Ok(a) => vfs::is_dir(a.mode),
                                Err(_) => match &parent {
                                    Some(x) => x.2,
                                    None => false,
                                },
                            };
                            let mask = if writable {
                                crate::fanotify::FAN_CLOSE_WRITE
                            } else {
                                crate::fanotify::FAN_CLOSE_NOWRITE
                            };
                            let par_opt = match crate::fanotify::lookup_live_name(fs_id, loc.ino) {
                                Some(v) => Some(v),
                                None => match &parent {
                                    Some(((_, dino), nm, _)) => Some((*dino, nm.clone())),
                                    None => None,
                                },
                            };
                            crate::fanotify::notify_file(ns, *loc, par_opt, mask, is_dir);
                        }
                    }
                    let fnm = fs.name();
                    if vfs::vops::str_eq(fnm, "fuse") || vfs::vops::str_eq(fnm, "overlay") {
                        let _ = fs.fs_ctl(loc.ino, vfs::FsOp::FlushFile(0));
                    }
                }
                fs.release(loc.ino);
            }
            Kind::Chr { dev, .. } => dev.close(),
            Kind::PipeRead(p) => {
                let prev_r = p.readers.fetch_sub(1);
                let idle = prev_r == 1 && p.writers.load() == 0;
                p.wq.wake_all();
                p.hub.notify();
                if idle { Pipe::release_fifo_if_idle(p); }
            }
            Kind::PipeWrite(p) => {
                let prev_w = p.writers.fetch_sub(1);
                let idle = prev_w == 1 && p.readers.load() == 0;
                p.edge_gen.fetch_add(1);
                p.wq.wake_all();
                p.hub.notify();
                if idle { Pipe::release_fifo_if_idle(p); }
            }
            Kind::PipeRW(p) => {
                let prev_r = p.readers.fetch_sub(1);
                let prev_w = p.writers.fetch_sub(1);
                let idle = prev_r == 1 && prev_w == 1;
                p.edge_gen.fetch_add(1);
                p.wq.wake_all();
                p.hub.notify();
                if idle { Pipe::release_fifo_if_idle(p); }
            }
            _ => {}
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for File {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

// ---- pipes -----------------------------------------------------------------------

pub const PIPE_BUF_SIZE: usize = 65536;
exec static PIPE_CLASS: LockClass = LockClass::new("pipe");
exec static PIPE_ASYNC_CLASS: LockClass = LockClass::new("pipe_async");
pub exec static PIPE_MAX_SIZE: AtomicU32Cell = AtomicU32Cell::new(1 << 20);

pub struct PipePage {
    pub page: Option<Arc<Vec<u8>>>,
    pub off: u16,
    pub len: u16,
}

pub struct PipeRing {
    pub data: Vec<u8>,
    pub head: usize,
    pub len: usize,
    pub pages: VecDeque<PipePage>,
    pub pages_len: usize,
}

impl PipeRing {
    pub fn new() -> (r: Self)
        ensures
            r.len == 0,
            r.pages_len == 0,
    {
        PipeRing { data: Vec::new(), head: 0, len: 0, pages: VecDeque::new(), pages_len: 0 }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn len(&self) -> usize {
        self.len.saturating_add(self.pages_len)
    }

    fn materialize_pages(&mut self, max_cap: usize) {
        if self.pages_len == 0 && self.pages.len() == 0 {
            return;
        }
        let need = self.len.saturating_add(self.pages_len);
        // Pages always come before ring bytes (read_slice() takes them first),
        // so bytes already in the ring are put back behind the pages.
        let tail_bytes = self.take_ring_bytes();
        self.ensure_cap(need, max_cap);
        let dlen = self.data.len();
        while self.pages.len() != 0
            invariant dlen == self.data@.len(),
            decreases self.pages@.len(),
        {
            let Some(pp) = self.pages.pop_front() else { break; };
            let off = pp.off as usize;
            let plen = pp.len as usize;
            if dlen == 0 || plen == 0 || self.len >= dlen {
                continue;
            }
            let take = plen.min(dlen - self.len);
            let h = if self.head < dlen { self.head } else { self.head % dlen };
            let tail = if h < dlen - self.len { h + self.len } else { h - (dlen - self.len) };
            let first = (dlen - tail).min(take);
            let second = take - first;
            match &pp.page {
                Some(p) if off <= p.len() && take <= p.len() - off => {
                    let src = &p.as_slice()[off..off + take];
                    vfs::vops::slice_copy(&mut self.data.as_mut_slice()[tail..tail + first], &src[..first]);
                    if second > 0 {
                        vfs::vops::slice_copy(&mut self.data.as_mut_slice()[..second], &src[first..first + second]);
                    }
                }
                _ => {
                    let t_c = take.min(4096);
                    let f_c = first.min(t_c);
                    let s_c = t_c - f_c;
                    vfs::vops::slice_copy(&mut self.data.as_mut_slice()[tail..tail + f_c], &crate::syscall_fs::ZERO_4K[..f_c]);
                    if s_c > 0 {
                        vfs::vops::slice_copy(&mut self.data.as_mut_slice()[..s_c], &crate::syscall_fs::ZERO_4K[f_c..f_c + s_c]);
                    }
                }
            }
            self.len += take;
        }
        self.pages_len = 0;
        let _ = self.append_ring(tail_bytes.as_slice(), if need > max_cap { need } else { max_cap });
    }

    /// Everything in the byte ring, which is left empty; `pages` is not touched.
    fn take_ring_bytes(&mut self) -> (v: Vec<u8>)
        ensures
            final(self).len == 0,
            final(self).head == 0,
            final(self).pages_len == old(self).pages_len,
            v@.len() <= old(self).len,
    {
        let dlen = self.data.len();
        let n = if self.len < dlen { self.len } else { dlen };
        let mut v = vfs::vops::vec_zeroed(n);
        if n > 0 {
            let h = self.head % dlen;
            let first = if dlen - h < n { dlen - h } else { n };
            vfs::vops::slice_copy(&mut v.as_mut_slice()[..first], &self.data.as_slice()[h..h + first]);
            let second = n - first;
            if second > 0 {
                vfs::vops::slice_copy(&mut v.as_mut_slice()[first..first + second], &self.data.as_slice()[..second]);
            }
        }
        self.len = 0;
        self.head = 0;
        v
    }

    /// Put bytes that were read, but could not be passed on, back at the front.
    pub fn unread_slice(&mut self, src: &[u8])
        ensures
            final(self).len == old(self).len,
            old(self).pages_len + src@.len() <= usize::MAX ==>
                final(self).pages_len == old(self).pages_len + src@.len(),
    {
        let mut end = src.len();
        while end > 0
            invariant
                end <= src@.len(),
                self.len == old(self).len,
                old(self).pages_len + src@.len() <= usize::MAX ==>
                    self.pages_len == old(self).pages_len + (src@.len() - end),
            decreases end,
        {
            let k: usize = if end > 4096 { 4096 } else { end };
            let start = end - k;
            let page = Arc::new(vfs::vops::vec_from_slice(&src[start..end]));
            self.push_page_front(Some(page), 0u16, k as u16);
            end = start;
        }
    }

    fn ensure_cap(&mut self, min_need: usize, max_cap: usize) {
        if min_need <= self.data.len() {
            return;
        }
        let want = if min_need < 4096 { 4096 } else { min_need };
        let pow = match next_pow2_checked(want) {
            Some(p) => p,
            None => max_cap,
        };
        let target = if pow < max_cap { pow } else { max_cap };
        let target = if target < min_need { min_need } else { target };
        let mut nb = vfs::vops::vec_zeroed(target);
        if self.len > 0 && !self.data.is_empty() {
            let dlen = self.data.len();
            let h = self.head % dlen;
            let n = self.len.min(target).min(dlen);
            let first = (dlen - h).min(n);
            vfs::vops::slice_copy(&mut nb.as_mut_slice()[..first], &self.data.as_slice()[h..h + first]);
            let second = n - first;
            if second > 0 {
                vfs::vops::slice_copy(&mut nb.as_mut_slice()[first..first + second], &self.data.as_slice()[..second]);
            }
            self.len = n;
        }
        self.data = nb;
        self.head = 0;
    }

    pub fn write_slice(&mut self, src: &[u8], max_cap: usize) -> (res: usize)
        ensures
            res <= src@.len(),
    {
        if self.pages_len > 0 || self.pages.len() != 0 {
            self.materialize_pages(max_cap);
        }
        self.append_ring(src, max_cap)
    }

    fn append_ring(&mut self, src: &[u8], max_cap: usize) -> (res: usize)
        ensures
            res <= src@.len(),
    {
        let room = max_cap.saturating_sub(self.len);
        let n_want = src.len().min(room);
        if n_want == 0 {
            return 0;
        }
        if self.len == 0 {
            self.head = 0;
        }
        self.ensure_cap(self.len.saturating_add(n_want), max_cap);
        let dlen = self.data.len();
        if dlen == 0 || self.len >= dlen {
            return 0;
        }
        let n = n_want.min(dlen - self.len);
        if n == 0 {
            return 0;
        }
        let h = if self.head < dlen { self.head } else { self.head % dlen };
        let tail = if h < dlen - self.len { h + self.len } else { h - (dlen - self.len) };
        let first = (dlen - tail).min(n);
        vfs::vops::slice_copy(&mut self.data.as_mut_slice()[tail..tail + first], &src[..first]);
        let second = n - first;
        if second > 0 {
            vfs::vops::slice_copy(&mut self.data.as_mut_slice()[..second], &src[first..first + second]);
        }
        self.len += n;
        n
    }

    pub fn read_slice(&mut self, dst: &mut [u8]) -> (res: usize)
        ensures
            res <= old(dst)@.len(),
            final(dst)@.len() == old(dst)@.len(),
    {
        if self.pages_len > 0 {
            let max_take = dst.len().min(self.pages_len);
            let mut done: usize = 0;
            while done < max_take && self.pages.len() != 0
                invariant
                    0 <= done <= max_take <= dst@.len(),
                    dst@.len() == old(dst)@.len(),
                decreases max_take - done, self.pages@.len(),
            {
                let Some(mut pp) = self.pages.pop_front() else { break; };
                let off = pp.off as usize;
                let plen = pp.len as usize;
                let take = plen.min(max_take - done);
                if take == 0 {
                    continue;
                }
                match &pp.page {
                    Some(p) if off <= p.len() && take <= p.len() - off => {
                        vfs::vops::slice_copy(&mut dst[done..done + take], &p.as_slice()[off..off + take]);
                    }
                    _ => {
                        let t_c = take.min(4096);
                        vfs::vops::slice_copy(&mut dst[done..done + t_c], &crate::syscall_fs::ZERO_4K[..t_c]);
                    }
                }
                done += take;
                self.pages_len = self.pages_len.saturating_sub(take);
                if take < plen {
                    pp.off = (off + take) as u16;
                    pp.len = (plen - take) as u16;
                    self.pages.push_front(pp);
                    break;
                }
            }
            if self.pages.len() == 0 {
                self.pages_len = 0;
            }
            return done;
        }
        let dlen = self.data.len();
        let n = dst.len().min(self.len).min(dlen);
        if n == 0 || dlen == 0 {
            return 0;
        }
        let h = self.head % dlen;
        let first = (dlen - h).min(n);
        vfs::vops::slice_copy(&mut dst[..first], &self.data.as_slice()[h..h + first]);
        let second = n - first;
        if second > 0 {
            vfs::vops::slice_copy(&mut dst[first..first + second], &self.data.as_slice()[..second]);
        }
        self.len -= n;
        self.head = if self.len == 0 {
            0
        } else if h < dlen - n {
            h + n
        } else {
            h - (dlen - n)
        };
        n
    }

    pub fn write_from_user(&mut self, ubuf: u64, count: usize, max_cap: usize) -> (res: Result<usize, ()>)
        ensures
            match res {
                Ok(k) => k <= count,
                Err(_) => true,
            },
    {
        if self.pages_len > 0 || self.pages.len() != 0 {
            self.materialize_pages(max_cap);
        }
        let room = max_cap.saturating_sub(self.len);
        let n_want = count.min(room);
        if n_want == 0 {
            return Ok(0);
        }
        if self.len == 0 {
            self.head = 0;
        }
        self.ensure_cap(self.len.saturating_add(n_want), max_cap);
        let dlen = self.data.len();
        if dlen == 0 || self.len >= dlen {
            return Ok(0);
        }
        let n = n_want.min(dlen - self.len);
        if n == 0 {
            return Ok(0);
        }
        let h = if self.head < dlen { self.head } else { self.head % dlen };
        let tail = if h < dlen - self.len { h + self.len } else { h - (dlen - self.len) };
        let first = (dlen - tail).min(n);
        crate::uaccess::copy_from_user(&mut self.data.as_mut_slice()[tail..tail + first], ubuf)?;
        let second = n - first;
        if second > 0 {
            crate::uaccess::copy_from_user(&mut self.data.as_mut_slice()[..second], ubuf.wrapping_add(first as u64))?;
        }
        self.len += n;
        Ok(n)
    }

    /// Push a single page-backed slice into `pages` when byte ring is empty;
    /// returns `false` if the byte ring currently holds data.
    pub fn push_page_direct(&mut self, page: Arc<Vec<u8>>, off: u16, len: u16) -> bool {
        if self.len != 0 || len == 0 {
            return false;
        }
        self.pages.push_back(PipePage { page: Some(page), off, len });
        self.pages_len = self.pages_len.saturating_add(len as usize);
        true
    }

    pub fn push_page_front(&mut self, page: Option<Arc<Vec<u8>>>, off: u16, len: u16)
        ensures
            final(self).len == old(self).len,
            old(self).pages_len + len <= usize::MAX ==> final(self).pages_len == old(self).pages_len + len,
    {
        if len > 0 {
            self.pages.push_front(PipePage { page, off, len });
            self.pages_len = self.pages_len.saturating_add(len as usize);
        }
    }

    pub fn has_pages(&self) -> (r: bool)
        ensures
            r == (self.pages_len > 0),
    {
        self.pages_len > 0
    }

    pub fn byte_ring_empty(&self) -> (r: bool)
        ensures
            r == (self.len == 0),
    {
        self.len == 0
    }

    /// Pop up to `out.len()` page-backed slices (totaling at most `max_bytes`)
    /// from `pages` without copying bytes; returns `(slice_count, total_bytes)`.
    pub fn pop_pages_into(
        &mut self,
        out: &mut [(Option<Arc<Vec<u8>>>, usize, usize)],
        max_bytes: usize,
    ) -> (res: (usize, usize))
        ensures
            final(out)@.len() == old(out)@.len(),
            res.0 <= old(out)@.len(),
            res.1 <= max_bytes,
    {
        let cap = out.len();
        let mut nb: usize = 0;
        let mut total: usize = 0;
        while nb < cap && total < max_bytes && self.pages.len() != 0
            invariant
                0 <= nb <= cap == out@.len(),
                0 <= total <= max_bytes,
            decreases cap - nb, self.pages@.len(),
        {
            let Some(mut pp) = self.pages.pop_front() else { break; };
            let off = pp.off as usize;
            let plen = pp.len as usize;
            let take = plen.min(max_bytes - total);
            if take == 0 {
                continue;
            }
            self.pages_len = self.pages_len.saturating_sub(take);
            if take < plen {
                let pclone = pp.page.clone();
                pp.off = (off + take) as u16;
                pp.len = (plen - take) as u16;
                self.pages.push_front(pp);
                out[nb] = (pclone, off, take);
                nb += 1;
                total += take;
                break;
            }
            out[nb] = (pp.page, off, take);
            nb += 1;
            total += take;
        }
        if self.pages.len() == 0 {
            self.pages_len = 0;
        }
        (nb, total)
    }

    pub fn read_to_user(&mut self, ubuf: u64, count: usize) -> (res: Result<usize, ()>)
        ensures
            match res {
                Ok(k) => k <= count,
                Err(_) => true,
            },
    {
        if self.pages_len > 0 {
            let max_take = count.min(self.pages_len);
            let mut done: usize = 0;
            while done < max_take && self.pages.len() != 0
                invariant
                    0 <= done <= max_take <= count,
                decreases max_take - done, self.pages@.len(),
            {
                let mut batch: [(Option<Arc<Vec<u8>>>, usize, usize); 16] = [
                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                    (None, 0, 0), (None, 0, 0), (None, 0, 0), (None, 0, 0),
                ];
                let (nb, batch_bytes) = self.pop_pages_into(&mut batch, max_take - done);
                if nb == 0 || batch_bytes == 0 {
                    break;
                }
                let dst_u = ubuf.wrapping_add(done as u64);
                if crate::uaccess::copy_to_user_arc_slices(dst_u, &batch[..nb], batch_bytes).is_err() {
                    let mut ri = nb;
                    while ri > 0
                        invariant 0 <= ri <= nb <= 16usize,
                        decreases ri,
                    {
                        ri -= 1;
                        let (pg, off, len) = vfs::vops::mem_replace(&mut batch[ri], (None, 0, 0));
                        self.pages.push_front(PipePage { page: pg, off: off as u16, len: len as u16 });
                        self.pages_len = self.pages_len.saturating_add(len);
                    }
                    return if done > 0 { Ok(done) } else { Err(()) };
                }
                done += batch_bytes;
            }
            if self.pages.len() == 0 {
                self.pages_len = 0;
            }
            return Ok(done);
        }
        let dlen = self.data.len();
        let n = count.min(self.len).min(dlen);
        if n == 0 || dlen == 0 {
            return Ok(0);
        }
        let h = if self.head < dlen { self.head } else { self.head % dlen };
        let first = (dlen - h).min(n);
        crate::uaccess::copy_to_user(ubuf, &self.data.as_slice()[h..h + first])?;
        let second = n - first;
        if second > 0 {
            crate::uaccess::copy_to_user(ubuf.wrapping_add(first as u64), &self.data.as_slice()[..second])?;
        }
        self.len -= n;
        self.head = if self.len == 0 {
            0
        } else if h < dlen - n {
            h + n
        } else {
            h - (dlen - n)
        };
        Ok(n)
    }

    pub fn peek_vec(&self, max: usize) -> Vec<u8> {
        if self.pages_len > 0 {
            let n = max.min(self.pages_len);
            let mut out = Vec::with_capacity(n);
            let mut i: usize = 0;
            while out.len() < n && i < self.pages.len()
                invariant 0 <= i <= self.pages@.len(), out@.len() <= n,
                decreases self.pages@.len() - i,
            {
                let pp = &self.pages[i];
                let off = pp.off as usize;
                let plen = pp.len as usize;
                let take = plen.min(n - out.len());
                if take > 0 {
                    match &pp.page {
                        Some(p) if off <= p.len() && take <= p.len() - off => {
                            vfs::vops::vec_extend_from_slice(&mut out, &p.as_slice()[off..off + take]);
                        }
                        _ => {
                            let t_c = take.min(4096);
                            vfs::vops::vec_extend_from_slice(&mut out, &crate::syscall_fs::ZERO_4K[..t_c]);
                        }
                    }
                }
                i += 1;
            }
            return out;
        }
        let dlen = self.data.len();
        let n = max.min(self.len).min(dlen);
        let mut out = Vec::with_capacity(n);
        if n == 0 || dlen == 0 {
            return out;
        }
        let h = self.head % dlen;
        let first = (dlen - h).min(n);
        vfs::vops::vec_extend_from_slice(&mut out, &self.data.as_slice()[h..h + first]);
        let second = n - first;
        if second > 0 {
            vfs::vops::vec_extend_from_slice(&mut out, &self.data.as_slice()[..second]);
        }
        out
    }
}

pub struct Pipe {
    pub buf: Mutex<PipeRing>,
    pub buf_len: AtomicUsizeCell,
    pub readers: AtomicU32Cell,
    pub writers: AtomicU32Cell,
    pub r_counter: AtomicU64Cell,
    pub w_counter: AtomicU64Cell,
    pub wq: WaitQueue,
    pub ino: u64,
    /// F_SETPIPE_SZ capacity in bytes; PIPE_BUF_SIZE to start
    pub cap: AtomicUsizeCell,
    pub edge_gen: AtomicU64Cell,
    pub exclusive_claimed_gen: AtomicU64Cell,
    pub has_async: AtomicBoolCell,
    pub async_files: SpinLock<Vec<WeakShared<File>>>,
    pub(crate) hub: crate::anon::PollHub,
    pub(crate) fifo_key: Option<(usize, u64)>,
    /// The pipe inode's owner: its creator's fsuid and fsgid (get_pipe_inode()).
    pub owner_uid: AtomicU32Cell,
    pub owner_gid: AtomicU32Cell,
}

exec static PIPE_INO: AtomicU64Cell = AtomicU64Cell::new(0x1000_0000);

exec static FIFO_CLASS: LockClass = LockClass::new("fifos");
/// Named pipes: one Pipe per FIFO inode while anyone has it open (fifo_open()).
exec static FIFOS: SpinLock<BTreeMap<(usize, u64), Arc<Pipe>>> = SpinLock::new(&FIFO_CLASS, BTreeMap::new());

spec fn next_pow2_rem(v: int, p: int) -> int {
    if v > p { v - p } else { 0 }
}

fn next_pow2_checked(v: usize) -> Option<usize> {
    let mut p: usize = 1;
    while p < v
        invariant
            p >= 1,
        decreases next_pow2_rem(v as int, p as int),
    {
        if p > (usize::MAX / 2) {
            return None;
        }
        p *= 2;
    }
    Some(p)
}

fn collect_pipe_async_targets(async_files: &SpinLock<Vec<WeakShared<File>>>) -> Vec<Shared<File>> {
    let mut targets: Vec<Shared<File>> = Vec::new();
    let mut kept: Vec<WeakShared<File>> = Vec::new();
    let mut af_g = async_files.lock_irqsave();
    let af = af_g.borrow_mut();
    let mut i: usize = 0;
    while i < af.len()
        invariant
            0 <= i <= af@.len(),
        decreases af@.len() - i,
    {
        let w = &af[i];
        if w.strong_count() > 0 {
            kept.push(w.clone());
            if let Some(f) = w.upgrade() {
                if (f.flags.load() & O_ASYNC) != 0 {
                    targets.push(f);
                }
            }
        }
        i += 1;
    }
    *af = kept;
    targets
}

impl Pipe {
    fn new_inner(fifo_key: Option<(usize, u64)>, init_rw: u32) -> Arc<Pipe> {
        let pm = PIPE_MAX_SIZE.load() as usize;
        let clamped_pm = if pm > 4096 { pm } else { 4096 };
        let init_cap = if crate::perm::has(crate::perm::CAP_SYS_RESOURCE) {
            PIPE_BUF_SIZE
        } else if PIPE_BUF_SIZE < clamped_pm {
            PIPE_BUF_SIZE
        } else {
            clamped_pm
        };
        Arc::new(Pipe {
            buf: Mutex::new(&PIPE_CLASS, PipeRing::new()),
            buf_len: AtomicUsizeCell::new(0),
            readers: AtomicU32Cell::new(init_rw),
            writers: AtomicU32Cell::new(init_rw),
            r_counter: AtomicU64Cell::new(0),
            w_counter: AtomicU64Cell::new(0),
            wq: WaitQueue::new(),
            ino: PIPE_INO.fetch_add(1),
            cap: AtomicUsizeCell::new(init_cap),
            edge_gen: AtomicU64Cell::new(1),
            exclusive_claimed_gen: AtomicU64Cell::new(0),
            has_async: AtomicBoolCell::new(false),
            async_files: SpinLock::new(&PIPE_ASYNC_CLASS, Vec::new()),
            hub: crate::anon::PollHub::new(),
            fifo_key,
            owner_uid: AtomicU32Cell::new(crate::sched::current_cred_fsuid_fast()),
            owner_gid: AtomicU32Cell::new(crate::sched::current_cred_fsgid_fast()),
        })
    }

    fn release_fifo_if_idle(p: &Pipe) {
        if let Some(k) = p.fifo_key {
            let mut t = FIFOS.lock_irqsave();
            let remove_it = match t.get(&k) {
                Some(cur) => cur.ino == p.ino && cur.readers.load() == 0 && cur.writers.load() == 0,
                None => false,
            };
            if remove_it {
                t.remove(&k);
            }
        }
    }

    /// The pipe behind a FIFO node, made on first open, with no ends yet.
    pub fn fifo(fs_id: usize, ino: u64) -> Arc<Pipe> {
        let mut t = FIFOS.lock_irqsave();
        if let Some(p) = t.get(&(fs_id, ino)) {
            return p.clone();
        }
        let p = Pipe::new_inner(Some((fs_id, ino)), 0);
        t.insert((fs_id, ino), p.clone());
        p
    }

    pub fn new() -> Arc<Pipe> {
        Pipe::new_inner(None, 1)
    }

    pub fn capacity(&self) -> usize { self.cap.load_relaxed() }

    /// pipe_set_size(): whole pages, a power of two of them, never below
    /// what is already buffered; above /proc/sys/fs/pipe-max-size (1 MiB)
    /// only with CAP_SYS_RESOURCE.
    pub fn set_capacity(&self, want: usize) -> Result<usize, i32> {
        let clamped = if want > 4096 { want } else { 4096 };
        let n = match next_pow2_checked(clamped) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        if n > 1 << 30 { return Err(EINVAL); }
        let pm = PIPE_MAX_SIZE.load() as usize;
        let limit = if pm > 4096 { pm } else { 4096 };
        if n > limit && !crate::perm::has(crate::perm::CAP_SYS_RESOURCE) { return Err(EPERM); }
        let b = self.buf.lock();
        if b.len() > n { return Err(EBUSY); }
        self.cap.store(n);
        vfs::vops::drop_val(b);
        self.wq.wake_all();
        self.hub.notify();
        Ok(n)
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn read(&self, out: &mut [u8], nonblock: bool) -> (res: Result<usize, i32>)
        ensures
            res matches Ok(n) ==> n <= old(out)@.len(),
    {
        if out.is_empty() { return Ok(0); }
        loop
            invariant
                out@.len() == old(out)@.len(),
        {
            {
                let mut b = self.buf.lock();
                if b.len() != 0 {
                    let n = b.read_slice(out);
                    self.buf_len.store_relaxed(b.len());
                    vfs::vops::drop_val(b);
                    crate::sysreg::fence_seq_cst();
                    if self.wq.has_waiters_relaxed() {
                        self.wq.wake_all_nofence();
                    }
                    if self.hub.sub_count.load_relaxed() != 0 {
                        self.hub.notify_mask_nofence(4u32);
                    }
                    return Ok(n);
                }
                if self.writers.load_relaxed() == 0 { return Ok(0); }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| -> bool {
                self.buf_len.load_relaxed() != 0 || self.writers.load() == 0 || crate::signal::pending_for_current()
            });
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn read_to_user(&self, ubuf: u64, count: usize, nonblock: bool) -> (res: Result<usize, i32>)
        ensures
            res matches Ok(n) ==> n <= count,
    {
        if count == 0 { return Ok(0); }
        loop {
            {
                let mut b = self.buf.lock();
                if count == 1 {
                    let ring = b.borrow_mut();
                    if ring.pages_len == 0 && ring.len == 1 {
                        let dlen = ring.data.len();
                        if dlen > 0 {
                            let h = if ring.head < dlen { ring.head } else { ring.head % dlen };
                            if h < dlen {
                                let ch = ring.data[h];
                                if crate::uaccess::write_val(ubuf, &ch).is_err() {
                                    return Err(EFAULT);
                                }
                                ring.len = 0;
                                ring.head = 0;
                                self.buf_len.store(0);
                                vfs::vops::drop_val(b);
                                if self.wq.has_waiters_seqcst() {
                                    self.wq.wake_all_nofence();
                                }
                                if self.hub.sub_count.load_relaxed() != 0 {
                                    self.hub.notify_mask_nofence(4u32);
                                }
                                return Ok(1);
                            }
                        }
                    }
                }
                if b.len() != 0 {
                    let n = match b.read_to_user(ubuf, count) {
                        Ok(n) => n,
                        Err(()) => return Err(EFAULT),
                    };
                    self.buf_len.store(b.len());
                    vfs::vops::drop_val(b);
                    if self.wq.has_waiters_seqcst() {
                        self.wq.wake_all_nofence();
                    }
                    if self.hub.sub_count.load_relaxed() != 0 {
                        self.hub.notify_mask_nofence(4u32);
                    }
                    return Ok(n);
                }
                if self.writers.load_relaxed() == 0 { return Ok(0); }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| -> bool {
                self.buf_len.load_relaxed() != 0 || self.writers.load() == 0 || crate::signal::pending_for_current()
            });
        }
    }

    /// tee(): up to `max` bytes from the front, left in place; blocks like
    /// read() while the pipe is empty and has writers.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn peek(&self, max: usize, nonblock: bool) -> Result<Vec<u8>, i32> {
        loop {
            {
                let b = self.buf.lock();
                if b.len() != 0 {
                    return Ok(b.peek_vec(max));
                }
                if self.writers.load() == 0 { return Ok(Vec::new()); }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| -> bool {
                self.buf_len.load_relaxed() != 0 || self.writers.load() == 0 || crate::signal::pending_for_current()
            });
        }
    }

    /// Put back bytes that a splice() read but its other end did not take.
    pub fn unread(&self, data: &[u8]) {
        if data.is_empty() { return; }
        {
            let mut b = self.buf.lock();
            b.unread_slice(data);
            self.buf_len.store(b.len());
        }
        self.edge_gen.fetch_add(1);
        self.wq.wake_all();
        self.hub.notify();
    }

    /// wait_for_space(): until a write could take at least one byte.
    pub fn wait_room(&self, nonblock: bool) -> Result<(), i32> {
        let mut round: u64 = 0;
        while round < u64::MAX
            decreases u64::MAX - round,
        {
            round += 1;
            if self.readers.load() == 0 {
                crate::signal::send_current_thread(crate::signal::SIGPIPE);
                return Err(EPIPE);
            }
            if self.room() > 0 { return Ok(()); }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| -> bool {
                self.room() > 0 || self.readers.load() == 0 || crate::signal::pending_for_current()
            });
        }
        Err(EAGAIN)
    }

    /// Room left before a write would block.
    pub fn room(&self) -> usize { self.capacity().saturating_sub(self.buf_len.load_relaxed()) }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn write(&self, data: &[u8], nonblock: bool) -> (res: Result<usize, i32>)
        ensures
            res matches Ok(n) ==> n <= data@.len(),
    {
        if data.is_empty() { return Ok(0); }
        let mut done: usize = 0;
        while done < data.len()
            invariant
                done <= data@.len(),
        {
            if self.readers.load_relaxed() == 0 {
                crate::signal::send_current_thread(crate::signal::SIGPIPE);
                return if done > 0 { Ok(done) } else { Err(EPIPE) };
            }
            {
                let mut b = self.buf.lock();
                let cap = self.capacity();
                let room = cap.saturating_sub(b.len());
                // writes of at most PIPE_BUF (4096) bytes are atomic
                let dlen = data.len();
                let want = dlen - done;
                if room > 0 && (want > 4096 || room >= want) {
                    let n = b.write_slice(&data[done..], cap);
                    self.buf_len.store_relaxed(b.len());
                    done += n;
                    vfs::vops::drop_val(b);
                    if self.hub.sub_count.load_relaxed() != 0 {
                        self.edge_gen.fetch_add(1);
                    }
                    crate::sysreg::fence_seq_cst();
                    if self.wq.has_waiters_seqcst() {
                        if data.len() <= 256 {
                            self.wq.wake_all_sync_nofence();
                        } else {
                            self.wq.wake_all_nofence();
                        }
                    }
                    if self.hub.sub_count.load_relaxed() != 0 {
                        self.hub.notify_mask_nofence(1u32);
                    }
                    if self.has_async.load_relaxed() {
                        let async_targets = collect_pipe_async_targets(&self.async_files);
                        let mut ti: usize = 0;
                        while ti < async_targets.len() {
                            crate::locks::send_file_signal(&async_targets[ti], crate::signal::SIGIO, crate::signal::POLL_IN);
                            ti += 1;
                        }
                    }
                    continue;
                }
            }
            if nonblock { return if done > 0 { Ok(done) } else { Err(EAGAIN) }; }
            if crate::signal::pending_for_current() { return if done > 0 { Ok(done) } else { Err(crate::signal::ERESTARTSYS) }; }
            // an atomic write sleeps until all of it fits
            let left = data.len() - done;
            let need: usize = if left > 4096 { 1 } else { left };
            self.wq.wait_until_interruptible(|| -> bool {
                self.room() >= need || self.readers.load() == 0 || crate::signal::pending_for_current()
            });
        }
        Ok(done)
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn write_from_user(&self, ubuf: u64, count: usize, nonblock: bool) -> (res: Result<usize, i32>)
        ensures
            res matches Ok(n) ==> n <= count,
    {
        if count == 0 { return Ok(0); }
        if count == 1 && self.readers.load_relaxed() != 0 {
            let ch: u8 = match crate::uaccess::read_val(ubuf) {
                Ok(v) => v,
                Err(_) => return Err(EFAULT),
            };
            let mut fast_done = false;
            {
                let mut b = self.buf.lock();
                let ring = b.borrow_mut();
                if ring.pages_len == 0 && ring.len == 0 && !ring.data.is_empty() && self.capacity() >= 1 {
                    ring.head = 0;
                    ring.data[0] = ch;
                    ring.len = 1;
                    self.buf_len.store(1);
                    fast_done = true;
                }
            }
            if fast_done {
                if self.hub.sub_count.load_relaxed() != 0 {
                    self.edge_gen.fetch_add(1);
                }
                if self.wq.has_waiters_seqcst() {
                    self.wq.wake_all_sync_nofence();
                }
                if self.hub.sub_count.load_relaxed() != 0 {
                    self.hub.notify_mask_nofence(1u32);
                }
                if self.has_async.load_relaxed() {
                    let async_targets = collect_pipe_async_targets(&self.async_files);
                    let mut ti: usize = 0;
                    while ti < async_targets.len() {
                        crate::locks::send_file_signal(&async_targets[ti], crate::signal::SIGIO, crate::signal::POLL_IN);
                        ti += 1;
                    }
                }
                return Ok(1);
            }
        }
        let mut done: usize = 0;
        while done < count
            invariant
                done <= count,
        {
            if self.readers.load_relaxed() == 0 {
                crate::signal::send_current_thread(crate::signal::SIGPIPE);
                return if done > 0 { Ok(done) } else { Err(EPIPE) };
            }
            {
                let mut b = self.buf.lock();
                let cap = self.capacity();
                let room = cap.saturating_sub(b.len());
                let want = count - done;
                if room > 0 && (want > 4096 || room >= want) {
                    let n = match b.write_from_user(ubuf.wrapping_add(done as u64), want, cap) {
                        Ok(n) => n,
                        Err(()) => return if done > 0 { Ok(done) } else { Err(EFAULT) },
                    };
                    self.buf_len.store(b.len());
                    done += n;
                    vfs::vops::drop_val(b);
                    if self.hub.sub_count.load_relaxed() != 0 {
                        self.edge_gen.fetch_add(1);
                    }
                    if self.wq.has_waiters_seqcst() {
                        if count <= 256 {
                            self.wq.wake_all_sync_nofence();
                        } else {
                            self.wq.wake_all_nofence();
                        }
                    }
                    if self.hub.sub_count.load_relaxed() != 0 {
                        self.hub.notify_mask_nofence(1u32);
                    }
                    if self.has_async.load_relaxed() {
                        let async_targets = collect_pipe_async_targets(&self.async_files);
                        let mut ti: usize = 0;
                        while ti < async_targets.len() {
                            crate::locks::send_file_signal(&async_targets[ti], crate::signal::SIGIO, crate::signal::POLL_IN);
                            ti += 1;
                        }
                    }
                    continue;
                }
            }
            if nonblock { return if done > 0 { Ok(done) } else { Err(EAGAIN) }; }
            if crate::signal::pending_for_current() { return if done > 0 { Ok(done) } else { Err(crate::signal::ERESTARTSYS) }; }
            // an atomic write sleeps until all of it fits
            let left = count - done;
            let need: usize = if left > 4096 { 1 } else { left };
            self.wq.wait_until_interruptible(|| -> bool {
                self.room() >= need || self.readers.load() == 0 || crate::signal::pending_for_current()
            });
        }
        Ok(done)
    }

    /// Zero-copy push of page-backed buffers into the pipe ring when byte-ring is empty
    /// (Linux `struct pipe_buffer` / `splice` semantics), falling back to direct copy
    /// into the byte ring if mixed with byte writes.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn write_pages(
        &self,
        pages: &mut [Option<Arc<Vec<u8>>>],
        first_off: usize,
        max_bytes: usize,
        nonblock: bool,
    ) -> Result<usize, i32> {
        if max_bytes == 0 || pages.is_empty() {
            return Ok(0);
        }
        let mut total_written: usize = 0;
        let mut pi: usize = 0;
        let mut cur_off: usize = first_off;
        while total_written < max_bytes && pi < pages.len() {
            if self.readers.load_relaxed() == 0 {
                if total_written > 0 {
                    return Ok(total_written);
                }
                crate::signal::send_current_thread(crate::signal::SIGPIPE);
                return Err(EPIPE);
            }
            let wrote_now = {
                let mut b = self.buf.lock();
                let cap = self.capacity();
                let cur_len = b.len();
                let cur_room = cap.saturating_sub(cur_len);
                let mut batch_done: usize = 0;
                if b.len == 0 && cur_room > 0 {
                    // Zero-copy page queue path: move page Arcs directly into PipeRing::pages.
                    while total_written.saturating_add(batch_done) < max_bytes && pi < pages.len() {
                        let room = cap.saturating_sub(b.pages_len);
                        if room == 0 {
                            break;
                        }
                        let rem = max_bytes - total_written - batch_done;
                        let page_rem = 4096usize.saturating_sub(cur_off);
                        let take = rem.min(page_rem).min(room);
                        if take == 0 {
                            pi += 1;
                            cur_off = 0;
                            continue;
                        }
                        let page_arc = if cur_off.saturating_add(take) >= 4096usize {
                            pages[pi].take()
                        } else {
                            pages[pi].clone()
                        };
                        b.pages.push_back(PipePage {
                            page: page_arc,
                            off: cur_off as u16,
                            len: take as u16,
                        });
                        b.pages_len = b.pages_len.saturating_add(take);
                        batch_done = batch_done.saturating_add(take);
                        cur_off = cur_off.saturating_add(take);
                        if cur_off >= 4096usize {
                            pi += 1;
                            cur_off = 0;
                        }
                    }
                } else if cur_room > 0 {
                    let want_batch = (max_bytes - total_written).min(cur_room);
                    if want_batch > 0 {
                        b.ensure_cap(cur_len.saturating_add(want_batch), cap);
                    }
                    while total_written.saturating_add(batch_done) < max_bytes && pi < pages.len() {
                        let dlen = b.data.len();
                        if dlen == 0 {
                            break;
                        }
                        let room = cap.min(dlen).saturating_sub(b.len());
                        if room == 0 {
                            break;
                        }
                        let rem = max_bytes - total_written - batch_done;
                        let page_rem = 4096usize.saturating_sub(cur_off);
                        let take = rem.min(page_rem).min(room);
                        if take == 0 {
                            pi += 1;
                            cur_off = 0;
                            continue;
                        }
                        let blen = b.len;
                        if blen >= dlen {
                            break;
                        }
                        let rem_d = dlen - blen;
                        if take > rem_d {
                            break;
                        }
                        let h = if b.head < dlen { b.head } else { b.head % dlen };
                        let tail = if h < rem_d { h + blen } else { h - rem_d };
                        if tail >= dlen {
                            break;
                        }
                        let first = (dlen - tail).min(take);
                        let second = take - first;
                        let tail_end = tail + first;
                        match &pages[pi] {
                            Some(p) if cur_off + take <= p.len() => {
                                let src = &p.as_slice()[cur_off..cur_off + take];
                                let dsl = b.data.as_mut_slice();
                                if tail_end <= dsl.len() {
                                    vfs::vops::slice_copy(&mut dsl[tail..tail_end], &src[..first]);
                                }
                                if second > 0 && second <= dsl.len() {
                                    vfs::vops::slice_copy(&mut dsl[..second], &src[first..first + second]);
                                }
                            }
                            _ => {
                                let dsl = b.data.as_mut_slice();
                                if tail_end <= dsl.len() {
                                    vfs::vops::slice_copy(&mut dsl[tail..tail_end], &crate::syscall_fs::ZERO_4K[..first]);
                                }
                                if second > 0 && second <= dsl.len() {
                                    vfs::vops::slice_copy(&mut dsl[..second], &crate::syscall_fs::ZERO_4K[first..first + second]);
                                }
                            }
                        }
                        b.len = blen + take;
                        batch_done = batch_done.saturating_add(take);
                        cur_off = cur_off.saturating_add(take);
                        if cur_off >= 4096usize {
                            pi += 1;
                            cur_off = 0;
                        }
                    }
                }
                if batch_done > 0 {
                    self.buf_len.store_relaxed(b.len());
                }
                batch_done
            };
            if wrote_now > 0 {
                total_written = total_written.saturating_add(wrote_now);
                self.edge_gen.fetch_add(1);
                self.wq.wake_all();
                self.hub.notify();
                if self.has_async.load_relaxed() {
                    let async_targets = collect_pipe_async_targets(&self.async_files);
                    let mut ti: usize = 0;
                    while ti < async_targets.len() {
                        crate::locks::send_file_signal(&async_targets[ti], crate::signal::SIGIO, crate::signal::POLL_IN);
                        ti += 1;
                    }
                }
                continue;
            }
            if total_written > 0 {
                return Ok(total_written);
            }
            if nonblock {
                return Err(EAGAIN);
            }
            if crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
            let p = self;
            let _ = self.wq.wait_until_interruptible(|| p.readers.load() == 0 || p.buf_len.load_relaxed() < p.capacity() || crate::signal::pending_for_current());
        }
        Ok(total_written)
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn write_some(&self, data: &[u8], nonblock: bool) -> Result<usize, i32> {
        if data.is_empty() { return Ok(0); }
        loop {
            if self.readers.load() == 0 {
                crate::signal::send_current_thread(crate::signal::SIGPIPE);
                return Err(EPIPE);
            }
            {
                let mut b = self.buf.lock();
                let cap = self.capacity();
                let room = cap.saturating_sub(b.len());
                if room > 0 {
                    let n = b.write_slice(data, cap);
                    self.buf_len.store_relaxed(b.len());
                    vfs::vops::drop_val(b);
                    self.edge_gen.fetch_add(1);
                    self.wq.wake_all_sync();
                    self.hub.notify();
                    if self.has_async.load_relaxed() {
                        let async_targets = collect_pipe_async_targets(&self.async_files);
                        let mut ti: usize = 0;
                        while ti < async_targets.len() {
                            crate::locks::send_file_signal(&async_targets[ti], crate::signal::SIGIO, crate::signal::POLL_IN);
                            ti += 1;
                        }
                    }
                    return Ok(n);
                }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| -> bool {
                self.buf_len.load_relaxed() < self.capacity() || self.readers.load() == 0 || crate::signal::pending_for_current()
            });
        }
    }
}

// ---- the fd table ----------------------------------------------------------------

pub type Fd = FdEntry<Shared<File>>;
pub type FdMeta = FdTableBase<()>;

pub const FD_STRIPES: usize = 16;
exec static FD_STRIPE_CLASS: LockClass = LockClass::new("fd_stripe");

#[repr(align(128))]
struct FdStripe {
    slots: SpinLock<Vec<Option<Shared<File>>>>,
}

const fn new_fd_stripe(c: &'static LockClass) -> FdStripe {
    FdStripe { slots: SpinLock::new(c, Vec::new()) }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn fd_stripe_idx(idx: usize) -> (r: usize)
    ensures
        r < FD_STRIPES,
{
    let r = idx & 15usize;
    proof {
        assert((idx & 15usize) < 16usize) by (bit_vector);
    }
    r
}

/// Striped descriptor table (`struct files_struct` equivalent):
/// - `meta` serializes allocation, close, dup, cloexec, and fork snapshots.
/// - `stripes` stores the `Shared<File>` handles across 16 cache-line-aligned
///   leaf SpinLocks (`fd & 15`), allowing concurrent `get(fd)` across threads
///   on different FDs with zero `meta` Mutex contention and zero false sharing.
pub struct FilesTable {
    meta: Mutex<FdMeta>,
    stripes: [FdStripe; FD_STRIPES],
    owners: AtomicU32Cell,
}

impl FilesTable {
    pub fn new() -> Self {
        FilesTable {
            meta: Mutex::new(&FILES_CLASS, FdTableBase::new()),
            stripes: [
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
            ],
            owners: AtomicU32Cell::new(1),
        }
    }

    pub fn add_owner(&self) {
        let _ = self.owners.fetch_add(1);
    }

    pub fn is_shared(&self) -> bool {
        self.owners.load() > 1
    }

    /// Puts `val` in slot `idx`, returning what was there. Making room that
    /// cannot be had is ENOMEM, with nothing changed.
    fn stripe_swap(&self, idx: usize, val: Option<Shared<File>>) -> Result<Option<Shared<File>>, i32> {
        let s = fd_stripe_idx(idx);
        let sub = idx >> 4usize;
        let mut g = self.stripes[s].slots.lock();
        let slots = &mut *g;
        if val.is_some() {
            let cur = slots.len();
            if cur <= sub && slots.try_reserve_exact((sub - cur).saturating_add(1)).is_err() {
                return Err(ENOMEM);
            }
            while slots.len() <= sub
                decreases (sub as int) + 1 - slots@.len(),
            {
                slots.push(None);
            }
            let prev = match &slots[sub] {
                Some(f) => Some(f.clone()),
                None => None,
            };
            vops::vec_set(slots, sub, val);
            Ok(prev)
        } else if sub < slots.len() {
            let prev = match &slots[sub] {
                Some(f) => Some(f.clone()),
                None => None,
            };
            vops::vec_set(slots, sub, None);
            Ok(prev)
        } else {
            Ok(None)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn get_fd(&self, fd: i32) -> Result<Shared<File>, i32> {
        if fd < 0 {
            return Err(EBADF);
        }
        let idx = fd as usize;
        let s = fd_stripe_idx(idx);
        let sub = idx >> 4usize;
        let g = self.stripes[s].slots.lock();
        let sv = &*g;
        if sub >= sv.len() {
            return Err(EBADF);
        }
        match &sv[sub] {
            Some(f) => Ok(f.clone()),
            None => Err(EBADF),
        }
    }

    /// Zero-clone pipe readiness check for `ppoll`/`pselect6` fast paths.
    /// Returns `None` if FD is not a pipe (fallback), `Some(None)` if closed/invalid,
    /// `Some(Some(raw_events))` with raw POLLIN/POLLOUT/POLLERR/POLLHUP bits.
    pub fn poll_pipe_fast(&self, fd: usize) -> Option<Option<u16>> {
        let s = fd_stripe_idx(fd);
        let sub = fd >> 4usize;
        let g = self.stripes[s].slots.lock();
        let sv = &*g;
        if sub >= sv.len() {
            return Some(None);
        }
        match &sv[sub] {
            None => Some(None),
            Some(f) => match &f.kind {
                Kind::PipeRead(p) => {
                    let mut r: u16 = 0;
                    if p.buf_len.load_relaxed() != 0 { r |= 1u16; }
                    if p.writers.load_relaxed() == 0 { r |= 16u16; }
                    Some(Some(r))
                }
                Kind::PipeWrite(p) => {
                    let mut r: u16 = 0;
                    if p.capacity().saturating_sub(p.buf_len.load_relaxed()) >= 4096 { r |= 4u16; }
                    if p.readers.load_relaxed() == 0 { r |= 8u16; }
                    Some(Some(r))
                }
                Kind::PipeRW(p) => {
                    let mut r: u16 = 0;
                    let n = p.buf_len.load_relaxed();
                    if n > 0 { r |= 1u16; }
                    if p.capacity().saturating_sub(n) >= 4096 { r |= 4u16; }
                    Some(Some(r))
                }
                _ => None,
            },
        }
    }

    /// Zero-clone fast path for a 1-byte write to an uncontended pipe (a
    /// self-pipe wakeup), taken at syscall entry.
    pub fn try_pipe_write_1byte(&self, fd: i32, ch: u8) -> Option<Result<usize, i32>> {
        if fd < 0 {
            return None;
        }
        let idx = fd as usize;
        let s = fd_stripe_idx(idx);
        let sub = idx >> 4usize;
        let mut wake_pipe: Option<Arc<Pipe>> = None;
        let mut notify_pipe: Option<Arc<Pipe>> = None;
        let mut did_write = false;
        {
            let g = self.stripes[s].slots.lock();
            let sv = &*g;
            if sub < sv.len() {
                if let Some(f) = &sv[sub] {
                    if f.writable() {
                        if let Kind::PipeWrite(p) | Kind::PipeRW(p) = &f.kind {
                            if p.readers.load_relaxed() != 0
                                && p.hub.sub_count.load_relaxed() == 0
                                && !p.has_async.load_relaxed()
                            {
                                let done_inner = if let Some(mut b) = p.buf.try_lock() {
                                    let ring = b.borrow_mut();
                                    if ring.pages_len == 0
                                        && ring.len == 0
                                        && !ring.data.is_empty()
                                        && p.capacity() >= 1
                                    {
                                        ring.head = 0;
                                        ring.data[0] = ch;
                                        ring.len = 1;
                                        p.buf_len.store(1);
                                        true
                                    } else {
                                        false
                                    }
                                } else {
                                    false
                                };
                                if done_inner {
                                    did_write = true;
                                    // The gate read `sub_count` before the byte was stored. A
                                    // poller that subscribed since may have found the pipe
                                    // empty: re-check after the store, ordered by a full fence
                                    // against the one `PollHub::set_sub` issues, and notify it.
                                    crate::sysreg::fence_seq_cst();
                                    if p.wq.has_waiters_seqcst() {
                                        wake_pipe = Some(p.clone());
                                    }
                                    if p.hub.sub_count.load_relaxed() != 0 {
                                        notify_pipe = Some(p.clone());
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        if did_write {
            if let Some(pw) = wake_pipe {
                pw.wq.wake_all_sync_nofence();
            }
            if let Some(pn) = notify_pipe {
                pn.edge_gen.fetch_add(1);
                pn.hub.notify_mask_nofence(1u32);
            }
            return Some(Ok(1));
        }
        None
    }

    /// Zero-clone fast path for 1-byte pipe reads.
    /// Returns `(Some(res), None)` if completed inline, `(None, Some((pipe, nonblock)))`
    /// if `fd` is a readable pipe that needs the blocking loop, or `(None, None)` on miss.
    pub fn try_pipe_read_1byte(
        &self,
        fd: i32,
        ubuf: u64,
    ) -> (Option<Result<usize, i32>>, Option<(Arc<Pipe>, bool)>) {
        if fd < 0 {
            return (None, None);
        }
        let idx = fd as usize;
        let s = fd_stripe_idx(idx);
        let sub = idx >> 4usize;
        let mut wake_pipe: Option<Arc<Pipe>> = None;
        let mut slow_pipe: Option<(Arc<Pipe>, bool)> = None;
        let mut did_read = false;
        {
            let g = self.stripes[s].slots.lock();
            let sv = &*g;
            if sub < sv.len() {
                if let Some(f) = &sv[sub] {
                    if f.readable() {
                        if let Kind::PipeRead(p) | Kind::PipeRW(p) = &f.kind {
                            if p.buf_len.load_relaxed() == 1 && p.hub.sub_count.load_relaxed() == 0 {
                                if let Some(mut b) = p.buf.try_lock() {
                                    let ring = b.borrow_mut();
                                    if ring.pages_len == 0 && ring.len == 1 {
                                        let dlen = ring.data.len();
                                        if dlen > 0 {
                                            let h = if ring.head < dlen { ring.head } else { ring.head % dlen };
                                            if h < dlen {
                                                let ch = ring.data[h];
                                                crate::sched::preempt_disable();
                                                let wr_ok = crate::uaccess::write_val(ubuf, &ch).is_ok();
                                                crate::sched::preempt_enable();
                                                if wr_ok {
                                                    ring.len = 0;
                                                    ring.head = 0;
                                                    p.buf_len.store(0);
                                                    did_read = true;
                                                    if p.wq.has_waiters_seqcst() {
                                                        wake_pipe = Some(p.clone());
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                            if !did_read {
                                slow_pipe = Some((p.clone(), (f.flags.load_relaxed() & O_NONBLOCK) != 0));
                            }
                        }
                    }
                }
            }
        }
        if did_read {
            if let Some(pw) = wake_pipe {
                pw.wq.wake_all_nofence();
            }
            return (Some(Ok(1)), None);
        }
        (None, slow_pipe)
    }

    /// Stripe-grouped pipe readiness check across one 64-bit fd_set word (`fd < 64`).
    /// Locks each stripe at most once for all set FDs `{s, s+16, s+32, s+48}` in that stripe.
    /// Returns `None` if any FD is non-pipe, `Some(Err(EBADF))` if closed/invalid,
    /// or `Some(Ok((ro, wo, ready_n)))`.
    pub fn poll_pipes_word(&self, ri: u64, wi: u64, xi: u64, nfds: usize) -> Option<Result<(u64, u64, usize), i32>> {
        let mut bits = ri | wi | xi;
        if nfds < 64 {
            let sh = nfds as u64;
            proof {
                assert(sh < 64u64 ==> ((1u64 << sh) >= 1u64)) by (bit_vector);
            }
            bits &= (1u64 << sh) - 1u64;
        }
        let mut smask: u32 = ((bits | (bits >> 16) | (bits >> 32) | (bits >> 48)) & 0xffffu64) as u32;
        let mut ro: u64 = 0;
        let mut wo: u64 = 0;
        let mut ready_n: usize = 0;
        while smask != 0
            decreases smask,
        {
            let s = smask.trailing_zeros() as usize;
            if s >= 16 {
                break;
            }
            proof {
                assert(smask > 0u32 ==> (smask & sub(smask, 1u32)) < smask) by (bit_vector);
            }
            smask &= smask - 1u32;
            let g = self.stripes[s].slots.lock();
            let sv = &*g;
            let mut sub: usize = 0;
            while sub < 4
                invariant
                    0 <= sub <= 4,
                    s < 16,
                decreases 4 - sub,
            {
                let fd = s + sub * 16;
                let b = 1u64 << (fd as u64);
                if (bits & b) != 0 {
                    if sub >= sv.len() {
                        return Some(Err(EBADF));
                    }
                    let raw: u16 = match &sv[sub] {
                        None => return Some(Err(EBADF)),
                        Some(f) => match &f.kind {
                            Kind::PipeRead(p) => {
                                let mut r: u16 = 0;
                                if p.buf_len.load_relaxed() != 0 { r |= 1u16; }
                                if p.writers.load_relaxed() == 0 { r |= 16u16; }
                                r
                            }
                            Kind::PipeWrite(p) => {
                                let mut r: u16 = 0;
                                if p.capacity().saturating_sub(p.buf_len.load_relaxed()) >= 4096 { r |= 4u16; }
                                if p.readers.load_relaxed() == 0 { r |= 8u16; }
                                r
                            }
                            Kind::PipeRW(p) => {
                                let mut r: u16 = 0;
                                let n = p.buf_len.load_relaxed();
                                if n > 0 { r |= 1u16; }
                                if p.capacity().saturating_sub(n) >= 4096 { r |= 4u16; }
                                r
                            }
                            _ => return None,
                        },
                    };
                    if (ri & b) != 0 && (raw & (1u16 | 16u16 | 8u16)) != 0 {
                        ro |= b;
                        ready_n = ready_n.saturating_add(1);
                    }
                    if (wi & b) != 0 && (raw & (4u16 | 8u16)) != 0 {
                        wo |= b;
                        ready_n = ready_n.saturating_add(1);
                    }
                }
                sub += 1;
            }
        }
        Some(Ok((ro, wo, ready_n)))
    }

    pub fn alloc_with_limits(&self, from: usize, fd: Fd, nr_open: u32, rlim: u64) -> Result<i32, i32> {
        let mut g = self.meta.lock();
        let gm = &mut *g;
        if !gm.wf() {
            return Err(EMFILE);
        }
        let idx = gm.alloc_with_limit(from, FdEntry { file: (), cloexec: fd.cloexec }, nr_open, rlim)?;
        let prev = match self.stripe_swap(idx as usize, Some(fd.file)) {
            Ok(p) => p,
            Err(e) => {
                if gm.wf() { let _ = gm.close(idx); }
                return Err(e);
            }
        };
        vops::drop_val(g);
        vops::drop_val(prev);
        Ok(idx)
    }

    pub fn alloc_for_proc(&self, p: &Process, from: usize, fd: Fd) -> Result<i32, i32> {
        let nr_open = crate::storage::NR_OPEN.load_relaxed();
        let rlim = p.rlimit_nofile.load_relaxed();
        self.alloc_with_limits(from, fd, nr_open, rlim)
    }

    pub fn alloc(&self, from: usize, fd: Fd) -> Result<i32, i32> {
        let nr_open = crate::storage::NR_OPEN.load_relaxed();
        let rlim = if crate::sched::STARTED.load_relaxed() {
            crate::sched::current_rlimit_nofile_fast()
        } else {
            NOFILE as u64
        };
        self.alloc_with_limits(from, fd, nr_open, rlim)
    }

    pub fn alloc_pair(&self, a: Fd, b: Fd) -> Result<(i32, i32), i32> {
        let nr_open = crate::storage::NR_OPEN.load_relaxed();
        let rlim = match current_process() {
            Some(p) => p.rlimit_nofile.load_relaxed(),
            None => NOFILE as u64,
        };
        let mut g = self.meta.lock();
        let gm = &mut *g;
        if !gm.wf() {
            return Err(EMFILE);
        }
        let fa = gm.alloc_with_limit(0, FdEntry { file: (), cloexec: a.cloexec }, nr_open, rlim)?;
        let fb = match gm.alloc_with_limit(0, FdEntry { file: (), cloexec: b.cloexec }, nr_open, rlim) {
            Ok(x) => x,
            Err(e) => {
                if gm.wf() { let _ = gm.close(fa); }
                return Err(e);
            }
        };
        let pa = match self.stripe_swap(fa as usize, Some(a.file)) {
            Ok(p) => p,
            Err(e) => {
                if gm.wf() { let _ = gm.close(fa); }
                if gm.wf() { let _ = gm.close(fb); }
                return Err(e);
            }
        };
        let pb = match self.stripe_swap(fb as usize, Some(b.file)) {
            Ok(p) => p,
            Err(e) => {
                let undo = self.stripe_swap(fa as usize, None);
                if gm.wf() { let _ = gm.close(fa); }
                if gm.wf() { let _ = gm.close(fb); }
                vops::drop_val(undo);
                vops::drop_val(pa);
                return Err(e);
            }
        };
        vops::drop_val(g);
        vops::drop_val(pa);
        vops::drop_val(pb);
        Ok((fa, fb))
    }

    pub fn alloc_many(&self, files: &[Shared<File>], cloexec: bool) -> Result<Vec<i32>, i32> {
        let nr_open = crate::storage::NR_OPEN.load_relaxed();
        let rlim = if crate::sched::STARTED.load_relaxed() {
            crate::sched::current_rlimit_nofile_fast()
        } else {
            NOFILE as u64
        };
        let mut out: Vec<i32> = Vec::with_capacity(files.len());
        let mut g = self.meta.lock();
        let mut i: usize = 0;
        while i < files.len()
            invariant 0 <= i <= files@.len(),
            decreases files@.len() - i,
        {
            let res = {
                let gm = &mut *g;
                if !gm.wf() {
                    Err(EMFILE)
                } else {
                    gm.alloc_with_limit(0, FdEntry { file: (), cloexec }, nr_open, rlim)
                }
            };
            match res {
                Ok(idx) => match self.stripe_swap(idx as usize, Some(files[i].clone())) {
                    Ok(prev) => {
                        vops::drop_val(prev);
                        out.push(idx);
                    }
                    Err(e) => {
                        let gm = &mut *g;
                        if gm.wf() { let _ = gm.close(idx); }
                        vops::drop_val(g);
                        return Err(e);
                    }
                },
                Err(e) => {
                    vops::drop_val(g);
                    return Err(e);
                }
            }
            i += 1;
        }
        vops::drop_val(g);
        Ok(out)
    }

    pub fn close(&self, fd: i32) -> Result<Shared<File>, i32> {
        let mut g = self.meta.lock();
        let gm = &mut *g;
        if !gm.wf() {
            return Err(EBADF);
        }
        let _ = gm.close(fd)?;
        let prev = match self.stripe_swap(fd as usize, None) {
            Ok(p) => p,
            Err(_) => None,
        };
        vops::drop_val(g);
        match prev {
            Some(f) => Ok(f),
            None => Err(EBADF),
        }
    }

    /// Puts `fd` at `idx` (dup3(), SECCOMP_ADDFD_FLAG_SETFD), returning the
    /// file it replaced. Making room that cannot be had is ENOMEM, with
    /// nothing changed (expand_fdtable()).
    pub fn set(&self, idx: usize, fd: Fd) -> Result<Option<Shared<File>>, i32> {
        let mut g = self.meta.lock();
        let gm = &mut *g;
        if !gm.wf() {
            return Err(EMFILE);
        }
        if idx >= NR_OPEN_MAX {
            return Err(EBADF);
        }
        let mlen = gm.fds.len();
        if idx >= mlen && gm.fds.try_reserve_exact(idx - mlen + 1).is_err() {
            return Err(ENOMEM);
        }
        let prev_meta = gm.set(idx, FdEntry { file: (), cloexec: fd.cloexec });
        let prev = match self.stripe_swap(idx, Some(fd.file)) {
            Ok(p) => p,
            Err(e) => {
                match prev_meta {
                    None => {
                        if gm.wf() { let _ = gm.close(idx as i32); }
                    }
                    Some(pm) => {
                        if gm.wf() { let _ = gm.set(idx, pm); }
                    }
                }
                return Err(e);
            }
        };
        vops::drop_val(g);
        Ok(prev)
    }

    pub fn get_cloexec(&self, fd: i32) -> Result<bool, i32> {
        let g = self.meta.lock();
        let gr = &*g;
        if fd < 0 || (fd as usize) >= gr.fds.len() {
            return Err(EBADF);
        }
        match &gr.fds[fd as usize] {
            Some(e) => Ok(e.cloexec),
            None => Err(EBADF),
        }
    }

    pub fn set_cloexec(&self, fd: i32, cloexec: bool) -> Result<(), i32> {
        let mut g = self.meta.lock();
        let gm = &mut *g;
        if !gm.wf() || fd < 0 || (fd as usize) >= gm.fds.len() {
            return Err(EBADF);
        }
        let idx = fd as usize;
        if gm.fds[idx].is_some() {
            let _ = gm.set(idx, FdEntry { file: (), cloexec });
            Ok(())
        } else {
            Err(EBADF)
        }
    }

    pub fn close_on_exec(&self) -> Vec<Shared<File>> {
        let mut closed: Vec<Shared<File>> = Vec::new();
        let mut g = self.meta.lock();
        let n = {
            let gm = &*g;
            if !gm.wf() {
                return closed;
            }
            gm.fds.len()
        };
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i <= n,
            decreases n - i,
        {
            let did_close = {
                let gm = &mut *g;
                let is_ce = if i < gm.fds.len() {
                    match &gm.fds[i] {
                        Some(e) => e.cloexec,
                        None => false,
                    }
                } else {
                    false
                };
                if is_ce && gm.wf() {
                    #[verifier::truncate]
                    let i_i32 = i as i32;
                    gm.close(i_i32).is_ok()
                } else {
                    false
                }
            };
            if did_close {
                if let Ok(Some(f)) = self.stripe_swap(i, None) {
                    closed.push(f);
                }
            }
            i += 1;
        }
        vops::drop_val(g);
        closed
    }

    pub fn close_range_apply(&self, first: u32, last: u32, flags: u32, mark_cloexec: bool) -> Result<Vec<Shared<File>>, i32> {
        let mut dropped: Vec<Shared<File>> = Vec::new();
        let mut g = self.meta.lock();
        let range_opt = {
            let gr = &*g;
            crate::syscall::validate_close_range_args(first, last, flags, gr.fds.len())?
        };
        let except_mode = (flags & crate::syscall::CLOSE_RANGE_EXCEPT) != 0;
        let cloexec_only = (flags & crate::syscall::CLOSE_RANGE_CLOEXEC_ONLY) != 0;
        if let Some((lo, hi)) = range_opt {
            let flen = g.fds.len();
            if lo <= hi && hi < flen {
                let end = hi + 1;
                let mut i = lo;
                while i < end
                    invariant 0 <= i <= end,
                    decreases end - i,
                {
                    let iu = i as u64;
                    let targeted = if except_mode {
                        iu < (first as u64) || iu > (last as u64)
                    } else {
                        true
                    };
                    let did_close = if targeted {
                        let gm = &mut *g;
                        if i < gm.fds.len() && gm.fds[i].is_some() && gm.wf() {
                            if mark_cloexec {
                                let _ = gm.set(i, FdEntry { file: (), cloexec: true });
                                false
                            } else if cloexec_only {
                                let is_ce = match &gm.fds[i] {
                                    Some(e) => e.cloexec,
                                    None => false,
                                };
                                if is_ce {
                                    #[verifier::truncate]
                                    let i_i32 = i as i32;
                                    gm.close(i_i32).is_ok()
                                } else {
                                    false
                                }
                            } else {
                                #[verifier::truncate]
                                let i_i32 = i as i32;
                                gm.close(i_i32).is_ok()
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    };
                    if did_close {
                        if let Ok(Some(f)) = self.stripe_swap(i, None) {
                            dropped.push(f);
                        }
                    }
                    i += 1;
                }
            }
        }
        vops::drop_val(g);
        Ok(dropped)
    }

    pub fn clear_all(&self) -> Vec<Vec<Option<Shared<File>>>> {
        let mut dropped_vecs: Vec<Vec<Option<Shared<File>>>> = Vec::new();
        let mut g = self.meta.lock();
        let old_len = g.fds.len();
        let _ = vops::mem_replace(&mut g.fds, Vec::new());
        let lim = if old_len < FD_STRIPES { old_len } else { FD_STRIPES };
        let mut s: usize = 0;
        while s < lim
            invariant 0 <= s <= lim, lim <= FD_STRIPES,
            decreases lim - s,
        {
            let old_vec: Vec<Option<Shared<File>>> = {
                let mut sg = self.stripes[s].slots.lock();
                vops::mem_replace(&mut *sg, Vec::new())
            };
            dropped_vecs.push(old_vec);
            s += 1;
        }
        vops::drop_val(g);
        dropped_vecs
    }

    pub fn release_owner_and_clear(&self) -> (Vec<Vec<Option<Shared<File>>>>, bool) {
        let prev = self.owners.fetch_sub(1);
        if prev == 1 {
            (self.clear_all(), true)
        } else {
            (Vec::new(), false)
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(never))]
    pub fn clone_table(&self) -> Shared<FilesTable> {
        let g = self.meta.lock();
        let copy_meta = {
            let gr = &*g;
            if gr.wf() { gr.clone_table() } else { FdTableBase::new() }
        };
        let copy_len = copy_meta.fds.len();
        let out = Shared::new(FilesTable {
            meta: Mutex::new(&FILES_CLASS, copy_meta),
            stripes: [
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
            ],
            owners: AtomicU32Cell::new(1),
        });
        let lim = if copy_len < FD_STRIPES { copy_len } else { FD_STRIPES };
        let mut s: usize = 0;
        while s < lim
            invariant 0 <= s <= lim, lim <= FD_STRIPES,
            decreases lim - s,
        {
            let cloned_vec: Vec<Option<Shared<File>>> = {
                let sg = self.stripes[s].slots.lock();
                let sv = sg.borrow();
                let mut v: Vec<Option<Shared<File>>> = Vec::with_capacity(sv.len());
                let mut j: usize = 0;
                while j < sv.len()
                    invariant 0 <= j <= sv@.len(),
                    decreases sv@.len() - j,
                {
                    match &sv[j] {
                        Some(f) => v.push(Some(f.clone())),
                        None => v.push(None),
                    }
                    j += 1;
                }
                v
            };
            *out.stripes[s].slots.lock() = cloned_vec;
            s += 1;
        }
        vops::drop_val(g);
        out
    }

    #[cfg_attr(not(verus_keep_ghost), inline(never))]
    pub fn clone_table_unshare(&self, nr_open: usize) -> Result<Shared<FilesTable>, i32> {
        let g = self.meta.lock();
        let copy_meta = {
            let gr = &*g;
            if !gr.unshare_ok(nr_open) {
                return Err(EMFILE);
            }
            if gr.wf() { gr.clone_table() } else { FdTableBase::new() }
        };
        let copy_len = copy_meta.fds.len();
        let out = Shared::new(FilesTable {
            meta: Mutex::new(&FILES_CLASS, copy_meta),
            stripes: [
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
                new_fd_stripe(&FD_STRIPE_CLASS), new_fd_stripe(&FD_STRIPE_CLASS),
            ],
            owners: AtomicU32Cell::new(1),
        });
        let lim = if copy_len < FD_STRIPES { copy_len } else { FD_STRIPES };
        let mut s: usize = 0;
        while s < lim
            invariant 0 <= s <= lim, lim <= FD_STRIPES,
            decreases lim - s,
        {
            let cloned_vec: Vec<Option<Shared<File>>> = {
                let sg = self.stripes[s].slots.lock();
                let sv = sg.borrow();
                let mut v: Vec<Option<Shared<File>>> = Vec::with_capacity(sv.len());
                let mut j: usize = 0;
                while j < sv.len()
                    invariant 0 <= j <= sv@.len(),
                    decreases sv@.len() - j,
                {
                    match &sv[j] {
                        Some(f) => v.push(Some(f.clone())),
                        None => v.push(None),
                    }
                    j += 1;
                }
                v
            };
            *out.stripes[s].slots.lock() = cloned_vec;
            s += 1;
        }
        vops::drop_val(g);
        Ok(out)
    }

    pub fn fds_len(&self) -> usize {
        self.meta.lock().fds.len()
    }

    pub fn get_entry(&self, idx: usize) -> Option<Fd> {
        let g = self.meta.lock();
        let cloexec = {
            let gr = &*g;
            if idx >= gr.fds.len() {
                return None;
            }
            match &gr.fds[idx] {
                Some(e) => e.cloexec,
                None => return None,
            }
        };
        let f = match self.get_fd(idx as i32) {
            Ok(f) => f,
            Err(_) => return None,
        };
        vops::drop_val(g);
        Some(Fd { file: f, cloexec })
    }

    pub fn open_fd_indices(&self) -> Vec<usize> {
        let g = self.meta.lock();
        let gr = g.borrow();
        let n = gr.fds.len();
        let mut out: Vec<usize> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant 0 <= i <= n, n == gr.fds@.len(),
            decreases n - i,
        {
            if gr.fds[i].is_some() {
                out.push(i);
            }
            i += 1;
        }
        vops::drop_val(g);
        out
    }

    pub fn snapshot_files(&self) -> Vec<Shared<File>> {
        let g = self.meta.lock();
        let n = g.fds.len();
        let mut out: Vec<Shared<File>> = Vec::new();
        let lim = if n < FD_STRIPES { n } else { FD_STRIPES };
        let mut s: usize = 0;
        while s < lim
            invariant 0 <= s <= lim, lim <= FD_STRIPES,
            decreases lim - s,
        {
            let sg = self.stripes[s].slots.lock();
            let sv = sg.borrow();
            let mut j: usize = 0;
            while j < sv.len()
                invariant 0 <= j <= sv@.len(),
                decreases sv@.len() - j,
            {
                if let Some(ref f) = sv[j] {
                    out.push(f.clone());
                }
                j += 1;
            }
            vops::drop_val(sg);
            s += 1;
        }
        vops::drop_val(g);
        out
    }
}

// ---- processes and threads ---------------------------------------------------------

pub struct FsCtx {
    pub cwd: Loc,
    pub root: Loc,
    pub cwd_pin: Option<(vfs::FsHandle, vfs::Ino)>,
    pub root_pin: Option<(vfs::FsHandle, vfs::Ino)>,
    pub umask: u32,
    /// Linux 7.3 `failfs` root isolation (`fchroot(FD_FAILFS_ROOT, 0)`).
    pub failfs_root: bool,
    /// Linux 7.3 `failfs` cwd isolation (`fchdir(FD_FAILFS_ROOT)`).
    pub failfs_cwd: bool,
}

impl FsCtx {
    pub fn take_pins(&mut self) -> (Option<(vfs::FsHandle, vfs::Ino)>, Option<(vfs::FsHandle, vfs::Ino)>) {
        (vops::mem_replace(&mut self.cwd_pin, None), vops::mem_replace(&mut self.root_pin, None))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for FsCtx {
    fn drop(&mut self) {
        let (c, r) = self.take_pins();
        if let Some((fs, ino)) = c {
            fs.release(ino);
        }
        if let Some((fs, ino)) = r {
            fs.release(ino);
        }
    }
}

pub fn set_proc_cwd(p: &Process, v: &vfs::Vfs, l: vfs::Loc) {
    let new_fs = v.fs(l);
    new_fs.open_ref(l.ino);
    let old = {
        let mut fs = p.fs.lock_irqsave();
        fs.cwd = l;
        fs.failfs_cwd = false;
        vops::mem_replace(&mut fs.cwd_pin, Some((new_fs, l.ino)))
    };
    if let Some((ofs, oino)) = old {
        ofs.release(oino);
    }
}

pub fn set_proc_root(p: &Process, v: &vfs::Vfs, l: vfs::Loc) {
    let new_fs = v.fs(l);
    new_fs.open_ref(l.ino);
    let old = {
        let mut fs = p.fs.lock_irqsave();
        fs.root = l;
        fs.failfs_root = false;
        vops::mem_replace(&mut fs.root_pin, Some((new_fs, l.ino)))
    };
    if let Some((ofs, oino)) = old {
        ofs.release(oino);
    }
}

pub fn set_proc_pivot_root(p: &Process, v: &vfs::Vfs, new_root: vfs::Loc, cur_root: vfs::Loc) {
    let new_fs = v.fs(new_root);
    new_fs.open_ref(new_root.ino);
    new_fs.open_ref(new_root.ino);
    let (old_r, old_c, unused_c) = {
        let mut fs = p.fs.lock_irqsave();
        let old_r = vops::mem_replace(&mut fs.root_pin, Some((new_fs.clone(), new_root.ino)));
        fs.root = new_root;
        if fs.cwd == cur_root {
            fs.cwd = new_root;
            let old_c = vops::mem_replace(&mut fs.cwd_pin, Some((new_fs, new_root.ino)));
            (old_r, old_c, None)
        } else {
            (old_r, None, Some((new_fs, new_root.ino)))
        }
    };
    if let Some((ofs, oino)) = unused_c {
        ofs.release(oino);
    }
    if let Some((ofs, oino)) = old_r {
        ofs.release(oino);
    }
    if let Some((ofs, oino)) = old_c {
        ofs.release(oino);
    }
}

pub struct Thread {
    pub tid: u32,
    pub process: Arc<Process>,
    pub task_id: AtomicU64Cell,
    pub fp_addr: u64,
    pub tpidr: AtomicU64Cell,
    pub clear_child_tid: AtomicU64Cell,
    pub sigmask: AtomicU64Cell,
    pub pending: AtomicU64Cell,
    pub altstack: SpinLock<(u64, u64, u32)>,
    pub has_altstack: AtomicBoolCell,
    pub saved_mask: SpinLock<Option<u64>>, // rt_sigsuspend's mask to restore
    pub has_saved_mask: AtomicBoolCell,
    /// True once this thread called `unshare(CLONE_FS | CLONE_NEWNS)`, mirroring
    /// Linux's private `fs_struct` (`fs->users == 1`) check in `mntns_install`.
    pub fs_unshared: AtomicBoolCell,
    /// Queued siginfo for this thread's pending signals (sigpending's list).
    pub sigq: SpinLock<Vec<(u32, crate::signal::Info)>>,
    pub comm: SpinLock<String>,
    pub sigwait_mask: AtomicU64Cell,
    pub nice: AtomicI32Cell,
    pub uclamp_min: AtomicU32Cell,
    pub uclamp_max: AtomicU32Cell,
    pub ioprio: AtomicU16Cell,
    pub robust_list_head: AtomicU64Cell,
    pub robust_list_len: AtomicU64Cell,
    /// Per-thread EL0 `FEAT_PAuth` keys: `[APIA_lo/hi, APIB_lo/hi, APDA_lo/hi, APDB_lo/hi, APGA_lo/hi]`.
    pub pac_keys: [AtomicU64Cell; 10],
    /// Monotonic generation ID identifying `pac_keys` (`0` = unset/force-load; shared across forked/cloned threads with identical keys).
    pub pac_key_id: AtomicU64Cell,
    pub fault_addr: AtomicU64Cell,
    pub fault_esr: AtomicU64Cell,
    pub ptracer_pid: AtomicU32Cell,
    pub ptrace_opts: AtomicU32Cell,
    pub ptrace_stopped: AtomicBoolCell,
    pub ptrace_interrupt: AtomicBoolCell,
    pub ptrace_stop_sig: AtomicU32Cell,
    pub ptrace_stop_reported: AtomicBoolCell,
    pub ptrace_resume_sig: AtomicU32Cell,
    pub ptrace_syscall: AtomicBoolCell,
    pub ptrace_siginfo: SpinLock<crate::signal::Info>,
    pub ptrace_wq: WaitQueue,
    pub ptrace_seized: AtomicBoolCell,
    /// The process's `gstop_seq` when this thread last stopped for its tracer
    /// as its part in a group stop (`do_jobctl_trap()`): a traced thread
    /// does so once per group stop and runs on when its tracer resumes it.
    pub gstop_trapped_seq: AtomicU64Cell,
    /// In a group-stop trap of a tracee not seized, which has no siginfo:
    /// PTRACE_GETSIGINFO and PTRACE_SETSIGINFO are EINVAL.
    pub ptrace_no_siginfo: AtomicBoolCell,
    pub files_override: SpinLock<Option<Shared<FilesTable>>>,
    pub has_files_override: AtomicBoolCell,
    /// PF_EXITING: exit_thread() is past its PTRACE_EVENT_EXIT stop. TSYNC
    /// skips such a thread.
    pub exiting: AtomicBoolCell,
    pub rchar: AtomicU64Cell,
    pub wchar: AtomicU64Cell,
    pub syscr: AtomicU64Cell,
    pub syscw: AtomicU64Cell,
    /// True while the thread sleeps TASK_KILLABLE (a seccomp notification the
    /// supervisor has received under WAIT_KILLABLE_RECV): /proc shows it as 'D'.
    pub killable_wait: AtomicBoolCell,
    /// This thread's own credentials once they may differ from the thread group
    /// leader's (`Process::cred`); None follows the leader. Linux keeps a cred
    /// per task, and a raw set*id or capset changes the caller only. Written by
    /// `Process::commit_cred_locked()` alone, under the process's cred lock.
    pub own_cred: SpinLock<Option<crate::perm::Cred>>,
    /// Lock-free mirrors of `own_cred` for the CurCred* fast paths; valid while
    /// `own_cred_active`.
    pub own_cred_active: AtomicBoolCell,
    pub own_cred_uid: AtomicU32Cell,
    pub own_cred_euid: AtomicU32Cell,
    pub own_cred_fsuid: AtomicU32Cell,
    pub own_cred_egid: AtomicU32Cell,
    pub own_cred_fsgid: AtomicU32Cell,
    pub own_cred_userns: AtomicU32Cell,
    pub own_cred_cap_eff: AtomicU64Cell,
    /// The generation of the thread's own credentials (see `Process::cred_gen`).
    pub own_cred_gen: AtomicU64Cell,
    /// struct seccomp: this thread's mode and filter chain. Each task has its
    /// own; a new task takes its creator's (copy_seccomp()), TSYNC gives every
    /// thread the caller's (seccomp_sync_threads()).
    pub seccomp_mode: AtomicU32Cell,
    pub seccomp_allow_bitmap: [AtomicU64Cell; 8],
    pub seccomp_bitmap_ready: AtomicBoolCell,
    pub seccomp_filters: SpinLock<Arc<Vec<Shared<Vec<crate::seccomp::SockFilter>>>>>,
}

pub struct Process {
    pub pid: u32,
    pub mm: SpinLock<MmRef>,
    pub mm_id: AtomicU64Cell,
    pub mm_ttbr0: AtomicU64Cell,
    pub vdso_base: AtomicU64Cell,
    pub files: SpinLock<Shared<FilesTable>>,
    pub files_init: Shared<FilesTable>,
    pub files_unshared: AtomicBoolCell,
    pub fs: SpinLock<FsCtx>,
    pub sighand: SpinLock<Shared<SpinLock<[uapi::Sigaction; 65]>>>,
    pub sighand_unshared: AtomicBoolCell,
    pub sig_caught_mask: AtomicU64Cell,
    pub pending: AtomicU64Cell,
    pub parent: SpinLock<u32>,
    pub children: SpinLock<Vec<Arc<Process>>>,
    pub threads: SpinLock<Vec<Arc<Thread>>>,
    pub thread_count: AtomicU32Cell,
    pub exit_status: AtomicI32Cell,
    pub zombie: AtomicBoolCell,
    pub exiting: AtomicBoolCell,
    pub mm_exiting: AtomicU32Cell,
    pub exec_tid: AtomicU32Cell,
    pub has_signalfd: AtomicBoolCell,
    /// Per-process poll hub for `signalfd` notifications (eliminates global PollHub thundering herd).
    pub signalfd_hub: Arc<crate::anon::PollHub>,
    pub child_wq: WaitQueue,
    pub pgid: AtomicU32Cell,
    pub sid: AtomicU32Cell,
    pub comm: SpinLock<String>,
    pub cmdline: SpinLock<Vec<u8>>,
    pub arg_start: AtomicU64Cell,
    pub arg_end: AtomicU64Cell,
    /// Where exec put the environment strings (mm->env_start, env_end).
    pub env_start: AtomicU64Cell,
    pub env_end: AtomicU64Cell,
    pub exe: SpinLock<String>,
    pub exe_loc: SpinLock<Option<vfs::Loc>>,
    pub start_ns: u64,
    pub utime_ns: AtomicU64Cell,
    /// Odd while an exiting thread moves its runtime into utime_ns and leaves
    /// threads (under the threads lock); cpu_ns() retries meanwhile, as
    /// thread_group_cputime() does on sig->stats_lock.
    pub(crate) acct_seq: AtomicU64Cell,
    pub cutime_ns: AtomicU64Cell,
    pub stime_ns: AtomicU64Cell,
    pub cstime_ns: AtomicU64Cell,
    pub rlimit_stack: AtomicU64Cell,
    pub rlimit_as: AtomicU64Cell,
    pub rlimit_nofile: AtomicU64Cell,
    pub rlimit_fsize: AtomicU64Cell,
    pub rlimit_cpu_soft: AtomicU64Cell,
    pub rlimit_cpu_hard: AtomicU64Cell,
    pub rlimit_cpu_sent: AtomicU64Cell,
    /// CPU time of every thread, gone or live, that RLIMIT_CPU is checked
    /// against. Kept only while the process has a finite limit; sched adds
    /// to it where it adds to runtime_ns (account_group_exec_runtime()).
    pub rlimit_cpu_run_ns: AtomicU64Cell,
    pub rlimits: SpinLock<[[u64; 2]; 16]>,
    pub personality: AtomicU32Cell,
    pub did_exec: AtomicBoolCell,
    pub sched_policy: AtomicU32Cell,
    pub sched_prio: AtomicI32Cell,
    pub sched_dl: SpinLock<[u64; 3]>,
    pub cpu_affinity: AtomicU64Cell,
    pub vfork_done: SpinLock<Option<Arc<sched::Completion>>>,
    pub stopped: AtomicBoolCell,
    pub stop_sig: AtomicU32Cell,
    pub stop_reported: AtomicBoolCell,
    pub continued: AtomicBoolCell,
    /// SIGCONTs sent to this process, counted when each is sent.
    pub cont_seq: AtomicU64Cell,
    /// `cont_seq` when SIGSTOP, SIGTSTP, SIGTTIN and SIGTTOU were last sent.
    /// A stop whose signal was sent before a later SIGCONT is abandoned, even
    /// when the signal was already dequeued (Linux clears
    /// `JOBCTL_STOP_DEQUEUED`).
    pub stop_stamp: [AtomicU64Cell; 4],
    /// Group stops begun in this process, counted as each begins.
    pub gstop_seq: AtomicU64Cell,
    pub stop_wq: WaitQueue,
    pub ptraced: SpinLock<Vec<u32>>,
    /// Exits of tasks this process traced, for its wait() (exit_notify()).
    pub ptrace_exits: SpinLock<Vec<PtraceExit>>,
    /// Traced tasks between leaving TIDS and their exit report reaching
    /// `ptrace_exits`, as `(pgid << 32) | tid`: until then this tracer's
    /// wait() must block on them, not return ECHILD (exit_notify() leaves a
    /// task ptraced until its tracer reaps it).
    pub ptrace_pending: SpinLock<Vec<u64>>,
    /// The tracer to tell when this process is a zombie: its leader was
    /// traced by a task other than its parent.
    pub leader_tracer: AtomicU32Cell,
    pub cred: SpinLock<crate::perm::Cred>,
    /// setitimer(): per kind (real, virtual, prof) the expiry, interval and a
    /// generation that cancels timers already queued.
    pub itimers: SpinLock<[(u64, u64, u64); 3]>,
    pub oom_score_adj: AtomicI32Cell,
    /// prctl(2) state: dumpable, keepcaps, no_new_privs, subreaper...
    pub prctl: SpinLock<BTreeMap<u32, u64>>,
    /// Queued siginfo for the process-wide pending signals.
    pub sigq: SpinLock<Vec<(u32, crate::signal::Info)>>,
    /// POSIX timers (timer_create): id -> timer.
    pub timers: SpinLock<BTreeMap<i32, crate::signal::PTimer>>,
    /// signal_struct.next_posix_timer_id: timer_create() takes IDs from this counter
    /// (masked to 0..INT_MAX, skipping IDs in use). Read and written under `timers`.
    pub timer_next_id: AtomicU32Cell,
    /// Timers created so far: each PTimer's `seq`.
    pub timer_seq: AtomicU64Cell,
    /// signal_struct.timer_create_restore_ids (PR_TIMER_CREATE_RESTORE_IDS): timer_create()
    /// creates the timer with the ID the caller passes in *created_timer_id.
    pub timer_restore_ids: AtomicBoolCell,
    /// The namespaces it lives in (struct nsproxy, and cred->user_ns).
    pub ns: SpinLock<crate::nsproxy::NsProxy>,
    pub landlock: SpinLock<Vec<Arc<crate::landlock::LandlockLayer>>>,
    pub selinux: SpinLock<crate::selinux::ProcSecAttr>,
    pub aio: SpinLock<BTreeMap<u64, Arc<crate::aio::AioCtx>>>,
    pub pidfd_id: u64,
    pub nice: AtomicI32Cell,
    pub ctty: AtomicU32Cell,
    pub exit_signal: AtomicU32Cell,
    pub maxrss_kb: AtomicU64Cell,
    pub cmaxrss_kb: AtomicU64Cell,
    pub fs_id: AtomicU64Cell,
    pub io_id: AtomicU64Cell,
    pub sysvsem_id: AtomicU64Cell,
    pub ioprio: AtomicU16Cell,
    /// Lock-free mirror of cgroup v2/v1 effective frozen state (avoids global lock on user return).
    pub cg_frozen: AtomicBoolCell,
    /// Lock-free mirror of raw cgroup v2 node id (`0` = root).
    pub cg_v2_raw: AtomicU64Cell,
    /// `cpu.weight` of the cgroup v2 node in `cg_v2_raw` (0 = default 100).
    /// Written only with `cgroup::CG_STATE` held, read lock-free by the
    /// scheduler; unlike a table indexed by cgroup id it has no id limit.
    pub cg_cpu_weight: AtomicU32Cell,
    /// Number of threads currently parked inside `cgroup::park_if_frozen()`.
    pub cg_parked_threads: AtomicU32Cell,
    /// Cgroup v2 `cpu.max` throttle deadline (monotonic ns, 0 if unthrottled).
    pub cg_cpu_throttle_until: AtomicU64Cell,
    /// Cgroup v2 `memory.high` last observed overage and threshold in bytes.
    pub cg_mem_high_over: AtomicU64Cell,
    pub cg_mem_high_limit: AtomicU64Cell,
    /// Lock-free mirror of `PR_SET_TIMERSLACK` / `/proc/<pid>/timerslack_ns` (default 50,000 ns).
    pub timerslack_ns: AtomicU64Cell,
    pub uclamp_min: AtomicU32Cell,
    pub uclamp_max: AtomicU32Cell,
    pub minflt: AtomicU64Cell,
    pub majflt: AtomicU64Cell,
    pub cminflt: AtomicU64Cell,
    pub cmajflt: AtomicU64Cell,
    pub nvcsw: AtomicU64Cell,
    pub nivcsw: AtomicU64Cell,
    pub cnvcsw: AtomicU64Cell,
    pub cnivcsw: AtomicU64Cell,
    pub inblock: AtomicU64Cell,
    pub oublock: AtomicU64Cell,
    pub cinblock: AtomicU64Cell,
    pub coublock: AtomicU64Cell,
    pub rchar: AtomicU64Cell,
    pub wchar: AtomicU64Cell,
    pub syscr: AtomicU64Cell,
    pub syscw: AtomicU64Cell,
    pub read_bytes: AtomicU64Cell,
    pub write_bytes: AtomicU64Cell,
    pub zram_refaults: AtomicU64Cell,
    pub zram_refault_ns: AtomicU64Cell,
    /// Lock-free mirrors of hot `cred` fields (synced under `cred` lock / init).
    pub cred_uid: AtomicU32Cell,
    pub cred_euid: AtomicU32Cell,
    pub cred_fsuid: AtomicU32Cell,
    pub cred_gid: AtomicU32Cell,
    pub cred_egid: AtomicU32Cell,
    pub cred_fsgid: AtomicU32Cell,
    pub cred_userns: AtomicU32Cell,
    pub cred_cap_eff: AtomicU64Cell,
    /// The identity of `cred` (Linux compares struct cred pointers): a new
    /// generation from NEXT_CRED_GEN at fork and at every change.
    pub cred_gen: AtomicU64Cell,
    /// Per-process mount-ns / pid-ns / chroot isolation state (avoids global distro fallback).
    pub ns_is_init_mnt: AtomicBoolCell,
    pub ns_is_init_pid: AtomicBoolCell,
    pub ns_is_all_init: AtomicBoolCell,
    pub posix_lock_bloom: AtomicU64Cell,
    pub has_chroot: AtomicBoolCell,
    pub umask: AtomicU32Cell,
}

#[derive(Clone, Copy)]
pub struct ChildRusage {
    pub minflt: u64,
    pub majflt: u64,
    pub inblock: u64,
    pub oublock: u64,
    pub nvcsw: u64,
    pub nivcsw: u64,
    pub maxrss_kb: u64,
}

impl ChildRusage {
    pub const fn zero() -> Self {
        ChildRusage { minflt: 0, majflt: 0, inblock: 0, oublock: 0, nvcsw: 0, nivcsw: 0, maxrss_kb: 0 }
    }
}

exec static P_SIGQ: LockClass = LockClass::new("proc.sigq");
exec static P_TIMERS: LockClass = LockClass::new("proc.timers");
exec static P_NS: LockClass = LockClass::new("process_nsproxy");
exec static P_LANDLOCK: LockClass = LockClass::new("proc.landlock");
exec static P_SELINUX: LockClass = LockClass::new("proc.selinux");
exec static T_SECCOMP: LockClass = LockClass::new("thread.seccomp");
exec static P_AIO: LockClass = LockClass::new("proc.aio");
exec static P_PRCTL: LockClass = LockClass::new("proc.prctl");
exec static P_RLIMITS: LockClass = LockClass::new("proc.rlimits");
exec static P_SCHED_DL: LockClass = LockClass::new("proc.sched_dl");
exec static P_ITIMER: LockClass = LockClass::new("proc.itimer");
exec static P_CRED: LockClass = LockClass::new("proc.cred");
exec static P_MM: LockClass = LockClass::new("proc.mm");
exec static P_FILES: LockClass = LockClass::new("proc.files");
exec static P_FS: LockClass = LockClass::new("proc.fs");
exec static P_SIGHAND: LockClass = LockClass::new("proc.sighand");
exec static P_PARENT: LockClass = LockClass::new("proc.parent");
exec static P_CHILDREN: LockClass = LockClass::new("proc.children");
exec static P_THREADS: LockClass = LockClass::new("proc.threads");
exec static P_COMM: LockClass = LockClass::new("proc.comm");
exec static P_CMDLINE: LockClass = LockClass::new("proc.cmdline");
exec static P_EXE: LockClass = LockClass::new("proc.exe");
exec static P_EXE_LOC: LockClass = LockClass::new("proc.exe_loc");
exec static P_VFORK_DONE: LockClass = LockClass::new("proc.vfork_done");
exec static P_STOP_WQ: LockClass = LockClass::new("proc.stop_wq");
exec static P_PTRACE_SI: LockClass = LockClass::new("proc.ptrace_siginfo");
exec static P_PTRACED: LockClass = LockClass::new("proc.ptraced");
exec static P_PTRACE_EXITS: LockClass = LockClass::new("proc.ptrace_exits");
exec static P_PTRACE_PENDING: LockClass = LockClass::new("proc.ptrace_pending");

/// A traced task's exit, kept for its tracer's wait(): the task's host tid,
/// its pid in the tracer's pid namespace, its process group, its wait status
/// and its uid.
#[derive(Clone, Copy)]
pub struct PtraceExit {
    pub tid: u32,
    pub vpid: u32,
    pub pgid: u32,
    pub status: i32,
    pub uid: u32,
}
exec static P_PTRACE_WQ: LockClass = LockClass::new("proc.ptrace_wq");
exec static T_ALTSTACK: LockClass = LockClass::new("thread.altstack");
exec static T_SIGQ: LockClass = LockClass::new("thread.sigq");
exec static T_SAVED_MASK: LockClass = LockClass::new("thread.saved_mask");
exec static T_COMM: LockClass = LockClass::new("thread.comm");
exec static T_OWN_CRED: LockClass = LockClass::new("thread.own_cred");
exec static T_FILES_OVR: LockClass = LockClass::new("thread.files_override");
exec static PROCS_CLASS: LockClass = LockClass::new("proc_table");
exec static TIDS_CLASS: LockClass = LockClass::new("tid_table");
exec static FILES_CLASS: LockClass = LockClass::new("files_struct");
exec static SIGHAND_CLASS: LockClass = LockClass::new("sighand");

pub exec static PROCS: SpinLock<BTreeMap<u32, Arc<Process>>> = SpinLock::new(&PROCS_CLASS, BTreeMap::new());
exec static KTHREAD_PROC_CLASS: LockClass = LockClass::new("kthread_proc");
pub(crate) exec static KTHREAD_PROC: SpinLock<BTreeMap<u64, Arc<Process>>> =
    SpinLock::new(&KTHREAD_PROC_CLASS, BTreeMap::new());
pub exec static TIDS: SpinLock<BTreeMap<u32, Arc<Thread>>> = SpinLock::new(&TIDS_CLASS, BTreeMap::new());
exec static NEXT_PID_CLASS: LockClass = LockClass::new("next_pid");
exec static NEXT_PID: SpinLock<u32> = SpinLock::new(&NEXT_PID_CLASS, 1);
exec static NEXT_PIDFD_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static NEXT_CRED_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
pub exec static PID_MAX: AtomicU32Cell = AtomicU32Cell::new(32768);
pub exec static TOTAL_FORKS: AtomicU64Cell = AtomicU64Cell::new(0);
/// kernel.threads-max once written; 0 until then (threads_max() gives the default).
pub exec static THREADS_MAX: AtomicU32Cell = AtomicU32Cell::new(0);

/// fork.c: MIN_THREADS bounds the boot default; MAX_THREADS (FUTEX_TID_MASK)
/// bounds both it and the sysctl.
pub const MIN_THREADS: u32 = 20;
pub const MAX_THREADS: u32 = 0x3fff_ffff;

/// sysctl_max_threads(): a write takes any value in [1, MAX_THREADS].
pub fn threads_max_in_range(v: u32) -> (r: bool)
    ensures r <==> (1 <= v && v <= MAX_THREADS),
{
    1 <= v && v <= MAX_THREADS
}

/// set_max_threads(): as many 16 KiB arm64 kernel stacks as fit in an eighth
/// of RAM, clamped to [MIN_THREADS, MAX_THREADS].
pub fn default_threads_max(total_kb: u64) -> (r: u32)
    ensures
        MIN_THREADS <= r && r <= MAX_THREADS,
        (MIN_THREADS as u64 <= total_kb / 128 && total_kb / 128 <= MAX_THREADS as u64) ==> r as u64 == total_kb / 128,
{
    let t = total_kb / 128;
    if t < MIN_THREADS as u64 {
        MIN_THREADS
    } else if t > MAX_THREADS as u64 {
        MAX_THREADS
    } else {
        t as u32
    }
}

/// The current kernel.threads-max: copy_process() refuses a task past it.
pub fn threads_max() -> (r: u32)
    ensures 1 <= r && r <= MAX_THREADS,
{
    let v = THREADS_MAX.load();
    if threads_max_in_range(v) {
        v
    } else {
        default_threads_max(crate::memory::total_kb() as u64)
    }
}

fn alloc_pid() -> Result<u32, i32> {
    let max_pid = clamp_pid_max(PID_MAX.load());
    let mut tried: u32 = 0;
    while tried < max_pid
        invariant 0 <= tried <= max_pid,
        decreases max_pid - tried,
    {
        let p = {
            let mut next = NEXT_PID.lock_irqsave();
            let (cur, nxt) = next_pid_step(*next, max_pid);
            *next = nxt;
            cur
        };
        let in_procs = PROCS.lock_irqsave().contains_key(&p);
        if !in_procs && !TIDS.lock_irqsave().contains_key(&p) {
            return Ok(p);
        }
        tried += 1;
    }
    Err(EAGAIN)
}

fn count_uid_tasks(ruid: u32) -> u64 {
    let procs = PROCS.lock_irqsave();
    let keys = vops::btree_keys(&*procs);
    let mut total: u64 = 0;
    let mut i: usize = 0;
    while i < keys.len()
        invariant 0 <= i <= keys@.len(),
        decreases keys@.len() - i,
    {
        if let Some(p) = procs.get(&keys[i]) {
            if p.cred_uid.load_relaxed() == ruid {
                let n = p.thread_count.load() as u64;
                total = total.saturating_add(if n > 0 { n } else { 1 });
            }
        }
        i += 1;
    }
    total
}

fn alloc_specific_pid(req: u32) -> Result<u32, i32> {
    let max_pid = clamp_pid_max(PID_MAX.load());
    if req == 0 || req >= max_pid {
        return Err(EINVAL);
    }
    if PROCS.lock_irqsave().contains_key(&req) || TIDS.lock_irqsave().contains_key(&req) {
        return Err(EEXIST);
    }
    Ok(req)
}

pub fn get_last_pid() -> u32 {
    let pns = crate::nsproxy::current().pid;
    if pns.id != 0 {
        return pns.get_last_pid();
    }
    let next = *NEXT_PID.lock_irqsave();
    next.saturating_sub(1)
}

pub fn set_last_pid(val: u32) -> Result<(), i32> {
    let max_pid = clamp_pid_max(PID_MAX.load());
    if val >= max_pid { return Err(EINVAL); }
    let pns = crate::nsproxy::current().pid;
    if pns.id != 0 {
        return pns.set_last_pid(val, max_pid);
    }
    let next = validate_set_last_pid(val, max_pid)?;
    *NEXT_PID.lock_irqsave() = next;
    Ok(())
}

pub(crate) exec static PAC_KEY_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);

impl Thread {
    pub fn task_get(&self) -> Option<Arc<Task>> {
        let id = self.task_id.load();
        if id == 0 {
            None
        } else {
            sched::find_task(id)
        }
    }

    pub fn fp_snapshot(&self) -> [u128; 33] {
        sched::thread_fp_snapshot(self)
    }

    pub fn fp_restore(&self, vals: &[u128; 33]) {
        sched::thread_fp_restore(self, vals);
    }

    /// Generate fresh random EL0 `FEAT_PAuth` keys (called on `execve`).
    pub fn reset_pac_keys(&self) {
        let mut kb = [0u8; 80];
        crate::random::fill(&mut kb);
        let mut i: usize = 0;
        while i < 10
            invariant 0 <= i <= 10,
            decreases 10 - i,
        {
            let o = i * 8;
            let w = vops::u64_from_le([
                kb[o], kb[o + 1], kb[o + 2], kb[o + 3],
                kb[o + 4], kb[o + 5], kb[o + 6], kb[o + 7],
            ]);
            self.pac_keys[i].store(w | 1u64);
            i += 1;
        }
        self.pac_key_id.store(PAC_KEY_SEQ.fetch_add(1));
    }

    /// Inherit parent EL0 `FEAT_PAuth` keys across `fork()` / `clone()`.
    pub fn copy_pac_keys_from(&self, parent: &Thread) {
        let mut i: usize = 0;
        while i < 10
            invariant 0 <= i <= 10,
            decreases 10 - i,
        {
            self.pac_keys[i].store(parent.pac_keys[i].load_relaxed());
            i += 1;
        }
        self.pac_key_id.store(parent.pac_key_id.load_relaxed());
    }

    fn drop_inner(&mut self) {
        if self.fp_addr != 0 {
            sched::free_thread_fp(self.fp_addr);
            self.fp_addr = 0;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Thread {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

/// The calling task's thread, if it has a user half.
impl Process {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn sync_cred_mirrors(&self, c: &crate::perm::Cred) {
        self.cred_uid.store_relaxed(c.uid);
        self.cred_euid.store_relaxed(c.euid);
        self.cred_fsuid.store_relaxed(c.fsuid);
        self.cred_gid.store_relaxed(c.gid);
        self.cred_egid.store_relaxed(c.egid);
        self.cred_fsgid.store_relaxed(c.fsgid);
        self.cred_userns.store(c.userns);
        self.cred_cap_eff.store_relaxed(c.cap_eff);
        self.cred_gen.store(NEXT_CRED_GEN.fetch_add(1));
    }

    pub fn cred(&self) -> crate::perm::Cred { *self.cred.lock_irqsave() }

    /// commit_creds() for thread `t` of this process (None: no thread, the
    /// process itself), with `g`, this process's cred lock, held.
    /// - The leader (or `force_leader`, for execve) changes `Process::cred`.
    ///   First, every thread in `others` that still follows the leader is
    ///   pinned to the old credentials, so only the caller changes.
    /// - Any other thread changes its own.
    /// `others` is a snapshot of `threads` taken before `g` (lock order); a
    /// thread made after it by a non-leader already has its own copy.
    pub fn commit_cred_locked(
        &self,
        g: &mut crate::perm::Cred,
        t: &Option<Arc<Thread>>,
        others: &Vec<Arc<Thread>>,
        nc: crate::perm::Cred,
        force_leader: bool,
    ) -> (to_process: bool)
        ensures
            force_leader ==> to_process,
            to_process ==> *final(g) == nc,
            !to_process ==> *final(g) == *old(g),
    {
        let (leader, self_tid) = match t {
            Some(th) => (force_leader || th.tid == self.pid, th.tid),
            None => (true, 0u32),
        };
        if leader {
            let old_c = *g;
            let old_gen = self.cred_gen.load();
            let mut i: usize = 0;
            while i < others.len()
                decreases others.len() - i,
            {
                let x = &others[i];
                if x.tid != self_tid && x.tid != self.pid {
                    let mut o = x.own_cred.lock_irqsave();
                    if o.is_none() {
                        x.own_cred_active.store(false);
                        x.own_cred_uid.store_relaxed(old_c.uid);
                        x.own_cred_euid.store_relaxed(old_c.euid);
                        x.own_cred_fsuid.store_relaxed(old_c.fsuid);
                        x.own_cred_egid.store_relaxed(old_c.egid);
                        x.own_cred_fsgid.store_relaxed(old_c.fsgid);
                        x.own_cred_userns.store_relaxed(old_c.userns);
                        x.own_cred_cap_eff.store_relaxed(old_c.cap_eff);
                        x.own_cred_gen.store(old_gen);
                        *o = Some(old_c);
                        x.own_cred_active.store(true);
                    }
                }
                i += 1;
            }
            if let Some(th) = t {
                let mut o = th.own_cred.lock_irqsave();
                th.own_cred_active.store(false);
                *o = None;
            }
            *g = nc;
            self.sync_cred_mirrors(&nc);
            true
        } else {
            if let Some(th) = t {
                let mut o = th.own_cred.lock_irqsave();
                th.own_cred_active.store(false);
                th.own_cred_uid.store_relaxed(nc.uid);
                th.own_cred_euid.store_relaxed(nc.euid);
                th.own_cred_fsuid.store_relaxed(nc.fsuid);
                th.own_cred_egid.store_relaxed(nc.egid);
                th.own_cred_fsgid.store_relaxed(nc.fsgid);
                th.own_cred_userns.store_relaxed(nc.userns);
                th.own_cred_cap_eff.store_relaxed(nc.cap_eff);
                th.own_cred_gen.store(NEXT_CRED_GEN.fetch_add(1));
                *o = Some(nc);
                th.own_cred_active.store(true);
            }
            false
        }
    }

    pub fn parent_proc(&self) -> Option<Arc<Process>> {
        let ppid = *self.parent.lock_irqsave();
        if ppid == 0 {
            None
        } else {
            find_process(ppid)
        }
    }

    /// CPU time of the whole process: the threads gone plus those running,
    /// read as one snapshot of acct_seq. Read apart, a thread that left
    /// threads before its runtime reached utime_ns was missing from both,
    /// and the clock fell by that thread's whole runtime.
    pub fn cpu_ns(&self) -> u64 {
        let mut total: u64 = self.utime_ns.load();
        let mut tries: u32 = 0;
        while tries < 1_000_000
            invariant
                tries <= 1_000_000,
            decreases 1_000_000 - tries,
        {
            let s1 = self.acct_seq.load();
            let ths = self.threads.lock_irqsave().clone();
            let mut live: u64 = 0;
            let mut i: usize = 0;
            while i < ths.len()
                invariant
                    0 <= i <= ths@.len(),
                decreases ths@.len() - i,
            {
                if let Some(k) = ths[i].task_get() {
                    live = live.saturating_add(k.runtime());
                }
                i += 1;
            }
            total = self.utime_ns.load().saturating_add(live);
            if (s1 & 1) == 0 && self.acct_seq.load() == s1 {
                return total;
            }
            tries += 1;
        }
        total
    }

    /// How long until the process's CPU clock, now at `cur`, can reach `at`.
    pub fn cpu_timer_delay(&self, at: u64, cur: u64) -> (delay: u64)
        ensures
            at <= cur ==> delay == 0,
            at > cur ==> delay >= 1_000_000,
    {
        // Threads can start while the timer waits, so every CPU counts, not
        // only as many as there are threads now.
        crate::signal::process_cpu_timer_delay_ns(at, cur, crate::smp::num_online() as u64)
    }

    pub fn refresh_maxrss(&self) -> u64 {
        let mm = self.mm.lock_irqsave().clone();
        let kb = (mm.lock().resident_pages() as u64).saturating_mul(4);
        self.maxrss_kb.fetch_max(kb);
        self.maxrss_kb.load()
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn current_thread() -> Option<Arc<Thread>> {
    sched::current_thread_fast()
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn current_process() -> Option<Arc<Process>> {
    if let Some(p) = sched::current_process_fast() {
        return Some(p);
    }
    let tid = sched::current().id;
    match KTHREAD_PROC.lock_irqsave().get(&tid) {
        Some(p) => Some(p.clone()),
        None => None,
    }
}

pub fn current_mm() -> Option<MmRef> {
    match current_process() {
        Some(p) => Some(p.mm.lock_irqsave().clone()),
        None => None,
    }
}

pub fn find_process(pid: u32) -> Option<Arc<Process>> {
    match PROCS.lock_irqsave().get(&pid) {
        Some(p) => Some(p.clone()),
        None => None,
    }
}

pub fn find_thread(tid: u32) -> Option<Arc<Thread>> {
    match TIDS.lock_irqsave().get(&tid) {
        Some(t) => Some(t.clone()),
        None => None,
    }
}

pub fn thread_files(t: &Thread) -> Shared<FilesTable> {
    if t.has_files_override.load_relaxed() {
        if let Some(ref f) = *t.files_override.lock_irqsave() {
            return f.clone();
        }
    }
    t.process.files.lock_irqsave().clone()
}

pub fn all_processes() -> Vec<Arc<Process>> {
    let g = PROCS.lock_irqsave();
    let mut out: Vec<Arc<Process>> = Vec::new();
    let pids = vfs::vops::btree_keys(&*g);
    let mut pi: usize = 0;
    while pi < pids.len()
        invariant 0 <= pi <= pids@.len(),
        decreases pids@.len() - pi,
    {
        if let Some(p) = g.get(&pids[pi]) {
            out.push(p.clone());
        }
        pi += 1;
    }
    out
}

pub fn tid_exists(id: u32) -> bool {
    let in_procs = PROCS.lock_irqsave().contains_key(&id);
    in_procs || TIDS.lock_irqsave().contains_key(&id)
}

fn new_process(pid: u32, mm: MmRef, files: Shared<FilesTable>, fs: FsCtx, parent: u32,
               sighand: Shared<SpinLock<[uapi::Sigaction; 65]>>, pgid: u32, sid: u32, cred: crate::perm::Cred,
               ns: crate::nsproxy::NsProxy) -> Arc<Process> {
    let _ = TOTAL_FORKS.fetch_add(1);
    let mm_id = Shared::id(&mm);
    let mm_ttbr0 = crate::usermm::root_of(&mm);
    let ns_is_init_mnt = ns.mnt.is_none();
    let ns_is_init_pid = ns.pid.id == 0;
    let ns_is_all_init = ns_is_init_mnt
        && ns.uts.id == 0
        && ns.ipc.id == 0
        && ns.net.id == 0
        && ns_is_init_pid
        && ns.pid_for_children.id == 0
        && ns.cgroup.id == 0
        && ns.user.id == 0
        && ns.time.id == 0
        && ns.time_for_children.id == 0;
    let files_init = files.clone();
    let fs_umask = fs.umask;
    let cred_gen0 = NEXT_CRED_GEN.fetch_add(1);
    Arc::new(Process {
        pid, mm: SpinLock::new(&P_MM, mm), mm_id: AtomicU64Cell::new(mm_id),
        mm_ttbr0: AtomicU64Cell::new(mm_ttbr0),
        vdso_base: AtomicU64Cell::new(0),
        files: SpinLock::new(&P_FILES, files),
        files_init,
        files_unshared: AtomicBoolCell::new(false),
        fs: SpinLock::new(&P_FS, fs), sighand: SpinLock::new(&P_SIGHAND, sighand),
        sighand_unshared: AtomicBoolCell::new(true),
        sig_caught_mask: AtomicU64Cell::new(0),
        pending: AtomicU64Cell::new(0), parent: SpinLock::new(&P_PARENT, parent),
        children: SpinLock::new(&P_CHILDREN, Vec::new()), threads: SpinLock::new(&P_THREADS, Vec::new()),
        thread_count: AtomicU32Cell::new(0),
        exit_status: AtomicI32Cell::new(0), zombie: AtomicBoolCell::new(false), exiting: AtomicBoolCell::new(false),
        mm_exiting: AtomicU32Cell::new(0),
        exec_tid: AtomicU32Cell::new(0),
        has_signalfd: AtomicBoolCell::new(false),
        signalfd_hub: Arc::new(crate::anon::PollHub::new()),
        child_wq: WaitQueue::new(), pgid: AtomicU32Cell::new(pgid), sid: AtomicU32Cell::new(sid),
        comm: SpinLock::new(&P_COMM, String::new()), cmdline: SpinLock::new(&P_CMDLINE, Vec::new()),
        arg_start: AtomicU64Cell::new(0), arg_end: AtomicU64Cell::new(0),
        env_start: AtomicU64Cell::new(0), env_end: AtomicU64Cell::new(0),
        exe: SpinLock::new(&P_EXE, String::new()), exe_loc: SpinLock::new(&P_EXE_LOC, None), start_ns: crate::time::now_ns(),
        utime_ns: AtomicU64Cell::new(0), acct_seq: AtomicU64Cell::new(0), cutime_ns: AtomicU64Cell::new(0),
        stime_ns: AtomicU64Cell::new(0), cstime_ns: AtomicU64Cell::new(0),
        rlimit_stack: AtomicU64Cell::new(crate::usermm::STACK_MAX), rlimit_as: AtomicU64Cell::new(u64::MAX), rlimit_nofile: AtomicU64Cell::new(NOFILE as u64),
        rlimit_fsize: AtomicU64Cell::new(u64::MAX),
        rlimit_cpu_soft: AtomicU64Cell::new(u64::MAX), rlimit_cpu_hard: AtomicU64Cell::new(u64::MAX), rlimit_cpu_sent: AtomicU64Cell::new(0), rlimit_cpu_run_ns: AtomicU64Cell::new(0),
        rlimits: SpinLock::new(&P_RLIMITS, default_rlimits()),
        personality: AtomicU32Cell::new(0), did_exec: AtomicBoolCell::new(false),
        sched_policy: AtomicU32Cell::new(0), sched_prio: AtomicI32Cell::new(0),
        sched_dl: SpinLock::new(&P_SCHED_DL, [0; 3]),
        uclamp_min: AtomicU32Cell::new(0),
        uclamp_max: AtomicU32Cell::new(sched::UCLAMP_MAX_VAL),
        cpu_affinity: AtomicU64Cell::new(crate::smp::online_mask()),
        vfork_done: SpinLock::new(&P_VFORK_DONE, None), stopped: AtomicBoolCell::new(false),
        stop_sig: AtomicU32Cell::new(0), stop_reported: AtomicBoolCell::new(false), continued: AtomicBoolCell::new(false),
        cont_seq: AtomicU64Cell::new(0),
        gstop_seq: AtomicU64Cell::new(0),
        stop_stamp: [AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0)],
        stop_wq: WaitQueue::with_class(&P_STOP_WQ),
        ptraced: SpinLock::new(&P_PTRACED, Vec::new()),
        ptrace_exits: SpinLock::new(&P_PTRACE_EXITS, Vec::new()),
        ptrace_pending: SpinLock::new(&P_PTRACE_PENDING, Vec::new()),
        leader_tracer: AtomicU32Cell::new(0),
        cred: SpinLock::new(&P_CRED, cred),
        cred_uid: AtomicU32Cell::new(cred.uid),
        cred_euid: AtomicU32Cell::new(cred.euid),
        cred_fsuid: AtomicU32Cell::new(cred.fsuid),
        cred_gid: AtomicU32Cell::new(cred.gid),
        cred_egid: AtomicU32Cell::new(cred.egid),
        cred_fsgid: AtomicU32Cell::new(cred.fsgid),
        cred_userns: AtomicU32Cell::new(cred.userns),
        cred_cap_eff: AtomicU64Cell::new(cred.cap_eff),
        cred_gen: AtomicU64Cell::new(cred_gen0),
        ns_is_init_mnt: AtomicBoolCell::new(ns_is_init_mnt),
        ns_is_init_pid: AtomicBoolCell::new(ns_is_init_pid),
        ns_is_all_init: AtomicBoolCell::new(ns_is_all_init),
        posix_lock_bloom: AtomicU64Cell::new(0),
        has_chroot: AtomicBoolCell::new(false), umask: AtomicU32Cell::new(fs_umask), itimers: SpinLock::new(&P_ITIMER, [(0, 0, 0); 3]), oom_score_adj: AtomicI32Cell::new(0), prctl: SpinLock::new(&P_PRCTL, BTreeMap::new()), sigq: SpinLock::new(&P_SIGQ, Vec::new()), timers: SpinLock::new(&P_TIMERS, BTreeMap::new()), timer_next_id: AtomicU32Cell::new(0), timer_seq: AtomicU64Cell::new(0), timer_restore_ids: AtomicBoolCell::new(false),
        ns: SpinLock::new(&P_NS, ns),
        landlock: SpinLock::new(&P_LANDLOCK, Vec::new()),
        selinux: SpinLock::new(&P_SELINUX, crate::selinux::ProcSecAttr::new()),
        aio: SpinLock::new(&P_AIO, BTreeMap::new()),
        pidfd_id: NEXT_PIDFD_ID.fetch_add(1),
        nice: AtomicI32Cell::new(0),
        ctty: AtomicU32Cell::new(0),
        exit_signal: AtomicU32Cell::new(crate::signal::SIGCHLD),
        maxrss_kb: AtomicU64Cell::new(0),
        cmaxrss_kb: AtomicU64Cell::new(0),
        fs_id: AtomicU64Cell::new(alloc_kcmp_id()),
        io_id: AtomicU64Cell::new(alloc_kcmp_id()),
        sysvsem_id: AtomicU64Cell::new(alloc_kcmp_id()),
        ioprio: AtomicU16Cell::new(0),
        cg_frozen: AtomicBoolCell::new(false),
        cg_v2_raw: AtomicU64Cell::new(0),
        cg_cpu_weight: AtomicU32Cell::new(0),
        cg_parked_threads: AtomicU32Cell::new(0),
        cg_cpu_throttle_until: AtomicU64Cell::new(0),
        cg_mem_high_over: AtomicU64Cell::new(0),
        cg_mem_high_limit: AtomicU64Cell::new(0),
        timerslack_ns: AtomicU64Cell::new(50_000),
        minflt: AtomicU64Cell::new(0),
        majflt: AtomicU64Cell::new(0),
        cminflt: AtomicU64Cell::new(0),
        cmajflt: AtomicU64Cell::new(0),
        nvcsw: AtomicU64Cell::new(0),
        nivcsw: AtomicU64Cell::new(0),
        cnvcsw: AtomicU64Cell::new(0),
        cnivcsw: AtomicU64Cell::new(0),
        inblock: AtomicU64Cell::new(0),
        oublock: AtomicU64Cell::new(0),
        cinblock: AtomicU64Cell::new(0),
        coublock: AtomicU64Cell::new(0),
        rchar: AtomicU64Cell::new(0),
        wchar: AtomicU64Cell::new(0),
        syscr: AtomicU64Cell::new(0),
        syscw: AtomicU64Cell::new(0),
        read_bytes: AtomicU64Cell::new(0),
        write_bytes: AtomicU64Cell::new(0),
        zram_refaults: AtomicU64Cell::new(0),
        zram_refault_ns: AtomicU64Cell::new(0),
    })
}

fn new_thread(tid: u32, p: Arc<Process>, sigmask: u64) -> Arc<Thread> {
    let init_comm = p.comm.lock_irqsave().clone();
    let init_nice = p.nice.load();
    let init_umin = p.uclamp_min.load();
    let init_umax = p.uclamp_max.load();
    let init_ioprio = p.ioprio.load();
    let fp_addr = sched::alloc_thread_fp();
    Arc::new(Thread {
        tid, process: p, task_id: AtomicU64Cell::new(0), fp_addr,
        tpidr: AtomicU64Cell::new(0), clear_child_tid: AtomicU64Cell::new(0), sigmask: AtomicU64Cell::new(sigmask),
        pending: AtomicU64Cell::new(0), altstack: SpinLock::new(&T_ALTSTACK, (0, 0, 2)), // SS_DISABLE
        has_altstack: AtomicBoolCell::new(false),
        saved_mask: SpinLock::new(&T_SAVED_MASK, None), has_saved_mask: AtomicBoolCell::new(false), fs_unshared: AtomicBoolCell::new(false), sigq: SpinLock::new(&T_SIGQ, Vec::new()),
        comm: SpinLock::new(&T_COMM, init_comm),
        sigwait_mask: AtomicU64Cell::new(0),
        nice: AtomicI32Cell::new(init_nice),
        uclamp_min: AtomicU32Cell::new(init_umin),
        uclamp_max: AtomicU32Cell::new(init_umax),
        ioprio: AtomicU16Cell::new(init_ioprio),
        robust_list_head: AtomicU64Cell::new(0),
        robust_list_len: AtomicU64Cell::new(24),
        pac_keys: [
            AtomicU64Cell::new(0x9e37_79b9_7f4a_7c15), AtomicU64Cell::new(0xbf58_476d_1ce4_e5b9),
            AtomicU64Cell::new(0x94d0_49bb_1331_11eb), AtomicU64Cell::new(0x2545_f491_4f6c_dd1d),
            AtomicU64Cell::new(0xd1b5_4a32_d192_ed03), AtomicU64Cell::new(0x8cb9_2baa_1956_3e05),
            AtomicU64Cell::new(0x632b_e59b_d9b4_e019), AtomicU64Cell::new(0xa076_1d64_78bd_642f),
            AtomicU64Cell::new(0xe703_7ed1_a0b4_28db), AtomicU64Cell::new(0x8ebc_6af0_9c88_c6e3),
        ],
        pac_key_id: AtomicU64Cell::new(0),
        fault_addr: AtomicU64Cell::new(0),
        fault_esr: AtomicU64Cell::new(0),
        ptracer_pid: AtomicU32Cell::new(0),
        ptrace_opts: AtomicU32Cell::new(0),
        ptrace_stopped: AtomicBoolCell::new(false),
        ptrace_interrupt: AtomicBoolCell::new(false),
        ptrace_stop_sig: AtomicU32Cell::new(0),
        ptrace_stop_reported: AtomicBoolCell::new(false),
        ptrace_resume_sig: AtomicU32Cell::new(0),
        ptrace_syscall: AtomicBoolCell::new(false),
        ptrace_siginfo: SpinLock::new(&P_PTRACE_SI, [0u8; 128]),
        ptrace_wq: WaitQueue::with_class(&P_PTRACE_WQ),
        ptrace_seized: AtomicBoolCell::new(false),
        gstop_trapped_seq: AtomicU64Cell::new(0),
        ptrace_no_siginfo: AtomicBoolCell::new(false),
        files_override: SpinLock::new(&T_FILES_OVR, None),
        has_files_override: AtomicBoolCell::new(false),
        exiting: AtomicBoolCell::new(false),
        rchar: AtomicU64Cell::new(0),
        wchar: AtomicU64Cell::new(0),
        syscr: AtomicU64Cell::new(0),
        syscw: AtomicU64Cell::new(0),
        killable_wait: AtomicBoolCell::new(false),
        own_cred: SpinLock::new(&T_OWN_CRED, None),
        own_cred_active: AtomicBoolCell::new(false),
        own_cred_uid: AtomicU32Cell::new(0),
        own_cred_euid: AtomicU32Cell::new(0),
        own_cred_fsuid: AtomicU32Cell::new(0),
        own_cred_egid: AtomicU32Cell::new(0),
        own_cred_fsgid: AtomicU32Cell::new(0),
        own_cred_userns: AtomicU32Cell::new(0),
        own_cred_cap_eff: AtomicU64Cell::new(0),
        own_cred_gen: AtomicU64Cell::new(0),
        seccomp_mode: AtomicU32Cell::new(0),
        seccomp_allow_bitmap: [
            AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
            AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
        ],
        seccomp_bitmap_ready: AtomicBoolCell::new(false),
        seccomp_filters: SpinLock::new(&T_SECCOMP, Arc::new(Vec::new())),
    })
}

// ---- becoming PID 1 ----------------------------------------------------------------

/// Turn the calling kernel thread into process 1 and exec `path`, with
/// fds 0-2 on the console -- kernel_init()'s run_init_process().
pub fn exec_init(path: &str, argv: &[&str], envp: &[&str]) -> i32 {
    let ns = crate::storage::ns();
    let mm = match Mm::new() { Some(m) => m, None => return -ENOMEM };
    let files = Shared::new(FilesTable::new());
    if let Ok(l) = ns.resolve(ns.root(), "/dev/console", true) {
        if let Ok(a) = ns.stat(l) {
            if let Some(node) = ns.chrdev(a.rdev) {
                let dev = node.as_dev();
                let f = File::new_with_path(Kind::Chr { dev, ns: ns.clone(), loc: l }, O_RDWR, Some(String::from("/dev/console")));
                let mut i: usize = 0;
                while i < 3
                    invariant
                        0 <= i <= 3,
                    decreases 3 - i,
                {
                    let _ = files.set(i, Fd { file: f.clone(), cloexec: false });
                    i += 1;
                }
            }
        }
    }
    let root = ns.root();
    let root_fs = ns.fs(root);
    root_fs.open_ref(root.ino);
    root_fs.open_ref(root.ino);
    let pid = match alloc_pid() {
        Ok(p) => p,
        Err(e) => {
            root_fs.release(root.ino);
            root_fs.release(root.ino);
            return if e > 0 { -e } else { -EINVAL };
        }
    };
    let p = new_process(pid, mm, files, FsCtx {
        cwd: root,
        root,
        cwd_pin: Some((root_fs.clone(), root.ino)),
        root_pin: Some((root_fs, root.ino)),
        umask: 0o022,
        failfs_root: false,
        failfs_cwd: false,
    },
                        0, Shared::new(SpinLock::new(&SIGHAND_CLASS, empty_sighand())), pid, pid, crate::perm::Cred::root(),
                        crate::nsproxy::NsProxy::init());
    let t = new_thread(pid, p.clone(), 0);
    p.threads.lock_irqsave().push(t.clone());
    p.thread_count.store(1);
    PROCS.lock_irqsave().insert(pid, p.clone());
    TIDS.lock_irqsave().insert(pid, t.clone());
    let me = sched::current_arc();
    sched::register_task(me.clone());
    t.task_id.store(me.id);
    me.set_thread(Some(t));
    let mut args: Vec<String> = Vec::new();
    let mut ai: usize = 0;
    while ai < argv.len()
        invariant
            0 <= ai <= argv@.len(),
        decreases argv@.len() - ai,
    {
        args.push(String::from(argv[ai]));
        ai += 1;
    }
    let mut env: Vec<String> = Vec::new();
    let mut ei: usize = 0;
    while ei < envp.len()
        invariant
            0 <= ei <= envp@.len(),
        decreases envp@.len() - ei,
    {
        env.push(String::from(envp[ei]));
        ei += 1;
    }
    // execve from a kernel thread: the frame goes at the top of our stack.
    let frame = sched::current().user_frame();
    let mut regs = uapi::PtRegs::default();
    match crate::elf::exec(&mut regs, path, &args, &env) {
        Ok(()) => {
            let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::WritePtRegs { frame, regs: &regs });
            crate::usermm::activate(Some(crate::usermm::root_of(&p.mm.lock_irqsave())));
            let mut kl = crate::console::KLine::new();
            kl.push_str("Run ");
            kl.push_str(path);
            kl.push_str(" as init process");
            kl.print_line();
            let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::StartUser { frame });
            crate::memory::fatal_halt("start_user returned")
        }
        Err(e) => e,
    }
}

// ---- fork / clone ------------------------------------------------------------------

pub const CLONE_VM: u64 = 0x100;
pub const CLONE_FS: u64 = 0x200;
pub const CLONE_FILES: u64 = 0x400;
pub const CLONE_SIGHAND: u64 = 0x800;
pub const CLONE_PTRACE: u64 = 0x2000;
pub const CLONE_VFORK: u64 = 0x4000;
pub const CLONE_PARENT: u64 = 0x8000;
pub const CLONE_THREAD: u64 = 0x10000;
pub const CLONE_SETTLS: u64 = 0x80000;
pub const CLONE_PARENT_SETTID: u64 = 0x100000;
pub const CLONE_CHILD_CLEARTID: u64 = 0x200000;
pub const CLONE_UNTRACED: u64 = 0x0080_0000;
pub const CLONE_CHILD_SETTID: u64 = 0x1000000;

/// unshare(CLONE_FILES): a private copy of the descriptor table.
pub fn unshare_files(p: &Arc<Process>) -> Result<(), i32> {
    let nr_open = crate::storage::NR_OPEN.load() as usize;
    if let Some(me) = current_thread() {
        if me.process.pid == p.pid {
            if p.thread_count.load() > 1 {
                let cur = thread_files(&me);
                let next = cur.clone_table_unshare(nr_open)?;
                let old_ovr = vops::mem_replace(&mut *me.files_override.lock_irqsave(), Some(next));
                me.has_files_override.store(true);
                if let Some(oft) = old_ovr {
                    let (dropped, _) = oft.release_owner_and_clear();
                    vops::drop_val(dropped);
                }
                return Ok(());
            } else if me.has_files_override.swap(false) {
                let old_ovr = vops::mem_replace(&mut *me.files_override.lock_irqsave(), None);
                let src = match old_ovr {
                    Some(ref oft) => oft.clone(),
                    None => p.files.lock_irqsave().clone(),
                };
                let next = src.clone_table_unshare(nr_open)?;
                p.files_unshared.store(true);
                let old = {
                    let mut pf = p.files.lock_irqsave();
                    let prev = pf.clone();
                    *pf = next;
                    prev
                };
                let (dropped, _) = old.release_owner_and_clear();
                vops::drop_val(dropped);
                if let Some(oft) = old_ovr {
                    let (d2, _) = oft.release_owner_and_clear();
                    vops::drop_val(d2);
                }
                return Ok(());
            }
        }
    }
    let cur = p.files.lock_irqsave().clone();
    let next = cur.clone_table_unshare(nr_open)?;
    p.files_unshared.store(true);
    let old = {
        let mut pf = p.files.lock_irqsave();
        let prev = pf.clone();
        *pf = next;
        prev
    };
    let (dropped, _) = old.release_owner_and_clear();
    vops::drop_val(dropped);
    Ok(())
}

/// `kernel_clone()`: returns the new task's id to the parent.
pub fn clone(regs: &uapi::PtRegs, flags: u64, stack: u64, ptid: u64, tls: u64, ctid: u64) -> Result<u32, i32> {
    clone_into(regs, flags, stack, ptid, tls, ctid, None)
}

pub fn clone_into(regs: &uapi::PtRegs, flags: u64, stack: u64, ptid: u64, tls: u64, ctid: u64, target_cg: Option<u64>) -> Result<u32, i32> {
    clone_into_tid(regs, flags, stack, ptid, tls, ctid, target_cg, Vec::new(), false, false)
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn clone_sighand(sh_ref: &Shared<SpinLock<[uapi::Sigaction; 65]>>) -> Shared<SpinLock<[uapi::Sigaction; 65]>> {
    let s = *sh_ref.lock_irqsave();
    Shared::new(SpinLock::new(&SIGHAND_CLASS, s))
}

pub fn clone_into_tid(regs: &uapi::PtRegs, flags: u64, stack: u64, ptid: u64, tls: u64, ctid: u64, target_cg: Option<u64>, req_tids: Vec<u32>, clear_sighand: bool, newtime: bool) -> Result<u32, i32> {
    let me = match current_thread() {
        Some(t) => t,
        None => return Err(EINVAL),
    };
    let p = me.process.clone();
    // copy_process(): threads share signal handlers, and handlers imply a shared VM
    if flags & (crate::nsproxy::CLONE_NEWNS | CLONE_FS) == (crate::nsproxy::CLONE_NEWNS | CLONE_FS) { return Err(EINVAL); }
    if flags & CLONE_THREAD != 0 && flags & CLONE_SIGHAND == 0 { return Err(EINVAL); }
    if flags & CLONE_SIGHAND != 0 && flags & CLONE_VM == 0 { return Err(EINVAL); }
    // copy_process(): an init (SIGNAL_UNKILLABLE) may not make siblings; they would never be reaped
    if flags & CLONE_PARENT != 0 {
        let my_pns = p.ns.lock_irqsave().pid.clone();
        if p.pid == 1 || my_pns.is_ns_init(p.pid) { return Err(EINVAL); }
    }
    crate::nsproxy::check_clone(flags)?;
    // copy_namespaces(): the child's namespaces and credentials, before anything is made
    let parent_pns = p.ns.lock_irqsave().pid.clone();
    let parent_time_id = p.ns.lock_irqsave().time.id;
    // copy_creds(): the new task starts with the calling thread's credentials.
    let my_cred = {
        let own = *me.own_cred.lock_irqsave();
        crate::perm::pick_cred(own, p.cred())
    };
    let (child_ns, child_cred) = if flags & CLONE_THREAD == 0 {
        // current_chrooted(): the VFS root outside the fs lock (it sleeps)
        let vroot = crate::storage::ns().root();
        let chrooted = p.fs.lock_irqsave().root != vroot;
        let old = p.ns.lock_irqsave().clone();
        crate::nsproxy::copy(if newtime { flags | crate::nsproxy::CLONE_NEWTIME } else { flags }, &old, &my_cred, chrooted, false)?
    } else {
        (p.ns.lock_irqsave().clone(), my_cred)
    };
    if child_ns.time.id != 0 {
        child_ns.time.freeze_and_init_vvar();
    }
    {
        // copy_process(): RLIMIT_NPROC counts against the new task's real uid.
        let ruid = my_cred.uid;
        let nproc_lim = p.rlimits.lock_irqsave()[image_proc::process::RLIMIT_NPROC as usize][0];
        let is_priv = crate::perm::has(crate::perm::CAP_SYS_ADMIN)
            || crate::perm::has(crate::perm::CAP_SYS_RESOURCE);
        if !is_priv && nproc_lim != u64::MAX {
            let cur_tasks = count_uid_tasks(ruid);
            if !image_proc::process::check_rlimit_nproc(cur_tasks, nproc_lim, is_priv) {
                return Err(EAGAIN);
            }
        }
    }
    // copy_process(): no task past kernel.threads-max, privileged or not.
    if TIDS.lock_irqsave().len() as u64 >= threads_max() as u64 {
        return Err(EAGAIN);
    }
    // alloc_pid(): set_tid holds at most one number per pid namespace level
    let tid_levels = (child_ns.pid.level as usize).saturating_add(1);
    if req_tids.len() > tid_levels {
        return Err(EINVAL);
    }
    if flags & CLONE_THREAD == 0 {
        crate::cgroup::try_fork_admit(p.pid, target_cg)?;
    }
    // a full list ends with the number in the root namespace, the host's
    let tid = if req_tids.len() == tid_levels {
        alloc_specific_pid(req_tids[tid_levels - 1])?
    } else {
        alloc_pid()?
    };
    let child_vpid = child_ns.pid.register_host_id(tid, req_tids.as_slice())?;
    let (proc_, new_proc) = if flags & CLONE_THREAD != 0 {
        (p.clone(), false)
    } else {
        let (mm, forked_rss_kb) = if flags & CLONE_VM != 0 {
            let m = p.mm.lock_irqsave().clone();
            (m, p.maxrss_kb.load_relaxed())
        } else {
            let cur = p.mm.lock_irqsave().clone();
            let g = cur.lock();
            let parent_rss = g.resident_pages();
            match g.fork() {
                Some(m) => {
                    vfs::vops::drop_val(g);
                    if child_ns.time.id != parent_time_id {
                        m.lock().set_timens_vvar(child_ns.time.vvar_page.clone());
                    }
                    (m, (parent_rss as u64).saturating_mul(4))
                }
                None => {
                    child_ns.pid.clone().unregister_host_id(tid);
                    return Err(ENOMEM);
                }
            }
        };
        let cur_files = thread_files(&me);
        let files = if flags & CLONE_FILES != 0 {
            cur_files.add_owner();
            cur_files
        } else {
            cur_files.clone_table()
        };
        let (fcwd, froot, cp, rp, fumask, ffr, ffc) = {
            let f = p.fs.lock_irqsave();
            let cp = match &f.cwd_pin {
                Some((cfs, cino)) => Some((cfs.clone(), *cino)),
                None => None,
            };
            let rp = match &f.root_pin {
                Some((rfs, rino)) => Some((rfs.clone(), *rino)),
                None => None,
            };
            (f.cwd, f.root, cp, rp, f.umask, f.failfs_root, f.failfs_cwd)
        };
        if let Some((ref cfs, cino)) = cp {
            cfs.open_ref(cino);
        }
        if let Some((ref rfs, rino)) = rp {
            rfs.open_ref(rino);
        }
        let fs = FsCtx { cwd: fcwd, root: froot, cwd_pin: cp, root_pin: rp, umask: fumask, failfs_root: ffr, failfs_cwd: ffc };
        let sighand = if flags & CLONE_SIGHAND != 0 {
            p.sighand_unshared.store(false);
            p.sighand.lock_irqsave().clone()
        } else if clear_sighand {
            let sh_ref = p.sighand.lock_irqsave().clone();
            let mut acts = *sh_ref.lock_irqsave();
            let mut si: usize = 0;
            while si < 65
                decreases 65 - si,
            {
                let mut a = acts[si];
                if a.sa_handler != image_proc::signal::SIG_IGN {
                    a.sa_handler = image_proc::signal::SIG_DFL;
                }
                a.sa_flags = 0;
                a.sa_restorer = 0;
                a.sa_mask = uapi::SigsetT { sig: [0u64; 1] };
                acts[si] = a;
                si += 1;
            }
            Shared::new(SpinLock::new(&SIGHAND_CLASS, acts))
        } else {
            let sh_ref = p.sighand.lock_irqsave().clone();
            clone_sighand(&sh_ref)
        };
        let parent_pid = if flags & CLONE_PARENT != 0 { *p.parent.lock_irqsave() } else { p.pid };
        let np = new_process(tid, mm, files, fs, parent_pid, sighand, p.pgid.load(), p.sid.load(), child_cred,
                             child_ns);
        if flags & CLONE_SIGHAND != 0 {
            np.sighand_unshared.store(false);
        }
        np.sig_caught_mask.store_relaxed(if clear_sighand { 0 } else { p.sig_caught_mask.load_relaxed() });
        np.vdso_base.store_relaxed(p.vdso_base.load_relaxed());
        np.exit_signal.store((flags & 0xff) as u32);
        np.has_chroot.store(p.has_chroot.load());
        np.maxrss_kb.store_relaxed(forked_rss_kb);
        // one lock at a time: parent and child fields share a class
        let comm = me.comm.lock_irqsave().clone();
        *np.comm.lock_irqsave() = comm;
        let cmdline = p.cmdline.lock_irqsave().clone();
        *np.cmdline.lock_irqsave() = cmdline;
        np.arg_start.store_relaxed(p.arg_start.load_relaxed());
        np.arg_end.store_relaxed(p.arg_end.load_relaxed());
        np.env_start.store_relaxed(p.env_start.load_relaxed());
        np.env_end.store_relaxed(p.env_end.load_relaxed());
        let exe = p.exe.lock_irqsave().clone();
        *np.exe.lock_irqsave() = exe;
        let exe_loc = *p.exe_loc.lock_irqsave();
        *np.exe_loc.lock_irqsave() = exe_loc;
        let se = {
            let g = p.selinux.lock_irqsave();
            crate::selinux::ProcSecAttr {
                current: g.current.clone(),
                exec: String::new(),
                fscreate: String::new(),
                sockcreate: String::new(),
                keycreate: String::new(),
                prev: g.prev.clone(),
            }
        };
        *np.selinux.lock_irqsave() = se;
        np.rlimit_stack.store(p.rlimit_stack.load());
        np.rlimit_as.store(p.rlimit_as.load());
        np.rlimit_nofile.store(p.rlimit_nofile.load());
        np.rlimit_fsize.store(p.rlimit_fsize.load());
        np.rlimit_cpu_soft.store(p.rlimit_cpu_soft.load());
        np.rlimit_cpu_hard.store(p.rlimit_cpu_hard.load());
        let rl = *p.rlimits.lock_irqsave();
        *np.rlimits.lock_irqsave() = rl;
        np.personality.store(p.personality.load());
        np.cpu_affinity.store(p.cpu_affinity.load());
        np.oom_score_adj.store(p.oom_score_adj.load());
        np.ioprio.store(me.ioprio.load());
        let p_nice = p.nice.load();
        let pol = p.sched_policy.load();
        if pol & 0x4000_0000 != 0 {
            np.sched_policy.store(0);
            np.sched_prio.store(0);
            np.nice.store(if p_nice > 0 { p_nice } else { 0 });
            np.uclamp_min.store(0);
            np.uclamp_max.store(sched::UCLAMP_MAX_VAL);
        } else {
            np.sched_policy.store(pol);
            np.sched_prio.store(p.sched_prio.load());
            if (pol & 0x3fff_ffff) == sched::SCHED_DEADLINE {
                let dl = *p.sched_dl.lock_irqsave();
                *np.sched_dl.lock_irqsave() = dl;
            }
            np.nice.store(p_nice);
            np.uclamp_min.store(p.uclamp_min.load());
            np.uclamp_max.store(p.uclamp_max.load());
        }
        np.ctty.store(p.ctty.load());
        np.has_signalfd.store(p.has_signalfd.load());
        let mut pr = p.prctl.lock_irqsave().clone();
        pr.remove(&1);
        pr.remove(&36);
        let cur_slack = match pr.get(&29) {
            Some(v) => *v,
            None => 50_000,
        };
        pr.insert(29, cur_slack);
        pr.insert(0x10029, cur_slack);
        *np.prctl.lock_irqsave() = pr;
        np.timerslack_ns.store(cur_slack);
        if crate::landlock::is_active() {
            let ll = p.landlock.lock_irqsave().clone();
            *np.landlock.lock_irqsave() = ll;
        }
        if flags & CLONE_FS != 0 { np.fs_id.store(p.fs_id.load()); }
        if flags & 0x8000_0000 != 0 { np.io_id.store(p.io_id.load()); }
        if flags & crate::nsproxy::CLONE_SYSVSEM != 0 { np.sysvsem_id.store(p.sysvsem_id.load()); }
        if parent_pid != 0 {
            if let Some(pp) = find_process(parent_pid) {
                pp.children.lock_irqsave().push(np.clone());
            }
        }
        PROCS.lock_irqsave().insert(tid, np.clone());
        crate::numa_mm::on_fork_inherit(p.pid, tid);
        crate::cgroup::on_fork(p.pid, tid);
        if let Some(cg) = target_cg { crate::cgroup::move_pid(tid, cg); }
        (np, true)
    };
    let cur_comm = me.comm.lock_irqsave().clone();
    let t = new_thread(tid, proc_.clone(), me.sigmask.load());
    *t.comm.lock_irqsave() = cur_comm;
    if !new_proc && me.tid != p.pid {
        // A thread made by a non-leader keeps a copy of its creator's credentials,
        // the same struct cred (copy_creds() with CLONE_THREAD): same generation.
        let creator_gen = if me.own_cred_active.load() { me.own_cred_gen.load() } else { p.cred_gen.load() };
        let mut g = proc_.cred.lock_irqsave();
        let _ = proc_.commit_cred_locked(&mut *g, &Some(t.clone()), &Vec::new(), child_cred, false);
        t.own_cred_gen.store(creator_gen);
    }
    crate::keys::on_clone(p.pid, proc_.pid, tid, new_proc);
    if (flags & (CLONE_VM | CLONE_VFORK)) != CLONE_VM && me.has_altstack.load() {
        let ss = *me.altstack.lock_irqsave();
        *t.altstack.lock_irqsave() = ss;
        t.has_altstack.store(true);
    }
    if !new_proc {
        t.nice.store(me.nice.load());
        if (flags & CLONE_FILES) == 0 {
            let priv_ft = thread_files(&me).clone_table();
            *t.files_override.lock_irqsave() = Some(priv_ft);
            t.has_files_override.store(true);
        } else if me.has_files_override.load_relaxed() {
            let shared_ovr = thread_files(&me);
            shared_ovr.add_owner();
            *t.files_override.lock_irqsave() = Some(shared_ovr);
            t.has_files_override.store(true);
        }
    }
    crate::sched::save_fp_now(&me);
    t.fp_restore(&me.fp_snapshot());
    let tpidr_val = if flags & CLONE_SETTLS != 0 { tls } else { crate::sched::read_tpidr_el0() };
    t.tpidr.store(tpidr_val);
    t.copy_pac_keys_from(&me);
    if flags & CLONE_CHILD_CLEARTID != 0 { t.clear_child_tid.store(ctid); }
    if new_proc {
        // copy_seccomp() for a new process: under the creator's thread list
        // lock, which a sibling's TSYNC holds, so the child gets the chain,
        // bitmap and mode from before that sync or from after it, not a mix.
        let pths = p.threads.lock_irqsave();
        let smode = me.seccomp_mode.load();
        if smode != 0 {
            let sf = me.seccomp_filters.lock_irqsave().clone();
            *t.seccomp_filters.lock_irqsave() = sf;
            let mut sbi: usize = 0;
            while sbi < 8
                invariant 0 <= sbi <= 8,
                decreases 8 - sbi,
            {
                t.seccomp_allow_bitmap[sbi].store(me.seccomp_allow_bitmap[sbi].load());
                sbi += 1;
            }
            t.seccomp_bitmap_ready.store(me.seccomp_bitmap_ready.load());
            t.seccomp_mode.store(smode);
        }
        vfs::vops::drop_val(pths);
    }
    {
        let mut ths = proc_.threads.lock_irqsave();
        if !new_proc && proc_.exiting.load() {
            vfs::vops::drop_val(ths);
            proc_.ns.lock_irqsave().pid.clone().unregister_host_id(tid);
            return Err(crate::signal::ERESTARTNOINTR);
        }
        if !new_proc {
            // copy_seccomp() for a thread: under the thread list lock, which
            // TSYNC holds, so a thread made while a sibling syncs either is
            // synced or copies the synced chain.
            let smode = me.seccomp_mode.load();
            if smode != 0 {
                let sf = me.seccomp_filters.lock_irqsave().clone();
                *t.seccomp_filters.lock_irqsave() = sf;
                let mut sbi: usize = 0;
                while sbi < 8
                    invariant 0 <= sbi <= 8,
                    decreases 8 - sbi,
                {
                    t.seccomp_allow_bitmap[sbi].store(me.seccomp_allow_bitmap[sbi].load());
                    sbi += 1;
                }
                t.seccomp_bitmap_ready.store(me.seccomp_bitmap_ready.load());
                t.seccomp_mode.store(smode);
            }
        }
        ths.push(t.clone());
        proc_.thread_count.store(ths.len() as u32);
    }
    TIDS.lock_irqsave().insert(tid, t.clone());
    // the child's registers: the parent's, returning 0, on its own stack
    let mut cregs = *regs;
    cregs.user_regs.regs[0] = 0;
    if stack != 0 { cregs.user_regs.sp = stack; }
    if flags & CLONE_PARENT_SETTID != 0 {
        let pv = parent_pns.vpid_of(tid);
        let _ = crate::uaccess::write_val(ptid, &pv);
    }
    let child_mm = proc_.mm.lock_irqsave().clone();
    if flags & CLONE_CHILD_SETTID != 0 {
        // Write directly into the child's address space without switching TTBR0:
        // switching TTBR0 while current_mm() still points to the parent causes an
        // infinite EL1 data abort loop when `ctid` is CoW read-only after fork().
        let vpid_bytes = vops::u32_to_le(child_vpid);
        let _ = child_mm.lock().write_bytes_user(ctid, &vpid_bytes);
    }
    let vfork = if flags & CLONE_VFORK != 0 {
        let c = Arc::new(sched::Completion::new());
        *proc_.vfork_done.lock_irqsave() = Some(c.clone());
        Some(c)
    } else { None };
    let tracer_pid = me.ptracer_pid.load();
    let ptrace_opts = me.ptrace_opts.load();
    let is_vfork_ev = (flags & CLONE_VFORK) != 0;
    let is_clone_ev = !is_vfork_ev && ((flags & CLONE_THREAD) != 0 || (flags & 0xff) != (crate::signal::SIGCHLD as u64));
    let ptrace_ev: u32 = if tracer_pid != 0 && (flags & CLONE_UNTRACED) == 0 {
        if is_vfork_ev {
            if (ptrace_opts & crate::ptrace::PTRACE_O_TRACEVFORK) != 0 { crate::ptrace::PTRACE_EVENT_VFORK } else { 0 }
        } else if is_clone_ev {
            if (ptrace_opts & crate::ptrace::PTRACE_O_TRACECLONE) != 0 { crate::ptrace::PTRACE_EVENT_CLONE } else { 0 }
        } else {
            if (ptrace_opts & crate::ptrace::PTRACE_O_TRACEFORK) != 0 { crate::ptrace::PTRACE_EVENT_FORK } else { 0 }
        }
    } else {
        0
    };
    let auto_trace = tracer_pid != 0
        && (flags & CLONE_UNTRACED) == 0
        && (ptrace_ev != 0 || (flags & CLONE_PTRACE) != 0);
    if auto_trace {
        if let Some(tracer) = find_process(tracer_pid) {
            let seized = me.ptrace_seized.load();
            t.ptracer_pid.store(tracer_pid);
            t.ptrace_opts.store(ptrace_opts);
            t.ptrace_seized.store(seized);
            {
                let mut pts_g = tracer.ptraced.lock_irqsave();
                let pts = pts_g.borrow_mut();
                let mut has_t = false;
                let mut pi: usize = 0;
                while pi < pts.len()
                    invariant 0 <= pi <= pts@.len(),
                    decreases pts@.len() - pi,
                {
                    if pts[pi] == t.tid {
                        has_t = true;
                        break;
                    }
                    pi += 1;
                }
                if !has_t {
                    pts.push(t.tid);
                }
            }
            if seized {
                t.ptrace_interrupt.store(true);
            } else {
                crate::signal::send_thread(&t, crate::signal::SIGSTOP);
            }
        }
    }
    let task = match sched::spawn_user(t.clone(), cregs) {
        Ok(tk) => tk,
        Err(e) => {
            TIDS.lock_irqsave().remove(&tid);
            {
                let mut ths_g = proc_.threads.lock_irqsave();
                let ths = ths_g.borrow_mut();
                let mut ti: usize = 0;
                while ti < ths.len()
                    invariant 0 <= ti <= ths@.len(),
                    decreases ths@.len() - ti,
                {
                    if ths[ti].tid == tid {
                        ths.remove(ti);
                        break;
                    }
                    ti += 1;
                }
                proc_.thread_count.store(ths.len() as u32);
            }
            if t.has_files_override.swap(false) {
                let ovr = vops::mem_replace(&mut *t.files_override.lock_irqsave(), None);
                vfs::vops::drop_val(ovr);
            }
            if auto_trace {
                if let Some(tracer) = find_process(tracer_pid) {
                    let mut pts_g = tracer.ptraced.lock_irqsave();
                    let pts = pts_g.borrow_mut();
                    let mut pi: usize = 0;
                    while pi < pts.len()
                        invariant 0 <= pi <= pts@.len(),
                        decreases pts@.len() - pi,
                    {
                        if pts[pi] == tid {
                            pts.remove(pi);
                            break;
                        }
                        pi += 1;
                    }
                }
            }
            proc_.ns.lock_irqsave().pid.clone().unregister_host_id(tid);
            crate::cgroup::on_thread_exit(tid);
            crate::keys::drop_task_bindings(proc_.pid, tid, new_proc, new_proc);
            if new_proc {
                let parent_pid = *proc_.parent.lock_irqsave();
                if parent_pid != 0 {
                    if let Some(pp) = find_process(parent_pid) {
                        let mut ch_g = pp.children.lock_irqsave();
                        let ch = ch_g.borrow_mut();
                        let mut ci: usize = 0;
                        while ci < ch.len()
                            invariant 0 <= ci <= ch@.len(),
                            decreases ch@.len() - ci,
                        {
                            if ch[ci].pid == tid {
                                ch.remove(ci);
                                break;
                            }
                            ci += 1;
                        }
                    }
                }
                PROCS.lock_irqsave().remove(&tid);
                crate::numa_mm::on_process_exit(tid);
                crate::cgroup::on_exit(tid);
            }
            return Err(e);
        }
    };
    t.task_id.store(task.id);
    if !new_proc && proc_.exiting.load() {
        crate::signal::send_thread(&t, crate::signal::SIGKILL);
    }
    let _ = new_proc;
    if ptrace_ev == crate::ptrace::PTRACE_EVENT_VFORK {
        let ev_vpid = match find_process(tracer_pid) {
            Some(tr) => tr.ns.lock_irqsave().pid.vpid_of(tid),
            None => child_vpid,
        };
        crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_VFORK, ev_vpid as u64, None);
    }
    if let Some(c) = vfork { c.wait(); }
    Ok(tid)
}

/// Promote a non-leader execing thread to become the thread group leader (`tid == p.pid`).
pub fn promote_to_leader(p: &Arc<Process>, me: &Arc<Thread>) -> Arc<Thread> {
    if me.tid == p.pid {
        return me.clone();
    }
    // de_thread(): the old leader, traced by another task, is released
    // silently; its tracer gets no exit report for it, only a wake-up. Drop
    // the report deferred to a zombie that will not come, and the tracer's
    // note for it. (exec waits for mm_exiting to reach 0, so the old leader
    // is past its ptrace exit block here.)
    let lt = p.leader_tracer.swap(0);
    if lt != 0 {
        if let Some(tracer) = find_process(lt) {
            vec_remove_pending_tid(&mut *tracer.ptrace_pending.lock_irqsave(), p.pid);
            tracer.child_wq.wake_all();
        }
    }
    let old_tid = me.tid;
    let leader = new_thread(p.pid, p.clone(), me.sigmask.load());
    let me_own = *me.own_cred.lock_irqsave();
    if let Some(c) = me_own {
        let mut g = p.cred.lock_irqsave();
        let _ = p.commit_cred_locked(&mut *g, &Some(leader.clone()), &Vec::new(), c, true);
    }
    leader.task_id.store(me.task_id.load());
    leader.pending.store(me.pending.load());
    let sigq = me.sigq.lock_irqsave().clone();
    *leader.sigq.lock_irqsave() = sigq;
    leader.nice.store(me.nice.load());
    leader.ioprio.store(me.ioprio.load());
    // seccomp survives exec: the thread that becomes the leader keeps its mode
    // and filters.
    let smode = me.seccomp_mode.load();
    if smode != 0 {
        let sf = me.seccomp_filters.lock_irqsave().clone();
        *leader.seccomp_filters.lock_irqsave() = sf;
        let mut sbi: usize = 0;
        while sbi < 8
            invariant 0 <= sbi <= 8,
            decreases 8 - sbi,
        {
            leader.seccomp_allow_bitmap[sbi].store(me.seccomp_allow_bitmap[sbi].load());
            sbi += 1;
        }
        leader.seccomp_bitmap_ready.store(me.seccomp_bitmap_ready.load());
        leader.seccomp_mode.store(smode);
    }
    let tpid = me.ptracer_pid.swap(0);
    if tpid != 0 {
        leader.ptracer_pid.store(tpid);
        leader.ptrace_opts.store(me.ptrace_opts.load());
        leader.ptrace_syscall.store(me.ptrace_syscall.load());
        leader.ptrace_seized.store(me.ptrace_seized.swap(false));
    }
    if me.has_files_override.swap(false) {
        let ovr = vops::mem_replace(&mut *me.files_override.lock_irqsave(), None);
        if let Some(oft) = ovr {
            *leader.files_override.lock_irqsave() = Some(oft);
            leader.has_files_override.store(true);
        }
    }
    {
        let mut tids = TIDS.lock_irqsave();
        tids.borrow_mut().insert(p.pid, leader.clone());
        tids.borrow_mut().remove(&old_tid);
    }
    {
        let mut ths = p.threads.lock_irqsave();
        let mut next: Vec<Arc<Thread>> = Vec::new();
        next.push(leader.clone());
        *ths.borrow_mut() = next;
        p.thread_count.store(1);
    }
    sched::preempt_disable();
    sched::current_arc().set_thread(Some(leader.clone()));
    sched::preempt_enable();
    if tpid != 0 {
        if let Some(tracer) = find_process(tpid) {
            let mut pts = tracer.ptraced.lock_irqsave();
            let pv = pts.borrow_mut();
            let mut idx: usize = 0;
            while idx < pv.len()
                invariant 0 <= idx <= pv@.len(),
                decreases pv@.len() - idx,
            {
                if pv[idx] == old_tid {
                    pv[idx] = p.pid;
                }
                idx += 1;
            }
        }
    }
    let pns = p.ns.lock_irqsave().pid.clone();
    pns.unregister_host_id(old_tid);
    leader
}

/// The vfork parent may continue: the child exec'd or exited.
pub fn vfork_release(p: &Process) {
    if let Some(c) = p.vfork_done.lock_irqsave().take() { c.complete(); }
}

// ---- exit and wait ------------------------------------------------------------------

fn vec_remove_u32(v: &mut Vec<u32>, target: u32) {
    let mut kept: Vec<u32> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] != target {
            kept.push(v[i]);
        }
        i += 1;
    }
    *v = kept;
}

/// Drop the `ptrace_pending` notes for `tid` (the low 32 bits of each).
fn vec_remove_pending_tid(v: &mut Vec<u64>, tid: u32)
    ensures
        final(v)@.len() <= old(v)@.len(),
        forall|i: int| 0 <= i < final(v)@.len() ==> (#[trigger] final(v)@[i] & 0xffff_ffffu64) != (tid as u64),
{
    let mut kept: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            v@ == old(v)@,
            kept@.len() <= i,
            forall|j: int| 0 <= j < kept@.len() ==> (#[trigger] kept@[j] & 0xffff_ffffu64) != (tid as u64),
        decreases v@.len() - i,
    {
        let x = v[i];
        if (x & 0xffff_ffffu64) != (tid as u64) {
            kept.push(x);
        }
        i += 1;
    }
    *v = kept;
}

fn vec_remove_proc_by_pid(v: &mut Vec<Arc<Process>>, pid: u32) {
    let mut kept: Vec<Arc<Process>> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].pid != pid {
            kept.push(v[i].clone());
        }
        i += 1;
    }
    *v = kept;
}

fn vec_has_proc_pid(v: &[Arc<Process>], pid: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].pid == pid {
            return true;
        }
        i += 1;
    }
    false
}

/// A thread leaves: `do_exit()`. The last thread out takes the process
/// with it -- files, memory -- and leaves a zombie for the parent.
#[verifier::exec_allows_no_decreases_clause]
pub fn exit_thread(code: i32, group: bool) -> ! {
    let t = match current_thread() {
        Some(th) => th,
        None => crate::memory::fatal_halt("exit from a kernel thread"),
    };
    let p = t.process.clone();
    let mut kill_peers: Vec<Arc<Thread>> = Vec::new();
    if group {
        let ths = p.threads.lock_irqsave();
        if !p.exiting.swap(true) {
            p.exit_status.store(code);
            // do_group_exit(): signal->flags = SIGNAL_GROUP_EXIT, which ends
            // the group stop's SIGNAL_STOP_STOPPED. A process its tracer
            // resumed out of a group stop is no longer stopped once it exits:
            // kill_orphaned_pgrp() does not count it, and nothing reports it.
            p.stopped.store(false);
            let thr = ths.borrow();
            let mut ti: usize = 0;
            while ti < thr.len()
                invariant 0 <= ti <= thr@.len(),
                decreases thr@.len() - ti,
            {
                if thr[ti].tid != t.tid {
                    kill_peers.push(thr[ti].clone());
                }
                ti += 1;
            }
        }
    } else {
        let ths = p.threads.lock_irqsave();
        if !p.exiting.load() && ths.borrow().len() == 1 {
            p.exit_status.store(code);
            p.exiting.store(true);
        }
    }
    let mut ki: usize = 0;
    while ki < kill_peers.len()
        invariant 0 <= ki <= kill_peers@.len(),
        decreases kill_peers@.len() - ki,
    {
        crate::signal::send_thread(&kill_peers[ki], crate::signal::SIGKILL);
        ki += 1;
    }
    // do_exit()'s order: the PTRACE_EVENT_EXIT stop, PF_EXITING, the robust
    // list (futex_exit_release()), then clear_child_tid (mm_release()). A
    // joiner that returns finds the thread past all of them.
    crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_EXIT, code as u64, None);
    t.exiting.store(true);
    let rhead = t.robust_list_head.swap(0);
    let rlen = t.robust_list_len.swap(0);
    crate::futex::exit_robust_list(t.tid, rhead, rlen);
    // clear_child_tid: zero it and wake a futex waiter (pthread_join)
    let ctid = t.clear_child_tid.swap(0);
    if ctid != 0 {
        let _ = crate::uaccess::write_val(ctid, &0u32);
        crate::futex::wake_unverified(ctid, 1, false);
    }
    p.mm_exiting.fetch_add(1);
    let tr = t.rchar.load_relaxed();
    if tr != 0 { let _ = p.rchar.fetch_add(tr); }
    let tw = t.wchar.load_relaxed();
    if tw != 0 { let _ = p.wchar.fetch_add(tw); }
    let tsr = t.syscr.load_relaxed();
    if tsr != 0 { let _ = p.syscr.fetch_add(tsr); }
    let tsw = t.syscw.load_relaxed();
    if tsw != 0 { let _ = p.syscw.fetch_add(tsw); }
    // __exit_signal(): the thread's runtime moves into utime_ns as it leaves
    // threads, in one acct_seq section, so cpu_ns() counts it once. The time
    // it runs from here to the end of exit is added below.
    let (last, rt0) = {
        let mut th = p.threads.lock_irqsave();
        p.acct_seq.fetch_add(1);
        let r0 = sched::current().runtime();
        p.utime_ns.fetch_add(r0);
        let lst = if th.borrow().len() == 1 && th.borrow()[0].tid == t.tid {
            th.borrow_mut().clear();
            p.thread_count.store(0);
            true
        } else {
            let mut kept: Vec<Arc<Thread>> = Vec::new();
            {
                let thr = th.borrow();
                let mut i: usize = 0;
                while i < thr.len()
                    invariant
                        0 <= i <= thr@.len(),
                {
                    if thr[i].tid != t.tid {
                        kept.push(thr[i].clone());
                    }
                    i += 1;
                }
            }
            let empty = kept.is_empty();
            let cnt = kept.len() as u32;
            *th.borrow_mut() = kept;
            p.thread_count.store(cnt);
            empty
        };
        p.acct_seq.fetch_add(1);
        (lst, r0)
    };
    // The tracer's wait() must not find this thread gone before its exit
    // report is queued: note it on the tracer before it leaves TIDS. The note
    // goes once the report is queued, below, or at the zombie for a leader
    // traced by another task.
    let pend_tracer_pid = t.ptracer_pid.load();
    let mut pend_tracer: Option<Arc<Process>> = None;
    if pend_tracer_pid != 0 {
        let rp = *p.parent.lock_irqsave();
        if crate::ptrace::ptrace_exit_report(t.tid == p.pid, rp == pend_tracer_pid) != crate::ptrace::PTRACE_EXIT_NONE {
            if let Some(tr) = find_process(pend_tracer_pid) {
                let key: u64 = ((p.pgid.load() as u64) << 32u64) | (t.tid as u64);
                tr.ptrace_pending.lock_irqsave().push(key);
                pend_tracer = Some(tr);
            }
        }
    }
    let mut pend_deferred = false;
    TIDS.lock_irqsave().remove(&t.tid);
    // pidfs_exit(): a thread that is not the leader leaves its exit record on
    // its thread pidfds (the leader's comes with the process's). A thread
    // killed by a group exit reports the group's code.
    if t.tid != p.pid {
        crate::anon::record_pidfd_exit(&p, Some((&*t, if group { p.exit_status.load() } else { code })));
    }
    // seccomp_filter_release(): the thread is done with its filters.
    crate::seccomp::release_filters(&*t);
    let old_tracer = t.ptracer_pid.swap(0);
    t.ptrace_opts.store(0);
    if old_tracer != 0 {
        if let Some(tracer) = find_process(old_tracer) {
            // exit_notify(): the tracer hears of the exit first. The report
            // goes on its list before the thread leaves `ptraced`, so its
            // wait() never sees neither.
            let real_parent = *p.parent.lock_irqsave();
            let how = crate::ptrace::ptrace_exit_report(t.tid == p.pid, real_parent == old_tracer);
            if how == crate::ptrace::PTRACE_EXIT_NOW {
                let status = if group || p.exiting.load() { p.exit_status.load() } else { code };
                let uid = p.cred().uid;
                let vpid = tracer.ns.lock_irqsave().pid.vpid_of(t.tid);
                tracer.ptrace_exits.lock_irqsave().push(PtraceExit { tid: t.tid, vpid, pgid: p.pgid.load(), status, uid });
                crate::signal::send_process_info(&tracer, crate::signal::SIGCHLD, crate::signal::chld_info(t.tid, uid, status, 0));
            } else if how == crate::ptrace::PTRACE_EXIT_AT_ZOMBIE {
                p.leader_tracer.store(old_tracer);
                pend_deferred = old_tracer == pend_tracer_pid;
            }
            vec_remove_u32(&mut *tracer.ptraced.lock_irqsave(), t.tid);
            tracer.child_wq.wake_all();
        }
    }
    if let Some(tr) = pend_tracer {
        if !pend_deferred {
            vec_remove_pending_tid(&mut *tr.ptrace_pending.lock_irqsave(), t.tid);
            tr.child_wq.wake_all();
        }
    }
    crate::ptrace::clear_thread_meta(t.tid);
    if t.has_files_override.swap(false) {
        let ovr = vops::mem_replace(&mut *t.files_override.lock_irqsave(), None);
        if let Some(oft) = ovr {
            let (dropped_ovr, _) = oft.release_owner_and_clear();
            vops::drop_val(dropped_ovr);
        }
    }
    vfork_release(&p);
    let pns = p.ns.lock_irqsave().pid.clone();
    if !last {
        if t.tid != p.pid {
            pns.unregister_host_id(t.tid);
        }
        crate::cgroup::on_thread_exit(t.tid);
        crate::keys::drop_task_bindings(p.pid, t.tid, false, false);
    } else {
        crate::tty::disassociate_ctty(&p);
        crate::ipc::exit(p.pid);
        crate::binder::on_process_exit(p.pid);
        crate::numa_mm::on_process_exit(p.pid);
        crate::cgroup::on_exit(p.pid);
        crate::keys::drop_task_bindings(p.pid, t.tid, true, true);
        if pns.is_ns_init(p.pid) {
            let victim_pids = pns.mark_init_dead();
            let mut vi: usize = 0;
            while vi < victim_pids.len() {
                let vpid_h = victim_pids[vi];
                if vpid_h != p.pid {
                    if let Some(vp) = find_process(vpid_h) {
                        crate::signal::send_process(&vp, crate::signal::SIGKILL);
                    }
                }
                vi += 1;
            }
        }
        // the process goes: its reference to the descriptor table goes
        // (exit_files()); the files close with the table's last holder --
        // a CLONE_FILES sibling may still be using them
        if p.maxrss_kb.load_relaxed() == 0 {
            p.refresh_maxrss();
        }
        crate::acct::on_process_exit(&p);
        p.files_unshared.store(true);
        let files = p.files.lock_irqsave().clone();
        if p.posix_lock_bloom.load_relaxed() != 0 && crate::locks::has_any_locks() {
            let snap_files = files.snapshot_files();
            let mut posix_keys: Vec<crate::locks::InodeKey> = Vec::new();
            let mut fi: usize = 0;
            while fi < snap_files.len()
                invariant
                    0 <= fi <= snap_files@.len(),
            {
                if let Some(ik) = crate::locks::inode_key(&snap_files[fi]) {
                    posix_keys.push(ik);
                }
                fi += 1;
            }
            vops::drop_val(snap_files);
            let mut pki: usize = 0;
            while pki < posix_keys.len() {
                crate::locks::release_posix_locks_for_proc(&p, posix_keys[pki]);
                pki += 1;
            }
        }
        let (dropped_fds, was_last_owner) = files.release_owner_and_clear();
        vfs::vops::drop_val(dropped_fds);
        if !was_last_owner {
            let old_ft = vops::mem_replace(&mut *p.files.lock_irqsave(), Shared::new(FilesTable::new()));
            vfs::vops::drop_val(old_ft);
        }
        vfs::vops::drop_val(files);
        let (old_cwd_pin, old_root_pin) = p.fs.lock_irqsave().take_pins();
        if let Some((cfs, cino)) = old_cwd_pin {
            cfs.release(cino);
        }
        if let Some((rfs, rino)) = old_root_pin {
            rfs.release(rino);
        }
        let uffd_wake = {
            let m = p.mm.lock_irqsave().clone();
            let mut mg = m.lock();
            match mg.uffd.take() {
                Some(w) => w.upgrade(),
                None => None,
            }
        };
        if let Some(u) = uffd_wake {
            u.notify_mm_exit();
        }
        // children go to nearest live subreaper ancestor, or namespace/host init
        let kids: Vec<Arc<Process>> = {
            let mut ch = p.children.lock_irqsave();
            if ch.is_empty() {
                Vec::new()
            } else {
                vops::mem_replace(&mut *ch, Vec::new())
            }
        };
        if !kids.is_empty() {
            let mut ki: usize = 0;
            while ki < kids.len() {
                let k = &kids[ki];
                let sig = match k.prctl.lock_irqsave().get(&1) {
                    Some(v) => *v as u32,
                    None => 0,
                };
                if sig > 0 && sig <= 64 {
                    crate::signal::send_process_info(k, sig, crate::signal::info_from_current(sig, crate::signal::SI_USER));
                }
                ki += 1;
            }
        }
        // Release any tracees if this exiting process was tracing others.
        let _ = vops::mem_replace(&mut *p.ptrace_exits.lock_irqsave(), Vec::new());
        let to_release: Vec<Arc<Thread>> = {
            let pt_tids: Vec<u32> = {
                let mut pt = p.ptraced.lock_irqsave();
                if pt.is_empty() {
                    Vec::new()
                } else {
                    vops::mem_replace(&mut *pt, Vec::new())
                }
            };
            if pt_tids.is_empty() && kids.is_empty() {
                Vec::new()
            } else {
                let mut v: Vec<Arc<Thread>> = Vec::new();
                let mut pi: usize = 0;
                while pi < pt_tids.len()
                    invariant 0 <= pi <= pt_tids@.len(),
                    decreases pt_tids@.len() - pi,
                {
                    if let Some(tr) = find_thread(pt_tids[pi]) {
                        v.push(tr);
                    }
                    pi += 1;
                }
                let mut kci: usize = 0;
                while kci < kids.len()
                    invariant 0 <= kci <= kids@.len(),
                    decreases kids@.len() - kci,
                {
                    let k = &kids[kci];
                    let kths = k.threads.lock_irqsave().clone();
                    let mut kth_i: usize = 0;
                    while kth_i < kths.len()
                        invariant 0 <= kth_i <= kths@.len(),
                        decreases kths@.len() - kth_i,
                    {
                        let kth = &kths[kth_i];
                        if kth.ptracer_pid.load() == p.pid {
                            let mut seen = false;
                            let mut vi: usize = 0;
                            while vi < v.len()
                                invariant 0 <= vi <= v@.len(),
                                decreases v@.len() - vi,
                            {
                                if v[vi].tid == kth.tid {
                                    seen = true;
                                    break;
                                }
                                vi += 1;
                            }
                            if !seen {
                                v.push(kth.clone());
                            }
                        }
                        kth_i += 1;
                    }
                    kci += 1;
                }
                v
            }
        };
        let mut tri: usize = 0;
        while tri < to_release.len()
            invariant 0 <= tri <= to_release@.len(),
            decreases to_release@.len() - tri,
        {
            let tr = &to_release[tri];
            if tr.ptracer_pid.compare_exchange(p.pid, 0).is_ok() {
                if tr.ptrace_opts.load() & 0x10_0000 != 0 {
                    crate::signal::send_process(&tr.process, crate::signal::SIGKILL);
                }
                tr.ptrace_opts.store(0);
                tr.ptrace_syscall.store(false);
                tr.ptrace_interrupt.store(false);
                tr.ptrace_stopped.store(false);
                tr.ptrace_stop_reported.store(false);
                tr.ptrace_seized.store(false);
                tr.ptrace_wq.wake_all();
            }
            tri += 1;
        }
        if !kids.is_empty() {
            let mut subreaper = None;
            let mut anc = p.parent_proc();
            let mut depth = 0usize;
            while let Some(a) = anc {
                depth = depth.saturating_add(1);
                if depth > 4096 || a.pid == p.pid { break; }
                let prctl_sub = match a.prctl.lock_irqsave().get(&36) {
                    Some(v) => *v,
                    None => 0,
                };
                if !a.exiting.load()
                    && !a.zombie.load()
                    && prctl_sub != 0
                {
                    subreaper = Some(a);
                    break;
                }
                if (pns.id != 0 && pns.is_ns_init(a.pid)) || a.pid == 1 { break; }
                anc = a.parent_proc();
            }
            let reaper = match subreaper {
                Some(s) => Some(s),
                None => {
                    if pns.id != 0 && !pns.is_ns_init(p.pid) {
                        let ns_init = match pns.host_of(1) {
                            Some(hid) => find_process(hid),
                            None => None,
                        };
                        match ns_init {
                            Some(x) => Some(x),
                            None => find_process(1),
                        }
                    } else {
                        find_process(1)
                    }
                }
            };
            if let Some(init) = reaper {
                if init.pid != p.pid {
                    let mut has_zombie = false;
                    let mut rki: usize = 0;
                    while rki < kids.len() {
                        let k = &kids[rki];
                        *k.parent.lock_irqsave() = init.pid;
                        if k.zombie.load() {
                            has_zombie = true;
                        }
                        rki += 1;
                    }
                    {
                        let mut ic = init.children.lock_irqsave();
                        let mut rkj: usize = 0;
                        while rkj < kids.len() {
                            ic.push(kids[rkj].clone());
                            rkj += 1;
                        }
                    }
                    if has_zombie {
                        init.child_wq.wake_all();
                        crate::signal::send_process(&init, crate::signal::SIGCHLD);
                    }
                }
            }
        }
        // exit_notify(): a process group this exit orphans while one of its
        // members is stopped gets SIGHUP and then SIGCONT (kill_orphaned_pgrp()):
        // each child's group, the children now under their reaper, and this
        // process's own group, without this process.
        {
            let my_pg = p.pgid.load();
            let my_sid = p.sid.load();
            let mut oi: usize = 0;
            while oi < kids.len()
                invariant 0 <= oi <= kids@.len(),
                decreases kids@.len() - oi,
            {
                let kpg = kids[oi].pgid.load();
                if kpg != my_pg && kids[oi].sid.load() == my_sid {
                    let ms = crate::signal::pgrp_members(kpg);
                    if crate::signal::pgrp_will_be_orphaned(&ms, kpg, 0)
                        && crate::signal::pgrp_has_stopped(&ms, kpg)
                    {
                        crate::tty::signal_pgrp(kpg, crate::signal::SIGHUP);
                        crate::tty::signal_pgrp(kpg, crate::signal::SIGCONT);
                    }
                }
                oi += 1;
            }
            if let Some(par) = p.parent_proc() {
                if par.pgid.load() != my_pg && par.sid.load() == my_sid {
                    let ms = crate::signal::pgrp_members(my_pg);
                    if crate::signal::pgrp_will_be_orphaned(&ms, my_pg, p.pid)
                        && crate::signal::pgrp_has_stopped(&ms, my_pg)
                    {
                        crate::tty::signal_pgrp(my_pg, crate::signal::SIGHUP);
                        crate::tty::signal_pgrp(my_pg, crate::signal::SIGCONT);
                    }
                }
            }
        }
        if p.pid == 1 {
            let mut kl = crate::console::KLine::new();
            kl.push_str("Kernel panic - not syncing: Attempted to kill init! exitcode=");
            kl.push_hex_u64((p.exit_status.load() as u32) as u64);
            kl.print_line();
            crate::psci::system_off(true);
        }
        p.zombie.store(true);
        crate::anon::record_pidfd_exit(&p, None);
        crate::anon::wake_pidfds(p.pid);
        let lt = p.leader_tracer.swap(0);
        if lt != 0 {
            if let Some(tracer) = find_process(lt) {
                let status = p.exit_status.load();
                let uid = p.cred().uid;
                let vpid = tracer.ns.lock_irqsave().pid.vpid_of(p.pid);
                tracer.ptrace_exits.lock_irqsave().push(PtraceExit { tid: p.pid, vpid, pgid: p.pgid.load(), status, uid });
                crate::signal::send_process_info(&tracer, crate::signal::SIGCHLD, crate::signal::chld_info(p.pid, uid, status, p.utime_ns.load()));
                vec_remove_pending_tid(&mut *tracer.ptrace_pending.lock_irqsave(), p.pid);
                tracer.child_wq.wake_all();
            }
        }
        let parent = p.parent_proc(); // guard dropped before the wakeups
        if let Some(parent) = parent {
            let status = p.exit_status.load();
            let info = crate::signal::chld_info(p.pid, p.cred().uid, status, p.utime_ns.load());
            let esig = p.exit_signal.load();
            let (ign_chld, nocldwait) = if esig == crate::signal::SIGCHLD {
                let sh = parent.sighand.lock_irqsave().clone();
                let act = sh.lock_irqsave()[crate::signal::SIGCHLD as usize];
                (act.sa_handler == 1, act.sa_flags & 2 != 0)
            } else {
                (false, false)
            };
            if esig != 0 && !ign_chld {
                crate::signal::send_process_info(&parent, esig, info);
            }
            if ign_chld || nocldwait {
                vec_remove_proc_by_pid(&mut *parent.children.lock_irqsave(), p.pid);
                PROCS.lock_irqsave().remove(&p.pid);
                pns.unregister_host_id(p.pid);
            }
            parent.child_wq.wake_all();
        }
    }
    p.utime_ns.fetch_add(sched::current().runtime().saturating_sub(rt0));
    sched::preempt_disable();
    sched::current().set_thread(None);
    // A kernel thread from here: switch to the empty TTBR0 before dropping
    // `t` and `p` so `Mm::drop` never frees active page tables.
    crate::usermm::activate(None);
    p.mm_exiting.fetch_sub(1);
    sched::preempt_enable();
    // exit_mm(): release the process's address space once the process is a zombie
    // and all threads have switched away from its TTBR0, so unreaped zombies never
    // pin page tables, anonymous frames, file cache entries, or dmabuf mappings.
    let old_mm = if p.zombie.load() && p.mm_exiting.load() == 0 {
        match crate::usermm::dead_mm() {
            Some(dm) => Some(vfs::vops::mem_replace(&mut *p.mm.lock_irqsave(), dm)),
            None => None,
        }
    } else {
        None
    };
    vfs::vops::drop_val(old_mm);
    vfs::vops::drop_val(t);
    vfs::vops::drop_val(p);
    sched::exit()
}

fn proc_child_rusage(p: &Process) -> ChildRusage {
    let m1 = p.maxrss_kb.load();
    let m2 = p.cmaxrss_kb.load();
    ChildRusage {
        minflt: p.minflt.load().saturating_add(p.cminflt.load()),
        majflt: p.majflt.load().saturating_add(p.cmajflt.load()),
        inblock: p.inblock.load().saturating_add(p.cinblock.load()),
        oublock: p.oublock.load().saturating_add(p.coublock.load()),
        nvcsw: p.nvcsw.load().saturating_add(p.cnvcsw.load()),
        nivcsw: p.nivcsw.load().saturating_add(p.cnivcsw.load()),
        maxrss_kb: if m1 > m2 { m1 } else { m2 },
    }
}

/// wait4 / waitid: find a child that matches and has something to report.
/// Returns (vpid, status, utime_ns, stime_ns, ChildRusage) or ECHILD / 0 (WNOHANG, nothing yet).
pub fn wait(pid: i64, options: u32) -> Result<(u32, i32, u64, u64, ChildRusage), i32> {
    match wait_opts(pid, options | 4, false) {
        Ok((p, st, ut, sm, _, ru)) => Ok((p, st, ut, sm, ru)),
        Err(e) => Err(e),
    }
}

/// wait4/waitid: (caller_vpid, status, utime, stime, uid, rusage); `nowait` leaves the zombie/state (WNOWAIT).
#[verifier::exec_allows_no_decreases_clause]
pub fn wait_opts(pid: i64, options: u32, nowait: bool) -> Result<(u32, i32, u64, u64, u32, ChildRusage), i32> {
    const WNOHANG: u32 = 1;
    const WSTOPPED: u32 = 2;
    const WEXITED: u32 = 4;
    const WCONTINUED: u32 = 8;
    let me = match current_process() {
        Some(p) => p,
        None => return Err(ECHILD),
    };
    loop {
        if !nowait
            && (options & WEXITED) != 0
            && (options & (WSTOPPED | WCONTINUED)) == 0
            && (pid == -1 || pid > 0)
            && me.ptraced.lock_irqsave().borrow().is_empty()
            && me.ptrace_exits.lock_irqsave().borrow().is_empty()
            && me.ptrace_pending.lock_irqsave().borrow().is_empty()
        {
            let mut ch = me.children.lock_irqsave();
            let ch_len: usize;
            let mut any_match = false;
            let mut zombie_pid: u32 = 0;
            let mut found_z: Option<Arc<Process>> = None;
            {
                let chr = ch.borrow();
                ch_len = chr.len();
                let mut i: usize = 0;
                while i < ch_len
                    invariant
                        0 <= i <= chr@.len(),
                        ch_len == chr@.len(),
                    decreases ch_len - i,
                {
                    let k = &chr[i];
                    if pid == -1 || (k.pid as i64) == pid {
                        any_match = true;
                        if k.zombie.load() {
                            zombie_pid = k.pid;
                            found_z = Some(k.clone());
                            break;
                        }
                    }
                    i += 1;
                }
            }
            if let Some(z) = found_z {
                vec_remove_proc_by_pid(&mut *ch, zombie_pid);
                vfs::vops::drop_val(ch);
                let vpid = me.ns.lock_irqsave().pid.vpid_of(z.pid);
                let z_ut = z.utime_ns.load();
                let z_st_raw = z.stime_ns.load();
                let z_st = if z_st_raw < z_ut { z_st_raw } else { z_ut };
                let z_ru = proc_child_rusage(&z);
                PROCS.lock_irqsave().remove(&z.pid);
                z.ns.lock_irqsave().pid.clone().unregister_host_id(z.pid);
                me.cutime_ns.fetch_add(z_ut.saturating_add(z.cutime_ns.load()));
                me.cstime_ns.fetch_add(z_st.saturating_add(z.cstime_ns.load()));
                me.cmaxrss_kb.fetch_max(z_ru.maxrss_kb);
                me.cminflt.fetch_add(z_ru.minflt);
                me.cmajflt.fetch_add(z_ru.majflt);
                me.cinblock.fetch_add(z_ru.inblock);
                me.coublock.fetch_add(z_ru.oublock);
                me.cnvcsw.fetch_add(z_ru.nvcsw);
                me.cnivcsw.fetch_add(z_ru.nivcsw);
                return Ok((vpid, z.exit_status.load(), z_ut, z_st, z.cred().uid, z_ru));
            }
            vfs::vops::drop_val(ch);
            if !any_match {
                return Err(ECHILD);
            }
            if options & WNOHANG != 0 {
                return Ok((0, 0, 0, 0, 0, ChildRusage::zero()));
            }
            if crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
            me.child_wq.wait_until_interruptible(|| -> bool {
                let ch_hit = {
                    let ch = me.children.lock_irqsave();
                    let chr = ch.borrow();
                    let mut hit = chr.len() != ch_len;
                    if !hit {
                        let mut j: usize = 0;
                        while j < chr.len()
                            invariant
                                0 <= j <= chr@.len(),
                            decreases chr@.len() - j,
                        {
                            if chr[j].zombie.load() {
                                hit = true;
                                break;
                            }
                            j += 1;
                        }
                    }
                    hit
                };
                let pt_hit = if ch_hit {
                    false
                } else {
                    !me.ptraced.lock_irqsave().borrow().is_empty()
                        || !me.ptrace_exits.lock_irqsave().borrow().is_empty()
                };
                ch_hit || pt_hit || crate::signal::pending_for_current()
            });
            continue;
        }
        let ch_list: Vec<Arc<Process>> = me.children.lock_irqsave().clone();
        let ch_len = ch_list.len();
        let (pt_list, pt_len): (Vec<Arc<Thread>>, usize) = {
            let raw_pts: Vec<u32> = me.ptraced.lock_irqsave().clone();
            let mut dead_tids: Vec<u32> = Vec::new();
            let mut list: Vec<Arc<Thread>> = Vec::new();
            let mut pi: usize = 0;
            while pi < raw_pts.len()
                invariant
                    0 <= pi <= raw_pts@.len(),
                decreases raw_pts@.len() - pi,
            {
                let pt_tid = raw_pts[pi];
                let mut alive = false;
                if let Some(th) = find_thread(pt_tid) {
                    if th.ptracer_pid.load() == me.pid {
                        list.push(th);
                        alive = true;
                    }
                }
                if !alive {
                    dead_tids.push(pt_tid);
                }
                pi += 1;
            }
            if !dead_tids.is_empty() {
                let mut pts = me.ptraced.lock_irqsave();
                let mut di: usize = 0;
                while di < dead_tids.len()
                    invariant 0 <= di <= dead_tids@.len(),
                    decreases dead_tids@.len() - di,
                {
                    vec_remove_u32(&mut *pts, dead_tids[di]);
                    di += 1;
                }
            }
            let len = list.len();
            (list, len)
        };
        let me_pgid = me.pgid.load();
        let mut matching: Vec<Arc<Process>> = Vec::new();
        let mut mi: usize = 0;
        while mi < ch_list.len()
            invariant 0 <= mi <= ch_list@.len(),
            decreases ch_list@.len() - mi,
        {
            let k = &ch_list[mi];
            if wait_pid_matches(pid, k.pid, k.pgid.load(), me_pgid) {
                matching.push(k.clone());
            }
            mi += 1;
        }
        let mut matching_pt: Vec<Arc<Thread>> = Vec::new();
        let mut pmi: usize = 0;
        while pmi < pt_list.len()
            invariant 0 <= pmi <= pt_list@.len(),
            decreases pt_list@.len() - pmi,
        {
            let th = &pt_list[pmi];
            if wait_pid_matches(pid, th.tid, th.process.pgid.load(), me_pgid) {
                matching_pt.push(th.clone());
            }
            pmi += 1;
        }
        // The tracer's reports of traced tasks that exited: how many, and
        // the first this wait() asks for.
        let (pe_len, pe_hit): (usize, Option<PtraceExit>) = {
            let pe = me.ptrace_exits.lock_irqsave();
            let pv = &*pe;
            let mut hit: Option<PtraceExit> = None;
            let mut pei: usize = 0;
            while pei < pv.len()
                invariant 0 <= pei <= pv@.len(),
                decreases pv@.len() - pei,
            {
                if wait_pid_matches(pid, pv[pei].tid, pv[pei].pgid, me_pgid) {
                    hit = Some(pv[pei]);
                    break;
                }
                pei += 1;
            }
            (pv.len(), hit)
        };
        // Traced tasks whose exit report is on its way. Read after the reports
        // above; a note goes only once its report is queued, so if no note
        // matches, a report queued meanwhile shows in the length read below.
        let (pend_len, pend_hit): (usize, bool) = {
            let pg = me.ptrace_pending.lock_irqsave();
            let pv = &*pg;
            let mut hit = false;
            let mut qi: usize = 0;
            while qi < pv.len()
                invariant 0 <= qi <= pv@.len(),
                decreases pv@.len() - qi,
            {
                let key = pv[qi];
                if wait_pid_matches(pid, (key & 0xffff_ffffu64) as u32, (key >> 32u64) as u32, me_pgid) {
                    hit = true;
                    break;
                }
                qi += 1;
            }
            (pv.len(), hit)
        };
        if matching.is_empty() && matching_pt.is_empty() && pe_hit.is_none() && !pend_hit {
            if me.ptrace_exits.lock_irqsave().borrow().len() != pe_len { continue; }
            return Err(ECHILD);
        }
        // Linux wait_consider_task(): a reapable zombie only satisfies
        // WEXITED; without it the zombie leaves notask_error (ECHILD) set, so
        // when every candidate is a zombie nothing can ever be reported.
        if options & WEXITED == 0 && matching_pt.is_empty() {
            let mut all_zombie = true;
            let mut azi: usize = 0;
            while azi < matching.len()
                invariant 0 <= azi <= matching@.len(),
                decreases matching@.len() - azi,
            {
                if !matching[azi].zombie.load() {
                    all_zombie = false;
                }
                azi += 1;
            }
            if all_zombie { return Err(ECHILD); }
        }
        if options & WEXITED != 0 {
            let mut zi: usize = 0;
            while zi < matching.len()
                invariant 0 <= zi <= matching@.len(),
                decreases matching@.len() - zi,
            {
                let k = &matching[zi];
                if k.zombie.load() && vec_has_proc_pid(&ch_list, k.pid) {
                    let z = k.clone();
                    let vpid = me.ns.lock_irqsave().pid.vpid_of(z.pid);
                    let z_ut = z.utime_ns.load();
                    let z_st_raw = z.stime_ns.load();
                    let z_st = if z_st_raw < z_ut { z_st_raw } else { z_ut };
                    let z_ru = proc_child_rusage(&z);
                    if !nowait {
                        vec_remove_proc_by_pid(&mut *me.children.lock_irqsave(), z.pid);
                        PROCS.lock_irqsave().remove(&z.pid);
                        z.ns.lock_irqsave().pid.clone().unregister_host_id(z.pid);
                        me.cutime_ns.fetch_add(z_ut.saturating_add(z.cutime_ns.load()));
                        me.cstime_ns.fetch_add(z_st.saturating_add(z.cstime_ns.load()));
                        me.cmaxrss_kb.fetch_max(z_ru.maxrss_kb);
                        me.cminflt.fetch_add(z_ru.minflt);
                        me.cmajflt.fetch_add(z_ru.majflt);
                        me.cinblock.fetch_add(z_ru.inblock);
                        me.coublock.fetch_add(z_ru.oublock);
                        me.cnvcsw.fetch_add(z_ru.nvcsw);
                        me.cnivcsw.fetch_add(z_ru.nivcsw);
                    }
                    return Ok((vpid, z.exit_status.load(), z_ut, z_st, z.cred().uid, z_ru));
                }
                zi += 1;
            }
            if let Some(e) = pe_hit {
                if !nowait {
                    let mut pe = me.ptrace_exits.lock_irqsave();
                    let pv = &mut *pe;
                    let mut ri: usize = 0;
                    while ri < pv.len()
                        invariant 0 <= ri <= pv@.len(),
                        decreases pv@.len() - ri,
                    {
                        if pv[ri].tid == e.tid {
                            let _ = pv.remove(ri);
                            break;
                        }
                        ri += 1;
                    }
                }
                return Ok((e.vpid, e.status, 0, 0, e.uid, ChildRusage::zero()));
            }
        }
        let mut si: usize = 0;
        while si < matching_pt.len()
            invariant 0 <= si <= matching_pt@.len(),
            decreases matching_pt@.len() - si,
        {
            let th = &matching_pt[si];
            if th.ptracer_pid.load() == me.pid
                && th.ptrace_stopped.load()
                && !th.ptrace_stop_reported.load()
            {
                let th = th.clone();
                let k = th.process.clone();
                let vtid = me.ns.lock_irqsave().pid.vpid_of(th.tid);
                let sig = th.ptrace_stop_sig.load();
                let st = (((sig as i32) & 0xffffi32) << 8i32) | 0x7fi32;
                if !nowait { th.ptrace_stop_reported.store(true); }
                let k_ut = k.cpu_ns();
                let k_st_raw = k.stime_ns.load();
                let k_st = if k_st_raw < k_ut { k_st_raw } else { k_ut };
                return Ok((vtid, st, k_ut, k_st, k.cred().uid, proc_child_rusage(&k)));
            }
            si += 1;
        }
        if options & WSTOPPED != 0 {
            let mut wi: usize = 0;
            while wi < matching.len()
                invariant 0 <= wi <= matching@.len(),
                decreases matching@.len() - wi,
            {
                let k = &matching[wi];
                if k.stopped.load() && !k.stop_reported.load() {
                    let k = k.clone();
                    let vpid = me.ns.lock_irqsave().pid.vpid_of(k.pid);
                    let sig = k.stop_sig.load();
                    let st = encode_wait_stop(sig);
                    if !nowait { k.stop_reported.store(true); }
                    let k_ut = k.cpu_ns();
                    let k_st_raw = k.stime_ns.load();
                    let k_st = if k_st_raw < k_ut { k_st_raw } else { k_ut };
                    return Ok((vpid, st, k_ut, k_st, k.cred().uid, proc_child_rusage(&k)));
                }
                wi += 1;
            }
        }
        if options & WCONTINUED != 0 {
            let mut ci: usize = 0;
            while ci < matching.len()
                invariant 0 <= ci <= matching@.len(),
                decreases matching@.len() - ci,
            {
                let k = &matching[ci];
                if k.continued.load() {
                    let k = k.clone();
                    let vpid = me.ns.lock_irqsave().pid.vpid_of(k.pid);
                    if !nowait { k.continued.store(false); }
                    let k_ut = k.cpu_ns();
                    let k_st_raw = k.stime_ns.load();
                    let k_st = if k_st_raw < k_ut { k_st_raw } else { k_ut };
                    return Ok((vpid, encode_wait_continued(), k_ut, k_st, k.cred().uid, proc_child_rusage(&k)));
                }
                ci += 1;
            }
        }
        if options & WNOHANG != 0 { return Ok((0, 0, 0, 0, 0, ChildRusage::zero())); }
        if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
        me.child_wq.wait_until_interruptible(|| -> bool {
            let ch_hit = {
                let ch = me.children.lock_irqsave();
                let chr = ch.borrow();
                let mut hit = chr.len() != ch_len;
                if !hit {
                    let mut j: usize = 0;
                    while j < chr.len()
                        invariant
                            0 <= j <= chr@.len(),
                        decreases chr@.len() - j,
                    {
                        let k = &chr[j];
                        if (options & WEXITED != 0 && k.zombie.load())
                            || (options & WSTOPPED != 0 && k.stopped.load() && !k.stop_reported.load())
                            || (options & WCONTINUED != 0 && k.continued.load())
                        {
                            hit = true;
                            break;
                        }
                        j += 1;
                    }
                }
                hit
            };
            // Without WEXITED, children that have all become zombies can never
            // be reported: wake so the rescan above returns ECHILD.
            let zombie_hit = if ch_hit || options & WEXITED != 0 {
                false
            } else {
                let all_z = {
                    let ch = me.children.lock_irqsave();
                    let chr = ch.borrow();
                    let mut any_match = false;
                    let mut any_live = false;
                    let mut q: usize = 0;
                    while q < chr.len()
                        invariant
                            0 <= q <= chr@.len(),
                        decreases chr@.len() - q,
                    {
                        let k = &chr[q];
                        if wait_pid_matches(pid, k.pid, k.pgid.load(), me_pgid) {
                            any_match = true;
                            if !k.zombie.load() {
                                any_live = true;
                            }
                        }
                        q += 1;
                    }
                    any_match && !any_live
                };
                all_z && me.ptraced.lock_irqsave().borrow().is_empty()
            };
            let pt_hit = if ch_hit || zombie_hit {
                false
            } else {
                let pt_snap: Vec<u32> = me.ptraced.lock_irqsave().clone();
                let mut hit = pt_snap.len() != pt_len;
                if !hit {
                    let mut j: usize = 0;
                    while j < pt_snap.len()
                        invariant
                            0 <= j <= pt_snap@.len(),
                        decreases pt_snap@.len() - j,
                    {
                        if let Some(k) = find_thread(pt_snap[j]) {
                            if k.ptracer_pid.load() == me.pid
                                && k.ptrace_stopped.load()
                                && !k.ptrace_stop_reported.load()
                            {
                                hit = true;
                                break;
                            }
                        }
                        j += 1;
                    }
                }
                hit
            };
            ch_hit || zombie_hit || pt_hit
                || me.ptrace_exits.lock_irqsave().borrow().len() != pe_len
                || me.ptrace_pending.lock_irqsave().borrow().len() != pend_len
                || crate::signal::pending_for_current()
        });
    }
}

} // verus!
