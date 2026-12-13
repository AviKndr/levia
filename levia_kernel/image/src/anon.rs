// SPDX-License-Identifier: Apache-2.0
//! Files that are not in any filesystem (fs/anon_inodes.c): eventfd,
//! timerfd and epoll. Each is a small object with read, write and poll;
//! epoll watches other files through the same readiness function ppoll uses.
extern crate alloc;
use crate::process::{self, File, Kind};
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;

verus! {

pub use image_io::anon::*;


pub enum AnonHandle {
    EventFd(Arc<EventFd>),
    TimerFd(Arc<TimerFd>),
    Epoll(Arc<Epoll>),
    SignalFd(Arc<SignalFd>),
    Inotify(Arc<Inotify>),
    PidFd(Arc<PidFd>),
    PerfEventFd(Arc<PerfEventFd>),
    FsContext(Arc<FsContext>),
    Fanotify(Arc<crate::fanotify::FanotifyGroup>),
    Uffd(Arc<crate::uffd::UffdAnon>),
    DmaBuf(Arc<crate::drm::DmaBuf>),
    SyncFile(Arc<crate::drm::SyncFileHandle>),
    SyncObjFd(Arc<crate::drm::SyncObjFdHandle>),
    Mqueue(Arc<crate::mqueue::MqueueFd>),
    SeccompNotif(Arc<crate::seccomp::SeccompNotifListener>),
    IoUring(Arc<crate::io_uring::IoUring>),
    Bpf(Arc<crate::bpf::BpfAnon>),
    Landlock(Arc<crate::landlock::LandlockRuleset>),
    SelinuxTx(Arc<crate::selinux::SelinuxTx>),
}

impl Clone for AnonHandle {
    fn clone(&self) -> Self {
        match self {
            AnonHandle::EventFd(x) => AnonHandle::EventFd(x.clone()),
            AnonHandle::TimerFd(x) => AnonHandle::TimerFd(x.clone()),
            AnonHandle::Epoll(x) => AnonHandle::Epoll(x.clone()),
            AnonHandle::SignalFd(x) => AnonHandle::SignalFd(x.clone()),
            AnonHandle::Inotify(x) => AnonHandle::Inotify(x.clone()),
            AnonHandle::PidFd(x) => AnonHandle::PidFd(x.clone()),
            AnonHandle::PerfEventFd(x) => AnonHandle::PerfEventFd(x.clone()),
            AnonHandle::FsContext(x) => AnonHandle::FsContext(x.clone()),
            AnonHandle::Fanotify(x) => AnonHandle::Fanotify(x.clone()),
            AnonHandle::Uffd(x) => AnonHandle::Uffd(x.clone()),
            AnonHandle::DmaBuf(x) => AnonHandle::DmaBuf(x.clone()),
            AnonHandle::SyncFile(x) => AnonHandle::SyncFile(x.clone()),
            AnonHandle::SyncObjFd(x) => AnonHandle::SyncObjFd(x.clone()),
            AnonHandle::Mqueue(x) => AnonHandle::Mqueue(x.clone()),
            AnonHandle::SeccompNotif(x) => AnonHandle::SeccompNotif(x.clone()),
            AnonHandle::IoUring(x) => AnonHandle::IoUring(x.clone()),
            AnonHandle::Bpf(x) => AnonHandle::Bpf(x.clone()),
            AnonHandle::Landlock(x) => AnonHandle::Landlock(x.clone()),
            AnonHandle::SelinuxTx(x) => AnonHandle::SelinuxTx(x.clone()),
        }
    }
}

impl AnonHandle {
    pub fn name(&self) -> &'static str {
        match self {
            AnonHandle::EventFd(x) => AnonFile::name(&**x),
            AnonHandle::TimerFd(x) => AnonFile::name(&**x),
            AnonHandle::Epoll(x) => AnonFile::name(&**x),
            AnonHandle::SignalFd(x) => AnonFile::name(&**x),
            AnonHandle::Inotify(x) => AnonFile::name(&**x),
            AnonHandle::PidFd(x) => AnonFile::name(&**x),
            AnonHandle::PerfEventFd(x) => AnonFile::name(&**x),
            AnonHandle::FsContext(x) => AnonFile::name(&**x),
            AnonHandle::Fanotify(x) => AnonFile::name(&**x),
            AnonHandle::Uffd(x) => AnonFile::name(&**x),
            AnonHandle::DmaBuf(x) => AnonFile::name(&**x),
            AnonHandle::SyncFile(x) => AnonFile::name(&**x),
            AnonHandle::SyncObjFd(x) => AnonFile::name(&**x),
            AnonHandle::Mqueue(x) => AnonFile::name(&**x),
            AnonHandle::SeccompNotif(x) => AnonFile::name(&**x),
            AnonHandle::IoUring(x) => AnonFile::name(&**x),
            AnonHandle::Bpf(x) => AnonFile::name(&**x),
            AnonHandle::Landlock(x) => AnonFile::name(&**x),
            AnonHandle::SelinuxTx(x) => AnonFile::name(&**x),
        }
    }
    pub fn anon_id(&self) -> u64 {
        match self {
            AnonHandle::EventFd(x) => AnonFile::anon_id(&**x),
            AnonHandle::TimerFd(x) => AnonFile::anon_id(&**x),
            AnonHandle::Epoll(x) => AnonFile::anon_id(&**x),
            AnonHandle::SignalFd(x) => AnonFile::anon_id(&**x),
            AnonHandle::Inotify(x) => AnonFile::anon_id(&**x),
            AnonHandle::PidFd(x) => AnonFile::anon_id(&**x),
            AnonHandle::PerfEventFd(x) => AnonFile::anon_id(&**x),
            AnonHandle::FsContext(x) => AnonFile::anon_id(&**x),
            AnonHandle::Fanotify(x) => AnonFile::anon_id(&**x),
            AnonHandle::Uffd(x) => AnonFile::anon_id(&**x),
            AnonHandle::DmaBuf(x) => AnonFile::anon_id(&**x),
            AnonHandle::SyncFile(x) => AnonFile::anon_id(&**x),
            AnonHandle::SyncObjFd(x) => AnonFile::anon_id(&**x),
            AnonHandle::Mqueue(x) => AnonFile::anon_id(&**x),
            AnonHandle::SeccompNotif(x) => AnonFile::anon_id(&**x),
            AnonHandle::IoUring(x) => AnonFile::anon_id(&**x),
            AnonHandle::Bpf(x) => AnonFile::anon_id(&**x),
            AnonHandle::Landlock(x) => AnonFile::anon_id(&**x),
            AnonHandle::SelinuxTx(x) => AnonFile::anon_id(&**x),
        }
    }
    pub fn read(&self, buf: &mut [u8], nonblock: bool) -> R {
        match self {
            AnonHandle::EventFd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::TimerFd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Epoll(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::SignalFd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Inotify(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::PidFd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::PerfEventFd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::FsContext(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Fanotify(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Uffd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::DmaBuf(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::SyncFile(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::SyncObjFd(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Mqueue(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::SeccompNotif(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::IoUring(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Bpf(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::Landlock(x) => AnonFile::read(&**x, buf, nonblock),
            AnonHandle::SelinuxTx(x) => AnonFile::read(&**x, buf, nonblock),
        }
    }
    pub fn write(&self, buf: &[u8], nonblock: bool) -> R {
        match self {
            AnonHandle::EventFd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::TimerFd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Epoll(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::SignalFd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Inotify(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::PidFd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::PerfEventFd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::FsContext(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Fanotify(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Uffd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::DmaBuf(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::SyncFile(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::SyncObjFd(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Mqueue(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::SeccompNotif(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::IoUring(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Bpf(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::Landlock(x) => AnonFile::write(&**x, buf, nonblock),
            AnonHandle::SelinuxTx(x) => AnonFile::write(&**x, buf, nonblock),
        }
    }
    pub fn poll(&self) -> u16 {
        match self {
            AnonHandle::Epoll(x) => AnonFile::poll(&**x),
            _ => self.poll_non_epoll(),
        }
    }
    pub(crate) fn poll_non_epoll(&self) -> u16 {
        match self {
            AnonHandle::EventFd(x) => AnonFile::poll(&**x),
            AnonHandle::TimerFd(x) => AnonFile::poll(&**x),
            AnonHandle::Epoll(_) => 0,
            AnonHandle::SignalFd(x) => AnonFile::poll(&**x),
            AnonHandle::Inotify(x) => AnonFile::poll(&**x),
            AnonHandle::PidFd(x) => AnonFile::poll(&**x),
            AnonHandle::PerfEventFd(x) => AnonFile::poll(&**x),
            AnonHandle::FsContext(x) => AnonFile::poll(&**x),
            AnonHandle::Fanotify(x) => AnonFile::poll(&**x),
            AnonHandle::Uffd(x) => AnonFile::poll(&**x),
            AnonHandle::DmaBuf(x) => AnonFile::poll(&**x),
            AnonHandle::SyncFile(x) => AnonFile::poll(&**x),
            AnonHandle::SyncObjFd(x) => AnonFile::poll(&**x),
            AnonHandle::Mqueue(x) => AnonFile::poll(&**x),
            AnonHandle::SeccompNotif(x) => AnonFile::poll(&**x),
            AnonHandle::IoUring(x) => AnonFile::poll(&**x),
            AnonHandle::Bpf(x) => AnonFile::poll(&**x),
            AnonHandle::Landlock(x) => AnonFile::poll(&**x),
            AnonHandle::SelinuxTx(x) => AnonFile::poll(&**x),
        }
    }
    pub fn ioctl(&self, cmd: u32, arg: u64) -> R {
        match self {
            AnonHandle::EventFd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::TimerFd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Epoll(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::SignalFd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Inotify(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::PidFd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::PerfEventFd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::FsContext(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Fanotify(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Uffd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::DmaBuf(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::SyncFile(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::SyncObjFd(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Mqueue(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::SeccompNotif(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::IoUring(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Bpf(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::Landlock(x) => AnonFile::ioctl(&**x, cmd, arg),
            AnonHandle::SelinuxTx(x) => AnonFile::ioctl(&**x, cmd, arg),
        }
    }
    pub fn seek_size(&self) -> Option<u64> {
        match self {
            AnonHandle::EventFd(x) => AnonFile::seek_size(&**x),
            AnonHandle::TimerFd(x) => AnonFile::seek_size(&**x),
            AnonHandle::Epoll(x) => AnonFile::seek_size(&**x),
            AnonHandle::SignalFd(x) => AnonFile::seek_size(&**x),
            AnonHandle::Inotify(x) => AnonFile::seek_size(&**x),
            AnonHandle::PidFd(x) => AnonFile::seek_size(&**x),
            AnonHandle::PerfEventFd(x) => AnonFile::seek_size(&**x),
            AnonHandle::FsContext(x) => AnonFile::seek_size(&**x),
            AnonHandle::Fanotify(x) => AnonFile::seek_size(&**x),
            AnonHandle::Uffd(x) => AnonFile::seek_size(&**x),
            AnonHandle::DmaBuf(x) => AnonFile::seek_size(&**x),
            AnonHandle::SyncFile(x) => AnonFile::seek_size(&**x),
            AnonHandle::SyncObjFd(x) => AnonFile::seek_size(&**x),
            AnonHandle::Mqueue(x) => AnonFile::seek_size(&**x),
            AnonHandle::SeccompNotif(x) => AnonFile::seek_size(&**x),
            AnonHandle::IoUring(x) => AnonFile::seek_size(&**x),
            AnonHandle::Bpf(x) => AnonFile::seek_size(&**x),
            AnonHandle::Landlock(x) => AnonFile::seek_size(&**x),
            AnonHandle::SelinuxTx(x) => AnonFile::seek_size(&**x),
        }
    }
    pub fn as_epoll(&self) -> Option<&Epoll> { match self { AnonHandle::Epoll(x) => Some(&**x), _ => None } }
    pub fn as_eventfd(&self) -> Option<&EventFd> { match self { AnonHandle::EventFd(x) => Some(&**x), _ => None } }
    pub fn as_timerfd(&self) -> Option<&TimerFd> { match self { AnonHandle::TimerFd(x) => Some(&**x), _ => None } }
    pub fn as_signalfd(&self) -> Option<&SignalFd> { match self { AnonHandle::SignalFd(x) => Some(&**x), _ => None } }
    pub fn as_inotify(&self) -> Option<&Inotify> { match self { AnonHandle::Inotify(x) => Some(&**x), _ => None } }
    pub fn as_fanotify(&self) -> Option<&crate::fanotify::FanotifyGroup> { match self { AnonHandle::Fanotify(x) => Some(&**x), _ => None } }
    pub fn as_pidfd(&self) -> Option<&PidFd> { match self { AnonHandle::PidFd(x) => Some(&**x), _ => None } }
    pub fn as_dmabuf(&self) -> Option<&crate::drm::DmaBuf> { match self { AnonHandle::DmaBuf(x) => Some(&**x), _ => None } }
    pub fn as_fsctx(&self) -> Option<&FsContext> { match self { AnonHandle::FsContext(x) => Some(&**x), _ => None } }
    pub fn as_landlock(&self) -> Option<&crate::landlock::LandlockRuleset> { match self { AnonHandle::Landlock(x) => Some(&**x), _ => None } }
    pub fn as_bpf_map(&self) -> Option<&crate::bpf::BpfMap> {
        match self {
            AnonHandle::Bpf(x) => match &**x { crate::bpf::BpfAnon::Map(m) => Some(m), _ => None },
            _ => None,
        }
    }
    pub fn as_bpf_prog(&self) -> Option<&crate::bpf::BpfProg> {
        match self {
            AnonHandle::Bpf(x) => match &**x { crate::bpf::BpfAnon::Prog(p) => Some(p), _ => None },
            _ => None,
        }
    }
    pub fn as_bpf_aux(&self) -> Option<&crate::bpf::BpfAnon> { match self { AnonHandle::Bpf(x) => Some(&**x), _ => None } }
    pub fn as_perf_event(&self) -> Option<&PerfEventFd> { match self { AnonHandle::PerfEventFd(x) => Some(&**x), _ => None } }
    pub fn as_io_uring(&self) -> Option<&crate::io_uring::IoUring> { match self { AnonHandle::IoUring(x) => Some(&**x), _ => None } }
    pub fn as_mqueue(&self) -> Option<&crate::mqueue::MqueueFd> { match self { AnonHandle::Mqueue(x) => Some(&**x), _ => None } }
    pub fn as_selinux_tx(&self) -> Option<&crate::selinux::SelinuxTx> { match self { AnonHandle::SelinuxTx(x) => Some(&**x), _ => None } }
}

exec static NEXT_ANON_ID: AtomicU64Cell = AtomicU64Cell::new(1);
pub fn next_anon_id() -> u64 { NEXT_ANON_ID.fetch_add(1) }
exec static POLL_HUB_CLASS: LockClass = LockClass::new("poll_hub");
exec static EPOLL_WAIT_WQ_CLASS: LockClass = LockClass::new("epoll_wait_wq");

pub(crate) struct PollHubState {
    waiters: Vec<WeakShared<WaitQueue>>,
    epolls: Vec<(WeakShared<EpollCore>, usize, u32, u32)>,
}

/// Lockdep-safe wait-queue and epoll ready-list fan-out hub for readiness notifications.
/// Always drops its leaf `SpinLock` BEFORE waking subscribers or marking epolls ready.
pub struct PollHub {
    pub(crate) state: SpinLock<PollHubState>,
    pub(crate) seq: AtomicU64Cell,
    pub(crate) sub_count: AtomicU32Cell,
    pub(crate) waiter_count: AtomicU32Cell,
    pub(crate) epoll_want_mask: AtomicU32Cell,
}

impl PollHub {
    pub const fn new() -> Self {
        Self {
            state: SpinLock::new(&POLL_HUB_CLASS, PollHubState {
                waiters: Vec::new(),
                epolls: Vec::new(),
            }),
            seq: AtomicU64Cell::new(0),
            sub_count: AtomicU32Cell::new(0),
            waiter_count: AtomicU32Cell::new(0),
            epoll_want_mask: AtomicU32Cell::new(0),
        }
    }

    pub fn set_sub(&self, wq: &Shared<WaitQueue>, add: bool) {
        let id = Shared::id(wq);
        let mut g = self.state.lock_irqsave();
        let st = &mut *g;
        let waiters = &mut st.waiters;
        let mut wi: usize = 0;
        while wi < waiters.len()
            decreases waiters.len() - wi,
        {
            if waiters[wi].strong_count() == 0 || waiters[wi].id() == id {
                let _ = waiters.remove(wi);
            } else {
                wi += 1;
            }
        }
        if add {
            waiters.push(Shared::downgrade(wq));
        }
        #[verifier::truncate]
        let wcnt = st.waiters.len() as u32;
        #[verifier::truncate]
        let cnt = (st.waiters.len().saturating_add(st.epolls.len())) as u32;
        self.waiter_count.store(wcnt);
        self.sub_count.store(cnt);
        if add {
            crate::sysreg::fence_seq_cst();
        }
    }

    pub(crate) fn set_epoll_sub_mask(&self, ep: &Shared<EpollCore>, slot: usize, gen: u32, add: bool, want_mask: u32) {
        let ep_id = Shared::id(ep);
        let mut g = self.state.lock_irqsave();
        let st = &mut *g;
        let epolls = &mut st.epolls;
        let mut ei: usize = 0;
        let mut mask_all: u32 = 0;
        while ei < epolls.len()
            decreases epolls.len() - ei,
        {
            if epolls[ei].0.strong_count() == 0
                || (epolls[ei].0.id() == ep_id && epolls[ei].1 == slot)
            {
                let _ = epolls.remove(ei);
            } else {
                mask_all |= epolls[ei].3;
                ei += 1;
            }
        }
        if add {
            epolls.push((Shared::downgrade(ep), slot, gen, want_mask));
            mask_all |= want_mask;
        }
        self.epoll_want_mask.store(mask_all);
        #[verifier::truncate]
        let cnt = (st.waiters.len().saturating_add(st.epolls.len())) as u32;
        self.sub_count.store(cnt);
        if add {
            crate::sysreg::fence_seq_cst();
        }
    }

    pub(crate) fn set_epoll_sub(&self, ep: &Shared<EpollCore>, slot: usize, gen: u32, add: bool) {
        self.set_epoll_sub_mask(ep, slot, gen, add, 0xffffu32);
    }

    pub fn notify(&self) {
        self.notify_depth(0);
    }

    pub(crate) fn notify_mask_nofence(&self, events: u32) {
        if self.sub_count.load_relaxed() == 0 {
            return;
        }
        if self.waiter_count.load_relaxed() == 0 && (self.epoll_want_mask.load_relaxed() & events) == 0 {
            return;
        }
        self.notify_depth_nofence(0u8);
    }

    pub(crate) fn notify_depth(&self, depth: u8)
        decreases 8u8 - (if depth < 8u8 { depth } else { 8u8 }), 1int,
    {
        // Dekker barrier: order caller's readiness state write before checking
        // `sub_count`, pairing with `fence_seq_cst()` in `set_sub`/`set_epoll_sub`.
        crate::sysreg::fence_seq_cst();
        if self.sub_count.load_relaxed() == 0 {
            return;
        }
        self.notify_depth_nofence(depth);
    }

    fn notify_depth_nofence(&self, depth: u8)
        decreases 8u8 - (if depth < 8u8 { depth } else { 8u8 }), 0int,
    {
        if self.sub_count.load_relaxed() == 0 {
            return;
        }
        let _ = self.seq.fetch_add(1);
        let mut s_wq: [Option<Shared<WaitQueue>>; 4] = [None, None, None, None];
        let mut s_wq_n: usize = 0;
        let mut spill_wq: Vec<Shared<WaitQueue>> = Vec::new();
        let mut s_ep: [Option<(Shared<EpollCore>, usize, u32)>; 4] = [None, None, None, None];
        let mut s_ep_n: usize = 0;
        let mut spill_ep: Vec<(Shared<EpollCore>, usize, u32)> = Vec::new();
        {
            let mut g = self.state.lock_irqsave();
            let st = &mut *g;
            let mut wi: usize = 0;
            while wi < st.waiters.len()
                invariant 0 <= s_wq_n <= 4,
                decreases st.waiters.len() - wi,
            {
                if st.waiters[wi].strong_count() == 0 {
                    let _ = st.waiters.remove(wi);
                } else {
                    if let Some(wq) = st.waiters[wi].upgrade() {
                        if s_wq_n < 4 {
                            s_wq[s_wq_n] = Some(wq);
                            s_wq_n += 1;
                        } else {
                            spill_wq.push(wq);
                        }
                    }
                    wi += 1;
                }
            }
            let mut mask_all: u32 = 0;
            let mut ei: usize = 0;
            while ei < st.epolls.len()
                invariant
                    0 <= s_wq_n <= 4,
                    0 <= s_ep_n <= 4,
                decreases st.epolls.len() - ei,
            {
                if st.epolls[ei].0.strong_count() == 0 {
                    let _ = st.epolls.remove(ei);
                } else {
                    mask_all |= st.epolls[ei].3;
                    if let Some(ep) = st.epolls[ei].0.upgrade() {
                        let item = (ep, st.epolls[ei].1, st.epolls[ei].2);
                        if s_ep_n < 4 {
                            s_ep[s_ep_n] = Some(item);
                            s_ep_n += 1;
                        } else {
                            spill_ep.push(item);
                        }
                    }
                    ei += 1;
                }
            }
            #[verifier::truncate]
            let wcnt = st.waiters.len() as u32;
            #[verifier::truncate]
            let cnt = (st.waiters.len().saturating_add(st.epolls.len())) as u32;
            self.waiter_count.store(wcnt);
            self.epoll_want_mask.store(mask_all);
            self.sub_count.store(cnt);
        }
        if depth < 8u8 {
            let mut si: usize = 0;
            while si < s_ep_n
                invariant
                    depth < 8u8,
                    0 <= si <= s_ep_n <= 4,
                decreases s_ep_n - si,
            {
                if let Some((ref ep, slot, gen)) = s_ep[si] {
                    ep.mark_ready_depth(slot, gen, depth + 1u8);
                }
                si += 1;
            }
            let mut ei: usize = 0;
            while ei < spill_ep.len()
                invariant
                    depth < 8u8,
                    0 <= ei <= spill_ep@.len(),
                decreases spill_ep.len() - ei,
            {
                let (ref ep, slot, gen) = spill_ep[ei];
                ep.mark_ready_depth(slot, gen, depth + 1u8);
                ei += 1;
            }
        }
        let mut wi: usize = 0;
        while wi < s_wq_n
            invariant 0 <= wi <= s_wq_n <= 4,
            decreases s_wq_n - wi,
        {
            if let Some(ref wq) = s_wq[wi] {
                wq.wake_all();
            }
            wi += 1;
        }
        let mut li: usize = 0;
        while li < spill_wq.len()
            decreases spill_wq.len() - li,
        {
            spill_wq[li].wake_all();
            li += 1;
        }
    }
}

exec static GLOBAL_POLL_HUB: PollHub = PollHub::new();

pub fn global_poll_hub() -> &'static PollHub {
    &GLOBAL_POLL_HUB
}

/// Set only if a process ever polls/epolls a `signalfd` created by a different PID (fork inheritance).
pub exec static SIGNALFD_CROSS_PROC: AtomicBoolCell = AtomicBoolCell::new(false);

/// Targets whose readiness transitions always notify their `PollHub` (safe for O(ready) epoll/poll).
/// `SignalFd` uses the owning process's `signalfd_hub` directly (eliminating global PollHub wakeups).
pub(crate) fn epoll_watch_hub(f: &File) -> Option<&PollHub> {
    match &f.kind {
        Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => Some(&p.hub),
        Kind::Socket(sk) => Some(&sk.0.common().hub),
        Kind::Inode { .. } => match &f.psi {
            Some(p) => Some(&p.hub),
            None => None,
        },
        Kind::Chr { .. } => match &f.chr_hub {
            Some(h) => Some(&**h),
            None => None,
        },
        Kind::Anon(a) => {
            if let Some(e) = a.as_eventfd() { Some(&e.hub) }
            else if let Some(t) = a.as_timerfd() { Some(&t.core.hub) }
            else if let Some(i) = a.as_inotify() { Some(&i.core.hub) }
            else if let Some(ep) = a.as_epoll() { Some(&ep.core.hub) }
            else if let Some(m) = a.as_bpf_map() { m.rb_hub.as_ref() }
            else if let Some(pe) = a.as_perf_event() { Some(&pe.core.hub) }
            else if let Some(u) = a.as_io_uring() { Some(&u.core.hub) }
            else if let Some(pf) = a.as_pidfd() { Some(&pf.core.hub) }
            else if let Some(sf) = a.as_signalfd() {
                #[verifier::truncate]
                let cur_pid = (crate::sched::current_syscall_fast_flags() >> 32) as u32;
                if cur_pid != 0 && cur_pid == sf.owner_pid {
                    Some(&*sf.proc_hub)
                } else {
                    SIGNALFD_CROSS_PROC.store(true);
                    None
                }
            }
            else { None }
        }
    }
}

fn poll_hubs_seq_changed(files: &[Shared<File>], hub_idxs: &[usize], seqs: &[u64]) -> bool {
    let mut hi: usize = 0;
    while hi < hub_idxs.len() && hi < seqs.len()
        invariant
            0 <= hi <= hub_idxs@.len(),
            0 <= hi <= seqs@.len(),
        decreases hub_idxs@.len() - hi,
    {
        let idx = hub_idxs[hi];
        if idx < files.len() {
            if let Some(h) = epoll_watch_hub(&files[idx]) {
                if h.seq.load() != seqs[hi] {
                    return true;
                }
            }
        }
        hi += 1;
    }
    false
}

/// Event-driven poll/select wait subscribing directly to each watched file's `PollHub`,
/// falling back to `global_poll_hub()` only for non-hubbed FD types or when requested.
#[verifier::exec_allows_no_decreases_clause]
pub fn poll_wait_event_driven_files(
    files: &[Shared<File>],
    force_global: bool,
    check: impl Fn() -> Result<usize, i32>,
    timeout_ns: Option<u64>,
    sigmask: u64,
) -> (res: R)
    requires
        check.requires(()),
{
    let old = if sigmask != 0 {
        let t = match crate::process::current_thread() {
            Some(th) => th,
            None => return Err(EINVAL),
        };
        let m: u64 = match read_val(sigmask) {
            Ok(v) => v,
            Err(_) => return Err(EFAULT),
        };
        Some(t.sigmask.swap(sanitize_poll_sigmask(m)))
    } else {
        None
    };
    let fast_r: Option<R> = match check() {
        Ok(n) if n > 0 => Some(Ok(n as i64)),
        Err(e) => Some(Err(e)),
        Ok(_) => if timeout_ns == Some(0) { Some(Ok(0)) } else { None },
    };
    if let Some(r0) = fast_r {
        if let (Some(old), Some(t)) = (old, crate::process::current_thread()) {
            let interrupted = match &r0 {
                Err(e) => crate::signal::call_mask_outlives_return(*e),
                Ok(_) => false,
            };
            if interrupted {
                *t.saved_mask.lock_irqsave() = Some(old);
                t.has_saved_mask.store(true);
            } else {
                t.sigmask.store(old);
            }
        }
        return r0;
    }
    let deadline = match timeout_ns {
        Some(t) => Some(poll_deadline_after(crate::time::now_ns(), t)),
        None => None,
    };
    let mut hub_idxs: Vec<usize> = Vec::new();
    let mut need_global = force_global;
    let mut fi: usize = 0;
    while fi < files.len()
        invariant 0 <= fi <= files@.len(),
        decreases files@.len() - fi,
    {
        if epoll_watch_hub(&files[fi]).is_some() {
            hub_idxs.push(fi);
        } else {
            need_global = true;
        }
        fi += 1;
    }
    let waiter = Shared::new(WaitQueue::with_class(&EPOLL_WAIT_WQ_CLASS));
    let mut hi: usize = 0;
    while hi < hub_idxs.len()
        invariant 0 <= hi <= hub_idxs@.len(),
        decreases hub_idxs@.len() - hi,
    {
        let idx = hub_idxs[hi];
        if idx < files.len() {
            if let Some(h) = epoll_watch_hub(&files[idx]) {
                h.set_sub(&waiter, true);
            }
        }
        hi += 1;
    }
    if need_global {
        global_poll_hub().set_sub(&waiter, true);
    }
    let mut seqs: Vec<u64> = Vec::with_capacity(hub_idxs.len());
    #[allow(unused_assignments)]
    let mut r: R = Ok(0);
    loop
        invariant
            check.requires(()),
    {
        seqs.clear();
        let mut si: usize = 0;
        while si < hub_idxs.len()
            invariant 0 <= si <= hub_idxs@.len(),
            decreases hub_idxs@.len() - si,
        {
            let idx = hub_idxs[si];
            let sq = if idx < files.len() {
                match epoll_watch_hub(&files[idx]) {
                    Some(h) => h.seq.load(),
                    None => 0u64,
                }
            } else {
                0u64
            };
            seqs.push(sq);
            si += 1;
        }
        let g_seq = if need_global { global_poll_hub().seq.load() } else { 0 };
        match check() {
            Ok(n) if n > 0 => {
                r = Ok(n as i64);
                break;
            }
            Ok(_) => {}
            Err(e) => {
                r = Err(e);
                break;
            }
        }
        let expired = match deadline {
            Some(d) => crate::time::now_ns() >= d,
            None => false,
        };
        if expired {
            r = Ok(0);
            break;
        }
        if crate::signal::pending_for_current() {
            r = Err(crate::signal::ERESTARTNOHAND);
            break;
        }
        // All pollable non-hubbed FD types notify `global_poll_hub()` on state
        // transitions, so wait directly until `deadline` without periodic timer polling.
        waiter.wait_until_deadline(
            || {
                poll_hubs_seq_changed(files, &hub_idxs, &seqs)
                    || (need_global && global_poll_hub().seq.load() != g_seq)
            },
            deadline,
            true,
        );
    }
    let mut ui: usize = 0;
    while ui < hub_idxs.len()
        invariant 0 <= ui <= hub_idxs@.len(),
        decreases hub_idxs@.len() - ui,
    {
        let idx = hub_idxs[ui];
        if idx < files.len() {
            if let Some(h) = epoll_watch_hub(&files[idx]) {
                h.set_sub(&waiter, false);
            }
        }
        ui += 1;
    }
    if need_global {
        global_poll_hub().set_sub(&waiter, false);
    }
    if let (Some(old), Some(t)) = (old, crate::process::current_thread()) {
        let interrupted = match &r {
            Err(e) => crate::signal::call_mask_outlives_return(*e),
            Ok(_) => false,
        };
        if interrupted {
            *t.saved_mask.lock_irqsave() = Some(old);
            t.has_saved_mask.store(true);
        } else {
            t.sigmask.store(old);
        }
    }
    r
}

pub fn poll_wait_event_driven(check: impl Fn() -> Result<usize, i32>, timeout_ns: Option<u64>, sigmask: u64) -> (res: R)
    requires
        check.requires(()),
{
    poll_wait_event_driven_files(&[], true, check, timeout_ns, sigmask)
}

pub fn install_anon(a: AnonHandle, flags: u32) -> R {
    const NONBLOCK: u32 = 0o4000;
    const CLOEXEC: u32 = 0o2000000;
    let f = File::new(Kind::Anon(a), process::O_RDWR | (flags & NONBLOCK));
    let t = crate::syscall::files()?;
    match t.alloc(0, process::Fd { file: f, cloexec: flags & CLOEXEC != 0 }) {
        Ok(x) => Ok(x as i64),
        Err(e) => Err(e),
    }
}

exec static ANON_WQ_CLASS: LockClass = LockClass::new("anon_wq");
exec static EV_CLASS: LockClass = LockClass::new("eventfd");

// ---- eventfd ----------------------------------------------------------------------------

pub struct EventFd {
    id: u64,
    count: AtomicU64Cell,
    waiters: AtomicU32Cell,
    semaphore: bool,
    wq: WaitQueue,
    edge_gen: AtomicU64Cell,
    pub(crate) hub: PollHub,
}

impl EventFd {
    pub fn signal(&self, v: u64) {
        if v == 0 { return; }
        let mut tries: usize = 0;
        while tries < 256
            decreases 256usize - tries,
        {
            let cur = self.count.load();
            let next = eventfd_signal_step(cur.min(EFD_MAX_COUNT), v);
            if self.count.compare_exchange(cur, next).is_ok() {
                break;
            }
            tries += 1;
        }
        let _ = self.edge_gen.fetch_add(1);
        if self.waiters.load_relaxed() != 0 {
            self.wq.wake_all();
        }
        self.hub.notify();
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn read_u64(&self, nb: bool) -> Result<u64, i32> {
        let v: u64;
        loop {
            let cur = self.count.load_relaxed();
            if cur > 0 {
                if !self.semaphore && cur <= EFD_MAX_COUNT {
                    let prev = self.count.swap(0);
                    if prev > 0 {
                        v = prev.min(EFD_MAX_COUNT);
                        break;
                    }
                    continue;
                }
                let clamped = cur.min(EFD_MAX_COUNT);
                let (val, next) = eventfd_read_step(clamped, self.semaphore)?;
                if self.count.compare_exchange(cur, next).is_ok() {
                    v = val;
                    break;
                }
                continue;
            }
            if nb { return Err(EAGAIN); }
            let _ = self.waiters.fetch_add(1);
            let ok = self.wq.wait_until_deadline(|| self.count.load() > 0, None, true);
            let _ = self.waiters.fetch_sub(1);
            if !ok && crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
        }
        if self.waiters.load() != 0 {
            self.wq.wake_all_sync_nofence();
        }
        if self.hub.sub_count.load() != 0 {
            let _ = self.edge_gen.fetch_add(1);
            self.hub.notify_mask_nofence(0x004u32);
        }
        Ok(v)
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub(crate) fn write_u64(&self, v: u64, nb: bool) -> R {
        if v >= u64::MAX { return Err(EINVAL); }
        loop
            invariant v < u64::MAX,
        {
            let cur = self.count.load_relaxed();
            let clamped = cur.min(EFD_MAX_COUNT);
            if eventfd_write_can_add(clamped, v) {
                let next = eventfd_write_step(clamped, v)?;
                if self.count.compare_exchange(cur, next).is_ok() {
                    break;
                }
                continue;
            }
            if nb { return Err(EAGAIN); }
            let _ = self.waiters.fetch_add(1);
            let ok = self.wq.wait_until_deadline(
                || {
                    if v >= u64::MAX {
                        true
                    } else {
                        eventfd_write_can_add(self.count.load().min(EFD_MAX_COUNT), v)
                    }
                },
                None,
                true,
            );
            let _ = self.waiters.fetch_sub(1);
            if !ok && crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
        }
        if self.waiters.load() != 0 {
            self.wq.wake_all_sync_nofence();
        }
        if self.hub.sub_count.load() != 0 {
            let _ = self.edge_gen.fetch_add(1);
            self.hub.notify_mask_nofence(0x001u32);
        }
        Ok(8)
    }
}

impl AnonFile for EventFd {
    fn name(&self) -> &'static str { "[eventfd]" }
    fn anon_id(&self) -> u64 { self.id }
    fn read(&self, buf: &mut [u8], nb: bool) -> R {
        if buf.len() < 8 { return Err(EINVAL); }
        let v = self.read_u64(nb)?;
        vfs::vops::slice_copy(&mut buf[..8], &vfs::vops::u64_to_le(v));
        Ok(8)
    }
    fn write(&self, buf: &[u8], nb: bool) -> R {
        // eventfd_write(): count != sizeof(u64) is EINVAL.
        if buf.len() != 8 { return Err(EINVAL); }
        let v = vfs::vops::u64_from_le([buf[0], buf[1], buf[2], buf[3], buf[4], buf[5], buf[6], buf[7]]);
        self.write_u64(v, nb)
    }
    fn poll(&self) -> u16 {
        let c = self.count.load().min(EFD_MAX_COUNT);
        eventfd_poll_mask(c)
    }
}

pub fn sys_eventfd2(init: u32, flags: u32) -> R {
    validate_eventfd_flags(flags)?;
    install_anon(
        AnonHandle::EventFd(Arc::new(EventFd {
            id: NEXT_ANON_ID.fetch_add(1),
            count: AtomicU64Cell::new(init as u64),
            waiters: AtomicU32Cell::new(0),
            semaphore: flags & EFD_SEMAPHORE != 0,
            wq: WaitQueue::with_class(&ANON_WQ_CLASS),
            edge_gen: AtomicU64Cell::new(0),
            hub: PollHub::new(),
        })),
        flags,
    )
}

// ---- timerfd ----------------------------------------------------------------------------

#[derive(Clone, Copy)]
struct TimerFdState {
    expiry: u64,      // clock time, 0 = disarmed
    interval: u64,
    gen: u64,
    expirations: u64,
    armed_cpu: usize,
    armed_seq: u64,   // 0 = no pending hrtimer
}

pub(crate) struct TimerFdCore {
    clock: u32,
    st: SpinLock<TimerFdState>,
    wq: WaitQueue,
    me: WeakShared<TimerFdCore>,
    edge_gen: AtomicU64Cell,
    hub: PollHub,
}

pub struct TimerFd {
    core: Shared<TimerFdCore>,
}

impl TimerFd {
    fn drop_inner(&mut self) {
        let (old_cpu, old_seq) = {
            let mut sg = self.core.st.lock_irqsave();
            let s = &mut *sg;
            s.gen = s.gen.wrapping_add(1);
            s.expiry = 0;
            let h = (s.armed_cpu, s.armed_seq);
            s.armed_seq = 0;
            h
        };
        if old_seq != 0 {
            let _ = crate::time::cancel_timer(old_cpu, old_seq);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for TimerFd {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub(crate) fn timerfd_fire_cb(w: WeakShared<TimerFdCore>, gen: u64, clock: u32) {
    let t = match w.upgrade() {
        Some(tc) => tc,
        None => return,
    };
    let next = {
        let mut sg = t.st.lock_irqsave();
        let s = &mut *sg;
        if s.gen != gen || s.expiry == 0 { return; }
        s.armed_seq = 0;
        let now = if s.interval > 0 {
            if crate::signal::clock_is_wall_time(clock) { crate::time::realtime_ns() } else { crate::time::now_ns() }
        } else {
            0
        };
        let (new_expiry, new_exp, arm_at) = timerfd_fire_step(s.expiry, s.interval, s.expirations, now);
        s.expiry = new_expiry;
        s.expirations = new_exp;
        if arm_at != 0 { Some((arm_at.saturating_sub(now), gen)) } else { None }
    };
    let _ = t.edge_gen.fetch_add(1);
    t.wq.wake_all();
    t.hub.notify();
    if let Some((delay, g)) = next { t.arm_delay(delay, g); }
}

impl TimerFdCore {
    fn arm_delay(&self, delay: u64, gen: u64) {
        let w = self.me.clone();
        let clock = self.clock;
        let (cpu, seq) = crate::time::start_timer_id(delay, crate::time::Action::TimerFd(w, gen, clock));
        let cancel_new = {
            let mut sg = self.st.lock_irqsave();
            let s = &mut *sg;
            if s.gen == gen && s.expiry != 0 {
                s.armed_cpu = cpu;
                s.armed_seq = seq;
                false
            } else {
                true
            }
        };
        if cancel_new {
            let _ = crate::time::cancel_timer(cpu, seq);
        }
    }
}

impl AnonFile for TimerFd {
    fn name(&self) -> &'static str { "[timerfd]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.core) }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, buf: &mut [u8], nb: bool) -> R {
        if buf.len() < 8 { return Err(EINVAL); }
        while self.core.st.lock_irqsave().expirations == 0 {
            if nb { return Err(EAGAIN); }
            if !self.core.wq.wait_until_deadline(|| self.core.st.lock_irqsave().expirations > 0, None, true)
                && crate::signal::pending_for_current()
            {
                return Err(crate::signal::ERESTARTSYS);
            }
        }
        let n = { let mut s = self.core.st.lock_irqsave(); let n = s.expirations; s.expirations = 0; n };
        if n == 0 { return Err(EAGAIN); }
        let _ = self.core.edge_gen.fetch_add(1);
        self.core.hub.notify();
        anon_put_u64_le(buf, 0, n);
        Ok(8)
    }
    fn poll(&self) -> u16 { if self.core.st.lock_irqsave().expirations > 0 { POLLIN } else { 0 } }
}

pub fn sys_timerfd_create(clock: u32, flags: u32) -> R {
    if !matches!(clock, 0 | 1 | 7 | 8 | 9) { return Err(EINVAL); }
    if (clock == 8 || clock == 9) && !crate::perm::has(crate::perm::CAP_WAKE_ALARM) {
        return Err(EPERM);
    }
    if flags & !(0o4000 | 0o2000000) != 0 { return Err(EINVAL); }
    let core = Shared::<TimerFdCore>::new_cyclic(|me| TimerFdCore {
        clock,
        st: SpinLock::new(&EV_CLASS, TimerFdState {
            expiry: 0,
            interval: 0,
            gen: 0,
            expirations: 0,
            armed_cpu: 0,
            armed_seq: 0,
        }),
        wq: WaitQueue::with_class(&ANON_WQ_CLASS),
        me,
        edge_gen: AtomicU64Cell::new(0),
        hub: PollHub::new(),
    });
    install_anon(AnonHandle::TimerFd(Arc::new(TimerFd { core })), flags)
}

pub fn sys_timerfd_settime(fd: i32, flags: u32, new: u64, old: u64) -> R {
    const ABSTIME: u32 = 1;
    if flags & !3 != 0 { return Err(EINVAL); }
    let f = crate::syscall::file(fd)?;
    let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
    let t = match a.as_timerfd() { Some(tf) => &tf.core, None => return Err(EINVAL) };
    let v: [i64; 4] = match read_val(new) { Ok(x) => x, Err(_) => return Err(EFAULT) };
    let interval = validate_timerfd_timespec(v[0], v[1])?;
    let value = validate_timerfd_timespec(v[2], v[3])?;
    let now = if t.clock == 0 || t.clock == 8 { crate::time::realtime_ns() } else { crate::time::now_ns() };
    if old != 0 {
        let s = *t.st.lock_irqsave();
        let left = timerfd_left_ns(s.expiry, now);
        let (isec, insec) = ns_to_sec_nsec(s.interval);
        let (vsec, vnsec) = ns_to_sec_nsec(left);
        if write_val(old, &[isec, insec, vsec, vnsec]).is_err() {
            return Err(EFAULT);
        }
    }
    let (at, gen, old_cpu, old_seq) = {
        let mut sg = t.st.lock_irqsave();
        let s = &mut *sg;
        let oc = s.armed_cpu;
        let os = s.armed_seq;
        s.armed_seq = 0;
        s.gen = s.gen.wrapping_add(1);
        s.interval = interval;
        s.expirations = 0;
        s.expiry = if value == 0 {
            0
        } else if flags & ABSTIME != 0 {
            let off = crate::nsproxy::timens_offset_ns(t.clock);
            let val_i = value as i128;
            let max_u64 = u64::MAX as i128;
            if off >= val_i {
                1u64
            } else if off >= 0 {
                let diff = val_i - off;
                if diff <= 1 { 1u64 } else { diff as u64 }
            } else if off < -max_u64 {
                u64::MAX
            } else {
                let diff = val_i - off;
                if diff <= 1 { 1u64 } else if diff > max_u64 { u64::MAX } else { diff as u64 }
            }
        } else {
            timerfd_add_rel_sat(now, value)
        };
        (s.expiry, s.gen, oc, os)
    };
    if old_seq != 0 {
        let _ = crate::time::cancel_timer(old_cpu, old_seq);
    }
    let _ = t.edge_gen.fetch_add(1);
    t.hub.notify();
    if at != 0 {
        t.arm_delay(at.saturating_sub(now), gen);
    }
    Ok(0)
}

pub fn sys_timerfd_gettime(fd: i32, out: u64) -> R {
    let f = crate::syscall::file(fd)?;
    let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
    let t = match a.as_timerfd() { Some(tf) => &tf.core, None => return Err(EINVAL) };
    let s = *t.st.lock_irqsave();
    let now = if t.clock == 0 || t.clock == 8 { crate::time::realtime_ns() } else { crate::time::now_ns() };
    let left = timerfd_left_ns(s.expiry, now);
    let (isec, insec) = ns_to_sec_nsec(s.interval);
    let (vsec, vnsec) = ns_to_sec_nsec(left);
    if write_val(out, &[isec, insec, vsec, vnsec]).is_err() {
        return Err(EFAULT);
    }
    Ok(0)
}

// ---- epoll ------------------------------------------------------------------------------

struct Watch {
    gen: u32,
    file: WeakShared<File>,
    ep_target: Option<WeakShared<EpollCore>>,
    has_hub: bool,
    events: AtomicU32Cell,
    data: AtomicU64Cell,
    last: AtomicU32Cell,
    last_gen: AtomicU64Cell,
    disabled: AtomicBoolCell,
    wakeup: AtomicBoolCell,
}

struct EpollInner {
    slots: Vec<Option<Shared<Watch>>>,
    free_slots: Vec<usize>,
    fd_index: BTreeMap<(i32, u64), usize>,
    always_poll: Vec<usize>,
    next_gen: u32,
}

exec static EPOLL_WAKEUP_CLASS: LockClass = LockClass::new("epoll_wakeup");
exec static EPOLL_WAKEUP_WATCHES: SpinLock<Vec<WeakShared<Watch>>> = SpinLock::new(&EPOLL_WAKEUP_CLASS, Vec::new());
pub exec static EPOLL_HAS_WAKEUP: AtomicBoolCell = AtomicBoolCell::new(false);

fn register_epoll_wakeup(w: &Shared<Watch>) {
    let mut wg = EPOLL_WAKEUP_WATCHES.lock_irqsave();
    let wid = Shared::id(w);
    let mut kept: Vec<WeakShared<Watch>> = Vec::new();
    let mut found = false;
    {
        let wgv = &*wg;
        let wn = wgv.len();
        let mut i: usize = 0;
        while i < wn
            invariant 0 <= i <= wn, wn == wgv@.len(),
            decreases wn - i,
        {
            if let Some(a) = wgv[i].upgrade() {
                if Shared::id(&a) == wid {
                    found = true;
                }
                kept.push(wgv[i].clone());
            }
            i += 1;
        }
    }
    if !found && kept.len() < 4096 {
        kept.push(Shared::downgrade(w));
    }
    *wg = kept;
    EPOLL_HAS_WAKEUP.store(!(&*wg).is_empty());
}

pub fn has_active_epoll_wakeup() -> bool {
    if !EPOLL_HAS_WAKEUP.load_relaxed() {
        return false;
    }
    let mut live: Vec<(Shared<Watch>, Shared<File>)> = Vec::new();
    {
        let mut wg = EPOLL_WAKEUP_WATCHES.lock_irqsave();
        let mut kept: Vec<WeakShared<Watch>> = Vec::new();
        {
            let wgv = &*wg;
            let wn = wgv.len();
            let mut i: usize = 0;
            while i < wn
                invariant 0 <= i <= wn, wn == wgv@.len(),
                decreases wn - i,
            {
                if let Some(w) = wgv[i].upgrade() {
                    if w.wakeup.load_relaxed() {
                        if let Some(f) = w.file.upgrade() {
                            if !w.disabled.load_relaxed() {
                                live.push((w, f));
                            }
                            kept.push(wgv[i].clone());
                        }
                    }
                }
                i += 1;
            }
        }
        *wg = kept;
        EPOLL_HAS_WAKEUP.store(!(&*wg).is_empty());
    }
    let mut ai: usize = 0;
    while ai < live.len()
        invariant 0 <= ai <= live@.len(),
        decreases live@.len() - ai,
    {
        let (ref w, ref f) = live[ai];
        #[verifier::truncate]
        let ev16 = (w.events.load_relaxed() & 0xffffu32) as u16;
        let want = ev16 | crate::syscall::POLLERR | crate::syscall::POLLHUP;
        let revents = crate::syscall::poll_file_non_epoll(f, want, false);
        if (revents & want) != 0 {
            return true;
        }
        ai += 1;
    }
    false
}

struct EpollReadyQueue {
    items: VecDeque<(usize, u32)>,
    queued: Vec<bool>,
    watches: Vec<Option<(u32, Shared<Watch>)>>,
}

pub(crate) struct EpollCore {
    inner: SpinLock<EpollInner>,
    ready: SpinLock<EpollReadyQueue>,
    #[allow(dead_code)]
    me: WeakShared<EpollCore>,
    edge_gen: AtomicU64Cell,
    ctl_gen: AtomicU64Cell,
    wait_seq: AtomicU64Cell,
    always_poll_count: AtomicU32Cell,
    wait_wq: WaitQueue,
    hub: PollHub,
}

pub struct Epoll {
    core: Shared<EpollCore>,
}

impl Epoll {
    fn drop_inner(&mut self) {
        let my_id = Shared::id(&self.core);
        let mut all = ALL_EPOLLS.lock_irqsave();
        let all_v = &mut *all;
        let mut i: usize = 0;
        while i < all_v.len()
            decreases all_v.len() - i,
        {
            if all_v[i].strong_count() == 0 || all_v[i].id() == my_id {
                let _ = all_v.remove(i);
            } else {
                i += 1;
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Epoll {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl AnonFile for Epoll {
    fn name(&self) -> &'static str { "[eventpoll]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.core) }
    fn poll(&self) -> u16 {
        let mut tmp = [(0u32, 0u64); EPOLL_OUT_STACK_CAP];
        let mut heap = Vec::new();
        if self.core.poll_ready_into(false, 1, &mut tmp, &mut heap) > 0 { POLLIN } else { 0 }
    }
}

#[allow(dead_code)]
pub trait EpollPollFileHook: Send + Sync {
    fn poll_file_ex(&self, f: &File, want: u16, consume: bool) -> u16;
}

pub fn set_epoll_poll_file_hook(_h: &'static dyn EpollPollFileHook) {
    // Direct dispatch to crate::syscall::poll_file_ex avoids a global SpinLock per watch poll.
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn dispatch_poll_file_ex(f: &File, want: u16, consume: bool, depth: u8) -> u16
    decreases 6u8 - (if depth < 6u8 { depth } else { 6u8 }), 0int,
{
    if let Kind::Anon(a) = &f.kind {
        if let Some(sub_ep) = a.as_epoll() {
            if depth < 5u8 {
                let mut tmp = [(0u32, 0u64); EPOLL_OUT_STACK_CAP];
                let mut heap = Vec::new();
                let r = if sub_ep.core.poll_ready_into_depth(false, 1, &mut tmp, &mut heap, depth + 1u8) > 0 {
                    POLLIN
                } else {
                    0
                };
                return r & want;
            }
            return 0;
        }
    }
    crate::syscall::poll_file_non_epoll(f, want, consume)
}

exec static EP_CLASS: LockClass = LockClass::new("eventpoll");
exec static EP_READY_CLASS: LockClass = LockClass::new("eventpoll_ready");
exec static ALL_EPOLLS_CLASS: LockClass = LockClass::new("all_epolls");
exec static ALL_EPOLLS: SpinLock<Vec<WeakShared<EpollCore>>> = SpinLock::new(&ALL_EPOLLS_CLASS, Vec::new());

const EPOLL_READY_BATCH: usize = 32;
const EPOLL_OUT_STACK_CAP: usize = 32;

fn file_edge_gen(f: &File) -> u64 {
    match &f.kind {
        Kind::Socket(sk) => sk.0.common().edge_gen.load_relaxed(),
        Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => p.edge_gen.load_relaxed(),
        Kind::Inode { fs, loc, .. } => match &f.psi {
            Some(p) => p.edge_gen.load_relaxed(),
            None => match crate::cgroup::cgroup_event_gen(fs.name(), loc.ino) {
                Some(g) => g,
                None => 0,
            },
        },
        Kind::Anon(a) => {
            if let Some(e) = a.as_eventfd() { e.edge_gen.load_relaxed() }
            else if let Some(t) = a.as_timerfd() { t.core.edge_gen.load_relaxed() }
            else if let Some(s) = a.as_signalfd() { s.edge_gen.load_relaxed() }
            else if let Some(io) = a.as_inotify() { io.core.edge_gen.load_relaxed() }
            else if let Some(ep) = a.as_epoll() { ep.core.edge_gen.load_relaxed() }
            else if let Some(u) = a.as_io_uring() { u.core.edge_gen.load_relaxed() }
            else if let Some(pf) = a.as_pidfd() { pf.core.edge_gen.load_relaxed() }
            else { 0 }
        }
        _ => 0,
    }
}

fn ready_queue_set_watch(q: &mut EpollReadyQueue, slot: usize, w: Option<(u32, Shared<Watch>)>) {
    if slot >= q.watches.len() {
        if w.is_none() {
            return;
        }
        let need = slot.saturating_add(1);
        while q.watches.len() < need
            decreases need - q.watches.len(),
        {
            q.watches.push(None);
        }
    }
    if slot < q.watches.len() {
        q.watches[slot] = w;
    }
}

fn ready_queue_push(q: &mut EpollReadyQueue, slot: usize, gen: u32) {
    if slot >= q.queued.len() {
        let need = slot.saturating_add(1);
        while q.queued.len() < need
            decreases need - q.queued.len(),
        {
            q.queued.push(false);
        }
    }
    if slot < q.queued.len() && !q.queued[slot] {
        q.queued[slot] = true;
        q.items.push_back((slot, gen));
    }
}

impl EpollCore {
    pub(crate) fn mark_ready_depth(&self, slot: usize, gen: u32, depth: u8)
        decreases 8u8 - (if depth < 8u8 { depth } else { 8u8 }), 2int,
    {
        {
            let mut q = self.ready.lock_irqsave();
            ready_queue_push(&mut *q, slot, gen);
            let _ = self.edge_gen.fetch_add(1);
        }
        let _ = self.wait_seq.fetch_add(1);
        if self.wait_wq.has_waiters_seqcst() {
            let _ = self.wait_wq.wake_all_sync_nofence();
        }
        if depth < 8u8 && self.hub.sub_count.load() != 0 {
            self.hub.notify_depth(depth);
        }
    }

    fn eval_watch_and_emit(
        w: &Watch,
        f: &File,
        consume: bool,
        max: usize,
        out_count: &mut usize,
        out_stack: &mut [(u32, u64); EPOLL_OUT_STACK_CAP],
        out_heap: &mut Vec<(u32, u64)>,
        depth: u8,
    ) -> (keep_queued: bool)
        requires
            *old(out_count) <= max,
            *old(out_count) <= EPOLL_OUT_STACK_CAP + old(out_heap)@.len(),
        ensures
            *final(out_count) <= max,
            *final(out_count) <= EPOLL_OUT_STACK_CAP + final(out_heap)@.len(),
        decreases 6u8 - (if depth < 6u8 { depth } else { 6u8 }), 1int,
    {
        if *out_count >= max {
            return true;
        }
        if w.disabled.load_relaxed() {
            return false;
        }
        let ev = w.events.load_relaxed();
        let want = epoll_watch_want(ev);
        let raw_now = dispatch_poll_file_ex(f, want, consume, depth);
        let now = raw_now & want;
        let is_proc_ev = match &f.kind {
            Kind::Inode { fs, loc, .. } => {
                crate::procfs::proc_event_of(fs.name(), loc.ino).is_some()
                    || crate::cgroup::cgroup_event_gen(fs.name(), loc.ino).is_some()
            }
            _ => false,
        };
        let last = w.last.load_relaxed() as u16;
        if now & last != last {
            w.last.store((last & now) as u32);
        }
        let cur_gen = file_edge_gen(f);
        let last_gen = w.last_gen.load_relaxed();
        let ws = EpollWatchState { events: ev, last, last_gen, disabled: false };
        let (ev_out, next_ws) = epoll_eval_watch(ws, raw_now, cur_gen, consume, is_proc_ev);
        let ready_ev = match ev_out {
            Some(v) => v,
            None => return false,
        };
        if ev & EPOLLEXCLUSIVE != 0 {
            let ex_gen = cur_gen.max(1);
            let claim_opt = match &f.kind {
                Kind::Socket(sk) => Some(&sk.0.common().exclusive_claimed_gen),
                Kind::PipeRead(p) | Kind::PipeWrite(p) | Kind::PipeRW(p) => Some(&p.exclusive_claimed_gen),
                _ => None,
            };
            if let Some(claim) = claim_opt {
                if !consume {
                    if claim.load() >= ex_gen {
                        return false;
                    }
                } else if claim.fetch_max(ex_gen) >= ex_gen {
                    return false;
                }
            }
        }
        let data = w.data.load_relaxed();
        if *out_count < EPOLL_OUT_STACK_CAP {
            out_stack[*out_count] = (ready_ev, data);
        } else {
            out_heap.push((ready_ev, data));
        }
        *out_count = *out_count + 1;
        if consume {
            if (next_ws.last as u32) != w.last.load_relaxed() {
                w.last.store(next_ws.last as u32);
            }
            if next_ws.last_gen != last_gen {
                w.last_gen.store(next_ws.last_gen);
            }
            if next_ws.disabled {
                w.disabled.store(true);
            }
            (ev & EPOLLET) == 0 && !next_ws.disabled
        } else {
            true
        }
    }

    fn ctl_sync_ready(
        &self,
        watch_set: Option<(usize, u32, Shared<Watch>)>,
        watch_del: Option<usize>,
        queue_ready: Option<(usize, u32)>,
    ) {
        {
            let mut q = self.ready.lock_irqsave();
            let qr = &mut *q;
            if let Some((slot, gen, w)) = watch_set {
                ready_queue_set_watch(qr, slot, Some((gen, w)));
            }
            if let Some(slot) = watch_del {
                ready_queue_set_watch(qr, slot, None);
                if slot < qr.queued.len() {
                    qr.queued[slot] = false;
                }
            }
            if let Some((slot, gen)) = queue_ready {
                ready_queue_push(qr, slot, gen);
                let _ = self.edge_gen.fetch_add(1);
            }
        }
        if queue_ready.is_some() {
            let _ = self.wait_seq.fetch_add(1);
            if self.wait_wq.has_waiters_seqcst() {
                let _ = self.wait_wq.wake_all_sync_nofence();
            }
            if self.hub.sub_count.load() != 0 {
                self.hub.notify_depth(0u8);
            }
        }
    }

    fn poll_ready_one_fast(&self, consume: bool) -> Option<Option<(u32, u64)>> {
        if self.always_poll_count.load_relaxed() != 0 {
            return None;
        }
        let picked: Option<(usize, u32, Shared<Watch>, Shared<File>, u64)> = {
            let q = self.ready.lock_irqsave();
            let qr = &*q;
            let qn = qr.items.len();
            if qn == 0 {
                return Some(None);
            }
            if qn != 1 {
                None
            } else {
                let (slot, gen) = qr.items[0];
                if slot < qr.watches.len() {
                    match &qr.watches[slot] {
                        Some((wg, w)) if *wg == gen && w.ep_target.is_none() && !w.disabled.load_relaxed() => {
                            let ev = w.events.load_relaxed();
                            if (ev & (EPOLLET | EPOLLONESHOT | EPOLLEXCLUSIVE)) == 0 {
                                match w.file.upgrade() {
                                    Some(f) => Some((slot, gen, w.clone(), f, self.edge_gen.load_relaxed())),
                                    None => None,
                                }
                            } else {
                                None
                            }
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            }
        };
        let (slot, gen, w, f, pre_gen) = picked?;
        if w.disabled.load_relaxed() {
            return None;
        }
        let ev = w.events.load_relaxed();
        if (ev & (EPOLLET | EPOLLONESHOT | EPOLLEXCLUSIVE)) != 0 {
            return None;
        }
        let want = epoll_watch_want(ev);
        let raw_now = dispatch_poll_file_ex(&f, want, consume, 0u8);
        let now = raw_now & want;
        if now != 0 && !matches!(f.kind, Kind::Inode { .. }) {
            if consume {
                let now32 = now as u32;
                if now32 != w.last.load_relaxed() {
                    w.last.store_relaxed(now32);
                }
                let cur_gen = file_edge_gen(&f);
                if cur_gen != w.last_gen.load_relaxed() {
                    w.last_gen.store_relaxed(cur_gen);
                }
            }
            return Some(Some((now as u32, w.data.load_relaxed())));
        }
        let is_proc_ev = match &f.kind {
            Kind::Inode { fs, loc, .. } => {
                crate::procfs::proc_event_of(fs.name(), loc.ino).is_some()
                    || crate::cgroup::cgroup_event_gen(fs.name(), loc.ino).is_some()
            }
            _ => false,
        };
        let last = w.last.load_relaxed() as u16;
        if (now & last) != last {
            w.last.store_relaxed((last & now) as u32);
        }
        let cur_gen = file_edge_gen(&f);
        let last_gen = w.last_gen.load_relaxed();
        let ws = EpollWatchState { events: ev, last, last_gen, disabled: false };
        let (ev_out, next_ws) = epoll_eval_watch(ws, raw_now, cur_gen, consume, is_proc_ev);
        match ev_out {
            Some(ready_ev) => {
                if consume {
                    if (next_ws.last as u32) != w.last.load_relaxed() {
                        w.last.store_relaxed(next_ws.last as u32);
                    }
                    if next_ws.last_gen != last_gen {
                        w.last_gen.store_relaxed(next_ws.last_gen);
                    }
                }
                Some(Some((ready_ev, w.data.load_relaxed())))
            }
            None => {
                let mut q = self.ready.lock_irqsave();
                let qr = &mut *q;
                if self.edge_gen.load_relaxed() == pre_gen && qr.items.len() > 0 {
                    if qr.items[0].0 == slot && qr.items[0].1 == gen {
                        let _ = qr.items.pop_front();
                        if slot < qr.queued.len() {
                            qr.queued[slot] = false;
                        }
                    }
                }
                if qr.items.len() == 0 { Some(None) } else { None }
            }
        }
    }

    fn poll_ready_into(
        &self,
        consume: bool,
        max: usize,
        out_stack: &mut [(u32, u64); EPOLL_OUT_STACK_CAP],
        out_heap: &mut Vec<(u32, u64)>,
    ) -> (res: usize)
        requires
            old(out_heap)@.len() == 0,
        ensures
            res <= max,
            res <= EPOLL_OUT_STACK_CAP + final(out_heap)@.len(),
    {
        self.poll_ready_into_depth(consume, max, out_stack, out_heap, 0u8)
    }

    /// O(ready) readiness harvest across all watched FD types via `self.ready`,
    /// falling back only for the rare `always_poll` entries lacking a `PollHub`.
    fn poll_ready_into_depth(
        &self,
        consume: bool,
        max: usize,
        out_stack: &mut [(u32, u64); EPOLL_OUT_STACK_CAP],
        out_heap: &mut Vec<(u32, u64)>,
        depth: u8,
    ) -> (res: usize)
        requires
            old(out_heap)@.len() == 0,
        ensures
            res <= max,
            res <= EPOLL_OUT_STACK_CAP + final(out_heap)@.len(),
        decreases 6u8 - (if depth < 6u8 { depth } else { 6u8 }), 2int,
    {
        if max == 0 {
            return 0;
        }
        let mut out_count: usize = 0;

        // 1. Drain ready queue in stack-sized chunks up to the initial queue depth
        //    so re-queued LT entries wait for the next epoll_wait (Linux rdllist fairness).
        let mut remaining: usize = 0;
        let mut popped = [(0usize, 0u32); EPOLL_READY_BATCH];
        let mut requeue = [(0usize, 0u32); EPOLL_READY_BATCH];
        let mut s_res: [Option<(usize, u32, Shared<Watch>, Shared<File>)>; 4] = [None, None, None, None];
        let mut resolved: Vec<(usize, u32, Shared<Watch>, Shared<File>)> = Vec::new();
        let mut first_pass = true;

        while (first_pass || remaining > 0) && out_count < max
            invariant
                out_count <= max,
                out_count <= EPOLL_OUT_STACK_CAP + out_heap@.len(),
            decreases (if first_pass { 1usize } else { 0usize }), remaining,
        {
            let take_cap = if first_pass { EPOLL_READY_BATCH } else { remaining.min(EPOLL_READY_BATCH) };
            let mut pop_len: usize = 0;
            let mut need_inner: bool = false;
            let mut s_res_n: usize = 0;
            let mut total_popped: usize = 0;
            resolved.clear();
            {
                let mut q = self.ready.lock_irqsave();
                let qr = &mut *q;
                if first_pass {
                    remaining = qr.items.len();
                    first_pass = false;
                }
                let batch_lim = take_cap.min(remaining);
                while total_popped < batch_lim
                    invariant
                        0 <= total_popped <= batch_lim <= EPOLL_READY_BATCH,
                        0 <= pop_len <= total_popped,
                        0 <= s_res_n <= 4usize,
                    decreases batch_lim - total_popped,
                {
                    match qr.items.pop_front() {
                        Some((slot, gen)) => {
                            total_popped += 1;
                            if slot < qr.queued.len() {
                                qr.queued[slot] = false;
                            }
                            let mut fast_hit = false;
                            if slot < qr.watches.len() {
                                if let Some((wg, ref w)) = qr.watches[slot] {
                                    if wg == gen && !w.disabled.load_relaxed() {
                                        if let Some(f) = w.file.upgrade() {
                                            if s_res_n < 4usize {
                                                s_res[s_res_n] = Some((slot, gen, w.clone(), f));
                                                s_res_n += 1;
                                            } else {
                                                resolved.push((slot, gen, w.clone(), f));
                                            }
                                            fast_hit = true;
                                        }
                                    }
                                    if wg == gen {
                                        fast_hit = true;
                                    }
                                }
                            }
                            if !fast_hit {
                                popped[pop_len] = (slot, gen);
                                pop_len += 1;
                                need_inner = true;
                            }
                        }
                        None => break,
                    }
                }
                remaining = remaining.saturating_sub(total_popped);
            }
            if total_popped == 0 {
                break;
            }
            if pop_len == 0 && s_res_n == 0 && resolved.is_empty() {
                continue;
            }

            if need_inner {
                let g = self.inner.lock();
                let gw = &*g;
                let slen = gw.slots.len();
                let mut pi: usize = 0;
                while pi < pop_len
                    invariant
                        0 <= pi <= pop_len <= EPOLL_READY_BATCH,
                        slen == gw.slots@.len(),
                        0 <= s_res_n <= 4usize,
                    decreases pop_len - pi,
                {
                    let (slot, gen) = popped[pi];
                    pi += 1;
                    if slot < slen {
                        if let Some(ref w) = gw.slots[slot] {
                            if w.gen == gen && !w.disabled.load_relaxed() {
                                if let Some(f) = w.file.upgrade() {
                                    if s_res_n < 4usize {
                                        s_res[s_res_n] = Some((slot, gen, w.clone(), f));
                                        s_res_n += 1;
                                    } else {
                                        resolved.push((slot, gen, w.clone(), f));
                                    }
                                }
                            }
                        }
                    }
                }
            }

            let mut req_len: usize = 0;
            let mut si: usize = 0;
            while si < s_res_n
                invariant
                    0 <= si <= s_res_n <= 4usize,
                    out_count <= max,
                    out_count <= EPOLL_OUT_STACK_CAP + out_heap@.len(),
                    req_len <= EPOLL_READY_BATCH,
                decreases s_res_n - si,
            {
                if let Some((slot, gen, ref w, ref f)) = s_res[si] {
                    let keep = Self::eval_watch_and_emit(
                        &**w,
                        f,
                        consume,
                        max,
                        &mut out_count,
                        out_stack,
                        out_heap,
                        depth,
                    );
                    if keep && req_len < EPOLL_READY_BATCH {
                        requeue[req_len] = (slot, gen);
                        req_len += 1;
                    }
                }
                s_res[si] = None;
                si += 1;
            }
            let rlen = resolved.len();
            let mut ri: usize = 0;
            while ri < rlen
                invariant
                    0 <= ri <= rlen,
                    rlen == resolved@.len(),
                    out_count <= max,
                    out_count <= EPOLL_OUT_STACK_CAP + out_heap@.len(),
                    req_len <= EPOLL_READY_BATCH,
                decreases rlen - ri,
            {
                let (slot, gen, ref w, ref f) = resolved[ri];
                ri += 1;
                let keep = Self::eval_watch_and_emit(
                    &**w,
                    f,
                    consume,
                    max,
                    &mut out_count,
                    out_stack,
                    out_heap,
                    depth,
                );
                if keep && req_len < EPOLL_READY_BATCH {
                    requeue[req_len] = (slot, gen);
                    req_len += 1;
                }
            }

            if req_len > 0 {
                let mut q = self.ready.lock_irqsave();
                let qr = &mut *q;
                let mut rqi: usize = 0;
                while rqi < req_len
                    invariant
                        0 <= rqi <= req_len <= EPOLL_READY_BATCH,
                    decreases req_len - rqi,
                {
                    let (slot, gen) = requeue[rqi];
                    ready_queue_push(qr, slot, gen);
                    rqi += 1;
                }
            }
        }

        // 2. Fallback scan only for rare targets without a PollHub (e.g. signalfd, /proc, chr).
        if out_count < max && self.always_poll_count.load_relaxed() > 0 {
            resolved.clear();
            {
                let g = self.inner.lock();
                let gw = &*g;
                let slen = gw.slots.len();
                let alen = gw.always_poll.len();
                let mut ai: usize = 0;
                while ai < alen
                    invariant
                        0 <= ai <= alen,
                        alen == gw.always_poll@.len(),
                        slen == gw.slots@.len(),
                    decreases alen - ai,
                {
                    let slot = gw.always_poll[ai];
                    ai += 1;
                    if slot < slen {
                        if let Some(ref w) = gw.slots[slot] {
                            if !w.disabled.load_relaxed() {
                                if let Some(f) = w.file.upgrade() {
                                    resolved.push((slot, w.gen, w.clone(), f));
                                }
                            }
                        }
                    }
                }
            }
            let rlen = resolved.len();
            let mut ri: usize = 0;
            while ri < rlen && out_count < max
                invariant
                    0 <= ri <= rlen,
                    rlen == resolved@.len(),
                    out_count <= max,
                    out_count <= EPOLL_OUT_STACK_CAP + out_heap@.len(),
                decreases rlen - ri,
            {
                let (_, _, ref w, ref f) = resolved[ri];
                ri += 1;
                let _ = Self::eval_watch_and_emit(
                    &**w,
                    f,
                    consume,
                    max,
                    &mut out_count,
                    out_stack,
                    out_heap,
                    depth,
                );
            }
        }

        out_count
    }
}

pub fn sys_epoll_create1(flags: u32) -> R {
    if flags & !0o2000000 != 0 { return Err(EINVAL); }
    let core = Shared::<EpollCore>::new_cyclic(|me| EpollCore {
        inner: SpinLock::new(&EP_CLASS, EpollInner {
            slots: Vec::new(),
            free_slots: Vec::new(),
            fd_index: BTreeMap::new(),
            always_poll: Vec::new(),
            next_gen: 1,
        }),
        ready: SpinLock::new(&EP_READY_CLASS, EpollReadyQueue {
            items: VecDeque::new(),
            queued: Vec::new(),
            watches: Vec::new(),
        }),
        me,
        edge_gen: AtomicU64Cell::new(0),
        ctl_gen: AtomicU64Cell::new(0),
        wait_seq: AtomicU64Cell::new(0),
        always_poll_count: AtomicU32Cell::new(0),
        wait_wq: WaitQueue::with_class(&EPOLL_WAIT_WQ_CLASS),
        hub: PollHub::new(),
    });
    {
        let mut all = ALL_EPOLLS.lock_irqsave();
        let all_v = &mut *all;
        let mut i: usize = 0;
        while i < all_v.len()
            decreases all_v.len() - i,
        {
            if all_v[i].strong_count() == 0 {
                let _ = all_v.remove(i);
            } else {
                i += 1;
            }
        }
        all_v.push(Shared::downgrade(&core));
    }
    install_anon(AnonHandle::Epoll(Arc::new(Epoll { core })), flags)
}

pub fn sys_epoll_ctl(epfd: i32, op: u32, fd: i32, ev: u64) -> R {
    const ADD: u32 = 1;
    const DEL: u32 = 2;
    const MOD: u32 = 3;
    // Linux epoll_ctl(): the event is copied first (EFAULT), then both fds
    // are looked up (EBADF, O_PATH included), then the target must be
    // pollable (EPERM), and only then is a non-epoll epfd EINVAL.
    let (events, data) = if op != DEL {
        let e: [u32; 4] = match read_val(ev) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        (e[0], e[2] as u64 | (e[3] as u64) << 32)
    } else { (0, 0) };
    let ef = crate::syscall::file(epfd)?;
    if ef.is_path() {
        return Err(EBADF);
    }
    let target = crate::syscall::file(fd)?;
    if target.is_path() {
        return Err(EBADF);
    }
    match &target.kind {
        Kind::Inode { fs, loc, .. } => {
            if target.psi.is_none()
                && crate::procfs::proc_event_of(fs.name(), loc.ino).is_none()
                && crate::cgroup::cgroup_event_gen(fs.name(), loc.ino).is_none()
            {
                return Err(EPERM);
            }
        }
        Kind::Chr { dev, .. } => {
            if !dev.pollable() {
                return Err(EPERM);
            }
        }
        Kind::Anon(a) => {
            if a.as_fsctx().is_some() {
                return Err(EPERM);
            }
        }
        _ => {}
    }
    if Shared::ptr_eq(&ef, &target) { return Err(EINVAL); }
    let ep_anon = match &ef.kind {
        Kind::Anon(a) => match a.as_epoll() {
            Some(e) => e,
            None => return Err(EINVAL),
        },
        _ => return Err(EINVAL),
    };
    let ep = &ep_anon.core;
    epoll_ctl_validate_exclusive(op, events)?;

    let mut target_ep_weak: Option<WeakShared<EpollCore>> = None;
    if let Kind::Anon(t) = &target.kind {
        if let Some(inner_ep) = t.as_epoll() {
            if op == ADD && events & EPOLLEXCLUSIVE != 0 {
                return Err(EINVAL);
            }
            let target_arc = inner_ep.core.clone();
            target_ep_weak = Some(Shared::downgrade(&target_arc));
            if op == ADD {
                let mut live: Vec<Shared<EpollCore>> = Vec::new();
                {
                    let mut list = ALL_EPOLLS.lock_irqsave();
                    let list_v = &mut *list;
                    let mut i: usize = 0;
                    while i < list_v.len()
                        invariant
                            0 <= i <= list_v@.len(),
                        decreases list_v.len() - i,
                    {
                        if list_v[i].strong_count() == 0 {
                            let _ = list_v.remove(i);
                        } else {
                            if let Some(ep_c) = list_v[i].upgrade() {
                                live.push(ep_c);
                            }
                            i += 1;
                        }
                    }
                }
                let mut edges = Vec::with_capacity(live.len());
                let mut ni: usize = 0;
                while ni < live.len()
                    invariant
                        0 <= ni <= live@.len(),
                    decreases live.len() - ni,
                {
                    let node = &live[ni];
                    let id = Shared::id(node) as usize;
                    let mut children: Vec<usize> = Vec::new();
                    {
                        let ig = node.inner.lock_irqsave();
                        let slots = &ig.slots;
                        let wn = slots.len();
                        let mut wi: usize = 0;
                        while wi < wn
                            invariant
                                0 <= wi <= wn,
                                wn == slots@.len(),
                            decreases wn - wi,
                        {
                            if let Some(ref w) = slots[wi] {
                                if let Some(et) = &w.ep_target {
                                    if let Some(c) = et.upgrade() {
                                        children.push(Shared::id(&c) as usize);
                                    }
                                }
                            }
                            wi += 1;
                        }
                    }
                    edges.push((id, children));
                    ni += 1;
                }
                let ef_id = Shared::id(ep) as usize;
                let tgt_id = Shared::id(&target_arc) as usize;
                if epoll_reaches(&edges, tgt_id, ef_id) {
                    return Err(ELOOP);
                }
                let p_depth = epoll_parent_depth(&edges, ef_id, 0);
                let c_depth = epoll_child_depth(&edges, tgt_id, 0);
                if p_depth.saturating_add(1).saturating_add(c_depth) > 4 {
                    return Err(EINVAL);
                }
            }
        }
    }

    let target_id = Shared::id(&target);
    let target_has_hub = epoll_watch_hub(&target).is_some();
    let mut sub_add: Option<(usize, u32, u32)> = None;
    let mut sub_del: Option<(usize, Option<Shared<File>>)> = None;
    let mut watch_set: Option<(usize, u32, Shared<Watch>)> = None;
    let watch_del: Option<usize> = None;
    let mut queue_ready: Option<(usize, u32)> = None;
    let mut wake_reg: Option<Shared<Watch>> = None;
    let want_wake = op != DEL
        && (events & EPOLLWAKEUP) != 0
        && crate::perm::has(crate::perm::CAP_BLOCK_SUSPEND);

    let ctl_res: R = {
        let mut g_lock = ep.inner.lock_irqsave();
        let g = &mut *g_lock;
        let existing_slot = match g.fd_index.get(&(fd, target_id)) {
            Some(&s) => {
                let alive = s < g.slots.len() && match &g.slots[s] {
                    Some(w) => w.file.strong_count() > 0,
                    None => false,
                };
                if alive {
                    Some(s)
                } else {
                    g.fd_index.remove(&(fd, target_id));
                    None
                }
            }
            None => None,
        };
        epoll_ctl_validate_op_slot(op, existing_slot.is_some())?;
        match (op, existing_slot) {
            (ADD, None) => {
                let ws = epoll_ctl_apply(events);
                let gen = g.next_gen;
                g.next_gen = g.next_gen.wrapping_add(1);
                if g.next_gen == 0 { g.next_gen = 1; }
                let slot = match g.free_slots.pop() {
                    Some(s) => s,
                    None => {
                        let s = g.slots.len();
                        g.slots.push(None);
                        s
                    }
                };
                let w = Shared::new(Watch {
                    gen,
                    file: Shared::downgrade(&target),
                    ep_target: target_ep_weak,
                    has_hub: target_has_hub,
                    events: AtomicU32Cell::new(ws.events),
                    data: AtomicU64Cell::new(data),
                    last: AtomicU32Cell::new(ws.last as u32),
                    last_gen: AtomicU64Cell::new(ws.last_gen),
                    disabled: AtomicBoolCell::new(ws.disabled),
                    wakeup: AtomicBoolCell::new(want_wake),
                });
                if want_wake {
                    wake_reg = Some(w.clone());
                }
                if slot < g.slots.len() {
                    watch_set = Some((slot, gen, w.clone()));
                    g.slots[slot] = Some(w);
                }
                g.fd_index.insert((fd, target_id), slot);
                if target_has_hub {
                    sub_add = Some((slot, gen, epoll_watch_want(ws.events) as u32));
                    queue_ready = Some((slot, gen));
                } else {
                    g.always_poll.push(slot);
                    #[verifier::truncate]
                    let ac = g.always_poll.len() as u32;
                    ep.always_poll_count.store(ac);
                }
                Ok(0)
            }
            (MOD, Some(slot)) => {
                if slot >= g.slots.len() { return Err(EINVAL); }
                if let Some(ref w) = g.slots[slot] {
                    let old_ev = w.events.load_relaxed();
                    // do_epoll_ctl(): an EPOLLEXCLUSIVE interest cannot be modified.
                    if (old_ev & EPOLLEXCLUSIVE) != 0 {
                        return Err(EINVAL);
                    }
                    let ws = epoll_ctl_apply(events);
                    w.events.store(ws.events);
                    w.data.store(data);
                    w.disabled.store(ws.disabled);
                    w.last.store(ws.last as u32);
                    w.last_gen.store(ws.last_gen);
                    w.wakeup.store(want_wake);
                    if want_wake {
                        wake_reg = Some(w.clone());
                    }
                    if w.has_hub {
                        let new_want = epoll_watch_want(ws.events);
                        if epoll_watch_want(old_ev) != new_want {
                            sub_add = Some((slot, w.gen, new_want as u32));
                        }
                        queue_ready = Some((slot, w.gen));
                    }
                    Ok(0)
                } else {
                    Err(ENOENT)
                }
            }
            (DEL, Some(slot)) => {
                if slot >= g.slots.len() { return Err(EINVAL); }
                g.fd_index.remove(&(fd, target_id));
                let old_w = vfs::vops::mem_replace(&mut g.slots[slot], None);
                g.free_slots.push(slot);
                if let Some(w) = old_w {
                    w.disabled.store(true);
                    w.wakeup.store(false);
                    if w.has_hub {
                        sub_del = Some((slot, w.file.upgrade()));
                    } else {
                        let mut ai: usize = 0;
                        while ai < g.always_poll.len()
                            decreases g.always_poll.len() - ai,
                        {
                            if g.always_poll[ai] == slot {
                                let _ = g.always_poll.remove(ai);
                                break;
                            }
                            ai += 1;
                        }
                        #[verifier::truncate]
                        let ac = g.always_poll.len() as u32;
                        ep.always_poll_count.store(ac);
                    }
                }
                Ok(0)
            }
            _ => Err(EINVAL),
        }
    };
    if ctl_res.is_ok() {
        if let Some(ref w) = wake_reg {
            register_epoll_wakeup(w);
        }
        if let Some((slot, gen, wmask)) = sub_add {
            if let Some(h) = epoll_watch_hub(&target) {
                h.set_epoll_sub_mask(ep, slot, gen, true, wmask);
            }
        }
        if let Some((slot, old_f)) = sub_del {
            if let Some(of) = old_f {
                if let Some(h) = epoll_watch_hub(&of) {
                    h.set_epoll_sub(ep, slot, 0, false);
                }
            }
        }
        if watch_set.is_some() || watch_del.is_some() || queue_ready.is_some() {
            ep.ctl_sync_ready(watch_set, watch_del, queue_ready);
        }
        let _ = ep.ctl_gen.fetch_add(1);
        if ep.wait_wq.has_waiters_seqcst() {
            let _ = ep.wait_wq.wake_all_sync_nofence();
        }
        if op != DEL {
            let _ = ep.edge_gen.fetch_add(1);
            if ep.hub.sub_count.load_relaxed() != 0 {
                ep.hub.notify();
            }
        }
    }
    ctl_res
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_epoll_pwait(epfd: i32, evs: u64, max: i32, timeout_ms: i32, sigmask: u64) -> R {
    let max_n = epoll_validate_maxevents(max)?;
    let ef = match crate::sched::current_file_fast(epfd) {
        Some(r) => r?,
        None => crate::syscall::file(epfd)?,
    };
    let ep = match &ef.kind {
        Kind::Anon(a) => match a.as_epoll() {
            Some(e) => &e.core,
            None => return Err(EINVAL),
        },
        _ => return Err(EINVAL),
    };
    if sigmask == 0 {
        if let Some(fast_res) = ep.poll_ready_one_fast(true) {
            match fast_res {
                Some((e, d)) => {
                    let mut b = [0u8; 16];
                    anon_put_u32_le(&mut b, 0, e);
                    anon_put_u64_le(&mut b, 8, d);
                    if copy_to_user(evs, &b).is_err() {
                        return Err(EFAULT);
                    }
                    return Ok(1);
                }
                None if timeout_ms == 0 => {
                    return Ok(0);
                }
                None => {}
            }
        }
    }
    let mut stack_out = [(0u32, 0u64); EPOLL_OUT_STACK_CAP];
    let mut heap_out: Vec<(u32, u64)> = Vec::new();
    let mut w_seq0: u64 = 0;
    let mut ctl_seq0: u64 = 0;
    let mut skip_first_poll = false;
    let fast_n = if sigmask == 0 {
        w_seq0 = ep.wait_seq.load();
        ctl_seq0 = ep.ctl_gen.load();
        let n0 = ep.poll_ready_into(true, max_n, &mut stack_out, &mut heap_out);
        if n0 > 0 {
            Some(n0)
        } else if timeout_ms == 0 {
            return Ok(0);
        } else {
            skip_first_poll = true;
            None
        }
    } else {
        None
    };
    let n = match fast_n {
        Some(n) => n,
        None => {
            let old = if sigmask != 0 {
                let t = match crate::process::current_thread() {
                    Some(th) => th,
                    None => return Err(EINVAL),
                };
                let m: u64 = match read_val(sigmask) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                Some(t.sigmask.swap(sanitize_poll_sigmask(m)))
            } else {
                None
            };
            let timeout = timeout_ms_to_ns(timeout_ms);
            let deadline = match timeout {
                Some(t) => Some(poll_deadline_after(crate::time::now_ns(), t)),
                None => None,
            };
            #[allow(unused_assignments)]
            let mut res: Result<usize, i32> = Ok(0);
            if ep.always_poll_count.load_relaxed() == 0 {
                loop {
                    let w_seq = ep.wait_seq.load();
                    let ctl_seq = ep.ctl_gen.load();

                    if !(skip_first_poll && w_seq == w_seq0 && ctl_seq == ctl_seq0) {
                        skip_first_poll = false;
                        heap_out.clear();
                        let ready = ep.poll_ready_into(true, max_n, &mut stack_out, &mut heap_out);
                        if ready > 0 {
                            res = Ok(ready);
                            break;
                        }
                    } else {
                        skip_first_poll = false;
                    }
                    let expired = match deadline {
                        Some(d) => crate::time::now_ns() >= d,
                        None => false,
                    };
                    if expired {
                        res = Ok(0);
                        break;
                    }
                    if crate::signal::pending_for_current() {
                        res = Err(crate::signal::ERESTARTNOHAND);
                        break;
                    }
                    if ep.always_poll_count.load_relaxed() != 0 {
                        break;
                    }
                    ep.wait_wq.wait_until_deadline(
                        || {
                            ep.wait_seq.load() != w_seq
                                || ep.ctl_gen.load() != ctl_seq
                        },
                        deadline,
                        true,
                    );
                }
            }
            if res == Ok(0) && ep.always_poll_count.load_relaxed() > 0 {
                let waiter = Shared::new(WaitQueue::with_class(&EPOLL_WAIT_WQ_CLASS));
                ep.hub.set_sub(&waiter, true);
                global_poll_hub().set_sub(&waiter, true);
                loop {
                    let ep_seq = ep.hub.seq.load();
                    let ctl_seq = ep.ctl_gen.load();
                    let g_seq = global_poll_hub().seq.load();

                    heap_out.clear();
                    let ready = ep.poll_ready_into(true, max_n, &mut stack_out, &mut heap_out);
                    if ready > 0 {
                        res = Ok(ready);
                        break;
                    }
                    let expired = match deadline {
                        Some(d) => crate::time::now_ns() >= d,
                        None => false,
                    };
                    if expired {
                        res = Ok(0);
                        break;
                    }
                    if crate::signal::pending_for_current() {
                        res = Err(crate::signal::ERESTARTNOHAND);
                        break;
                    }
                    // All non-hubbed pollable FD types (signalfd, DRM, evdev, tty, snd,
                    // fuse, uffd, mqueue, fanotify, proc events) notify `global_poll_hub()`,
                    // so wait directly until `deadline` (eliminating 1,000 Hz wakeups).
                    waiter.wait_until_deadline(
                        || {
                            ep.hub.seq.load() != ep_seq
                                || ep.ctl_gen.load() != ctl_seq
                                || global_poll_hub().seq.load() != g_seq
                        },
                        deadline,
                        true,
                    );
                }
                ep.hub.set_sub(&waiter, false);
                global_poll_hub().set_sub(&waiter, false);
            }
            if let (Some(old), Some(t)) = (old, crate::process::current_thread()) {
                let interrupted = match &res {
                    Err(e) => crate::signal::call_mask_outlives_return(*e),
                    Ok(_) => false,
                };
                if interrupted {
                    *t.saved_mask.lock_irqsave() = Some(old);
                    t.has_saved_mask.store(true);
                } else {
                    t.sigmask.store(old);
                }
            }
            let got = res?;
            if got == 0 {
                return Ok(0);
            }
            got
        }
    };
    let n = n.min(max_n).min(EPOLL_OUT_STACK_CAP.saturating_add(heap_out.len()));
    if n <= 16 {
        let mut sbuf = [0u8; 256];
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n,
                n <= 16,
                n <= EPOLL_OUT_STACK_CAP + heap_out@.len(),
            decreases n - k,
        {
            let (e, d) = if k < EPOLL_OUT_STACK_CAP {
                stack_out[k]
            } else {
                heap_out[k - EPOLL_OUT_STACK_CAP]
            };
            let off = 16 * k;
            anon_put_u32_le(&mut sbuf, off, e);
            anon_put_u64_le(&mut sbuf, off + 8, d);
            k += 1;
        }
        if n > 0 && copy_to_user(evs, &sbuf[..16 * n]).is_err() {
            return Err(EFAULT);
        }
    } else {
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n,
                n <= EPOLL_OUT_STACK_CAP + heap_out@.len(),
            decreases n - k,
        {
            let (e, d) = if k < EPOLL_OUT_STACK_CAP {
                stack_out[k]
            } else {
                heap_out[k - EPOLL_OUT_STACK_CAP]
            };
            let mut b = [0u8; 16];
            anon_put_u32_le(&mut b, 0, e);
            anon_put_u64_le(&mut b, 8, d);
            let ua = match evs.checked_add(16u64.saturating_mul(k as u64)) {
                Some(v) => v,
                None => return Err(EFAULT),
            };
            if copy_to_user(ua, &b).is_err() {
                return Err(EFAULT);
            }
            k += 1;
        }
    }
    let _ = (copy_from_user, EPOLLIN);
    Ok(n as i64)
}

// ---- signalfd ---------------------------------------------------------------------------

pub struct SignalFd {
    id: u64,
    owner_pid: u32,
    mask: SpinLock<u64>,
    edge_gen: AtomicU64Cell,
    pub(crate) proc_hub: Arc<PollHub>,
}

impl AnonFile for SignalFd {
    fn name(&self) -> &'static str { "[signalfd]" }
    fn anon_id(&self) -> u64 { self.id }
    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, buf: &mut [u8], nb: bool) -> R {
        if buf.len() < SIGNALFD_SIGINFO_SIZE { return Err(EINVAL); }
        let mask = *self.mask.lock_irqsave();
        let _buf_len = buf.len();
        let mut n = 0usize;
        while buf.len() - n >= SIGNALFD_SIGINFO_SIZE
            invariant
                0 <= n <= buf@.len(),
                buf@.len() == _buf_len,
        {
            let (sig, i) = match crate::signal::take_pending(mask) {
                Some(pair) => pair,
                None => {
                    if n > 0 { break; }
                    if nb { return Err(EAGAIN); }
                    if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
                    let waiter = Shared::new(WaitQueue::with_class(&EPOLL_WAIT_WQ_CLASS));
                    #[verifier::truncate]
                    let cur_pid = (crate::sched::current_syscall_fast_flags() >> 32) as u32;
                    let use_own = cur_pid != 0 && cur_pid == self.owner_pid;
                    let hub_ref: &PollHub = if use_own {
                        &*self.proc_hub
                    } else {
                        SIGNALFD_CROSS_PROC.store(true);
                        global_poll_hub()
                    };
                    hub_ref.set_sub(&waiter, true);
                    let seq = hub_ref.seq.load();
                    if !crate::signal::pending_in(mask) && !crate::signal::pending_for_current() {
                        waiter.wait_until_deadline(
                            || {
                                hub_ref.seq.load() != seq
                                    || crate::signal::pending_in(mask)
                                    || crate::signal::pending_for_current()
                            },
                            None,
                            true,
                        );
                    }
                    hub_ref.set_sub(&waiter, false);
                    continue;
                }
            };
            // struct signalfd_siginfo from the siginfo
            if i.len() >= 32 {
                pack_signalfd_siginfo(sig, &i, buf, n);
            } else {
                return Err(EINVAL);
            }
            n += SIGNALFD_SIGINFO_SIZE;
        }
        if n > 0 {
            let _ = self.edge_gen.fetch_add(1);
            self.proc_hub.notify();
            if SIGNALFD_CROSS_PROC.load_relaxed() {
                global_poll_hub().notify();
            }
        }
        Ok(n as i64)
    }
    fn poll(&self) -> u16 { if crate::signal::pending_in(*self.mask.lock_irqsave()) { POLLIN } else { 0 } }
}

pub fn sys_signalfd4(fd: i32, mask: u64, size: usize, flags: u32) -> R {
    if size != 8 || flags & !(0o4000 | 0o2000000) != 0 { return Err(EINVAL); }
    let m: u64 = match read_val(mask) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let (owner_pid, proc_hub) = match crate::process::current_process() {
        Some(p) => {
            p.has_signalfd.store(true);
            (p.pid, p.signalfd_hub.clone())
        }
        None => (0u32, Arc::new(PollHub::new())),
    };
    if fd != -1 {
        let f = crate::syscall::file(fd)?;
        let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
        let sf = match a.as_signalfd() { Some(s) => s, None => return Err(EINVAL) };
        *sf.mask.lock_irqsave() = sanitize_signalfd_mask(m);
        let _ = sf.edge_gen.fetch_add(1);
        sf.proc_hub.notify();
        if SIGNALFD_CROSS_PROC.load_relaxed() {
            global_poll_hub().notify();
        }
        return Ok(fd as i64);
    }
    let sf = Arc::new(SignalFd {
        id: NEXT_ANON_ID.fetch_add(1),
        owner_pid,
        mask: SpinLock::new(&EV_CLASS, sanitize_signalfd_mask(m)),
        edge_gen: AtomicU64Cell::new(0),
        proc_hub,
    });
    install_anon(AnonHandle::SignalFd(sf), flags)
}

// ---- inotify ---------------------------------------------------------------------------

exec static INOTIFY_LIST_CLASS: LockClass = LockClass::new("inotify_list");
exec static INOTIFY_STATE_CLASS: LockClass = LockClass::new("inotify_state");
exec static INOTIFY_WQ_CLASS: LockClass = LockClass::new("inotify_wq");
exec static INOTIFY_FDS: SpinLock<Vec<WeakShared<InotifyCore>>> = SpinLock::new(&INOTIFY_LIST_CLASS, Vec::new());

pub exec static INOTIFY_MAX_QUEUED_EVENTS: AtomicU32Cell = AtomicU32Cell::new(16384);
exec static INOTIFY_WATCH_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
pub(crate) exec static INOTIFY_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
exec static INOTIFY_ACTIVE_MASK: AtomicU32Cell = AtomicU32Cell::new(0);
exec static IN_EXCL_UNLINK_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static INOTIFY_BLOOM: [AtomicU64Cell; 64] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

fn collect_live_inotifies() -> Vec<Shared<InotifyCore>> {
    let mut list = INOTIFY_FDS.lock_irqsave();
    let list_v = &mut *list;
    let mut out = Vec::new();
    let mut i: usize = 0;
    while i < list_v.len()
        decreases list_v.len() - i,
    {
        if list_v[i].strong_count() == 0 {
            let _ = list_v.remove(i);
        } else {
            if let Some(c) = list_v[i].upgrade() {
                out.push(c);
            }
            i += 1;
        }
    }
    out
}

fn inotify_bloom_hit4(
    bloom: &[AtomicU64Cell; 4],
    i1: usize,
    b1: u64,
    i2: usize,
    b2: u64,
) -> bool {
    let ii1 = i1 & 3usize;
    let ii2 = i2 & 3usize;
    proof {
        assert((i1 & 3usize) < 4usize) by (bit_vector);
        assert((i2 & 3usize) < 4usize) by (bit_vector);
    }
    (bloom[ii1].load_relaxed() & b1) != 0 && (bloom[ii2].load_relaxed() & b2) != 0
}

fn rebuild_inotify_idx() {
    let fds = collect_live_inotifies();
    let mut count = 0u32;
    let mut mask = 0u32;
    let mut excl_unlink = false;
    let mut bloom = [0u64; 64];
    let mut fi: usize = 0;
    while fi < fds.len()
        decreases fds.len() - fi,
    {
        let mut imask = 0u32;
        let mut ibloom = [0u64; 4];
        {
            let g = fds[fi].st.lock_irqsave();
            #[cfg(not(verus_keep_ghost))]
            {
                for (_, &(wl, _, wm)) in g.watches.iter() {
                    count = count.saturating_add(1);
                    if (wm & IN_EXCL_UNLINK) != 0 {
                        excl_unlink = true;
                    }
                    let evm = wm & IN_ALL_EVENTS_MASK;
                    imask |= evm;
                    mask |= evm;
                    let ((i1, b1), (i2, b2)) = inotify_bloom_bits(wl);
                    bloom[i1] = bloom[i1] | b1;
                    bloom[i2] = bloom[i2] | b2;
                    let ii1 = i1 & 3usize;
                    let ii2 = i2 & 3usize;
                    ibloom[ii1] = ibloom[ii1] | b1;
                    ibloom[ii2] = ibloom[ii2] | b2;
                }
            }
            #[cfg(verus_keep_ghost)]
            {
                let wds = vfs::vops::btree_keys(&g.watches);
                let mut wi: usize = 0;
                while wi < wds.len()
                    invariant 0 <= wi <= wds@.len(),
                    decreases wds@.len() - wi,
                {
                    if let Some(&(wl, _, wm)) = g.watches.get(&wds[wi]) {
                        count = count.saturating_add(1);
                        if (wm & IN_EXCL_UNLINK) != 0 {
                            excl_unlink = true;
                        }
                        let evm = wm & IN_ALL_EVENTS_MASK;
                        imask |= evm;
                        mask |= evm;
                        let ((i1, b1), (i2, b2)) = inotify_bloom_bits(wl);
                        bloom[i1] = bloom[i1] | b1;
                        bloom[i2] = bloom[i2] | b2;
                        let ii1 = i1 & 3usize;
                        let ii2 = i2 & 3usize;
                        proof {
                            assert((i1 & 3usize) < 4usize) by (bit_vector);
                            assert((i2 & 3usize) < 4usize) by (bit_vector);
                        }
                        ibloom[ii1] = ibloom[ii1] | b1;
                        ibloom[ii2] = ibloom[ii2] | b2;
                    }
                    wi += 1;
                }
            }
        }
        let f = &fds[fi];
        let mut bi: usize = 0;
        while bi < 4
            invariant 0 <= bi <= 4usize,
            decreases 4usize - bi,
        {
            f.bloom[bi].store_relaxed(ibloom[bi]);
            bi += 1;
        }
        f.active_mask.store_relaxed(imask);
        fi += 1;
    }
    let mut i: usize = 0;
    while i < 64
        decreases 64usize - i,
    {
        INOTIFY_BLOOM[i].store(bloom[i]);
        i += 1;
    }
    INOTIFY_ACTIVE_MASK.store(mask);
    INOTIFY_WATCH_COUNT.store(count);
    IN_EXCL_UNLINK_ACTIVE.store(excl_unlink);
    let _ = INOTIFY_GEN.fetch_add(1);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_inotify_excl_unlink() -> bool {
    IN_EXCL_UNLINK_ACTIVE.load_relaxed()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_inotify_watches() -> bool {
    INOTIFY_WATCH_COUNT.load_relaxed() > 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_inotify_mask(mask: u32) -> bool {
    (INOTIFY_ACTIVE_MASK.load_relaxed() & (mask & IN_ALL_EVENTS_MASK)) != 0
}

pub fn inotify_may_match(target: (usize, u64), dir: Option<(usize, u64)>, mask: u32) -> bool {
    if !has_inotify_mask(mask) {
        return false;
    }
    let ((i1, b1), (i2, b2)) = inotify_bloom_bits(target);
    if (INOTIFY_BLOOM[i1].load_relaxed() & b1) != 0 && (INOTIFY_BLOOM[i2].load_relaxed() & b2) != 0 {
        return true;
    }
    if let Some(dk) = dir {
        let ((di1, db1), (di2, db2)) = inotify_bloom_bits(dk);
        if (INOTIFY_BLOOM[di1].load_relaxed() & db1) != 0 && (INOTIFY_BLOOM[di2].load_relaxed() & db2) != 0 {
            return true;
        }
    }
    false
}

struct InotifyEv {
    wd: i32,
    mask: u32,
    cookie: u32,
    name: String,
}

struct InotifyInner {
    next_wd: i32,
    watches: BTreeMap<i32, ((usize, u64), String, u32)>,
    events: VecDeque<InotifyEv>,
}

fn inotify_push_event(g: &mut InotifyInner, ev: InotifyEv) {
    let max = INOTIFY_MAX_QUEUED_EVENTS.load() as usize;
    let coalesced = match vfs::vops::vecdeque_back(&g.events) {
        Some(last) => {
            last.wd == ev.wd
                && last.mask == ev.mask
                && last.cookie == ev.cookie
                && vfs::vops::str_eq(&last.name, &ev.name)
        }
        None => false,
    };
    let back_ov = match vfs::vops::vecdeque_back(&g.events) {
        Some(e) => (e.mask & IN_Q_OVERFLOW) != 0,
        None => false,
    };
    match inotify_decide_push(g.events.len(), max, coalesced, back_ov) {
        InotifyPushDecision::Coalesce | InotifyPushDecision::DropAlreadyOverflowed => {}
        InotifyPushDecision::EnqueueOverflow => {
            g.events.push_back(InotifyEv { wd: -1, mask: IN_Q_OVERFLOW, cookie: 0, name: String::new() });
        }
        InotifyPushDecision::EnqueueNormal => {
            g.events.push_back(ev);
        }
    }
}

struct InotifyCore {
    st: SpinLock<InotifyInner>,
    wq: WaitQueue,
    edge_gen: AtomicU64Cell,
    hub: PollHub,
    active_mask: AtomicU32Cell,
    bloom: [AtomicU64Cell; 4],
}

pub struct Inotify {
    core: Shared<InotifyCore>,
}

impl InotifyCore {
    fn queued_bytes(&self) -> i32 {
        let g = self.st.lock_irqsave();
        let events = &g.events;
        let en = events.len();
        let mut total = 0usize;
        let mut i: usize = 0;
        while i < en
            invariant
                0 <= i <= en,
                en == events@.len(),
            decreases en - i,
        {
            let elen = events[i].name.as_str().len();
            let nlen = if elen <= INOTIFY_MAX_NAME_LEN {
                inotify_padded_name_len(elen)
            } else {
                (elen.min(usize::MAX - 4) + 4) & !3
            };
            total = total.saturating_add(INOTIFY_EVENT_HDR_LEN.saturating_add(nlen));
            i += 1;
        }
        #[verifier::truncate]
        let out = total as i32;
        out
    }

    fn fdinfo(&self) -> String {
        let g = self.st.lock_irqsave();
        let mut s = String::new();
        let wds = vfs::vops::btree_keys(&g.watches);
        let mut wi: usize = 0;
        while wi < wds.len()
            invariant 0 <= wi <= wds@.len(),
            decreases wds@.len() - wi,
        {
            let wd = wds[wi];
            if let Some(&((_, ino), _, mask)) = g.watches.get(&wd) {
                s.push_str("inotify wd:");
                vfs::vops::push_dec_u64(&mut s, wd as u32 as u64);
                s.push_str(" ino:");
                vfs::vops::push_hex_u64(&mut s, ino);
                s.push_str(" sdev:0 mask:");
                vfs::vops::push_hex_u64(&mut s, mask as u64);
                s.push_str(" ignored_mask:0 fhandle-bytes:8 fhandle-type:1 f_handle:");
                vfs::vops::push_hex_u64_padded(&mut s, ino, 16, false);
                s.push('\n');
            }
            wi += 1;
        }
        s
    }
}

impl Inotify {
    pub fn queued_bytes(&self) -> i32 {
        self.core.queued_bytes()
    }

    pub fn fdinfo(&self) -> String {
        self.core.fdinfo()
    }

    fn drop_inner(&mut self) {
        let my_id = Shared::id(&self.core);
        {
            let mut list = INOTIFY_FDS.lock_irqsave();
            let list_v = &mut *list;
            let mut i: usize = 0;
            while i < list_v.len()
                decreases list_v.len() - i,
            {
                if list_v[i].strong_count() == 0 || list_v[i].id() == my_id {
                    let _ = list_v.remove(i);
                } else {
                    i += 1;
                }
            }
        }
        rebuild_inotify_idx();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Inotify {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl AnonFile for Inotify {
    fn name(&self) -> &'static str { "inotify" }
    fn anon_id(&self) -> u64 { Shared::id(&self.core) }

    fn poll(&self) -> u16 {
        if self.core.st.lock_irqsave().events.len() == 0 { 0 } else { POLLIN }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, buf: &mut [u8], nb: bool) -> R {
        while self.core.st.lock_irqsave().events.len() == 0 {
            if nb { return Err(EAGAIN); }
            if !self.core.wq.wait_until_deadline(|| !vfs::vops::vecdeque_is_empty(&self.core.st.lock_irqsave().events), None, true)
                && crate::signal::pending_for_current()
            {
                return Err(crate::signal::ERESTARTSYS);
            }
        }
        let _buf_len = buf.len();
        let mut g_lock = self.core.st.lock_irqsave();
        let g = &mut *g_lock;
        let mut written = 0usize;
        loop
            invariant
                0 <= written <= buf@.len(),
                buf@.len() == _buf_len,
        {
            let (total, _nlen) = match vfs::vops::vecdeque_front(&g.events) {
                Some(ev) => {
                    let slen = ev.name.as_str().as_bytes().len();
                    let nlen = if slen <= INOTIFY_MAX_NAME_LEN {
                        inotify_padded_name_len(slen)
                    } else {
                        (slen.min(usize::MAX - 4) + 4) & !3
                    };
                    (INOTIFY_EVENT_HDR_LEN.saturating_add(nlen), nlen)
                }
                None => break,
            };
            if total < INOTIFY_EVENT_HDR_LEN || buf.len() - written < total {
                if written == 0 { return Err(EINVAL); }
                break;
            }
            let ev = match g.events.pop_front() {
                Some(e) => e,
                None => break,
            };
            let nb = ev.name.as_str().as_bytes();
            let nb_len = nb.len();
            let nlen2 = if nb_len <= INOTIFY_MAX_NAME_LEN {
                inotify_padded_name_len(nb_len)
            } else {
                (nb_len.min(usize::MAX - 4) + 4) & !3
            };
            let need = INOTIFY_EVENT_HDR_LEN.saturating_add(nlen2);
            if nb_len <= INOTIFY_MAX_NAME_LEN && buf.len() - written >= need && need >= INOTIFY_EVENT_HDR_LEN {
                written += pack_inotify_event_bytes(buf, written, ev.wd, ev.mask, ev.cookie, nb);
            } else {
                if buf.len() - written < need || need < INOTIFY_EVENT_HDR_LEN || nlen2 > need - INOTIFY_EVENT_HDR_LEN {
                    break;
                }
                anon_put_u32_le(buf, written, ev.wd as u32);
                anon_put_u32_le(buf, written + 4, ev.mask);
                anon_put_u32_le(buf, written + 8, ev.cookie);
                #[verifier::truncate]
                let nlen_u32 = nlen2 as u32;
                anon_put_u32_le(buf, written + 12, nlen_u32);
                if nlen2 > 0 {
                    vfs::vops::slice_fill(&mut buf[written + 16..written + 16 + nlen2], 0u8);
                    let clen = nb_len.min(nlen2);
                    vfs::vops::slice_copy_from_slice(&mut buf[written + 16..written + 16 + clen], &nb[..clen]);
                }
                written += need;
            }
        }
        Ok(written as i64)
    }
}

pub fn sys_inotify_init1(flags: u32) -> R {
    validate_inotify_init_flags(flags)?;
    let core = Shared::new(InotifyCore {
        st: SpinLock::new(&INOTIFY_STATE_CLASS, InotifyInner {
            next_wd: 1,
            watches: BTreeMap::new(),
            events: VecDeque::new(),
        }),
        wq: WaitQueue::with_class(&INOTIFY_WQ_CLASS),
        edge_gen: AtomicU64Cell::new(0),
        hub: PollHub::new(),
        active_mask: AtomicU32Cell::new(0),
        bloom: [
            AtomicU64Cell::new(0), AtomicU64Cell::new(0),
            AtomicU64Cell::new(0), AtomicU64Cell::new(0),
        ],
    });
    {
        let mut g = INOTIFY_FDS.lock_irqsave();
        let g_v = &mut *g;
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 {
                let _ = g_v.remove(i);
            } else {
                i += 1;
            }
        }
        g_v.push(Shared::downgrade(&core));
        PIDFD_ACTIVE.store(true);
    }
    install_anon(AnonHandle::Inotify(Arc::new(Inotify { core })), flags)
}

pub fn sys_inotify_add_watch(fd: i32, path: u64, mask: u32) -> R {
    validate_inotify_watch_mask(mask)?;
    let f = crate::syscall::file(fd)?;
    let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
    let ino = match a.as_inotify() { Some(i) => &i.core, None => return Err(EINVAL) };
    let p = crate::syscall::read_cstr_pub(path)?;
    let ns = crate::storage::ns();
    let cur_p = match crate::process::current_process() {
        Some(proc_arc) => proc_arc,
        None => return Err(EBADF),
    };
    let cwd = cur_p.fs.lock_irqsave().cwd;
    let loc = ns.resolve(cwd, &p, mask & IN_DONT_FOLLOW == 0)?;
    if mask & IN_ONLYDIR != 0 && !vfs::is_dir(ns.stat(loc)?.mode) { return Err(ENOTDIR); }
    let key = (ns.fs_id(loc), loc.ino);
    let canonical = String::new();
    let res = {
        let mut g = ino.st.lock_irqsave();
        let mut found_wd: Option<i32> = None;
        let wds = vfs::vops::btree_keys(&g.watches);
        let mut wi: usize = 0;
        while wi < wds.len()
            invariant 0 <= wi <= wds@.len(),
            decreases wds@.len() - wi,
        {
            let wd = wds[wi];
            if let Some(&(wl, _, _)) = g.watches.get(&wd) {
                if wl == key {
                    found_wd = Some(wd);
                    break;
                }
            }
            wi += 1;
        }
        if let Some(wd) = found_wd {
            if mask & IN_MASK_CREATE != 0 {
                Err(EEXIST)
            } else {
                if let Some((_, _, wmask)) = g.watches.get_mut(&wd) {
                    if mask & IN_MASK_ADD != 0 { *wmask |= mask; } else { *wmask = mask; }
                }
                Ok(wd as i64)
            }
        } else {
            let ig = &mut *g;
            inotify_check_watch_cap(ig.watches.len(), ig.next_wd, INOTIFY_MAX_USER_WATCHES)?;
            if ig.next_wd >= i32::MAX {
                return Err(ENOSPC);
            }
            let wd = ig.next_wd;
            ig.next_wd += 1;
            ig.watches.insert(wd, (key, canonical, mask));
            Ok(wd as i64)
        }
    }?;
    rebuild_inotify_idx();
    Ok(res)
}

pub fn sys_inotify_rm_watch(fd: i32, wd: i32) -> R {
    let f = crate::syscall::file(fd)?;
    let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
    let ino = match a.as_inotify() { Some(i) => &i.core, None => return Err(EINVAL) };
    let found = {
        let mut g = ino.st.lock_irqsave();
        if g.watches.remove(&wd).is_none() {
            false
        } else {
            inotify_push_event(&mut g, InotifyEv { wd, mask: IN_IGNORED, cookie: 0, name: String::new() });
            true
        }
    };
    if !found {
        return Err(EINVAL);
    }
    rebuild_inotify_idx();
    let _ = ino.edge_gen.fetch_add(1);
    ino.wq.wake_all();
    ino.hub.notify();
    Ok(0)
}

enum InotifyMatch<'a> {
    ByKey { key: (usize, u64), name: &'a str, is_dir: bool },
    ByPair { dir_key: Option<(usize, u64)>, target_key: (usize, u64), name: &'a str, is_dir: bool, unlinked: bool },
}

#[cfg(verus_keep_ghost)]
fn inotify_eval_match(m: &InotifyMatch<'_>, wl: (usize, u64), _wp: &str, wm: u32) -> Option<(String, bool)> {
    match m {
        InotifyMatch::ByKey { key, name, is_dir } => {
            if wl == *key {
                Some((String::from(*name), *is_dir))
            } else {
                None
            }
        }
        InotifyMatch::ByPair { dir_key, target_key, name, is_dir, unlinked } => {
            if wl == *target_key {
                Some((String::new(), *is_dir))
            } else if *dir_key == Some(wl) && !name.is_empty() {
                if *unlinked && (wm & IN_EXCL_UNLINK != 0) {
                    None
                } else {
                    Some((String::from(*name), *is_dir))
                }
            } else {
                None
            }
        }
    }
}

fn deliver_inotify_ex(m: InotifyMatch<'_>, mask: u32, cookie: u32) {
    let ev_bits = mask & IN_ALL_EVENTS_MASK;
    if ev_bits == 0 {
        return;
    }
    let (k1, k2_opt) = match &m {
        InotifyMatch::ByKey { key, .. } => (*key, None),
        InotifyMatch::ByPair { dir_key, target_key, .. } => (*target_key, *dir_key),
    };
    let ((p1_i1, p1_b1), (p1_i2, p1_b2)) = inotify_bloom_bits(k1);
    let p2_opt = match k2_opt {
        Some(k2) => Some(inotify_bloom_bits(k2)),
        None => None,
    };
    #[cfg(not(verus_keep_ghost))]
    {
        let mut inline_fds: [Option<Shared<InotifyCore>>; 8] = [None, None, None, None, None, None, None, None];
        let mut inline_n: usize = 0;
        let mut extra_fds: Option<Vec<Shared<InotifyCore>>> = None;
        {
            let mut list = INOTIFY_FDS.lock_irqsave();
            let list_v = &mut *list;
            let mut i: usize = 0;
            while i < list_v.len() {
                if list_v[i].strong_count() == 0 {
                    let _ = list_v.remove(i);
                } else {
                    if let Some(c) = list_v[i].upgrade() {
                        if (c.active_mask.load_relaxed() & ev_bits) != 0 {
                            let mut bhit = inotify_bloom_hit4(&c.bloom, p1_i1, p1_b1, p1_i2, p1_b2);
                            if !bhit {
                                if let Some(((p2_i1, p2_b1), (p2_i2, p2_b2))) = p2_opt {
                                    bhit = inotify_bloom_hit4(&c.bloom, p2_i1, p2_b1, p2_i2, p2_b2);
                                }
                            }
                            if bhit {
                                if inline_n < 8 {
                                    inline_fds[inline_n] = Some(c);
                                    inline_n += 1;
                                } else {
                                    extra_fds.get_or_insert_with(Vec::new).push(c);
                                }
                            }
                        }
                    }
                    i += 1;
                }
            }
        }
        let max_q = INOTIFY_MAX_QUEUED_EVENTS.load_relaxed() as usize;
        let mut any_removed = false;
        let total = inline_n + match &extra_fds { Some(v) => v.len(), None => 0 };
        for fi in 0..total {
            let f_opt: Option<&Shared<InotifyCore>> = if fi < inline_n {
                inline_fds[fi].as_ref()
            } else {
                extra_fds.as_ref().and_then(|v| v.get(fi - inline_n))
            };
            let Some(f) = f_opt else { continue; };
            let mut matched = false;
            let mut oneshot_wds: Option<Vec<i32>> = None;
            {
                let mut g = f.st.lock_irqsave();
                let InotifyInner { watches, events, .. } = &mut *g;
                for (&wd, (wl, _wp, wm)) in watches.iter() {
                    if (*wm & ev_bits) == 0 {
                        continue;
                    }
                    let nm_dir: Option<(&str, bool)> = match &m {
                        InotifyMatch::ByKey { key, name, is_dir } => {
                            if *wl == *key { Some((*name, *is_dir)) } else { None }
                        }
                        InotifyMatch::ByPair { dir_key, target_key, name, is_dir, unlinked } => {
                            if *wl == *target_key {
                                Some(("", *is_dir))
                            } else if *dir_key == Some(*wl) && !name.is_empty() {
                                if *unlinked && (*wm & IN_EXCL_UNLINK != 0) { None } else { Some((*name, *is_dir)) }
                            } else {
                                None
                            }
                        }
                    };
                    let Some((nm_sl, is_dir)) = nm_dir else { continue; };
                    let mut emask = ev_bits;
                    if is_dir && emask != IN_DELETE_SELF && emask != IN_MOVE_SELF {
                        emask |= IN_ISDIR;
                    }
                    let (coalesced, back_ov) = match events.back() {
                        Some(last) => (
                            last.wd == wd && last.mask == emask && last.cookie == cookie && last.name.as_str() == nm_sl,
                            (last.mask & IN_Q_OVERFLOW) != 0,
                        ),
                        None => (false, false),
                    };
                    match inotify_decide_push(events.len(), max_q, coalesced, back_ov) {
                        InotifyPushDecision::Coalesce | InotifyPushDecision::DropAlreadyOverflowed => {}
                        InotifyPushDecision::EnqueueOverflow => {
                            events.push_back(InotifyEv { wd: -1, mask: IN_Q_OVERFLOW, cookie: 0, name: String::new() });
                        }
                        InotifyPushDecision::EnqueueNormal => {
                            events.push_back(InotifyEv { wd, mask: emask, cookie, name: String::from(nm_sl) });
                        }
                    }
                    if (*wm & IN_ONESHOT) != 0 {
                        oneshot_wds.get_or_insert_with(Vec::new).push(wd);
                    }
                    matched = true;
                }
                if let Some(ref ows) = oneshot_wds {
                    any_removed = true;
                    for &wd in ows.iter() {
                        let _ = g.watches.remove(&wd);
                        inotify_push_event(&mut g, InotifyEv { wd, mask: IN_IGNORED, cookie: 0, name: String::new() });
                    }
                }
            }
            if matched {
                let _ = f.edge_gen.fetch_add(1);
                if f.wq.has_waiters_seqcst() {
                    f.wq.wake_all_nofence();
                }
                if f.hub.sub_count.load_relaxed() != 0 {
                    f.hub.notify();
                }
            }
        }
        if any_removed {
            rebuild_inotify_idx();
        }
        return;
    }
    #[cfg(verus_keep_ghost)]
    {
    let fds = collect_live_inotifies();
    let mut any_removed = false;
    let mut fi: usize = 0;
    while fi < fds.len()
        decreases fds.len() - fi,
    {
        let f = &fds[fi];
        if (f.active_mask.load_relaxed() & ev_bits) == 0 {
            fi += 1;
            continue;
        }
        let mut bloom_hit = inotify_bloom_hit4(&f.bloom, p1_i1, p1_b1, p1_i2, p1_b2);
        if !bloom_hit {
            if let Some(((p2_i1, p2_b1), (p2_i2, p2_b2))) = p2_opt {
                bloom_hit = inotify_bloom_hit4(&f.bloom, p2_i1, p2_b1, p2_i2, p2_b2);
            }
        }
        if !bloom_hit {
            fi += 1;
            continue;
        }
        let mut matched = false;
        let mut oneshot_wds = Vec::new();
        {
            let mut g = f.st.lock_irqsave();
            let mut hits: Vec<(i32, String, bool)> = Vec::new();
            {
                let wds = vfs::vops::btree_keys(&g.watches);
                let mut wi: usize = 0;
                while wi < wds.len()
                    invariant 0 <= wi <= wds@.len(),
                    decreases wds@.len() - wi,
                {
                    let wd = wds[wi];
                    if let Some((wl, wp, wm)) = g.watches.get(&wd) {
                        if (*wm & ev_bits) != 0 {
                            if let Some((nm, is_dir)) = inotify_eval_match(&m, *wl, wp, *wm) {
                                hits.push((wd, nm, is_dir));
                            }
                        }
                    }
                    wi += 1;
                }
            }
            let hi: usize = 0;
            while hi < hits.len()
                decreases hits.len() - hi,
            {
                let (wd, nm, is_dir) = hits.remove(0);
                let wm = match g.watches.get(&wd) { Some(x) => x.2, None => 0 };
                let mut emask = mask & IN_ALL_EVENTS_MASK;
                if is_dir && emask != IN_DELETE_SELF && emask != IN_MOVE_SELF {
                    emask |= IN_ISDIR;
                }
                inotify_push_event(&mut g, InotifyEv { wd, mask: emask, cookie, name: nm });
                if wm & IN_ONESHOT != 0 {
                    oneshot_wds.push(wd);
                }
                matched = true;
            }
            if !oneshot_wds.is_empty() {
                any_removed = true;
            }
            let mut oi: usize = 0;
            while oi < oneshot_wds.len()
                decreases oneshot_wds.len() - oi,
            {
                let wd = oneshot_wds[oi];
                let _ = g.watches.remove(&wd);
                inotify_push_event(&mut g, InotifyEv { wd, mask: IN_IGNORED, cookie: 0, name: String::new() });
                oi += 1;
            }
        }
        if matched {
            let _ = f.edge_gen.fetch_add(1);
            f.wq.wake_all();
            f.hub.notify();
        }
        fi += 1;
    }
    if any_removed {
        rebuild_inotify_idx();
    }
    }
}

pub fn inotify_notify_loc(key: (usize, u64), name: &str, mask: u32) {
    inotify_notify_loc_cookie(key, name, mask, 0);
}

pub fn inotify_notify_loc_cookie(key: (usize, u64), name: &str, mask: u32, cookie: u32) {
    if !inotify_may_match(key, None, mask) { return; }
    let is_dir = mask & IN_ISDIR != 0;
    deliver_inotify_ex(
        InotifyMatch::ByKey { key, name, is_dir },
        mask & IN_ALL_EVENTS_MASK,
        cookie,
    );
}

pub fn inotify_notify_pair(
    dir_key: Option<(usize, u64)>,
    target_key: (usize, u64),
    name: &str,
    mask: u32,
    is_dir: bool,
    cookie: u32,
) {
    inotify_notify_pair_unlinked(dir_key, target_key, name, mask, is_dir, cookie, false);
}

pub fn inotify_notify_pair_unlinked(
    dir_key: Option<(usize, u64)>,
    target_key: (usize, u64),
    name: &str,
    mask: u32,
    is_dir: bool,
    cookie: u32,
    unlinked: bool,
) {
    if !inotify_may_match(target_key, dir_key, mask) { return; }
    deliver_inotify_ex(
        InotifyMatch::ByPair { dir_key, target_key, name, is_dir, unlinked },
        mask,
        cookie,
    );
}

pub fn inotify_notify_delete_self(target_key: (usize, u64)) {
    if !has_inotify_watches() { return; }
    let ((i1, b1), (i2, b2)) = inotify_bloom_bits(target_key);
    if (INOTIFY_BLOOM[i1].load_relaxed() & b1) == 0 || (INOTIFY_BLOOM[i2].load_relaxed() & b2) == 0 {
        return;
    }
    let mut any_removed = false;
    let fds = collect_live_inotifies();
    let mut fi: usize = 0;
    while fi < fds.len()
        decreases fds.len() - fi,
    {
        let f = &fds[fi];
        if !inotify_bloom_hit4(&f.bloom, i1, b1, i2, b2) {
            fi += 1;
            continue;
        }
        let mut matched = false;
        let mut wds: Vec<(i32, u32)> = Vec::new();
        {
            let mut g = f.st.lock_irqsave();
            let all_wds = vfs::vops::btree_keys(&g.watches);
            let mut ai: usize = 0;
            while ai < all_wds.len()
                invariant 0 <= ai <= all_wds@.len(),
                decreases all_wds@.len() - ai,
            {
                let wd = all_wds[ai];
                if let Some(&(wl, _, wm)) = g.watches.get(&wd) {
                    if wl == target_key {
                        wds.push((wd, wm));
                    }
                }
                ai += 1;
            }
            if !wds.is_empty() {
                any_removed = true;
            }
            let mut wi: usize = 0;
            while wi < wds.len()
                decreases wds.len() - wi,
            {
                let (wd, wm) = wds[wi];
                if wm & IN_DELETE_SELF != 0 {
                    inotify_push_event(&mut g, InotifyEv { wd, mask: IN_DELETE_SELF, cookie: 0, name: String::new() });
                }
                let _ = g.watches.remove(&wd);
                inotify_push_event(&mut g, InotifyEv { wd, mask: IN_IGNORED, cookie: 0, name: String::new() });
                matched = true;
                wi += 1;
            }
        }
        if matched {
            let _ = f.edge_gen.fetch_add(1);
            f.wq.wake_all();
            f.hub.notify();
        }
        fi += 1;
    }
    if any_removed {
        rebuild_inotify_idx();
    }
}

pub fn inotify_notify_move_self(target_key: (usize, u64)) {
    if !inotify_may_match(target_key, None, IN_MOVE_SELF) { return; }
    deliver_inotify_ex(
        InotifyMatch::ByKey { key: target_key, name: "", is_dir: false },
        IN_MOVE_SELF,
        0,
    );
}

// ---- pidfd -----------------------------------------------------------------------------

exec static PIDFD_LIST_CLASS: LockClass = LockClass::new("pidfd_list");
exec static PIDFD_WQ_CLASS: LockClass = LockClass::new("pidfd_wq");
exec static PIDFD_CACHE_CLASS: LockClass = LockClass::new("pidfd_cache");
exec static PIDFDS: SpinLock<Vec<WeakShared<PidFdCore>>> = SpinLock::new(&PIDFD_LIST_CLASS, Vec::new());

// ---- pidfs mounts ---------------------------------------------------------------
// open_tree(pidfd, OPEN_TREE_CLONE) gives a detached mount of pidfs whose root
// is the pidfd's inode; move_mount() can put it on a file. The mount holds the
// inode and with it the task's struct pid (here the PidFd): opening its root
// gives a new pidfd for the task, reaped or not.

/// pidfs's mode for a pidfd's inode: S_IRWXU and no file type
/// (pidfs_init_inode()).
pub const PIDFS_MODE: u32 = 0o700;

exec static PIDFS_PIN_CLASS: LockClass = LockClass::new("pidfs_pins");

/// What a pidfs mount holds: the pidfd it was made from, and the superblock id
/// its PidFs reports, by which open() finds it.
pub struct PidFsPin {
    pub pidfd: Arc<PidFd>,
    pub sb_id: usize,
}

/// The live pidfs mounts. A dead entry is dropped when the next is added.
pub(crate) exec static PIDFS_PINS: SpinLock<Vec<WeakShared<PidFsPin>>> = SpinLock::new(&PIDFS_PIN_CLASS, Vec::new());

/// One OPEN_TREE_CLONE of a pidfd; clones of that mount share it.
pub struct PidFs {
    pub pin: Shared<PidFsPin>,
}

impl vfs::FileSystem for PidFs {
    fn name(&self) -> &'static str {
        "pidfs"
    }

    fn root(&self) -> vfs::Ino {
        self.pin.pidfd.pidfd_id
    }

    fn sb_id(&self) -> usize {
        self.pin.sb_id
    }

    fn getattr(&self, ino: vfs::Ino) -> vfs::Result<vfs::Attr> {
        if ino != self.pin.pidfd.pidfd_id {
            return Err(ENOENT);
        }
        Ok(vfs::Attr { ino, mode: PIDFS_MODE, nlink: 1, blksize: 4096, ..Default::default() })
    }

    fn read(&self, _ino: vfs::Ino, _off: u64, _buf: &mut [u8]) -> vfs::Result<usize> {
        Err(EINVAL)
    }

    fn write(&self, _ino: vfs::Ino, _off: u64, _buf: &[u8]) -> vfs::Result<usize> {
        Err(EINVAL)
    }
}
exec static PIDFD_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

struct PidExitInfo {
    exit_status: i32,
    cred: crate::perm::Cred,
    ppid: u32,
    cgroup_id: u64,
}

impl PidExitInfo {
    fn clone_info(&self) -> Self {
        Self {
            exit_status: self.exit_status,
            cred: self.cred,
            ppid: self.ppid,
            cgroup_id: self.cgroup_id,
        }
    }
}

pub(crate) struct PidFdCore {
    pid: u32,
    pidfd_id: u64,
    exit_cache: SpinLock<Option<PidExitInfo>>,
    wq: WaitQueue,
    pub(crate) hub: PollHub,
    pub(crate) edge_gen: AtomicU64Cell,
}

pub struct PidFd {
    pub pid: u32,
    pub pidfd_id: u64,
    pub pid_ns: Arc<crate::nsproxy::PidNs>,
    pub is_thread: bool,
    /// For a thread pidfd, the task's sched id when opened (0 if unknown).
    pub task_id: u64,
    pub(crate) core: Shared<PidFdCore>,
}

impl PidFd {
    fn drop_inner(&mut self) {
        let my_id = Shared::id(&self.core);
        let mut g = PIDFDS.lock_irqsave();
        let g_v = &mut *g;
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 || g_v[i].id() == my_id {
                let _ = g_v.remove(i);
            } else {
                i += 1;
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for PidFd {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

/// pidfs_exit(): the exit record on every pidfd of `p`, or with `th`, on
/// the thread pidfds of that exiting thread (status: its exit code).
pub fn record_pidfd_exit(p: &crate::process::Process, th: Option<(&crate::process::Thread, i32)>) {
    if !PIDFD_ACTIVE.load_relaxed() {
        return;
    }
    let ppid = match p.parent_proc() {
        Some(x) => x.pid,
        None => 0,
    };
    let is_thread = th.is_some();
    let (key_pid, key_id, status, cred) = match th {
        Some((t, st)) => {
            // Copy the thread's own credentials out before p.cred(): the lock
            // order is proc.cred, then thread.own_cred.
            let own = *t.own_cred.lock_irqsave();
            (t.tid, t.tid as u64, st, crate::perm::pick_cred(own, p.cred()))
        }
        None => (p.pid, p.pidfd_id, p.exit_status.load(), p.cred()),
    };
    let info = PidExitInfo {
        exit_status: status,
        cred,
        ppid,
        cgroup_id: crate::cgroup::cgroup_id_of_pid(p.pid),
    };
    let mut list: Vec<Shared<PidFdCore>> = Vec::new();
    {
        let mut g = PIDFDS.lock_irqsave();
        let g_v = &mut *g;
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 {
                let _ = g_v.remove(i);
            } else {
                if let Some(pf) = g_v[i].upgrade() {
                    if pf.pid == key_pid && pf.pidfd_id == key_id {
                        list.push(pf);
                    }
                }
                i += 1;
            }
        }
    }
    let mut li: usize = 0;
    while li < list.len()
        decreases list.len() - li,
    {
        {
            // A thread pidfd that already has a record belongs to an earlier
            // thread with the same tid.
            let mut ec = list[li].exit_cache.lock_irqsave();
            if !is_thread || ec.is_none() {
                *ec = Some(info.clone_info());
            }
        }
        li += 1;
    }
}

impl AnonFile for PidFd {
    fn name(&self) -> &'static str { "[pidfd]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.core) }
    fn poll(&self) -> u16 {
        // pidfd_poll(): a reaped task is EPOLLIN | EPOLLHUP, an exited one EPOLLIN.
        if self.is_thread {
            if !crate::process::tid_exists(self.pid) { POLLIN | crate::syscall::POLLHUP } else { 0 }
        } else {
            match crate::process::find_process(self.pid) {
                Some(p) => {
                    if p.pidfd_id != self.pidfd_id {
                        POLLIN | crate::syscall::POLLHUP
                    } else if p.zombie.load() {
                        POLLIN
                    } else {
                        0
                    }
                }
                None => POLLIN | crate::syscall::POLLHUP,
            }
        }
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> R {
        const EREMOTE: i32 = 66;
        // FS_IOC_GETVERSION, _IOR('v', 1, long): the pidfs inode generation,
        // which is 0 on 64-bit (pidfs_gen()).
        if cmd == 0x8008_7601u32 {
            return match crate::uaccess::write_val(arg, &0u32) {
                Ok(_) => Ok(0),
                Err(_) => Err(EFAULT),
            };
        }
        // PIDFD_GET_*_NAMESPACE, _IO(0xFF, 1..10): the task's namespace as a new
        // nsfs fd (pidfd_ioctl() -> open_namespace(), always O_CLOEXEC).
        if (cmd >> 8) == 0xff && (cmd & 0xff) >= 1 && (cmd & 0xff) <= 10 {
            // procfs ns order: cgroup, ipc, mnt, net, pid, pid_for_children,
            // time, time_for_children, user, uts.
            let kind: &str = match cmd & 0xff {
                1 => "cgroup",
                2 => "ipc",
                3 => "mnt",
                4 => "net",
                5 => "pid",
                6 => "pid_for_children",
                7 => "time",
                8 => "time_for_children",
                9 => "user",
                _ => "uts",
            };
            let caller_pns = crate::nsproxy::current().pid;
            if !self.pid_ns.descends_from(&caller_pns) { return Err(ESRCH); }
            match crate::process::find_process(self.pid) {
                Some(p) if p.pidfd_id == self.pidfd_id && !p.zombie.load_relaxed() => {}
                _ => return Err(ESRCH),
            }
            let vpid = caller_pns.vpid_of(self.pid);
            if vpid == 0 { return Err(ESRCH); }
            let me = match crate::process::current_process() {
                Some(x) => x,
                None => return Err(ESRCH),
            };
            let root = me.fs.lock_irqsave().root;
            let mut path = String::from("/proc/");
            vfs::vops::push_dec_u64(&mut path, vpid as u64);
            path.push_str("/ns/");
            path.push_str(kind);
            let v = crate::storage::ns();
            let f = match crate::syscall_fs::do_open_path_file(&v, root, &path, crate::process::O_CLOEXEC, 0, 0, 0) {
                Ok(f) => f,
                Err(e) => return Err(if e == ENOENT { EOPNOTSUPP } else { e }),
            };
            return crate::syscall::install(f, true);
        }
        if (cmd >> 30) != 3 || ((cmd >> 8) & 0xff) != 0xff || (cmd & 0xff) != 11 {
            return Err(ENOTTY);
        }
        let sz = ((cmd >> 16) & 0x3fff) as usize;
        if sz < 64 || sz > 4096 { return Err(EINVAL); }
        if arg == 0 { return Err(EINVAL); }
        let req_mask: u64 = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        let caller_pns = crate::nsproxy::current().pid;
        if !self.pid_ns.descends_from(&caller_pns) {
            return Err(EREMOTE);
        }
        // A thread pidfd of a live thread reports that thread: pid is its
        // tid, tgid its process, credentials its own.
        let live_thread = if self.is_thread { crate::process::find_thread(self.pid) } else { None };
        let live = match crate::process::find_process(self.pid) {
            Some(p) if p.pidfd_id == self.pidfd_id => Some(p),
            _ => match &live_thread {
                Some(t) => Some(t.process.clone()),
                None => None,
            },
        };
        let mut buf = vfs::vops::vec_zeroed(sz);
        let mut out_mask: u64 = 1 | 2 | 4;
        if let Some(p) = live {
            // Copy the thread's own credentials out before p.cred(): the lock
            // order is proc.cred, then thread.own_cred (commit_cred_locked()).
            let cr = match &live_thread {
                Some(t) => {
                    let own = *t.own_cred.lock_irqsave();
                    crate::perm::pick_cred(own, p.cred())
                }
                None => p.cred(),
            };
            let ppid = match p.parent_proc() {
                Some(x) => caller_pns.vpid_of(x.pid),
                None => 0,
            };
            let vpid = caller_pns.vpid_of(p.pid);
            // A zombie has no exit information yet: pidfs_exit() records it
            // when the task is reaped.
            if sz >= 88 && req_mask & 32 != 0 { out_mask |= 32; }
            anon_put_u64_le(&mut buf, 0, out_mask);
            anon_put_u64_le(&mut buf, 8, crate::cgroup::cgroup_id_of_pid(p.pid));
            let vtid = if live_thread.is_some() { caller_pns.vpid_of(self.pid) } else { vpid };
            anon_put_u32_le(&mut buf, 16, vtid);
            anon_put_u32_le(&mut buf, 20, vpid);
            anon_put_u32_le(&mut buf, 24, ppid);
            let creds = [cr.uid, cr.gid, cr.euid, cr.egid, cr.suid, cr.sgid, cr.fsuid, cr.fsgid];
            let mut ci: usize = 0;
            while ci < 8
                invariant
                    0 <= ci <= 8,
                    buf@.len() == sz,
                    sz >= 64,
                decreases 8usize - ci,
            {
                anon_put_u32_le(&mut buf, 28 + ci * 4, creds[ci]);
                ci += 1;
            }
            if sz >= 88 && out_mask & 32 != 0 {
                anon_put_u64_le(&mut buf, 80, 0x2fu64);
            }
        } else {
            let ex_opt = match &*self.core.exit_cache.lock_irqsave() {
                Some(ex) => Some(ex.clone_info()),
                None => None,
            };
            if let Some(ex) = ex_opt {
                if req_mask & 8 == 0 {
                    return Err(ESRCH);
                }
                // pidfd_info() for a reaped task: only the exit record, which
                // carries the cgroup id; no credentials or pids.
                out_mask = 4 | 8;
                if sz >= 88 && req_mask & 32 != 0 { out_mask |= 32; }
                anon_put_u64_le(&mut buf, 0, out_mask);
                anon_put_u64_le(&mut buf, 8, ex.cgroup_id);
                let _ = ex.ppid;
                if buf.len() < 64 || sz != buf.len() {
                    return Err(EINVAL);
                }
                if out_mask & 8 != 0 {
                    anon_put_u32_le(&mut buf, 60, ex.exit_status as u32);
                }
                if sz >= 88 && out_mask & 32 != 0 {
                    anon_put_u64_le(&mut buf, 80, 0x2fu64);
                }
            } else {
                return Err(ESRCH);
            }
        }
        if copy_to_user(arg, &buf).is_err() {
            return Err(EFAULT);
        }
        Ok(0)
    }
}

fn alloc_pidfd_impl(id: u32, is_thread: bool, cloexec: bool, check_exists: bool) -> Result<i32, i32> {
    if check_exists {
        if is_thread {
            if !crate::process::tid_exists(id) { return Err(ESRCH); }
        } else if crate::process::find_process(id).is_none() {
            return Err(ESRCH);
        }
    }
    let (pidfd_id, pid_ns) = if is_thread {
        let tid_proc = {
            let tids = crate::process::TIDS.lock_irqsave();
            match tids.get(&id) {
                Some(t) => Some(t.process.clone()),
                None => None,
            }
        };
        if let Some(tp) = tid_proc {
            let pns = tp.ns.lock_irqsave().pid.clone();
            // The leader's thread pidfd is the same struct pid as its
            // thread-group pidfd: same pidfs inode.
            (if tp.pid == id { tp.pidfd_id } else { id as u64 }, pns)
        } else if let Some(p) = crate::process::find_process(id) {
            let pns = p.ns.lock_irqsave().pid.clone();
            (p.pidfd_id, pns)
        } else {
            (id as u64, crate::nsproxy::current().pid)
        }
    } else {
        let proc_ = crate::process::find_process(id);
        let pidfd_id = match &proc_ {
            Some(p) => p.pidfd_id,
            None => id as u64,
        };
        let pid_ns = match &proc_ {
            Some(p) => p.ns.lock_irqsave().pid.clone(),
            None => crate::nsproxy::current().pid,
        };
        (pidfd_id, pid_ns)
    };
    let core = Shared::new(PidFdCore {
        pid: id,
        pidfd_id,
        exit_cache: SpinLock::new(&PIDFD_CACHE_CLASS, None),
        wq: WaitQueue::with_class(&PIDFD_WQ_CLASS),
        hub: PollHub::new(),
        edge_gen: AtomicU64Cell::new(0),
    });
    {
        let mut g = PIDFDS.lock_irqsave();
        let g_v = &mut *g;
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 {
                let _ = g_v.remove(i);
            } else {
                i += 1;
            }
        }
        g_v.push(Shared::downgrade(&core));
        PIDFD_ACTIVE.store(true);
    }
    // A task that exited before this pidfd existed (a CLONE_PIDFD child that
    // exits at once, or pidfd_open of a zombie) gets its exit record here:
    // pidfs_exit() keeps it on the struct pid that every pidfd shares. The core
    // is already listed, so an exit after this check records it too.
    if let Some(p) = crate::process::find_process(id) {
        if p.pidfd_id == pidfd_id && p.zombie.load() {
            let ppid = match p.parent_proc() {
                Some(x) => x.pid,
                None => 0,
            };
            *core.exit_cache.lock_irqsave() = Some(PidExitInfo {
                exit_status: p.exit_status.load(),
                cred: p.cred(),
                ppid,
                cgroup_id: crate::cgroup::cgroup_id_of_pid(p.pid),
            });
        }
    }
    let task_id = if is_thread {
        match crate::process::find_thread(id) {
            Some(t) => t.task_id.load(),
            None => 0,
        }
    } else {
        0
    };
    let s = Arc::new(PidFd {
        pid: id,
        pidfd_id,
        pid_ns,
        is_thread,
        task_id,
        core,
    });
    let extra = if is_thread { 0o200 } else { 0 };
    let f = File::new(Kind::Anon(AnonHandle::PidFd(s)), process::O_RDWR | extra);
    let t = crate::syscall::files()?;
    t.alloc(0, process::Fd { file: f, cloexec })
}

pub fn alloc_pidfd_for_cloexec(pid: u32, cloexec: bool) -> Result<i32, i32> {
    alloc_pidfd_impl(pid, false, cloexec, false)
}

pub fn alloc_pidfd_for(pid: u32) -> Result<i32, i32> {
    alloc_pidfd_for_cloexec(pid, true)
}

pub fn alloc_pidfd_for_fanotify(host_id: u32, is_thread: bool) -> Result<i32, i32> {
    alloc_pidfd_impl(host_id, is_thread, true, true)
}

/// The pidfs inode number a file handle for pidfd `fd` carries (pidfs_encode_fh()
/// stores pid->ino; here the pidfd's st_ino). A non-leader thread's pidfd sets
/// bit 63 so the decoder opens that thread again.
pub(crate) fn pidfd_handle_ino(fd: i32) -> (r: Option<u64>)
    ensures
        fd < 0i32 ==> r.is_none(),
{
    if fd < 0 { return None; }
    let f = match crate::syscall::file(fd) {
        Ok(f) => f,
        Err(_) => return None,
    };
    match &f.kind {
        Kind::Anon(a) => match a.as_pidfd() {
            Some(pf) => {
                let is_proc = match crate::process::find_process(pf.pid) {
                    Some(p) => p.pidfd_id == pf.pidfd_id,
                    None => false,
                };
                Some(if pf.is_thread && !is_proc { pf.pidfd_id | 0x8000_0000_0000_0000u64 } else { pf.pidfd_id })
            }
            None => None,
        },
        _ => None,
    }
}

/// open_by_handle_at() on pidfs. pidfs_export_permission() takes only
/// O_ACCMODE|O_NONBLOCK|O_CLOEXEC|O_EXCL plus the forced O_LARGEFILE;
/// pidfs_fh_to_dentry() finds the task by its pidfs inode number while it is
/// in the table (a zombie decodes, a reaped task is ESTALE) and visible in the
/// caller's pid namespace; pidfs_export_open() opens O_RDWR.
pub(crate) fn open_pidfd_by_handle(ino: u64, flags: u32) -> (r: R)
    ensures
        (flags & !0o2404203u32) != 0u32 ==> (r.is_err() && r.unwrap_err() == EINVAL),
{
    const ESTALE: i32 = 116;
    if flags & !0o2404203u32 != 0 { return Err(EINVAL); }
    let caller_pns = crate::nsproxy::current().pid;
    let (hpid, vis_pid, is_thread) = if ino & 0x8000_0000_0000_0000u64 != 0 {
        let low = ino & 0x7fff_ffff_ffff_ffffu64;
        if low == 0 || low > 0xffff_ffffu64 { return Err(ESTALE); }
        let tid = low as u32;
        let t = match crate::process::find_thread(tid) {
            Some(t) => t,
            None => return Err(ESTALE),
        };
        (tid, t.process.pid, true)
    } else {
        let keys = {
            let g = crate::process::PROCS.lock_irqsave();
            vfs::vops::btree_keys(&*g)
        };
        let mut found: u32 = 0;
        let mut i: usize = 0;
        while i < keys.len()
            invariant 0 <= i <= keys@.len(),
            decreases keys@.len() - i,
        {
            if let Some(p) = crate::process::find_process(keys[i]) {
                if p.pidfd_id == ino {
                    found = keys[i];
                    break;
                }
            }
            i += 1;
        }
        if found == 0 { return Err(ESTALE); }
        (found, found, false)
    };
    if caller_pns.vpid_of(vis_pid) == 0 { return Err(ESTALE); }
    // O_EXCL is PIDFD_THREAD.
    let fd = alloc_pidfd_impl(hpid, is_thread || flags & 0o200u32 != 0, flags & 0o2000000u32 != 0, true)?;
    if flags & 0o4000u32 != 0 {
        if let Ok(f) = crate::syscall::file(fd) {
            let _ = f.flags.fetch_or(0o4000u32);
        }
    }
    Ok(fd as i64)
}

pub fn wake_pidfds(pid: u32) {
    if !PIDFD_ACTIVE.load_relaxed() {
        return;
    }
    let mut list: Vec<Shared<PidFdCore>> = Vec::new();
    {
        let g = PIDFDS.lock_irqsave();
        let g_v = &*g;
        let gn = g_v.len();
        let mut i: usize = 0;
        while i < gn
            invariant
                0 <= i <= gn,
                gn == g_v@.len(),
            decreases gn - i,
        {
            if let Some(p) = g_v[i].upgrade() {
                if p.pid == pid {
                    list.push(p);
                }
            }
            i += 1;
        }
    }
    let mut li: usize = 0;
    while li < list.len()
        decreases list.len() - li,
    {
        list[li].edge_gen.fetch_add(1);
        list[li].wq.wake_all();
        list[li].hub.notify();
        li += 1;
    }
}

pub fn sys_pidfd_open(pid: i32, flags: u32) -> R {
    const PIDFD_NONBLOCK: u32 = 0o4000;
    const PIDFD_THREAD: u32 = 0o200;
    if pid <= 0 || flags & !(PIDFD_NONBLOCK | PIDFD_THREAD) != 0 { return Err(EINVAL); }
    let hpid = match crate::nsproxy::host_pid_for_current(pid as u32) {
        Some(h) => h,
        None => return Err(ESRCH),
    };
    let is_thread = flags & PIDFD_THREAD != 0;
    if !is_thread && crate::process::find_process(hpid).is_none() && crate::process::tid_exists(hpid) {
        return Err(ENOENT);
    }
    let fd = alloc_pidfd_impl(hpid, is_thread, true, true)?;
    if flags & PIDFD_NONBLOCK != 0 {
        if let Ok(f) = crate::syscall::file(fd) {
            let _ = f.flags.fetch_or(PIDFD_NONBLOCK);
        }
    }
    Ok(fd as i64)
}

pub fn sys_pidfd_send_signal(pidfd: i32, sig: u32, info: u64, flags: u32) -> R {
    // PIDFD_SIGNAL_THREAD (1) or PIDFD_SIGNAL_THREAD_GROUP (2), not both.
    if flags & !3u32 != 0 || flags == 3u32 || sig > 64 { return Err(EINVAL); }
    const PIDFD_SELF_THREAD: i32 = -10000;
    const PIDFD_SELF_THREAD_GROUP: i32 = -10001;
    // The process, the thread a thread-scoped signal goes to, and the scope the
    // pidfd implies (a thread pidfd or PIDFD_SELF_THREAD is thread-scoped).
    let (p, tgt_thread, thread_scope) = if pidfd == PIDFD_SELF_THREAD || pidfd == PIDFD_SELF_THREAD_GROUP {
        let me = match crate::process::current_thread() {
            Some(t) => t,
            None => return Err(ESRCH),
        };
        let p = me.process.clone();
        (p, Some(me), pidfd == PIDFD_SELF_THREAD)
    } else {
        let f = crate::syscall::file(pidfd)?;
        match &f.kind {
            Kind::Anon(a) => {
                let pf = match a.as_pidfd() { Some(x) => x, None => return Err(EBADF) };
                if pf.is_thread {
                    let t = match crate::process::find_thread(pf.pid) {
                        Some(t) => t,
                        None => return Err(ESRCH),
                    };
                    // The pidfd names the task it was opened on: the leader's
                    // tid stays with its process (pidfd_id), any other tid is
                    // that task only (its scheduler task id), not a reuse.
                    if pf.pid == t.process.pid {
                        if t.process.pidfd_id != pf.pidfd_id { return Err(ESRCH); }
                    } else if pf.task_id != 0 && t.task_id.load() != pf.task_id {
                        return Err(ESRCH);
                    }
                    let p = t.process.clone();
                    (p, Some(t), true)
                } else {
                    let p = match crate::process::find_process(pf.pid) {
                        Some(x) => x,
                        None => return Err(ESRCH),
                    };
                    if p.pidfd_id != pf.pidfd_id {
                        return Err(ESRCH);
                    }
                    let lead = crate::process::find_thread(p.pid);
                    (p, lead, false)
                }
            }
            Kind::Inode { fs, loc, .. } => {
                let (pid, gen) = match crate::procfs::pid_of_dir(fs.name(), loc.ino) {
                    Some(pair) => pair,
                    None => return Err(EBADF),
                };
                let p = match crate::process::find_process(pid) {
                    Some(x) => x,
                    None => return Err(ESRCH),
                };
                if gen != 0 && crate::procfs::pid_gen(&p) != gen {
                    return Err(ESRCH);
                }
                let lead = crate::process::find_thread(p.pid);
                (p, lead, false)
            }
            _ => return Err(EBADF),
        }
    };
    let thread_scope = if flags == 1u32 { true } else if flags == 2u32 { false } else { thread_scope };
    if thread_scope && tgt_thread.is_none() { return Err(ESRCH); }
    let target_pid = p.pid;
    if p.zombie.load() { return Err(ESRCH); }
    if !crate::perm::may_signal(&p.cred()) { return Err(EPERM); }
    crate::landlock::check_scope_signal(&p)?;
    let si: crate::signal::Info = if info != 0 {
        let s: crate::signal::Info = match read_val(info) { Ok(v) => v, Err(_) => return Err(EFAULT) };
        let si_signo = vfs::vops::i32_from_le([s[0], s[1], s[2], s[3]]);
        if si_signo != sig as i32 { return Err(EINVAL); }
        let code = crate::signal::info_code(&s);
        // Only the task whose struct pid the signal names may send itself an
        // arbitrary siginfo (do_pidfd_send_signal(): task_pid(current) != pid).
        let me_tid = match crate::process::current_thread() {
            Some(t) => t.tid,
            None => 0,
        };
        let tgt_id = if thread_scope {
            match &tgt_thread {
                Some(t) => t.tid,
                None => 0,
            }
        } else {
            target_pid
        };
        if (code >= 0 || code == crate::signal::SI_TKILL) && tgt_id != me_tid {
            return Err(EPERM);
        }
        s
    } else {
        // prepare_kill_siginfo(): SI_TKILL for a thread-scoped signal.
        crate::signal::info_from_current(sig, if thread_scope { crate::signal::SI_TKILL } else { crate::signal::SI_USER })
    };
    if sig != 0 {
        if thread_scope {
            if let Some(t) = &tgt_thread {
                crate::signal::send_thread_info(t, sig, si);
            }
        } else {
            crate::signal::send_process_info(&p, sig, si);
        }
    }
    Ok(0)
}

pub fn sys_pidfd_getfd(pidfd: i32, targetfd: i32, flags: u32) -> R {
    if flags != 0 { return Err(EINVAL); }
    let f = crate::syscall::file(pidfd)?;
    let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EBADF) };
    let pf = match a.as_pidfd() { Some(x) => x, None => return Err(EBADF) };
    let target = match crate::process::find_process(pf.pid) {
        Some(p) if p.pidfd_id == pf.pidfd_id => p,
        _ => return Err(ESRCH),
    };
    if target.zombie.load() {
        return Err(ESRCH);
    }
    let me = match crate::process::current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    crate::ptrace::ptrace_may_access(&me, &target)?;
    let tf = {
        let tfiles = target.files.lock_irqsave().clone();
        tfiles.get_fd(targetfd)?
    };
    let my_files = crate::syscall::files()?;
    match my_files.alloc(0, process::Fd { file: tf, cloexec: true }) {
        Ok(x) => Ok(x as i64),
        Err(e) => Err(e),
    }
}

// ---- mount fscontext -------------------------------------------------------------------

exec static FSCTX_CLASS: LockClass = LockClass::new("fsctx");

pub struct FsCtxState {
    pub source: String,
    pub ro: bool,
    pub mode: Option<u32>,
    pub uid: Option<u32>,
    pub gid: Option<u32>,
    pub size: Option<String>,
    pub opts: String,
    pub param_bytes: usize,
    pub created: Option<vfs::FsHandle>,
    pub reconf_loc: Option<vfs::Loc>,
    pub lower_locs: Vec<vfs::Loc>,
    pub data_locs: Vec<vfs::Loc>,
    pub upper_loc: Option<vfs::Loc>,
    pub work_loc: Option<vfs::Loc>,
}

pub struct FsContext {
    pub(crate) id: u64,
    pub fs_type: String,
    pub st: SpinLock<FsCtxState>,
}

impl FsContext {
    pub fn new(fs_type: String) -> Arc<Self> {
        Arc::new(Self {
            id: NEXT_ANON_ID.fetch_add(1),
            fs_type,
            st: SpinLock::new(&FSCTX_CLASS, FsCtxState {
                source: String::new(),
                ro: false,
                mode: None,
                uid: None,
                gid: None,
                size: None,
                opts: String::new(),
                param_bytes: 0,
                created: None,
                reconf_loc: None,
                lower_locs: Vec::new(),
                data_locs: Vec::new(),
                upper_loc: None,
                work_loc: None,
            }),
        })
    }

    pub fn new_reconf(fs_type: String, loc: vfs::Loc, ro: bool) -> Arc<Self> {
        Arc::new(Self {
            id: NEXT_ANON_ID.fetch_add(1),
            fs_type,
            st: SpinLock::new(&FSCTX_CLASS, FsCtxState {
                source: String::new(),
                ro,
                mode: None,
                uid: None,
                gid: None,
                size: None,
                opts: String::new(),
                param_bytes: 0,
                created: None,
                reconf_loc: Some(loc),
                lower_locs: Vec::new(),
                data_locs: Vec::new(),
                upper_loc: None,
                work_loc: None,
            }),
        })
    }
}

exec static PERF_CLASS: LockClass = LockClass::new("perf_event");
exec static PERF_LIST_CLASS: LockClass = LockClass::new("perf_events_list");
exec static NEXT_PERF_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static PERF_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);
exec static PERF_SAMPLING_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static PMU_INIT: AtomicBoolCell = AtomicBoolCell::new(false);
exec static SW_COUNTERS: [AtomicU64Cell; 11] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static PERF_EVENTS: SpinLock<Vec<WeakShared<PerfEventCore>>> = SpinLock::new(&PERF_LIST_CLASS, Vec::new());

pub fn perf_sampling_active() -> bool {
    PERF_SAMPLING_COUNT.load_relaxed() != 0
}

struct PerfState {
    enabled: bool,
    start_ns: u64,
    accum_enabled_ns: u64,
    accum_running_ns: u64,
    accum_val: u64,
    start_raw: u64,
    sample_period: u64,
    sample_ticks: u64,
    refresh: i32,
    lost: u64,
    children: Vec<WeakShared<PerfEventCore>>,
    output_target: Option<WeakShared<PerfEventCore>>,
    mmap_frames: Option<Arc<Vec<Shared<crate::usermm::Frame>>>>,
    mmap_data_size: usize,
    bpf_prog_id: Option<u32>,
}

pub(crate) struct PerfEventCore {
    id: u64,
    ty: u32,
    config: u64,
    sample_type: u64,
    #[allow(dead_code)]
    read_format: u64,
    pid: i32,
    cpu: i32,
    leader_id: u64,
    hw_slot: AtomicU32Cell,
    has_sampling: AtomicBoolCell,
    hub: PollHub,
    st: SpinLock<PerfState>,
}

pub struct PerfEventFd {
    pub id: u64,
    pub ty: u32,
    pub config: u64,
    pub sample_type: u64,
    pub read_format: u64,
    pub(crate) core: Shared<PerfEventCore>,
}

fn perf_cur_raw(ty: u32, config: u64, hw_slot: u8, now: u64, dfr0: u64) -> u64 {
    match ty {
        PERF_TYPE_HARDWARE | PERF_TYPE_HW_CACHE | PERF_TYPE_RAW => {
            if hw_slot != 0xff {
                crate::pmu::read_hw_slot(hw_slot)
            } else {
                let cyc = if perf_pmuver_supported(dfr0) {
                    crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmccntrEl0, 0)
                } else {
                    crate::clock::counter().saturating_mul(16)
                };
                if ty == PERF_TYPE_HARDWARE && config == PERF_COUNT_HW_INSTRUCTIONS { cyc / 2 } else { cyc }
            }
        }
        PERF_TYPE_SOFTWARE => match config {
            PERF_COUNT_SW_CPU_CLOCK | PERF_COUNT_SW_TASK_CLOCK => now,
            2..=8 => SW_COUNTERS[config as usize].load(),
            _ => 0,
        },
        _ => 0,
    }
}

impl PerfEventCore {
    fn snap(&self, now: u64, dfr0: u64) -> (u64, u64, u64, u64, u64) {
        let slot = self.hw_slot.load_relaxed() as u8;
        let st = self.st.lock_irqsave();
        let mut val = st.accum_val;
        let mut en = st.accum_enabled_ns;
        let mut run = st.accum_running_ns;
        if st.enabled {
            let dt = now.saturating_sub(st.start_ns);
            en = en.saturating_add(dt);
            run = run.saturating_add(dt);
            if matches!(self.ty, PERF_TYPE_HARDWARE | PERF_TYPE_HW_CACHE | PERF_TYPE_RAW)
                || (self.ty == PERF_TYPE_SOFTWARE && self.config <= 8)
            {
                let cr = perf_cur_raw(self.ty, self.config, slot, now, dfr0);
                val = val.saturating_add(cr.saturating_sub(st.start_raw));
            }
        }
        (val, en, run, self.id, st.lost)
    }

    fn apply_ioc_op(&self, op: u32, now: u64, dfr0: u64) {
        const PERF_EVENT_IOC_ENABLE: u32 = 0x2400;
        const PERF_EVENT_IOC_DISABLE: u32 = 0x2401;
        const PERF_EVENT_IOC_RESET: u32 = 0x2403;
        let slot = self.hw_slot.load_relaxed() as u8;
        let mut st = self.st.lock_irqsave();
        match op {
            PERF_EVENT_IOC_ENABLE => if !st.enabled {
                st.enabled = true;
                st.start_ns = now;
                st.start_raw = perf_cur_raw(self.ty, self.config, slot, now, dfr0);
            },
            PERF_EVENT_IOC_DISABLE => if st.enabled {
                let dt = now.saturating_sub(st.start_ns);
                st.accum_enabled_ns = st.accum_enabled_ns.saturating_add(dt);
                st.accum_running_ns = st.accum_running_ns.saturating_add(dt);
                if matches!(self.ty, PERF_TYPE_HARDWARE | PERF_TYPE_HW_CACHE | PERF_TYPE_RAW)
                    || (self.ty == PERF_TYPE_SOFTWARE && self.config <= 8)
                {
                    let cr = perf_cur_raw(self.ty, self.config, slot, now, dfr0);
                    st.accum_val = st.accum_val.saturating_add(cr.saturating_sub(st.start_raw));
                }
                st.enabled = false;
            },
            PERF_EVENT_IOC_RESET => {
                st.accum_val = 0;
                st.accum_enabled_ns = 0;
                st.accum_running_ns = 0;
                if st.enabled {
                    st.start_ns = now;
                    st.start_raw = perf_cur_raw(self.ty, self.config, slot, now, dfr0);
                }
            }
            _ => {}
        }
    }
}

pub fn sys_perf_event_open(attr_ptr: u64, pid: i32, cpu: i32, group_fd: i32, flags: u64) -> R {
    const PERF_FLAG_FD_CLOEXEC: u64 = 1 << 3;
    if attr_ptr == 0 {
        return Err(EINVAL);
    }
    let ty: u32 = match read_val(attr_ptr) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let size: u32 = match read_val(attr_ptr + 4) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let config: u64 = match read_val(attr_ptr + 8) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let sample_period: u64 = match read_val(attr_ptr + 16) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let sample_type: u64 = match read_val(attr_ptr + 24) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let read_format: u64 = match read_val(attr_ptr + 32) { Ok(v) => v, Err(_) => return Err(EFAULT) };
    let bitfield: u64 = match read_val(attr_ptr + 40) { Ok(v) => v, Err(_) => return Err(EFAULT) };

    perf_validate_attr_fields(ty, size, config, read_format, pid, cpu, flags)?;
    let disabled = (bitfield & 1) != 0;
    let exclude_user = (bitfield & (1 << 4)) != 0;
    let exclude_kernel = (bitfield & ((1 << 5) | (1 << 6))) != 0;
    let has_cap = crate::perm::has(image_sec::perm::CAP_PERFMON)
        || crate::perm::has(image_sec::perm::CAP_SYS_ADMIN);
    let paranoid = crate::storage::PERF_EVENT_PARANOID.load();
    perf_check_access(paranoid, ty, cpu, exclude_kernel, has_cap)?;

    if ty == PERF_TYPE_TRACEPOINT && crate::trace::find_trace_event_id(config).is_none() {
        return Err(ENOENT);
    }

    let leader_arc = if group_fd != -1 {
        let gf = crate::syscall::file(group_fd)?;
        if gf.is_path() { return Err(EBADF); }
        let a = match &gf.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
        let l = match a.as_perf_event() { Some(x) => x, None => return Err(EINVAL) };
        if l.core.leader_id != l.id {
            return Err(EINVAL);
        }
        Some(gf)
    } else {
        None
    };

    let id = NEXT_PERF_ID.fetch_add(1);
    let leader_id = if let Some(ref gf) = leader_arc {
        if let Kind::Anon(a) = &gf.kind {
            match a.as_perf_event() {
                Some(l) => l.id,
                None => id,
            }
        } else { id }
    } else {
        id
    };

    let now = crate::time::now_ns();
    let dfr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Dfr0El1, 0);
    let mut alloc_slot: u8 = 0xff;
    let raw_start = match ty {
        PERF_TYPE_HARDWARE | PERF_TYPE_HW_CACHE | PERF_TYPE_RAW => {
            if !perf_pmuver_supported(dfr0) {
                return Err(ENOENT);
            }
            let pmcr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmcrEl0, 0);
            let num_ev = (pmcr >> 11) & 0x1f;
            if num_ev == 0 && !(ty == PERF_TYPE_HARDWARE && config == PERF_COUNT_HW_CPU_CYCLES) {
                return Err(ENOENT);
            }
            if !PMU_INIT.swap(true) {
                crate::pmu::init_cpu();
            }
            let target_tid = if pid > 0 { pid as u64 } else { 0 };
            if let Some(s) = crate::pmu::alloc_hw_slot(ty, config, exclude_kernel, exclude_user, target_tid) {
                alloc_slot = s;
                crate::pmu::read_hw_slot(s)
            } else {
                let cyc = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmccntrEl0, 0);
                if ty == PERF_TYPE_HARDWARE && config == PERF_COUNT_HW_INSTRUCTIONS { cyc / 2 } else { cyc }
            }
        }
        PERF_TYPE_SOFTWARE => match config {
            PERF_COUNT_SW_CPU_CLOCK | PERF_COUNT_SW_TASK_CLOCK => now,
            2..=8 => SW_COUNTERS[config as usize].load(),
            _ => 0,
        },
        _ => 0,
    };

    let is_sampling = sample_period > 0;
    if is_sampling {
        let _ = PERF_SAMPLING_COUNT.fetch_add(1);
    }
    let pe_core = Shared::new(PerfEventCore {
        id,
        ty,
        config,
        sample_type,
        read_format,
        pid,
        cpu,
        leader_id,
        hw_slot: AtomicU32Cell::new(alloc_slot as u32),
        has_sampling: AtomicBoolCell::new(is_sampling),
        hub: PollHub::new(),
        st: SpinLock::new(&PERF_CLASS, PerfState {
            enabled: !disabled,
            start_ns: if disabled { 0 } else { now },
            accum_enabled_ns: 0,
            accum_running_ns: 0,
            accum_val: 0,
            start_raw: raw_start,
            sample_period,
            sample_ticks: 0,
            refresh: -1,
            lost: 0,
            children: Vec::new(),
            output_target: None,
            mmap_frames: None,
            mmap_data_size: 0,
            bpf_prog_id: None,
        }),
    });

    if let Some(ref gf) = leader_arc {
        if let Kind::Anon(a) = &gf.kind {
            if let Some(l) = a.as_perf_event() {
                l.core.st.lock_irqsave().children.push(Shared::downgrade(&pe_core));
            }
        }
    }
    {
        let mut g = PERF_EVENTS.lock_irqsave();
        let g_v = &mut *g;
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 {
                let _ = g_v.remove(i);
            } else {
                i += 1;
            }
        }
        g_v.push(Shared::downgrade(&pe_core));
        PERF_ACTIVE.store(g_v.len().min(u32::MAX as usize) as u32);
    }
    let cloexec = if flags & PERF_FLAG_FD_CLOEXEC != 0 { 0o2000000 } else { 0 };
    let pe = Arc::new(PerfEventFd {
        id,
        ty,
        config,
        sample_type,
        read_format,
        core: pe_core,
    });
    install_anon(AnonHandle::PerfEventFd(pe), cloexec)
}

fn perf_mask_idx(x: usize, mask: usize) -> (r: usize)
    ensures r <= mask,
{
    let r = x & mask;
    proof {
        assert((x & mask) <= mask) by (bit_vector);
    }
    r
}

pub fn mmap_perf(p: &PerfEventFd, off: u64, len: u64) -> Result<(&'static str, Arc<Vec<Shared<crate::usermm::Frame>>>, usize), i32> {
    if !perf_mmap_len_valid(off, len) || len < 8192 {
        return Err(EINVAL);
    }
    let npages = (len as usize) / 4096;
    let mut frames = Vec::with_capacity(npages);
    let mut pi: usize = 0;
    while pi < npages
        invariant
            0 <= pi <= npages,
            frames@.len() == pi,
        decreases npages - pi,
    {
        let fr = match crate::usermm::Frame::new_zeroed() {
            Some(f) => f,
            None => return Err(ENOMEM),
        };
        frames.push(Shared::new(fr));
        pi += 1;
    }
    if frames.is_empty() {
        return Err(EINVAL);
    }
    let data_size = len - 4096;
    let mut st = p.core.st.lock_irqsave();
    let mut hdr = [0u8; 4096];
    perf_pack_mmap_hdr(&mut hdr, st.accum_enabled_ns, st.accum_running_ns, data_size);
    frames[0].write_bytes(0, &hdr);
    let arc_frames = Arc::new(frames);
    st.mmap_frames = Some(arc_frames.clone());
    st.mmap_data_size = data_size as usize;
    Ok(("perf_event", arc_frames, 0))
}

fn write_perf_sample_to_frames(
    frames: &Arc<Vec<Shared<crate::usermm::Frame>>>,
    ds: usize,
    sample_type: u64,
    pe_id: u64,
    ty: u32,
    ip: u64,
    pid: u32,
    tid: u32,
    now: u64,
    cpu: usize,
    period: u64,
    callchain: &[u64],
    data: &[u8],
) -> bool {
    let npg = ds / 4096;
    if ds < 4096 || npg == 0 || ds > (1usize << 30) || frames.len() < 1 + npg {
        return false;
    }
    let mut hb = [0u8; 8];
    frames[0].read_bytes(1024, &mut hb);
    let head = vfs::vops::u64_from_le(hb);
    frames[0].read_bytes(1032, &mut hb);
    let tail = vfs::vops::u64_from_le(hb);
    let mut rec = vfs::vops::vec_zeroed(8);
    if (sample_type & PERF_SAMPLE_IP) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(ip));
    }
    if (sample_type & PERF_SAMPLE_TID) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u32_to_le(pid));
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u32_to_le(tid));
    }
    if (sample_type & PERF_SAMPLE_TIME) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(now));
    }
    if (sample_type & PERF_SAMPLE_ADDR) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(0u64));
    }
    if (sample_type & PERF_SAMPLE_ID) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(pe_id));
    }
    if (sample_type & PERF_SAMPLE_CPU) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u32_to_le(cpu as u32));
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u32_to_le(0u32));
    }
    if (sample_type & PERF_SAMPLE_CALLCHAIN) != 0 {
        let nr = callchain.len().min(64);
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(nr as u64));
        let mut ci: usize = 0;
        while ci < nr
            invariant 0 <= ci <= nr <= callchain@.len(),
            decreases nr - ci,
        {
            vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(callchain[ci]));
            ci += 1;
        }
    }
    if (sample_type & PERF_SAMPLE_PERIOD) != 0 {
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u64_to_le(period));
    }
    if ((sample_type & PERF_SAMPLE_RAW) != 0 || ty == u32::MAX) && data.len() <= 65536 {
        let padded = (data.len() + 4 + 7) & !7;
        vfs::vops::vec_extend_from_slice(&mut rec, &vfs::vops::u32_to_le(padded.saturating_sub(4) as u32));
        vfs::vops::vec_extend_from_slice(&mut rec, data);
        let target_len = rec.len().saturating_add(padded.saturating_sub(4 + data.len()));
        vfs::vops::vec_resize(&mut rec, target_len, 0u8);
    }
    let rlen = rec.len();
    let rmod = rlen & 7usize;
    proof {
        assert(rmod <= 7usize) by (bit_vector)
            requires rmod == (rlen & 7usize);
    }
    let pad = (8usize - rmod) & 7usize;
    let mut p: usize = 0;
    while p < pad
        invariant 0 <= p <= pad,
        decreases pad - p,
    {
        rec.push(0);
        p += 1;
    }
    if rec.len() < 8 {
        return false;
    }
    #[verifier::truncate]
    let sz = rec.len() as u16;
    anon_put_u32_le(&mut rec, 0, PERF_RECORD_SAMPLE);
    anon_put_u16_le(&mut rec, 4, 0u16);
    anon_put_u16_le(&mut rec, 6, sz);
    if perf_ring_free(head, tail, ds) < rec.len() {
        return false;
    }
    let mask = ds - 1;
    #[verifier::truncate]
    let mut pos = perf_mask_idx(head as usize, mask);
    let mut off = 0usize;
    while off < rec.len()
        invariant
            0 <= off <= rec@.len(),
            npg > 0,
            frames@.len() >= 1 + npg,
            ds <= (1usize << 30),
            mask == ds - 1,
            pos <= mask,
        decreases rec.len() - off,
    {
        let pg = (pos / 4096) % npg;
        let pgoff = pos % 4096;
        let chunk = (rec.len() - off).min(4096 - pgoff);
        frames[1 + pg].write_bytes(pgoff, &rec[off..off + chunk]);
        off += chunk;
        pos = perf_mask_idx(pos.wrapping_add(chunk), mask);
    }
    let new_head = head.wrapping_add(rec.len() as u64);
    frames[0].write_bytes(1024, &vfs::vops::u64_to_le(new_head));
    true
}

pub fn perf_on_sample_tick(cpu: usize, ip: u64, callchain: &[u64]) {
    if !perf_sampling_active() {
        return;
    }
    let live: Vec<Shared<PerfEventCore>> = {
        let mut g = match PERF_EVENTS.try_lock_irqsave() {
            Some(guard) => guard,
            None => return,
        };
        let g_v = &mut *g;
        let mut out = Vec::new();
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 {
                let _ = g_v.remove(i);
            } else {
                if let Some(pe) = g_v[i].upgrade() {
                    if pe.has_sampling.load_relaxed() {
                        out.push(pe);
                    }
                }
                i += 1;
            }
        }
        out
    };
    if live.is_empty() {
        return;
    }
    let cur_pid = (crate::sched::current_syscall_fast_flags() >> 32) as u32;
    let now = crate::time::now_ns();
    let tick_ns = 1_000_000_000u64 / (crate::time::HZ as u64);
    let mut pi: usize = 0;
    while pi < live.len()
        invariant 0 <= pi <= live@.len(),
        decreases live@.len() - pi,
    {
        let pe = &live[pi];
        pi += 1;
        if pe.cpu != -1 && pe.cpu != (cpu as i32) {
            continue;
        }
        if pe.pid > 0 && (pe.pid as u32) != cur_pid {
            continue;
        }
        let mut notify = false;
        if let Some(mut st_g) = pe.st.try_lock_irqsave() {
            let st = &mut *st_g;
            if st.enabled && st.sample_period > 0 {
                st.sample_ticks = st.sample_ticks.saturating_add(tick_ns);
                if st.sample_ticks >= st.sample_period || pe.ty == PERF_TYPE_SOFTWARE {
                    let per = st.sample_period;
                    st.sample_ticks = 0;
                    if let Some(ref frames) = st.mmap_frames {
                        let ds = st.mmap_data_size;
                        if write_perf_sample_to_frames(
                            frames, ds, pe.sample_type, pe.id, pe.ty, ip, cur_pid, cur_pid, now, cpu, per, callchain, &[],
                        ) {
                            notify = true;
                        } else {
                            st.lost = st.lost.saturating_add(1);
                        }
                    }
                }
            }
        }
        if notify && crate::sched::locks_held() == 0 {
            pe.hub.notify();
        }
    }
}

pub fn perf_record_event(ty: u32, id_or_cfg: u64, cpu: usize, pid: u32, data: &[u8]) {
    if ty == PERF_TYPE_SOFTWARE && (id_or_cfg as usize) < 11 {
        let _ = SW_COUNTERS[id_or_cfg as usize].fetch_add(1);
    } else if ty == u32::MAX {
        let _ = SW_COUNTERS[PERF_COUNT_SW_BPF_OUTPUT as usize].fetch_add(1);
    }
    if PERF_ACTIVE.load() == 0 {
        return;
    }
    let live: Vec<Shared<PerfEventCore>> = {
        let mut g = match PERF_EVENTS.try_lock_irqsave() {
            Some(guard) => guard,
            None => return,
        };
        let g_v = &mut *g;
        let mut out = Vec::new();
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 {
                let _ = g_v.remove(i);
            } else {
                if let Some(pe) = g_v[i].upgrade() {
                    out.push(pe);
                }
                i += 1;
            }
        }
        out
    };
    let now = crate::time::now_ns();
    let mut pei: usize = 0;
    while pei < live.len()
        decreases live.len() - pei,
    {
        let pe = &live[pei];
        pei += 1;
        let hit = if ty == u32::MAX {
            pe.id == id_or_cfg && pe.ty == PERF_TYPE_SOFTWARE && pe.config == PERF_COUNT_SW_BPF_OUTPUT
        } else {
            pe.ty == ty && pe.config == id_or_cfg
        };
        if !hit {
            continue;
        }
        let mut bpf_pid = None;
        let mut notify = false;
        let mut out_pe: Option<Shared<PerfEventCore>> = None;
        if let Some(mut st_g) = pe.st.try_lock_irqsave() {
            let st = &mut *st_g;
            if !st.enabled {
                continue;
            }
            if pe.ty == PERF_TYPE_TRACEPOINT || ty == u32::MAX {
                st.accum_val = st.accum_val.saturating_add(1);
            }
            let cur_r = st.refresh;
            if cur_r > 0 {
                let nr = cur_r - 1;
                st.refresh = nr;
                if nr == 0 {
                    st.enabled = false;
                }
            }
            bpf_pid = st.bpf_prog_id;
            if let Some(ref w) = st.output_target {
                out_pe = w.upgrade();
            }
            if out_pe.is_none() && st.mmap_frames.is_some() {
                if let Some(ref frames) = st.mmap_frames {
                    let ds = st.mmap_data_size;
                    if write_perf_sample_to_frames(
                        frames, ds, pe.sample_type, pe.id, ty, 0u64, pid, pid, now, cpu, 1u64, &[], data,
                    ) {
                        notify = true;
                    } else {
                        st.lost = st.lost.saturating_add(1);
                    }
                }
            }
        }
        if let Some(target) = out_pe {
            if let Some(mut ost) = target.st.try_lock_irqsave() {
                if let Some(ref frames) = ost.mmap_frames {
                    let ds = ost.mmap_data_size;
                    let npg = ds / 4096;
                    if ds >= 4096 && npg > 0 && ds <= (1usize << 30) && frames.len() >= 1 + npg && data.len() <= 65536 {
                        let mut hb = [0u8; 8];
                        frames[0].read_bytes(1024, &mut hb);
                        let head = vfs::vops::u64_from_le(hb);
                        frames[0].read_bytes(1032, &mut hb);
                        let tail = vfs::vops::u64_from_le(hb);
                        let dlen = data.len();
                        let raw_pad = (dlen + 4 + 7) & !7;
                        proof {
                            assert(((add(dlen, 11usize) & !7usize) <= add(dlen, 11usize))
                                && ((add(dlen, 11usize) & !7usize) >= 8usize)
                                && ((add(dlen, 11usize) & !7usize) >= add(dlen, 4usize))) by (bit_vector)
                                requires dlen <= 65536usize;
                        }
                        let rec_len = 8 + raw_pad;
                        if perf_ring_free(head, tail, ds) >= rec_len {
                            let mut rec = vfs::vops::vec_zeroed(rec_len);
                            anon_put_u32_le(&mut rec, 0, PERF_RECORD_SAMPLE);
                            #[verifier::truncate]
                            let rsz = rec_len as u16;
                            anon_put_u16_le(&mut rec, 6, rsz);
                            anon_put_u32_le(&mut rec, 8, (raw_pad - 4) as u32);
                            let mut ci: usize = 0;
                            while ci < dlen
                                invariant
                                    0 <= ci <= dlen,
                                    dlen == data@.len(),
                                    dlen <= 65536usize,
                                    12 + dlen <= rec@.len(),
                                    rec@.len() == rec_len,
                                decreases dlen - ci,
                            {
                                rec[12 + ci] = data[ci];
                                ci += 1;
                            }
                            let mask = ds - 1;
                            #[verifier::truncate]
                            let mut pos = perf_mask_idx(head as usize, mask);
                            let mut off = 0usize;
                            while off < rec.len()
                                invariant
                                    0 <= off <= rec@.len(),
                                    npg > 0,
                                    frames@.len() >= 1 + npg,
                                    ds <= (1usize << 30),
                                    mask == ds - 1,
                                    pos <= mask,
                                decreases rec.len() - off,
                            {
                                let pg = (pos / 4096) % npg;
                                let pgoff = pos % 4096;
                                let chunk = (rec.len() - off).min(4096 - pgoff);
                                frames[1 + pg].write_bytes(pgoff, &rec[off..off + chunk]);
                                off += chunk;
                                pos = perf_mask_idx(pos.wrapping_add(chunk), mask);
                            }
                            frames[0].write_bytes(1024, &vfs::vops::u64_to_le(head.wrapping_add(rec_len as u64)));
                            target.hub.notify();
                        } else {
                            ost.lost = ost.lost.saturating_add(1);
                        }
                    }
                }
            }
        }
        if crate::sched::locks_held() == 0 {
            if notify {
                pe.hub.notify();
            }
            if bpf_pid.is_some() || pe.ty == PERF_TYPE_TRACEPOINT {
                let mut ctx = [0u8; 256];
                let n = data.len().min(256);
                vfs::vops::slice_copy_from_slice(&mut ctx[..n], &data[..n]);
                crate::trace::dispatch_trace_bpf_hooks(crate::bpf::BPF_PERF_EVENT, pe.id, &mut ctx);
            }
        }
    }
}

impl PerfEventFd {
    fn drop_inner(&mut self) {
        let slot = self.core.hw_slot.swap(0xff);
        if slot != 0xff {
            crate::pmu::release_hw_slot(slot as u8);
        }
        if self.core.has_sampling.swap(false) {
            let _ = PERF_SAMPLING_COUNT.fetch_sub(1);
        }
        let my_id = Shared::id(&self.core);
        let mut g = PERF_EVENTS.lock_irqsave();
        let g_v = &mut *g;
        let mut i: usize = 0;
        while i < g_v.len()
            decreases g_v.len() - i,
        {
            if g_v[i].strong_count() == 0 || g_v[i].id() == my_id {
                let _ = g_v.remove(i);
            } else {
                i += 1;
            }
        }
        PERF_ACTIVE.store(g_v.len().min(u32::MAX as usize) as u32);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for PerfEventFd {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl AnonFile for PerfEventFd {
    fn name(&self) -> &'static str { "[perf_event]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.core) }
    fn poll(&self) -> u16 {
        let st = self.core.st.lock_irqsave();
        if let Some(ref frames) = st.mmap_frames {
            if !frames.is_empty() {
                let mut hb = [0u8; 8];
                frames[0].read_bytes(1024, &mut hb);
                let head = vfs::vops::u64_from_le(hb);
                frames[0].read_bytes(1032, &mut hb);
                let tail = vfs::vops::u64_from_le(hb);
                if head != tail { return POLLIN; }
                return 0;
            }
        }
        POLLIN
    }
    fn read(&self, buf: &mut [u8], _nonblock: bool) -> R {
        let now = crate::time::now_ns();
        let dfr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Dfr0El1, 0);
        let (val, en, run, my_id, lost) = self.core.snap(now, dfr0);
        if (self.read_format & PERF_FORMAT_GROUP) != 0 {
            let mut children: Vec<Shared<PerfEventCore>> = Vec::new();
            {
                let st = self.core.st.lock_irqsave();
                let ch_v = &st.children;
                let chn = ch_v.len();
                let mut ci: usize = 0;
                while ci < chn
                    invariant
                        0 <= ci <= chn,
                        chn == ch_v@.len(),
                    decreases chn - ci,
                {
                    if let Some(c) = ch_v[ci].upgrade() {
                        children.push(c);
                    }
                    ci += 1;
                }
            }
            let nr = 1 + children.len().min(63);
            let words = perf_read_words_needed(self.read_format, nr);
            if buf.len() < words * 8 { return Err(ENOSPC); }
            let _buf_len = buf.len();
            let mut w_off = 0usize;
            if buf.len() < 8 { return Err(ENOSPC); }
            perf_write_u64_le(buf, w_off, nr as u64); w_off += 8;
            if (self.read_format & PERF_FORMAT_TOTAL_TIME_ENABLED) != 0 && buf.len() - w_off >= 8 { perf_write_u64_le(buf, w_off, en); w_off += 8; }
            if (self.read_format & PERF_FORMAT_TOTAL_TIME_RUNNING) != 0 && buf.len() - w_off >= 8 { perf_write_u64_le(buf, w_off, run); w_off += 8; }
            if buf.len() - w_off >= 8 { perf_write_u64_le(buf, w_off, val); w_off += 8; }
            if (self.read_format & PERF_FORMAT_ID) != 0 && buf.len() - w_off >= 8 { perf_write_u64_le(buf, w_off, my_id); w_off += 8; }
            let take_ch = children.len().min(63);
            let mut chi: usize = 0;
            while chi < take_ch
                invariant
                    0 <= chi <= take_ch,
                    take_ch <= children@.len(),
                    w_off <= buf@.len(),
                    buf@.len() == _buf_len,
                decreases take_ch - chi,
            {
                let (cv, _, _, cid, _) = children[chi].snap(now, dfr0);
                if buf.len() - w_off >= 8 {
                    perf_write_u64_le(buf, w_off, cv);
                    w_off += 8;
                }
                if (self.read_format & PERF_FORMAT_ID) != 0 && buf.len() - w_off >= 8 {
                    perf_write_u64_le(buf, w_off, cid);
                    w_off += 8;
                }
                chi += 1;
            }
            if (self.read_format & PERF_FORMAT_LOST) != 0 && buf.len() - w_off >= 8 { perf_write_u64_le(buf, w_off, lost); w_off += 8; }
            Ok(w_off as i64)
        } else {
            let words = perf_read_words_needed(self.read_format, 1);
            if buf.len() < words * 8 { return Err(ENOSPC); }
            let mut w = 0usize;
            if buf.len() - w * 8 >= 8 { perf_write_u64_le(buf, w * 8, val); w += 1; }
            if (self.read_format & PERF_FORMAT_TOTAL_TIME_ENABLED) != 0 && buf.len() - w * 8 >= 8 { perf_write_u64_le(buf, w * 8, en); w += 1; }
            if (self.read_format & PERF_FORMAT_TOTAL_TIME_RUNNING) != 0 && buf.len() - w * 8 >= 8 { perf_write_u64_le(buf, w * 8, run); w += 1; }
            if (self.read_format & PERF_FORMAT_ID) != 0 && buf.len() - w * 8 >= 8 { perf_write_u64_le(buf, w * 8, my_id); w += 1; }
            if (self.read_format & PERF_FORMAT_LOST) != 0 && buf.len() - w * 8 >= 8 { perf_write_u64_le(buf, w * 8, lost); w += 1; }
            Ok((w * 8) as i64)
        }
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> R {
        const PERF_EVENT_IOC_ENABLE: u32 = 0x2400;
        const PERF_EVENT_IOC_DISABLE: u32 = 0x2401;
        const PERF_EVENT_IOC_REFRESH: u32 = 0x2402;
        const PERF_EVENT_IOC_RESET: u32 = 0x2403;
        const PERF_EVENT_IOC_PERIOD: u32 = 0x4008_2404;
        const PERF_EVENT_IOC_SET_OUTPUT: u32 = 0x2405;
        const PERF_EVENT_IOC_ID: u32 = 0x8008_2407;
        const PERF_EVENT_IOC_SET_BPF: u32 = 0x4004_2408;
        let now = crate::time::now_ns();
        let dfr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Dfr0El1, 0);
        match cmd {
            PERF_EVENT_IOC_ENABLE | PERF_EVENT_IOC_DISABLE | PERF_EVENT_IOC_RESET => {
                self.core.apply_ioc_op(cmd, now, dfr0);
                if (arg & 1) != 0 {
                    let mut children: Vec<Shared<PerfEventCore>> = Vec::new();
                    {
                        let st = self.core.st.lock_irqsave();
                        let ch_v = &st.children;
                        let chn = ch_v.len();
                        let mut ci: usize = 0;
                        while ci < chn
                            invariant
                                0 <= ci <= chn,
                                chn == ch_v@.len(),
                            decreases chn - ci,
                        {
                            if let Some(c) = ch_v[ci].upgrade() {
                                children.push(c);
                            }
                            ci += 1;
                        }
                    }
                    let mut ci: usize = 0;
                    while ci < children.len()
                        decreases children.len() - ci,
                    {
                        children[ci].apply_ioc_op(cmd, now, dfr0);
                        ci += 1;
                    }
                }
                Ok(0)
            }
            PERF_EVENT_IOC_REFRESH => {
                let count = arg as i32;
                if count <= 0 { return Err(EINVAL); }
                let slot = self.core.hw_slot.load_relaxed() as u8;
                let mut st = self.core.st.lock_irqsave();
                st.refresh = count;
                if !st.enabled {
                    st.enabled = true;
                    st.start_ns = now;
                    st.start_raw = perf_cur_raw(self.ty, self.config, slot, now, dfr0);
                }
                Ok(0)
            }
            PERF_EVENT_IOC_PERIOD => {
                let p: u64 = match read_val(arg) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                if p > 0 && !self.core.has_sampling.swap(true) {
                    let _ = PERF_SAMPLING_COUNT.fetch_add(1);
                } else if p == 0 && self.core.has_sampling.swap(false) {
                    let _ = PERF_SAMPLING_COUNT.fetch_sub(1);
                }
                self.core.st.lock_irqsave().sample_period = p;
                Ok(0)
            }
            PERF_EVENT_IOC_SET_OUTPUT => {
                let out_fd = arg as i32;
                if out_fd == -1 {
                    self.core.st.lock_irqsave().output_target = None;
                    return Ok(0);
                }
                let f = crate::syscall::file(out_fd)?;
                let a = match &f.kind { Kind::Anon(a) => a, _ => return Err(EINVAL) };
                let target = match a.as_perf_event() { Some(t) => t, None => return Err(EINVAL) };
                if target.core.cpu != self.core.cpu { return Err(EINVAL); }
                let weak_target = Shared::downgrade(&target.core);
                self.core.st.lock_irqsave().output_target = Some(weak_target);
                Ok(0)
            }
            PERF_EVENT_IOC_ID => {
                if write_val(arg, &self.id).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            PERF_EVENT_IOC_SET_BPF => {
                let pfd = arg as i32;
                let prog = crate::bpf::prog_from_fd(pfd)?;
                if prog.prog_type == crate::bpf::BPF_PROG_TYPE_KPROBE {
                    return Err(EOPNOTSUPP);
                }
                crate::bpf::attach_trace_prog(crate::bpf::BPF_PERF_EVENT, self.id, prog.id)?;
                self.core.st.lock_irqsave().bpf_prog_id = Some(prog.id);
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

// ---- dnotify ---------------------------------------------------------------------------

pub const DN_ACCESS: u32 = 0x1;
pub const DN_MODIFY: u32 = 0x2;
pub const DN_CREATE: u32 = 0x4;
pub const DN_DELETE: u32 = 0x8;
pub const DN_RENAME: u32 = 0x10;
pub const DN_ATTRIB: u32 = 0x20;
const DN_MULTISHOT: u32 = 0x8000_0000;

struct DnotifyWatch {
    file: WeakShared<File>,
    pid: u32,
    fd: i32,
    mask: u32,
    uid: u32,
    euid: u32,
    userns: u32,
}

exec static DNOTIFY_CLASS: LockClass = LockClass::new("dnotify");
exec static DNOTIFY: SpinLock<BTreeMap<(usize, u64), Vec<DnotifyWatch>>> =
    SpinLock::new(&DNOTIFY_CLASS, BTreeMap::new());
exec static DNOTIFY_ACTIVE: AtomicU32Cell = AtomicU32Cell::new(0);

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_dnotify_watches() -> bool {
    DNOTIFY_ACTIVE.load_relaxed() != 0
}

fn dnotify_total_watches(g: &BTreeMap<(usize, u64), Vec<DnotifyWatch>>) -> u32 {
    let mut tot = 0usize;
    let keys = vfs::vops::btree_keys(g);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0 <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        if let Some(v) = g.get(&keys[ki]) {
            tot = tot.saturating_add(v.len());
        }
        ki += 1;
    }
    if tot > u32::MAX as usize { u32::MAX } else { tot as u32 }
}

pub fn dnotify_set(f: &Shared<File>, fd: i32, arg: u64) -> R {
    let (fs, loc) = match &f.kind {
        Kind::Inode { fs, loc, .. } => (fs, loc),
        _ => return Err(ENOTDIR),
    };
    if !vfs::is_dir(fs.getattr(loc.ino)?.mode) {
        return Err(ENOTDIR);
    }
    let key = (fs.sb_id(), loc.ino);
    let mask = arg as u32;
    let pid = match process::current_process() {
        Some(p) => p.pid,
        None => return Err(EINVAL),
    };
    let f_id = Shared::id(f);
    let mut g = DNOTIFY.lock_irqsave();
    let keys = vfs::vops::btree_keys(&*g);
    let mut ki: usize = 0;
    while ki < keys.len()
        decreases keys.len() - ki,
    {
        let k = keys[ki];
        let empty = if let Some(v) = g.get_mut(&k) {
            let mut wi: usize = 0;
            while wi < v.len()
                decreases v.len() - wi,
            {
                if v[wi].file.strong_count() == 0 || v[wi].file.id() == f_id {
                    let _ = v.remove(wi);
                } else {
                    wi += 1;
                }
            }
            v.is_empty()
        } else {
            false
        };
        if empty {
            let _ = g.remove(&k);
        }
        ki += 1;
    }
    if (mask & !DN_MULTISHOT) != 0 {
        let sc = crate::perm::current();
        let w = DnotifyWatch {
            file: Shared::downgrade(f),
            pid,
            fd,
            mask,
            uid: sc.uid,
            euid: sc.euid,
            userns: sc.userns,
        };
        if let Some(list) = g.get_mut(&key) {
            list.push(w);
        } else {
            let mut list = Vec::new();
            list.push(w);
            let _ = g.insert(key, list);
        }
    }
    DNOTIFY_ACTIVE.store(dnotify_total_watches(&g));
    Ok(0)
}

pub fn dnotify_notify(dir_key: (usize, u64), event: u32) {
    if !has_dnotify_watches() {
        return;
    }
    let mut targets: Vec<(Shared<File>, u32, i32, u32, u32, u32)> = Vec::new();
    {
        let mut g = DNOTIFY.lock_irqsave();
        let empty = if let Some(list) = g.get_mut(&dir_key) {
            let mut wi: usize = 0;
            while wi < list.len()
                decreases list.len() - wi,
            {
                if let Some(f) = list[wi].file.upgrade() {
                    if list[wi].mask & event != 0 {
                        targets.push((f, list[wi].pid, list[wi].fd, list[wi].uid, list[wi].euid, list[wi].userns));
                        if (list[wi].mask & DN_MULTISHOT) == 0 {
                            let _ = list.remove(wi);
                        } else {
                            wi += 1;
                        }
                    } else {
                        wi += 1;
                    }
                } else {
                    let _ = list.remove(wi);
                }
            }
            list.is_empty()
        } else {
            false
        };
        if empty {
            let _ = g.remove(&dir_key);
        }
        DNOTIFY_ACTIVE.store(dnotify_total_watches(&g));
    }
    let mut ti: usize = 0;
    while ti < targets.len()
        decreases targets.len() - ti,
    {
        let (ref f, pid, fd, w_uid, w_euid, w_userns) = targets[ti];
        let sig = f.f_sig.load();
        let sig = if sig == 0 { crate::signal::SIGIO } else { sig };
        let opid = f.owner_pid.load();
        let target_pid = if opid > 0 { opid as u32 } else { pid };
        if let Some(p) = process::find_process(target_pid) {
            let ok = if opid > 0 && f.owner_cred_set.load() {
                crate::locks::file_signal_owner_may_kill(&**f, &p)
            } else {
                crate::locks::owner_may_signal(w_uid, w_euid, w_userns, &p)
            };
            if ok {
                let si = crate::signal::sigpoll_info(sig, 6 /* POLL_MSG */, 0x0401, fd);
                crate::signal::send_process_info(&p, sig, si);
            }
        }
        ti += 1;
    }
}

impl AnonFile for FsContext {
    fn name(&self) -> &'static str { "fscontext" }
    fn anon_id(&self) -> u64 { self.id }
    fn poll(&self) -> u16 { 0 }
}

} // verus!
