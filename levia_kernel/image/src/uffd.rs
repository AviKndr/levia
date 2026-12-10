// SPDX-License-Identifier: Apache-2.0
//! userfaultfd(2) (fs/userfaultfd.c): user-space page fault handling.
extern crate alloc;
use crate::anon::{AnonFile, AnonHandle, POLLIN};
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, write_val};
use crate::usermm::{Frame, Mm, MmRef, PAGE};
#[cfg(verus_keep_ghost)]
use crate::usermm::TASK_SIZE;
use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;


pub use image_io::uffd::*;

verus! {

pub exec static UNPRIVILEGED_UFFD: AtomicU32Cell ensures true {
    AtomicU32Cell::new(1)
}


pub(crate) struct UffdInv;

impl sync::spin::LockInv<UffdState> for UffdInv {
    open spec fn inv(v: &UffdState) -> bool {
        forall|i: int| 0 <= i < v.ranges@.len() ==> spec_range_wf(#[trigger] v.ranges@[i])
    }
}

proof fn lemma_page_step(cur: u64, len: u64)
    requires
        cur < len,
        len <= TASK_SIZE,
        (cur % PAGE) == 0u64,
        (len % PAGE) == 0u64,
    ensures
        (cur as int) + (PAGE as int) <= (len as int),
        (((cur as int) + (PAGE as int)) % (PAGE as int)) == 0,
{
    assert((cur as int) + (PAGE as int) <= (len as int)
        && (((cur as int) + (PAGE as int)) % (PAGE as int)) == 0) by (nonlinear_arith)
        requires
            cur < len,
            (cur % PAGE) == 0u64,
            (len % PAGE) == 0u64,
            PAGE == 4096u64;
}

fn read_u64_off(base: u64, off: u64) -> Result<u64, i32> {
    let addr = base.checked_add(off).ok_or(EFAULT)?;
    crate::uaccess::read_val(addr).map_err(|_| EFAULT)
}

fn write_off<T: crate::uaccess::UserBytes>(base: u64, off: u64, val: &T) -> Result<(), i32> {
    let addr = base.checked_add(off).ok_or(EFAULT)?;
    write_val(addr, val).map_err(|_| EFAULT)
}

exec static UFFD_CLASS: LockClass ensures true {
    LockClass::new("uffd_state")
}
exec static UFFD_EV_WQ: LockClass ensures true {
    LockClass::new("uffd_ev_wq")
}
exec static UFFD_FAULT_WQ: LockClass ensures true {
    LockClass::new("uffd_fault_wq")
}

pub struct UserfaultFd {
    mm: WeakShared<Mutex<Mm>>,
    st: SpinLock<UffdState, UffdInv>,
    ev_wq: WaitQueue,
    fault_wq: WaitQueue,
    wake_seq: AtomicU64Cell,
}

impl UserfaultFd {
    pub fn has_sigbus(&self) -> bool {
        let g = self.st.lock_irqsave_inv();
        let on = g.borrow().api_ready && (g.borrow().features & UFFD_FEATURE_SIGBUS) != 0;
        g.unlock();
        on
    }

    pub fn unregister_vma_range(&self, start: u64, end: u64) -> bool {
        if end <= start {
            return false;
        }
        let len = end - start;
        let mut g = self.st.lock_irqsave_inv();
        let mut hit = false;
        {
            let ranges = &g.borrow().ranges;
            let n = ranges.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == ranges@.len(),
                decreases n - i,
            {
                let r = ranges[i];
                if !(r.end <= start || r.start >= end) {
                    hit = true;
                    break;
                }
                i += 1;
            }
        }
        if hit {
            let _ = uffd_unregister_range(&mut g.borrow_mut().ranges, start, len);
        }
        g.unlock();
        hit
    }

    pub fn is_registered_mode(&self, page: u64, mode_bit: u64) -> bool {
        let g = self.st.lock_irqsave_inv();
        let ok = g.borrow().api_ready && uffd_is_registered_mode(&g.borrow().ranges, page, mode_bit);
        g.unlock();
        ok
    }

    pub fn overlaps_range(&self, start: u64, end: u64) -> bool {
        if end <= start {
            return false;
        }
        let g = self.st.lock_irqsave_inv();
        if !g.borrow().api_ready {
            g.unlock();
            return false;
        }
        let mut hit = false;
        {
            let ranges = &g.borrow().ranges;
            let n = ranges.len();
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == ranges@.len(),
                decreases n - i,
            {
                let r = ranges[i];
                if !(r.end <= start || r.start >= end) {
                    hit = true;
                    break;
                }
                i += 1;
            }
        }
        g.unlock();
        hit
    }

    pub fn is_rwp_async(&self) -> bool {
        let g = self.st.lock_irqsave_inv();
        let async_on = g.borrow().api_ready && (g.borrow().features & UFFD_FEATURE_RWP_ASYNC) != 0;
        g.unlock();
        async_on
    }

    fn is_closed(&self) -> bool {
        let g = self.st.lock_irqsave_inv();
        let closed = g.borrow().closed;
        g.unlock();
        closed
    }

    fn has_events(&self) -> bool {
        let g = self.st.lock_irqsave_inv();
        let non_empty = g.borrow().events.len() != 0;
        g.unlock();
        non_empty
    }

    pub fn wake_faults(&self) {
        let _ = self.wake_seq.fetch_add(1);
        self.fault_wq.wake_all();
    }

    fn queue_fault_event(&self, page: u64, flags: u64) -> bool {
        let tid = match crate::process::current_thread() {
            Some(t) => t.tid,
            None => 0,
        };
        {
            let mut g = self.st.lock_irqsave_inv();
            if g.borrow().closed {
                g.unlock();
                return false;
            }
            let ptid = if (g.borrow().features & UFFD_FEATURE_THREAD_ID) != 0 { tid } else { 0 };
            let ev = encode_fault_event_tid(page, flags, ptid);
            g.borrow_mut().events.push_back(ev);
            g.unlock();
        }
        self.ev_wq.wake_all();
        crate::anon::global_poll_hub().notify();
        true
    }

    /// Queue a PAGEFAULT event and sleep until another thread resolves `page`, poisons it, or closes uffd.
    #[verifier::exec_allows_no_decreases_clause]
    pub fn handle_missing_fault(&self, page: u64, write: bool, extra_flags: u64, from_user: bool) -> Result<(), u32> {
        if self.has_sigbus() {
            return Err(crate::signal::SIGBUS);
        }
        let flags = (if write { UFFD_PAGEFAULT_FLAG_WRITE } else { 0 }) | extra_flags;
        if !self.queue_fault_event(page, flags) {
            return Err(crate::signal::SIGSEGV);
        }
        loop {
            if crate::signal::fatal_pending_for_current() {
                return Err(crate::signal::SIGKILL);
            }
            let seq = self.wake_seq.load();
            let Some(mm_ref) = self.mm.upgrade() else {
                return Err(crate::signal::SIGSEGV);
            };
            {
                let mg = mm_ref.lock();
                if mg.poisoned_pages.contains(&page) {
                    return Err(crate::signal::SIGBUS);
                }
                if mg.has_page(page) {
                    return Ok(());
                }
            }
            if !self.is_registered_mode(page, UFFDIO_REGISTER_MODE_MISSING | UFFDIO_REGISTER_MODE_MINOR) {
                return Ok(());
            }
            if self.is_closed() {
                let mg = mm_ref.lock();
                if mg.poisoned_pages.contains(&page) {
                    return Err(crate::signal::SIGBUS);
                }
                return if mg.has_page(page) { Ok(()) } else { Err(crate::signal::SIGSEGV) };
            }
            if from_user {
                if crate::signal::pending_for_current() {
                    return Ok(());
                }
                self.fault_wq.wait_until_interruptible(|| {
                    self.wake_seq.load() != seq
                        || self.is_closed()
                        || crate::signal::pending_for_current()
                        || crate::signal::fatal_pending_for_current()
                });
            } else {
                self.fault_wq.wait_until_no_hung_task(|| {
                    self.wake_seq.load() != seq
                        || self.is_closed()
                        || crate::signal::fatal_pending_for_current()
                });
            }
        }
    }

    /// Queue a WP or Linux 7.3 RWP PAGEFAULT event and sleep until protection is cleared on
    /// `page`, the page is poisoned, or uffd closes.
    #[verifier::exec_allows_no_decreases_clause]
    fn handle_prot_fault(&self, page: u64, is_rwp: bool, write: bool, from_user: bool) -> Result<(), u32> {
        if self.has_sigbus() {
            return Err(crate::signal::SIGBUS);
        }
        let flags = if is_rwp {
            UFFD_PAGEFAULT_FLAG_RWP | if write { UFFD_PAGEFAULT_FLAG_WRITE } else { 0 }
        } else {
            UFFD_PAGEFAULT_FLAG_WRITE | UFFD_PAGEFAULT_FLAG_WP
        };
        if !self.queue_fault_event(page, flags) {
            return Err(crate::signal::SIGSEGV);
        }
        loop {
            if crate::signal::fatal_pending_for_current() {
                return Err(crate::signal::SIGKILL);
            }
            let seq = self.wake_seq.load();
            let Some(mm_ref) = self.mm.upgrade() else {
                return Err(crate::signal::SIGSEGV);
            };
            {
                let mg = mm_ref.lock();
                if mg.poisoned_pages.contains(&page) {
                    return Err(crate::signal::SIGBUS);
                }
                let still_protected = if is_rwp {
                    mg.uffd_rwp_pages.contains(&page)
                } else {
                    mg.uffd_wp_pages.contains(&page)
                };
                if !still_protected {
                    return Ok(());
                }
            }
            if !self.is_registered_mode(page, if is_rwp { UFFDIO_REGISTER_MODE_RWP } else { UFFDIO_REGISTER_MODE_WP }) {
                return Ok(());
            }
            if self.is_closed() {
                return Err(crate::signal::SIGSEGV);
            }
            if from_user {
                if crate::signal::pending_for_current() {
                    return Ok(());
                }
                self.fault_wq.wait_until_interruptible(|| {
                    self.wake_seq.load() != seq
                        || self.is_closed()
                        || crate::signal::pending_for_current()
                        || crate::signal::fatal_pending_for_current()
                });
            } else {
                self.fault_wq.wait_until_no_hung_task(|| {
                    self.wake_seq.load() != seq
                        || self.is_closed()
                        || crate::signal::fatal_pending_for_current()
                });
            }
        }
    }

    pub fn handle_wp_fault(&self, page: u64, from_user: bool) -> Result<(), u32> {
        self.handle_prot_fault(page, false, true, from_user)
    }

    pub fn handle_rwp_fault(&self, page: u64, write: bool, from_user: bool) -> Result<(), u32> {
        self.handle_prot_fault(page, true, write, from_user)
    }

    fn resolve_copy(&self, mm: &MmRef, dst: u64, frame: Shared<Frame>, wake: bool) -> Result<(), i32> {
        let mut g = mm.lock();
        if g.find(dst).is_none() {
            return Err(EFAULT);
        }
        if g.has_page(dst) {
            return Err(EEXIST);
        }
        let backup = frame.clone();
        if !g.install_uffd_page(dst, frame) {
            vfs::vops::drop_val(g);
            let _ = crate::usermm::reclaim_pages(4096);
            let mut g2 = mm.lock();
            if g2.find(dst).is_none() {
                return Err(EFAULT);
            }
            if g2.has_page(dst) {
                return Err(EEXIST);
            }
            if !g2.install_uffd_page(dst, backup) {
                return Err(ENOMEM);
            }
            vfs::vops::drop_val(g2);
        } else {
            vfs::vops::drop_val(backup);
            vfs::vops::drop_val(g);
        }
        if wake {
            self.wake_faults();
        }
        Ok(())
    }

    pub(crate) fn notify_mm_exit(&self) {
        self.wake_faults();
        self.ev_wq.wake_all();
        crate::anon::global_poll_hub().notify();
    }

    pub(crate) fn close_uffd(&self) {
        {
            let mut g = self.st.lock_irqsave_inv();
            g.borrow_mut().closed = true;
            g.unlock();
        }
        self.notify_mm_exit();
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for UserfaultFd {
    fn drop(&mut self) {
        self.close_uffd();
    }
}

pub struct UffdAnon(pub(crate) Shared<UserfaultFd>);

#[cfg(not(verus_keep_ghost))]
impl Drop for UffdAnon {
    fn drop(&mut self) {
        self.0.close_uffd();
    }
}

impl AnonFile for UffdAnon {
    fn name(&self) -> &'static str { "[userfaultfd]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.0) }

    fn poll(&self) -> u16 {
        if !self.0.has_events() { 0 } else { POLLIN }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, buf: &mut [u8], nonblock: bool) -> Result<i64, i32> {
        if buf.len() < 32 {
            return Err(EINVAL);
        }
        loop
            invariant
                buf@.len() >= 32,
        {
            let ev_opt = {
                let mut g = self.0.st.lock_irqsave_inv();
                let res = g.borrow_mut().events.pop_front();
                g.unlock();
                res
            };
            if let Some(ev) = ev_opt {
                let mut i: usize = 0;
                while i < 32
                    invariant
                        0 <= i <= 32,
                        buf@.len() >= 32,
                    decreases 32 - i,
                {
                    buf[i] = ev[i];
                    i += 1;
                }
                return Ok(32);
            }
            if self.0.is_closed() || self.0.mm.upgrade().is_none() {
                return Ok(0);
            }
            if nonblock {
                return Err(EAGAIN);
            }
            if crate::signal::fatal_pending_for_current() {
                return Err(EINTR);
            }
            if crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
            self.0.ev_wq.wait_until_interruptible(|| {
                self.0.has_events()
                    || self.0.is_closed()
                    || self.0.mm.upgrade().is_none()
                    || crate::signal::pending_for_current()
                    || crate::signal::fatal_pending_for_current()
            });
        }
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        match cmd {
            UFFDIO_API => {
                let api = read_u64_off(arg, 0)?;
                let feat = read_u64_off(arg, 8)?;
                validate_uffd_api(api, feat)?;
                let mut g = self.0.st.lock_irqsave_inv();
                if g.borrow().api_ready {
                    g.unlock();
                    return Err(EINVAL);
                }
                g.borrow_mut().api_ready = true;
                g.borrow_mut().features = feat;
                g.unlock();
                write_off(arg, 8, &SUPPORTED_FEATURES)?;
                let ioctls: u64 = (1u64 << 0) | (1u64 << 1) | (1u64 << 10) | (1u64 << 63);
                write_off(arg, 16, &ioctls)?;
                Ok(0)
            }
            UFFDIO_REGISTER => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let mode = read_u64_off(arg, 16)?;
                let end = validate_uffd_register(start, len, mode)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                {
                    let mut mg = mm.lock();
                    if !mg.is_mapped(start, end) {
                        return Err(ENOMEM);
                    }
                    mg.uffd = Some(Shared::downgrade(&self.0));
                    let mut g = self.0.st.lock_irqsave_inv();
                    if !g.borrow().api_ready {
                        g.unlock();
                        return Err(EINVAL);
                    }
                    let _ = uffd_unregister_range(&mut g.borrow_mut().ranges, start, len);
                    g.borrow_mut().ranges.push(UffdRange { start, end, mode });
                    g.unlock();
                }
                let ioctls: u64 =
                    (1u64 << 2) | (1u64 << 3) | (1u64 << 4) | (1u64 << 5)
                        | (1u64 << 6) | (1u64 << 7) | (1u64 << 8) | (1u64 << 9);
                write_off(arg, 24, &ioctls)?;
                Ok(0)
            }
            UFFDIO_UNREGISTER => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let res = if let Some(mm) = self.0.mm.upgrade() {
                    let _mg = mm.lock();
                    let mut g = self.0.st.lock_irqsave_inv();
                    let r = uffd_unregister_range(&mut g.borrow_mut().ranges, start, len);
                    g.unlock();
                    r
                } else {
                    let mut g = self.0.st.lock_irqsave_inv();
                    let r = uffd_unregister_range(&mut g.borrow_mut().ranges, start, len);
                    g.unlock();
                    r
                };
                let _end = res?;
                self.0.wake_faults();
                Ok(0)
            }
            UFFDIO_WAKE => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let _end = validate_uffd_wake(start, len)?;
                self.0.wake_faults();
                Ok(0)
            }
            UFFDIO_COPY => {
                let dst = read_u64_off(arg, 0)?;
                let src = read_u64_off(arg, 8)?;
                let len = read_u64_off(arg, 16)?;
                let mode = read_u64_off(arg, 24)?;
                let _end = validate_uffd_copy(dst, src, len)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                let mut copied = 0u64;
                let mut kbuf = vfs::vops::vec_zeroed(PAGE as usize);
                while copied < len
                    invariant
                        0 <= copied <= len,
                        (copied % PAGE) == 0u64,
                        (len % PAGE) == 0u64,
                        len <= TASK_SIZE,
                        (dst as int) + (len as int) <= (TASK_SIZE as int),
                        (src as int) + (len as int) <= (u64::MAX as int),
                        kbuf@.len() == PAGE as usize,
                    decreases len - copied,
                {
                    let frame = match Frame::new_zeroed() {
                        Some(f) => f,
                        None => {
                            let _ = crate::usermm::reclaim_pages(4096);
                            match Frame::new_zeroed() {
                                Some(f) => f,
                                None => {
                                    if copied > 0 {
                                        break;
                                    }
                                    write_off(arg, 32, &(-(ENOMEM as i64)))?;
                                    return Err(ENOMEM);
                                }
                            }
                        }
                    };
                    if copy_from_user(kbuf.as_mut_slice(), src + copied).is_err() {
                        if copied > 0 {
                            break;
                        }
                        write_off(arg, 32, &(-(EFAULT as i64)))?;
                        return Err(EFAULT);
                    }
                    frame.write_bytes(0, kbuf.as_slice());
                    match self.0.resolve_copy(&mm, dst + copied, Shared::new(frame), false) {
                        Ok(()) => {
                            proof { lemma_page_step(copied, len); }
                            copied += PAGE;
                        }
                        Err(e) => {
                            if copied > 0 {
                                break;
                            }
                            write_off(arg, 32, &(-(e as i64)))?;
                            return Err(e);
                        }
                    }
                }
                if mode & UFFD_COPY_MODE_DONTWAKE == 0 {
                    self.0.wake_faults();
                }
                write_off(arg, 32, &(copied as i64))?;
                if copied < len { Err(EAGAIN) } else { Ok(0) }
            }
            UFFDIO_ZEROPAGE => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let mode = read_u64_off(arg, 16)?;
                let _end = validate_uffd_zeropage(start, len)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                let mut done = 0u64;
                while done < len
                    invariant
                        0 <= done <= len,
                        (done % PAGE) == 0u64,
                        (len % PAGE) == 0u64,
                        len <= TASK_SIZE,
                        (start as int) + (len as int) <= (TASK_SIZE as int),
                    decreases len - done,
                {
                    let frame = match Frame::new_zeroed() {
                        Some(f) => f,
                        None => {
                            let _ = crate::usermm::reclaim_pages(4096);
                            match Frame::new_zeroed() {
                                Some(f) => f,
                                None => {
                                    if done > 0 {
                                        break;
                                    }
                                    write_off(arg, 24, &(-(ENOMEM as i64)))?;
                                    return Err(ENOMEM);
                                }
                            }
                        }
                    };
                    match self.0.resolve_copy(&mm, start + done, Shared::new(frame), false) {
                        Ok(()) => {
                            proof { lemma_page_step(done, len); }
                            done += PAGE;
                        }
                        Err(e) => {
                            if done > 0 {
                                break;
                            }
                            write_off(arg, 24, &(-(e as i64)))?;
                            return Err(e);
                        }
                    }
                }
                if mode & 1 == 0 {
                    self.0.wake_faults();
                }
                write_off(arg, 24, &(done as i64))?;
                if done < len { Err(EAGAIN) } else { Ok(0) }
            }
            UFFDIO_MOVE => {
                let dst = read_u64_off(arg, 0)?;
                let src = read_u64_off(arg, 8)?;
                let len = read_u64_off(arg, 16)?;
                let mode = read_u64_off(arg, 24)?;
                let _ = validate_uffd_move(dst, src, len, mode)?;
                let allow_src_holes = (mode & UFFD_MOVE_MODE_ALLOW_SRC_HOLES) != 0;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                let mut moved = 0u64;
                let mut fallback: Option<Shared<Frame>> = None;
                while moved < len
                    invariant
                        0 <= moved <= len,
                        (moved % PAGE) == 0u64,
                        (len % PAGE) == 0u64,
                        len <= TASK_SIZE,
                        (dst as int) + (len as int) <= (TASK_SIZE as int),
                        (src as int) + (len as int) <= (TASK_SIZE as int),
                    decreases len - moved,
                {
                    let r0 = mm.lock().move_uffd_page(dst + moved, src + moved, allow_src_holes, &mut fallback);
                    let r1 = if r0 == Err(EAGAIN) {
                        let frame = match Frame::new_zeroed() {
                            Some(f) => f,
                            None => {
                                let _ = crate::usermm::reclaim_pages(4096);
                                match Frame::new_zeroed() {
                                    Some(f) => f,
                                    None => {
                                        if moved > 0 {
                                            break;
                                        }
                                        write_off(arg, 32, &(-(ENOMEM as i64)))?;
                                        return Err(ENOMEM);
                                    }
                                }
                            }
                        };
                        fallback = Some(Shared::new(frame));
                        mm.lock().move_uffd_page(dst + moved, src + moved, allow_src_holes, &mut fallback)
                    } else {
                        r0
                    };
                    let res = if r1 == Err(ENOMEM) {
                        let _ = crate::usermm::reclaim_pages(4096);
                        mm.lock().move_uffd_page(dst + moved, src + moved, allow_src_holes, &mut fallback)
                    } else {
                        r1
                    };
                    match res {
                        Ok(()) => {
                            proof { lemma_page_step(moved, len); }
                            moved += PAGE;
                        }
                        Err(e) => {
                            if moved > 0 {
                                break;
                            }
                            write_off(arg, 32, &(-(e as i64)))?;
                            return Err(e);
                        }
                    }
                }
                vfs::vops::drop_val(fallback);
                if mode & UFFD_MOVE_MODE_DONTWAKE == 0 {
                    self.0.wake_faults();
                }
                write_off(arg, 32, &(moved as i64))?;
                if moved < len { Err(EAGAIN) } else { Ok(0) }
            }
            UFFDIO_WRITEPROTECT => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let mode = read_u64_off(arg, 16)?;
                let (end, wp, dontwake) = validate_uffd_wp(start, len, mode)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                if !mm.lock().set_uffd_wp(start, end, wp) {
                    return Err(ENOENT);
                }
                if !wp && !dontwake {
                    self.0.wake_faults();
                }
                Ok(0)
            }
            UFFDIO_CONTINUE => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let mode = read_u64_off(arg, 16)?;
                let _end = validate_uffd_continue(start, len, mode)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                let mut done = 0u64;
                while done < len
                    invariant
                        0 <= done <= len,
                        (done % PAGE) == 0u64,
                        (len % PAGE) == 0u64,
                        len <= TASK_SIZE,
                        (start as int) + (len as int) <= (TASK_SIZE as int),
                    decreases len - done,
                {
                    let r0 = mm.lock().continue_uffd_page(start + done);
                    let res = if r0 == Err(ENOMEM) {
                        let _ = crate::usermm::reclaim_pages(4096);
                        mm.lock().continue_uffd_page(start + done)
                    } else {
                        r0
                    };
                    match res {
                        Ok(()) => {
                            proof { lemma_page_step(done, len); }
                            done += PAGE;
                        }
                        Err(e) => {
                            if done > 0 {
                                break;
                            }
                            write_off(arg, 24, &(-(e as i64)))?;
                            return Err(e);
                        }
                    }
                }
                if mode & 1 == 0 {
                    self.0.wake_faults();
                }
                write_off(arg, 24, &(done as i64))?;
                if done < len { Err(EAGAIN) } else { Ok(0) }
            }
            UFFDIO_POISON => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let mode = read_u64_off(arg, 16)?;
                let end = validate_uffd_poison(start, len, mode)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                if !mm.lock().poison_range(start, end) {
                    write_off(arg, 24, &(-(EFAULT as i64)))?;
                    return Err(EFAULT);
                }
                if mode & 1 == 0 {
                    self.0.wake_faults();
                }
                write_off(arg, 24, &(len as i64))?;
                Ok(0)
            }
            UFFDIO_RWPROTECT => {
                let start = read_u64_off(arg, 0)?;
                let len = read_u64_off(arg, 8)?;
                let mode = read_u64_off(arg, 16)?;
                let (end, rwp, dontwake) = validate_uffd_rwp(start, len, mode)?;
                let mm = self.0.mm.upgrade().ok_or(ESRCH)?;
                if !mm.lock().set_uffd_rwp(start, end, rwp) {
                    return Err(ENOENT);
                }
                if !rwp && !dontwake {
                    self.0.wake_faults();
                }
                Ok(0)
            }
            UFFDIO_SET_MODE => {
                let enable = read_u64_off(arg, 0)?;
                let disable = read_u64_off(arg, 8)?;
                let mut g = self.0.st.lock_irqsave_inv();
                if !g.borrow().api_ready {
                    g.unlock();
                    return Err(EINVAL);
                }
                let cur_feat = g.borrow().features;
                let res = validate_uffd_set_mode(cur_feat, enable, disable);
                if let Ok(new_feat) = res {
                    g.borrow_mut().features = new_feat;
                }
                g.unlock();
                let _ = res?;
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

pub fn sys_userfaultfd(flags: u32) -> Result<i64, i32> {
    validate_userfaultfd_flags(
        flags,
        UNPRIVILEGED_UFFD.load() != 0,
        crate::perm::has(crate::perm::CAP_SYS_PTRACE),
    )?;
    let mm = crate::process::current_mm().ok_or(EINVAL)?;
    let u = Shared::new(UserfaultFd {
        mm: Shared::downgrade(&mm),
        st: SpinLock::new_inv(&UFFD_CLASS, UffdState {
            api_ready: false,
            features: 0,
            ranges: Vec::new(),
            events: VecDeque::new(),
            closed: false,
        }),
        ev_wq: WaitQueue::with_class(&UFFD_EV_WQ),
        fault_wq: WaitQueue::with_class(&UFFD_FAULT_WQ),
        wake_seq: AtomicU64Cell::new(0),
    });
    {
        let mut mg = mm.lock();
        let alive = match &mg.uffd {
            Some(w) => w.upgrade().is_some(),
            None => false,
        };
        if !alive {
            mg.uffd = Some(Shared::downgrade(&u));
        }
    }
    let anon = AnonHandle::Uffd(Arc::new(UffdAnon(u)));
    crate::anon::install_anon(anon, flags & (O_CLOEXEC | O_NONBLOCK))
}

} // verus!
