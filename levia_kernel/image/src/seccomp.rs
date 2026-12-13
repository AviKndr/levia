// SPDX-License-Identifier: Apache-2.0
//! seccomp(2) strict & cBPF filter mode (`kernel/seccomp.c`).
extern crate alloc;
use crate::anon::{global_poll_hub, install_anon, AnonFile, AnonHandle, POLLERR, POLLHUP, POLLIN, POLLOUT};
use crate::net::EINPROGRESS;
use crate::process::{current_process, current_thread, Fd};
use crate::sched::WaitQueue;
use crate::signal::ERESTARTSYS;
use crate::uaccess::{copy_from_user, copy_to_user};
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI64Cell, AtomicU64Cell, AtomicU8Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{i32_to_le, mem_replace, slice_copy, u32_to_le, u64_to_le};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_sec::seccomp::*;

verus! {

fn copy_user_bytes(uaddr: u64, len: usize) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == len,
        uaddr == 0u64 ==> res == Err::<Vec<u8>, i32>(EFAULT),
{
    if uaddr == 0 {
        return Err(EFAULT);
    }
    let mut raw: Vec<u8> = Vec::with_capacity(len);
    let mut idx: usize = 0;
    while idx < len
        invariant
            0 <= idx <= len,
            raw@.len() == idx,
        decreases len - idx,
    {
        raw.push(0u8);
        idx += 1;
    }
    if copy_from_user(raw.as_mut_slice(), uaddr).is_err() {
        return Err(EFAULT);
    }
    Ok(raw)
}

fn read_u32_user(uaddr: u64) -> (res: Result<u32, i32>)
    ensures
        uaddr == 0u64 ==> res == Err::<u32, i32>(EFAULT),
{
    let buf = copy_user_bytes(uaddr, 4)?;
    Ok(decode_u32_le(buf.as_slice(), 0))
}

fn read_u64_user(uaddr: u64) -> (res: Result<u64, i32>)
    ensures
        uaddr == 0u64 ==> res == Err::<u64, i32>(EFAULT),
{
    let buf = copy_user_bytes(uaddr, 8)?;
    Ok(decode_u64_le(buf.as_slice(), 0))
}

fn read_sock_fprog_insns(uargs: u64) -> (res: Result<Vec<SockFilter>, i32>)
    ensures
        uargs == 0u64 ==> res.is_err(),
{
    let fprog = copy_user_bytes(uargs, 16)?;
    let (len, filter_ptr) = decode_sock_fprog(fprog.as_slice());
    let ninsns = validate_filter_len(len)?;
    let raw = copy_user_bytes(filter_ptr, ninsns * 8)?;
    Ok(decode_sock_filters(raw.as_slice(), ninsns))
}

fn handle_get_action_avail(flags: u32, uargs: u64) -> (res: Result<i64, i32>)
    ensures
        flags != 0u32 ==> res == Err::<i64, i32>(EINVAL),
        res.is_ok() ==> res.unwrap() == 0i64,
{
    if flags != 0 {
        return Err(EINVAL);
    }
    let act = read_u32_user(uargs)?;
    if is_known_action(act) {
        Ok(0)
    } else {
        Err(EOPNOTSUPP)
    }
}

fn handle_get_notif_sizes(flags: u32, uargs: u64) -> (res: Result<i64, i32>)
    ensures
        flags != 0u32 ==> res == Err::<i64, i32>(EINVAL),
        (flags == 0u32 && uargs == 0u64) ==> res == Err::<i64, i32>(EFAULT),
        res.is_ok() ==> res.unwrap() == 0i64,
{
    if flags != 0 {
        return Err(EINVAL);
    }
    if uargs == 0 {
        return Err(EFAULT);
    }
    let sizes = get_notif_sizes();
    let bytes = encode_notif_sizes_bytes(&sizes);
    if copy_to_user(uargs, &bytes).is_err() {
        return Err(EFAULT);
    }
    Ok(0)
}

exec static NOTIF_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);
exec static NOTIF_CLASS: LockClass = LockClass::new("seccomp_notif");
exec static ADDFD_CLASS: LockClass = LockClass::new("seccomp_notif_addfd");
exec static EXTRA_CLASS: LockClass = LockClass::new("seccomp_filter_extra");
exec static FILTER_EXTRAS: SpinLock<Vec<(u64, FilterExtra)>> =
    SpinLock::new(&EXTRA_CLASS, Vec::new());

const NOTIF_INIT: u8 = 0;
const NOTIF_SENT: u8 = 1;
const NOTIF_REPLIED: u8 = 2;
const NOTIF_CANCELLED: u8 = 3;

struct PendingNotif {
    notif: SeccompNotif,
    state: AtomicU8Cell,
    resp: SpinLock<SeccompNotifResp>,
    target_pid: u32,
    done_wq: WaitQueue,
    /// knotif->addfd: requests for the tracee to install an fd. Its lock is
    /// notify_lock for the queue and for state changes that go with it.
    addfd: SpinLock<Vec<Shared<KAddfd>>>,
}

/// struct seccomp_kaddfd: an fd the supervisor asks the tracee to install.
struct KAddfd {
    fd: Fd,
    setfd: bool,
    newfd: u32,
    send: bool,
    /// The installed fd, or a negative errno.
    ret: AtomicI64Cell,
    done: AtomicBoolCell,
    done_wq: WaitQueue,
}

struct SeccompNotifInner {
    flags: AtomicU64Cell,
    closed: AtomicBoolCell,
    /// The filter this listener serves. Linux's filter->users: once no task's filter
    /// chain holds it, poll() reports POLLHUP and NOTIF_RECV returns ENOENT.
    filter: WeakShared<Vec<SockFilter>>,
    queue: SpinLock<Vec<Shared<PendingNotif>>>,
    recv_wq: WaitQueue,
}

impl SeccompNotifInner {
    /// seccomp_notify_detach(): the listener's file is released. Every
    /// pending notification is answered ENOSYS, and none is queued after,
    /// as `closed` is set under the queue lock the notify path checks it in.
    fn detach(&self) {
        let items = {
            let mut g = self.queue.lock_irqsave();
            self.closed.store(true);
            mem_replace(&mut *g, Vec::new())
        };
        let mut i: usize = 0;
        while i < items.len()
            invariant
                0 <= i <= items@.len(),
            decreases items@.len() - i,
        {
            let item = &items[i];
            // seccomp_notify_detach() skips a notification already answered:
            // its task takes the answer.
            if item.state.load() != NOTIF_REPLIED {
                let mut q = item.addfd.lock_irqsave();
                item.state.store(NOTIF_CANCELLED);
                let reqs = mem_replace(&mut *q, Vec::new());
                vfs::vops::drop_val(q);
                // requests the tracee will not run end with ESRCH
                let mut ri: usize = 0;
                while ri < reqs.len()
                    invariant
                        0 <= ri <= reqs@.len(),
                    decreases reqs@.len() - ri,
                {
                    reqs[ri].ret.store(-(ESRCH as i64));
                    reqs[ri].done.store(true);
                    reqs[ri].done_wq.wake_all();
                    ri += 1;
                }
            }
            item.done_wq.wake_all();
            i += 1;
        }
        self.recv_wq.wake_all();
        global_poll_hub().notify();
    }

    fn has_init_notif(&self) -> bool {
        let g = self.queue.lock_irqsave();
        let items: &Vec<Shared<PendingNotif>> = &*g;
        let mut i: usize = 0;
        while i < items.len()
            invariant
                0 <= i <= items@.len(),
            decreases items@.len() - i,
        {
            if items[i].state.load() == NOTIF_INIT {
                return true;
            }
            i += 1;
        }
        false
    }

    /// seccomp_notify_poll(): POLLIN while a notification waits to be
    /// received (INIT), POLLOUT while a received one waits for its reply (SENT).
    fn ready_mask(&self) -> (m: u16)
        ensures
            m == 0u16 || m == POLLIN || m == POLLOUT || m == (POLLIN | POLLOUT),
    {
        let g = self.queue.lock_irqsave();
        let items: &Vec<Shared<PendingNotif>> = &*g;
        let mut has_in = false;
        let mut has_out = false;
        let mut i: usize = 0;
        while i < items.len()
            invariant
                0 <= i <= items@.len(),
            decreases items@.len() - i,
        {
            let st = items[i].state.load();
            if st == NOTIF_INIT {
                has_in = true;
            }
            if st == NOTIF_SENT {
                has_out = true;
            }
            i += 1;
        }
        if has_in && has_out {
            POLLIN | POLLOUT
        } else if has_in {
            POLLIN
        } else if has_out {
            POLLOUT
        } else {
            0
        }
    }

    fn claim_init_notif(&self) -> Option<SeccompNotif> {
        let g = self.queue.lock_irqsave();
        let items: &Vec<Shared<PendingNotif>> = &*g;
        let mut i: usize = 0;
        while i < items.len()
            invariant
                0 <= i <= items@.len(),
            decreases items@.len() - i,
        {
            if items[i].state.compare_exchange(NOTIF_INIT, NOTIF_SENT).is_ok() {
                return Some(items[i].notif);
            }
            i += 1;
        }
        None
    }

    fn find_notif(&self, id: u64) -> Option<Shared<PendingNotif>> {
        let g = self.queue.lock_irqsave();
        let items: &Vec<Shared<PendingNotif>> = &*g;
        let mut i: usize = 0;
        while i < items.len()
            invariant
                0 <= i <= items@.len(),
            decreases items@.len() - i,
        {
            if items[i].notif.id == id {
                return Some(items[i].clone());
            }
            i += 1;
        }
        None
    }

    fn has_active_notif(&self, id: u64) -> bool {
        let g = self.queue.lock_irqsave();
        let items: &Vec<Shared<PendingNotif>> = &*g;
        let mut i: usize = 0;
        while i < items.len()
            invariant
                0 <= i <= items@.len(),
            decreases items@.len() - i,
        {
            let n = &items[i];
            if n.notif.id == id {
                let st = n.state.load();
                if st == NOTIF_INIT || st == NOTIF_SENT {
                    return true;
                }
            }
            i += 1;
        }
        false
    }

    fn remove_notif(&self, id: u64) {
        let mut g = self.queue.lock_irqsave();
        let v = &mut *g;
        let mut i: usize = 0;
        while i < v.len()
            invariant
                0 <= i <= v@.len(),
            decreases v@.len() - i,
        {
            if v[i].notif.id == id {
                let _ = v.remove(i);
            } else {
                i += 1;
            }
        }
    }
}

// The listener's file is released when its last fd closes; a task waiting
// for an answer holds the SeccompNotifInner, not this.
#[cfg(not(verus_keep_ghost))]
impl Drop for SeccompNotifListener {
    fn drop(&mut self) {
        self.inner.detach();
    }
}

pub struct SeccompNotifListener {
    inner: Shared<SeccompNotifInner>,
}

impl AnonFile for SeccompNotifListener {
    fn name(&self) -> &'static str { "[seccomp-notif]" }
    fn anon_id(&self) -> u64 { Shared::id(&self.inner) }

    fn poll(&self) -> u16 {
        if self.inner.closed.load() {
            return POLLHUP | POLLERR;
        }
        let m = self.inner.ready_mask();
        if self.inner.filter.strong_count() > 0 { m } else { m | POLLHUP }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn ioctl(&self, cmd: u32, arg: u64) -> Result<i64, i32> {
        let st = &*self.inner;
        match cmd {
            SECCOMP_IOCTL_NOTIF_RECV => {
                if arg == 0 { return Err(EFAULT); }
                // Linux seccomp_notify_recv(): the caller's struct must be
                // zeroed (check_zeroed_user) so it can grow; else EINVAL.
                let mut zbuf = [0u8; 80];
                if copy_from_user(&mut zbuf, arg).is_err() {
                    return Err(EFAULT);
                }
                let mut zi: usize = 0;
                while zi < 80usize
                    invariant
                        zi <= 80usize,
                    decreases 80usize - zi,
                {
                    if zbuf[zi] != 0u8 {
                        return Err(EINVAL);
                    }
                    zi += 1;
                }
                loop {
                    if st.closed.load() {
                        return Err(ENOENT);
                    }
                    if let Some(n) = st.claim_init_notif() {
                        // INIT -> SENT: the listener is now writable (POLLOUT).
                        global_poll_hub().notify();
                        // task_pid_vnr(): the task's pid as the receiver sees
                        // it, 0 from a pid namespace that cannot see it.
                        let mut n = n;
                        n.pid = crate::nsproxy::vpid_for_current(n.pid);
                        let bytes = encode_notif_bytes(&n);
                        if copy_to_user(arg, &bytes).is_err() {
                            return Err(EFAULT);
                        }
                        return Ok(0);
                    }
                    if st.filter.strong_count() == 0 {
                        return Err(ENOENT);
                    }
                    if crate::signal::pending_for_current() {
                        return Err(ERESTARTSYS);
                    }
                    st.recv_wq.wait_until_interruptible(|| {
                        st.closed.load()
                            || crate::signal::pending_for_current()
                            || st.has_init_notif()
                            || st.filter.strong_count() == 0
                    });
                }
            }
            SECCOMP_IOCTL_NOTIF_SEND => {
                if arg == 0 { return Err(EFAULT); }
                let mut buf = [0u8; 24];
                if copy_from_user(&mut buf, arg).is_err() {
                    return Err(EFAULT);
                }
                let resp = decode_notif_resp_bytes(&buf);
                validate_notif_resp(&resp)?;
                let Some(entry) = st.find_notif(resp.id) else {
                    return Err(ENOENT);
                };
                if entry.state.load() == NOTIF_REPLIED {
                    return Err(EINPROGRESS);
                }
                {
                    let mut rg = entry.resp.lock_irqsave();
                    *rg = resp;
                }
                entry.state.store(NOTIF_REPLIED);
                entry.done_wq.wake_all();
                Ok(0)
            }
            SECCOMP_IOCTL_NOTIF_ID_VALID | SECCOMP_IOCTL_NOTIF_ID_VALID_WRONG_DIR => {
                let id = read_u64_user(arg)?;
                if st.has_active_notif(id) { Ok(0) } else { Err(ENOENT) }
            }
            SECCOMP_IOCTL_NOTIF_SET_FLAGS => {
                // seccomp_notify_set_flags(): the flags are the ioctl argument itself.
                validate_notif_set_flags(arg)?;
                st.flags.store(arg);
                Ok(0)
            }
            // Extensible-argument ioctls match with the size and direction masked out
            // (EA_IOCTL()); anything else is EINVAL, as seccomp_notify_ioctl() answers.
            _ => {
                if (cmd & !(IOC_INOUT_BITS | IOC_SIZE_BITS)) == (SECCOMP_IOCTL_NOTIF_ADDFD & !(IOC_INOUT_BITS | IOC_SIZE_BITS)) {
                    self.addfd(((cmd & IOC_SIZE_BITS) >> 16) as usize, arg)
                } else {
                    Err(EINVAL)
                }
            }
        }
    }
}

const IOC_INOUT_BITS: u32 = 0xC000_0000;
const IOC_SIZE_BITS: u32 = 0x3FFF_0000;
/// SECCOMP_NOTIFY_ADDFD_SIZE_VER0, the size of struct seccomp_notif_addfd.
const ADDFD_SIZE_VER0: usize = 24;

impl SeccompNotifListener {
    /// seccomp_notify_addfd() for an ioctl whose size field is `size`.
    #[verifier::exec_allows_no_decreases_clause]
    fn addfd(&self, size: usize, arg: u64) -> (res: Result<i64, i32>)
        ensures
            (size < ADDFD_SIZE_VER0 || size >= 4096) ==> res == Err::<i64, i32>(EINVAL),
    {
        let st = &*self.inner;
        if size < ADDFD_SIZE_VER0 || size >= 4096 {
            return Err(EINVAL);
        }
        // copy_struct_from_user(): bytes past the struct this kernel knows must be zero.
        let raw = copy_user_bytes(arg, size)?;
        let mut buf = [0u8; 24];
        let mut bi: usize = 0;
        while bi < size
            invariant
                0 <= bi <= size,
                size == raw@.len(),
                ADDFD_SIZE_VER0 <= size,
                size < 4096,
            decreases size - bi,
        {
            if bi < 24 {
                buf[bi] = raw[bi];
            } else if raw[bi] != 0u8 {
                return Err(E2BIG);
            }
            bi += 1;
        }
        let addfd = decode_notif_addfd_bytes(&buf);
        validate_notif_addfd(&addfd)?;
        let Some(me) = current_process() else { return Err(ESRCH) };
        let src_file = {
            let ft_arc = me.files.lock_irqsave().clone();
            #[verifier::truncate]
            let srcfd_i32 = addfd.srcfd as i32;
            ft_arc.get_fd(srcfd_i32)?
        };
        let Some(n) = st.find_notif(addfd.id) else {
            return Err(ENOENT);
        };
        let cur_state = n.state.load();
        if cur_state == NOTIF_CANCELLED {
            return Err(ENOENT);
        }
        // No fd injection before the notification is received or after its reply.
        if cur_state != NOTIF_SENT {
            return Err(EINPROGRESS);
        }
        if n.target_pid == 0 {
            return Err(ESRCH);
        }
        let send = (addfd.flags & SECCOMP_ADDFD_FLAG_SEND) != 0;
        let ka = Shared::new(KAddfd {
            fd: Fd {
                file: src_file,
                cloexec: (addfd.newfd_flags & SECCOMP_O_CLOEXEC) != 0,
            },
            setfd: (addfd.flags & SECCOMP_ADDFD_FLAG_SETFD) != 0,
            newfd: addfd.newfd,
            send,
            ret: AtomicI64Cell::new(0),
            done: AtomicBoolCell::new(false),
            done_wq: WaitQueue::new(),
        });
        {
            let mut q = n.addfd.lock_irqsave();
            let st_now = n.state.load();
            if st_now == NOTIF_CANCELLED {
                return Err(ENOENT);
            }
            if st_now != NOTIF_SENT {
                return Err(EINPROGRESS);
            }
            if send {
                // One SEND at a time; with it queued the notification counts as
                // answered (SECCOMP_NOTIFY_REPLIED).
                if (&*q).len() > 0 {
                    return Err(EBUSY);
                }
                n.state.store(NOTIF_REPLIED);
            }
            (&mut *q).push(ka.clone());
        }
        n.done_wq.wake_all();
        // wait_for_completion_interruptible(&kaddfd.completion)
        ka.done_wq.wait_until_interruptible(|| ka.done.load() || crate::signal::pending_for_current());
        if !ka.done.load() {
            // Interrupted. Withdraw the request unless the tracee has taken it,
            // and put a SEND's notification back to SENT so a retry works.
            let withdrawn = {
                let mut q = n.addfd.lock_irqsave();
                let v = &mut *q;
                let mut found = false;
                let mut qi: usize = 0;
                while qi < v.len()
                    invariant
                        0 <= qi <= v@.len(),
                    decreases v@.len() - qi,
                {
                    if Shared::id(&v[qi]) == Shared::id(&ka) {
                        let _ = v.remove(qi);
                        found = true;
                        break;
                    }
                    qi += 1;
                }
                if found && send && n.state.load() == NOTIF_REPLIED {
                    n.state.store(NOTIF_SENT);
                }
                found
            };
            if withdrawn {
                return Err(ERESTARTSYS);
            }
            // The tracee is installing it now.
            let _ = ka.done_wq.wait_until_deadline(|| ka.done.load(), None, false);
        }
        let r = ka.ret.load();
        if r < 0 {
            if r >= -4096 {
                Err((0 - r) as i32)
            } else {
                Err(EINVAL)
            }
        } else {
            Ok(r)
        }
    }
}


struct FilterExtra {
    owner: WeakShared<Vec<SockFilter>>,
    flags: u32,
    listener: WeakShared<SeccompNotifInner>,
}

/// SECCOMP_SET_MODE_STRICT: the calling thread only, under the thread list
/// lock so a sibling's TSYNC sees it or runs before it.
pub fn set_mode_strict() -> Result<i64, i32> {
    let Some(p) = current_process() else { return Err(EINVAL) };
    let Some(me) = current_thread() else { return Err(EINVAL) };
    let ths = p.threads.lock_irqsave();
    let mut sc = Seccomp::new();
    sc.mode = me.seccomp_mode.load();
    sc.set_strict()?;
    me.seccomp_mode.store(sc.mode);
    vfs::vops::drop_val(ths);
    Ok(0)
}

fn eval_seccomp_nr_untainted(insns: &[SockFilter], nr: usize) -> bool {
    let mut hdr8 = [0u8; 8];
    let nr_le = u32_to_le(nr as u32);
    let arch_le = u32_to_le(AUDIT_ARCH_AARCH64);
    hdr8[0] = nr_le[0]; hdr8[1] = nr_le[1]; hdr8[2] = nr_le[2]; hdr8[3] = nr_le[3];
    hdr8[4] = arch_le[0]; hdr8[5] = arch_le[1]; hdr8[6] = arch_le[2]; hdr8[7] = arch_le[3];
    let mut a: u32 = 0;
    let mut a_tainted = false;
    let mut x: u32 = 0;
    let mut x_tainted = false;
    let mut mem = [0u32; 16];
    let mut mem_t = [false; 16];
    let n = insns.len();
    let mut pc: usize = 0;
    let mut steps: usize = 0;
    while pc < n && steps < 256
        invariant
            n == insns@.len(),
            0 <= steps <= 256usize,
        decreases 256usize - steps,
    {
        steps += 1;
        let f = insns[pc];
        let cls = f.code & 0x07;
        let src_x = (f.code & 0x08) != 0;
        let rhs = if src_x { x } else { f.k };
        let rhs_t = if src_x { x_tainted } else { false };
        match cls {
            0x00 => {
                let sz = f.code & 0x18;
                let mode = f.code & 0xe0;
                if mode == 0x00 {
                    a = f.k;
                    a_tainted = false;
                } else if mode == 0x20 || mode == 0x40 {
                    let off_opt: Option<usize> = if mode == 0x20 {
                        Some(f.k as usize)
                    } else if x_tainted {
                        None
                    } else {
                        let sum = (x as u64) + (f.k as u64);
                        Some((sum & 0xffff_ffffu64) as usize)
                    };
                    match off_opt {
                        Some(off) if sz == 0x00 && off <= 4 => {
                            a = (hdr8[off] as u32)
                                | ((hdr8[off + 1] as u32) << 8)
                                | ((hdr8[off + 2] as u32) << 16)
                                | ((hdr8[off + 3] as u32) << 24);
                            a_tainted = false;
                        }
                        Some(off) if sz == 0x08 && off <= 6 => {
                            a = (hdr8[off] as u32) | ((hdr8[off + 1] as u32) << 8);
                            a_tainted = false;
                        }
                        Some(off) if sz == 0x10 && off < 8 => {
                            a = hdr8[off] as u32;
                            a_tainted = false;
                        }
                        _ => {
                            a_tainted = true;
                        }
                    }
                } else if mode == 0x60 {
                    let ki = f.k as usize;
                    if ki >= 16 { return false; }
                    a = mem[ki];
                    a_tainted = mem_t[ki];
                } else if mode == 0x80 {
                    a = 64;
                    a_tainted = false;
                }
            }
            0x01 => {
                let mode = f.code & 0xe0;
                if mode == 0x00 {
                    x = f.k;
                    x_tainted = false;
                } else if mode == 0x60 {
                    let ki = f.k as usize;
                    if ki >= 16 { return false; }
                    x = mem[ki];
                    x_tainted = mem_t[ki];
                } else if mode == 0x80 {
                    x = 64;
                    x_tainted = false;
                } else {
                    x_tainted = true;
                }
            }
            0x02 => {
                let ki = f.k as usize;
                if ki >= 16 { return false; }
                mem[ki] = a;
                mem_t[ki] = a_tainted;
            }
            0x03 => {
                let ki = f.k as usize;
                if ki >= 16 { return false; }
                mem[ki] = x;
                mem_t[ki] = x_tainted;
            }
            0x04 => {
                if a_tainted || rhs_t {
                    a_tainted = true;
                } else {
                    let op = f.code & 0xf0;
                    a = eval_alu(op, a, rhs);
                }
            }
            0x05 => {
                let op = f.code & 0x70;
                if op == 0x00 {
                    let Some(b) = pc.checked_add(1) else { return false; };
                    let Some(tgt) = b.checked_add(f.k as usize) else { return false; };
                    if tgt >= n { return false; }
                    pc = tgt;
                    continue;
                }
                if a_tainted || rhs_t {
                    return false;
                }
                let cond = if op == 0x10 {
                    a == rhs
                } else if op == 0x20 {
                    a > rhs
                } else if op == 0x30 {
                    a >= rhs
                } else if op == 0x40 {
                    (a & rhs) != 0
                } else {
                    false
                };
                let step = if cond { f.jt as usize } else { f.jf as usize };
                let Some(b) = pc.checked_add(1) else { return false; };
                let Some(tgt) = b.checked_add(step) else { return false; };
                if tgt >= n { return false; }
                pc = tgt;
                continue;
            }
            0x06 => {
                let rsrc = f.code & 0x18;
                return if rsrc == 0x10 {
                    !a_tainted && a == SECCOMP_RET_ALLOW
                } else if rsrc == 0x08 {
                    !x_tainted && x == SECCOMP_RET_ALLOW
                } else {
                    f.k == SECCOMP_RET_ALLOW
                };
            }
            0x07 => {
                if (f.code & 0x80) != 0 {
                    a = x;
                    a_tainted = x_tainted;
                } else {
                    x = a;
                    x_tainted = a_tainted;
                }
            }
            _ => return false,
        }
        pc += 1;
    }
    false
}

fn compute_filter_allow_bitmap(insns: &[SockFilter]) -> [u64; 8] {
    let mut bm = [0u64; 8];
    let mut nr: usize = 0;
    while nr < 512usize
        invariant 0 <= nr <= 512usize,
        decreases 512usize - nr,
    {
        if eval_seccomp_nr_untainted(insns, nr) {
            let wi = nr >> 6usize;
            let bi = nr & 63usize;
            if wi < 8usize && bi < 64usize {
                bm[wi] = bm[wi] | (1u64 << bi);
            }
        }
        nr += 1;
    }
    bm
}

/// seccomp_can_sync_threads(): the first thread in `ths` other than `me_tid`,
/// and not exiting, that has filters (or strict mode) not an ancestor of
/// `chain`, as its tid. An ancestor chain is a prefix of `chain`: the same
/// filters, in order.
fn tsync_blocker(ths: &Vec<Arc<crate::process::Thread>>, me_tid: u32, chain: &Vec<Shared<Vec<SockFilter>>>) -> (r: Option<u32>)
    ensures
        r.is_some() ==> r.unwrap() != me_tid,
{
    let mut i: usize = 0;
    while i < ths.len()
        invariant
            0 <= i <= ths@.len(),
        decreases ths@.len() - i,
    {
        let t: &crate::process::Thread = &*ths[i];
        if t.tid != me_tid && !t.exiting.load() {
            let mode = t.seccomp_mode.load();
            if mode != 0 {
                if mode != 2 {
                    return Some(t.tid);
                }
                let tc = t.seccomp_filters.lock_irqsave().clone();
                let tv: &Vec<Shared<Vec<SockFilter>>> = &*tc;
                if tv.len() > chain.len() {
                    return Some(t.tid);
                }
                let mut k: usize = 0;
                while k < tv.len()
                    invariant
                        0 <= k <= tv@.len(),
                        tv@.len() <= chain@.len(),
                        t.tid != me_tid,
                    decreases tv@.len() - k,
                {
                    if Shared::id(&tv[k]) != Shared::id(&chain[k]) {
                        return Some(t.tid);
                    }
                    k += 1;
                }
            }
        }
        i += 1;
    }
    None
}

/// The syscalls (by number, below 512) a filter chain allows outright.
pub type SeccompAllowBitmap = [u64; 8];

/// seccomp_attach_filter() on `t`: its chain with `f` appended, within the
/// instruction budget, its allow bitmap narrowed by `filter_bm`, then the
/// mode. Returns the new chain.
fn attach_to_thread(
    t: &crate::process::Thread,
    f: Shared<Vec<SockFilter>>,
    filter_bm: &SeccompAllowBitmap,
    new_mode: u32,
) -> (r: Result<Arc<Vec<Shared<Vec<SockFilter>>>>, i32>)
    ensures
        match r { Err(e) => e == ENOMEM, Ok(_) => true },
{
    let mut g = t.seccomp_filters.lock_irqsave();
    let old: &Vec<Shared<Vec<SockFilter>>> = &**g;
    let mut total_insns: usize = 0;
    let mut ti: usize = 0;
    while ti < old.len()
        invariant
            0 <= ti <= old@.len(),
        decreases old@.len() - ti,
    {
        let of: &Vec<SockFilter> = &*old[ti];
        total_insns = total_insns.saturating_add(of.len().saturating_add(SECCOMP_FILTER_PENALTY));
        ti += 1;
    }
    let f_insns: &Vec<SockFilter> = &*f;
    let _ = check_filter_chain_budget(total_insns, f_insns.len())?;
    let mut next: Vec<Shared<Vec<SockFilter>>> = Vec::with_capacity(old.len().saturating_add(1));
    let mut oi: usize = 0;
    while oi < old.len()
        invariant 0 <= oi <= old@.len(),
        decreases old@.len() - oi,
    {
        next.push(old[oi].clone());
        oi += 1;
    }
    next.push(f);
    let chain = alloc::sync::Arc::new(next);
    *g = chain.clone();
    if new_mode == 2 {
        let had_bm = t.seccomp_bitmap_ready.load();
        let mut bi: usize = 0;
        while bi < 8usize
            invariant 0 <= bi <= 8usize,
            decreases 8usize - bi,
        {
            let v = if had_bm {
                t.seccomp_allow_bitmap[bi].load() & filter_bm[bi]
            } else {
                filter_bm[bi]
            };
            t.seccomp_allow_bitmap[bi].store(v);
            bi += 1;
        }
        if !had_bm {
            t.seccomp_bitmap_ready.store(true);
        }
    }
    t.seccomp_mode.store(new_mode);
    Ok(chain)
}

pub fn set_mode_filter(flags: u32, uargs: u64) -> Result<i64, i32> {
    validate_filter_flags(flags)?;
    let insns = read_sock_fprog_insns(uargs)?;
    let Some(p) = current_process() else { return Err(EINVAL) };
    let Some(me) = current_thread() else { return Err(EINVAL) };
    let no_new_privs = {
        let pg = p.prctl.lock_irqsave();
        match pg.get(&38) {
            Some(&v) => v != 0,
            None => false,
        }
    };
    let uns = p.ns.lock_irqsave().user.clone();
    let has_cap_sys_admin = crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SYS_ADMIN);
    let mut sc = Seccomp::new();
    sc.mode = me.seccomp_mode.load();
    sc.apply_filter(flags, insns, no_new_privs, has_cap_sys_admin)?;
    let new_mode = sc.mode;
    let Some(verified_insns) = sc.filters.pop() else {
        return Err(EINVAL);
    };
    let tsync = (flags & SECCOMP_FILTER_FLAG_TSYNC) != 0;
    if tsync {
        // seccomp_can_sync_threads(), before anything is made.
        let ths = p.threads.lock_irqsave();
        let cur = me.seccomp_filters.lock_irqsave().clone();
        if let Some(tid) = tsync_blocker(&*ths, me.tid, &*cur) {
            return if (flags & SECCOMP_FILTER_FLAG_TSYNC_ESRCH) != 0 {
                Err(ESRCH)
            } else {
                Ok(crate::nsproxy::vpid_for_current(tid) as i64)
            };
        }
    }
    let mut existing_keys: Vec<u64> = Vec::new();
    {
        let g = me.seccomp_filters.lock_irqsave();
        let existing: &Vec<Shared<Vec<SockFilter>>> = &**g;
        let mut total_insns: usize = 0;
        let mut ei: usize = 0;
        while ei < existing.len()
            invariant
                0 <= ei <= existing@.len(),
            decreases existing@.len() - ei,
        {
            let f: &Vec<SockFilter> = &*existing[ei];
            total_insns = total_insns.saturating_add(f.len().saturating_add(SECCOMP_FILTER_PENALTY));
            if (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0 {
                existing_keys.push(Shared::id(&existing[ei]));
            }
            ei += 1;
        }
        let _ = check_filter_chain_budget(total_insns, verified_insns.len())?;
    }
    if (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0 && !existing_keys.is_empty() {
        let extras_g = FILTER_EXTRAS.lock_irqsave();
        let extras = &*extras_g;
        let mut ei: usize = 0;
        while ei < extras.len()
            invariant
                0 <= ei <= extras@.len(),
            decreases extras@.len() - ei,
        {
            let k = extras[ei].0;
            if (extras[ei].1.flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0
                && extras[ei].1.owner.strong_count() > 0
                && extras[ei].1.listener.strong_count() > 0
            {
                let mut ki: usize = 0;
                while ki < existing_keys.len()
                    invariant
                        0 <= ki <= existing_keys@.len(),
                    decreases existing_keys@.len() - ki,
                {
                    if existing_keys[ki] == k {
                        return Err(EBUSY);
                    }
                    ki += 1;
                }
            }
            ei += 1;
        }
    }
    let shared_filter = Shared::new(verified_insns);
    let filter_bm = compute_filter_allow_bitmap(&*shared_filter);
    let key = Shared::id(&shared_filter);
    let weak_listener = if (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0 {
        let inner = Shared::new(SeccompNotifInner {
            flags: AtomicU64Cell::new(0),
            closed: AtomicBoolCell::new(false),
            filter: Shared::downgrade(&shared_filter),
            queue: SpinLock::new(&NOTIF_CLASS, Vec::new()),
            recv_wq: WaitQueue::new(),
        });
        let w = Shared::downgrade(&inner);
        let fd = install_anon(AnonHandle::SeccompNotif(Arc::new(SeccompNotifListener { inner })), crate::process::O_CLOEXEC)?;
        (fd, w)
    } else {
        (0, WeakShared::new())
    };
    let ret_fd = weak_listener.0;
    {
        let mut extras_g = FILTER_EXTRAS.lock_irqsave();
        let extras = &mut *extras_g;
        let mut i: usize = 0;
        while i < extras.len()
            invariant
                0 <= i <= extras@.len(),
            decreases extras@.len() - i,
        {
            if extras[i].1.owner.strong_count() == 0 || extras[i].0 == key {
                let _ = extras.remove(i);
            } else {
                i += 1;
            }
        }
        extras.push((
            key,
            FilterExtra {
                owner: Shared::downgrade(&shared_filter),
                flags,
                listener: weak_listener.1,
            },
        ));
    }
    if tsync {
        // seccomp_attach_filter() and seccomp_sync_threads() under the thread
        // list lock: check again (a sibling may have changed since), attach,
        // then every other thread takes the new chain, bitmap and mode. A
        // thread that is exiting is skipped, as seccomp_sync_threads() does.
        let ths = p.threads.lock_irqsave();
        let cur = me.seccomp_filters.lock_irqsave().clone();
        if let Some(tid) = tsync_blocker(&*ths, me.tid, &*cur) {
            vfs::vops::drop_val(ths);
            if (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0 {
                if let Some(ft) = crate::sched::current_files_fast() {
                    if let Ok(lf) = ft.close(ret_fd as i32) {
                        vfs::vops::drop_val(lf);
                    }
                }
            }
            return if (flags & SECCOMP_FILTER_FLAG_TSYNC_ESRCH) != 0 {
                Err(ESRCH)
            } else {
                Ok(crate::nsproxy::vpid_for_current(tid) as i64)
            };
        }
        let chain = attach_to_thread(&*me, shared_filter, &filter_bm, new_mode)?;
        let my_ready = me.seccomp_bitmap_ready.load();
        let tl: &Vec<Arc<crate::process::Thread>> = &*ths;
        let mut ti: usize = 0;
        while ti < tl.len()
            invariant
                0 <= ti <= tl@.len(),
            decreases tl@.len() - ti,
        {
            let t: &crate::process::Thread = &*tl[ti];
            if t.tid != me.tid && !t.exiting.load() {
                *t.seccomp_filters.lock_irqsave() = chain.clone();
                let mut bi: usize = 0;
                while bi < 8usize
                    invariant 0 <= bi <= 8usize,
                    decreases 8usize - bi,
                {
                    t.seccomp_allow_bitmap[bi].store(me.seccomp_allow_bitmap[bi].load());
                    bi += 1;
                }
                t.seccomp_bitmap_ready.store(my_ready);
                t.seccomp_mode.store(new_mode);
            }
            ti += 1;
        }
    } else {
        // under the thread list lock too, so a sibling's TSYNC cannot replace
        // this chain between its check and its sync
        let ths = p.threads.lock_irqsave();
        let _ = attach_to_thread(&*me, shared_filter, &filter_bm, new_mode)?;
        vfs::vops::drop_val(ths);
    }
    if tsync && !no_new_privs {
        let mut pg = p.prctl.lock_irqsave();
        (&mut *pg).insert(38, 1);
    }
    Ok(ret_fd)
}

pub fn sys_seccomp(op: u32, flags: u32, uargs: u64) -> Result<i64, i32> {
    match op {
        SECCOMP_SET_MODE_STRICT => {
            if flags != 0 || uargs != 0 {
                return Err(EINVAL);
            }
            set_mode_strict()
        }
        SECCOMP_SET_MODE_FILTER => set_mode_filter(flags, uargs),
        SECCOMP_GET_ACTION_AVAIL => handle_get_action_avail(flags, uargs),
        SECCOMP_GET_NOTIF_SIZES => handle_get_notif_sizes(flags, uargs),
        _ => Err(EINVAL),
    }
}

/// Evaluate seccomp policy before dispatching `nr`. Returns `true` to run the syscall,
/// `false` if seccomp already set `x0` / queued a trap signal; never returns on KILL.
/// seccomp_filter_release(): a thread that exits no longer uses its filters.
/// Listeners whose filter no thread uses any more are woken, so poll()
/// reports POLLHUP and a blocked NOTIF_RECV returns ENOENT
/// (__seccomp_filter_orphan()).
pub fn release_filters(t: &crate::process::Thread) {
    if t.seccomp_mode.load() != 2 {
        return;
    }
    let old = {
        let mut g = t.seccomp_filters.lock_irqsave();
        let o = (*g).clone();
        *g = alloc::sync::Arc::new(Vec::new());
        o
    };
    vfs::vops::drop_val(old);
    let mut orphaned: Vec<Shared<SeccompNotifInner>> = Vec::new();
    {
        let g = FILTER_EXTRAS.lock_irqsave();
        let extras: &Vec<(u64, FilterExtra)> = &*g;
        let mut i: usize = 0;
        while i < extras.len()
            invariant
                0 <= i <= extras@.len(),
            decreases extras@.len() - i,
        {
            if extras[i].1.owner.strong_count() == 0 {
                if let Some(l) = extras[i].1.listener.upgrade() {
                    orphaned.push(l);
                }
            }
            i += 1;
        }
    }
    let mut j: usize = 0;
    while j < orphaned.len()
        invariant
            0 <= j <= orphaned@.len(),
        decreases orphaned@.len() - j,
    {
        orphaned[j].recv_wq.wake_all();
        j += 1;
    }
    if orphaned.len() > 0 {
        global_poll_hub().notify();
    }
}

/// get_nth_filter() + seccomp_get_metadata(): the flags of `t`'s filter number `off`,
/// counting from the first one installed. Only SECCOMP_FILTER_FLAG_LOG is reported.
pub fn filter_log_flag_nth(t: &crate::process::Thread, off: u64) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> (res.unwrap() == 0u32 || res.unwrap() == SECCOMP_FILTER_FLAG_LOG),
        res.is_err() ==> (res.unwrap_err() == EINVAL || res.unwrap_err() == ENOENT),
{
    if t.seccomp_mode.load() != 2 {
        return Err(EINVAL);
    }
    let chain = t.seccomp_filters.lock_irqsave().clone();
    let v: &Vec<Shared<Vec<SockFilter>>> = &*chain;
    if off >= v.len() as u64 {
        return Err(ENOENT);
    }
    let key = Shared::id(&v[off as usize]);
    let g = FILTER_EXTRAS.lock_irqsave();
    let extras: &Vec<(u64, FilterExtra)> = &*g;
    let mut i: usize = 0;
    while i < extras.len()
        invariant
            0 <= i <= extras@.len(),
        decreases extras@.len() - i,
    {
        if extras[i].0 == key {
            return Ok(if (extras[i].1.flags & SECCOMP_FILTER_FLAG_LOG) != 0 { SECCOMP_FILTER_FLAG_LOG } else { 0u32 });
        }
        i += 1;
    }
    Ok(0u32)
}

/// `recheck_after_trace`: the second pass __seccomp_filter() makes after a
/// SECCOMP_RET_TRACE stop, on the syscall the tracer left; RET_TRACE then allows.
#[verifier::exec_allows_no_decreases_clause]
pub fn check_syscall(regs: &mut uapi::PtRegs, nr: usize, recheck_after_trace: bool) -> bool {
    let (mode, filters_opt) = crate::sched::current_seccomp_snapshot();
    if mode == 0 {
        return true;
    }
    if mode == 1 {
        if Seccomp::eval_strict_syscall(nr) {
            return true;
        }
        vfs::vops::drop_val(filters_opt);
        crate::process::exit_thread(crate::signal::SIGKILL as i32, true);
    }
    let Some(filters_arc) = filters_opt else { return true };
    let filters: &Vec<Shared<Vec<SockFilter>>> = &*filters_arc;
    let flen = filters.len();
    if flen == 0 {
        return true;
    }
    #[verifier::truncate]
    let nr_i32 = nr as i32;
    #[verifier::truncate]
    let nr_u32 = nr as u32;
    let sigkill = crate::signal::SIGKILL;
    let kill_mask: u64 = if sigkill >= 1 && sigkill <= 64 {
        1u64 << (sigkill - 1)
    } else {
        0u64
    };
    let data = encode_seccomp_data(
        nr_i32,
        AUDIT_ARCH_AARCH64,
        regs.user_regs.pc,
        [
            regs.user_regs.regs[0],
            regs.user_regs.regs[1],
            regs.user_regs.regs[2],
            regs.user_regs.regs[3],
            regs.user_regs.regs[4],
            regs.user_regs.regs[5],
        ],
    );
    let (best, best_key): (u32, u64) = if flen == 1 {
        let f = &filters[0];
        let r = eval_filter(&**f, &data);
        if r == SECCOMP_RET_ALLOW {
            return true;
        }
        (r, Shared::id(f))
    } else if flen <= 16 {
        let mut actions_arr = [SECCOMP_RET_ALLOW; 16];
        let mut keys_arr = [0u64; 16];
        let mut fi = flen;
        let mut out_i: usize = 0;
        while fi > 0
            invariant
                fi <= flen,
                flen <= 16,
                flen == filters@.len(),
                out_i + fi == flen,
            decreases fi,
        {
            fi -= 1;
            let f = &filters[fi];
            actions_arr[out_i] = eval_filter(&**f, &data);
            keys_arr[out_i] = Shared::id(f);
            out_i += 1;
        }
        let (b, bi) = Seccomp::select_action(&actions_arr[..flen]);
        if b == SECCOMP_RET_ALLOW {
            return true;
        }
        let bk = if bi < flen { keys_arr[bi] } else { 0u64 };
        (b, bk)
    } else {
        let mut filter_keys: Vec<u64> = Vec::with_capacity(flen);
        let mut actions: Vec<u32> = Vec::with_capacity(flen);
        let mut fi = flen;
        while fi > 0
            invariant
                fi <= filters@.len(),
            decreases fi,
        {
            fi -= 1;
            let f = &filters[fi];
            let r = eval_filter(&**f, &data);
            actions.push(r);
            filter_keys.push(Shared::id(f));
        }
        let (b, bi) = Seccomp::select_action(actions.as_slice());
        if b == SECCOMP_RET_ALLOW {
            return true;
        }
        let bk = if bi < filter_keys.len() { filter_keys[bi] } else { 0u64 };
        (b, bk)
    };
    let mut has_extra = false;
    let mut fflags = 0u32;
    let mut extra_listener: Option<Shared<SeccompNotifInner>> = None;
    if best_key != 0 {
        let g = FILTER_EXTRAS.lock_irqsave();
        let extras: &Vec<(u64, FilterExtra)> = &*g;
        let mut i: usize = 0;
        while i < extras.len()
            invariant
                0 <= i <= extras@.len(),
            decreases extras@.len() - i,
        {
            if extras[i].0 == best_key {
                has_extra = true;
                fflags = extras[i].1.flags;
                extra_listener = extras[i].1.listener.upgrade();
                break;
            }
            i += 1;
        }
    }
    let _ = has_extra;
    let act = best & SECCOMP_RET_ACTION_FULL;
    if (fflags & SECCOMP_FILTER_FLAG_LOG) != 0 && act != SECCOMP_RET_ALLOW {
        crate::perm::audit_log(crate::perm::AUDIT_SECCOMP, nr_u32, 0, best as u64, regs.user_regs.pc);
    }
    match act {
        SECCOMP_RET_ALLOW => true,
        SECCOMP_RET_LOG => {
            crate::perm::audit_log(crate::perm::AUDIT_SECCOMP, nr_u32, 0, best as u64, regs.user_regs.pc);
            true
        }
        SECCOMP_RET_ERRNO => {
            let err = seccomp_errno_from_ret(best);
            regs.user_regs.regs[0] = (-(err as i64)) as u64;
            false
        }
        SECCOMP_RET_TRAP => {
            let mut si = crate::signal::info(crate::signal::SIGSYS, 1); // SYS_SECCOMP = 1
            slice_copy(&mut si[4..8], &u32_to_le(best & SECCOMP_RET_DATA)); // si_errno
            slice_copy(&mut si[16..24], &u64_to_le(regs.user_regs.pc));
            slice_copy(&mut si[24..28], &i32_to_le(nr_i32));
            slice_copy(&mut si[28..32], &u32_to_le(AUDIT_ARCH_AARCH64));
            let _ = crate::signal::force_info(crate::signal::SIGSYS, si);
            regs.user_regs.regs[0] = regs.orig_x0; // syscall_rollback()
            false
        }
        SECCOMP_RET_USER_NOTIF => {
            let Some(p) = current_process() else {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            };
            let Some(listener) = extra_listener else {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            };
            if listener.closed.load() {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            }
            let Some(cur_th) = crate::process::current_thread() else {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            };
            let id = NOTIF_SEQ.fetch_add(1);
            let sdata = SeccompData {
                nr: nr_i32,
                arch: AUDIT_ARCH_AARCH64,
                instruction_pointer: regs.user_regs.pc,
                args: [
                    regs.user_regs.regs[0],
                    regs.user_regs.regs[1],
                    regs.user_regs.regs[2],
                    regs.user_regs.regs[3],
                    regs.user_regs.regs[4],
                    regs.user_regs.regs[5],
                ],
            };
            // seccomp_notify_recv() reports the calling task (thread), not
            // its thread group.
            let entry = Shared::new(PendingNotif {
                notif: SeccompNotif { id, pid: cur_th.tid, flags: 0, data: sdata },
                state: AtomicU8Cell::new(NOTIF_INIT),
                resp: SpinLock::new(&NOTIF_CLASS, SeccompNotifResp { id, val: 0, error: 0, flags: 0 }),
                target_pid: p.pid,
                done_wq: WaitQueue::new(),
                addfd: SpinLock::new(&ADDFD_CLASS, Vec::new()),
            });
            let queued = {
                let mut g = listener.queue.lock_irqsave();
                // detach() sets `closed` under this lock: a listener closed
                // since the check above takes no new notification.
                if listener.closed.load() {
                    false
                } else {
                    (&mut *g).push(entry.clone());
                    true
                }
            };
            if !queued {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            }
            listener.recv_wq.wake_all();
            global_poll_hub().notify();

            let killable = (fflags & SECCOMP_FILTER_FLAG_WAIT_KILLABLE_RECV) != 0;
            let mut interrupted = false;
            loop {
                // seccomp_handle_addfd(): take the next request, or read the
                // state with none queued (both under notify_lock).
                let (next_addfd, st) = {
                    let mut q = entry.addfd.lock_irqsave();
                    let v = &mut *q;
                    if v.len() > 0 {
                        (Some(v.remove(0)), NOTIF_SENT)
                    } else {
                        (None, entry.state.load())
                    }
                };
                if let Some(ka) = next_addfd {
                    let files = p.files.lock_irqsave().clone();
                    let res: Result<i32, i32> = if ka.setfd {
                        // replace_fd(): an fd at or past RLIMIT_NOFILE is EBADF.
                        if (ka.newfd as u64) >= p.rlimit_nofile.load_relaxed() {
                            Err(EBADF)
                        } else {
                            match files.set(ka.newfd as usize, ka.fd.clone()) {
                                Ok(prev) => {
                                    vfs::vops::drop_val(prev);
                                    #[verifier::truncate]
                                    let nfd = ka.newfd as i32;
                                    Ok(nfd)
                                }
                                Err(e) => Err(e),
                            }
                        }
                    } else {
                        files.alloc_for_proc(&p, 0, ka.fd.clone())
                    };
                    let ret: i64 = match res {
                        Ok(fd) => fd as i64,
                        Err(e) => -(e as i64),
                    };
                    if ka.send {
                        let q = entry.addfd.lock_irqsave();
                        if ret < 0 {
                            // the supervisor may answer again
                            entry.state.store(NOTIF_SENT);
                        } else {
                            let mut rg = entry.resp.lock_irqsave();
                            *rg = SeccompNotifResp { id: entry.notif.id, val: ret, error: 0, flags: 0 };
                        }
                        vfs::vops::drop_val(q);
                    }
                    ka.ret.store(ret);
                    ka.done.store(true);
                    ka.done_wq.wake_all();
                    continue;
                }
                if st == NOTIF_REPLIED || st == NOTIF_CANCELLED {
                    break;
                }
                // should_sleep_killable(): WAIT_KILLABLE_RECV applies once the supervisor
                // has received the notification; before that any signal interrupts.
                let killable_now = killable && st == NOTIF_SENT;
                let mut killed = (p.pending.load() & kill_mask) != 0
                    || crate::signal::fatal_pending_for_current();
                if !killed && killable_now && cur_th.ptracer_pid.load() == 0 {
                    let dl = crate::signal::deliverable_bits(cur_th.pending.load(), p.pending.load(), cur_th.sigmask.load());
                    if dl != 0 {
                        let h = p.sighand.lock_irqsave().clone();
                        let acts_g = h.lock_irqsave();
                        killed = crate::signal::default_fatal_in(dl, &*acts_g);
                    }
                }
                if killed || (!killable_now && crate::signal::pending_for_current()) {
                    // A reply or a request that raced in wins. Cancelling ends
                    // any request queued since (none can be: they need SENT).
                    let q = entry.addfd.lock_irqsave();
                    let cancelled = (&*q).len() == 0 && entry.state.compare_exchange(st, NOTIF_CANCELLED).is_ok();
                    vfs::vops::drop_val(q);
                    if cancelled {
                        interrupted = true;
                        break;
                    }
                    continue;
                }
                if killable_now {
                    // TASK_KILLABLE: wake for the reply, a fatal signal, or a signal not
                    // yet looked at (the loop top decides whether it kills).
                    let th_ref = &cur_th;
                    let seen = crate::signal::deliverable_bits(th_ref.pending.load(), p.pending.load(), th_ref.sigmask.load());
                    th_ref.killable_wait.store(true);
                    let _ = entry.done_wq.wait_until_deadline(|| {
                        entry.state.load() != NOTIF_SENT
                            || {
                                let aq = entry.addfd.lock_irqsave();
                                let queued = (&*aq).len() > 0;
                                vfs::vops::drop_val(aq);
                                queued
                            }
                            || (p.pending.load() & kill_mask) != 0
                            || crate::signal::fatal_pending_for_current()
                            || (crate::signal::deliverable_bits(th_ref.pending.load(), p.pending.load(), th_ref.sigmask.load()) & !seen) != 0
                    }, None, false);
                    th_ref.killable_wait.store(false);
                } else {
                    entry.done_wq.wait_until_interruptible(|| {
                        let s = entry.state.load();
                        s == NOTIF_REPLIED || s == NOTIF_CANCELLED
                            || {
                                let aq = entry.addfd.lock_irqsave();
                                let queued = (&*aq).len() > 0;
                                vfs::vops::drop_val(aq);
                                queued
                            }
                            || (p.pending.load() & kill_mask) != 0
                            || crate::signal::pending_for_current()
                    });
                }
            }
            listener.remove_notif(id);
            if entry.state.load() != NOTIF_REPLIED {
                // Interrupted: -ERESTARTSYS, as wait_for_completion_interruptible() gives
                // Linux, so an SA_RESTART handler restarts the syscall and it posts a new
                // notification. Cancelled by the listener closing: -ENOSYS, the reply
                // seccomp_notify_detach() gives every pending notification.
                let err = if interrupted { ERESTARTSYS } else { ENOSYS };
                regs.user_regs.regs[0] = (-(err as i64)) as u64;
                return false;
            }
            let resp = *entry.resp.lock_irqsave();
            if (resp.flags & SECCOMP_USER_NOTIF_FLAG_CONTINUE) != 0 {
                return true;
            }
            regs.user_regs.regs[0] = if resp.error != 0 {
                (resp.error as i64) as u64
            } else {
                resp.val as u64
            };
            // A listener may reply with an ERESTART* error. With no signal pending, Linux
            // returns it to user space unchanged: exit_to_user_mode_loop() handles restarts
            // only for a pending signal. exit_to_user_mode() here restarts every ERESTART*
            // result, so forget the syscall as arm64 do_signal()'s forget_syscall() does.
            if resp.error != 0 && crate::signal::is_restart_errno(resp.error as i64)
                && !crate::signal::pending_for_current()
            {
                regs.syscallno = -1;
            }
            false
        }
        SECCOMP_RET_TRACE => {
            if recheck_after_trace {
                return true;
            }
            let Some(p) = current_process() else {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            };
            let traced = match current_thread() {
                Some(th) => th.ptracer_pid.load() != 0,
                None => false,
            };
            if !traced {
                regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                return false;
            }
            let msg = seccomp_trace_msg_from_ret(best);
            crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_SECCOMP, msg, Some(regs));
            // __seccomp_filter(): a fatal signal, or the tracer setting the syscall to -1
            // with NT_ARM_SYSTEM_CALL, skips it (x0 is the result the tracer left).
            if (p.pending.load() & kill_mask) != 0
                || crate::signal::fatal_pending_for_current()
                || regs.syscallno < 0
            {
                regs.syscallno = -1;
                return false;
            }
            // Recheck the syscall, which the tracer may have changed.
            let new_nr = regs.syscallno as usize;
            vfs::vops::drop_val(filters_arc);
            check_syscall(regs, new_nr, true)
        }
        SECCOMP_RET_KILL_THREAD => {
            vfs::vops::drop_val(filters_arc);
            crate::process::exit_thread(crate::signal::SIGSYS as i32, false);
        }
        _ => {
            // SECCOMP_RET_KILL_PROCESS and, as in Linux __seccomp_filter()'s
            // default case, any action value this kernel does not know.
            vfs::vops::drop_val(filters_arc);
            crate::process::exit_thread(crate::signal::SIGSYS as i32, true);
        }
    }
}

} // verus!
