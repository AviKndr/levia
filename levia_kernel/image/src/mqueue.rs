// SPDX-License-Identifier: Apache-2.0 OR MIT
//! POSIX message queues (`ipc/mqueue.c`): mq_open, mq_unlink, mq_timedsend,
//! mq_timedreceive, mq_notify, mq_getsetattr.
extern crate alloc;
use crate::anon::{AnonFile, AnonHandle, POLLIN, POLLOUT};
use crate::net::netlink::Netlink;
use crate::perm::{self, CAP_FOWNER, CAP_SYS_RESOURCE};
use crate::process::{self, Fd, File, Kind, O_ACCMODE, O_CLOEXEC, O_CREAT, O_EXCL, O_NONBLOCK};
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::AtomicU32Cell;
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;

pub use image_proc::mqueue::*;

verus! {

pub exec static QUEUES_MAX: AtomicU32Cell = AtomicU32Cell::new(256);
pub exec static MSG_MAX: AtomicU32Cell = AtomicU32Cell::new(10);
pub exec static MSGSIZE_MAX: AtomicU32Cell = AtomicU32Cell::new(8192);
pub exec static MSG_DEFAULT: AtomicU32Cell = AtomicU32Cell::new(10);
pub exec static MSGSIZE_DEFAULT: AtomicU32Cell = AtomicU32Cell::new(8192);




enum NotifyKind {
    None,
    Signal { signo: u32, sival: u64 },
    Thread { sock: Shared<Netlink>, cookie: [u8; NOTIFY_COOKIE_LEN] },
}

struct NotifyReg {
    owner_pid: u32,
    kind: NotifyKind,
}

struct MqueueInner {
    maxmsg: usize,
    msgsize: usize,
    msgs: BTreeMap<u32, VecDeque<Vec<u8>>>,
    curmsgs: usize,
    mode: u32,
    uid: u32,
    gid: u32,
    notify: Option<NotifyReg>,
    waiters_recv: usize,
}

pub struct Mqueue {
    st: SpinLock<MqueueInner>,
    send_wq: WaitQueue,
    recv_wq: WaitQueue,
    poll_wq: WaitQueue,
}

pub struct MqueueFd {
    pub id: u64,
    pub mq: Arc<Mqueue>,
    pub owner_pid: u32,
}

exec static MQ_TBL_CLASS: LockClass = LockClass::new("mqueue_tbl");
exec static MQ_ST_CLASS: LockClass = LockClass::new("mqueue_state");
exec static MQ_SEND_WQ_CLASS: LockClass = LockClass::new("mqueue_send_wq");
exec static MQ_RECV_WQ_CLASS: LockClass = LockClass::new("mqueue_recv_wq");
exec static MQ_POLL_WQ_CLASS: LockClass = LockClass::new("mqueue_poll_wq");

exec static MQUEUES: SpinLock<Vec<((u32, String), Arc<Mqueue>)>> =
    SpinLock::new(&MQ_TBL_CLASS, Vec::new());

impl MqueueFd {
    fn drop_inner(&mut self) {
        let cur_pid = match process::current_process() {
            Some(p) => p.pid,
            None => self.owner_pid,
        };
        let removed = {
            let mut st = self.mq.st.lock_irqsave();
            let owned = match st.notify {
                Some(ref r) => r.owner_pid == self.owner_pid || r.owner_pid == cur_pid,
                None => false,
            };
            if owned {
                st.notify.take()
            } else {
                None
            }
        };
        if let Some(NotifyReg { kind: NotifyKind::Thread { sock, mut cookie }, .. }) = removed {
            cookie[NOTIFY_COOKIE_LEN - 1] = NOTIFY_REMOVED;
            sock.deliver_raw(vfs::vops::vec_from_slice(&cookie));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for MqueueFd {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl AnonFile for MqueueFd {
    fn name(&self) -> &'static str { "[mqueue]" }
    fn anon_id(&self) -> u64 { self.id }
    fn poll(&self) -> u16 {
        let st = self.mq.st.lock_irqsave();
        let mut ev = 0u16;
        if st.curmsgs > 0 { ev |= POLLIN; }
        if st.curmsgs < st.maxmsg { ev |= POLLOUT; }
        ev
    }
}

fn read_mq_name(u_name: u64) -> Result<String, i32> {
    let s = crate::syscall::read_cstr_pub(u_name)?;
    validate_mq_name_bytes(s.as_str().as_bytes())?;
    Ok(s)
}

fn mq_perm_ok(mq_uid: u32, mq_gid: u32, mq_mode: u32, want_bits: u32) -> bool {
    let c = perm::current();
    mq_perm_allowed(&c, mq_uid, mq_gid, mq_mode, want_bits)
}

fn parse_abs_timeout(u_ts: u64) -> (res: Result<Option<u64>, i32>)
    ensures
        u_ts == 0u64 ==> res == Ok::<Option<u64>, i32>(None),
{
    if u_ts == 0 { return Ok(None); }
    let raw: [i64; 2] = match read_val(u_ts) {
        Ok(v) => v,
        Err(()) => return Err(EFAULT),
    };
    Ok(Some(validate_mq_abs_timeout(raw[0], raw[1])?))
}

fn mqueue_of(fd: i32) -> Result<(Shared<File>, Arc<Mqueue>), i32> {
    let f = crate::syscall::file(fd)?;
    let mq = match &f.kind {
        Kind::Anon(a) => match a.as_mqueue() {
            Some(m) => m.mq.clone(),
            None => return Err(EBADF),
        },
        _ => return Err(EBADF),
    };
    Ok((f, mq))
}

fn fire_notify(reg: NotifyReg, sender_pid: u32, sender_uid: u32) {
    match reg.kind {
        NotifyKind::None => {}
        NotifyKind::Signal { signo, sival } => {
            if signo == 0 { return; }
            if let Some(target) = process::find_process(reg.owner_pid) {
                let vpid = target.ns.lock_irqsave().pid.vpid_of(sender_pid);
                let uid = target.ns.lock_irqsave().user.from_host(sender_uid, false);
                let mut si = crate::signal::info(signo, SI_MESGQ);
                vfs::vops::slice_copy(&mut si[16..20], &vfs::vops::u32_to_le(vpid));
                vfs::vops::slice_copy(&mut si[20..24], &vfs::vops::u32_to_le(uid));
                vfs::vops::slice_copy(&mut si[24..32], &vfs::vops::u64_to_le(sival));
                crate::signal::send_process_info(&target, signo, si);
            }
        }
        NotifyKind::Thread { sock, mut cookie } => {
            cookie[NOTIFY_COOKIE_LEN - 1] = NOTIFY_WOKENUP;
            sock.deliver_raw(vfs::vops::vec_from_slice(&cookie));
        }
    }
}

fn mqueue_tbl_find(tbl: &Vec<((u32, String), Arc<Mqueue>)>, ipc_id: u32, name: &str) -> Option<Arc<Mqueue>> {
    let n = tbl.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == tbl@.len(),
        decreases n - i,
    {
        if tbl[i].0 .0 == ipc_id && vfs::vops::str_eq(tbl[i].0 .1.as_str(), name) {
            return Some(tbl[i].1.clone());
        }
        i += 1;
    }
    None
}

fn mqueue_tbl_count_ns(tbl: &Vec<((u32, String), Arc<Mqueue>)>, ipc_id: u32) -> (cnt: usize)
    ensures
        cnt <= tbl@.len(),
{
    let n = tbl.len();
    let mut i: usize = 0;
    let mut cnt: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            0 <= cnt <= i,
            n == tbl@.len(),
        decreases n - i,
    {
        if tbl[i].0 .0 == ipc_id {
            cnt += 1;
        }
        i += 1;
    }
    cnt
}

fn mqueue_tbl_remove(tbl: &mut Vec<((u32, String), Arc<Mqueue>)>, ipc_id: u32, name: &str) -> (removed: bool)
    ensures
        removed ==> final(tbl)@.len() + 1 == old(tbl)@.len(),
        !removed ==> final(tbl)@.len() == old(tbl)@.len(),
{
    let n = tbl.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == tbl@.len(),
            tbl@ == old(tbl)@,
        decreases n - i,
    {
        if tbl[i].0 .0 == ipc_id && vfs::vops::str_eq(tbl[i].0 .1.as_str(), name) {
            let _ = tbl.remove(i);
            return true;
        }
        i += 1;
    }
    false
}

fn mq_push_msg(msgs: &mut BTreeMap<u32, VecDeque<Vec<u8>>>, prio: u32, data: Vec<u8>) {
    match msgs.get_mut(&prio) {
        Some(q) => q.push_back(data),
        None => {
            let mut q = VecDeque::new();
            q.push_back(data);
            msgs.insert(prio, q);
        }
    }
}

fn mq_pop_highest(msgs: &mut BTreeMap<u32, VecDeque<Vec<u8>>>) -> Option<(u32, Vec<u8>)> {
    let keys = vfs::vops::btree_keys(msgs);
    if keys.is_empty() {
        return None;
    }
    let top_prio = keys[keys.len() - 1];
    let (msg, empty_now) = {
        let q = match msgs.get_mut(&top_prio) {
            Some(q) => q,
            None => return None,
        };
        let m = match q.pop_front() {
            Some(m) => m,
            None => return None,
        };
        (m, (q.len() == 0))
    };
    if empty_now {
        msgs.remove(&top_prio);
    }
    Some((top_prio, msg))
}

pub fn sys_mq_open(u_name: u64, oflag: u32, mode: u32, u_attr: u64) -> R {
    let attr = if u_attr != 0 {
        let a = match read_val::<MqAttr>(u_attr) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        Some(a)
    } else {
        None
    };
    let name = read_mq_name(u_name)?;
    let want_bits = validate_mq_open_access(oflag)?;
    let me = match process::current_process() {
        Some(p) => p,
        None => return Err(EINVAL),
    };
    let ipc_id = me.ns.lock_irqsave().ipc.id;

    let (mq, created_name) = {
        let mut tbl = MQUEUES.lock_irqsave();
        if let Some(existing) = mqueue_tbl_find(&*tbl, ipc_id, name.as_str()) {
            if (oflag & (O_CREAT | O_EXCL)) == (O_CREAT | O_EXCL) { return Err(EEXIST); }
            {
                let st = existing.st.lock_irqsave();
                if !mq_perm_ok(st.uid, st.gid, st.mode, want_bits) { return Err(EACCES); }
            }
            (existing, None)
        } else {
            if oflag & O_CREAT == 0 { return Err(ENOENT); }
            let (maxmsg, msgsize) = if let Some(a) = attr {
                validate_mq_attr_create(
                    perm::has(CAP_SYS_RESOURCE),
                    a.mq_maxmsg,
                    a.mq_msgsize,
                    MSG_MAX.load(),
                    MSGSIZE_MAX.load(),
                )?
            } else {
                default_mq_limits(
                    MSG_DEFAULT.load(),
                    MSG_MAX.load(),
                    MSGSIZE_DEFAULT.load(),
                    MSGSIZE_MAX.load(),
                )
            };
            if !perm::has(CAP_SYS_RESOURCE) {
                let qmax = QUEUES_MAX.load() as usize;
                let count = mqueue_tbl_count_ns(&*tbl, ipc_id);
                if count >= qmax { return Err(ENOSPC); }
            }
            let c = perm::current();
            let umask = me.fs.lock_irqsave().umask;
            let q = Arc::new(Mqueue {
                st: SpinLock::new(&MQ_ST_CLASS, MqueueInner {
                    maxmsg,
                    msgsize,
                    msgs: BTreeMap::new(),
                    curmsgs: 0,
                    mode: (mode & 0o777) & !umask,
                    uid: c.fsuid,
                    gid: c.fsgid,
                    notify: None,
                    waiters_recv: 0,
                }),
                send_wq: WaitQueue::with_class(&MQ_SEND_WQ_CLASS),
                recv_wq: WaitQueue::with_class(&MQ_RECV_WQ_CLASS),
                poll_wq: WaitQueue::with_class(&MQ_POLL_WQ_CLASS),
            });
            let key_name = name.clone();
            tbl.push(((ipc_id, name), q.clone()));
            (q, Some(key_name))
        }
    };

    let f_flags = (oflag & (O_ACCMODE | O_NONBLOCK)) | O_CLOEXEC;
    let file = File::new(Kind::Anon(AnonHandle::Mqueue(Arc::new(MqueueFd { id: crate::anon::next_anon_id(), mq, owner_pid: me.pid }))), f_flags);
    let table = crate::syscall::files()?;
    let res = table.alloc(0, Fd { file, cloexec: true });
    match res {
        Ok(fd) => Ok(fd as i64),
        Err(e) => {
            if let Some(kname) = created_name {
                let mut tbl = MQUEUES.lock_irqsave();
                let _ = mqueue_tbl_remove(&mut *tbl, ipc_id, kname.as_str());
            }
            Err(e)
        }
    }
}

pub fn sys_mq_unlink(u_name: u64) -> R {
    let name = read_mq_name(u_name)?;
    let ipc_id = crate::nsproxy::current().ipc.id;
    let c = perm::current();
    let mut tbl = MQUEUES.lock_irqsave();
    let mq = match mqueue_tbl_find(&*tbl, ipc_id, name.as_str()) {
        Some(m) => m,
        None => return Err(ENOENT),
    };
    let uid = mq.st.lock_irqsave().uid;
    if c.fsuid != uid && !c.has(CAP_FOWNER) && c.euid != 0 {
        return Err(EACCES);
    }
    let _ = mqueue_tbl_remove(&mut *tbl, ipc_id, name.as_str());
    Ok(0)
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_mq_timedsend(mqdes: i32, u_msg: u64, msg_len: usize, msg_prio: u32, u_abs_timeout: u64) -> R {
    let target_rt = parse_abs_timeout(u_abs_timeout)?;
    validate_mq_prio(msg_prio)?;
    let (f, mq) = mqueue_of(mqdes)?;
    if !f.writable() { return Err(EBADF); }
    let msgsize = mq.st.lock_irqsave().msgsize;
    validate_mq_send_len(msg_len, msgsize)?;
    let mut data = vfs::vops::vec_zeroed(msg_len);
    if msg_len > 0 {
        if copy_from_user(&mut data, u_msg).is_err() {
            return Err(EFAULT);
        }
    }
    let sender_pid = match process::current_process() {
        Some(p) => p.pid,
        None => 0,
    };
    let sender_uid = perm::current().uid;

    loop {
        let res = {
            let mut st_g = mq.st.lock_irqsave();
            let st = &mut *st_g;
            if st.curmsgs < st.maxmsg {
                let d = vfs::vops::mem_replace(&mut data, Vec::new());
                mq_push_msg(&mut st.msgs, msg_prio, d);
                st.curmsgs += 1;
                let notify = if st.curmsgs == 1 && st.waiters_recv == 0 {
                    st.notify.take()
                } else {
                    None
                };
                Ok(notify)
            } else {
                Err(st.maxmsg)
            }
        };
        match res {
            Ok(notify) => {
                if let Some(reg) = notify {
                    fire_notify(reg, sender_pid, sender_uid);
                }
                mq.recv_wq.wake_all();
                mq.poll_wq.wake_all();
                crate::anon::global_poll_hub().notify();
                return Ok(0);
            }
            Err(maxmsg) => {
                if f.nonblock() { return Err(EAGAIN); }
                let deadline = match target_rt {
                    Some(tr) => {
                        let now_rt = crate::time::realtime_ns();
                        if now_rt >= tr { return Err(ETIMEDOUT); }
                        Some(crate::time::now_ns().saturating_add(tr - now_rt))
                    }
                    None => None,
                };
                if crate::signal::pending_for_current() { return Err(EINTR); }
                mq.send_wq.wait_until_deadline(
                    || mq.st.lock_irqsave().curmsgs < maxmsg,
                    deadline,
                    true,
                );
            }
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn sys_mq_timedreceive(mqdes: i32, u_msg: u64, msg_len: usize, u_prio: u64, u_abs_timeout: u64) -> R {
    let target_rt = parse_abs_timeout(u_abs_timeout)?;
    let (f, mq) = mqueue_of(mqdes)?;
    if !f.readable() { return Err(EBADF); }
    let msgsize = mq.st.lock_irqsave().msgsize;
    validate_mq_recv_len(msg_len, msgsize)?;

    loop {
        let popped = {
            let mut st_g = mq.st.lock_irqsave();
            let st = &mut *st_g;
            if st.curmsgs > 0 {
                let res = mq_pop_highest(&mut st.msgs);
                if res.is_some() {
                    st.curmsgs -= 1;
                }
                res
            } else {
                None
            }
        };
        if let Some((prio, msg)) = popped {
            mq.send_wq.wake_all();
            mq.poll_wq.wake_all();
            crate::anon::global_poll_hub().notify();
            if u_prio != 0 {
                if write_val(u_prio, &prio).is_err() {
                    return Err(EFAULT);
                }
            }
            if !msg.is_empty() {
                if copy_to_user(u_msg, &msg).is_err() {
                    return Err(EFAULT);
                }
            }
            return Ok(msg.len() as i64);
        }
        if f.nonblock() { return Err(EAGAIN); }
        let deadline = match target_rt {
            Some(tr) => {
                let now_rt = crate::time::realtime_ns();
                if now_rt >= tr { return Err(ETIMEDOUT); }
                Some(crate::time::now_ns().saturating_add(tr - now_rt))
            }
            None => None,
        };
        if crate::signal::pending_for_current() { return Err(EINTR); }
        {
            let mut st_g = mq.st.lock_irqsave();
            st_g.waiters_recv = st_g.waiters_recv.saturating_add(1);
        }
        mq.recv_wq.wait_until_deadline(
            || mq.st.lock_irqsave().curmsgs > 0,
            deadline,
            true,
        );
        {
            let mut st_g = mq.st.lock_irqsave();
            st_g.waiters_recv = st_g.waiters_recv.saturating_sub(1);
        }
    }
}

pub fn sys_mq_notify(mqdes: i32, u_sev: u64) -> R {
    let kind = if u_sev != 0 {
        let sev: SigEvent = match read_val(u_sev) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        match sev.sigev_notify {
            SIGEV_NONE => Some(NotifyKind::None),
            SIGEV_SIGNAL => {
                let signo = validate_mq_notify_signo(sev.sigev_signo)?;
                Some(NotifyKind::Signal { signo, sival: sev.sigev_value })
            }
            SIGEV_THREAD => {
                let mut cookie = [0u8; NOTIFY_COOKIE_LEN];
                if copy_from_user(&mut cookie, sev.sigev_value).is_err() {
                    return Err(EFAULT);
                }
                let sf = crate::syscall::file(sev.sigev_signo)?;
                let sock = match &sf.kind {
                    Kind::Socket(s) => match s.0.as_netlink() {
                        Some(nl) => nl,
                        None => return Err(EBADF),
                    },
                    _ => return Err(EBADF),
                };
                Some(NotifyKind::Thread { sock, cookie })
            }
            _ => return Err(EINVAL),
        }
    } else {
        None
    };

    let (_f, mq) = mqueue_of(mqdes)?;
    let me_pid = match process::current_process() {
        Some(p) => p.pid,
        None => 0,
    };

    let removed = {
        let mut st = mq.st.lock_irqsave();
        match kind {
            None => {
                let owned = match st.notify {
                    Some(ref r) => r.owner_pid == me_pid,
                    None => false,
                };
                if owned {
                    st.notify.take()
                } else {
                    None
                }
            }
            Some(k) => {
                if st.notify.is_some() { return Err(EBUSY); }
                st.notify = Some(NotifyReg { owner_pid: me_pid, kind: k });
                None
            }
        }
    };
    if let Some(NotifyReg { kind: NotifyKind::Thread { sock, mut cookie }, .. }) = removed {
        cookie[NOTIFY_COOKIE_LEN - 1] = NOTIFY_REMOVED;
        sock.deliver_raw(vfs::vops::vec_from_slice(&cookie));
    }
    Ok(0)
}

pub fn sys_mq_getsetattr(mqdes: i32, u_new: u64, u_old: u64) -> R {
    let set_nonblock = if u_new != 0 {
        let n = match read_val::<MqAttr>(u_new) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        Some(validate_mq_getsetattr_flags(n.mq_flags)?)
    } else {
        None
    };
    let (f, mq) = mqueue_of(mqdes)?;
    let old = {
        let st = mq.st.lock_irqsave();
        MqAttr {
            mq_flags: (f.flags.load() & O_NONBLOCK) as i64,
            mq_maxmsg: st.maxmsg as i64,
            mq_msgsize: st.msgsize as i64,
            mq_curmsgs: st.curmsgs as i64,
            reserved: [0; 4],
        }
    };
    if let Some(nb) = set_nonblock {
        if nb {
            let _ = f.flags.fetch_or(O_NONBLOCK);
        } else {
            let _ = f.flags.fetch_and(!O_NONBLOCK);
        }
    }
    if u_old != 0 {
        if write_val(u_old, &old).is_err() {
            return Err(EFAULT);
        }
    }
    Ok(0)
}

} // verus!
