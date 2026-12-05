// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified POSIX mqueue name/prio/attr validators, DAC checks, and bounded priority-queue model.
extern crate alloc;
use alloc::vec::Vec;
use image_sec::perm::{Cred, CAP_DAC_OVERRIDE, CAP_DAC_READ_SEARCH};
#[cfg(verus_keep_ghost)]
use image_sec::perm::spec_cred_has;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const EMSGSIZE: i32 = 90;

pub const MQ_O_ACCMODE: u32 = 3;
pub const MQ_O_RDONLY: u32 = 0;
pub const MQ_O_WRONLY: u32 = 1;
pub const MQ_O_RDWR: u32 = 2;
pub const MQ_O_NONBLOCK: u32 = 0o4000;

pub const MQ_PRIO_MAX: u32 = 32768;
pub const HARD_MSGMAX: i64 = 65536;
pub const HARD_MSGSIZEMAX: i64 = 16 * 1024 * 1024;
pub const NOTIFY_COOKIE_LEN: usize = 32;
pub const NOTIFY_WOKENUP: u8 = 1;
pub const NOTIFY_REMOVED: u8 = 2;
pub const MQ_NAME_MAX: usize = 255;

pub const SIGEV_SIGNAL: i32 = 0;
pub const SIGEV_NONE: i32 = 1;
pub const SIGEV_THREAD: i32 = 2;
pub const SI_MESGQ: i32 = -3;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct MqAttr {
    pub mq_flags: i64,
    pub mq_maxmsg: i64,
    pub mq_msgsize: i64,
    pub mq_curmsgs: i64,
    pub reserved: [i64; 4],
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct SigEvent {
    pub sigev_value: u64,
    pub sigev_signo: i32,
    pub sigev_notify: i32,
    pub _pad: [u8; 48],
}

global size_of MqAttr == 64;
global size_of SigEvent == 64;

pub open spec fn spec_valid_mq_prio(prio: u32) -> bool {
    prio < MQ_PRIO_MAX
}

pub open spec fn spec_valid_mq_attr_limits(
    has_cap_sys_resource: bool,
    mq_maxmsg: i64,
    mq_msgsize: i64,
    msg_max: u32,
    msgsize_max: u32,
) -> bool {
    mq_maxmsg > 0i64
        && mq_msgsize > 0i64
        && if has_cap_sys_resource {
            mq_maxmsg <= HARD_MSGMAX && mq_msgsize <= HARD_MSGSIZEMAX
        } else {
            mq_maxmsg <= (msg_max as i64) && mq_msgsize <= (msgsize_max as i64)
        }
}

pub const fn validate_mq_prio(prio: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_valid_mq_prio(prio),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if prio >= MQ_PRIO_MAX {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn validate_mq_send_len(msg_len: usize, msgsize: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> msg_len <= msgsize,
        res.is_err() ==> res.unwrap_err() == EMSGSIZE,
{
    if msg_len > msgsize {
        Err(EMSGSIZE)
    } else {
        Ok(())
    }
}

pub const fn validate_mq_recv_len(msg_len: usize, msgsize: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> msg_len >= msgsize,
        res.is_err() ==> res.unwrap_err() == EMSGSIZE,
{
    if msg_len < msgsize {
        Err(EMSGSIZE)
    } else {
        Ok(())
    }
}

pub const fn validate_mq_attr_create(
    has_cap_sys_resource: bool,
    mq_maxmsg: i64,
    mq_msgsize: i64,
    msg_max: u32,
    msgsize_max: u32,
) -> (res: Result<(usize, usize), i32>)
    ensures
        res.is_ok() <==> spec_valid_mq_attr_limits(has_cap_sys_resource, mq_maxmsg, mq_msgsize, msg_max, msgsize_max),
        res.is_ok() ==> (
            res.unwrap().0 == (mq_maxmsg as usize)
            && res.unwrap().1 == (mq_msgsize as usize)
            && res.unwrap().0 >= 1usize
            && res.unwrap().1 >= 1usize
            && (has_cap_sys_resource ==> (
                res.unwrap().0 <= (HARD_MSGMAX as usize)
                && res.unwrap().1 <= (HARD_MSGSIZEMAX as usize)
            ))
            && (!has_cap_sys_resource ==> (
                res.unwrap().0 <= (msg_max as usize)
                && res.unwrap().1 <= (msgsize_max as usize)
            ))
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if mq_maxmsg <= 0 || mq_msgsize <= 0 {
        return Err(EINVAL);
    }
    if has_cap_sys_resource {
        if mq_maxmsg > HARD_MSGMAX || mq_msgsize > HARD_MSGSIZEMAX {
            return Err(EINVAL);
        }
    } else {
        if mq_maxmsg > (msg_max as i64) || mq_msgsize > (msgsize_max as i64) {
            return Err(EINVAL);
        }
    }
    Ok((mq_maxmsg as usize, mq_msgsize as usize))
}

pub const fn default_mq_limits(
    msg_default: u32,
    msg_max: u32,
    msgsize_default: u32,
    msgsize_max: u32,
) -> (res: (usize, usize))
    ensures
        res.0 >= 1usize,
        res.1 >= 1usize,
        msg_max >= 1u32 ==> res.0 <= (msg_max as usize),
        msgsize_max >= 1u32 ==> res.1 <= (msgsize_max as usize),
{
    let mm0 = if msg_default < msg_max { msg_default } else { msg_max };
    let mm = if mm0 > 1 { mm0 } else { 1 };
    let ms0 = if msgsize_default < msgsize_max { msgsize_default } else { msgsize_max };
    let ms = if ms0 > 1 { ms0 } else { 1 };
    (mm as usize, ms as usize)
}

pub const fn validate_mq_open_access(oflag: u32) -> (res: Result<u32, i32>)
    ensures
        (oflag & MQ_O_ACCMODE) == MQ_O_RDONLY ==> res == Ok::<u32, i32>(4u32),
        (oflag & MQ_O_ACCMODE) == MQ_O_WRONLY ==> res == Ok::<u32, i32>(2u32),
        (oflag & MQ_O_ACCMODE) == MQ_O_RDWR ==> res == Ok::<u32, i32>(6u32),
        ((oflag & MQ_O_ACCMODE) != MQ_O_RDONLY && (oflag & MQ_O_ACCMODE) != MQ_O_WRONLY && (oflag & MQ_O_ACCMODE) != MQ_O_RDWR)
            ==> res == Err::<u32, i32>(EINVAL),
{
    let acc = oflag & MQ_O_ACCMODE;
    if acc == MQ_O_RDONLY {
        Ok(4)
    } else if acc == MQ_O_WRONLY {
        Ok(2)
    } else if acc == MQ_O_RDWR {
        Ok(6)
    } else {
        Err(EINVAL)
    }
}

pub fn validate_mq_name_bytes(s: &[u8]) -> (res: Result<(), i32>)
    ensures
        s@.len() == 0 ==> res == Err::<(), i32>(EINVAL),
        (s@.len() == 1 && s@[0] == b'.') ==> res == Err::<(), i32>(EINVAL),
        (s@.len() == 2 && s@[0] == b'.' && s@[1] == b'.') ==> res == Err::<(), i32>(EINVAL),
        res.is_ok() ==> (
            1usize <= s@.len()
            && s@.len() <= MQ_NAME_MAX
            && (forall|i: int| 0 <= i < s@.len() ==> s@[i] != b'/')
        ),
{
    let n = s.len();
    if n == 0 || (n == 1 && s[0] == b'.') || (n == 2 && s[0] == b'.' && s[1] == b'.') {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == s@.len(),
            forall|k: int| 0 <= k < i ==> s@[k] != b'/',
        decreases n - i,
    {
        if s[i] == b'/' {
            return Err(EACCES);
        }
        i += 1;
    }
    if n > MQ_NAME_MAX {
        return Err(ENAMETOOLONG);
    }
    Ok(())
}

pub const fn validate_mq_abs_timeout(sec: i64, nsec: i64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (sec >= 0i64 && 0i64 <= nsec && nsec < 1_000_000_000i64),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sec < 0 || nsec < 0 || nsec >= 1_000_000_000 {
        return Err(EINVAL);
    }
    let s = sec as u64;
    let ns_s = if s <= u64::MAX / 1_000_000_000 { s * 1_000_000_000 } else { u64::MAX };
    let ns_n = nsec as u64;
    if ns_s <= u64::MAX - ns_n {
        Ok(ns_s + ns_n)
    } else {
        Ok(u64::MAX)
    }
}

pub const fn validate_mq_getsetattr_flags(mq_flags: i64) -> (res: Result<bool, i32>)
    ensures
        res.is_ok() <==> (mq_flags & !(MQ_O_NONBLOCK as i64)) == 0i64,
        res.is_ok() ==> res.unwrap() == (((mq_flags as u32) & MQ_O_NONBLOCK) != 0u32),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (mq_flags & !(MQ_O_NONBLOCK as i64)) != 0 {
        Err(EINVAL)
    } else {
        Ok(((mq_flags as u32) & MQ_O_NONBLOCK) != 0)
    }
}

pub const fn validate_mq_notify_signo(signo: i32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (0i32 <= signo && signo <= 64i32),
        res.is_ok() ==> res.unwrap() == (signo as u32),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if signo < 0 || signo > 64 {
        Err(EINVAL)
    } else {
        Ok(signo as u32)
    }
}

pub fn mq_perm_allowed(
    c: &Cred,
    mq_uid: u32,
    mq_gid: u32,
    mq_mode: u32,
    want_bits: u32,
) -> (ok: bool)
    ensures
        spec_cred_has(*c, CAP_DAC_OVERRIDE) ==> ok,
        (want_bits == 4u32 && spec_cred_has(*c, CAP_DAC_READ_SEARCH)) ==> ok,
        (!spec_cred_has(*c, CAP_DAC_OVERRIDE)
            && !(want_bits == 4u32 && spec_cred_has(*c, CAP_DAC_READ_SEARCH))
            && c.fsuid == mq_uid)
            ==> (ok <==> ((((mq_mode >> 6u32) & 7u32) & want_bits) == want_bits)),
{
    if c.has(CAP_DAC_OVERRIDE) {
        return true;
    }
    if want_bits == 4 && c.has(CAP_DAC_READ_SEARCH) {
        return true;
    }
    let granted = if c.fsuid == mq_uid {
        (mq_mode >> 6) & 7
    } else if c.in_group(mq_gid) {
        (mq_mode >> 3) & 7
    } else {
        mq_mode & 7
    };
    (granted & want_bits) == want_bits
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MqMsgMeta {
    pub prio: u32,
    pub len: usize,
}

pub open spec fn spec_sum_bytes(s: Seq<MqMsgMeta>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0int
    } else {
        spec_sum_bytes(s.drop_last()) + (s.last().len as int)
    }
}

pub proof fn lemma_sum_bytes_bounds(s: Seq<MqMsgMeta>, msgsize: usize)
    requires
        forall|i: int| 0 <= i < s.len() ==> (#[trigger] s[i]).len <= msgsize,
    ensures
        0 <= spec_sum_bytes(s),
        spec_sum_bytes(s) <= (s.len() as int) * (msgsize as int),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_sum_bytes_bounds(s.drop_last(), msgsize);
        assert(s.last() == s[s.len() - 1]);
        assert(((s.len() - 1) as int) * (msgsize as int) + (msgsize as int) == (s.len() as int) * (msgsize as int)) by (nonlinear_arith);
    }
}

pub proof fn lemma_sum_bytes_push(s: Seq<MqMsgMeta>, m: MqMsgMeta)
    ensures
        spec_sum_bytes(s.push(m)) == spec_sum_bytes(s) + (m.len as int),
{
    let sp = s.push(m);
    assert(sp.drop_last() =~= s);
    assert(sp.last() == m);
}

pub proof fn lemma_sum_bytes_remove(s: Seq<MqMsgMeta>, idx: int)
    requires
        0 <= idx < s.len(),
    ensures
        spec_sum_bytes(s.remove(idx)) + (s[idx].len as int) == spec_sum_bytes(s),
    decreases s.len(),
{
    let n = s.len();
    if idx == n - 1 {
        assert(s.remove(idx) =~= s.drop_last());
        assert(s.last() == s[idx]);
    } else {
        let dl = s.drop_last();
        lemma_sum_bytes_remove(dl, idx);
        let sr = s.remove(idx);
        assert(sr.len() == n - 1);
        assert(sr.drop_last() =~= dl.remove(idx));
        assert(sr.last() == s.last());
        assert(dl[idx] == s[idx]);
    }
}

#[allow(dead_code)]
pub struct MqQueueModel {
    pub maxmsg: usize,
    pub msgsize: usize,
    pub curmsgs: usize,
    pub curbytes: usize,
    pub msgs: Vec<MqMsgMeta>,
}

#[allow(dead_code)]
impl MqQueueModel {
    pub open spec fn spec_wf(&self) -> bool {
        1usize <= self.maxmsg
            && self.maxmsg <= (HARD_MSGMAX as usize)
            && 1usize <= self.msgsize
            && self.msgsize <= (HARD_MSGSIZEMAX as usize)
            && self.curmsgs == self.msgs@.len()
            && self.curmsgs <= self.maxmsg
            && (self.curbytes as int) == spec_sum_bytes(self.msgs@)
            && (self.curbytes as int) <= (self.curmsgs as int) * (self.msgsize as int)
            && (forall|i: int| 0 <= i < self.msgs@.len() ==> (
                (#[trigger] self.msgs@[i]).prio < MQ_PRIO_MAX
                && self.msgs@[i].len <= self.msgsize
            ))
    }

    pub fn new(maxmsg: usize, msgsize: usize) -> (q: Self)
        requires
            1usize <= maxmsg && maxmsg <= (HARD_MSGMAX as usize),
            1usize <= msgsize && msgsize <= (HARD_MSGSIZEMAX as usize),
        ensures
            q.spec_wf(),
            q.curmsgs == 0usize,
            q.curbytes == 0usize,
            q.maxmsg == maxmsg,
            q.msgsize == msgsize,
    {
        MqQueueModel {
            maxmsg,
            msgsize,
            curmsgs: 0,
            curbytes: 0,
            msgs: Vec::new(),
        }
    }

    pub fn push(&mut self, prio: u32, len: usize) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
            spec_valid_mq_prio(prio),
            len <= old(self).msgsize,
        ensures
            final(self).spec_wf(),
            final(self).maxmsg == old(self).maxmsg,
            final(self).msgsize == old(self).msgsize,
            res.is_ok() <==> old(self).curmsgs < old(self).maxmsg,
            res.is_ok() ==> (
                final(self).curmsgs == old(self).curmsgs + 1usize
                && (final(self).curbytes as int) == (old(self).curbytes as int) + (len as int)
            ),
            res.is_err() ==> (
                res.unwrap_err() == EAGAIN
                && final(self).curmsgs == old(self).curmsgs
                && final(self).curbytes == old(self).curbytes
                && final(self).msgs@ == old(self).msgs@
            ),
    {
        if self.curmsgs >= self.maxmsg {
            return Err(EAGAIN);
        }
        let m = MqMsgMeta { prio, len };
        proof {
            assert((self.curbytes as int) + (len as int) <= (self.maxmsg as int) * (self.msgsize as int)) by (nonlinear_arith)
                requires
                    self.curmsgs < self.maxmsg,
                    (self.curbytes as int) <= (self.curmsgs as int) * (self.msgsize as int),
                    len <= self.msgsize;
            assert((self.maxmsg as int) * (self.msgsize as int) <= (HARD_MSGMAX as int) * (HARD_MSGSIZEMAX as int)) by (nonlinear_arith)
                requires
                    self.maxmsg <= (HARD_MSGMAX as usize),
                    self.msgsize <= (HARD_MSGSIZEMAX as usize);
            lemma_sum_bytes_push(self.msgs@, m);
        }
        self.msgs.push(m);
        self.curmsgs += 1;
        self.curbytes += len;
        proof {
            lemma_sum_bytes_bounds(self.msgs@, self.msgsize);
        }
        Ok(())
    }

    pub fn pop_highest_prio(&mut self) -> (res: Option<MqMsgMeta>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).maxmsg == old(self).maxmsg,
            final(self).msgsize == old(self).msgsize,
            res.is_some() <==> old(self).curmsgs > 0usize,
            res.is_some() ==> ({
                let m = res.unwrap();
                spec_valid_mq_prio(m.prio)
                    && m.len <= old(self).msgsize
                    && final(self).curmsgs == old(self).curmsgs - 1usize
                    && (final(self).curbytes as int) == (old(self).curbytes as int) - (m.len as int)
                    && (forall|i: int| 0 <= i < old(self).msgs@.len() ==> (#[trigger] old(self).msgs@[i]).prio <= m.prio)
            }),
            res.is_none() ==> (
                final(self).curmsgs == old(self).curmsgs
                && final(self).curbytes == old(self).curbytes
                && final(self).msgs@ == old(self).msgs@
            ),
    {
        if self.curmsgs == 0 {
            return None;
        }
        let n = self.msgs.len();
        let mut best: usize = 0;
        let mut best_prio = self.msgs[0].prio;
        let mut i: usize = 1;
        while i < n
            invariant
                1 <= i <= n,
                n == self.msgs@.len(),
                best < i,
                best_prio == self.msgs@[best as int].prio,
                forall|k: int| 0 <= k < i ==> (#[trigger] self.msgs@[k]).prio <= best_prio,
            decreases n - i,
        {
            if self.msgs[i].prio > best_prio {
                best = i;
                best_prio = self.msgs[i].prio;
            }
            i += 1;
        }
        proof {
            lemma_sum_bytes_remove(self.msgs@, best as int);
            assert(self.msgs@[best as int].len <= self.curbytes) by {
                lemma_sum_bytes_bounds(self.msgs@.remove(best as int), self.msgsize);
            };
        }
        let m = self.msgs.remove(best);
        self.curmsgs -= 1;
        self.curbytes -= m.len;
        proof {
            lemma_sum_bytes_bounds(self.msgs@, self.msgsize);
        }
        Some(m)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<MqAttr>() == 64);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SigEvent>() == 64);
