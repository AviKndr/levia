// SPDX-License-Identifier: Apache-2.0
//! Tasks and the scheduler. Compare kernel/sched/core.c: `__schedule()`,
//! `try_to_wake_up()`, `finish_task_switch()`, `scheduler_tick()`, and
//! arch/arm64/kernel/entry.S's `cpu_switch_to`.
//!
//! One run queue per CPU, each under its own spinlock. No lock is held
//! across the switch itself, which is Linux's design and the reason for the
//! two flags on every task:
//!
//!   on_rq   the task is runnable -- queued, or running. Cleared only by the
//!           task's own CPU, under its run-queue lock, when it goes to sleep.
//!   on_cpu  the task's registers are live on some CPU, or still being saved.
//!           Set when a CPU picks it, cleared by the NEXT task on that CPU
//!           once the switch has finished (`finish_task_switch`).
//!
//! A waker never enqueues a task whose `on_cpu` is set, and an idle CPU never
//! steals one: the task is not yet safely switched out. `cpu_switch_to`
//! returns the task it switched away from in x0, exactly as arm64's does, so
//! the resumed side can finish the previous task's switch.
//!
//! Scheduling is round-robin with a one-tick slice, preemptive: a tick that
//! finds others waiting sets need_resched, and the IRQ return path and
//! `preempt_enable()` act on it. Idle CPUs pull work from busy ones. CFS's
//! fairness arithmetic is not here; PLAN.md asks M4 for "the run queue,
//! context switch, preemption", and fairness policy is separable from all of
//! that.
extern crate alloc;
use crate::console::KLine;
use crate::percpu::{this_cpu, PerCpu, MAX_CPUS};
use crate::sysreg::{irq_restore, irq_save, irqs_disabled};
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{
    AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell, AtomicU8Cell, AtomicUsizeCell,
};
use sync::lockdep::{HeldLocks, LockClass};
use sync::spin::SpinLock;
use vfs::errno::EINVAL;
use vfs::vops;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_mm_sched::sched::*;

verus! {

#[repr(C, align(128))]
struct AlignedWakeSeed {
    val: AtomicUsizeCell,
}

pub exec static SYS_UCLAMP_MIN: AtomicU32Cell = AtomicU32Cell::new(UCLAMP_MAX_VAL);
pub exec static SYS_UCLAMP_MAX: AtomicU32Cell = AtomicU32Cell::new(UCLAMP_MAX_VAL);
pub exec static SYS_UCLAMP_MIN_RT_DEFAULT: AtomicU32Cell = AtomicU32Cell::new(UCLAMP_MAX_VAL);
pub exec static ADPF_LOCK: LockClass = LockClass::new("adpf_sessions");

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AgEntry {
    pub id: u32,
    pub sid: u32,
    pub has_sid: bool,
    pub nice: i32,
    pub count: u32,
}

pub open spec fn spec_ag_valid_entry(e: AgEntry, next_id: u32) -> bool {
    e.id != 0u32
        && e.id < next_id
        && MIN_NICE <= e.nice && e.nice <= MAX_NICE
}

pub open spec fn spec_ag_no_dup_ids(entries: Seq<AgEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < entries.len() ==> (#[trigger] entries[i]).id != (#[trigger] entries[j]).id
}

pub open spec fn spec_ag_no_dup_sids(entries: Seq<AgEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < entries.len()
            && (#[trigger] entries[i]).has_sid
            && (#[trigger] entries[j]).has_sid
            ==> entries[i].sid != entries[j].sid
}

pub proof fn lemma_ag_replace_preserves_wf(
    old_s: Seq<AgEntry>,
    new_s: Seq<AgEntry>,
    idx: int,
    rep: AgEntry,
    next_id: u32,
)
    requires
        spec_ag_no_dup_ids(old_s),
        spec_ag_no_dup_sids(old_s),
        forall|k: int| 0 <= k < old_s.len() ==> spec_ag_valid_entry(#[trigger] old_s[k], next_id),
        0 <= idx < old_s.len(),
        spec_ag_valid_entry(rep, next_id),
        rep.id == old_s[idx].id,
        !rep.has_sid || (old_s[idx].has_sid && rep.sid == old_s[idx].sid),
        new_s =~= old_s.remove(idx).insert(idx, rep),
    ensures
        spec_ag_no_dup_ids(new_s),
        spec_ag_no_dup_sids(new_s),
        forall|k: int| 0 <= k < new_s.len() ==> spec_ag_valid_entry(#[trigger] new_s[k], next_id),
        new_s.len() == old_s.len(),
{
    let mid_s = old_s.remove(idx);
    assert(mid_s.len() + 1 == old_s.len());
    assert(new_s.len() == old_s.len());
    assert forall|k: int| 0 <= k < new_s.len() implies ({
        if k == idx {
            new_s[k] == rep
        } else {
            new_s[k] == old_s[k]
        }
    }) by {
        if k < idx {
            assert(mid_s[k] == old_s[k]);
            assert(new_s[k] == mid_s[k]);
        } else if k > idx {
            assert(mid_s[k - 1] == old_s[k]);
            assert(new_s[k] == mid_s[k - 1]);
        }
    };
}

pub proof fn lemma_ag_remove_preserves_wf(
    old_s: Seq<AgEntry>,
    new_s: Seq<AgEntry>,
    idx: int,
    next_id: u32,
)
    requires
        spec_ag_no_dup_ids(old_s),
        spec_ag_no_dup_sids(old_s),
        forall|k: int| 0 <= k < old_s.len() ==> spec_ag_valid_entry(#[trigger] old_s[k], next_id),
        0 <= idx < old_s.len(),
        new_s =~= old_s.remove(idx),
    ensures
        spec_ag_no_dup_ids(new_s),
        spec_ag_no_dup_sids(new_s),
        forall|k: int| 0 <= k < new_s.len() ==> spec_ag_valid_entry(#[trigger] new_s[k], next_id),
{
    assert forall|i: int, j: int| 0 <= i < j < new_s.len()
        implies (#[trigger] new_s[i]).id != (#[trigger] new_s[j]).id by {
        let oi = if i < idx { i } else { i + 1 };
        let oj = if j < idx { j } else { j + 1 };
        assert(new_s[i] == old_s[oi]);
        assert(new_s[j] == old_s[oj]);
    };
    assert forall|i: int, j: int|
        0 <= i < j < new_s.len()
            && (#[trigger] new_s[i]).has_sid
            && (#[trigger] new_s[j]).has_sid
        implies new_s[i].sid != new_s[j].sid by {
        let oi = if i < idx { i } else { i + 1 };
        let oj = if j < idx { j } else { j + 1 };
        assert(new_s[i] == old_s[oi]);
        assert(new_s[j] == old_s[oj]);
    };
    assert forall|k: int| 0 <= k < new_s.len() implies spec_ag_valid_entry(#[trigger] new_s[k], next_id) by {
        let ok = if k < idx { k } else { k + 1 };
        assert(new_s[k] == old_s[ok]);
    };
}

pub struct AutogroupTable {
    pub next_id: u32,
    pub entries: Vec<AgEntry>,
}

impl AutogroupTable {
    pub open spec fn spec_wf(&self) -> bool {
        self.next_id >= 1u32
            && spec_ag_no_dup_ids(self.entries@)
            && spec_ag_no_dup_sids(self.entries@)
            && (forall|i: int| 0 <= i < self.entries@.len()
                ==> spec_ag_valid_entry(#[trigger] self.entries@[i], self.next_id))
    }

    pub const fn new() -> (t: Self)
        ensures
            t.spec_wf(),
            t.next_id == 1u32,
            t.entries@.len() == 0,
    {
        AutogroupTable {
            next_id: 1,
            entries: Vec::new(),
        }
    }

    fn find_by_sid(&self, sid: u32) -> (idx: Option<usize>)
        requires
            self.spec_wf(),
        ensures
            idx.is_some() ==> (
                (idx.unwrap() as int) < self.entries@.len()
                    && self.entries@[idx.unwrap() as int].has_sid
                    && self.entries@[idx.unwrap() as int].sid == sid
            ),
            idx.is_none() ==> (
                forall|k: int| 0 <= k < self.entries@.len()
                    ==> !((#[trigger] self.entries@[k]).has_sid && self.entries@[k].sid == sid)
            ),
    {
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                0 <= i <= n,
                n == self.entries@.len(),
                forall|k: int| 0 <= k < i
                    ==> !((#[trigger] self.entries@[k]).has_sid && self.entries@[k].sid == sid),
            decreases n - i,
        {
            let e = &self.entries[i];
            if e.has_sid && e.sid == sid {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn find_by_id(&self, id: u32) -> (idx: Option<usize>)
        requires
            self.spec_wf(),
        ensures
            idx.is_some() ==> (
                (idx.unwrap() as int) < self.entries@.len()
                    && self.entries@[idx.unwrap() as int].id == id
            ),
    {
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                0 <= i <= n,
                n == self.entries@.len(),
            decreases n - i,
        {
            if self.entries[i].id == id {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn ensure_sid(&mut self, sid: u32) -> (idx: Option<usize>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            idx.is_some() ==> (idx.unwrap() as int) < final(self).entries@.len(),
    {
        if let Some(pos) = self.find_by_sid(sid) {
            return Some(pos);
        }
        if self.next_id == u32::MAX {
            return None;
        }
        let id = self.next_id;
        self.next_id = self.next_id + 1;
        let ghost old_s = self.entries@;
        let entry = AgEntry {
            id,
            sid,
            has_sid: true,
            nice: 0,
            count: 0,
        };
        let pos = self.entries.len();
        self.entries.push(entry);
        proof {
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len()
                implies (#[trigger] self.entries@[i]).id != (#[trigger] self.entries@[j]).id by {
                if j < old_s.len() {
                    assert(self.entries@[i] == old_s[i]);
                    assert(self.entries@[j] == old_s[j]);
                } else {
                    assert(self.entries@[i] == old_s[i]);
                }
            };
            assert forall|i: int, j: int|
                0 <= i < j < self.entries@.len()
                    && (#[trigger] self.entries@[i]).has_sid
                    && (#[trigger] self.entries@[j]).has_sid
                implies self.entries@[i].sid != self.entries@[j].sid by {
                if j < old_s.len() {
                    assert(self.entries@[i] == old_s[i]);
                    assert(self.entries@[j] == old_s[j]);
                } else {
                    assert(self.entries@[i] == old_s[i]);
                }
            };
            assert forall|k: int| 0 <= k < self.entries@.len()
                implies spec_ag_valid_entry(#[trigger] self.entries@[k], self.next_id) by {
                if k < old_s.len() {
                    assert(self.entries@[k] == old_s[k]);
                }
            };
        }
        Some(pos)
    }

    pub fn join_sid(&mut self, sid: u32) -> (out: (u32, i32))
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            MIN_NICE <= out.1 && out.1 <= MAX_NICE,
    {
        let Some(pos) = self.ensure_sid(sid) else {
            return (0, 0);
        };
        let mut cur = self.entries[pos];
        cur.count = cur.count.saturating_add(1);
        let ghost old_s = self.entries@;
        self.entries.remove(pos);
        self.entries.insert(pos, cur);
        proof {
            lemma_ag_replace_preserves_wf(old_s, self.entries@, pos as int, cur, self.next_id);
        }
        (cur.id, cur.nice)
    }

    pub fn create_group_for_sid(&mut self, sid: u32, count: u32) -> (id: u32)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if let Some(old_pos) = self.find_by_sid(sid) {
            let mut old_e = self.entries[old_pos];
            old_e.has_sid = false;
            let ghost old_s = self.entries@;
            self.entries.remove(old_pos);
            self.entries.insert(old_pos, old_e);
            proof {
                lemma_ag_replace_preserves_wf(old_s, self.entries@, old_pos as int, old_e, self.next_id);
            }
        }
        if self.next_id == u32::MAX {
            return 0;
        }
        let id = self.next_id;
        self.next_id = self.next_id + 1;
        let ghost pre_s = self.entries@;
        let entry = AgEntry {
            id,
            sid,
            has_sid: true,
            nice: 0,
            count,
        };
        self.entries.push(entry);
        proof {
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len()
                implies (#[trigger] self.entries@[i]).id != (#[trigger] self.entries@[j]).id by {
                if j < pre_s.len() {
                    assert(self.entries@[i] == pre_s[i]);
                    assert(self.entries@[j] == pre_s[j]);
                } else {
                    assert(self.entries@[i] == pre_s[i]);
                }
            };
            assert forall|i: int, j: int|
                0 <= i < j < self.entries@.len()
                    && (#[trigger] self.entries@[i]).has_sid
                    && (#[trigger] self.entries@[j]).has_sid
                implies self.entries@[i].sid != self.entries@[j].sid by {
                if j < pre_s.len() {
                    assert(self.entries@[i] == pre_s[i]);
                    assert(self.entries@[j] == pre_s[j]);
                } else {
                    assert(self.entries@[i] == pre_s[i]);
                }
            };
            assert forall|k: int| 0 <= k < self.entries@.len()
                implies spec_ag_valid_entry(#[trigger] self.entries@[k], self.next_id) by {
                if k < pre_s.len() {
                    assert(self.entries@[k] == pre_s[k]);
                }
            };
        }
        id
    }

    pub fn release_group(&mut self, id: u32)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if id == 0 {
            return;
        }
        let Some(pos) = self.find_by_id(id) else {
            return;
        };
        let mut cur = self.entries[pos];
        cur.count = cur.count.saturating_sub(1);
        let ghost old_s = self.entries@;
        if cur.count == 0 {
            self.entries.remove(pos);
            proof {
                lemma_ag_remove_preserves_wf(old_s, self.entries@, pos as int, self.next_id);
            }
        } else {
            self.entries.remove(pos);
            self.entries.insert(pos, cur);
            proof {
                lemma_ag_replace_preserves_wf(old_s, self.entries@, pos as int, cur, self.next_id);
            }
        }
    }

    pub fn read_sid(&mut self, sid: u32) -> (out: (u32, i32))
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            MIN_NICE <= out.1 && out.1 <= MAX_NICE,
    {
        let Some(pos) = self.ensure_sid(sid) else {
            return (0, 0);
        };
        let e = &self.entries[pos];
        (e.id, e.nice)
    }

    pub fn set_nice_for_sid(&mut self, sid: u32, new_nice: i32, cap_sys_nice: bool) -> (res: Result<u32, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        let clamped = clamp_nice(new_nice);
        let Some(pos) = self.ensure_sid(sid) else {
            return Err(vfs::errno::EINVAL);
        };
        let mut cur = self.entries[pos];
        if clamped < cur.nice && !cap_sys_nice {
            return Err(vfs::errno::EACCES);
        }
        cur.nice = clamped;
        let ghost old_s = self.entries@;
        self.entries.remove(pos);
        self.entries.insert(pos, cur);
        proof {
            lemma_ag_replace_preserves_wf(old_s, self.entries@, pos as int, cur, self.next_id);
        }
        Ok(cur.id)
    }
}

pub const fn is_sched_trim_byte(ch: u8, allow_nul: bool) -> (ok: bool) {
    ch == b' '
        || ch == b'\t'
        || ch == b'\n'
        || ch == b'\r'
        || ch == 0x0cu8
        || (allow_nul && ch == 0u8)
}

pub fn parse_sched_i32(b: &[u8], allow_nul: bool) -> (res: Result<i32, i32>) {
    let n = b.len();
    let mut lo: usize = 0;
    while lo < n && is_sched_trim_byte(b[lo], allow_nul)
        invariant
            0 <= lo <= n,
            n == b@.len(),
        decreases n - lo,
    {
        lo += 1;
    }
    let mut hi: usize = n;
    while hi > lo && is_sched_trim_byte(b[hi - 1], allow_nul)
        invariant
            lo <= hi <= n,
            n == b@.len(),
        decreases hi - lo,
    {
        hi -= 1;
    }
    if lo >= hi {
        return Err(vfs::errno::EINVAL);
    }
    let mut pos: usize = lo;
    let mut neg = false;
    if b[pos] == b'-' {
        neg = true;
        pos += 1;
    } else if b[pos] == b'+' {
        pos += 1;
    }
    if pos >= hi {
        return Err(vfs::errno::EINVAL);
    }
    let limit: i64 = if neg { 2_147_483_648i64 } else { 2_147_483_647i64 };
    let mut acc: i64 = 0;
    while pos < hi
        invariant
            pos <= hi <= n,
            n == b@.len(),
            0i64 <= acc && acc <= limit,
            neg ==> limit == 2_147_483_648i64,
            !neg ==> limit == 2_147_483_647i64,
        decreases hi - pos,
    {
        let d = b[pos];
        if d < b'0' || d > b'9' {
            return Err(vfs::errno::EINVAL);
        }
        let digit = (d - b'0') as i64;
        if acc > (limit - digit) / 10i64 {
            return Err(vfs::errno::EINVAL);
        }
        acc = acc * 10i64 + digit;
        pos += 1;
    }
    if neg {
        let v: i64 = -acc;
        Ok(v as i32)
    } else {
        Ok(acc as i32)
    }
}

pub const fn rt_score_for(policy: u32, rt_prio: i32, pi_prio: i32, dl_throttled: bool) -> (score: i32)
    ensures
        0i32 <= score && score <= 100i32,
{
    let cls = effective_sched_class(policy, pi_prio);
    if cls == SCHED_CLASS_DL && !dl_throttled {
        100
    } else if cls == SCHED_CLASS_RT {
        effective_rt_prio(policy, rt_prio, pi_prio)
    } else {
        0
    }
}

pub const fn should_requeue_fifo_front(policy: u32, cls: u8, yielded: bool, preempted: bool) -> (front: bool) {
    cls == SCHED_CLASS_RT && !yielded && preempted && policy_base(policy) == SCHED_FIFO
}

pub const fn can_pull_remote_rt(dying: bool, rt_throttled: bool, local_rt_score: i32) -> (pull: bool) {
    !dying && !rt_throttled && local_rt_score < 100
}

pub const fn rt_push_beats_target(rem_rt: i32, dst_rt_throttled: bool, dst_cls: u8, dst_rt: i32) -> (beats: bool)
    ensures
        rem_rt <= 0i32 ==> !beats,
        (dst_rt_throttled && rem_rt < 100i32) ==> !beats,
        (rem_rt > 0i32 && (!dst_rt_throttled || rem_rt >= 100i32) && dst_cls > SCHED_CLASS_RT) ==> beats,
{
    if rem_rt <= 0 {
        false
    } else if dst_rt_throttled && rem_rt < 100 {
        false
    } else {
        dst_cls > SCHED_CLASS_RT || (rem_rt == 100 && dst_cls > SCHED_CLASS_DL) || (dst_cls == SCHED_CLASS_RT && rem_rt > dst_rt)
    }
}

pub const fn fair_wakeup_vruntime(old_vr: u64, min_vr: u64) -> (vr: u64)
    ensures
        vr >= old_vr,
        vr as int >= (min_vr as int) - (FAIR_WAKE_LAG_NS as int),
{
    let floor = delta_ns(min_vr, FAIR_WAKE_LAG_NS);
    if old_vr < floor { floor } else { old_vr }
}

pub const fn sched_rr_interval_ns_from_ms(policy: u32, rr_ms: i32) -> (ns: u64)
    ensures
        (policy & !SCHED_RESET_ON_FORK) == SCHED_FIFO ==> ns == 0u64,
{
    if policy_base(policy) == SCHED_FIFO {
        0
    } else {
        (normalize_rr_timeslice_ms(rr_ms) as u64).saturating_mul(1_000_000)
    }
}

pub const fn rlimit_cpu_action(secs: u64, soft: u64, hard: u64) -> (act: u8)
    ensures
        act <= 2u8,
        (hard != u64::MAX && secs >= hard) ==> act == 2u8,
        ((hard == u64::MAX || secs < hard) && soft != u64::MAX && secs >= soft) ==> act == 1u8,
        ((hard == u64::MAX || secs < hard) && (soft == u64::MAX || secs < soft)) ==> act == 0u8,
{
    if hard != u64::MAX && secs >= hard {
        2
    } else if soft != u64::MAX && secs >= soft {
        1
    } else {
        0
    }
}

pub const fn rr_tick_step(left: u32, cur_rt: i32, rq_rt: i32, rr_q: u32) -> (out: (u32, bool, bool))
    ensures
        left > 1u32 ==> (out.0 == left - 1u32 && !out.1 && !out.2),
        left <= 1u32 ==> (out.0 == rr_q && out.1 == (rq_rt >= cur_rt) && out.2 == out.1),
{
    if left <= 1 {
        let rotate = rq_rt >= cur_rt;
        (rr_q, rotate, rotate)
    } else {
        (left - 1, false, false)
    }
}

pub const fn dl_next_or_default(is_idle: bool, cls: u8, dl_throttled: bool, dl_abs_deadline: u64) -> (dl: u64)
    ensures
        (!is_idle && cls == SCHED_CLASS_DL && !dl_throttled) ==> dl == dl_abs_deadline,
        (is_idle || cls != SCHED_CLASS_DL || dl_throttled) ==> dl == u64::MAX,
{
    if !is_idle && cls == SCHED_CLASS_DL && !dl_throttled {
        dl_abs_deadline
    } else {
        u64::MAX
    }
}

pub const fn effective_task_mask(eff: u64, base: u64, online: u64) -> (mask: u64) {
    if (eff & online) != 0 { eff } else { base }
}

exec static SCHED_AUTOGROUP_ENABLED: sync::hooks::AtomicU32Cell =
    sync::hooks::AtomicU32Cell::new(1);

/// Read `/proc/sys/kernel/sched_autogroup_enabled`.
pub fn sysctl_sched_autogroup_read() -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, SCHED_AUTOGROUP_ENABLED.load() as u64);
    s.push('\n');
    s
}

pub type Mutex<T> = sync::mutex::Mutex<T>;

pub trait TaskClosure: Send {
    fn call_mut(&mut self);
}

struct FnTaskClosure<F: FnOnce() + Send + 'static> {
    f: Option<F>,
}

impl<F: FnOnce() + Send + 'static> FnTaskClosure<F> {
    #[verifier::type_invariant]
    closed spec fn wf(&self) -> bool {
        self.f.is_some() ==> self.f.unwrap().requires(())
    }
}

impl<F: FnOnce() + Send + 'static> TaskClosure for FnTaskClosure<F> {
    fn call_mut(&mut self) {
        proof {
            use_type_invariant(&*self);
        }
        if let Some(f) = self.f.take() {
            f();
        }
    }
}

pub fn box_task_closure<F: FnOnce() + Send + 'static>(f: F) -> (c: Box<dyn TaskClosure>)
    requires
        f.requires(()),
{
    let b: Box<FnTaskClosure<F>> = Box::new(FnTaskClosure { f: Some(f) });
    b as Box<dyn TaskClosure>
}

pub(crate) enum ArchSchedOp<'a> {
    StackCanaryWrite { stack: u64 },
    StackCanaryCheck { stack: u64 },
    ThreadFpAlloc,
    ThreadFpFree { addr: u64 },
    ThreadFpSave { addr: u64 },
    ThreadFpLoad { addr: u64 },
    ThreadFpSnapshot { addr: u64, out: &'a mut [u128; 33] },
    ThreadFpRestore { addr: u64, vals: &'a [u128; 33] },
    ZeroPagePa,
    EmptyTablePa,
    CurrentId,
    CurrentRef { out: &'a mut Option<&'static Task> },
    TryCurrentRef { out: &'a mut Option<&'static Task> },
    CurrentArc { out: &'a mut Option<Arc<Task>> },
    TaskInitKernel { task: &'a Task, stack: u64, closure: Box<dyn TaskClosure> },
    TaskInitUser { task: &'a Task, stack: u64, regs: &'a uapi::PtRegs, th: Arc<crate::process::Thread> },
    TaskUserFrame { stack: u64, out: &'a mut Option<*mut uapi::PtRegs> },
    CpuIdleGet { cpu: usize, out: &'a mut Option<Arc<Task>> },
    CpuIdleSet { cpu: usize, t: Arc<Task> },
    CpuCurrentGet { cpu: usize, out: &'a mut Option<Arc<Task>> },
    CpuCurrentSet { cpu: usize, t: Arc<Task> },
    TaskIntoRaw { t: Arc<Task> },
    TaskFromRawCheck { raw: usize, last_addr: u64, out: &'a mut Option<Arc<Task>> },
    TaskAsPtr { t: &'a Arc<Task> },
    TaskPtrAddr { p: *const Task },
    CpuSwitchRaw { prev: u64, next: u64, out: &'a mut u64 },
    CurPreemptAdd,
    CurPreemptSub,
    CurPreemptGet,
    CompilerFenceSeqCst,
    HeldAlloc,
    HeldFree { addr: u64 },
    CurHeldLocksCount,
    CurHeldPush { class: u32, kind: sync::lockdep::Kind, instance: usize },
    CurHeldPushIfEmpty { class: u32, kind: sync::lockdep::Kind, instance: usize },
    CurHeldPopMatching { class: u32, instance: usize },
    CurHeldSpinlocks,
    CurHeldSnapshot { out: &'a mut HeldLocks },
    CurHeldClassesFast { out: &'a mut [u32; 8] },
    CurSpinIrqEnter { class: u32, instance: usize },
    CurSpinIrqExit { class: u32, instance: usize, flags: usize },
    CurSpinEnter { class: u32, instance: usize },
    CurSpinExit { class: u32, instance: usize },
    CurMutexEnter { class: u32, instance: usize },
    CurMutexExit { class: u32, instance: usize },
    ThreadAsPtr { th: &'a Arc<crate::process::Thread> },
    ProcessAsPtr { p: &'a Arc<crate::process::Process> },
    CurThreadArc { out: &'a mut Option<Arc<crate::process::Thread>> },
    CurProcessArc { out: &'a mut Option<Arc<crate::process::Process>> },
    CurMmId,
    CurFileGet { fd: i32, out: &'a mut Option<Result<sync::shared::Shared<crate::process::File>, i32>> },
    CurPipeWrite1 { fd: i32, ch: u8, out: &'a mut Option<Result<usize, i32>> },
    CurPipeRead1 { fd: i32, ubuf: u64, out: &'a mut (Option<Result<usize, i32>>, Option<(Arc<crate::process::Pipe>, bool)>) },
    CurFilesFast { out: &'a mut Option<sync::shared::Shared<crate::process::FilesTable>> },
    CurCwd { out: &'a mut Option<vfs::Loc> },
    CurRlimitAs,
    CurRlimitFsize,
    CurRlimitNofile,
    CurPid,
    CurUmask,
    /// The running task and its user thread, if any. The credential reads
    /// (current_cred_*_fast(), perm::current()) are safe code over these.
    CurTaskThreadRef { task: &'a mut Option<&'static Task>, thread: &'a mut Option<&'static crate::process::Thread> },
    CurIsInitMntNs,
    CurCanWalkSameFs,
    CurCgV2Raw,
    CurSyscallEnter { nr: u64, a0: u64, a1: u64, sp: u64, pc: u64 },
    CurSyscallExit,
    CurAccountIo { is_write: bool, bytes: u64 },
    CurUserSwitch { out_fp: &'a mut u64, out_tpidr: &'a mut u64, out_pac: &'a mut [u64; 10], out_pac_id: &'a mut u64, out_has_pac: &'a mut bool, out_mm_ttbr0: &'a mut u64 },
    PrevUserSwitchOut { prev: &'a Task, voluntary: bool },
    CopyFramePage { dst: *mut u8, src: *const u8 },
    ZeroFramePage { dst: *mut u8 },
    #[cfg(verus_keep_ghost)]
    SlicePtrAddr { s: &'a [u8] },
    CurSyscallFastFlags,
    CurStimeTick { delta_ns: u64 },
    InitVfsSet { v: Arc<vfs::Vfs> },
    InitVfsGet { out: &'a mut Option<Arc<vfs::Vfs>> },
    InitVfsRef { out: &'a mut Option<&'static vfs::Vfs> },
    ReadPtRegs { frame: *mut uapi::PtRegs, out: &'a mut uapi::PtRegs },
    WritePtRegs { frame: *mut uapi::PtRegs, regs: &'a uapi::PtRegs },
    StartUser { frame: *mut uapi::PtRegs },
    VectorTableAddr,
    HotplugCpuOffPark { cpu: usize, hvc: bool },
    SmpPrepareBootParams,
    SmpCpuUpPrepare { cpu: usize, stack_top: u64 },
    BootFdtBlob { dtb_va: u64, out_blob: &'a mut Option<&'static [u8]>, out_total: &'a mut usize },
    BootBytesToStr { b: &'static [u8], out: &'a mut Option<&'static str> },
    BootRustStartAddr,
    ChaCha20Neon4x { state: &'a [u32; 16], out: &'a mut [u8], off: usize },
    AesCeBlock { rk: &'a [u32], rounds: u32, enc: bool, blk: &'a mut [u8; 16] },
    Sha256CeBlocks { state: &'a mut [u32; 8], data: &'a [u8], off: usize, nblocks: usize },
    CsumPartial { init: u32, data: &'a [u8] },
    KernelPacStatus,
    BootLoadPa,
}

#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn arch_sched_op<'a>(op: ArchSchedOp<'a>) -> u64 {
    #[repr(C, align(4096))]
    struct ZeroAligned([u8; 4096]);
    static ZERO_PAGE_BUF: ZeroAligned = ZeroAligned([0u8; 4096]);
    static EMPTY_TABLE_BUF: ZeroAligned = ZeroAligned([0u8; 4096]);
    static mut CPU_CURRENT: [Option<Arc<Task>>; MAX_CPUS] = [const { None }; MAX_CPUS];
    static mut CPU_IDLE: [Option<Arc<Task>>; MAX_CPUS] = [const { None }; MAX_CPUS];
    static mut BOOT_HELD: [HeldLocks; MAX_CPUS] = [const { HeldLocks::new() }; MAX_CPUS];
    static mut INIT_VFS_CACHE: Option<Arc<vfs::Vfs>> = None;

    // SAFETY: Single consolidated TCB boundary for arm64 context switching,
    // FPSIMD state, task/per-CPU pointer slots, exception vectors, and SMP secondary boot.
    unsafe {
        let res: u64 = match op {
            ArchSchedOp::StackCanaryWrite { stack } => {
                (stack as *mut u64).write_volatile(STACK_END_MAGIC);
                0
            }
            ArchSchedOp::StackCanaryCheck { stack } => {
                if (stack as *const u64).read_volatile() == STACK_END_MAGIC { 1 } else { 0 }
            }
            ArchSchedOp::ThreadFpAlloc => {
                alloc::boxed::Box::into_raw(alloc::boxed::Box::new([0u128; 33])) as u64
            }
            ArchSchedOp::ThreadFpFree { addr } => {
                if addr != 0 {
                    let _ = alloc::boxed::Box::from_raw(addr as *mut [u128; 33]);
                }
                0
            }
            ArchSchedOp::ThreadFpSave { addr } => {
                if addr != 0 {
                    fpsimd_save(addr as *mut u128);
                }
                0
            }
            ArchSchedOp::ThreadFpLoad { addr } => {
                if addr != 0 {
                    fpsimd_load(addr as *const u128);
                }
                0
            }
            ArchSchedOp::ThreadFpSnapshot { addr, out } => {
                if addr != 0 {
                    *out = *(addr as *const [u128; 33]);
                } else {
                    *out = [0u128; 33];
                }
                0
            }
            ArchSchedOp::ThreadFpRestore { addr, vals } => {
                if addr != 0 {
                    *(addr as *mut [u128; 33]) = *vals;
                }
                0
            }
            ArchSchedOp::ZeroPagePa => crate::memory::v2p((&ZERO_PAGE_BUF.0) as *const [u8; 4096] as u64),
            ArchSchedOp::EmptyTablePa => crate::memory::v2p((&EMPTY_TABLE_BUF.0) as *const [u8; 4096] as u64),
            ArchSchedOp::CurrentId => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if p.is_null() { 0 } else { (*p).id }
            }
            ArchSchedOp::CurrentRef { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                assert!(!p.is_null(), "current before the scheduler");
                *out = Some(&*p);
                0
            }
            ArchSchedOp::TryCurrentRef { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                *out = if p.is_null() { None } else { Some(&*p) };
                0
            }
            ArchSchedOp::CurrentArc { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                Arc::increment_strong_count(p);
                *out = Some(Arc::from_raw(p));
                0
            }
            ArchSchedOp::TaskInitKernel { task, stack, closure } => {
                task.ctx.sp.store(stack + STACK_SIZE as u64);
                task.ctx.pc.store(ret_from_kthread as usize as u64);
                *task.entry.lock_irqsave() = Some(closure);
                0
            }
            ArchSchedOp::TaskInitUser { task, stack, regs, th } => {
                let frame = (stack + STACK_SIZE as u64 - core::mem::size_of::<uapi::PtRegs>() as u64) as *mut uapi::PtRegs;
                frame.write(*regs);
                task.ctx.sp.store(frame as u64);
                task.ctx.pc.store(ret_from_fork_user as usize as u64);
                let ptr = Arc::as_ptr(&th) as usize as u64;
                task.pid_fast.store(th.process.pid);
                task.thread_ptr.store(ptr);
                *task.thread.lock_irqsave() = Some(th);
                0
            }
            ArchSchedOp::TaskUserFrame { stack, out } => {
                *out = Some((stack + STACK_SIZE as u64 - core::mem::size_of::<uapi::PtRegs>() as u64) as *mut uapi::PtRegs);
                0
            }
            ArchSchedOp::CpuIdleGet { cpu, out } => {
                let slots = &raw const CPU_IDLE;
                *out = (*slots)[cpu].clone();
                0
            }
            ArchSchedOp::CpuIdleSet { cpu, t } => {
                let slots = &raw mut CPU_IDLE;
                (*slots)[cpu] = Some(t);
                0
            }
            ArchSchedOp::CpuCurrentGet { cpu, out } => {
                let slots = &raw const CPU_CURRENT;
                *out = (*slots)[cpu].clone();
                0
            }
            ArchSchedOp::CpuCurrentSet { cpu, t } => {
                let slots = &raw mut CPU_CURRENT;
                (*slots)[cpu] = Some(t);
                0
            }
            ArchSchedOp::TaskIntoRaw { t } => Arc::into_raw(t) as usize as u64,
            ArchSchedOp::TaskFromRawCheck { raw, last_addr, out } => {
                let prev = Arc::from_raw(raw as *const Task);
                debug_assert!(core::ptr::eq(Arc::as_ptr(&prev), last_addr as *const Task));
                *out = Some(prev);
                0
            }
            ArchSchedOp::TaskAsPtr { t } => Arc::as_ptr(t) as usize as u64,
            ArchSchedOp::TaskPtrAddr { p } => p as usize as u64,
            ArchSchedOp::CpuSwitchRaw { prev, next, out } => {
                let last = cpu_switch_to(prev as *const Task as *const u8, next as *const Task as *const u8);
                *out = last as usize as u64;
                0
            }
            ArchSchedOp::CurPreemptAdd => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if p.is_null() {
                    let _ = CPUS.this().preempt.fetch_add(1);
                } else {
                    let cur = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(cur.wrapping_add(1));
                }
                0
            }
            ArchSchedOp::CurPreemptSub => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if p.is_null() {
                    CPUS.this().preempt.fetch_sub(1) as u64
                } else {
                    let prev = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(prev.wrapping_sub(1));
                    prev as u64
                }
            }
            ArchSchedOp::CurPreemptGet => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if p.is_null() {
                    CPUS.this().preempt.load_relaxed() as u64
                } else {
                    (*p).preempt.load_relaxed() as u64
                }
            }
            ArchSchedOp::CompilerFenceSeqCst => {
                core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                0
            }
            ArchSchedOp::HeldAlloc => {
                alloc::boxed::Box::into_raw(alloc::boxed::Box::new(HeldLocks::new())) as u64
            }
            ArchSchedOp::HeldFree { addr } => {
                if addr != 0 {
                    let _ = alloc::boxed::Box::from_raw(addr as *mut HeldLocks);
                }
                0
            }
            ArchSchedOp::CurHeldLocksCount => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &*((*p).held_addr as *const HeldLocks)
                    } else {
                        let boot_arr = &raw const BOOT_HELD;
                        &(*boot_arr)[this_cpu()]
                    };
                    let r = held.n as u64;
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw const BOOT_HELD;
                    let r = (*boot_arr)[this_cpu()].n as u64;
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::CurHeldPush { class, kind, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &mut *((*p).held_addr as *mut HeldLocks)
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        &mut (*boot_arr)[this_cpu()]
                    };
                    let r = usize::from(held.push(sync::lockdep::Held { class, kind, instance })) as u64;
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw mut BOOT_HELD;
                    let r = usize::from((*boot_arr)[this_cpu()].push(sync::lockdep::Held { class, kind, instance })) as u64;
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::CurHeldPushIfEmpty { class, kind, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &mut *((*p).held_addr as *mut HeldLocks)
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        &mut (*boot_arr)[this_cpu()]
                    };
                    let r = if held.n == 0 {
                        held.held[0] = sync::lockdep::Held { class, kind, instance };
                        held.n = 1;
                        0
                    } else {
                        held.n as u64
                    };
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw mut BOOT_HELD;
                    let held = &mut (*boot_arr)[this_cpu()];
                    let r = if held.n == 0 {
                        held.held[0] = sync::lockdep::Held { class, kind, instance };
                        held.n = 1;
                        0
                    } else {
                        held.n as u64
                    };
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::CurHeldPopMatching { class, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &mut *((*p).held_addr as *mut HeldLocks)
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        &mut (*boot_arr)[this_cpu()]
                    };
                    let n = held.n;
                    let r = if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else {
                        usize::from(held.pop_matching(class, instance)) as u64
                    };
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw mut BOOT_HELD;
                    let held = &mut (*boot_arr)[this_cpu()];
                    let n = held.n;
                    let r = if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else {
                        usize::from(held.pop_matching(class, instance)) as u64
                    };
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::CurHeldSpinlocks => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &*((*p).held_addr as *const HeldLocks)
                    } else {
                        let boot_arr = &raw const BOOT_HELD;
                        &(*boot_arr)[this_cpu()]
                    };
                    let r = held.spinlocks() as u64;
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw const BOOT_HELD;
                    let r = (*boot_arr)[this_cpu()].spinlocks() as u64;
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::CurHeldSnapshot { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &*((*p).held_addr as *const HeldLocks)
                    } else {
                        let boot_arr = &raw const BOOT_HELD;
                        &(*boot_arr)[this_cpu()]
                    };
                    let cnt = held.n.min(sync::lockdep::MAX_HELD);
                    out.n = held.n;
                    let mut i = 0;
                    while i < cnt {
                        out.held[i] = held.held[i];
                        i += 1;
                    }
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    0
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw const BOOT_HELD;
                    let held = &(*boot_arr)[this_cpu()];
                    let cnt = held.n.min(sync::lockdep::MAX_HELD);
                    out.n = held.n;
                    let mut i = 0;
                    while i < cnt {
                        out.held[i] = held.held[i];
                        i += 1;
                    }
                    irq_restore(flags);
                    0
                }
            }
            ArchSchedOp::CurHeldClassesFast { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &*((*p).held_addr as *const HeldLocks)
                    } else {
                        let boot_arr = &raw const BOOT_HELD;
                        &(*boot_arr)[this_cpu()]
                    };
                    let r = if held.n <= 8 {
                        let mut i = 0;
                        while i < held.n {
                            (*out)[i] = held.held[i].class;
                            i += 1;
                        }
                        held.n as u64
                    } else {
                        usize::MAX as u64
                    };
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw const BOOT_HELD;
                    let held = &(*boot_arr)[this_cpu()];
                    let r = if held.n <= 8 {
                        let mut i = 0;
                        while i < held.n {
                            (*out)[i] = held.held[i].class;
                            i += 1;
                        }
                        held.n as u64
                    } else {
                        usize::MAX as u64
                    };
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::CurSpinIrqEnter { class, instance } => {
                let flags = irq_save() as usize;
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                let was_masked = (flags & (crate::sysreg::DAIF_I_BIT as usize)) != 0;
                if !p.is_null() {
                    let cur = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(cur.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    if class == 0 {
                        (flags & 0xffffusize) as u64
                    } else {
                        let ha = (*p).held_addr;
                        let held = if ha != 0 && (!was_masked || CPUS.this().in_irq.load_relaxed() == 0) {
                            &mut *(ha as *mut HeldLocks)
                        } else {
                            let boot_arr = &raw mut BOOT_HELD;
                            &mut (*boot_arr)[this_cpu()]
                        };
                        if held.n == 0 {
                            held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Spin, instance };
                            held.n = 1;
                            (flags & 0xffffusize) as u64
                        } else {
                            ((flags & 0xffffusize) | 0x1_0000usize) as u64
                        }
                    }
                } else {
                    let _ = CPUS.this().preempt.fetch_add(1);
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    if class == 0 {
                        (flags & 0xffffusize) as u64
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        let held = &mut (*boot_arr)[this_cpu()];
                        if held.n == 0 {
                            held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Spin, instance };
                            held.n = 1;
                            (flags & 0xffffusize) as u64
                        } else {
                            ((flags & 0xffffusize) | 0x1_0000usize) as u64
                        }
                    }
                }
            }
            ArchSchedOp::CurSpinIrqExit { class, instance, flags } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                let was_masked = (flags & (crate::sysreg::DAIF_I_BIT as usize)) != 0;
                let pop_ok: u64 = if class == 0 {
                    1
                } else {
                    let held = if !p.is_null() && (*p).held_addr != 0 && (!was_masked || CPUS.this().in_irq.load_relaxed() == 0) {
                        &mut *((*p).held_addr as *mut HeldLocks)
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        &mut (*boot_arr)[this_cpu()]
                    };
                    let n = held.n;
                    if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else if held.pop_matching(class, instance) {
                        1
                    } else {
                        0
                    }
                };
                core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                let prev = if !p.is_null() {
                    let pr = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pr.wrapping_sub(1));
                    pr
                } else {
                    CPUS.this().preempt.fetch_sub(1)
                };
                irq_restore(flags as u64);
                let need_check: u64 = if prev == 1 && !was_masked && STARTED.load_relaxed() {
                    let c = CPUS.this();
                    if c.need_resched.load_relaxed() && c.in_irq.load_relaxed() == 0 { 2 } else { 0 }
                } else {
                    0
                };
                pop_ok | need_check
            }
            ArchSchedOp::CurSpinEnter { class, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let cur = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(cur.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    if class == 0 {
                        0
                    } else {
                        let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                        let ha = (*p).held_addr;
                        if ha != 0 && !in_irq {
                            let held = &mut *(ha as *mut HeldLocks);
                            if held.n == 0 {
                                held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Spin, instance };
                                held.n = 1;
                                0
                            } else {
                                1
                            }
                        } else {
                            let flags = irq_save();
                            let boot_arr = &raw mut BOOT_HELD;
                            let held = &mut (*boot_arr)[this_cpu()];
                            let r = if held.n == 0 {
                                held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Spin, instance };
                                held.n = 1;
                                0
                            } else {
                                1
                            };
                            irq_restore(flags);
                            r
                        }
                    }
                } else {
                    let _ = CPUS.this().preempt.fetch_add(1);
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    if class == 0 {
                        0
                    } else {
                        let flags = irq_save();
                        let boot_arr = &raw mut BOOT_HELD;
                        let held = &mut (*boot_arr)[this_cpu()];
                        let r = if held.n == 0 {
                            held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Spin, instance };
                            held.n = 1;
                            0
                        } else {
                            1
                        };
                        irq_restore(flags);
                        r
                    }
                }
            }
            ArchSchedOp::CurSpinExit { class, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                let c = CPUS.this();
                let in_irq = c.in_irq.load_relaxed() != 0;
                let pop_ok: u64 = if class == 0 {
                    1
                } else if !p.is_null() && (*p).held_addr != 0 && !in_irq {
                    let held = &mut *((*p).held_addr as *mut HeldLocks);
                    let n = held.n;
                    if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else if held.pop_matching(class, instance) {
                        1
                    } else {
                        0
                    }
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw mut BOOT_HELD;
                    let held = &mut (*boot_arr)[this_cpu()];
                    let n = held.n;
                    let r = if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else if held.pop_matching(class, instance) {
                        1
                    } else {
                        0
                    };
                    irq_restore(flags);
                    r
                };
                core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                let prev = if !p.is_null() {
                    let pr = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pr.wrapping_sub(1));
                    pr
                } else {
                    c.preempt.fetch_sub(1)
                };
                let need_check: u64 = if prev == 1 && !in_irq && STARTED.load_relaxed()
                    && c.need_resched.load_relaxed() && !irqs_disabled()
                {
                    2
                } else {
                    0
                };
                pop_ok | need_check
            }
            ArchSchedOp::CurMutexEnter { class, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                let irqs_off = irqs_disabled();
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = irqs_off && CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &mut *((*p).held_addr as *mut HeldLocks)
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        &mut (*boot_arr)[this_cpu()]
                    };
                    let ret: u64 = if pre == 0 && !irqs_off && held.n == 0 {
                        held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Mutex, instance };
                        held.n = 1;
                        0
                    } else {
                        let spins = held.spinlocks();
                        let mut r: u64 = if spins > 0 || pre > 0 || irqs_off {
                            2u64 | ((spins as u64) << 8)
                        } else {
                            0
                        };
                        if held.n == 0 {
                            held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Mutex, instance };
                            held.n = 1;
                        } else {
                            r |= 1;
                        }
                        r
                    };
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    ret
                } else {
                    let flags = irq_save();
                    let pre = CPUS.this().preempt.load_relaxed();
                    let boot_arr = &raw mut BOOT_HELD;
                    let held = &mut (*boot_arr)[this_cpu()];
                    let ret: u64 = if pre == 0 && !irqs_off && held.n == 0 {
                        held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Mutex, instance };
                        held.n = 1;
                        0
                    } else {
                        let spins = held.spinlocks();
                        let mut r: u64 = if spins > 0 || pre > 0 || irqs_off {
                            2u64 | ((spins as u64) << 8)
                        } else {
                            0
                        };
                        if held.n == 0 {
                            held.held[0] = sync::lockdep::Held { class, kind: sync::lockdep::Kind::Mutex, instance };
                            held.n = 1;
                        } else {
                            r |= 1;
                        }
                        r
                    };
                    irq_restore(flags);
                    ret
                }
            }
            ArchSchedOp::CurMutexExit { class, instance } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() && (*p).held_addr != 0 {
                    let pre = (*p).preempt.load_relaxed();
                    (*p).preempt.store_relaxed(pre.wrapping_add(1));
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    let in_irq = CPUS.this().in_irq.load_relaxed() != 0;
                    let held = if !in_irq {
                        &mut *((*p).held_addr as *mut HeldLocks)
                    } else {
                        let boot_arr = &raw mut BOOT_HELD;
                        &mut (*boot_arr)[this_cpu()]
                    };
                    let n = held.n;
                    let r = if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else if held.pop_matching(class, instance) {
                        1
                    } else {
                        0
                    };
                    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
                    (*p).preempt.store_relaxed(pre);
                    r
                } else {
                    let flags = irq_save();
                    let boot_arr = &raw mut BOOT_HELD;
                    let held = &mut (*boot_arr)[this_cpu()];
                    let n = held.n;
                    let r = if n > 0 && held.held[n - 1].class == class && held.held[n - 1].instance == instance {
                        held.n = n - 1;
                        1
                    } else if held.pop_matching(class, instance) {
                        1
                    } else {
                        0
                    };
                    irq_restore(flags);
                    r
                }
            }
            ArchSchedOp::ThreadAsPtr { th } => Arc::as_ptr(th) as usize as u64,
            ArchSchedOp::ProcessAsPtr { p } => Arc::as_ptr(p) as usize as u64,
            ArchSchedOp::CurThreadArc { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        Arc::increment_strong_count(tp);
                        *out = Some(Arc::from_raw(tp));
                        return 1;
                    }
                }
                0
            }
            ArchSchedOp::CurProcessArc { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        *out = Some((*tp).process.clone());
                        return 1;
                    }
                    if (*p).override_cred_active.load() {
                        let op = (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process;
                        if !op.is_null() {
                            Arc::increment_strong_count(op);
                            *out = Some(Arc::from_raw(op));
                            return 1;
                        }
                    }
                }
                0
            }
            ArchSchedOp::CurMmId => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).mm_id.load_relaxed();
                    }
                }
                0
            }
            ArchSchedOp::CurFileGet { fd, out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let pr = &(*tp).process;
                        if !pr.files_unshared.load_relaxed() && !(*tp).has_files_override.load_relaxed() {
                            *out = Some(pr.files_init.get_fd(fd));
                            return 1;
                        }
                    }
                }
                0
            }
            ArchSchedOp::CurPipeWrite1 { fd, ch, out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let pr = &(*tp).process;
                        if !pr.files_unshared.load_relaxed() && !(*tp).has_files_override.load_relaxed() {
                            *out = pr.files_init.try_pipe_write_1byte(fd, ch);
                            return 1;
                        }
                    }
                }
                0
            }
            ArchSchedOp::CurPipeRead1 { fd, ubuf, out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let pr = &(*tp).process;
                        if !pr.files_unshared.load_relaxed() && !(*tp).has_files_override.load_relaxed() {
                            *out = pr.files_init.try_pipe_read_1byte(fd, ubuf);
                            return 1;
                        }
                    }
                }
                0
            }
            ArchSchedOp::CurCwd { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        *out = Some((*pr_ptr).fs.lock_irqsave().cwd);
                        return 1;
                    }
                }
                0
            }
            ArchSchedOp::CurRlimitAs => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).rlimit_as.load_relaxed();
                    }
                }
                u64::MAX
            }
            ArchSchedOp::CurRlimitFsize => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).rlimit_fsize.load_relaxed();
                    }
                }
                u64::MAX
            }
            ArchSchedOp::CopyFramePage { dst, src } => {
                __copy_page_fast(dst, src);
                0
            }
            ArchSchedOp::ZeroFramePage { dst } => {
                __zero_page_zva(dst);
                0
            }
            #[cfg(verus_keep_ghost)]
            ArchSchedOp::SlicePtrAddr { s } => s.as_ptr() as usize as u64,
            ArchSchedOp::CurSyscallFastFlags => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if p.is_null() {
                    0
                } else {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if tp.is_null() {
                        0
                    } else {
                        let th = &*tp;
                        let pr = &th.process;
                        let mut bits: u64 = (pr.pid as u64) << 32;
                        if th.ptracer_pid.load_relaxed() != 0 {
                            bits |= SFLAG_PTRACED;
                        }
                        if th.seccomp_mode.load_relaxed() != 0 {
                            bits |= SFLAG_SECCOMP;
                        }
                        let own_p = th.pending.load_relaxed();
                        let sh_p = pr.pending.load_relaxed();
                        if ((own_p | sh_p) != 0 && crate::signal::deliverable_nonzero(own_p, sh_p, th.sigmask.load_relaxed()))
                            || pr.stopped.load_relaxed()
                            || th.ptrace_stopped.load_relaxed()
                            || th.ptrace_interrupt.load_relaxed()
                        {
                            bits |= SFLAG_EXIT_WORK;
                        }
                        if (((own_p | sh_p) & (1u64 << 8)) != 0) || pr.exiting.load_relaxed() {
                            bits |= SFLAG_FATAL;
                        }
                        if pr.cg_frozen.load_relaxed() {
                            bits |= SFLAG_FROZEN;
                        }
                        if !pr.ns_is_init_pid.load_relaxed() {
                            bits |= SFLAG_NON_INIT_PID;
                        }
                        if pr.thread_count.load_relaxed() > 1 {
                            bits |= SFLAG_MULTI_THREADED;
                        }
                        bits
                    }
                }
            }
            ArchSchedOp::CurStimeTick { delta_ns } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let th = &*tp;
                        let _ = th.process.stime_ns.fetch_add(delta_ns);
                    }
                }
                0
            }
            ArchSchedOp::CurFilesFast { out } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let pr = &(*tp).process;
                        if !pr.files_unshared.load_relaxed() && !(*tp).has_files_override.load_relaxed() {
                            *out = Some(pr.files_init.clone());
                            return 1;
                        }
                    }
                }
                0
            }
            ArchSchedOp::CurRlimitNofile => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).rlimit_nofile.load_relaxed();
                    }
                }
                crate::process::NOFILE as u64
            }
            ArchSchedOp::CurPid => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).pid as u64;
                    }
                }
                0
            }
            ArchSchedOp::CurUmask => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).umask.load_relaxed() as u64;
                    }
                }
                0o022
            }
            ArchSchedOp::CurTaskThreadRef { task, thread } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                *task = None;
                *thread = None;
                if !p.is_null() {
                    *task = Some(&*p);
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() { *thread = Some(&*tp); }
                }
                0
            }
            ArchSchedOp::CurIsInitMntNs => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return if (*pr_ptr).ns_is_init_mnt.load_relaxed() { 1 } else { 0 };
                    }
                }
                if crate::nsproxy::NON_INIT_MNT_NS.load_relaxed() == 0 { 1 } else { 0 }
            }
            ArchSchedOp::CurCanWalkSameFs => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        let pr = &*pr_ptr;
                        return if !pr.has_chroot.load_relaxed() && pr.ns_is_init_mnt.load_relaxed() { 1 } else { 0 };
                    }
                }
                0
            }
            ArchSchedOp::CurCgV2Raw => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    let pr_ptr: *const crate::process::Process = if !tp.is_null() {
                        (&*(*tp).process) as *const crate::process::Process
                    } else if (*p).override_cred_active.load() {
                        (*p).override_proc_ptr.load_relaxed() as *const crate::process::Process
                    } else {
                        core::ptr::null()
                    };
                    if !pr_ptr.is_null() {
                        return (*pr_ptr).cg_v2_raw.load_relaxed();
                    }
                }
                0
            }
            ArchSchedOp::CurSyscallEnter { nr, a0, a1, sp, pc } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let th = &*tp;
                        th.cur_syscall_a0.store_relaxed(a0);
                        th.cur_syscall_a1.store_relaxed(a1);
                        th.cur_syscall_sp.store_relaxed(sp);
                        th.cur_syscall_pc.store_relaxed(pc);
                        th.cur_syscall_nr.store_relaxed(nr);
                    }
                }
                0
            }
            ArchSchedOp::CurSyscallExit => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        (*tp).cur_syscall_nr.store_relaxed(u64::MAX);
                    }
                }
                0
            }
            ArchSchedOp::CurAccountIo { is_write, bytes } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let th = &*tp;
                        if is_write {
                            th.wchar.store_relaxed(th.wchar.load_relaxed().wrapping_add(bytes));
                            th.syscw.store_relaxed(th.syscw.load_relaxed().wrapping_add(1));
                        } else {
                            th.rchar.store_relaxed(th.rchar.load_relaxed().wrapping_add(bytes));
                            th.syscr.store_relaxed(th.syscr.load_relaxed().wrapping_add(1));
                        }
                    }
                }
                0
            }
            ArchSchedOp::CurUserSwitch { out_fp, out_tpidr, out_pac, out_pac_id, out_has_pac, out_mm_ttbr0 } => {
                let p = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSpEl0, 0) as *const Task;
                if !p.is_null() {
                    let tp = (*p).thread_ptr.load_relaxed() as *const crate::process::Thread;
                    if !tp.is_null() {
                        let th = &*tp;
                        *out_fp = th.fp_addr;
                        *out_tpidr = th.tpidr.load_relaxed();
                        *out_mm_ttbr0 = th.process.mm_ttbr0.load_relaxed();
                        let pac_on = crate::boot::KERNEL_PAC_STATE.active != 0;
                        if pac_on {
                            let pac_id = th.pac_key_id.load_relaxed();
                            *out_pac_id = pac_id;
                            let cpu_cur = crate::percpu::this_cpu();
                            let need_pac = pac_id == 0
                                || cpu_cur >= MAX_CPUS
                                || CPU_ACTIVE_PAC_ID[cpu_cur].load_relaxed() != pac_id;
                            *out_has_pac = need_pac;
                            if need_pac {
                                let mut ki: usize = 0;
                                while ki < 10 {
                                    (*out_pac)[ki] = th.pac_keys[ki].load_relaxed();
                                    ki += 1;
                                }
                            }
                        } else {
                            *out_has_pac = false;
                        }
                        return 1;
                    }
                }
                0
            }
            ArchSchedOp::PrevUserSwitchOut { prev, voluntary } => {
                let tp = prev.thread_ptr.load_relaxed() as *const crate::process::Thread;
                if !tp.is_null() {
                    let th = &*tp;
                    if voluntary {
                        th.process.nvcsw.fetch_add_relaxed(1);
                    } else {
                        th.process.nivcsw.fetch_add_relaxed(1);
                    }
                    let fp = th.fp_addr;
                    if fp != 0 {
                        fpsimd_save(fp as *mut u128);
                    }
                    th.tpidr.store_relaxed(read_tpidr_el0());
                }
                0
            }
            ArchSchedOp::InitVfsSet { v } => {
                let slot = &raw mut INIT_VFS_CACHE;
                *slot = Some(v);
                0
            }
            ArchSchedOp::InitVfsGet { out } => {
                let slot = &raw const INIT_VFS_CACHE;
                *out = (*slot).clone();
                0
            }
            ArchSchedOp::InitVfsRef { out } => {
                let slot = &raw const INIT_VFS_CACHE;
                *out = match &*slot {
                    Some(v) => Some(&**v),
                    None => None,
                };
                0
            }
            ArchSchedOp::ReadPtRegs { frame, out } => {
                *out = *frame;
                0
            }
            ArchSchedOp::WritePtRegs { frame, regs } => {
                *frame = *regs;
                0
            }
            ArchSchedOp::StartUser { frame } => start_user(frame),
            ArchSchedOp::VectorTableAddr => &vector_table as *const u8 as u64,
            ArchSchedOp::HotplugCpuOffPark { cpu, hvc } => {
                if cpu < MAX_CPUS {
                    let state_ptr = (&crate::hotplug::STATE[cpu]) as *const sync::hooks::AtomicUsizeCell as u64;
                    let off_ptr = (&crate::hotplug::OFF_RESULT[cpu]) as *const sync::hooks::AtomicI64Cell as u64;
                    let ret_ptr = (&crate::hotplug::CPU_OFF_RETURNED) as *const sync::hooks::AtomicUsizeCell as u64;
                    let res_ptr = (&crate::hotplug::CPU_OFF_RESUMED) as *const sync::hooks::AtomicUsizeCell as u64;
                    hotplug_cpu_off_park(cpu, if hvc { 1 } else { 0 }, state_ptr, off_ptr, ret_ptr, res_ptr, (&raw const crate::smp::SECONDARY_BOOT.park) as u64)
                }
                0
            }
            ArchSchedOp::SmpPrepareBootParams => {
                let b = &raw mut crate::smp::SECONDARY_BOOT;
                (*b).mair = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadMairEl1, 0);
                (*b).tcr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadTcrEl1, 0);
                (*b).ttbr0 = crate::mmu::boot_root_pa();
                (*b).ttbr1 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadTtbr1El1, 0);
                (*b).sctlr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSctlrEl1, 0);
                (*b).vbar = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadVbarEl1, 0);
                (*b).pac_active = crate::boot::KERNEL_PAC_STATE.active;
                (*b).apia_lo = crate::boot::KERNEL_PAC_STATE.key[0];
                (*b).apia_hi = crate::boot::KERNEL_PAC_STATE.key[1];
                (*b).park[0] = crate::mmu::boot_root_pa();
                (*b).park[1] = crate::memory::v2p((&raw const (*b).park[4]) as u64);
                (*b).park[2] = crate::memory::v2p(secondary_entry as usize as u64);
                (*b).park[3] = crate::memory::v2p((&raw const kexec_trampoline_start) as u64);
                0
            }
            ArchSchedOp::SmpCpuUpPrepare { cpu, stack_top } => {
                let b = &raw mut crate::smp::SECONDARY_BOOT;
                (*b).stacks[cpu] = stack_top;
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DcCvacRange(b as u64, core::mem::size_of::<crate::smp::BootParams>() as u64), 0);
                crate::memory::v2p(secondary_entry as usize as u64)
            }
            ArchSchedOp::BootFdtBlob { dtb_va, out_blob, out_total } => {
                if dtb_va != 0 {
                    let hdr = core::slice::from_raw_parts(dtb_va as *const u8, crate::FDT_MIN_HDR_SIZE);
                    let total = crate::fdt_totalsize_checked(hdr).unwrap_or_else(|| crate::be32(hdr, 4));
                    *out_total = total;
                    if crate::fdt_totalsize_checked(hdr).is_some() {
                        *out_blob = Some(core::slice::from_raw_parts(dtb_va as *const u8, total));
                    }
                }
                0
            }
            ArchSchedOp::BootBytesToStr { b, out } => {
                *out = core::str::from_utf8(b).ok();
                0
            }
            ArchSchedOp::BootRustStartAddr => rust_start as usize as u64,
            ArchSchedOp::ChaCha20Neon4x { state, out, off } => {
                if off <= out.len() && out.len() - off >= 256 {
                    __chacha20_neon_4x(state.as_ptr(), out.as_mut_ptr().add(off));
                }
                0
            }
            ArchSchedOp::AesCeBlock { rk, rounds, enc, blk } => {
                if (rounds == 10 || rounds == 12 || rounds == 14)
                    && rk.len() >= 4 * (rounds as usize + 1)
                {
                    __aes_ce_block(rk.as_ptr(), rounds, if enc { 1 } else { 0 }, blk.as_mut_ptr());
                }
                0
            }
            ArchSchedOp::Sha256CeBlocks { state, data, off, nblocks } => {
                if nblocks > 0 && off <= data.len() && (data.len() - off) / 64 >= nblocks {
                    __sha256_ce_blocks(state.as_mut_ptr(), data.as_ptr().add(off), nblocks);
                }
                0
            }
            ArchSchedOp::CsumPartial { init, data } => {
                __csum_partial_arm64(init, data.as_ptr(), data.len()) as u64
            }
            ArchSchedOp::KernelPacStatus => crate::boot::KERNEL_PAC_STATE.active,
            ArchSchedOp::BootLoadPa => crate::boot::BOOT_LOAD_PA,
        };
        extern "C" {
            fn fpsimd_save(p: *mut u128);
            fn fpsimd_load(p: *const u128);
            fn cpu_switch_to(prev: *const u8, next: *const u8) -> *const u8;
            fn ret_from_kthread();
            fn start_user(frame: *mut uapi::PtRegs) -> !;
            fn ret_from_fork_user();
            static vector_table: u8;
            fn hotplug_cpu_off_park(
                cpu: usize,
                hvc: u64,
                state_ptr: u64,
                off_res_ptr: u64,
                ret_cnt_ptr: u64,
                res_cnt_ptr: u64,
                cold_ptr: u64,
            ) -> !;
            fn secondary_entry();
            static kexec_trampoline_start: u8;
            fn rust_start();
            fn __zero_page_zva(dst: *mut u8);
            fn __copy_page_fast(dst: *mut u8, src: *const u8);
            fn __chacha20_neon_4x(state: *const u32, out: *mut u8);
            fn __aes_ce_block(rk: *const u32, rounds: u32, enc: u32, blk: *mut u8);
            fn __sha256_ce_blocks(state: *mut u32, data: *const u8, nblocks: usize);
            fn __csum_partial_arm64(init: u32, data: *const u8, len: usize) -> u32;
        }
        res
    }
}

pub fn zero_page_pa() -> u64 {
    arch_sched_op(ArchSchedOp::ZeroPagePa)
}

pub fn empty_table_pa() -> u64 {
    arch_sched_op(ArchSchedOp::EmptyTablePa)
}

pub fn read_tpidr_el0() -> u64 {
    crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadTpidrEl0, 0)
}

pub fn alloc_thread_fp() -> u64 {
    arch_sched_op(ArchSchedOp::ThreadFpAlloc)
}

pub fn free_thread_fp(addr: u64) {
    let _ = arch_sched_op(ArchSchedOp::ThreadFpFree { addr });
}

pub fn thread_fp_snapshot(t: &crate::process::Thread) -> [u128; 33] {
    let mut out = [0u128; 33];
    let _ = arch_sched_op(ArchSchedOp::ThreadFpSnapshot { addr: t.fp_addr, out: &mut out });
    out
}

pub fn thread_fp_restore(t: &crate::process::Thread, vals: &[u128; 33]) {
    let _ = arch_sched_op(ArchSchedOp::ThreadFpRestore { addr: t.fp_addr, vals });
}

exec static TASK_REG_CLASS: LockClass = LockClass::new("task_reg");
exec static TASK_REG: SpinLock<BTreeMap<u64, Arc<Task>>> = SpinLock::new(&TASK_REG_CLASS, BTreeMap::new());

pub fn register_task(t: Arc<Task>) {
    TASK_REG.lock_irqsave().insert(t.id, t);
}

pub fn unregister_task(id: u64) {
    TASK_REG.lock_irqsave().remove(&id);
}

pub fn find_task(id: u64) -> Option<Arc<Task>> {
    match TASK_REG.lock_irqsave().get(&id) {
        Some(t) => Some(t.clone()),
        None => None,
    }
}

fn stack_canary_init(stack: u64) {
    let _ = arch_sched_op(ArchSchedOp::StackCanaryWrite { stack });
}

/// Callee-saved state, the same fields and order as `struct cpu_context`.
#[repr(C)]
pub struct Context {
    x19: AtomicU64Cell, x20: AtomicU64Cell, x21: AtomicU64Cell, x22: AtomicU64Cell,
    x23: AtomicU64Cell, x24: AtomicU64Cell, x25: AtomicU64Cell, x26: AtomicU64Cell,
    x27: AtomicU64Cell, x28: AtomicU64Cell, fp: AtomicU64Cell, sp: AtomicU64Cell,
    pc: AtomicU64Cell,
}

impl Context {
    pub const fn new() -> Context {
        Context {
            x19: AtomicU64Cell::new(0), x20: AtomicU64Cell::new(0),
            x21: AtomicU64Cell::new(0), x22: AtomicU64Cell::new(0),
            x23: AtomicU64Cell::new(0), x24: AtomicU64Cell::new(0),
            x25: AtomicU64Cell::new(0), x26: AtomicU64Cell::new(0),
            x27: AtomicU64Cell::new(0), x28: AtomicU64Cell::new(0),
            fp: AtomicU64Cell::new(0), sp: AtomicU64Cell::new(0),
            pc: AtomicU64Cell::new(0),
        }
    }
}

#[repr(C)]
pub struct Task {
    pub(crate) ctx: Context, // first: cpu_switch_to addresses it as the task
    pub id: u64,
    pub name: &'static str,
    pub state: AtomicU32Cell,
    /// `preempt_count`, per task as arm64 keeps it in thread_info: a count
    /// kept per CPU is corrupted by a task that reads its CPU, is preempted
    /// and migrated, then increments the old CPU's counter.
    pub preempt: AtomicU32Cell,
    pub cpu: AtomicUsizeCell,
    pub(crate) on_cpu: AtomicBoolCell,
    pub(crate) on_rq: AtomicBoolCell,
    pub allowed: AtomicU64Cell, // CPU mask
    pub nice: AtomicI32Cell,
    pub uclamp_min: AtomicU32Cell,
    pub uclamp_max: AtomicU32Cell,
    pub pelt_util_avg: AtomicU32Cell,
    pub pelt_util_est: AtomicU32Cell,
    pub pelt_last_ns: AtomicU64Cell,
    pub pelt_period_ns: AtomicU32Cell,
    pub eas_dirty: AtomicBoolCell,
    pub adpf_boost_min: AtomicU32Cell,
    pub queued_ns: AtomicU64Cell,
    pub(crate) slice_ticks: AtomicU32Cell,
    pub policy: AtomicU32Cell,
    pub rt_prio: AtomicI32Cell,
    pub pi_prio: AtomicI32Cell,
    pub vruntime: AtomicU64Cell,
    pub yielded: AtomicBoolCell,
    pub sleep_start_ns: AtomicU64Cell,
    pub dl_runtime: AtomicU64Cell,
    pub dl_deadline: AtomicU64Cell,
    pub dl_period: AtomicU64Cell,
    pub(crate) dl_abs_deadline: AtomicU64Cell,
    pub(crate) dl_rem: AtomicU64Cell,
    pub(crate) dl_throttled: AtomicBoolCell,
    pub autogroup_id: AtomicU32Cell,
    pub autogroup_nice: AtomicI32Cell,
    pub idle: bool,
    pub(crate) stack: AtomicU64Cell, // base, 0 for the boot stacks idle tasks run on
    pub(crate) held_addr: u64,
    pub exited: AtomicBoolCell,
    pub(crate) exit_wait: WaitQueue,
    pub runtime_ns: AtomicU64Cell,
    pub switches: AtomicU64Cell,
    pub(crate) started_ns: AtomicU64Cell,
    pub cpus_run: AtomicU64Cell, // mask of CPUs this task has run on
    pub nvcsw: AtomicU64Cell,
    pub nivcsw: AtomicU64Cell,
    pub wait_on_rq_ns: AtomicU64Cell,
    pub sleep_ns: AtomicU64Cell,
    pub iowait_ns: AtomicU64Cell,
    pub nr_migrations: AtomicU64Cell,
    pub last_waker_pid: AtomicU32Cell,
    pub last_blocked_pc: AtomicU64Cell,
    pub trace_corr_id: AtomicU64Cell,
    pub futex_woken: sync::shared::Shared<AtomicBoolCell>,
    pub futex_bucket: sync::shared::Shared<AtomicUsizeCell>,
    pub(crate) entry: SpinLock<Option<Box<dyn TaskClosure>>>,
    /// Raw cached `*const Thread` while owned by `self.thread` (updated only on
    /// spawn/exec/exit with the task off-CPU or self-exiting), enabling lockless
    /// access from the running task on `SP_EL0`.
    pub(crate) thread_ptr: AtomicU64Cell,
    pub(crate) pid_fast: AtomicU32Cell,
    /// The user half, for a task that is a thread of a process (M6).
    pub(crate) thread: SpinLock<Option<Arc<crate::process::Thread>>>,
    /// Temporary credential/process override for kernel workers acting on behalf of a submitter.
    pub(crate) override_cred_active: AtomicBoolCell,
    pub(crate) override_proc_ptr: AtomicU64Cell,
    pub(crate) override_cred_uid: AtomicU32Cell,
    pub(crate) override_cred_euid: AtomicU32Cell,
    pub(crate) override_cred_fsuid: AtomicU32Cell,
    pub(crate) override_cred_gid: AtomicU32Cell,
    pub(crate) override_cred_egid: AtomicU32Cell,
    pub(crate) override_cred_fsgid: AtomicU32Cell,
    pub(crate) override_cred_userns: AtomicU32Cell,
    pub(crate) override_cred_cap_eff: AtomicU64Cell,
    pub(crate) override_state: SpinLock<CredOverrideState>,
}

pub(crate) struct CredOverrideState {
    pub proc_: Option<Arc<crate::process::Process>>,
    pub cred: Option<crate::perm::Cred>,
    pub userns: Option<Arc<crate::nsproxy::UserNs>>,
}

pub struct CredOverrideGuard {
    prev_active: bool,
    prev_proc_ptr: u64,
    prev_state: CredOverrideState,
}

impl CredOverrideGuard {
    fn drop_inner(&mut self) {
        let cur = current();
        let prev = vfs::vops::mem_replace(
            &mut self.prev_state,
            CredOverrideState { proc_: None, cred: None, userns: None },
        );
        let old = {
            let mut g = cur.override_state.lock_irqsave();
            cur.override_cred_active.store(false);
            if self.prev_active {
                if let Some(c) = prev.cred {
                    cur.override_cred_uid.store_relaxed(c.uid);
                    cur.override_cred_euid.store_relaxed(c.euid);
                    cur.override_cred_fsuid.store_relaxed(c.fsuid);
                    cur.override_cred_gid.store_relaxed(c.gid);
                    cur.override_cred_egid.store_relaxed(c.egid);
                    cur.override_cred_fsgid.store_relaxed(c.fsgid);
                    cur.override_cred_userns.store_relaxed(c.userns);
                    cur.override_cred_cap_eff.store_relaxed(c.cap_eff);
                }
                cur.override_proc_ptr.store(self.prev_proc_ptr);
                let old = vfs::vops::mem_replace(&mut *g, prev);
                cur.override_cred_active.store(true);
                old
            } else {
                cur.override_proc_ptr.store(0);
                vfs::vops::mem_replace(&mut *g, CredOverrideState { proc_: None, cred: None, userns: None })
            }
        };
        vfs::vops::drop_val(old);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for CredOverrideGuard {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

pub fn override_creds(
    proc_: Arc<crate::process::Process>,
    cred: crate::perm::Cred,
    userns: Arc<crate::nsproxy::UserNs>,
) -> CredOverrideGuard {
    let cur = current();
    let p_ptr = arch_sched_op(ArchSchedOp::ProcessAsPtr { p: &proc_ });
    let next = CredOverrideState {
        proc_: Some(proc_),
        cred: Some(cred),
        userns: Some(userns),
    };
    let (prev_active, prev_proc_ptr, prev_state) = {
        let mut g = cur.override_state.lock_irqsave();
        let pa = cur.override_cred_active.load();
        let pp = cur.override_proc_ptr.load_relaxed();
        cur.override_cred_active.store(false);
        cur.override_cred_uid.store_relaxed(cred.uid);
        cur.override_cred_euid.store_relaxed(cred.euid);
        cur.override_cred_fsuid.store_relaxed(cred.fsuid);
        cur.override_cred_gid.store_relaxed(cred.gid);
        cur.override_cred_egid.store_relaxed(cred.egid);
        cur.override_cred_fsgid.store_relaxed(cred.fsgid);
        cur.override_cred_userns.store_relaxed(cred.userns);
        cur.override_cred_cap_eff.store_relaxed(cred.cap_eff);
        cur.override_proc_ptr.store(p_ptr);
        let prev = vfs::vops::mem_replace(&mut *g, next);
        cur.override_cred_active.store(true);
        (pa, pp, prev)
    };
    CredOverrideGuard { prev_active, prev_proc_ptr, prev_state }
}

pub fn current_override_cred() -> Option<crate::perm::Cred> {
    if !STARTED.load_relaxed() {
        return None;
    }
    let cur = current();
    if !cur.override_cred_active.load() {
        return None;
    }
    cur.override_state.lock_irqsave().cred
}

pub fn current_override_userns() -> Option<Arc<crate::nsproxy::UserNs>> {
    if !STARTED.load_relaxed() {
        return None;
    }
    let cur = current();
    if !cur.override_cred_active.load() {
        return None;
    }
    cur.override_state.lock_irqsave().userns.clone()
}

pub fn current_override_proc() -> Option<Arc<crate::process::Process>> {
    if !STARTED.load_relaxed() {
        return None;
    }
    let cur = current();
    if !cur.override_cred_active.load() {
        return None;
    }
    cur.override_state.lock_irqsave().proc_.clone()
}

impl Task {
    fn drop_inner(&mut self) {
        if self.held_addr != 0 {
            let _ = arch_sched_op(ArchSchedOp::HeldFree { addr: self.held_addr });
            self.held_addr = 0;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Task {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

impl Task {
    /// Update PI priority boost (`0` clears, `1..=99` boosts to RT priority).
    #[verifier::exec_allows_no_decreases_clause]
    pub fn set_pi_prio(&self, pi: i32) {
        let clamped = if pi > 0 { clamp_rt_prio(pi) } else { 0 };
        self.pi_prio.store(clamped);
        if !STARTED.load() {
            return;
        }
        let cpu = self.cpu.load();
        if cpu < MAX_CPUS && self.on_rq.load() {
            let c = CPUS.on(cpu);
            let pol = self.policy.load();
            let cls = effective_sched_class(pol, clamped);
            let rt = effective_rt_prio(pol, self.rt_prio.load(), clamped);
            let boost_score = rt_score_for(pol, self.rt_prio.load(), clamped, self.dl_throttled.load());
            if boost_score > 0 {
                let mut old = c.rq_max_rt_prio.load();
                while boost_score > old {
                    match c.rq_max_rt_prio.compare_exchange(old, boost_score) {
                        Ok(_) => break,
                        Err(x) => old = x,
                    }
                }
            }
            if task_beats(
                cls, rt, self.dl_abs_deadline.load(), self.vruntime.load(),
                c.cur_class.load(), c.cur_rt_prio.load(),
                c.cur_dl_deadline.load(), c.cur_vruntime.load(),
            ) {
                resched_cpu(cpu);
            }
        }
    }

    /// The user thread this task runs, if any. Only the task itself (or the
    /// switch code, with it off-CPU) changes it.
    pub fn thread(&self) -> Option<Arc<crate::process::Thread>> {
        match *self.thread.lock_irqsave() {
            Some(ref t) => Some(t.clone()),
            None => None,
        }
    }

    pub fn set_thread(&self, t: Option<Arc<crate::process::Thread>>) {
        match t {
            Some(th) => {
                let ptr = arch_sched_op(ArchSchedOp::ThreadAsPtr { th: &th });
                let pid = th.process.pid;
                let mut g = self.thread.lock_irqsave();
                self.pid_fast.store(pid);
                self.thread_ptr.store(ptr);
                *g = Some(th);
            }
            None => {
                self.pid_fast.store(0);
                self.thread_ptr.store(0);
                *self.thread.lock_irqsave() = None;
            }
        }
    }

    /// The exception frame at the top of this task's kernel stack, where an
    /// EL0 entry saves the user registers.
    pub fn user_frame(&self) -> *mut uapi::PtRegs {
        let mut out: Option<*mut uapi::PtRegs> = None;
        let _ = arch_sched_op(ArchSchedOp::TaskUserFrame { stack: self.stack.load(), out: &mut out });
        match out {
            Some(p) => p,
            None => crate::memory::fatal_halt("sched::user_frame without valid stack"),
        }
    }

    pub fn stack_base(&self) -> u64 {
        self.stack.load()
    }
}

// ---- the user half's state across a switch --------------------------------------

/// Save the running user thread's FP/SIMD and TLS registers (fork needs a
/// copy of the parent's as they are now).
pub fn save_fp_now(t: &crate::process::Thread) {
    // Interrupts masked: a preemption half way would save (in switch_out)
    // over the area this is writing, then resume with its stale half.
    let f = irq_save();
    let _ = arch_sched_op(ArchSchedOp::ThreadFpSave { addr: t.fp_addr });
    t.tpidr.store(read_tpidr_el0());
    irq_restore(f);
}

pub fn save_fp_only(t: &crate::process::Thread) {
    let f = irq_save();
    let _ = arch_sched_op(ArchSchedOp::ThreadFpSave { addr: t.fp_addr });
    irq_restore(f);
}

/// Load a thread's saved FP/SIMD registers into this CPU -- after
/// rt_sigreturn or exec rewrote the save area of the running thread.
pub fn load_fp_now(t: &crate::process::Thread) {
    // Masked, as in save_fp_now: a switch_out after half a load would save
    // a register file that is half the old state over the new one.
    let f = irq_save();
    let _ = arch_sched_op(ArchSchedOp::ThreadFpLoad { addr: t.fp_addr });
    irq_restore(f);
}

exec static SCHED_RT_PERIOD_US: AtomicI32Cell = AtomicI32Cell::new(DEFAULT_RT_PERIOD_US);
exec static SCHED_RT_RUNTIME_US: AtomicI32Cell = AtomicI32Cell::new(DEFAULT_RT_RUNTIME_US);
exec static SCHED_RR_TIMESLICE_MS: AtomicI32Cell = AtomicI32Cell::new(DEFAULT_RR_TIMESLICE_MS);
exec static RT_BW_CLASS: LockClass = LockClass::new("rt_bw_cfg");
exec static RT_BW_CFG: SpinLock<(i32, i32)> = SpinLock::new(&RT_BW_CLASS, (DEFAULT_RT_PERIOD_US, DEFAULT_RT_RUNTIME_US));

pub struct AgInv;
impl sync::spin::LockInv<AutogroupTable> for AgInv {
    open spec fn inv(v: &AutogroupTable) -> bool {
        v.spec_wf()
    }
}

exec static AG_CLASS: LockClass = LockClass::new("autogroups");
exec static AUTOGROUPS: SpinLock<AutogroupTable, AgInv> = SpinLock::new_inv(&AG_CLASS, AutogroupTable::new());

/// A new user task that starts at the frame `regs` -- fork's child. Its
/// first return from cpu_switch_to goes to `ret_from_fork_user`.
pub fn spawn_user(t: Arc<crate::process::Thread>, regs: uapi::PtRegs) -> Result<Arc<Task>, i32> {
    let stack = match crate::highmap::alloc_kstack_guarded(1 << STACK_ORDER) {
        Some(s) => s,
        None => match crate::memory::alloc_pages(STACK_ORDER) {
            Some(s) => s,
            None => return Err(vfs::errno::ENOMEM),
        },
    };
    stack_canary_init(stack);
    let task = new_task("user", false, stack);
    let mask = {
        let base = t.process.cpu_affinity.load();
        let eff = crate::cgroup::effective_cpu_mask(t.process.pid, base);
        effective_task_mask(eff, base, crate::smp::online_mask())
    };
    task.allowed.store(mask);
    task.set_nice(t.nice.load());
    let cg_id = crate::cgroup::current_v2_id();
    let (cg_min, cg_max) = crate::cgroup::v2_uclamp_bounds(cg_id);
    let (eff_min, eff_max) = effective_uclamp(
        t.uclamp_min.load(),
        t.uclamp_max.load(),
        cg_min,
        cg_max,
        SYS_UCLAMP_MIN.load_relaxed(),
        SYS_UCLAMP_MAX.load_relaxed(),
    );
    task.uclamp_min.store(eff_min);
    task.uclamp_max.store(eff_max);
    let raw_pol = t.process.sched_policy.load();
    let pol = policy_base(raw_pol);
    let prio = t.process.sched_prio.load();
    let dl = *t.process.sched_dl.lock_irqsave();
    let now = crate::time::now_ns();
    task.policy.store(pol);
    if pol == SCHED_FIFO || pol == SCHED_RR {
        let rp = clamp_rt_prio(prio);
        task.rt_prio.store(rp);
        if pol == SCHED_RR {
            task.slice_ticks.store(
                rr_timeslice_ticks(SCHED_RR_TIMESLICE_MS.load(), crate::time::HZ as u32),
            );
        }
    } else if pol == SCHED_DEADLINE && dl_params_valid(dl[0], dl[1], dl[2]) {
        let st = dl_init_state(dl[0], dl[1], dl[2], now);
        task.dl_runtime.store(st.runtime_ns);
        task.dl_deadline.store(st.deadline_ns);
        task.dl_period.store(st.period_ns);
        task.dl_abs_deadline.store(st.abs_deadline_ns);
        task.dl_rem.store(st.rem_runtime_ns);
        task.dl_throttled.store(st.throttled);
    }
    let sid = t.process.sid.load();
    let (ag_id, ag_nice) = {
        let mut ag = AUTOGROUPS.lock_irqsave_inv();
        let res = ag.borrow_mut().join_sid(sid);
        ag.unlock();
        res
    };
    task.autogroup_id.store(ag_id);
    task.autogroup_nice.store(ag_nice);
    t.task_id.store(task.id);
    let _ = arch_sched_op(ArchSchedOp::TaskInitUser { task: &task, stack, regs: &regs, th: t });
    task.started_ns.store(now);
    let task = Arc::new(task);
    register_task(task.clone());
    task.state.store(SLEEPING);
    let cpu = select_cpu(&task, None);
    task.cpu.store(cpu);
    let min_vr = CPUS.on(cpu).min_vruntime.load();
    task.vruntime.store(min_vr);
    wake_up(&task);
    Ok(task)
}

exec static TASK_ID: AtomicU64Cell = AtomicU64Cell::new(1);

pub struct LiveRunQueue {
    pub core: RunQueue,
    pub tasks: Vec<Arc<Task>>,
}

pub(crate) struct RqInv;
impl sync::spin::LockInv<LiveRunQueue> for RqInv {
    open spec fn inv(v: &LiveRunQueue) -> bool {
        v.core.spec_wf()
    }
}

/// Everything one CPU's scheduler owns.
pub struct CpuSched {
    pub(crate) rq: SpinLock<LiveRunQueue, RqInv>,
    pub(crate) cur_busy: AtomicBoolCell,
    pub need_resched: AtomicBoolCell,
    pub preempt: AtomicU32Cell,
    pub in_irq: AtomicU32Cell,
    pub in_el1_irq: AtomicBoolCell,
    pub switches: AtomicU64Cell,
    pub busy_ns: AtomicU64Cell,
    pub sys_ns: AtomicU64Cell,
    pub ticks: AtomicU64Cell,
    pub(crate) last_switch_ns: AtomicU64Cell,
    /// Odd while last_switch_ns, acct_task and that task's runtime_ns
    /// change (on this CPU, IRQs off); Task::runtime retries meanwhile.
    pub(crate) acct_seq: AtomicU64Cell,
    /// The task whose time runs from last_switch_ns: 0 (ids start at 1)
    /// between schedule()'s accounting and its pick, when prev's
    /// runtime_ns is final.
    pub(crate) acct_task: AtomicU64Cell,
    pub(crate) rq_len: AtomicUsizeCell,
    pub(crate) rq_max_rt_prio: AtomicI32Cell,
    pub(crate) min_vruntime: AtomicU64Cell,
    pub(crate) rq_head_vruntime: AtomicU64Cell,
    pub(crate) cur_class: AtomicU8Cell,
    pub(crate) cur_rt_prio: AtomicI32Cell,
    pub(crate) cur_dl_deadline: AtomicU64Cell,
    pub(crate) cur_vruntime: AtomicU64Cell,
    pub(crate) rt_period_start_ns: AtomicU64Cell,
    pub(crate) rt_used_ns: AtomicU64Cell,
    pub(crate) rt_throttled: AtomicBoolCell,
    pub(crate) balance_ticks: AtomicU64Cell,
    pub(crate) rq_util_avg: AtomicU32Cell,
    pub(crate) rq_uclamp_min: AtomicU32Cell,
    pub(crate) rq_uclamp_max: AtomicU32Cell,
    pub watchdog_touch_ns: AtomicU64Cell,
    pub(crate) tick_now_ns: AtomicU64Cell,
    pub cpu_stall_pending_ns: AtomicU64Cell,
    /// Tasks woken while their CPU was offline, run when it returns.
    pub parked: SpinLock<VecDeque<Arc<Task>>>,
    pub dying: AtomicBoolCell,
}

exec static RQ_CLASS: LockClass = LockClass::new("rq_lock");
exec static PARKED_CLASS: LockClass = LockClass::new("rq_parked");

const fn new_cpu_sched(rq_class: &'static LockClass, parked_class: &'static LockClass) -> CpuSched {
    CpuSched {
        rq: SpinLock::new_inv(rq_class, LiveRunQueue { core: RunQueue::new(), tasks: Vec::new() }),
        cur_busy: AtomicBoolCell::new(false),
        need_resched: AtomicBoolCell::new(false),
        preempt: AtomicU32Cell::new(0),
        in_irq: AtomicU32Cell::new(0),
        in_el1_irq: AtomicBoolCell::new(false),
        switches: AtomicU64Cell::new(0),
        busy_ns: AtomicU64Cell::new(0),
        sys_ns: AtomicU64Cell::new(0),
        ticks: AtomicU64Cell::new(0),
        last_switch_ns: AtomicU64Cell::new(0),
        acct_seq: AtomicU64Cell::new(0),
        acct_task: AtomicU64Cell::new(0),
        rq_len: AtomicUsizeCell::new(0),
        rq_max_rt_prio: AtomicI32Cell::new(0),
        min_vruntime: AtomicU64Cell::new(0),
        rq_head_vruntime: AtomicU64Cell::new(u64::MAX),
        cur_class: AtomicU8Cell::new(SCHED_CLASS_IDLE),
        cur_rt_prio: AtomicI32Cell::new(0),
        cur_dl_deadline: AtomicU64Cell::new(u64::MAX),
        cur_vruntime: AtomicU64Cell::new(0),
        rt_period_start_ns: AtomicU64Cell::new(0),
        rt_used_ns: AtomicU64Cell::new(0),
        rt_throttled: AtomicBoolCell::new(false),
        balance_ticks: AtomicU64Cell::new(0),
        rq_util_avg: AtomicU32Cell::new(0),
        rq_uclamp_min: AtomicU32Cell::new(0),
        rq_uclamp_max: AtomicU32Cell::new(UCLAMP_MAX_VAL),
        watchdog_touch_ns: AtomicU64Cell::new(0),
        tick_now_ns: AtomicU64Cell::new(0),
        cpu_stall_pending_ns: AtomicU64Cell::new(0),
        parked: SpinLock::new(parked_class, VecDeque::new()),
        dying: AtomicBoolCell::new(false),
    }
}

pub exec static CPUS: PerCpu<CpuSched> = PerCpu::new(
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
    new_cpu_sched(&RQ_CLASS, &PARKED_CLASS),
);

pub exec static STARTED: AtomicBoolCell = AtomicBoolCell::new(false);
exec static IDLE_CPU_MASK: AtomicU64Cell = AtomicU64Cell::new(0);
exec static RT_RQ_CPU_MASK: AtomicU64Cell = AtomicU64Cell::new(0);

pub fn take_cpu_stall_pending_ns() -> u64 {
    let mut sum = 0u64;
    let mut i: usize = 0;
    while i < MAX_CPUS
        invariant 0 <= i <= MAX_CPUS,
        decreases MAX_CPUS - i,
    {
        sum = sum.saturating_add(CPUS.on(i).cpu_stall_pending_ns.swap(0));
        i += 1;
    }
    sum
}

// ---- current task, preemption -----------------------------------------------

/// The running task, from SP_EL0 -- where arm64 Linux keeps `current`, and
/// for the same reason: cpu_switch_to installs it, so it is right whatever
/// CPU the reader has migrated to. Reading "this CPU's current task" instead
/// is two reads with a preemption window between them, and a task preempted
/// in that window reads another CPU's task -- which is how a kernel thread
/// once ran another's body here and left its own unrun.
#[inline(always)]
pub fn current() -> &'static Task {
    let mut out: Option<&'static Task> = None;
    let _ = arch_sched_op(ArchSchedOp::CurrentRef { out: &mut out });
    match out {
        Some(t) => t,
        None => crate::memory::fatal_halt("sched::current without current task"),
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn try_current() -> Option<&'static Task> {
    let mut out: Option<&'static Task> = None;
    let _ = arch_sched_op(ArchSchedOp::TryCurrentRef { out: &mut out });
    out
}

impl Task {
    /// task_sched_runtime(): the time run so far, including the slice now
    /// running. runtime_ns moves at a switch and, for SCHED_NORMAL, at each
    /// tick; acct_seq makes runtime_ns, acct_task and last_switch_ns one
    /// snapshot. Read apart, a tick between them lost its slice, and
    /// CLOCK_PROCESS_CPUTIME_ID went back by a tick.
    pub fn runtime(&self) -> u64 {
        let mut r = self.runtime_ns.load();
        let mut tries: u32 = 0;
        while tries < 1_000_000
            invariant
                tries <= 1_000_000,
            decreases 1_000_000 - tries,
        {
            let c = CPUS.on(self.cpu.load());
            let s1 = c.acct_seq.load();
            r = self.runtime_ns.load();
            let mine = c.acct_task.load() == self.id;
            let since = c.last_switch_ns.load();
            let now = crate::time::now_ns();
            if (s1 & 1) == 0 && c.acct_seq.load() == s1 {
                return if mine { r.saturating_add(delta_ns(now, since)) } else { r };
            }
            tries += 1;
        }
        r
    }
}

pub const SFLAG_PTRACED: u64 = 1;
pub const SFLAG_SECCOMP: u64 = 2;
pub const SFLAG_EXIT_WORK: u64 = 4;
pub const SFLAG_FATAL: u64 = 8;
pub const SFLAG_FROZEN: u64 = 16;
pub const SFLAG_NON_INIT_PID: u64 = 32;
pub const SFLAG_MULTI_THREADED: u64 = 64;

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_syscall_fast_flags() -> u64 {
    arch_sched_op(ArchSchedOp::CurSyscallFastFlags)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_thread_fast() -> Option<Arc<crate::process::Thread>> {
    let mut out: Option<Arc<crate::process::Thread>> = None;
    let _ = arch_sched_op(ArchSchedOp::CurThreadArc { out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_process_fast() -> Option<Arc<crate::process::Process>> {
    let mut out: Option<Arc<crate::process::Process>> = None;
    let _ = arch_sched_op(ArchSchedOp::CurProcessArc { out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_mm_id_fast() -> u64 {
    arch_sched_op(ArchSchedOp::CurMmId)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_file_fast(fd: i32) -> Option<Result<sync::shared::Shared<crate::process::File>, i32>> {
    let mut out: Option<Result<sync::shared::Shared<crate::process::File>, i32>> = None;
    let _ = arch_sched_op(ArchSchedOp::CurFileGet { fd, out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_pipe_write_1byte(fd: i32, ch: u8) -> Option<Result<usize, i32>> {
    let mut out: Option<Result<usize, i32>> = None;
    let _ = arch_sched_op(ArchSchedOp::CurPipeWrite1 { fd, ch, out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_pipe_read_1byte(fd: i32, ubuf: u64) -> (Option<Result<usize, i32>>, Option<(Arc<crate::process::Pipe>, bool)>) {
    let mut out: (Option<Result<usize, i32>>, Option<(Arc<crate::process::Pipe>, bool)>) = (None, None);
    let _ = arch_sched_op(ArchSchedOp::CurPipeRead1 { fd, ubuf, out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_seccomp_snapshot() -> (u64, Option<Arc<Vec<sync::shared::Shared<Vec<crate::seccomp::SockFilter>>>>>) {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    match th {
        Some(t) => {
            let mode = t.seccomp_mode.load_relaxed();
            if mode == 0 {
                return (0, None);
            }
            if mode == 1 {
                return (1, None);
            }
            if (t.ptrace_opts.load_relaxed() & crate::ptrace::PTRACE_O_SUSPEND_SECCOMP) != 0 {
                return (0, None);
            }
            (2, Some(t.seccomp_filters.lock_irqsave().clone()))
        }
        None => (0, None),
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_seccomp_fast_allow(nr: usize) -> bool {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    match th {
        Some(t) => {
            if t.seccomp_mode.load_relaxed() == 2
                && t.seccomp_bitmap_ready.load()
                && (t.ptrace_opts.load_relaxed() & crate::ptrace::PTRACE_O_SUSPEND_SECCOMP) == 0
                && nr < 512usize
            {
                let wi = nr >> 6usize;
                let bi = nr & 63usize;
                wi < 8usize && bi < 64usize && (t.seccomp_allow_bitmap[wi].load() & (1u64 << bi)) != 0
            } else {
                false
            }
        }
        None => false,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cwd_fast() -> Option<vfs::Loc> {
    let mut out: Option<vfs::Loc> = None;
    let _ = arch_sched_op(ArchSchedOp::CurCwd { out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_rlimit_as_fast() -> u64 {
    arch_sched_op(ArchSchedOp::CurRlimitAs)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_rlimit_fsize_fast() -> u64 {
    arch_sched_op(ArchSchedOp::CurRlimitFsize)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_rlimit_nofile_fast() -> u64 {
    arch_sched_op(ArchSchedOp::CurRlimitNofile)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_files_fast() -> Option<sync::shared::Shared<crate::process::FilesTable>> {
    let mut out: Option<sync::shared::Shared<crate::process::FilesTable>> = None;
    let _ = arch_sched_op(ArchSchedOp::CurFilesFast { out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_pid_fast() -> u32 {
    arch_sched_op(ArchSchedOp::CurPid) as u32
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_umask_fast() -> u32 {
    arch_sched_op(ArchSchedOp::CurUmask) as u32
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_uid_fast() -> u32 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_uid.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_uid.load_relaxed() } else { x.process.cred_uid.load_relaxed() },
        None => 0,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_euid_fast() -> u32 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_euid.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_euid.load_relaxed() } else { x.process.cred_euid.load_relaxed() },
        None => 0,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_fsuid_fast() -> u32 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_fsuid.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_fsuid.load_relaxed() } else { x.process.cred_fsuid.load_relaxed() },
        None => 0,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_egid_fast() -> u32 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_egid.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_egid.load_relaxed() } else { x.process.cred_egid.load_relaxed() },
        None => 0,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_fsgid_fast() -> u32 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_fsgid.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_fsgid.load_relaxed() } else { x.process.cred_fsgid.load_relaxed() },
        None => 0,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_userns_fast() -> u32 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_userns.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_userns.load_relaxed() } else { x.process.cred_userns.load_relaxed() },
        None => 0,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cred_cap_eff_fast() -> u64 {
    let mut tk: Option<&'static Task> = None;
    let mut th: Option<&'static crate::process::Thread> = None;
    let _ = arch_sched_op(ArchSchedOp::CurTaskThreadRef { task: &mut tk, thread: &mut th });
    if let Some(t) = tk {
        if t.override_cred_active.load() {
            return t.override_cred_cap_eff.load_relaxed();
        }
    }
    match th {
        Some(x) => if x.own_cred_active.load() { x.own_cred_cap_eff.load_relaxed() } else { x.process.cred_cap_eff.load_relaxed() },
        None => u64::MAX,
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_is_init_mnt_ns() -> bool {
    arch_sched_op(ArchSchedOp::CurIsInitMntNs) != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_can_walk_same_fs() -> bool {
    arch_sched_op(ArchSchedOp::CurCanWalkSameFs) != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_cg_v2_raw() -> u64 {
    arch_sched_op(ArchSchedOp::CurCgV2Raw)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_syscall_enter(nr: u64, a0: u64, a1: u64, sp: u64, pc: u64) {
    let _ = arch_sched_op(ArchSchedOp::CurSyscallEnter { nr, a0, a1, sp, pc });
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_syscall_exit() {
    let _ = arch_sched_op(ArchSchedOp::CurSyscallExit);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn current_account_io_fast(is_write: bool, bytes: u64) {
    let _ = arch_sched_op(ArchSchedOp::CurAccountIo { is_write, bytes });
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_frame_page(dst: *mut u8, src: *const u8) {
    let _ = arch_sched_op(ArchSchedOp::CopyFramePage { dst, src });
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn zero_frame_page(dst: *mut u8) {
    let _ = arch_sched_op(ArchSchedOp::ZeroFramePage { dst });
}

#[cfg(verus_keep_ghost)]
pub fn slice_ptr_addr(s: &[u8]) -> u64 {
    arch_sched_op(ArchSchedOp::SlicePtrAddr { s })
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn account_current_stime_tick(delta_ns: u64) {
    let _ = CPUS.this().sys_ns.fetch_add(delta_ns);
    let _ = arch_sched_op(ArchSchedOp::CurStimeTick { delta_ns });
}

pub fn set_init_vfs(v: Arc<vfs::Vfs>) {
    let _ = arch_sched_op(ArchSchedOp::InitVfsSet { v });
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn get_init_vfs() -> Option<Arc<vfs::Vfs>> {
    let mut out: Option<Arc<vfs::Vfs>> = None;
    let _ = arch_sched_op(ArchSchedOp::InitVfsGet { out: &mut out });
    out
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn init_vfs_ref() -> Option<&'static vfs::Vfs> {
    let mut out: Option<&'static vfs::Vfs> = None;
    let _ = arch_sched_op(ArchSchedOp::InitVfsRef { out: &mut out });
    out
}

pub fn current_arc() -> Arc<Task> {
    let mut out: Option<Arc<Task>> = None;
    let _ = arch_sched_op(ArchSchedOp::CurrentArc { out: &mut out });
    match out {
        Some(t) => t,
        None => crate::memory::fatal_halt("sched::current_arc without current task"),
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn preempt_disable() {
    let _ = arch_sched_op(ArchSchedOp::CurPreemptAdd);
    let _ = arch_sched_op(ArchSchedOp::CompilerFenceSeqCst);
}

/// `preempt_enable()`: the reschedule point. Only when the count reaches
/// zero, interrupts are on and we are not in an interrupt.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn preempt_enable() {
    let _ = arch_sched_op(ArchSchedOp::CompilerFenceSeqCst);
    let prev = arch_sched_op(ArchSchedOp::CurPreemptSub);
    if prev == 1 && STARTED.load() && !irqs_disabled() {
        let c = CPUS.this();
        if c.need_resched.load() && c.in_irq.load() == 0 {
            schedule();
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn preempt_count() -> u32 {
    arch_sched_op(ArchSchedOp::CurPreemptGet) as u32
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn locks_held() -> usize {
    let f = irq_save();
    let n = arch_sched_op(ArchSchedOp::CurHeldLocksCount) as usize;
    irq_restore(f);
    n
}

/// True if the current CPU/task is in atomic context where calling the
/// sleeping page-fault handler (`mm.lock()`) is illegal: preemption disabled,
/// holding any spinlock, or inside hardirq. Does not inspect live `DAIF.I`
/// (always masked on EL1 exception entry) and allows callers holding only a
/// sleeping `Mutex`/`RwSem`.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn in_atomic_uaccess() -> bool {
    if preempt_count() > 0 {
        return true;
    }
    if arch_sched_op(ArchSchedOp::CurHeldSpinlocks) > 0 {
        return true;
    }
    CPUS.this().in_irq.load() > 0
}

/// Address-keyed sleeping for `sync::mutex` (the C's bit_waitqueue()):
/// 64 hashed wait queues; a waker wakes the whole bucket, and every waiter
/// rechecks its own condition.
exec static ADDR_WAIT: [WaitQueue; ADDR_WAIT_BUCKETS] = [
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
    WaitQueue::new(), WaitQueue::new(), WaitQueue::new(), WaitQueue::new(),
];

pub struct KernelHooks;

impl sync::hooks::SyncHooks for KernelHooks {
    #[cfg_attr(not(verus_keep_ghost), inline)]
    #[verifier::exec_allows_no_decreases_clause]
    fn call_op(&self, op: sync::hooks::HookOp) -> usize {
        use sync::hooks::HookOp::*;
        match op {
            IrqSave => irq_save() as usize,
            IrqRestore { flags } => {
                irq_restore(flags as u64);
                0
            }
            PreemptDisable => {
                preempt_disable();
                0
            }
            PreemptEnable => {
                preempt_enable();
                0
            }
            IrqSavePreemptDisable => {
                let f = irq_save() as usize;
                preempt_disable();
                f
            }
            IrqRestorePreemptEnable { flags } => {
                irq_restore(flags as u64);
                let _ = arch_sched_op(ArchSchedOp::CompilerFenceSeqCst);
                let prev = arch_sched_op(ArchSchedOp::CurPreemptSub);
                if prev == 1 && (flags & (crate::sysreg::DAIF_I_BIT as usize)) == 0 && STARTED.load_relaxed() {
                    let c = CPUS.this();
                    if c.need_resched.load_relaxed() && c.in_irq.load_relaxed() == 0 {
                        schedule();
                    }
                }
                0
            }
            InAtomic => {
                if preempt_count() > 0 || irqs_disabled() {
                    return 1;
                }
                0
            }
            Wake { addr } => {
                if STARTED.load_relaxed() {
                    ADDR_WAIT[addr_bucket_idx(addr)].wake_all();
                }
                0
            }
            HeldPush { class, kind, instance } => {
                arch_sched_op(ArchSchedOp::CurHeldPush { class, kind, instance }) as usize
            }
            HeldPushIfEmpty { class, kind, instance } => {
                arch_sched_op(ArchSchedOp::CurHeldPushIfEmpty { class, kind, instance }) as usize
            }
            HeldPopMatching { class, instance } => {
                arch_sched_op(ArchSchedOp::CurHeldPopMatching { class, instance }) as usize
            }
            HeldSpinlocks => {
                arch_sched_op(ArchSchedOp::CurHeldSpinlocks) as usize
            }
            HeldCount => {
                arch_sched_op(ArchSchedOp::CurHeldLocksCount) as usize
            }
            SpinIrqEnter { class, instance } => {
                arch_sched_op(ArchSchedOp::CurSpinIrqEnter { class, instance }) as usize
            }
            SpinIrqExit { class, instance, flags } => {
                let r = arch_sched_op(ArchSchedOp::CurSpinIrqExit { class, instance, flags }) as usize;
                if (r & 2) != 0 {
                    schedule();
                }
                r & 1
            }
            SpinEnter { class, instance } => {
                arch_sched_op(ArchSchedOp::CurSpinEnter { class, instance }) as usize
            }
            SpinExit { class, instance } => {
                let r = arch_sched_op(ArchSchedOp::CurSpinExit { class, instance }) as usize;
                if (r & 2) != 0 {
                    schedule();
                }
                r & 1
            }
            MutexEnter { class, instance } => {
                arch_sched_op(ArchSchedOp::CurMutexEnter { class, instance }) as usize
            }
            MutexExit { class, instance } => {
                arch_sched_op(ArchSchedOp::CurMutexExit { class, instance }) as usize
            }
            SpinWait => {
                crate::sysreg::wfe();
                0
            }
            NowNs => crate::time::now_ns() as usize,
            LockTrace { class_id, wait_ns, contended } => {
                crate::trace::on_lock_event(contended, class_id, wait_ns);
                0
            }
        }
    }

    fn held_snapshot(&self, out: &mut HeldLocks) -> bool {
        let _ = arch_sched_op(ArchSchedOp::CurHeldSnapshot { out });
        true
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    fn held_classes_fast(&self, out: &mut [u32; 8]) -> usize {
        arch_sched_op(ArchSchedOp::CurHeldClassesFast { out }) as usize
    }

    fn report(&self, r: &sync::lockdep::Report) {
        use sync::lockdep::Report::*;
        let cpu = this_cpu();
        let who = if STARTED.load() { current().name } else { "boot" };
        match r {
            CircularDependency { held, new } => {
                let mut l0 = KLine::new();
                l0.push_str("======================================================");
                l0.print_line();
                let mut l0b = KLine::new();
                l0b.push_str("WARNING: possible circular locking dependency detected");
                l0b.print_line();
                let mut l1 = KLine::new();
                l1.push_str(who);
                l1.push_str("/CPU");
                l1.push_dec_u64(cpu as u64);
                l1.push_str(" is trying to acquire lock class ");
                l1.push_str(new);
                l1.print_line();
                let mut l2 = KLine::new();
                l2.push_str("  while holding ");
                l2.push_str(held);
                l2.push_str(", but ");
                l2.push_str(held);
                l2.push_str(" has been taken while holding ");
                l2.push_str(new);
                l2.push_str(" before.");
                l2.print_line();
                let mut l3 = KLine::new();
                l3.push_str("  CPU0: lock(");
                l3.push_str(held);
                l3.push_str("); lock(");
                l3.push_str(new);
                l3.push_str(");   CPU1: lock(");
                l3.push_str(new);
                l3.push_str("); lock(");
                l3.push_str(held);
                l3.push_str(");   *** DEADLOCK ***");
                l3.print_line();
            }
            RecursiveLocking { class, at } => {
                let mut l = KLine::new();
                l.push_str("WARNING: possible recursive locking detected: ");
                l.push_str(class);
                l.push_str(" on CPU");
                l.push_dec_u64(cpu as u64);
                l.push_str(" (");
                l.push_str(who);
                l.push_str(") at ");
                l.push_str(at);
                l.print_line();
            }
            BadUnlock { class, instance, held, n } => {
                let mut l = KLine::new();
                l.push_str("WARNING: bad unlock balance detected: ");
                l.push_str(class);
                l.push_str(" 0x");
                l.push_hex_u64(*instance as u64);
                l.push_str(" (");
                l.push_str(who);
                l.push_str(" id ");
                l.push_dec_u64(if STARTED.load() { current().id } else { 0 });
                l.push_str("), ");
                l.push_dec_u64(*n as u64);
                l.push_str(" held");
                let lim = if *n < 4 { *n } else { 4 };
                let mut i: usize = 0;
                while i < lim
                    invariant
                        0 <= i <= lim,
                        lim <= 4,
                        l.spec_wf(),
                    decreases lim - i,
                {
                    l.push_str(" ");
                    l.push_str(held[i].0);
                    l.push_str(":0x");
                    l.push_hex_u64(held[i].1 as u64);
                    i += 1;
                }
                l.print_line();
            }
            SleepingInAtomic { what, spinlocks_held, at } => {
                let mut l = KLine::new();
                l.push_str("BUG: sleeping function called from invalid context: ");
                l.push_str(what);
                l.push_str(" by ");
                l.push_str(who);
                l.push_str(" on CPU");
                l.push_dec_u64(cpu as u64);
                l.push_str(", ");
                l.push_dec_u64(*spinlocks_held as u64);
                l.push_str(" spinlocks held, at ");
                l.push_str(at);
                l.print_line();
            }
            TooManyClasses => {
                let mut l = KLine::new();
                l.push_str("BUG: MAX_LOCKDEP_KEYS too low; lockdep turned off");
                l.print_line();
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn wait(&self, addr: usize, pred: sync::hooks::WaitPredRef<'_>) {
        if !STARTED.load() {
            while !pred.ready() {
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::SpinLoop, 0);
            }
            return;
        }
        ADDR_WAIT[addr_bucket_idx(addr)].wait_until(|| -> bool { pred.ready() });
    }
}

pub exec static HOOKS: KernelHooks = KernelHooks;

// ---- creating tasks ----------------------------------------------------------

impl Task {
    pub fn set_nice(&self, nice: i32) {
        let n = clamp_nice(nice);
        self.nice.store(n);
        self.slice_ticks.store(nice_quantum(n));
    }
}

exec static TASK_ENTRY_CLASS: LockClass = LockClass::new("task_entry");
exec static TASK_THREAD_CLASS: LockClass = LockClass::new("task_thread");
exec static TASK_OVERRIDE_CLASS: LockClass = LockClass::new("task_override");

fn sched_caller_pc(stack_base: u64) -> u64 {
    let fp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFp, 0);
    if stack_base != 0 {
        let stack_top = stack_base.wrapping_add(STACK_SIZE as u64);
        if fp >= stack_base && fp.saturating_add(16) <= stack_top && (fp & 7) == 0 {
            let (_next_fp, lr) = crate::module::arch_exec_op(
                crate::module::ArchExecOp::TraceReadFpPair,
                fp,
                0,
                0,
                &mut [],
                &[],
            );
            if lr != 0 {
                return lr;
            }
        }
    }
    crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCurrentPc, 0)
}

pub fn task_sched_stats(task_id: u64) -> Option<(u64, u64, u64, u64, u64, u64, u64, u32, u64)> {
    find_task(task_id).map(|t| {
        (
            t.runtime_ns.load_relaxed(),
            t.wait_on_rq_ns.load_relaxed(),
            t.sleep_ns.load_relaxed(),
            t.switches.load_relaxed(),
            t.nvcsw.load_relaxed(),
            t.nivcsw.load_relaxed(),
            t.nr_migrations.load_relaxed(),
            t.last_waker_pid.load_relaxed(),
            t.last_blocked_pc.load_relaxed(),
        )
    })
}

pub fn task_pelt_stats(task_id: u64) -> Option<(u32, u32, u32, u32, usize, u32)> {
    find_task(task_id).map(|t| {
        let (umin, umax) = effective_task_uclamp(&t);
        (
            t.pelt_util_avg.load_relaxed(),
            t.pelt_util_est.load_relaxed(),
            umin,
            umax,
            t.cpu.load_relaxed(),
            t.adpf_boost_min.load_relaxed(),
        )
    })
}

pub fn cpu_rq_eas_stats(cpu: usize) -> (u32, u32, u32) {
    if cpu >= MAX_CPUS {
        return (0, 0, UCLAMP_MAX_VAL);
    }
    let c = CPUS.on(cpu);
    (
        c.rq_util_avg.load_relaxed(),
        c.rq_uclamp_min.load_relaxed(),
        c.rq_uclamp_max.load_relaxed(),
    )
}

fn effective_task_uclamp(t: &Task) -> (res: (u32, u32))
    ensures
        res.0 <= res.1,
        res.1 <= UCLAMP_MAX_VAL,
{
    let um0 = t.uclamp_min.load_relaxed();
    let ab = t.adpf_boost_min.load_relaxed();
    let umax0 = t.uclamp_max.load_relaxed();
    let umax = if umax0 > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { umax0 };
    let umin0 = if ab > um0 { ab } else { um0 };
    let umin = if umin0 > umax { umax } else { umin0 };
    (umin, umax)
}

fn task_eff_util(t: &Task) -> (u: u32)
    ensures u <= PELT_MAX_UTIL,
{
    let (umin, umax) = effective_task_uclamp(t);
    pelt_effective_util(
        t.pelt_util_avg.load_relaxed(),
        t.pelt_util_est.load_relaxed(),
        umin,
        umax,
    )
}

fn update_task_pelt(t: &Task, now: u64, running: bool, cpu: usize) {
    if t.idle {
        return;
    }
    let last_ns = t.pelt_last_ns.load_relaxed();
    if last_ns != 0 && now.saturating_sub(last_ns) < 65_536 && !crate::percpu::is_asymmetric_cpu() {
        return;
    }
    let ua0 = t.pelt_util_avg.load_relaxed();
    let ua = if ua0 > PELT_MAX_UTIL { PELT_MAX_UTIL } else { ua0 };
    let ue0 = t.pelt_util_est.load_relaxed();
    let ue = if ue0 > PELT_MAX_UTIL { PELT_MAX_UTIL } else { ue0 };
    let per0 = t.pelt_period_ns.load_relaxed();
    let per = if (per0 as u64) >= PELT_PERIOD_NS { 0u32 } else { per0 };
    let cap0 = crate::percpu::cpu_capacity(cpu);
    let cap = if cap0 == 0 {
        1u32
    } else if cap0 > SCHED_CAPACITY_SCALE {
        SCHED_CAPACITY_SCALE
    } else {
        cap0
    };
    let fsc = crate::obs::cpu_freq_scale(cpu);
    let mut st = PeltState::new();
    st.util_avg = ua;
    st.util_est = ue;
    st.last_update_ns = t.pelt_last_ns.load_relaxed();
    st.period_contrib_ns = per;
    let nxt = pelt_update(st, now, running, cap, fsc);
    t.pelt_util_avg.store_relaxed(nxt.util_avg);
    t.pelt_last_ns.store_relaxed(nxt.last_update_ns);
    t.pelt_period_ns.store_relaxed(nxt.period_contrib_ns);
    crate::trace::on_sched_pelt_se(t.id as u32, nxt.util_avg, ue, cpu);
}

fn sync_rq_eas_meta(c: &CpuSched, rq: &LiveRunQueue, running: Option<&Task>) {
    let mut sum_u: u32 = 0;
    let mut max_umin: u32 = 0;
    let mut max_umax: u32 = 0;
    let mut has_task = false;
    if let Some(rt) = running {
        if !rt.idle {
            has_task = true;
            let (umin, umax) = effective_task_uclamp(rt);
            let ua = rt.pelt_util_avg.load_relaxed();
            let ue = rt.pelt_util_est.load_relaxed();
            let raw_u = if ue > ua { ue } else { ua };
            sum_u = sum_u.saturating_add(raw_u);
            if umin > max_umin { max_umin = umin; }
            if umax > max_umax { max_umax = umax; }
        }
    }
    let n = rq.tasks.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n == rq.tasks@.len(),
        decreases n - i,
    {
        let tk = &rq.tasks[i];
        if !tk.idle {
            has_task = true;
            let (umin, umax) = effective_task_uclamp(tk);
            let ua = tk.pelt_util_avg.load_relaxed();
            let ue = tk.pelt_util_est.load_relaxed();
            let raw_u = if ue > ua { ue } else { ua };
            sum_u = sum_u.saturating_add(raw_u);
            if umin > max_umin { max_umin = umin; }
            if umax > max_umax { max_umax = umax; }
        }
        i += 1;
    }
    if !has_task {
        c.rq_util_avg.store_relaxed(0);
        c.rq_uclamp_min.store_relaxed(0);
        c.rq_uclamp_max.store_relaxed(UCLAMP_MAX_VAL);
    } else {
        c.rq_util_avg.store_relaxed(if sum_u > PELT_MAX_UTIL { PELT_MAX_UTIL } else { sum_u });
        c.rq_uclamp_min.store_relaxed(max_umin);
        c.rq_uclamp_max.store_relaxed(if max_umax > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { max_umax });
    }
}

fn schedutil_update_cluster(cpu: usize) {
    if cpu >= MAX_CPUS || !STARTED.load_relaxed() {
        return;
    }
    let cl = crate::obs::cpu_cluster(cpu);
    let mask = crate::obs::cluster_cpu_mask(cl);
    let online = crate::smp::online_mask();
    let mut max_u: u32 = 0;
    let mut max_umin: u32 = 0;
    let mut max_umax: u32 = 0;
    let mut any_runnable = false;
    let mut rt_boost = false;
    let mut ci: usize = 0;
    while ci < MAX_CPUS
        invariant ci <= MAX_CPUS,
        decreases MAX_CPUS - ci,
    {
        let bit = 1u64 << (ci as u64);
        if (mask & online & bit) != 0 {
            let cs = CPUS.on(ci);
            let cls = cs.cur_class.load();
            if cls < SCHED_CLASS_FAIR || cs.rq_max_rt_prio.load_relaxed() > 0 {
                rt_boost = true;
            }
            if cs.cur_busy.load_relaxed() || cs.rq_len.load_relaxed() > 0 {
                any_runnable = true;
                let u = cs.rq_util_avg.load_relaxed();
                let umin = cs.rq_uclamp_min.load_relaxed();
                let umax = cs.rq_uclamp_max.load_relaxed();
                if u > max_u { max_u = u; }
                if umin > max_umin { max_umin = umin; }
                if umax > max_umax { max_umax = umax; }
            }
        }
        ci += 1;
    }
    let eff_umax = if any_runnable {
        if max_umax > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { max_umax }
    } else {
        UCLAMP_MAX_VAL
    };
    let (nc, _, cls_em) = crate::obs::snapshot_energy_model();
    if cl < nc && cl < EM_MAX_CLUSTERS {
        let em = &cls_em[cl];
        if em.n_opps >= 1 && em.n_opps <= EM_MAX_OPPS {
            let idx = schedutil_target_freq(
                em,
                max_u,
                max_umin,
                eff_umax,
                rt_boost,
                SYS_UCLAMP_MIN_RT_DEFAULT.load_relaxed(),
            );
            crate::obs::schedutil_apply_cluster(cl, idx, cpu);
        }
    }
}

fn new_task(name: &'static str, idle: bool, stack: u64) -> Task {
    Task {
        ctx: Context::new(),
        id: TASK_ID.fetch_add(1),
        name,
        state: AtomicU32Cell::new(RUNNING),
        preempt: AtomicU32Cell::new(if idle { 0 } else { 1 }), // a new task starts inside schedule()
        cpu: AtomicUsizeCell::new(0),
        on_cpu: AtomicBoolCell::new(false),
        on_rq: AtomicBoolCell::new(false),
        allowed: AtomicU64Cell::new(u64::MAX),
        nice: AtomicI32Cell::new(0),
        uclamp_min: AtomicU32Cell::new(0),
        uclamp_max: AtomicU32Cell::new(UCLAMP_MAX_VAL),
        pelt_util_avg: AtomicU32Cell::new(0),
        pelt_util_est: AtomicU32Cell::new(0),
        pelt_last_ns: AtomicU64Cell::new(0),
        pelt_period_ns: AtomicU32Cell::new(0),
        eas_dirty: AtomicBoolCell::new(false),
        adpf_boost_min: AtomicU32Cell::new(0),
        queued_ns: AtomicU64Cell::new(0),
        slice_ticks: AtomicU32Cell::new(nice_quantum(0)),
        policy: AtomicU32Cell::new(SCHED_NORMAL),
        rt_prio: AtomicI32Cell::new(0),
        pi_prio: AtomicI32Cell::new(0),
        vruntime: AtomicU64Cell::new(0),
        yielded: AtomicBoolCell::new(false),
        sleep_start_ns: AtomicU64Cell::new(0),
        dl_runtime: AtomicU64Cell::new(0),
        dl_deadline: AtomicU64Cell::new(0),
        dl_period: AtomicU64Cell::new(0),
        dl_abs_deadline: AtomicU64Cell::new(u64::MAX),
        dl_rem: AtomicU64Cell::new(0),
        dl_throttled: AtomicBoolCell::new(false),
        autogroup_id: AtomicU32Cell::new(0),
        autogroup_nice: AtomicI32Cell::new(0),
        idle,
        stack: AtomicU64Cell::new(stack),
        held_addr: arch_sched_op(ArchSchedOp::HeldAlloc),
        exited: AtomicBoolCell::new(false),
        exit_wait: WaitQueue::new(),
        runtime_ns: AtomicU64Cell::new(0),
        switches: AtomicU64Cell::new(0),
        started_ns: AtomicU64Cell::new(0),
        cpus_run: AtomicU64Cell::new(0),
        nvcsw: AtomicU64Cell::new(0),
        nivcsw: AtomicU64Cell::new(0),
        wait_on_rq_ns: AtomicU64Cell::new(0),
        sleep_ns: AtomicU64Cell::new(0),
        iowait_ns: AtomicU64Cell::new(0),
        nr_migrations: AtomicU64Cell::new(0),
        last_waker_pid: AtomicU32Cell::new(0),
        last_blocked_pc: AtomicU64Cell::new(0),
        trace_corr_id: AtomicU64Cell::new(0),
        futex_woken: sync::shared::Shared::new(AtomicBoolCell::new(false)),
        futex_bucket: sync::shared::Shared::new(AtomicUsizeCell::new(0)),
        entry: SpinLock::new(&TASK_ENTRY_CLASS, None),
        thread_ptr: AtomicU64Cell::new(0),
        pid_fast: AtomicU32Cell::new(0),
        thread: SpinLock::new(&TASK_THREAD_CLASS, None),
        override_cred_active: AtomicBoolCell::new(false),
        override_proc_ptr: AtomicU64Cell::new(0),
        override_cred_uid: AtomicU32Cell::new(0),
        override_cred_euid: AtomicU32Cell::new(0),
        override_cred_fsuid: AtomicU32Cell::new(0),
        override_cred_gid: AtomicU32Cell::new(0),
        override_cred_egid: AtomicU32Cell::new(0),
        override_cred_fsgid: AtomicU32Cell::new(0),
        override_cred_userns: AtomicU32Cell::new(0),
        override_cred_cap_eff: AtomicU64Cell::new(0),
        override_state: SpinLock::new(&TASK_OVERRIDE_CLASS, CredOverrideState { proc_: None, cred: None, userns: None }),
    }
}

struct SchedIpiHook;
exec static SCHED_IPI_HOOK: SchedIpiHook = SchedIpiHook;

impl crate::gic::IpiHook for SchedIpiHook {
    fn handle_ipi(&self, ipi: u32) {
        match ipi {
            crate::gic::IPI_RESCHEDULE => {
                CPUS.this().need_resched.store(true);
                crate::time::reprogram_if_needed();
            }
            crate::gic::IPI_CALL_FUNC => crate::smp::run_call_function(),
            crate::gic::IPI_CPU_STOP => crate::smp::stop_this_cpu(),
            _ => {}
        }
    }
}

/// Make the code this CPU is already running its idle task: the boot CPU's
/// `rust_start`, a secondary's `secondary_start`. Interrupts must be off.
pub fn init_idle(cpu: usize) {
    let idx = if cpu < MAX_CPUS { cpu } else { 0 };
    if idx == 0 {
        crate::gic::set_ipi_hook(&SCHED_IPI_HOOK);
    }
    let c = CPUS.on(idx);
    // A CPU coming back from hotplug keeps its idle task; only its stack
    // (fresh from secondary_entry) and context are new.
    let mut cur_idle: Option<Arc<Task>> = None;
    let _ = arch_sched_op(ArchSchedOp::CpuIdleGet { cpu: idx, out: &mut cur_idle });
    let idle = match cur_idle {
        Some(t) => t,
        None => {
            let t = Arc::new(new_task(IDLE_NAMES[idx], true, 0));
            let _ = arch_sched_op(ArchSchedOp::CpuIdleSet { cpu: idx, t: t.clone() });
            t
        }
    };
    idle.cpu.store(idx);
    idle.allowed.store(1u64 << (idx as u64));
    idle.on_cpu.store(true);
    idle.on_rq.store(true);
    idle.cpus_run.fetch_or(1u64 << (idx as u64));
    idle.preempt.store(0);
    c.cur_class.store(SCHED_CLASS_IDLE);
    c.cur_rt_prio.store(0);
    c.cur_dl_deadline.store(u64::MAX);
    c.cur_vruntime.store(0);
    c.last_switch_ns.store(crate::time::now_ns());
    c.acct_task.store(idle.id);
    let idle_ptr = arch_sched_op(ArchSchedOp::TaskAsPtr { t: &idle });
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteSpEl0, idle_ptr);
    crate::exceptions::ENTRY_CPU[idx].entry_task.store(idle_ptr);
    c.cur_busy.store(false);
    let _ = arch_sched_op(ArchSchedOp::CpuCurrentSet { cpu: idx, t: idle });
}

/// Names for tasks created with `spawn_named`; user tasks are named after
/// their process's comm when reported.
exec static IDLE_NAMES: [&str; MAX_CPUS] = ["swapper/0", "swapper/1", "swapper/2", "swapper/3",
                                           "swapper/4", "swapper/5", "swapper/6", "swapper/7"];

/// `kthread_create()` + `wake_up_process()`: a kernel thread running `f`,
/// allowed on the CPUs in `allowed` (0 = any). Returns it, running.
pub fn spawn<F: FnOnce() + Send + 'static>(name: &'static str, allowed: u64, f: F) -> Result<Arc<Task>, i32>
    requires
        f.requires(()),
{
    let stack = match crate::highmap::alloc_kstack_guarded(1 << STACK_ORDER) {
        Some(s) => s,
        None => match crate::memory::alloc_pages(STACK_ORDER) {
            Some(s) => s,
            None => return Err(vfs::errno::ENOMEM),
        },
    };
    stack_canary_init(stack);
    let t = new_task(name, false, stack);
    if allowed != 0 {
        t.allowed.store(allowed);
    }
    let _ = arch_sched_op(ArchSchedOp::TaskInitKernel { task: &t, stack, closure: box_task_closure(f) });
    t.started_ns.store(crate::time::now_ns());
    let t = Arc::new(t);
    t.state.store(SLEEPING);
    let cpu = select_cpu(&t, None);
    t.cpu.store(cpu);
    wake_up(&t);
    Ok(t)
}

exec static WAKE_SEED: AlignedWakeSeed ensures true {
    AlignedWakeSeed { val: AtomicUsizeCell::new(0) }
}

/// The CPU to put a waking task on: idle first, then WF_SYNC affine current CPU
/// when all CPUs are busy (avoiding remote GICv3 IPIs on synchronous IPC),
/// then lowest-urgency victim beaten by RT/DL, then least loaded, respecting `allowed` cpumask.
fn select_cpu(t: &Task, prefer: Option<usize>) -> (cpu: usize)
    ensures
        cpu < MAX_CPUS,
{
    select_cpu_ex(t, prefer, false)
}

fn select_cpu_ex(t: &Task, prefer: Option<usize>, sync: bool) -> (cpu: usize)
    ensures
        cpu < MAX_CPUS,
{
    let raw_mask = t.allowed.load();
    let pid_fast = t.pid_fast.load_relaxed();
    let mask = if pid_fast != 0 {
        let eff = crate::cgroup::effective_cpu_mask(pid_fast, raw_mask);
        effective_task_mask(eff, raw_mask, crate::smp::online_mask())
    } else {
        raw_mask
    };
    let online = crate::smp::online_mask();
    let mut dying = 0u64;
    let last = match prefer {
        Some(p) => p,
        None => t.cpu.load(),
    };
    let mut loads = [0usize; MAX_CPUS];
    let mut classes = [SCHED_CLASS_IDLE; MAX_CPUS];
    let mut rt_prios = [0i32; MAX_CPUS];
    let mut has_rt = false;
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant
            0 <= c <= MAX_CPUS,
            loads@.len() == MAX_CPUS,
            classes@.len() == MAX_CPUS,
            rt_prios@.len() == MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        if (online & (1u64 << (c as u64))) != 0 {
            let s = CPUS.on(c);
            if s.dying.load() {
                dying = dying | (1u64 << (c as u64));
            }
            let busy = if s.cur_busy.load() { 1usize } else { 0usize };
            let cls = s.cur_class.load();
            classes[c] = cls;
            rt_prios[c] = s.cur_rt_prio.load();
            if cls < SCHED_CLASS_FAIR {
                has_rt = true;
            }
            loads[c] = busy.saturating_add(s.rq_len.load());
        }
        c += 1;
    }
    let pol = t.policy.load();
    let pi = t.pi_prio.load();
    let cand_cls = effective_sched_class(pol, pi);
    let cand_rt = effective_rt_prio(pol, t.rt_prio.load(), pi);
    let asym = crate::percpu::is_asymmetric_cpu();
    let mut caps = [SCHED_CAPACITY_SCALE; MAX_CPUS];
    let mut cpu_utils = [0u32; MAX_CPUS];
    let (eff_umin, eff_umax, eff_u) = if asym {
        let mut ci_prep: usize = 0;
        while ci_prep < MAX_CPUS
            invariant
                0 <= ci_prep <= MAX_CPUS,
                caps@.len() == MAX_CPUS,
                cpu_utils@.len() == MAX_CPUS,
            decreases MAX_CPUS - ci_prep,
        {
            if (online & (1u64 << (ci_prep as u64))) != 0 {
                caps[ci_prep] = crate::percpu::cpu_capacity(ci_prep);
                cpu_utils[ci_prep] = CPUS.on(ci_prep).rq_util_avg.load_relaxed();
            }
            ci_prep += 1;
        }
        let (u0, u1) = effective_task_uclamp(t);
        (u0, u1, task_eff_util(t))
    } else {
        (0u32, UCLAMP_MAX_VAL, 0u32)
    };
    let me = this_cpu();
    if sync && cand_cls >= SCHED_CLASS_FAIR && valid_cpu(me) && classes[me] >= SCHED_CLASS_FAIR {
        let avail = mask & online & !dying & VALID_CPU_MASK;
        let misfit_on_me = asym && eas_is_misfit(me, eff_u, eff_umin, eff_umax, mask, online, dying, &caps);
        if !misfit_on_me && (avail & (1u64 << (me as u64))) != 0 {
            let mut min_l = usize::MAX;
            let mut ci: usize = 0;
            while ci < MAX_CPUS
                invariant 0 <= ci <= MAX_CPUS,
                decreases MAX_CPUS - ci,
            {
                if (avail & (1u64 << (ci as u64))) != 0 && loads[ci] < min_l {
                    min_l = loads[ci];
                }
                ci += 1;
            }
            // Keep synchronous IPC wakee on waker's CPU when either all allowed CPUs are
            // busy OR only the waker itself is running on `me` (`loads[me] <= 1`, waker
            // is about to block), matching Linux `select_idle_sibling(WF_SYNC)` and
            // avoiding cross-CPU GIC SGI IPIs.
            if min_l >= 1 || loads[me] <= 1 {
                return me;
            }
        }
    }
    if asym && cand_cls < SCHED_CLASS_FAIR {
        let avail = mask & online & !dying & VALID_CPU_MASK;
        let mut best_rt_cpu: Option<usize> = None;
        let mut best_rt_idle = false;
        let mut best_rt_cap: u32 = 0;
        let mut ci: usize = 0;
        while ci < MAX_CPUS
            invariant
                0 <= ci <= MAX_CPUS,
                best_rt_cpu.is_some() ==> best_rt_cpu.unwrap() < MAX_CPUS,
            decreases MAX_CPUS - ci,
        {
            if (avail & (1u64 << (ci as u64))) != 0 {
                let is_idle = loads[ci] == 0;
                let preemptable = is_idle || classes[ci] > cand_cls || (classes[ci] == cand_cls && rt_prios[ci] < cand_rt);
                if preemptable {
                    let ccap = caps[ci];
                    let fits = ccap >= eff_umin;
                    let best_fits = best_rt_cap >= eff_umin;
                    let better = match best_rt_cpu {
                        None => true,
                        Some(bc) => {
                            (fits && !best_fits)
                                || (fits == best_fits && is_idle && !best_rt_idle)
                                || (fits == best_fits && is_idle == best_rt_idle && ccap > best_rt_cap)
                                || (fits == best_fits && is_idle == best_rt_idle && ccap == best_rt_cap && ci == last && bc != last)
                        }
                    };
                    if better {
                        best_rt_cpu = Some(ci);
                        best_rt_idle = is_idle;
                        best_rt_cap = ccap;
                    }
                }
            }
            ci += 1;
        }
        if let Some(bc) = best_rt_cpu {
            return bc;
        }
    }
    if cand_cls >= SCHED_CLASS_FAIR && !has_rt && valid_cpu(last) {
        let seed = WAKE_SEED.val.fetch_add(1);
        if asym {
            let (nc, cpu_cl, clusters) = crate::obs::snapshot_energy_model();
            let tu0 = t.pelt_util_avg.load_relaxed();
            let tu1 = t.pelt_util_est.load_relaxed();
            let raw_u = if tu1 > tu0 { tu1 } else { tu0 };
            crate::obs::record_eas_placement();
            select_cpu_eas(
                mask,
                online,
                dying,
                last,
                &loads,
                &caps,
                &cpu_utils,
                &cpu_cl,
                &clusters,
                nc,
                raw_u,
                eff_umin,
                eff_umax,
                seed,
            )
        } else {
            select_cpu_pure_seeded(mask, online, dying, last, &loads, seed)
        }
    } else {
        select_cpu_scalable(
            &[mask],
            &[online],
            &[dying],
            &loads,
            &classes,
            &rt_prios,
            cand_cls,
            cand_rt,
            last,
            MAX_CPUS,
        )
    }
}

/// Where a new task's first `cpu_switch_to` returns: finish the switch that
/// brought us here, then run the body with interrupts on.
#[cfg_attr(not(verus_keep_ghost), no_mangle)]
extern "C" fn schedule_tail(last: *const Task) {
    finish_task_switch(arch_sched_op(ArchSchedOp::TaskPtrAddr { p: last }));
    let _ = arch_sched_op(ArchSchedOp::CurPreemptSub);
    crate::sysreg::enable_irqs();
}

#[cfg_attr(not(verus_keep_ghost), no_mangle)]
extern "C" fn kthread_body() -> ! {
    let t = current();
    let f = {
        let mut g = t.entry.lock_irqsave();
        g.take()
    };
    if let Some(mut f) = f {
        f.call_mut();
    }
    exit()
}

fn rq_entry_from_task(tk: &Task, on_cpu: bool) -> (e: RunQueueEntry)
    ensures
        spec_entry_valid(e),
{
    let pol = tk.policy.load_relaxed();
    let pi = tk.pi_prio.load_relaxed();
    let dl_thr = tk.dl_throttled.load_relaxed();
    let dl_abs = if dl_thr { u64::MAX } else { tk.dl_abs_deadline.load_relaxed() };
    make_run_queue_entry(
        tk.id,
        pol,
        tk.rt_prio.load_relaxed(),
        pi,
        tk.nice.load_relaxed(),
        tk.vruntime.load_relaxed(),
        dl_abs,
        dl_thr,
        tk.allowed.load_relaxed(),
        on_cpu,
    )
}

fn rq_refresh(rq: &mut LiveRunQueue, now: u64)
    requires
        old(rq).core.spec_wf(),
    ensures
        final(rq).core.spec_wf(),
{
    let min_vr = rq.core.min_vruntime();
    let n = rq.tasks.len();
    let mut idx: usize = 0;
    while idx < n
        invariant
            0 <= idx <= n,
            n == rq.tasks@.len(),
            rq.core.spec_wf(),
        decreases n - idx,
    {
        let tk = &rq.tasks[idx];
        let pol = tk.policy.load_relaxed();
        let pi = tk.pi_prio.load_relaxed();
        let cls = effective_sched_class(pol, pi);
        if cls == SCHED_CLASS_DL {
            let st = DlRuntime {
                runtime_ns: tk.dl_runtime.load(),
                deadline_ns: tk.dl_deadline.load(),
                period_ns: tk.dl_period.load(),
                rem_runtime_ns: tk.dl_rem.load(),
                abs_deadline_ns: tk.dl_abs_deadline.load(),
                throttled: tk.dl_throttled.load(),
            };
            if dl_params_valid(st.runtime_ns, st.deadline_ns, st.period_ns) {
                let st_ok = if st.rem_runtime_ns <= st.runtime_ns {
                    st
                } else {
                    DlRuntime { rem_runtime_ns: st.runtime_ns, ..st }
                };
                let nxt = dl_replenish_if_due(st_ok, now);
                tk.dl_rem.store(nxt.rem_runtime_ns);
                tk.dl_abs_deadline.store(nxt.abs_deadline_ns);
                tk.dl_throttled.store(nxt.throttled);
            }
        } else if cls == SCHED_CLASS_FAIR {
            let old_vr = tk.vruntime.load_relaxed();
            let vr = fair_wakeup_vruntime(old_vr, min_vr);
            if vr != old_vr {
                tk.vruntime.store_relaxed(vr);
            }
        }
        let entry = rq_entry_from_task(tk, tk.on_cpu.load_relaxed());
        let _ = rq.core.refresh_entry(entry);
        idx += 1;
    }
}

fn rq_enqueue(rq: &mut LiveRunQueue, tk: Arc<Task>, front: bool, on_cpu: bool, now_hint: u64)
    requires
        old(rq).core.spec_wf(),
    ensures
        final(rq).core.spec_wf(),
{
    if !tk.idle && !on_cpu {
        let qn = if now_hint != 0 { now_hint } else { crate::time::now_ns() };
        tk.queued_ns.store_relaxed(qn);
    }
    let entry = rq_entry_from_task(&tk, on_cpu);
    let ok = if front {
        rq.core.enqueue_front(entry)
    } else {
        rq.core.enqueue(entry)
    };
    if ok {
        rq.tasks.push(tk);
    }
}

fn rq_take_task(rq: &mut LiveRunQueue, tid: u64) -> (out: Option<Arc<Task>>)
    requires
        old(rq).core.spec_wf(),
    ensures
        final(rq).core.spec_wf(),
{
    let n = rq.tasks.len();
    let mut pos: usize = 0;
    while pos < n
        invariant
            0 <= pos <= n,
            n == rq.tasks@.len(),
            rq.core.spec_wf(),
        decreases n - pos,
    {
        if rq.tasks[pos].id == tid {
            return Some(rq.tasks.swap_remove(pos));
        }
        pos += 1;
    }
    None
}

fn sync_rq_meta(c: &CpuSched, cpu: usize, rq: &LiveRunQueue)
    requires
        rq.core.spec_wf(),
{
    let rql = rq.core.len();
    let max_rt = rq.core.max_rt_score();
    c.rq_len.store(rql);
    c.rq_max_rt_prio.store(max_rt);
    c.min_vruntime.store(rq.core.min_vruntime());
    let mut best_fair_vr: u64 = u64::MAX;
    let tn = rq.tasks.len();
    let mut ti: usize = 0;
    while ti < tn
        invariant
            0 <= ti <= tn,
            tn == rq.tasks@.len(),
        decreases tn - ti,
    {
        let tk = &rq.tasks[ti];
        if effective_sched_class(tk.policy.load_relaxed(), tk.pi_prio.load_relaxed()) == SCHED_CLASS_FAIR {
            let tvr = tk.vruntime.load_relaxed();
            if tvr < best_fair_vr {
                best_fair_vr = tvr;
            }
        }
        ti += 1;
    }
    c.rq_head_vruntime.store_relaxed(best_fair_vr);
    if cpu < MAX_CPUS {
        let bit = 1u64 << (cpu as u64);
        let cur_mask = RT_RQ_CPU_MASK.load_relaxed();
        if max_rt > 0 {
            if (cur_mask & bit) == 0 {
                let _ = RT_RQ_CPU_MASK.fetch_or(bit);
            }
        } else if (cur_mask & bit) != 0 {
            let _ = RT_RQ_CPU_MASK.fetch_and(!bit);
        }
    }
}

/// `do_exit()` for a kernel thread: wake whoever is joining, then switch
/// away for good. The stack is freed by the next task on this CPU, in
/// finish_task_switch -- a task cannot free the stack it is running on.
pub fn exit() -> ! {
    let t = current_arc();
    let ag_id = t.autogroup_id.swap(0);
    if ag_id != 0 {
        let mut ag = AUTOGROUPS.lock_irqsave_inv();
        ag.borrow_mut().release_group(ag_id);
        ag.unlock();
    }
    t.exited.store(true);
    t.exit_wait.wake_all();
    // Interrupts off, not preemption: a dead task never runs the matching
    // preempt_enable(), so a raised count would outlive it on this CPU. The
    // next task restores its own interrupt state.
    let _ = irq_save();
    t.state.store(DEAD);
    vfs::vops::drop_val(t); // the run queue no longer holds it; joiners may
    schedule();
    let mut kl = KLine::new();
    kl.push_str("panic: a dead task was scheduled");
    kl.print_line();
    crate::psci::system_off(true)
}

/// `kthread_stop()`'s second half: wait until `t` has exited.
/// Returns once the task is completely gone from its CPU -- not merely once
/// it has announced its exit, which it does before its last context switch.
/// Anything booked at that switch (its CPU time, its stack) is final after
/// this; a first version returned at the announcement, and a test reading
/// per-CPU busy time straight after it saw one CPU's worker as 0 ms.
#[verifier::exec_allows_no_decreases_clause]
pub fn join(t: &Arc<Task>) {
    t.exit_wait.wait_until(|| -> bool { t.exited.load() });
    while t.on_cpu.load() || t.state.load() != DEAD {
        cond_resched();
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::SpinLoop, 0);
    }
}

// ---- waking --------------------------------------------------------------------

/// `try_to_wake_up()`. Returns true if the task was sleeping.
pub fn wake_up(t: &Arc<Task>) -> bool {
    wake_up_ex(t, false)
}

/// Synchronous IPC wakeup (`WF_SYNC`, Linux `wake_up_interruptible_sync_poll`):
/// hints that the waker is about to sleep, avoiding cross-CPU IPI bounce under saturation.
pub fn wake_up_sync(t: &Arc<Task>) -> bool {
    wake_up_ex(t, true)
}

#[verifier::exec_allows_no_decreases_clause]
fn wake_up_ex(t: &Arc<Task>, sync: bool) -> bool {
    loop {
        let cpu = t.cpu.load();
        let c = CPUS.on(cpu);
        let mut rq1 = c.rq.lock_irqsave_inv();
        if t.cpu.load() != cpu {
            rq1.unlock();
            continue; // migrated under us; retry on its new CPU
        }
        // Pairs with the `FenceSeqCst` in `WaitQueue::wait_until` / `futex` after
        // storing `SLEEPING` (equivalent to Linux `try_to_wake_up`'s
        // `smp_mb__after_spinlock()` on arm64, where `SpinLock` acquire is `CASA`).
        crate::sysreg::fence_seq_cst();
        if t.state.load() != SLEEPING {
            rq1.unlock();
            return false;
        }
        let sleep_start = t.sleep_start_ns.load_relaxed();
        let (wake_now, sleep_dur) = if sleep_start != 0 {
            t.sleep_start_ns.store_relaxed(0);
            let wn = crate::time::now_ns();
            let sd = wn.saturating_sub(sleep_start);
            t.sleep_ns.fetch_add_relaxed(sd);
            (wn, sd)
        } else {
            (0, 0)
        };
        let waker_pid = if STARTED.load_relaxed() {
            (current_syscall_fast_flags() >> 32) as u32
        } else {
            0
        };
        t.last_waker_pid.store_relaxed(waker_pid);
        let short_burst = sync || sleep_dur >= 400_000u64;
        t.state.store(RUNNING);
        let pol = t.policy.load_relaxed();
        let pi = t.pi_prio.load_relaxed();
        let cand_cls = effective_sched_class(pol, pi);
        let cand_rt = effective_rt_prio(pol, t.rt_prio.load_relaxed(), pi);
        if cand_cls == SCHED_CLASS_DL {
            let now = crate::time::now_ns();
            let cur_dl = DlRuntime {
                runtime_ns: t.dl_runtime.load(),
                deadline_ns: t.dl_deadline.load(),
                period_ns: t.dl_period.load(),
                rem_runtime_ns: t.dl_rem.load(),
                abs_deadline_ns: t.dl_abs_deadline.load(),
                throttled: t.dl_throttled.load(),
            };
            if dl_params_valid(cur_dl.runtime_ns, cur_dl.deadline_ns, cur_dl.period_ns) {
                let st_ok = if cur_dl.rem_runtime_ns <= cur_dl.runtime_ns {
                    cur_dl
                } else {
                    DlRuntime { rem_runtime_ns: cur_dl.runtime_ns, ..cur_dl }
                };
                let st = dl_replenish_if_due(st_ok, now);
                t.dl_rem.store(st.rem_runtime_ns);
                t.dl_abs_deadline.store(st.abs_deadline_ns);
                t.dl_throttled.store(st.throttled);
            }
        }
        let cand_dl = if t.dl_throttled.load_relaxed() {
            u64::MAX
        } else {
            t.dl_abs_deadline.load_relaxed()
        };
        if t.on_rq.load() {
            // Still running (it set SLEEPING but has not reached schedule()
            // yet, or is in it waiting for our lock): it will see RUNNING.
            let c_cls = c.cur_class.load();
            let eff_cur_vr = if c_cls == SCHED_CLASS_FAIR {
                let now_w = if wake_now != 0 { wake_now } else { crate::time::now_ns() };
                let lsw = c.last_switch_ns.load_relaxed();
                c.cur_vruntime.load_relaxed().saturating_add(if now_w > lsw { now_w - lsw } else { 0 })
            } else {
                c.cur_vruntime.load_relaxed()
            };
            let beats = c_cls == SCHED_CLASS_IDLE
                || task_beats(
                    cand_cls, cand_rt, cand_dl, t.vruntime.load_relaxed(),
                    c_cls, c.cur_rt_prio.load_relaxed(),
                    c.cur_dl_deadline.load_relaxed(), eff_cur_vr,
                );
            rq1.unlock();
            crate::trace::on_sched_waking(t.name, t.id as u32, cand_rt, cpu);
            let tpid = t.pid_fast.load_relaxed();
            if tpid != 0 {
                crate::cgroup::account_wakeup_pid(tpid);
            }
            if beats && !(sync && cpu == this_cpu() && cand_cls >= SCHED_CLASS_FAIR) {
                resched_cpu(cpu);
            }
            return true;
        }
        // Same-CPU single-lock WF_SYNC fast path: when either `me` has no other runnable
        // waiter (`rq1` empty -> waker is about to sleep) OR no other allowed CPU is idle
        // (`IDLE_CPU_MASK`), keep synchronous IPC wakee on `cpu` under `rq1` directly.
        if sync
            && cand_cls == SCHED_CLASS_FAIR
            && cpu < MAX_CPUS
            && cpu == this_cpu()
            && !t.on_cpu.load()
            && !crate::percpu::is_asymmetric_cpu()
            && !crate::cgroup::has_custom_cpuset()
            && !c.dying.load()
            && c.cur_class.load() >= SCHED_CLASS_FAIR
        {
            let online = crate::smp::online_mask_relaxed();
            let avail = t.allowed.load_relaxed() & online & VALID_CPU_MASK;
            let cpu_bit = 1u64 << (cpu as u64);
            if (online & cpu_bit) != 0 && (avail & cpu_bit) != 0 {
                let keep_local = rq1.borrow().core.is_empty()
                    || (IDLE_CPU_MASK.load_relaxed() & avail) == 0;
                if keep_local {
                    let min_vr = rq1.borrow().core.min_vruntime();
                    let old_vr = t.vruntime.load_relaxed();
                    let vr = eevdf_wakeup_vruntime(old_vr, min_vr, short_burst);
                    if vr != old_vr {
                        t.vruntime.store_relaxed(vr);
                    }
                    t.on_rq.store(true);
                    rq_enqueue(rq1.borrow_mut(), t.clone(), false, false, wake_now);
                    sync_rq_meta(c, cpu, rq1.borrow());
                    rq1.unlock();
                    crate::trace::on_sched_waking(t.name, t.id as u32, cand_rt, cpu);
                    let tpid = t.pid_fast.load_relaxed();
                    if tpid != 0 {
                        crate::cgroup::account_wakeup_pid(tpid);
                    }
                    return true;
                }
            }
        }
        // Fully off its CPU? A task still saving its registers must not be
        // queued anywhere another CPU could pick it up -- wait it out, as
        // try_to_wake_up() does with smp_cond_load_acquire(&p->on_cpu, !VAL).
        rq1.unlock();
        while t.on_cpu.load() {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::SpinLoop, 0);
        }
        let me = this_cpu();
        let target = if sync
            && cand_cls == SCHED_CLASS_FAIR
            && me < MAX_CPUS
            && !CPUS.on(me).dying.load_relaxed()
            && crate::smp::is_online(me)
            && !crate::percpu::is_asymmetric_cpu()
            && !crate::cgroup::has_custom_cpuset()
            && {
                let avail = t.allowed.load() & crate::smp::online_mask_relaxed() & VALID_CPU_MASK;
                if cpu_mask_allows(avail, me) {
                    let me_rq = CPUS.on(me).rq_len.load_relaxed();
                    me_rq == 0 || (IDLE_CPU_MASK.load_relaxed() & avail) == 0
                } else {
                    false
                }
            }
        {
            me
        } else {
            select_cpu_ex(t, Some(cpu), sync)
        };
        if !crate::smp::is_online(target) || CPUS.on(target).dying.load() {
            t.on_rq.store(true);
            CPUS.on(target).parked.lock_irqsave().push_back(t.clone());
            return true;
        }
        let src_cpu = t.cpu.load();
        let tc = CPUS.on(target);
        let mut rq2 = tc.rq.lock_irqsave_inv();
        let cand_vr = if cand_cls == SCHED_CLASS_FAIR {
            let min_vr = rq2.borrow().core.min_vruntime();
            let old_vr = t.vruntime.load_relaxed();
            // A different CPU's vruntime clock: carry the task's position, not its value.
            let here_vr = if src_cpu != target && valid_cpu(src_cpu) {
                fair_migrate_vruntime(old_vr, CPUS.on(src_cpu).min_vruntime.load(), min_vr)
            } else {
                old_vr
            };
            let vr = eevdf_wakeup_vruntime(here_vr, min_vr, short_burst);
            if vr != old_vr {
                t.vruntime.store_relaxed(vr);
            }
            vr
        } else {
            t.vruntime.load_relaxed()
        };
        let old_wake_cpu = t.cpu.swap(target);
        let migrated = old_wake_cpu != target && t.switches.load() > 0;
        if migrated {
            t.nr_migrations.fetch_add_relaxed(1);
        }
        t.on_rq.store(true);
        rq_enqueue(rq2.borrow_mut(), t.clone(), false, false, wake_now);
        sync_rq_meta(tc, target, rq2.borrow());
        if crate::percpu::is_asymmetric_cpu() {
            sync_rq_eas_meta(tc, rq2.borrow(), None);
        }
        let need_kick = if sync && target == this_cpu() && cand_cls >= SCHED_CLASS_FAIR {
            false
        } else {
            let tc_cls = tc.cur_class.load();
            let eff_cur_vr = if tc_cls == SCHED_CLASS_FAIR {
                let now_w = if wake_now != 0 { wake_now } else { crate::time::now_ns() };
                let lsw = tc.last_switch_ns.load_relaxed();
                tc.cur_vruntime.load_relaxed().saturating_add(if now_w > lsw { now_w - lsw } else { 0 })
            } else {
                tc.cur_vruntime.load_relaxed()
            };
            tc_cls == SCHED_CLASS_IDLE
                || task_beats(
                    cand_cls, cand_rt, cand_dl, cand_vr,
                    tc_cls, tc.cur_rt_prio.load_relaxed(),
                    tc.cur_dl_deadline.load_relaxed(), eff_cur_vr,
                )
        };
        rq2.unlock();
        if crate::percpu::is_asymmetric_cpu() {
            schedutil_update_cluster(target);
        }
        crate::trace::on_sched_waking(t.name, t.id as u32, cand_rt, target);
        if migrated {
            crate::trace::on_sched_migrate_task(t.name, t.id as u32, old_wake_cpu, target);
        }
        let tpid = t.pid_fast.load_relaxed();
        if tpid != 0 {
            crate::cgroup::account_wakeup_pid(tpid);
        }
        if need_kick && !(sync && target == this_cpu() && cand_cls >= SCHED_CLASS_FAIR) {
            resched_cpu(target);
        }
        return true;
    }
}

/// Ask `cpu` to reschedule: a flag for this CPU, an IPI for another.
pub fn resched_cpu(cpu: usize) {
    CPUS.on(cpu).need_resched.store(true);
    if cpu != this_cpu() && STARTED.load() {
        crate::gic::send_ipi(cpu, crate::gic::IPI_RESCHEDULE);
    }
}

/// Send a reschedule IPI to every other online CPU so tasks in a newly-frozen
/// cgroup trap out of EL0 immediately instead of waiting for their next tick.
pub fn resched_all_other_online() {
    let me = this_cpu();
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant 0 <= c <= MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        if c != me && crate::smp::is_online(c) {
            resched_cpu(c);
        }
        c += 1;
    }
}

// ---- the scheduler proper -----------------------------------------------------------

/// Take a runnable, fully switched-out task from another CPU that `cpu` may run.
fn rq_steal(cpu: usize, now: u64) -> Option<Arc<Task>> {
    if !valid_cpu(cpu) {
        return None;
    }
    let asym = crate::percpu::is_asymmetric_cpu();
    let my_cap = crate::percpu::cpu_capacity(cpu);
    let my_throttled = CPUS.on(cpu).rt_throttled.load();
    let mut k: usize = 1;
    while k < MAX_CPUS
        invariant
            1 <= k <= MAX_CPUS,
            spec_valid_cpu(cpu),
        decreases MAX_CPUS - k,
    {
        let victim = steal_victim_order(cpu, k);
        if crate::smp::is_online(victim) {
            let v = CPUS.on(victim);
            if let Some(mut rq) = v.rq.try_lock_irqsave_inv() {
                rq_refresh(rq.borrow_mut(), now);
                if let Some(moved) = rq.borrow_mut().core.rebalance(cpu, my_throttled, -1) {
                    let t_opt = rq_take_task(rq.borrow_mut(), moved.task_id);
                    if let Some(t) = t_opt {
                        let reject_asym = if asym {
                            let v_cap = crate::percpu::cpu_capacity(victim);
                            let (umin, umax) = effective_task_uclamp(&t);
                            let eu = task_eff_util(&t);
                            if my_cap < v_cap {
                                umin > my_cap || ((eu as u64) * 5u64 > (my_cap as u64) * 4u64 && umax > my_cap)
                            } else if my_cap > v_cap {
                                umax < my_cap && v_cap >= umax
                            } else {
                                false
                            }
                        } else {
                            false
                        };
                        if reject_asym {
                            rq_enqueue(rq.borrow_mut(), t, true, false, now);
                            sync_rq_meta(v, victim, rq.borrow());
                            rq.unlock();
                        } else {
                            let src_min = rq.borrow().core.min_vruntime();
                            sync_rq_meta(v, victim, rq.borrow());
                            if asym {
                                sync_rq_eas_meta(v, rq.borrow(), None);
                            }
                            rq.unlock();
                            if effective_sched_class(t.policy.load(), t.pi_prio.load()) == SCHED_CLASS_FAIR {
                                let old_vr = t.vruntime.load();
                                let vr = fair_migrate_vruntime(old_vr, src_min, CPUS.on(cpu).min_vruntime.load());
                                if vr != old_vr {
                                    t.vruntime.store(vr);
                                }
                            }
                            t.cpu.store(cpu);
                            return Some(t);
                        }
                    } else {
                        sync_rq_meta(v, victim, rq.borrow());
                        rq.unlock();
                    }
                } else {
                    rq.unlock();
                }
            }
        }
        k += 1;
    }
    None
}

/// `__schedule()`. Callable with interrupts on or off; returns with them as
/// they were, possibly on another CPU.
#[verifier::exec_allows_no_decreases_clause]
pub fn schedule() {
    let flags = irq_save();
    let c = CPUS.this();
    let _ = arch_sched_op(ArchSchedOp::CurPreemptAdd);
    let cpu = this_cpu();
    crate::rcu::note_qs(cpu);
    let prev = {
        let mut out: Option<Arc<Task>> = None;
        let _ = arch_sched_op(ArchSchedOp::CpuCurrentGet { cpu, out: &mut out });
        match out {
            Some(t) => t,
            None => crate::psci::system_off(true),
        }
    };
    {
        let stk = prev.stack.load_relaxed();
        if !prev.idle && stk != 0 {
            if arch_sched_op(ArchSchedOp::StackCanaryCheck { stack: stk }) == 0 {
                let mut l = KLine::new();
                l.push_str("Kernel panic - not syncing: corrupted stack end detected inside scheduler (");
                l.push_str(prev.name);
                l.push_str(", task ");
                l.push_dec_u64(prev.id);
                l.push_byte(b')');
                l.print_line();
                crate::psci::system_off(true);
            }
        }
    }
    // now is read inside the odd section: a runtime() reader that saw it
    // even took its time before this, so prev's final runtime_ns is never
    // below what it returned.
    c.acct_seq.fetch_add(1);
    let now = crate::time::now_ns();
    c.watchdog_touch_ns.store_relaxed(now);
    let prev_sw = c.last_switch_ns.load_relaxed();
    let ran = delta_ns(now, prev_sw);
    c.last_switch_ns.store(now);
    prev.runtime_ns.fetch_add(ran);
    c.acct_task.store(0);
    c.acct_seq.fetch_add(1);
    if !prev.idle {
        rlimit_cpu_account(&prev, ran);
        c.busy_ns.fetch_add_relaxed(ran);
        if ran > 0 {
            let _ = crate::obs::account_opp_busy(cpu, ran);
        }
    }

    let prev_pol = prev.policy.load_relaxed();
    let prev_pi = prev.pi_prio.load_relaxed();
    let prev_cls = effective_sched_class(prev_pol, prev_pi);
    if !prev.idle {
        if crate::percpu::is_asymmetric_cpu() {
            update_task_pelt(&prev, now, true, cpu);
        }
        if prev_cls == SCHED_CLASS_DL {
            let st = DlRuntime {
                runtime_ns: prev.dl_runtime.load(),
                deadline_ns: prev.dl_deadline.load(),
                period_ns: prev.dl_period.load(),
                rem_runtime_ns: prev.dl_rem.load(),
                abs_deadline_ns: prev.dl_abs_deadline.load(),
                throttled: prev.dl_throttled.load(),
            };
            if dl_params_valid(st.runtime_ns, st.deadline_ns, st.period_ns) {
                let st_ok = if st.rem_runtime_ns <= st.runtime_ns {
                    st
                } else {
                    DlRuntime { rem_runtime_ns: st.runtime_ns, ..st }
                };
                let nxt = dl_consume_runtime(st_ok, ran, now);
                prev.dl_rem.store(nxt.rem_runtime_ns);
                prev.dl_abs_deadline.store(nxt.abs_deadline_ns);
                prev.dl_throttled.store(nxt.throttled);
            }
        } else if prev_cls == SCHED_CLASS_FAIR {
            let ag_en = SCHED_AUTOGROUP_ENABLED.load_relaxed() != 0;
            let mut dv = autogroup_weighted_delta(
                ran,
                prev.nice.load_relaxed(),
                prev.autogroup_nice.load_relaxed(),
                ag_en,
                1,
            );
            if crate::cgroup::CPU_WEIGHT_CUSTOM.load_relaxed() {
                let cg_w = match prev.thread() {
                    Some(t) => crate::cgroup::cpu_weight_of_proc(&t.process),
                    None => 100,
                };
                dv = cgroup_weighted_delta(dv, cg_w);
            }
            let next_vr = advance_vruntime(prev.vruntime.load_relaxed(), dv, 0);
            prev.vruntime.store_relaxed(next_vr);
        }
    }

    let next_rt_st = if prev_cls == SCHED_CLASS_RT || c.rt_throttled.load_relaxed() {
        let rt_delta = if !prev.idle && prev_cls == SCHED_CLASS_RT { ran } else { 0 };
        let st = rt_bw_update(
            RtBandwidthState {
                period_start_ns: c.rt_period_start_ns.load(),
                used_ns: c.rt_used_ns.load(),
                throttled: c.rt_throttled.load(),
            },
            rt_delta,
            now,
            SCHED_RT_PERIOD_US.load(),
            SCHED_RT_RUNTIME_US.load(),
        );
        c.rt_period_start_ns.store(st.period_start_ns);
        c.rt_used_ns.store(st.used_ns);
        c.rt_throttled.store(st.throttled);
        st
    } else {
        RtBandwidthState { period_start_ns: 0, used_ns: 0, throttled: false }
    };

    let mut rq = c.rq.lock_inv();
    let was_preempt = c.need_resched.swap(false);
    let prev_state = prev.state.load();
    if !prev.idle && prev_state == SLEEPING {
        prev.sleep_start_ns.store_relaxed(now);
    }
    if !prev.idle && prev_state != RUNNING && crate::percpu::is_asymmetric_cpu() {
        let new_est = pelt_util_est_on_sleep(
            prev.pelt_util_est.load_relaxed(),
            prev.pelt_util_avg.load_relaxed(),
        );
        prev.pelt_util_est.store_relaxed(new_est);
    }
    let mut need_migrate = c.dying.load_relaxed() || !mask_has_cpu(&[prev.allowed.load_relaxed()], cpu);
    if !prev.idle && prev_state == RUNNING && !need_migrate
        && (prev_cls == SCHED_CLASS_FAIR || prev.eas_dirty.load_relaxed())
        && crate::percpu::is_asymmetric_cpu()
    {
        let _ = prev.eas_dirty.swap(false);
        let online = crate::smp::online_mask();
        let dying_mask = if c.dying.load_relaxed() { 1u64 << (cpu as u64) } else { 0u64 };
        let mut caps_chk = [SCHED_CAPACITY_SCALE; MAX_CPUS];
        let mut ci_m: usize = 0;
        while ci_m < MAX_CPUS
            invariant
                0 <= ci_m <= MAX_CPUS,
                caps_chk@.len() == MAX_CPUS,
            decreases MAX_CPUS - ci_m,
        {
            caps_chk[ci_m] = crate::percpu::cpu_capacity(ci_m);
            ci_m += 1;
        }
        let (p_umin, p_umax) = effective_task_uclamp(&prev);
        let p_eff = task_eff_util(&prev);
        let check_misfit = if prev_cls < SCHED_CLASS_FAIR {
            caps_chk[cpu] < p_umin
        } else {
            eas_is_misfit(cpu, p_eff, p_umin, p_umax, prev.allowed.load(), online, dying_mask, &caps_chk)
        };
        if check_misfit {
            rq.unlock();
            let dst_chk = select_cpu_ex(&prev, Some(cpu), false);
            rq = c.rq.lock_inv();
            if dst_chk != cpu {
                need_migrate = true;
                crate::obs::record_eas_misfit();
            }
        }
    }
    let prev_yielded = if prev.yielded.load_relaxed() {
        prev.yielded.store_relaxed(false);
        true
    } else {
        false
    };
    if !prev.idle {
        if prev_state == RUNNING && !need_migrate {
            if prev_yielded && prev_cls == SCHED_CLASS_FAIR {
                // Advance a yielding SCHED_OTHER task's vruntime behind any runnable
                // fair peer on this CPU's run queue so `pick_next()` actually yields.
                let mut max_peer_vr: u64 = 0;
                let mut has_fair_peer = false;
                {
                    let rq_b = rq.borrow();
                    let rn = rq_b.tasks.len();
                    let mut ri: usize = 0;
                    while ri < rn
                        invariant 0 <= ri <= rn == rq_b.tasks@.len(),
                        decreases rn - ri,
                    {
                        let peer = &rq_b.tasks[ri];
                        if peer.id != prev.id && !peer.idle {
                            let ppol = peer.policy.load_relaxed();
                            let ppi = peer.pi_prio.load_relaxed();
                            if effective_sched_class(ppol, ppi) == SCHED_CLASS_FAIR {
                                let pvr = peer.vruntime.load_relaxed();
                                if !has_fair_peer || pvr > max_peer_vr {
                                    max_peer_vr = pvr;
                                    has_fair_peer = true;
                                }
                            }
                        }
                        ri += 1;
                    }
                }
                if has_fair_peer {
                    let cur_vr = prev.vruntime.load_relaxed();
                    let bumped = max_peer_vr.saturating_add(1);
                    if cur_vr < bumped {
                        prev.vruntime.store_relaxed(bumped);
                    }
                }
            }
            let front = should_requeue_fifo_front(prev_pol, prev_cls, prev_yielded, was_preempt);
            rq_enqueue(rq.borrow_mut(), prev.clone(), front, true, now);
        } else {
            prev.on_rq.store(false);
        }
    }

    // Re-home any queued task that is no longer allowed on this CPU.
    rq_refresh(rq.borrow_mut(), now);
    loop
        invariant
            rq@.core.spec_wf(),
    {
        let bad_id = match rq.borrow().core.first_disallowed(cpu, prev.id) {
            Some(id) => id,
            None => break,
        };
        let moved_entry = match rq.borrow_mut().core.dequeue(bad_id) {
            Some(e) => e,
            None => break,
        };
        let t_opt = rq_take_task(rq.borrow_mut(), moved_entry.task_id);
        match t_opt {
            None => {
                sync_rq_meta(c, cpu, rq.borrow());
            }
            Some(t) => {
                t.on_rq.store(false);
                sync_rq_meta(c, cpu, rq.borrow());
                rq.unlock();
                t.state.store(SLEEPING);
                wake_up(&t);
                rq = c.rq.lock_inv();
                rq_refresh(rq.borrow_mut(), now);
            }
        }
    }

    let _ = rq.borrow_mut().core.advance_min_vruntime();
    let local_rt_score = rq.borrow().core.max_rt_score();

    // Pull a strictly higher-priority RT/DL runnable task from another CPU before
    // letting a lower-priority task run locally (critical for SMP RT dominance).
    let mut next: Option<Arc<Task>> = None;
    if can_pull_remote_rt(c.dying.load_relaxed(), next_rt_st.throttled, local_rt_score)
        && RT_RQ_CPU_MASK.load_relaxed() != 0
    {
        let mut pull_from: Option<usize> = None;
        let mut best_remote_score = local_rt_score;
        let mut other: usize = 0;
        while other < MAX_CPUS
            invariant
                0 <= other <= MAX_CPUS,
            decreases MAX_CPUS - other,
        {
            if other != cpu && crate::smp::is_online(other) && !CPUS.on(other).dying.load() {
                let rscore = CPUS.on(other).rq_max_rt_prio.load();
                if rscore > best_remote_score {
                    best_remote_score = rscore;
                    pull_from = Some(other);
                }
            }
            other += 1;
        }
        if let Some(victim) = pull_from {
            sync_rq_meta(c, cpu, rq.borrow());
            rq.unlock();
            let v = CPUS.on(victim);
            if let Some(mut vrq) = v.rq.try_lock_irqsave_inv() {
                rq_refresh(vrq.borrow_mut(), now);
                if let Some(moved) = vrq.borrow_mut().core.rebalance(cpu, next_rt_st.throttled, local_rt_score) {
                    if let Some(t) = rq_take_task(vrq.borrow_mut(), moved.task_id) {
                        if t.cpu.swap(cpu) != cpu && t.switches.load() > 0 {
                            t.nr_migrations.fetch_add(1);
                        }
                        t.on_rq.store(true);
                        next = Some(t);
                    }
                    sync_rq_meta(v, victim, vrq.borrow());
                }
                vrq.unlock();
            }
            if next.is_none() {
                let mut rq2 = c.rq.lock_inv();
                rq_refresh(rq2.borrow_mut(), now);
                let _ = rq2.borrow_mut().core.advance_min_vruntime();
                if let Some(picked) = rq2.borrow_mut().core.pick_next(next_rt_st.throttled) {
                    next = rq_take_task(rq2.borrow_mut(), picked.task_id);
                }
                sync_rq_meta(c, cpu, rq2.borrow());
                rq2.unlock();
            }
        } else {
            if let Some(picked) = rq.borrow_mut().core.pick_next(next_rt_st.throttled) {
                next = rq_take_task(rq.borrow_mut(), picked.task_id);
            }
            sync_rq_meta(c, cpu, rq.borrow());
            rq.unlock();
        }
    } else {
        if let Some(picked) = rq.borrow_mut().core.pick_next(next_rt_st.throttled) {
            next = rq_take_task(rq.borrow_mut(), picked.task_id);
        }
        sync_rq_meta(c, cpu, rq.borrow());
        rq.unlock();
    }

    if next.is_none() && !c.dying.load_relaxed() {
        next = rq_steal(cpu, now);
    }
    let next = match next {
        Some(t) => t,
        None => {
            let mut idle_out: Option<Arc<Task>> = None;
            let _ = arch_sched_op(ArchSchedOp::CpuIdleGet { cpu, out: &mut idle_out });
            match idle_out {
                Some(t) => t,
                None => crate::psci::system_off(true),
            }
        }
    };
    if !next.idle && next.id != prev.id {
        let qn = next.queued_ns.load_relaxed();
        if qn != 0 {
            next.queued_ns.store_relaxed(0);
            if now > qn {
                let wait_dt = now - qn;
                let _ = next.wait_on_rq_ns.fetch_add_relaxed(wait_dt);
                c.cpu_stall_pending_ns.fetch_add_relaxed(wait_dt);
            }
        }
    }

    // Push excess runnable RT/DL tasks off this CPU to any online CPU running a lower-urgency task.
    let rem_rt = c.rq_max_rt_prio.load_relaxed();
    if rem_rt > 0 && !c.dying.load_relaxed() {
        let mut target_cpu: Option<usize> = None;
        let mut other: usize = 0;
        while other < MAX_CPUS
            invariant
                0 <= other <= MAX_CPUS,
            decreases MAX_CPUS - other,
        {
            if other != cpu && crate::smp::is_online(other) && !CPUS.on(other).dying.load() {
                let oc = CPUS.on(other);
                let o_thr = oc.rt_throttled.load();
                let ocls = oc.cur_class.load();
                let ort = oc.cur_rt_prio.load();
                if rt_push_beats_target(rem_rt, o_thr, ocls, ort) {
                    target_cpu = Some(other);
                    break;
                }
            }
            other += 1;
        }
        if let Some(dst) = target_cpu {
            let dst_throttled = CPUS.on(dst).rt_throttled.load();
            let (push_task, src_min) = {
                let mut rql = c.rq.lock_inv();
                rq_refresh(rql.borrow_mut(), now);
                let res = if let Some(moved) = rql.borrow_mut().core.rebalance(dst, dst_throttled, 0) {
                    let popped = rq_take_task(rql.borrow_mut(), moved.task_id);
                    sync_rq_meta(c, cpu, rql.borrow());
                    popped
                } else {
                    None
                };
                let src_min = rql.borrow().core.min_vruntime();
                rql.unlock();
                (res, src_min)
            };
            if let Some(pt) = push_task {
                let dc = CPUS.on(dst);
                if crate::smp::is_online(dst) && !dc.dying.load() {
                    let mut drq = dc.rq.lock_inv();
                    let pt_pol = pt.policy.load();
                    let pt_pi = pt.pi_prio.load();
                    if effective_sched_class(pt_pol, pt_pi) == SCHED_CLASS_FAIR {
                        let min_vr = drq.borrow().core.min_vruntime();
                        let old_vr = pt.vruntime.load();
                        let vr = fair_migrate_vruntime(old_vr, src_min, min_vr);
                        if vr != old_vr {
                            pt.vruntime.store(vr);
                        }
                    }
                    pt.cpu.store(dst);
                    pt.on_rq.store(true);
                    rq_enqueue(drq.borrow_mut(), pt, false, false, now);
                    sync_rq_meta(dc, dst, drq.borrow());
                    drq.unlock();
                    resched_cpu(dst);
                } else {
                    pt.on_rq.store(false);
                    pt.state.store(SLEEPING);
                    wake_up(&pt);
                }
            }
        }
    }
    // Active push-to-idle for FAIR tasks left queued behind a waking/continuing task
    // when another online CPU is sitting in tickless NOHZ idle (`WFI`).
    if !next.idle && c.rq_len.load_relaxed() > 0 && !c.dying.load_relaxed() && IDLE_CPU_MASK.load_relaxed() != 0 {
        let mut fair_dst: Option<usize> = None;
        let mut f_other: usize = 0;
        while f_other < MAX_CPUS
            invariant
                0 <= f_other <= MAX_CPUS,
            decreases MAX_CPUS - f_other,
        {
            if f_other != cpu && crate::smp::is_online(f_other) && !CPUS.on(f_other).dying.load() {
                let oc = CPUS.on(f_other);
                if !oc.cur_busy.load_relaxed() && oc.rq_len.load_relaxed() == 0 {
                    fair_dst = Some(f_other);
                    break;
                }
            }
            f_other += 1;
        }
        if let Some(dst) = fair_dst {
            let dst_throttled = CPUS.on(dst).rt_throttled.load();
            let (push_task, src_min) = {
                let mut rql = c.rq.lock_inv();
                rq_refresh(rql.borrow_mut(), now);
                let res = if let Some(moved) = rql.borrow_mut().core.rebalance(dst, dst_throttled, -1) {
                    let popped = rq_take_task(rql.borrow_mut(), moved.task_id);
                    sync_rq_meta(c, cpu, rql.borrow());
                    popped
                } else {
                    None
                };
                let src_min = rql.borrow().core.min_vruntime();
                rql.unlock();
                (res, src_min)
            };
            if let Some(pt) = push_task {
                let dc = CPUS.on(dst);
                if crate::smp::is_online(dst) && !dc.dying.load() {
                    let mut drq = dc.rq.lock_inv();
                    let pt_pol = pt.policy.load();
                    let pt_pi = pt.pi_prio.load();
                    if effective_sched_class(pt_pol, pt_pi) == SCHED_CLASS_FAIR {
                        let min_vr = drq.borrow().core.min_vruntime();
                        let old_vr = pt.vruntime.load();
                        let vr = fair_migrate_vruntime(old_vr, src_min, min_vr);
                        if vr != old_vr {
                            pt.vruntime.store(vr);
                        }
                    }
                    pt.cpu.store(dst);
                    pt.on_rq.store(true);
                    rq_enqueue(drq.borrow_mut(), pt, false, false, now);
                    sync_rq_meta(dc, dst, drq.borrow());
                    drq.unlock();
                    resched_cpu(dst);
                } else {
                    pt.on_rq.store(false);
                    pt.state.store(SLEEPING);
                    wake_up(&pt);
                }
            }
        }
    }

    let next_pol = next.policy.load_relaxed();
    let next_pi = next.pi_prio.load_relaxed();
    let next_cls = if next.idle { SCHED_CLASS_IDLE } else { effective_sched_class(next_pol, next_pi) };
    let next_rt = if next.idle { 0 } else { effective_rt_prio(next_pol, next.rt_prio.load_relaxed(), next_pi) };
    let next_dl = dl_next_or_default(next.idle, next_cls, next.dl_throttled.load_relaxed(), next.dl_abs_deadline.load_relaxed());
    c.cur_class.store(next_cls);
    c.cur_rt_prio.store_relaxed(next_rt);
    c.cur_dl_deadline.store_relaxed(next_dl);
    c.cur_vruntime.store_relaxed(next.vruntime.load_relaxed());
    if !next.idle && cpu < MAX_CPUS {
        let bit = 1u64 << (cpu as u64);
        if (IDLE_CPU_MASK.load_relaxed() & bit) != 0 {
            let _ = IDLE_CPU_MASK.fetch_and(!bit);
        }
    }
    if crate::percpu::is_asymmetric_cpu() {
        if !next.idle && next.id != prev.id {
            update_task_pelt(&next, now, false, cpu);
        }
        if !next.idle {
            let (n_umin, n_umax) = effective_task_uclamp(&next);
            let ua = next.pelt_util_avg.load_relaxed();
            let ue = next.pelt_util_est.load_relaxed();
            let nu = if ue > ua { ue } else { ua };
            let rq_u = c.rq_util_avg.load_relaxed().saturating_add(nu);
            c.rq_util_avg.store_relaxed(if rq_u > PELT_MAX_UTIL { PELT_MAX_UTIL } else { rq_u });
            let cur_rq_min = c.rq_uclamp_min.load_relaxed();
            if n_umin > cur_rq_min { c.rq_uclamp_min.store_relaxed(n_umin); }
            let cur_rq_max = c.rq_uclamp_max.load_relaxed();
            if n_umax > cur_rq_max || c.rq_len.load_relaxed() == 0 {
                c.rq_uclamp_max.store_relaxed(n_umax);
            }
        } else if c.rq_len.load_relaxed() == 0 {
            c.rq_util_avg.store_relaxed(0);
            c.rq_uclamp_min.store_relaxed(0);
            c.rq_uclamp_max.store_relaxed(UCLAMP_MAX_VAL);
        }
        schedutil_update_cluster(cpu);
    }

    c.acct_task.store(next.id);
    if next.id == prev.id {
        let _ = arch_sched_op(ArchSchedOp::CurPreemptSub);
        irq_restore(flags);
        return;
    }
    if prev_state == RUNNING && !prev.idle && need_migrate {
        // move prev off this CPU once it is switched out
        MIGRATE_AFTER_SWITCH.on(cpu).store(1);
    }
    c.switches.fetch_add_relaxed(1);
    prev.switches.fetch_add_relaxed(1);
    if !prev.idle {
        if ran > 0 {
            crate::trace::on_sched_stat_runtime(prev.name, prev.id as u32, ran, prev.vruntime.load_relaxed());
        }
        if prev_state == RUNNING {
            prev.nivcsw.fetch_add_relaxed(1);
            if !need_migrate {
                prev.queued_ns.store_relaxed(now);
            }
        } else {
            let bpc = sched_caller_pc(prev.stack.load_relaxed());
            prev.nvcsw.fetch_add_relaxed(1);
            prev.last_blocked_pc.store_relaxed(bpc);
            crate::trace::on_sched_blocked_reason(prev.id as u32, bpc, false);
        }
    }
    if next.on_cpu.swap(true) {
        let mut l = KLine::new();
        l.push_str("BUG: scheduling ");
        l.push_str(next.name);
        l.push_str(" (id ");
        l.push_dec_u64(next.id);
        l.push_str(") on CPU");
        l.push_dec_u64(cpu as u64);
        l.push_str(" while it is on CPU");
        l.push_dec_u64(next.cpu.load() as u64);
        l.print_line();
    }
    let old_next_cpu = next.cpu.load_relaxed();
    if old_next_cpu != cpu {
        next.cpu.store(cpu);
        if next.switches.load_relaxed() > 0 {
            next.nr_migrations.fetch_add_relaxed(1);
        }
    }
    let cbit = 1u64 << (cpu as u64);
    if (next.cpus_run.load_relaxed() & cbit) == 0 {
        let _ = next.cpus_run.fetch_or(cbit);
    }
    let prev_ptr = arch_sched_op(ArchSchedOp::TaskAsPtr { t: &prev });
    let next_ptr = arch_sched_op(ArchSchedOp::TaskAsPtr { t: &next });
    crate::trace::on_sched_switch(prev.name, prev.id as u32, next.name, next.id as u32);
    crate::pmu::on_context_switch(prev.id, next.id);
    let _ = arch_sched_op(ArchSchedOp::PrevUserSwitchOut {
        prev: &prev,
        voluntary: prev_state != RUNNING,
    });
    crate::exceptions::ENTRY_CPU[cpu].entry_task.store(next_ptr);
    c.cur_busy.store(!next.idle);
    let _ = arch_sched_op(ArchSchedOp::CpuCurrentSet { cpu, t: next });
    // `prev` stays alive: the run queue, a waiter, or LAST below holds a ref.
    LAST.this().store(arch_sched_op(ArchSchedOp::TaskIntoRaw { t: prev }) as usize);
    let mut last_addr: u64 = 0;
    let _ = arch_sched_op(ArchSchedOp::CpuSwitchRaw { prev: prev_ptr, next: next_ptr, out: &mut last_addr });
    // ... and we are back, as `prev`, maybe on another CPU, maybe much later.
    finish_task_switch(last_addr);
    let _ = arch_sched_op(ArchSchedOp::CurPreemptSub);
    irq_restore(flags);
}

/// Per CPU: the Arc of the task being switched away from, kept alive across
/// cpu_switch_to and released by finish_task_switch.
exec static LAST: PerCpu<AtomicUsizeCell> = PerCpu::new(
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
);
exec static MIGRATE_AFTER_SWITCH: PerCpu<AtomicUsizeCell> = PerCpu::new(
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
);

exec static CPU_ACTIVE_PAC_ID: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

/// Install a user thread's EL0 `FEAT_PAuth` keys (APIB/APDA/APDB/APGA live in sysregs,
/// APIA staged in `USER_APIA_{LO,HI}[cpu]` for `ret_to_user`).
/// Must not migrate CPUs between reading `this_cpu()` and updating per-CPU `USER_APIA`.
pub fn install_user_pac_keys(t: &crate::process::Thread) {
    if arch_sched_op(ArchSchedOp::KernelPacStatus) == 0 {
        return;
    }
    let f = irq_save();
    let cpu = this_cpu();
    if cpu < MAX_CPUS {
        crate::exceptions::ENTRY_CPU[cpu].user_apia_lo.store_relaxed(t.pac_keys[0].load_relaxed());
        crate::exceptions::ENTRY_CPU[cpu].user_apia_hi.store_relaxed(t.pac_keys[1].load_relaxed());
        CPU_ACTIVE_PAC_ID[cpu].store_relaxed(t.pac_key_id.load_relaxed());
    }
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApibKeyLo, t.pac_keys[2].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApibKeyHi, t.pac_keys[3].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdaKeyLo, t.pac_keys[4].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdaKeyHi, t.pac_keys[5].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdbKeyLo, t.pac_keys[6].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdbKeyHi, t.pac_keys[7].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApgaKeyLo, t.pac_keys[8].load_relaxed());
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApgaKeyHi, t.pac_keys[9].load_relaxed());
    irq_restore(f);
}

/// `finish_task_switch()`: the previous task is now fully off this CPU.
fn finish_task_switch(last_addr: u64) {
    let mut fp_addr: u64 = 0;
    let mut tpidr: u64 = 0;
    let mut pac_keys = [0u64; 10];
    let mut pac_id: u64 = 0;
    let mut has_pac = false;
    let mut mm_ttbr0: u64 = 0;
    if arch_sched_op(ArchSchedOp::CurUserSwitch {
        out_fp: &mut fp_addr,
        out_tpidr: &mut tpidr,
        out_pac: &mut pac_keys,
        out_pac_id: &mut pac_id,
        out_has_pac: &mut has_pac,
        out_mm_ttbr0: &mut mm_ttbr0,
    }) != 0 {
        let _ = arch_sched_op(ArchSchedOp::ThreadFpLoad { addr: fp_addr });
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteTpidrEl0, tpidr);
        if has_pac {
            let cpu = this_cpu();
            if cpu < MAX_CPUS {
                crate::exceptions::ENTRY_CPU[cpu].user_apia_lo.store_relaxed(pac_keys[0]);
                crate::exceptions::ENTRY_CPU[cpu].user_apia_hi.store_relaxed(pac_keys[1]);
                CPU_ACTIVE_PAC_ID[cpu].store_relaxed(pac_id);
            }
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApibKeyLo, pac_keys[2]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApibKeyHi, pac_keys[3]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdaKeyLo, pac_keys[4]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdaKeyHi, pac_keys[5]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdbKeyLo, pac_keys[6]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApdbKeyHi, pac_keys[7]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApgaKeyLo, pac_keys[8]);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteApgaKeyHi, pac_keys[9]);
        }
        crate::usermm::activate(if mm_ttbr0 != 0 { Some(mm_ttbr0) } else { None });
    } else {
        crate::usermm::activate(None);
    }
    let raw = LAST.this().swap(0);
    let mut prev_opt: Option<Arc<Task>> = None;
    let _ = arch_sched_op(ArchSchedOp::TaskFromRawCheck { raw, last_addr, out: &mut prev_opt });
    let prev = match prev_opt {
        Some(t) => t,
        None => crate::psci::system_off(true),
    };
    // Read prev.state and MIGRATE_AFTER_SWITCH (and free any dead stack)
    // BEFORE clearing prev.on_cpu: once on_cpu is false, another CPU can
    // immediately steal/wake prev, run it to DEAD, free its stack, and
    // reuse that block for a new task.
    let is_dead = prev.state.load_relaxed() == DEAD;
    let migrate = if MIGRATE_AFTER_SWITCH.this().load_relaxed() != 0 {
        MIGRATE_AFTER_SWITCH.this().store_relaxed(0);
        true
    } else {
        false
    };
    if is_dead {
        prev.on_rq.store(false);
        let stk = prev.stack.swap(0);
        if stk != 0 {
            if stk >= crate::highmap::VMALLOC_BASE && stk < crate::highmap::VMALLOC_LIMIT {
                crate::highmap::free_kstack_guarded(stk, 1 << STACK_ORDER);
            } else {
                crate::memory::free_pages(stk, STACK_ORDER);
            }
        }
        unregister_task(prev.id);
        prev.on_cpu.store(false);
        return;
    }
    if migrate {
        prev.state.store(SLEEPING);
    }
    prev.on_cpu.store(false);
    if migrate {
        wake_up(&prev);
    }
}

/// Set once any process has a finite RLIMIT_CPU, and never cleared: until
/// then a context switch pays one load for it.
pub exec static RLIMIT_CPU_USED: AtomicBoolCell = AtomicBoolCell::new(false);

/// Charge `ran` ns of `t` to its process's RLIMIT_CPU total. Called with IRQs
/// off for the task that ran on this CPU.
fn rlimit_cpu_account(t: &Task, ran: u64) {
    if !RLIMIT_CPU_USED.load_relaxed() { return; }
    if let Some(th) = t.thread() {
        let p = &th.process;
        if p.rlimit_cpu_soft.load() != u64::MAX || p.rlimit_cpu_hard.load() != u64::MAX {
            p.rlimit_cpu_run_ns.fetch_add(ran);
        }
    }
}

/// `scheduler_tick()`: called from the timer interrupt on every CPU.
pub fn tick() {
    let c = CPUS.this();
    c.ticks.fetch_add(1);
    crate::trace::on_func("scheduler_tick");
    if !STARTED.load() {
        return;
    }
    let cpu = this_cpu();
    let tick_hint = c.tick_now_ns.load_relaxed();
    let now = if tick_hint != 0 {
        c.tick_now_ns.store_relaxed(0);
        tick_hint
    } else {
        crate::time::now_ns()
    };
    c.watchdog_touch_ns.store_relaxed(now);
    let hz = if crate::time::HZ > 1 { crate::time::HZ } else { 1 };
    let tick_ns = 1_000_000_000u64 / hz;
    let cur = current();
    let cur_pol = cur.policy.load();
    let cur_pi = cur.pi_prio.load();
    let cur_cls = if cur.idle { SCHED_CLASS_IDLE } else { effective_sched_class(cur_pol, cur_pi) };
    let cur_rt = if cur.idle { 0 } else { effective_rt_prio(cur_pol, cur.rt_prio.load(), cur_pi) };

    let rt_st = if cur_cls == SCHED_CLASS_RT || c.rt_throttled.load_relaxed() {
        let rt_delta = if cur_cls == SCHED_CLASS_RT { tick_ns } else { 0 };
        let st = rt_bw_update(
            RtBandwidthState {
                period_start_ns: c.rt_period_start_ns.load(),
                used_ns: c.rt_used_ns.load(),
                throttled: c.rt_throttled.load(),
            },
            rt_delta,
            now,
            SCHED_RT_PERIOD_US.load(),
            SCHED_RT_RUNTIME_US.load(),
        );
        c.rt_period_start_ns.store(st.period_start_ns);
        c.rt_used_ns.store(st.used_ns);
        c.rt_throttled.store(st.throttled);
        st
    } else {
        RtBandwidthState { period_start_ns: 0, used_ns: 0, throttled: false }
    };

    if cur.idle {
        if c.rq_len.load() > 0 {
            c.need_resched.store(true);
        } else {
            c.rq_util_avg.store_relaxed(0);
            c.rq_uclamp_min.store_relaxed(0);
            c.rq_uclamp_max.store_relaxed(UCLAMP_MAX_VAL);
            schedutil_update_cluster(cpu);
            let bt = c.balance_ticks.fetch_add(1);
            if bt & 15 == (cpu as u64 & 15) {
                let online = crate::smp::online_mask();
                let mut dying = 0u64;
                let mut loads = [0usize; MAX_CPUS];
                let mut i: usize = 0;
                while i < MAX_CPUS
                    invariant
                        0 <= i <= MAX_CPUS,
                        loads@.len() == MAX_CPUS,
                    decreases MAX_CPUS - i,
                {
                    let s = CPUS.on(i);
                    if s.dying.load() { dying = dying | (1u64 << (i as u64)); }
                    let busy = if s.cur_busy.load() { 1usize } else { 0usize };
                    loads[i] = busy.saturating_add(s.rq_len.load());
                    i += 1;
                }
                if find_busiest_cpu_scalable(&[online], &[dying], &loads, cpu, MAX_CPUS).is_some() {
                    c.need_resched.store(true);
                }
            }
        }
        return;
    }

    if let Some(t) = cur.thread() {
        let p = &t.process;
        if let Some(until) = crate::cgroup::account_cpu_ns(p.pid, tick_ns) {
            p.cg_cpu_throttle_until.store_relaxed(until);
            c.need_resched.store(true);
        }
        let soft = p.rlimit_cpu_soft.load();
        let hard = p.rlimit_cpu_hard.load();
        if soft != u64::MAX || hard != u64::MAX {
            // The whole process, as Linux's group CPU timer: every thread's
            // time up to its last tick or switch, plus this one's since.
            let since = delta_ns(now, c.last_switch_ns.load());
            let secs = p.rlimit_cpu_run_ns.load().saturating_add(since) / 1_000_000_000;
            match rlimit_cpu_action(secs, soft, hard) {
                2 => crate::signal::send_process(p, 9),
                1 => {
                    let prev = p.rlimit_cpu_sent.load();
                    if secs >= prev && p.rlimit_cpu_sent.compare_exchange(prev, secs.saturating_add(1)).is_ok() {
                        crate::signal::send_process(p, 24);
                    }
                }
                _ => {}
            }
        }
    }

    let rq_rt = c.rq_max_rt_prio.load();
    if !cur.idle && crate::percpu::is_asymmetric_cpu() {
        update_task_pelt(cur, now, true, cpu);
        let (c_umin, c_umax) = effective_task_uclamp(cur);
        let ua = cur.pelt_util_avg.load_relaxed();
        let ue = cur.pelt_util_est.load_relaxed();
        let cu = if ue > ua { ue } else { ua };
        if c.rq_len.load_relaxed() == 0 {
            c.rq_util_avg.store_relaxed(if cu > PELT_MAX_UTIL { PELT_MAX_UTIL } else { cu });
            c.rq_uclamp_min.store_relaxed(c_umin);
            c.rq_uclamp_max.store_relaxed(c_umax);
        } else {
            let cur_u = c.rq_util_avg.load_relaxed();
            if cu > cur_u { c.rq_util_avg.store_relaxed(cu); }
            let rmin = c.rq_uclamp_min.load_relaxed();
            if c_umin > rmin { c.rq_uclamp_min.store_relaxed(c_umin); }
        }
        schedutil_update_cluster(cpu);
        if cur_cls == SCHED_CLASS_FAIR {
            let mut caps_t = [SCHED_CAPACITY_SCALE; MAX_CPUS];
            let mut ci_t: usize = 0;
            while ci_t < MAX_CPUS
                invariant
                    0 <= ci_t <= MAX_CPUS,
                    caps_t@.len() == MAX_CPUS,
                decreases MAX_CPUS - ci_t,
            {
                caps_t[ci_t] = crate::percpu::cpu_capacity(ci_t);
                ci_t += 1;
            }
            if eas_is_misfit(cpu, task_eff_util(cur), c_umin, c_umax, cur.allowed.load_relaxed(), crate::smp::online_mask(), 0, &caps_t) {
                cur.eas_dirty.store_relaxed(true);
                c.need_resched.store(true);
            }
        }
    }
    if cur_cls == SCHED_CLASS_DL {
        let st = DlRuntime {
            runtime_ns: cur.dl_runtime.load(),
            deadline_ns: cur.dl_deadline.load(),
            period_ns: cur.dl_period.load(),
            rem_runtime_ns: cur.dl_rem.load(),
            abs_deadline_ns: cur.dl_abs_deadline.load(),
            throttled: cur.dl_throttled.load(),
        };
        if dl_params_valid(st.runtime_ns, st.deadline_ns, st.period_ns) {
            let st_ok = if st.rem_runtime_ns <= st.runtime_ns {
                st
            } else {
                DlRuntime { rem_runtime_ns: st.runtime_ns, ..st }
            };
            let nxt = dl_consume_runtime(st_ok, tick_ns, now);
            cur.dl_rem.store(nxt.rem_runtime_ns);
            cur.dl_abs_deadline.store(nxt.abs_deadline_ns);
            cur.dl_throttled.store(nxt.throttled);
            c.cur_dl_deadline.store(nxt.abs_deadline_ns);
            if nxt.throttled {
                c.need_resched.store(true);
            }
        }
    } else if cur_cls == SCHED_CLASS_RT {
        if rt_st.throttled || rq_rt > cur_rt {
            c.need_resched.store(true);
        } else if policy_base(cur_pol) == SCHED_RR {
            let left = cur.slice_ticks.load();
            let q = if left <= 1 {
                rr_timeslice_ticks(SCHED_RR_TIMESLICE_MS.load(), crate::time::HZ as u32)
            } else {
                0
            };
            let (next_left, set_yielded, need_resched) = rr_tick_step(left, cur_rt, rq_rt, q);
            cur.slice_ticks.store(next_left);
            if set_yielded {
                cur.yielded.store(true);
            }
            if need_resched {
                c.need_resched.store(true);
            }
        }
        // SCHED_FIFO is never preempted on tick by equal/lower priority tasks.
    } else {
        if (rq_rt > 0 && !rt_st.throttled) || rq_rt == 100 {
            c.need_resched.store(true);
        } else {
            if cur_cls == SCHED_CLASS_FAIR {
                c.acct_seq.fetch_add(1);
                let tnow = crate::time::now_ns();
                let lsw = c.last_switch_ns.load_relaxed();
                let ran_t = delta_ns(tnow, lsw);
                c.last_switch_ns.store(tnow);
                cur.runtime_ns.fetch_add(ran_t);
                c.acct_seq.fetch_add(1);
                rlimit_cpu_account(cur, ran_t);
                c.busy_ns.fetch_add_relaxed(ran_t);
                let ag_en = SCHED_AUTOGROUP_ENABLED.load() != 0;
                let mut dv = autogroup_weighted_delta(
                    ran_t,
                    cur.nice.load_relaxed(),
                    cur.autogroup_nice.load_relaxed(),
                    ag_en,
                    1,
                );
                if crate::cgroup::CPU_WEIGHT_CUSTOM.load_relaxed() {
                    let cg_w = match cur.thread() {
                        Some(t) => crate::cgroup::cpu_weight_of_proc(&t.process),
                        None => 100,
                    };
                    dv = cgroup_weighted_delta(dv, cg_w);
                }
                let nvr = advance_vruntime(cur.vruntime.load_relaxed(), dv, 0);
                cur.vruntime.store_relaxed(nvr);
                c.cur_vruntime.store_relaxed(nvr);
            }
            let left = cur.slice_ticks.load_relaxed();
            let (next_left, resched) = next_slice_tick(left, cur.nice.load_relaxed());
            cur.slice_ticks.store_relaxed(next_left);
            if resched
                && c.rq_len.load_relaxed() > 0
                && (cur_cls != SCHED_CLASS_FAIR
                    || cur.vruntime.load_relaxed() >= c.rq_head_vruntime.load_relaxed())
            {
                c.need_resched.store(true);
            }
        }
    }
}

/// Called at the end of an IRQ taken from EL1: `arm64_preempt_schedule_irq()`.
pub fn irq_exit_preempt() {
    let c = CPUS.this();
    if STARTED.load() && c.need_resched.load()
        && preempt_count() == 0 && c.in_irq.load() == 0
    {
        schedule();
    }
}

/// The idle loop: anything to run? Otherwise quiescent, and wait for an
/// interrupt with interrupts masked, so a wakeup between the check and the
/// `wfi` / `PSCI CPU_SUSPEND` is not lost -- a pending interrupt ends it even
/// while masked. Shallow idle uses `wfi` for lowest wakeup latency; prolonged
/// idle (>= 64 consecutive empty iterations) uses PSCI retention standby when
/// firmware advertises DT `/cpus/idle-states` (`arm,idle-state`).
#[verifier::exec_allows_no_decreases_clause]
pub fn idle_loop() -> ! {
    let mut idle_streak: u32 = 0;
    loop {
        let cpu = this_cpu();
        crate::rcu::note_qs(cpu);
        crate::hotplug::maybe_die(cpu);
        let f = irq_save();
        let c = CPUS.this();
        let empty = {
            let rq = c.rq.lock_inv();
            let is_e = rq.borrow().core.is_empty();
            rq.unlock();
            is_e
        };
        let work = c.need_resched.load() || !empty;
        if !work {
            let t_idle0 = crate::time::now_ns();
            let stopped = crate::time::tick_nohz_idle_enter();
            let mut cstate: usize = 0;
            if stopped {
                // Guard against irq_exit_preempt() switching away inside irq_restore(f)
                // before tick_nohz_idle_exit() clears tick_stopped and re-arms the 4 ms tick.
                preempt_disable();
            }
            if cpu < MAX_CPUS {
                let bit = 1u64 << (cpu as u64);
                if (IDLE_CPU_MASK.load_relaxed() & bit) == 0 {
                    let _ = IDLE_CPU_MASK.fetch_or(bit);
                }
            }
            if idle_streak >= 64u32 && crate::psci::has_dt_standby_idle() {
                cstate = 1;
                crate::trace::on_cpu_idle(1, cpu);
                let t0 = crate::clock::counter();
                let rc = crate::psci::cpu_suspend_standby(crate::psci::dt_idle_standby_param());
                let dt = crate::clock::counter().wrapping_sub(t0);
                if rc != crate::psci::PSCI_RET_SUCCESS || dt < 64u64 {
                    idle_streak = 0;
                    crate::sysreg::wfi();
                }
            } else {
                idle_streak = idle_streak.saturating_add(1);
                crate::trace::on_cpu_idle(0, cpu);
                crate::sysreg::wfi();
            }
            if cpu < MAX_CPUS {
                let bit = 1u64 << (cpu as u64);
                if (IDLE_CPU_MASK.load_relaxed() & bit) != 0 {
                    let _ = IDLE_CPU_MASK.fetch_and(!bit);
                }
            }
            // Restore IRQs BEFORE tick_nohz_idle_exit() so any pending level-triggered
            // arch timer PPI fires immediately before CNTV_CVAL_EL0 is reprogrammed.
            irq_restore(f);
            crate::trace::on_cpu_idle(u32::MAX, cpu);
            let idle_dur = crate::time::now_ns().saturating_sub(t_idle0);
            crate::obs::record_cstate(cpu, cstate, idle_dur);
            let last_irq = crate::gic::last_irq(cpu);
            let (wreason, rname) = match crate::gic::irq_source_kind(last_irq) {
                0 => (crate::obs::WAKE_IPI, "ipi"),
                1 => (crate::obs::WAKE_TIMER, "timer"),
                _ => (crate::obs::WAKE_IRQ, "irq"),
            };
            crate::obs::record_wakeup_reason(wreason, if stopped { idle_dur } else { 0 });
            crate::trace::on_wakeup_event(rname, last_irq as u64, idle_dur);
            if stopped {
                let f2 = irq_save();
                crate::time::tick_nohz_idle_exit();
                irq_restore(f2);
                preempt_enable();
            }
        } else {
            idle_streak = 0;
            irq_restore(f);
        }
        schedule();
    }
}

// ---- sleeping ---------------------------------------------------------------------

exec static WQ_CLASS: LockClass = LockClass::new("wait_queue");

fn remove_waiter_by_id(w: &mut VecDeque<Arc<Task>>, id: u64) {
    let n = w.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
        decreases n - i,
    {
        if let Some(t) = w.pop_front() {
            if t.id != id {
                w.push_back(t);
            }
        }
        i += 1;
    }
}

/// `wait_queue_head_t`.
pub struct WaitQueue {
    waiters: SpinLock<VecDeque<Arc<Task>>>,
    waiter_count: AtomicU32Cell,
    queued_count: AtomicU32Cell,
}

impl WaitQueue {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn has_waiters_relaxed(&self) -> bool {
        self.waiter_count.load_relaxed() != 0
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn has_waiters_seqcst(&self) -> bool {
        self.waiter_count.load() != 0
    }
    pub const fn new() -> WaitQueue {
        WaitQueue {
            waiters: SpinLock::new(&WQ_CLASS, VecDeque::new()),
            waiter_count: AtomicU32Cell::new(0),
            queued_count: AtomicU32Cell::new(0),
        }
    }
    /// A queue with its own lock class, as each init_waitqueue_head() site
    /// has its own lockdep key: queues that nest in opposite orders with
    /// other locks are then told apart.
    pub const fn with_class(c: &'static LockClass) -> WaitQueue {
        WaitQueue {
            waiters: SpinLock::new(c, VecDeque::new()),
            waiter_count: AtomicU32Cell::new(0),
            queued_count: AtomicU32Cell::new(0),
        }
    }

    /// `wait_event(wq, cond())`.
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[verifier::exec_allows_no_decreases_clause]
    fn wait_until_inner<F: Fn() -> bool>(&self, cond: F, check_hung_task: bool)
        requires
            cond.requires(()),
    {
        sync::lockdep::might_sleep("wait_event");
        let mut have_start = false;
        let mut start_jiffies: u64 = 0;
        loop
            invariant
                cond.requires(()),
        {
            let me = current_arc();
            {
                let mut w = self.waiters.lock_irqsave();
                let _ = self.waiter_count.fetch_add(1);
                me.state.store(SLEEPING);
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
                if cond() {
                    me.state.store(RUNNING);
                    me.sleep_start_ns.store_relaxed(0);
                    remove_waiter_by_id(&mut *w, me.id);
                    self.queued_count.store(w.len() as u32);
                    let _ = self.waiter_count.fetch_sub(1);
                    return;
                }
                if !have_start {
                    start_jiffies = crate::time::JIFFIES.load_relaxed();
                    have_start = true;
                }
                w.push_back(me.clone());
                self.queued_count.store(w.len() as u32);
            }
            vfs::vops::drop_val(me);
            schedule();
            let _ = self.waiter_count.fetch_sub(1);
            if self.queued_count.load_relaxed() == 0 && cond() {
                if check_hung_task {
                    let timeout_sec = crate::time::HUNG_TASK_TIMEOUT_SECS.load_relaxed();
                    if timeout_sec > 0 {
                        let dj = crate::time::JIFFIES.load_relaxed().saturating_sub(start_jiffies);
                        let tick_ns = 1_000_000_000u64 / (crate::time::HZ as u64);
                        if dj >= timeout_sec.saturating_mul(crate::time::HZ as u64)
                            && hung_task_expired(dj.saturating_mul(tick_ns), 0, timeout_sec)
                        {
                            crate::time::HUNG_TASK_COUNT.fetch_add(1);
                        }
                    }
                }
                return;
            }
        }
    }

    pub fn wait_until<F: Fn() -> bool>(&self, cond: F)
        requires
            cond.requires(()),
    {
        self.wait_until_inner(cond, true);
    }

    pub fn wait_until_no_hung_task<F: Fn() -> bool>(&self, cond: F)
        requires
            cond.requires(()),
    {
        self.wait_until_inner(cond, false);
    }

    /// wait_event_interruptible_timeout(): until `cond`, a signal for the
    /// calling task (if `interruptible`), or `deadline` (now_ns() time).
    /// Returns whether `cond` held.
    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    #[verifier::exec_allows_no_decreases_clause]
    pub fn wait_until_deadline_ref<F: Fn() -> bool>(&self, cond: &F, deadline: Option<u64>, interruptible: bool) -> bool
        requires
            cond.requires(()),
    {
        sync::lockdep::might_sleep("wait_event_timeout");
        loop
            invariant
                cond.requires(()),
        {
            if interruptible && locks_held() == 0 {
                crate::signal::maybe_stop_current();
                if crate::cgroup::should_freeze_current() {
                    crate::cgroup::park_if_frozen();
                }
            }
            let me = current_arc();
            let mut park_now = false;
            let mut ret_val: Option<bool> = None;
            preempt_disable();
            {
                let mut w = self.waiters.lock_irqsave();
                let _ = self.waiter_count.fetch_add(1);
                me.state.store(SLEEPING);
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
                let ok = cond();
                let expired = match deadline {
                    Some(d) => crate::time::now_ns() >= d,
                    None => false,
                };
                let frz = interruptible && locks_held() == 0 && crate::cgroup::should_freeze_current();
                let stop = expired || (interruptible && (crate::signal::pending_for_current() || frz));
                if ok || stop {
                    me.state.store(RUNNING);
                    remove_waiter_by_id(&mut *w, me.id);
                    self.queued_count.store(w.len() as u32);
                    let _ = self.waiter_count.fetch_sub(1);
                    if !ok && frz && !expired && !crate::signal::pending_for_current() {
                        park_now = true;
                    } else {
                        ret_val = Some(ok);
                    }
                } else {
                    w.push_back(me.clone());
                    self.queued_count.store(w.len() as u32);
                }
            }
            if let Some(rv) = ret_val {
                preempt_enable();
                return rv;
            }
            if park_now {
                preempt_enable();
                vfs::vops::drop_val(me);
                crate::cgroup::park_if_frozen();
                continue;
            }
            let timer_handle = if let Some(d) = deadline {
                let rem = d.saturating_sub(crate::time::now_ns());
                let slack = if interruptible { crate::time::current_timerslack_ns() } else { 0 };
                Some(crate::time::start_timer_range_id(rem, slack, crate::time::Action::Wake(me.clone())))
            } else {
                None
            };
            vfs::vops::drop_val(me);
            let _ = arch_sched_op(ArchSchedOp::CompilerFenceSeqCst);
            let _ = arch_sched_op(ArchSchedOp::CurPreemptSub);
            schedule();
            if let Some((tcpu, tseq)) = timer_handle {
                let _ = crate::time::cancel_timer(tcpu, tseq);
            }
            let _ = self.waiter_count.fetch_sub(1);
            if self.queued_count.load_relaxed() == 0 && cond() {
                return true;
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    pub fn wait_until_interruptible<F: Fn() -> bool>(&self, cond: F)
        requires
            cond.requires(()),
    {
        let _ = self.wait_until_deadline_ref(&cond, None, true);
    }

    #[cfg_attr(not(verus_keep_ghost), track_caller)]
    pub fn wait_until_deadline<F: Fn() -> bool>(&self, cond: F, deadline: Option<u64>, interruptible: bool) -> bool
        requires
            cond.requires(()),
    {
        self.wait_until_deadline_ref(&cond, deadline, interruptible)
    }

    pub fn wake_one(&self) -> bool {
        // Dekker barrier (Linux `wq_has_sleeper()` `smp_mb()`): order caller's
        // condition update before reading `waiter_count`, pairing with the
        // `FenceSeqCst` in `wait_until` / `wait_until_deadline_ref`.
        crate::sysreg::fence_seq_cst();
        if self.waiter_count.load_relaxed() == 0 {
            return false;
        }
        let t = {
            let mut w = self.waiters.lock_irqsave();
            let t = w.pop_front();
            self.queued_count.store(w.len() as u32);
            t
        };
        match t {
            Some(t) => { wake_up(&t); true }
            None => false,
        }
    }

    pub fn wake_all(&self) -> usize {
        // Dekker barrier (Linux `wq_has_sleeper()` `smp_mb()`): order caller's
        // condition update before reading `waiter_count`, pairing with the
        // `FenceSeqCst` in `wait_until` / `wait_until_deadline_ref`.
        crate::sysreg::fence_seq_cst();
        self.wake_all_nofence()
    }

    pub fn wake_all_nofence(&self) -> usize {
        if self.waiter_count.load_relaxed() == 0 {
            return 0;
        }
        let mut one: Option<Arc<Task>> = None;
        let all_opt: Option<VecDeque<Arc<Task>>> = {
            let mut w = self.waiters.lock_irqsave();
            let wn = w.len();
            if wn == 0 {
                self.queued_count.store(0);
                None
            } else if wn == 1 {
                one = w.pop_front();
                self.queued_count.store(0);
                None
            } else {
                let rep = vops::mem_replace(&mut *w, VecDeque::new());
                self.queued_count.store(0);
                Some(rep)
            }
        };
        if let Some(t) = one {
            wake_up(&t);
            return 1;
        }
        let Some(mut q) = all_opt else {
            return 0;
        };
        let n = q.len();
        while q.len() > 0
            decreases q@.len(),
        {
            if let Some(t) = q.pop_front() {
                wake_up(&t);
            }
        }
        n
    }

    /// Synchronous wakeup variant (`WF_SYNC`) for pipe/IPC writers that are
    /// likely about to block awaiting a reply.
    pub fn wake_all_sync(&self) -> usize {
        crate::sysreg::fence_seq_cst();
        self.wake_all_sync_nofence()
    }

    pub fn wake_all_sync_nofence(&self) -> usize {
        if self.waiter_count.load_relaxed() == 0 {
            return 0;
        }
        let mut one: Option<Arc<Task>> = None;
        let all_opt: Option<VecDeque<Arc<Task>>> = {
            let mut w = self.waiters.lock_irqsave();
            let wn = w.len();
            if wn == 0 {
                self.queued_count.store(0);
                None
            } else if wn == 1 {
                one = w.pop_front();
                self.queued_count.store(0);
                None
            } else {
                let rep = vops::mem_replace(&mut *w, VecDeque::new());
                self.queued_count.store(0);
                Some(rep)
            }
        };
        if let Some(t) = one {
            wake_up_sync(&t);
            return 1;
        }
        let Some(mut q) = all_opt else {
            return 0;
        };
        let n = q.len();
        while q.len() > 0
            decreases q@.len(),
        {
            if let Some(t) = q.pop_front() {
                wake_up_sync(&t);
            }
        }
        n
    }
}

/// `struct completion`.
pub struct Completion {
    done: AtomicU32Cell,
    wq: WaitQueue,
}

impl Completion {
    pub const fn new() -> Completion {
        Completion { done: AtomicU32Cell::new(0), wq: WaitQueue::new() }
    }
    pub fn complete(&self) {
        self.done.fetch_add(1);
        self.wq.wake_one();
    }
    pub fn complete_all(&self) {
        self.done.store(u32::MAX / 2);
        self.wq.wake_all();
    }
    pub fn wait(&self) {
        self.wq.wait_until(|| -> bool {
            let d = self.done.load();
            d > 0 && self.done.compare_exchange(d, d - 1).is_ok()
        });
    }
    pub fn is_done(&self) -> bool {
        self.done.load() > 0
    }
}

/// Voluntary reschedule point: `cond_resched()`.
pub fn cond_resched() {
    if preempt_count() == 0 && CPUS.this().need_resched.load() {
        schedule();
    }
}

/// Mark the scheduler live on this CPU: from here on, held-lock stacks are
/// per task and preemption acts.
pub fn start() {
    STARTED.store(true);
}

/// Move every task queued on `cpu` elsewhere (hotplug).
pub fn migrate_all_from(cpu: usize) -> usize {
    let tasks: Vec<Arc<Task>> = {
        let c = CPUS.on(cpu);
        let mut rq = c.rq.lock_irqsave_inv();
        rq.borrow_mut().core.clear();
        let taken = vops::mem_replace(&mut rq.borrow_mut().tasks, Vec::new());
        sync_rq_meta(c, cpu, rq.borrow());
        rq.unlock();
        taken
    };
    let n = tasks.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == tasks@.len(),
        decreases n - i,
    {
        let t = &tasks[i];
        t.on_rq.store(false);
        t.state.store(SLEEPING);
        wake_up(t);
        i += 1;
    }
    n
}

/// Put tasks parked for `cpu` while it was offline back on its queue.
pub fn unpark(cpu: usize) {
    let mut tasks: VecDeque<Arc<Task>> = {
        let mut pk_g = CPUS.on(cpu).parked.lock_irqsave();
        vops::mem_replace(pk_g.borrow_mut(), VecDeque::new())
    };
    while tasks.len() > 0
        decreases tasks@.len(),
    {
        if let Some(t) = tasks.pop_front() {
            t.on_rq.store(false);
            t.state.store(SLEEPING);
            wake_up(&t);
        }
    }
}

// ---- Stage 2 Scheduler, Autogroup & RT Bandwidth Seams ----

/// Apply updated scheduler policy / RT priority / deadline parameters to a live `Task`.
pub fn set_task_scheduler(t: &Arc<Task>, policy: u32, rt_prio: i32, dl: [u64; 3]) {
    let base = policy_base(policy);
    t.policy.store(base);
    if base == SCHED_FIFO || base == SCHED_RR {
        let rp = clamp_rt_prio(rt_prio);
        t.rt_prio.store(rp);
        if base == SCHED_RR {
            t.slice_ticks.store(
                rr_timeslice_ticks(SCHED_RR_TIMESLICE_MS.load(), crate::time::HZ as u32),
            );
        }
    } else {
        t.rt_prio.store(0);
    }
    if base == SCHED_DEADLINE && dl_params_valid(dl[0], dl[1], dl[2]) {
        let st = dl_init_state(dl[0], dl[1], dl[2], crate::time::now_ns());
        t.dl_runtime.store(st.runtime_ns);
        t.dl_deadline.store(st.deadline_ns);
        t.dl_period.store(st.period_ns);
        t.dl_abs_deadline.store(st.abs_deadline_ns);
        t.dl_rem.store(st.rem_runtime_ns);
        t.dl_throttled.store(st.throttled);
    } else {
        t.dl_runtime.store(0);
        t.dl_deadline.store(0);
        t.dl_period.store(0);
        t.dl_abs_deadline.store(u64::MAX);
        t.dl_throttled.store(false);
    }
    let cpu = t.cpu.load();
    if cpu < MAX_CPUS {
        let c = CPUS.on(cpu);
        {
            let mut rq = c.rq.lock_irqsave_inv();
            rq_refresh(rq.borrow_mut(), crate::time::now_ns());
            sync_rq_meta(c, cpu, rq.borrow());
            rq.unlock();
        }
        resched_cpu(cpu);
    }
    if arch_sched_op(ArchSchedOp::CurrentId) == t.id {
        let c = CPUS.this();
        let pi = t.pi_prio.load();
        let cls = effective_sched_class(base, pi);
        let rt = effective_rt_prio(base, t.rt_prio.load(), pi);
        c.cur_class.store(cls);
        c.cur_rt_prio.store(rt);
        c.cur_dl_deadline.store(t.dl_abs_deadline.load());
        if c.rq_max_rt_prio.load() > rt || (cls >= SCHED_CLASS_FAIR && c.rq_max_rt_prio.load() > 0) {
            schedule();
        } else if cls < SCHED_CLASS_FAIR && crate::percpu::is_asymmetric_cpu()
            && crate::percpu::cpu_capacity(this_cpu()) < SCHED_CAPACITY_SCALE
        {
            t.eas_dirty.store(true);
            schedule();
        }
    }
}

pub fn set_task_uclamp(t: &Arc<Task>, umin: u32, umax: u32, cg_id: u64) {
    let (cg_min, cg_max) = crate::cgroup::v2_uclamp_bounds(cg_id);
    let (eff_min, eff_max) = effective_uclamp(
        umin,
        umax,
        cg_min,
        cg_max,
        SYS_UCLAMP_MIN.load(),
        SYS_UCLAMP_MAX.load(),
    );
    t.uclamp_min.store(eff_min);
    t.uclamp_max.store(eff_max);
    t.eas_dirty.store(true);
    crate::trace::on_sched_util_clamp(t.id as u32, eff_min, eff_max);
    let cpu = t.cpu.load();
    if cpu < MAX_CPUS {
        let c = CPUS.on(cpu);
        let cur_min = c.rq_uclamp_min.load_relaxed();
        let (tot_min, tot_max) = effective_task_uclamp(t);
        if tot_min > cur_min {
            c.rq_uclamp_min.store_relaxed(tot_min);
        }
        if c.rq_len.load_relaxed() == 0 {
            c.rq_uclamp_max.store_relaxed(tot_max);
        }
        schedutil_update_cluster(cpu);
        if crate::percpu::is_asymmetric_cpu() {
            let mut caps = [SCHED_CAPACITY_SCALE; MAX_CPUS];
            let mut ci: usize = 0;
            while ci < MAX_CPUS
                invariant 0 <= ci <= MAX_CPUS, caps@.len() == MAX_CPUS,
                decreases MAX_CPUS - ci,
            {
                caps[ci] = crate::percpu::cpu_capacity(ci);
                ci += 1;
            }
            if eas_is_misfit(cpu, task_eff_util(t), tot_min, tot_max, t.allowed.load(), crate::smp::online_mask(), 0, &caps) {
                resched_cpu(cpu);
            }
        }
    }
}

pub fn snapshot_task_sched(t: &Arc<Task>) -> image_io::binder::BinderSchedState {
    let (umin, umax) = effective_task_uclamp(t);
    image_io::binder::BinderSchedState {
        policy: t.policy.load(),
        rt_prio: t.rt_prio.load(),
        pi_prio: t.pi_prio.load(),
        nice: t.nice.load(),
        uclamp_min: umin,
        uclamp_max: umax,
    }
}

pub fn apply_binder_boost(t: &Arc<Task>, st: image_io::binder::BinderSchedState) {
    let eff_min = if st.uclamp_min > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { st.uclamp_min };
    let eff_max = if st.uclamp_max > UCLAMP_MAX_VAL {
        UCLAMP_MAX_VAL
    } else if st.uclamp_max < eff_min {
        eff_min
    } else {
        st.uclamp_max
    };
    if t.nice.load_relaxed() == st.nice
        && t.uclamp_min.load_relaxed() == eff_min
        && t.uclamp_max.load_relaxed() == eff_max
        && t.pi_prio.load_relaxed() == st.pi_prio
    {
        return;
    }
    t.set_nice(st.nice);
    t.uclamp_min.store(eff_min);
    t.uclamp_max.store(eff_max);
    t.eas_dirty.store(true);
    t.set_pi_prio(st.pi_prio);
    crate::trace::on_sched_util_clamp(t.id as u32, eff_min, eff_max);
    let cpu = t.cpu.load();
    if cpu < MAX_CPUS {
        let c = CPUS.on(cpu);
        let (tot_min, tot_max) = effective_task_uclamp(t);
        if tot_min > c.rq_uclamp_min.load_relaxed() {
            c.rq_uclamp_min.store_relaxed(tot_min);
        }
        if c.rq_len.load_relaxed() == 0 {
            c.rq_uclamp_max.store_relaxed(tot_max);
        }
        schedutil_update_cluster(cpu);
        if crate::percpu::is_asymmetric_cpu() {
            let mut caps = [SCHED_CAPACITY_SCALE; MAX_CPUS];
            let mut ci: usize = 0;
            while ci < MAX_CPUS
                invariant 0 <= ci <= MAX_CPUS, caps@.len() == MAX_CPUS,
                decreases MAX_CPUS - ci,
            {
                caps[ci] = crate::percpu::cpu_capacity(ci);
                ci += 1;
            }
            if eas_is_misfit(cpu, task_eff_util(t), tot_min, tot_max, t.allowed.load(), crate::smp::online_mask(), 0, &caps) {
                resched_cpu(cpu);
            }
        }
    }
}

// ---- Phase 3: ADPF (Android Dynamic Performance Framework) Session Manager ----

const ADPF_MAX_SESSIONS: usize = 16;

struct AdpfSession {
    active: bool,
    id: u32,
    st: AdpfHintState,
    tids: Vec<u32>,
}

impl AdpfSession {
    const fn empty() -> (s: Self) {
        AdpfSession {
            active: false,
            id: 0,
            st: AdpfHintState::new(16_666_667),
            tids: Vec::new(),
        }
    }
}

struct AdpfTable {
    sessions: [AdpfSession; ADPF_MAX_SESSIONS],
}

impl AdpfTable {
    const fn new() -> (t: Self) {
        AdpfTable {
            sessions: [
                AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(),
                AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(),
                AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(),
                AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(), AdpfSession::empty(),
            ],
        }
    }
}

exec static ADPF_SESSIONS: SpinLock<AdpfTable> = SpinLock::new(&ADPF_LOCK, AdpfTable::new());

fn adpf_resolve_tasks(tids: &[u32]) -> Vec<Arc<Task>> {
    let mut out: Vec<Arc<Task>> = Vec::new();
    let mut threads: Vec<Arc<crate::process::Thread>> = Vec::new();
    {
        let tbl = crate::process::TIDS.lock_irqsave();
        let mut i: usize = 0;
        while i < tids.len()
            invariant i <= tids@.len(),
            decreases tids@.len() - i,
        {
            if let Some(th) = tbl.get(&tids[i]) {
                threads.push(th.clone());
            }
            i += 1;
        }
    }
    let mut j: usize = 0;
    while j < threads.len()
        invariant j <= threads@.len(),
        decreases threads@.len() - j,
    {
        if let Some(k) = threads[j].task_get() {
            out.push(k);
        }
        j += 1;
    }
    out
}

fn adpf_apply_boost_to_tasks(tids: &[u32], boost_min: u32) {
    let tasks = adpf_resolve_tasks(tids);
    let mut caps = [SCHED_CAPACITY_SCALE; MAX_CPUS];
    let mut ci: usize = 0;
    while ci < MAX_CPUS
        invariant ci <= MAX_CPUS, caps@.len() == MAX_CPUS,
        decreases MAX_CPUS - ci,
    {
        caps[ci] = crate::percpu::cpu_capacity(ci);
        ci += 1;
    }
    let asym = crate::percpu::is_asymmetric_cpu();
    let online = crate::smp::online_mask();
    let mut cur_touched = false;
    let cur_id = arch_sched_op(ArchSchedOp::CurrentId);
    let mut i: usize = 0;
    while i < tasks.len()
        invariant i <= tasks@.len(),
        decreases tasks@.len() - i,
    {
        let t = &tasks[i];
        t.adpf_boost_min.store(boost_min);
        t.eas_dirty.store(true);
        let (tot_min, tot_max) = effective_task_uclamp(t);
        crate::trace::on_sched_util_clamp(t.id as u32, tot_min, tot_max);
        let cpu = t.cpu.load();
        if cpu < MAX_CPUS {
            let cs = CPUS.on(cpu);
            if tot_min > cs.rq_uclamp_min.load_relaxed() {
                cs.rq_uclamp_min.store_relaxed(tot_min);
            }
            schedutil_update_cluster(cpu);
            if asym && eas_is_misfit(cpu, task_eff_util(t), tot_min, tot_max, t.allowed.load(), online, 0, &caps) {
                if t.id == cur_id {
                    cur_touched = true;
                } else {
                    resched_cpu(cpu);
                }
            }
        }
        i += 1;
    }
    if cur_touched {
        schedule();
    }
}

pub fn proc_adpf_read() -> String {
    let g = ADPF_SESSIONS.lock_irqsave();
    let mut s = String::from("# adpf sessions\n");
    let mut i: usize = 0;
    while i < ADPF_MAX_SESSIONS
        invariant i <= ADPF_MAX_SESSIONS,
        decreases ADPF_MAX_SESSIONS - i,
    {
        let sess = &g.sessions[i];
        if sess.active {
            s.push_str("session=");
            vops::push_dec_u64(&mut s, sess.id as u64);
            s.push_str(" target_ns=");
            vops::push_dec_u64(&mut s, sess.st.target_ns);
            s.push_str(" boost_uclamp_min=");
            vops::push_dec_u64(&mut s, sess.st.boost_uclamp_min as u64);
            s.push_str(" frames=");
            vops::push_dec_u64(&mut s, sess.st.frames_reported);
            s.push_str(" misses=");
            vops::push_dec_u64(&mut s, sess.st.deadline_misses);
            s.push_str(" tids=");
            let mut ti: usize = 0;
            while ti < sess.tids.len()
                invariant ti <= sess.tids@.len(),
                decreases sess.tids@.len() - ti,
            {
                if ti > 0 { s.push(','); }
                vops::push_dec_u64(&mut s, sess.tids[ti] as u64);
                ti += 1;
            }
            s.push('\n');
        }
        i += 1;
    }
    s
}

pub fn proc_adpf_write(b: &[u8]) -> Result<usize, i32> {
    let trimmed = vops::bytes_trim(b);
    if trimmed.is_empty() {
        return Err(EINVAL);
    }
    // Split up to 16 whitespace tokens on trimmed command
    let mut toks: Vec<&[u8]> = Vec::new();
    let mut tok_start: Option<usize> = None;
    let mut pos: usize = 0;
    while pos < trimmed.len() && toks.len() < 16
        invariant
            pos <= trimmed@.len(),
            tok_start.is_some() ==> tok_start.unwrap() < pos,
        decreases trimmed@.len() - pos,
    {
        if trimmed[pos] == b' ' || trimmed[pos] == b'\t' {
            if let Some(st) = tok_start {
                toks.push(&trimmed[st..pos]);
                tok_start = None;
            }
        } else if tok_start.is_none() {
            tok_start = Some(pos);
        }
        pos += 1;
    }
    if let Some(st) = tok_start {
        if toks.len() < 16 {
            toks.push(&trimmed[st..pos]);
        }
    }
    if toks.len() < 2 {
        return Err(EINVAL);
    }
    let cmd = toks[0];
    let sid_u64 = vops::parse_u64_dec(toks[1]).ok_or(EINVAL)?;
    if sid_u64 > u32::MAX as u64 {
        return Err(EINVAL);
    }
    let sid = sid_u64 as u32;

    if vops::bytes_eq(cmd, b"create") {
        if toks.len() < 4 {
            return Err(EINVAL);
        }
        let target_ns = vops::parse_u64_dec(toks[2]).ok_or(EINVAL)?;
        if target_ns == 0 {
            return Err(EINVAL);
        }
        let mut tids: Vec<u32> = Vec::new();
        let mut ti: usize = 3;
        while ti < toks.len()
            invariant 3 <= ti <= toks@.len(),
            decreases toks@.len() - ti,
        {
            let tv = vops::parse_u64_dec(toks[ti]).ok_or(EINVAL)?;
            if tv == 0 || tv > u32::MAX as u64 {
                return Err(EINVAL);
            }
            tids.push(tv as u32);
            ti += 1;
        }
        let mut g = ADPF_SESSIONS.lock_irqsave();
        let mut slot: Option<usize> = None;
        let mut free_slot: Option<usize> = None;
        let mut i: usize = 0;
        while i < ADPF_MAX_SESSIONS
            invariant
                i <= ADPF_MAX_SESSIONS,
                slot.is_some() ==> slot.unwrap() < ADPF_MAX_SESSIONS,
                free_slot.is_some() ==> free_slot.unwrap() < ADPF_MAX_SESSIONS,
            decreases ADPF_MAX_SESSIONS - i,
        {
            if g.sessions[i].active && g.sessions[i].id == sid {
                slot = Some(i);
                break;
            }
            if !g.sessions[i].active && free_slot.is_none() {
                free_slot = Some(i);
            }
            i += 1;
        }
        let idx = match slot {
            Some(x) => x,
            None => match free_slot {
                Some(x) => x,
                None => return Err(vfs::errno::ENOSPC),
            },
        };
        g.sessions[idx].active = true;
        g.sessions[idx].id = sid;
        g.sessions[idx].st = AdpfHintState::new(target_ns);
        g.sessions[idx].tids = tids;
        Ok(b.len())
    } else if vops::bytes_eq(cmd, b"actual") {
        if toks.len() < 3 {
            return Err(EINVAL);
        }
        let actual_ns = vops::parse_u64_dec(toks[2]).ok_or(EINVAL)?;
        let (tids, new_boost) = {
            let mut g = ADPF_SESSIONS.lock_irqsave();
            let mut found: Option<usize> = None;
            let mut i: usize = 0;
            while i < ADPF_MAX_SESSIONS
                invariant i <= ADPF_MAX_SESSIONS, found.is_some() ==> found.unwrap() < ADPF_MAX_SESSIONS,
                decreases ADPF_MAX_SESSIONS - i,
            {
                if g.sessions[i].active && g.sessions[i].id == sid {
                    found = Some(i);
                    break;
                }
                i += 1;
            }
            let idx = found.ok_or(vfs::errno::ENOENT)?;
            let tgt = g.sessions[idx].st.target_ns;
            let nxt = adpf_report_actual_duration(g.sessions[idx].st, actual_ns, tgt, 512);
            g.sessions[idx].st = nxt;
            (g.sessions[idx].tids.clone(), nxt.boost_uclamp_min)
        };
        adpf_apply_boost_to_tasks(tids.as_slice(), new_boost);
        Ok(b.len())
    } else if vops::bytes_eq(cmd, b"boost") {
        if toks.len() < 3 {
            return Err(EINVAL);
        }
        let bv = vops::parse_u64_dec(toks[2]).ok_or(EINVAL)?;
        if bv > UCLAMP_MAX_VAL as u64 {
            return Err(EINVAL);
        }
        let boost = bv as u32;
        let tids = {
            let mut g = ADPF_SESSIONS.lock_irqsave();
            let mut found: Option<usize> = None;
            let mut i: usize = 0;
            while i < ADPF_MAX_SESSIONS
                invariant i <= ADPF_MAX_SESSIONS, found.is_some() ==> found.unwrap() < ADPF_MAX_SESSIONS,
                decreases ADPF_MAX_SESSIONS - i,
            {
                if g.sessions[i].active && g.sessions[i].id == sid {
                    found = Some(i);
                    break;
                }
                i += 1;
            }
            let idx = found.ok_or(vfs::errno::ENOENT)?;
            g.sessions[idx].st.boost_uclamp_min = boost;
            g.sessions[idx].tids.clone()
        };
        adpf_apply_boost_to_tasks(tids.as_slice(), boost);
        Ok(b.len())
    } else if vops::bytes_eq(cmd, b"deadline") {
        if toks.len() < 4 {
            return Err(EINVAL);
        }
        let fps_u64 = vops::parse_u64_dec(toks[2]).ok_or(EINVAL)?;
        let duty_u64 = vops::parse_u64_dec(toks[3]).ok_or(EINVAL)?;
        let fps: u32 = if fps_u64 > 240u64 { 240u32 } else { fps_u64 as u32 };
        let duty: u32 = if duty_u64 > 80u64 { 80u32 } else { duty_u64 as u32 };
        let (rt, dl, per) = adpf_deadline_params_for_fps(fps, duty);
        let tids = {
            let g = ADPF_SESSIONS.lock_irqsave();
            let mut found: Option<usize> = None;
            let mut i: usize = 0;
            while i < ADPF_MAX_SESSIONS
                invariant i <= ADPF_MAX_SESSIONS, found.is_some() ==> found.unwrap() < ADPF_MAX_SESSIONS,
                decreases ADPF_MAX_SESSIONS - i,
            {
                if g.sessions[i].active && g.sessions[i].id == sid {
                    found = Some(i);
                    break;
                }
                i += 1;
            }
            let idx = found.ok_or(vfs::errno::ENOENT)?;
            g.sessions[idx].tids.clone()
        };
        let tasks = adpf_resolve_tasks(tids.as_slice());
        let mut ti: usize = 0;
        while ti < tasks.len()
            invariant ti <= tasks@.len(),
            decreases tasks@.len() - ti,
        {
            set_task_scheduler(&tasks[ti], SCHED_DEADLINE, 0, [rt, dl, per]);
            ti += 1;
        }
        Ok(b.len())
    } else if vops::bytes_eq(cmd, b"close") {
        let tids = {
            let mut g = ADPF_SESSIONS.lock_irqsave();
            let mut found: Option<usize> = None;
            let mut i: usize = 0;
            while i < ADPF_MAX_SESSIONS
                invariant i <= ADPF_MAX_SESSIONS, found.is_some() ==> found.unwrap() < ADPF_MAX_SESSIONS,
                decreases ADPF_MAX_SESSIONS - i,
            {
                if g.sessions[i].active && g.sessions[i].id == sid {
                    found = Some(i);
                    break;
                }
                i += 1;
            }
            let idx = found.ok_or(vfs::errno::ENOENT)?;
            let old_tids = g.sessions[idx].tids.clone();
            g.sessions[idx].active = false;
            g.sessions[idx].tids = Vec::new();
            old_tids
        };
        adpf_apply_boost_to_tasks(tids.as_slice(), 0);
        Ok(b.len())
    } else {
        Err(EINVAL)
    }
}

/// Update `t.allowed` cpumask strictly and migrate off disallowed CPUs immediately.
pub fn set_task_affinity(t: &Arc<Task>, mask: u64) {
    let eff = mask & crate::smp::online_mask();
    if eff == 0 {
        return;
    }
    t.allowed.store(mask);
    let cpu = t.cpu.load();
    if !mask_has_cpu(&[mask], cpu) {
        if arch_sched_op(ArchSchedOp::CurrentId) == t.id {
            schedule();
        } else if cpu < MAX_CPUS {
            resched_cpu(cpu);
        }
    }
}

/// `sys_sched_yield()`: voluntarily yield the current task behind equal-priority peers.
pub fn yield_current() {
    let cur = current();
    cur.yielded.store(true);
    schedule();
}

/// `sched_rr_get_interval()` timeslice in nanoseconds (`0` for `SCHED_FIFO`).
pub fn sched_rr_interval_ns(policy: u32) -> u64 {
    sched_rr_interval_ns_from_ms(policy, SCHED_RR_TIMESLICE_MS.load())
}

/// Create/assign a fresh autogroup when `p` calls `setsid()`.
pub fn autogroup_on_setsid(p: &crate::process::Process) {
    let sid = p.sid.load();
    let tasks: Vec<Arc<Task>> = {
        let ths_g = p.threads.lock_irqsave();
        let ths = ths_g.borrow();
        let mut out: Vec<Arc<Task>> = Vec::new();
        let mut i: usize = 0;
        while i < ths.len()
            invariant
                0 <= i <= ths@.len(),
            decreases ths@.len() - i,
        {
            if let Some(tk) = ths[i].task_get() {
                out.push(tk);
            }
            i += 1;
        }
        out
    };
    let ag_id = {
        let mut ag = AUTOGROUPS.lock_irqsave_inv();
        let id = ag.borrow_mut().create_group_for_sid(sid, tasks.len() as u32);
        let mut i: usize = 0;
        while i < tasks.len()
            invariant
                0 <= i <= tasks@.len(),
                ag@.spec_wf(),
            decreases tasks@.len() - i,
        {
            let tk = &tasks[i];
            let old = tk.autogroup_id.swap(id);
            tk.autogroup_nice.store(0);
            if old != 0 && old != id {
                ag.borrow_mut().release_group(old);
            }
            i += 1;
        }
        ag.unlock();
        id
    };
    let _ = ag_id;
}

/// Read `/proc/<pid>/autogroup` (`"/autogroup-<id> nice <nice>\n"`).
pub fn proc_sched_autogroup_read(p: &crate::process::Process) -> String {
    let sid = p.sid.load();
    let (id, nice) = {
        let mut ag = AUTOGROUPS.lock_irqsave_inv();
        let res = ag.borrow_mut().read_sid(sid);
        ag.unlock();
        res
    };
    let mut s = String::from("/autogroup-");
    vops::push_dec_u64(&mut s, id as u64);
    s.push_str(" nice ");
    vops::push_dec_i64(&mut s, nice as i64);
    s.push('\n');
    s
}

/// Write `/proc/<pid>/autogroup` (`nice` in `-20..=19`).
pub fn proc_sched_autogroup_write(p: &crate::process::Process, b: &[u8]) -> Result<usize, i32> {
    let val = parse_sched_i32(b, false)?;
    let new_nice = validate_autogroup_nice(val)?;
    let sid = p.sid.load();
    let tasks: Vec<Arc<Task>> = {
        let ths_g = p.threads.lock_irqsave();
        let ths = ths_g.borrow();
        let mut out: Vec<Arc<Task>> = Vec::new();
        let mut i: usize = 0;
        while i < ths.len()
            invariant
                0 <= i <= ths@.len(),
            decreases ths@.len() - i,
        {
            if let Some(tk) = ths[i].task_get() {
                out.push(tk);
            }
            i += 1;
        }
        out
    };
    let cap_nice = crate::perm::has(crate::perm::CAP_SYS_NICE);
    let ag_res = {
        let mut ag = AUTOGROUPS.lock_irqsave_inv();
        let r = ag.borrow_mut().set_nice_for_sid(sid, new_nice, cap_nice);
        ag.unlock();
        r
    };
    let ag_id = ag_res?;
    let mut i: usize = 0;
    while i < tasks.len()
        invariant
            0 <= i <= tasks@.len(),
        decreases tasks@.len() - i,
    {
        let tk = &tasks[i];
        if tk.autogroup_id.load() == ag_id || tk.autogroup_id.load() == 0 {
            tk.autogroup_id.store(ag_id);
            tk.autogroup_nice.store(new_nice);
        }
        i += 1;
    }
    Ok(b.len())
}

/// Write `/proc/sys/kernel/sched_autogroup_enabled` (`0` or `1`).
pub fn sysctl_sched_autogroup_write(b: &[u8]) -> Result<usize, i32> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(vfs::errno::EPERM);
    }
    let val = parse_sched_i32(b, true)?;
    let v = validate_autogroup_enabled(val)?;
    SCHED_AUTOGROUP_ENABLED.store(v);
    Ok(b.len())
}

/// Read `/proc/sys/kernel/sched_rt_period_us`.
pub fn sysctl_sched_rt_period_read() -> String {
    let mut s = String::new();
    vops::push_dec_i64(&mut s, SCHED_RT_PERIOD_US.load() as i64);
    s.push('\n');
    s
}

/// Write `/proc/sys/kernel/sched_rt_period_us` (`1..=i32::MAX`, `>= sched_rt_runtime_us`).
pub fn sysctl_sched_rt_period_write(b: &[u8]) -> Result<usize, i32> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(vfs::errno::EPERM);
    }
    let val = parse_sched_i32(b, true)?;
    let mut cfg = RT_BW_CFG.lock_irqsave();
    let ok = validate_sched_rt_period(val, cfg.1)?;
    cfg.0 = ok;
    SCHED_RT_PERIOD_US.store(ok);
    Ok(b.len())
}

/// Read `/proc/sys/kernel/sched_rt_runtime_us`.
pub fn sysctl_sched_rt_runtime_read() -> String {
    let mut s = String::new();
    vops::push_dec_i64(&mut s, SCHED_RT_RUNTIME_US.load() as i64);
    s.push('\n');
    s
}

/// Write `/proc/sys/kernel/sched_rt_runtime_us` (`-1` unlimited, or `0..=sched_rt_period_us`).
pub fn sysctl_sched_rt_runtime_write(b: &[u8]) -> Result<usize, i32> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(vfs::errno::EPERM);
    }
    let val = parse_sched_i32(b, true)?;
    let mut cfg = RT_BW_CFG.lock_irqsave();
    let ok = validate_sched_rt_runtime(val, cfg.0)?;
    cfg.1 = ok;
    SCHED_RT_RUNTIME_US.store(ok);
    vfs::vops::drop_val(cfg);
    if ok != 0 {
        let mut c: usize = 0;
        while c < MAX_CPUS
            invariant
                0 <= c <= MAX_CPUS,
            decreases MAX_CPUS - c,
        {
            let cs = CPUS.on(c);
            cs.rt_throttled.store(false);
            if crate::smp::is_online(c) && cs.rq_max_rt_prio.load() > 0 {
                resched_cpu(c);
            }
            c += 1;
        }
    }
    Ok(b.len())
}

/// Read/write `/proc/sys/kernel/sched_rr_timeslice_ms` (`<= 0` resets to default `100` ms).
pub fn sysctl_sched_rr_timeslice(write: Option<&[u8]>) -> Result<String, i32> {
    match write {
        None => {
            let mut s = String::new();
            vops::push_dec_i64(&mut s, SCHED_RR_TIMESLICE_MS.load() as i64);
            s.push('\n');
            Ok(s)
        }
        Some(b) => {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(vfs::errno::EPERM);
            }
            let val = parse_sched_i32(b, true)?;
            let ms = normalize_rr_timeslice_ms(val);
            SCHED_RR_TIMESLICE_MS.store(ms);
            let mut s = String::new();
            vops::push_dec_i64(&mut s, ms as i64);
            s.push('\n');
            Ok(s)
        }
    }
}

} // verus!

const _: () = assert!(SCHED_MAX_CPUS == MAX_CPUS);
const _: () = assert!(core::mem::size_of::<Context>() == 13 * 8);
const _: () = assert!(core::mem::offset_of!(Task, ctx) == 0);
const _: () = assert!(core::mem::size_of::<sync::hooks::AtomicUsizeCell>() == 8);
const _: () = assert!(core::mem::align_of::<sync::hooks::AtomicUsizeCell>() == 8);
const _: () = assert!(core::mem::size_of::<sync::hooks::AtomicI64Cell>() == 8);
const _: () = assert!(core::mem::align_of::<sync::hooks::AtomicI64Cell>() == 8);
const _: () = assert!(crate::hotplug::UP_REQUESTED == 3);

core::arch::global_asm!(
    r#"
    .section .text, "ax", @progbits
    .arch_extension simd
    .balign 16
    .globl fpsimd_save
fpsimd_save:
    bti     c
    stp     q0, q1,   [x0, #32 * 0]
    stp     q2, q3,   [x0, #32 * 1]
    stp     q4, q5,   [x0, #32 * 2]
    stp     q6, q7,   [x0, #32 * 3]
    stp     q8, q9,   [x0, #32 * 4]
    stp     q10, q11, [x0, #32 * 5]
    stp     q12, q13, [x0, #32 * 6]
    stp     q14, q15, [x0, #32 * 7]
    stp     q16, q17, [x0, #32 * 8]
    stp     q18, q19, [x0, #32 * 9]
    stp     q20, q21, [x0, #32 * 10]
    stp     q22, q23, [x0, #32 * 11]
    stp     q24, q25, [x0, #32 * 12]
    stp     q26, q27, [x0, #32 * 13]
    stp     q28, q29, [x0, #32 * 14]
    stp     q30, q31, [x0, #32 * 15]
    mrs     x1, fpsr
    mrs     x2, fpcr
    add     x3, x0, #32 * 16
    stp     x1, x2,   [x3]
    ret
    .globl fpsimd_load
fpsimd_load:
    bti     c
    ldp     q0, q1,   [x0, #32 * 0]
    ldp     q2, q3,   [x0, #32 * 1]
    ldp     q4, q5,   [x0, #32 * 2]
    ldp     q6, q7,   [x0, #32 * 3]
    ldp     q8, q9,   [x0, #32 * 4]
    ldp     q10, q11, [x0, #32 * 5]
    ldp     q12, q13, [x0, #32 * 6]
    ldp     q14, q15, [x0, #32 * 7]
    ldp     q16, q17, [x0, #32 * 8]
    ldp     q18, q19, [x0, #32 * 9]
    ldp     q20, q21, [x0, #32 * 10]
    ldp     q22, q23, [x0, #32 * 11]
    ldp     q24, q25, [x0, #32 * 12]
    ldp     q26, q27, [x0, #32 * 13]
    ldp     q28, q29, [x0, #32 * 14]
    ldp     q30, q31, [x0, #32 * 15]
    add     x3, x0, #32 * 16
    ldp     x1, x2,   [x3]
    msr     fpsr, x1
    msr     fpcr, x2
    ret

    .section .text, "ax", @progbits
    .balign 16
    // struct task *cpu_switch_to(struct task *prev, struct task *next)
    .globl cpu_switch_to
cpu_switch_to:
    bti     c
    mov     x10, sp
    stp     x19, x20, [x0, #16 * 0]
    stp     x21, x22, [x0, #16 * 1]
    stp     x23, x24, [x0, #16 * 2]
    stp     x25, x26, [x0, #16 * 3]
    stp     x27, x28, [x0, #16 * 4]
    stp     x29, x10, [x0, #16 * 5]
    str     x30,      [x0, #16 * 6]
    ldp     x19, x20, [x1, #16 * 0]
    ldp     x21, x22, [x1, #16 * 1]
    ldp     x23, x24, [x1, #16 * 2]
    ldp     x25, x26, [x1, #16 * 3]
    ldp     x27, x28, [x1, #16 * 4]
    ldp     x29, x10, [x1, #16 * 5]
    ldr     x30,      [x1, #16 * 6]
    mov     sp, x10
    msr     sp_el0, x1              // current = next, as arm64 keeps it
    ret                             // x0 is still prev: the "last" task

    // A new task's first return from cpu_switch_to lands here.
    .globl ret_from_kthread
ret_from_kthread:
    bti     c
    bl      schedule_tail           // x0 = last
    bl      kthread_body            // never returns
1:  wfe
    b       1b
"#
);
