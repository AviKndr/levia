// SPDX-License-Identifier: Apache-2.0
//! RCU for the running kernel: quiescent states from the scheduler, a
//! grace-period kthread driving `sync::rcu::RcuState`, callbacks invoked from
//! RCU_SOFTIRQ. Compare kernel/rcu/tree.c (`rcu_gp_kthread`, `call_rcu`,
//! `synchronize_rcu`, `rcu_core`).
//!
//! Quiescent states: every context switch, every pass of the idle loop, and
//! every tick that interrupted preemptible code (`rcu_sched_clock_irq()`).
//! Readers disable preemption, so none of those can be inside one.
extern crate alloc;
use crate::sched::{self, box_task_closure, Completion, TaskClosure, WaitQueue};
use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::rcu::RcuState;
use sync::spin::SpinLock;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const RCU_MAX_CPUS: usize = 8;
#[allow(dead_code)]
pub const RCU_DEFAULT_HZ: u64 = 250;
#[allow(dead_code)]
pub const RCU_GP_POLL_INTERVAL_NS: u64 = 4_000_000;

pub open spec fn spec_valid_cpu(cpu: usize) -> bool {
    cpu < RCU_MAX_CPUS
}

pub const fn valid_cpu(cpu: usize) -> (ok: bool)
    ensures
        ok == spec_valid_cpu(cpu),
        ok ==> cpu < sync::rcu::MAX_CPUS,
{
    cpu < RCU_MAX_CPUS
}

pub const fn gp_poll_interval_ns(hz: u64) -> (ns: u64)
    requires
        hz > 0u64,
    ensures
        ns == 1_000_000_000u64 / hz,
        ns <= 1_000_000_000u64,
        hz == RCU_DEFAULT_HZ ==> ns == RCU_GP_POLL_INTERVAL_NS,
{
    let ns = 1_000_000_000u64 / hz;
    proof {
        if hz == RCU_DEFAULT_HZ {
            assert(1_000_000_000u64 / 250u64 == 4_000_000u64) by (compute);
        }
    }
    ns
}

pub const fn should_kick_on_tick(running: bool, has_callbacks: bool) -> (ok: bool)
    ensures
        ok <==> (running && has_callbacks),
{
    running && has_callbacks
}

/// RCU-sched reader nesting depth (`preempt_count` model).
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RcuReaderState {
    pub depth: u32,
}

#[allow(dead_code)]
impl RcuReaderState {
    pub open spec fn is_quiescent(self) -> bool {
        self.depth == 0u32
    }

    pub open spec fn spec_enter(self) -> Option<Self> {
        if self.depth < u32::MAX {
            Some(RcuReaderState { depth: (self.depth + 1) as u32 })
        } else {
            None
        }
    }

    pub open spec fn spec_exit(self) -> Option<Self> {
        if self.depth > 0u32 {
            Some(RcuReaderState { depth: (self.depth - 1) as u32 })
        } else {
            None
        }
    }

    pub const fn new() -> (s: Self)
        ensures
            s.is_quiescent(),
            s.depth == 0u32,
    {
        RcuReaderState { depth: 0 }
    }

    pub const fn enter(self) -> (res: Option<Self>)
        ensures
            res == self.spec_enter(),
            res.is_some() <==> self.depth < u32::MAX,
            res.is_some() ==> (
                res.unwrap().depth == self.depth + 1
                && !res.unwrap().is_quiescent()
            ),
    {
        if self.depth < u32::MAX {
            Some(RcuReaderState { depth: self.depth + 1 })
        } else {
            None
        }
    }

    pub const fn exit(self) -> (res: Option<Self>)
        ensures
            res == self.spec_exit(),
            res.is_some() <==> self.depth > 0u32,
            res.is_some() ==> (
                res.unwrap().depth == self.depth - 1
                && (res.unwrap().is_quiescent() <==> self.depth == 1u32)
            ),
    {
        if self.depth > 0 {
            Some(RcuReaderState { depth: self.depth - 1 })
        } else {
            None
        }
    }
}

pub proof fn lemma_reader_lock_unlock_roundtrip(s: RcuReaderState)
    requires
        s.depth < u32::MAX,
    ensures
        s.spec_enter().is_some(),
        s.spec_enter().unwrap().spec_exit().is_some(),
        s.spec_enter().unwrap().spec_exit().unwrap() == s,
        s.is_quiescent() ==> !s.spec_enter().unwrap().is_quiescent(),
        s.is_quiescent() ==> s.spec_enter().unwrap().spec_exit().unwrap().is_quiescent(),
{
}

/// Verified cookie queue model for `call_rcu` / `rcu_core`.
#[allow(dead_code)]
pub struct RcuCallbackQueue {
    pub cookies: Vec<u64>,
    pub callbacks_run: u64,
}

#[allow(dead_code)]
impl RcuCallbackQueue {
    pub fn new() -> (q: Self)
        ensures
            q.cookies@.len() == 0,
            q.callbacks_run == 0u64,
    {
        RcuCallbackQueue {
            cookies: Vec::new(),
            callbacks_run: 0,
        }
    }

    pub fn enqueue(&mut self, gp_seq: u64) -> (cookie: u64)
        ensures
            cookie == sync::rcu::spec_seq_snap(gp_seq),
            !sync::rcu::spec_seq_ge(gp_seq, cookie),
            final(self).cookies@ == old(self).cookies@.push(cookie),
            final(self).callbacks_run == old(self).callbacks_run,
    {
        let cookie = sync::rcu::seq_snap(gp_seq);
        proof {
            sync::rcu::lemma_cookie_requires_full_gp(gp_seq);
        }
        self.cookies.push(cookie);
        cookie
    }

    pub fn drain_ready(&mut self, gp_seq: u64) -> (ready: Vec<u64>)
        ensures
            ready@.len() + final(self).cookies@.len() == old(self).cookies@.len(),
            forall|i: int| 0 <= i < ready@.len() ==> sync::rcu::spec_seq_ge(gp_seq, #[trigger] ready@[i]),
            forall|i: int| 0 <= i < final(self).cookies@.len() ==> !sync::rcu::spec_seq_ge(gp_seq, #[trigger] final(self).cookies@[i]),
            final(self).callbacks_run == old(self).callbacks_run.saturating_add(ready@.len() as u64),
    {
        let mut ready = Vec::new();
        let mut waiting = Vec::new();
        let n = self.cookies.len();
        let mut i: usize = 0;
        while i < n
            invariant
                i <= n,
                n == old(self).cookies@.len(),
                self.cookies@ == old(self).cookies@,
                ready@.len() + waiting@.len() == i,
                forall|j: int| 0 <= j < ready@.len() ==> sync::rcu::spec_seq_ge(gp_seq, #[trigger] ready@[j]),
                forall|j: int| 0 <= j < waiting@.len() ==> !sync::rcu::spec_seq_ge(gp_seq, #[trigger] waiting@[j]),
            decreases n - i,
        {
            let ck = self.cookies[i];
            if sync::rcu::seq_ge(gp_seq, ck) {
                ready.push(ck);
            } else {
                waiting.push(ck);
            }
            i += 1;
        }
        self.cookies = waiting;
        let rc = ready.len() as u64;
        self.callbacks_run = self.callbacks_run.saturating_add(rc);
        ready
    }
}

pub proof fn lemma_gp_completion_makes_cookie_ready(s0: u64)
    ensures
        ({
            let ck = sync::rcu::spec_seq_snap(s0);
            !sync::rcu::spec_seq_ge(s0, ck)
                && (!sync::rcu::spec_seq_in_progress(s0) ==> sync::rcu::spec_seq_ge(s0.wrapping_add(2), ck))
                && (sync::rcu::spec_seq_in_progress(s0) ==> sync::rcu::spec_seq_ge(s0.wrapping_add(3), ck))
        }),
{
    sync::rcu::lemma_cookie_requires_full_gp(s0);
}

pub exec static RCU: RcuState ensures RCU.wf() {
    RcuState::new()
}
exec static CB_CLASS: LockClass ensures true {
    LockClass::new("rcu_callbacks")
}
exec static GP_WQ_CLASS: LockClass ensures true {
    LockClass::new("rcu_gp_wq")
}
exec static CALLBACKS: SpinLock<Vec<(u64, Box<dyn TaskClosure>)>> ensures true {
    SpinLock::new(&CB_CLASS, Vec::new())
}
exec static GP_WQ: WaitQueue ensures true {
    WaitQueue::with_class(&GP_WQ_CLASS)
}
exec static GP_KICK: AtomicBoolCell ensures true {
    AtomicBoolCell::new(false)
}
exec static RUNNING: AtomicBoolCell ensures true {
    AtomicBoolCell::new(false)
}
pub exec static GPS_COMPLETED: AtomicU64Cell ensures true {
    AtomicU64Cell::new(0)
}
pub exec static CALLBACKS_RUN: AtomicU64Cell ensures true {
    AtomicU64Cell::new(0)
}
exec static CB_PENDING: AtomicU64Cell ensures true {
    AtomicU64Cell::new(0)
}

/// Lock-free check used by `NO_HZ_IDLE` before stopping the per-CPU tick.
pub fn has_callbacks() -> bool {
    CB_PENDING.load_relaxed() != 0
}

/// `rcu_read_lock()`: readers are preemption-off sections.
pub fn read_lock() { sched::preempt_disable(); }
pub fn read_unlock() { sched::preempt_enable(); }

pub fn note_qs(cpu: usize) {
    if !valid_cpu(cpu) {
        return;
    }
    if RCU.note_qs(cpu) {
        let _ = GPS_COMPLETED.fetch_add(1);
        crate::softirq::raise(crate::softirq::RCU_SOFTIRQ);
        kick();
    }
}

pub fn tick(_cpu: usize) {
    if CB_PENDING.load_relaxed() != 0 {
        let has_cb = !CALLBACKS.lock_irqsave().is_empty();
        if should_kick_on_tick(RUNNING.load_relaxed(), has_cb) {
            kick();
        }
    }
}

fn kick() {
    GP_KICK.store(true);
    if RUNNING.load() {
        GP_WQ.wake_one();
    }
}

pub fn cpu_online(cpu: usize) {
    if !valid_cpu(cpu) {
        return;
    }
    RCU.cpu_online(cpu);
}

pub fn cpu_offline(cpu: usize) {
    if !valid_cpu(cpu) {
        return;
    }
    if RCU.cpu_offline(cpu) {
        let _ = GPS_COMPLETED.fetch_add(1);
        crate::softirq::raise(crate::softirq::RCU_SOFTIRQ);
        kick();
    }
}

/// `call_rcu()`: run `f` after a grace period.
pub fn call_rcu<F: FnOnce() + Send + 'static>(f: F)
    requires
        f.requires(()),
{
    let cookie = RCU.get_state();
    CALLBACKS.lock_irqsave().push((cookie, box_task_closure(f)));
    let _ = CB_PENDING.fetch_add(1);
    kick();
}

/// `synchronize_rcu()`.
pub fn synchronize_rcu() {
    sync::lockdep::might_sleep("synchronize_rcu");
    let done = Arc::new(Completion::new());
    let d = done.clone();
    call_rcu(move || d.complete());
    done.wait();
}

/// RCU_SOFTIRQ: invoke every callback whose grace period has ended.
pub fn rcu_core() {
    let mut ready: Vec<Box<dyn TaskClosure>> = Vec::new();
    {
        let mut cbs_g = CALLBACKS.lock_irqsave();
        let cbs = cbs_g.borrow_mut();
        let mut i: usize = 0;
        while i < cbs.len()
            invariant 0 <= i <= cbs@.len(),
            decreases cbs@.len() - i,
        {
            let cookie = cbs[i].0;
            if RCU.poll_state(cookie) {
                let pair = cbs.swap_remove(i);
                let _ = CB_PENDING.fetch_sub(1);
                ready.push(pair.1);
            } else {
                i += 1;
            }
        }
    }
    while let Some(mut f) = ready.pop()
        decreases ready@.len(),
    {
        f.call_mut();
        let _ = CALLBACKS_RUN.fetch_add(1);
    }
}

/// `rcu_gp_kthread()`: start grace periods while anyone waits for one.
#[verifier::exec_allows_no_decreases_clause]
fn gp_kthread() {
    let interval_ns = gp_poll_interval_ns(crate::time::HZ);
    loop {
        GP_WQ.wait_until(|| GP_KICK.swap(false));
        RCU.maybe_start_gp();
        let has_cb = !CALLBACKS.lock_irqsave().is_empty();
        if has_cb {
            crate::softirq::raise(crate::softirq::RCU_SOFTIRQ);
            // Something still waits: come back next tick to push it on.
            crate::time::sleep_ns(interval_ns);
            GP_KICK.store(true);
        }
    }
}

struct RcuSoftirqHandler;
impl crate::softirq::SoftirqHandler for RcuSoftirqHandler {
    fn run(&self) {
        rcu_core();
    }
}
exec static RCU_SOFTIRQ_HANDLER: RcuSoftirqHandler = RcuSoftirqHandler;

pub fn init() {
    crate::softirq::register(crate::softirq::RCU_SOFTIRQ, &RCU_SOFTIRQ_HANDLER);
    RUNNING.store(true);
    let _ = sched::spawn("rcu_preempt", 0, || gp_kthread());
}

/// The allocator's view of grace periods (M3's `mm::kfree_rcu::GracePeriods`),
/// now answered by the real thing instead of `Uniprocessor`.
pub struct KernelRcu;
impl mm::kfree_rcu::GracePeriods for KernelRcu {
    fn get_state(&self) -> u64 { RCU.get_state() }
    fn poll_state(&self, cookie: u64) -> bool { RCU.poll_state(cookie) }
    fn synchronize(&mut self) { synchronize_rcu() }
}

} // verus!
