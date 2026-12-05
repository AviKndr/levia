// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Workqueues: functions run later, in a kernel thread, on a chosen CPU.
//! Compare kernel/workqueue.c's per-CPU pools and `kworker/N:0` threads.
//! One worker per CPU, bound to it; `queue_work_on()` picks the CPU,
//! `schedule_work()` the current one, and `flush()` waits for everything
//! queued before it -- by queueing a completion behind it.
extern crate alloc;
use crate::percpu::{this_cpu, PerCpu, MAX_CPUS};
use crate::sched::{self, box_task_closure, Completion, TaskClosure, WaitQueue};
use alloc::boxed::Box;
use alloc::collections::VecDeque;
use alloc::sync::Arc;
use sync::hooks::AtomicU64Cell;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const WQ_MAX_CPUS: usize = 8;

pub open spec fn spec_valid_cpu(cpu: usize) -> bool {
    cpu < WQ_MAX_CPUS
}

pub const fn valid_cpu(cpu: usize) -> (ok: bool)
    ensures
        ok == spec_valid_cpu(cpu),
{
    cpu < WQ_MAX_CPUS
}

pub const fn worker_affinity_mask(cpu: usize) -> (res: Option<u64>)
    ensures
        res.is_some() == spec_valid_cpu(cpu),
        res.is_some() ==> (res.unwrap() == (1u64 << (cpu as u64)) && res.unwrap() != 0u64),
{
    if cpu < WQ_MAX_CPUS {
        let mask = 1u64 << (cpu as u64);
        proof {
            assert((1u64 << (cpu as u64)) != 0u64) by (bit_vector)
                requires (cpu as u64) < 8u64;
        }
        Some(mask)
    } else {
        None
    }
}

pub const fn next_completed_count(done: u64) -> (res: u64)
    ensures
        done < u64::MAX ==> res == done + 1,
        done == u64::MAX ==> res == u64::MAX,
        res >= done,
{
    done.saturating_add(1)
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WorkerPoolState {
    pub cpu: usize,
    pub started: bool,
    pub active: bool,
    pub pending: usize,
    pub completed: u64,
    pub enqueued: u64,
}

#[cfg(verus_keep_ghost)]
pub enum WqOp {
    Start,
    Enqueue,
    BeginWork,
    FinishWork,
}

#[allow(dead_code)]
impl WorkerPoolState {
    pub open spec fn active_count(self) -> nat {
        if self.active { 1 } else { 0 }
    }

    pub open spec fn wf(self) -> bool {
        self.cpu < WQ_MAX_CPUS
            && (!self.started ==> !self.active)
            && (self.enqueued as int) == (self.pending as int) + (self.active_count() as int) + (self.completed as int)
    }

    pub const fn new(cpu: usize) -> (res: Option<Self>)
        ensures
            res.is_some() == spec_valid_cpu(cpu),
            res.is_some() ==> ({
                let s = res.unwrap();
                s.wf()
                    && s.cpu == cpu
                    && !s.started
                    && !s.active
                    && s.pending == 0
                    && s.completed == 0
                    && s.enqueued == 0
            }),
    {
        if cpu < WQ_MAX_CPUS {
            Some(WorkerPoolState {
                cpu,
                started: false,
                active: false,
                pending: 0,
                completed: 0,
                enqueued: 0,
            })
        } else {
            None
        }
    }

    pub const fn start_worker(self) -> (res: Self)
        requires
            self.wf(),
        ensures
            res.wf(),
            res.started,
            res.cpu == self.cpu,
            res.active == self.active,
            res.pending == self.pending,
            res.completed == self.completed,
            res.enqueued == self.enqueued,
    {
        WorkerPoolState {
            cpu: self.cpu,
            started: true,
            active: self.active,
            pending: self.pending,
            completed: self.completed,
            enqueued: self.enqueued,
        }
    }

    pub const fn enqueue(self) -> (res: Option<Self>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (self.pending < usize::MAX && self.enqueued < u64::MAX),
            res.is_some() ==> ({
                let ns = res.unwrap();
                ns.wf()
                    && ns.pending == self.pending + 1
                    && ns.enqueued == self.enqueued + 1
                    && ns.active == self.active
                    && ns.completed == self.completed
                    && ns.pending > 0
            }),
    {
        if self.pending < usize::MAX && self.enqueued < u64::MAX {
            Some(WorkerPoolState {
                cpu: self.cpu,
                started: self.started,
                active: self.active,
                pending: self.pending + 1,
                completed: self.completed,
                enqueued: self.enqueued + 1,
            })
        } else {
            None
        }
    }

    pub const fn begin_work(self) -> (res: Option<Self>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (self.started && !self.active && self.pending > 0),
            res.is_some() ==> ({
                let ns = res.unwrap();
                ns.wf()
                    && ns.active
                    && ns.pending == self.pending - 1
                    && ns.completed == self.completed
                    && ns.enqueued == self.enqueued
            }),
    {
        if self.started && !self.active && self.pending > 0 {
            Some(WorkerPoolState {
                cpu: self.cpu,
                started: self.started,
                active: true,
                pending: self.pending - 1,
                completed: self.completed,
                enqueued: self.enqueued,
            })
        } else {
            None
        }
    }

    pub const fn finish_work(self) -> (res: Option<Self>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (self.active && self.completed < u64::MAX),
            res.is_some() ==> ({
                let ns = res.unwrap();
                ns.wf()
                    && !ns.active
                    && ns.pending == self.pending
                    && ns.completed == self.completed + 1
                    && ns.enqueued == self.enqueued
            }),
    {
        if self.active && self.completed < u64::MAX {
            Some(WorkerPoolState {
                cpu: self.cpu,
                started: self.started,
                active: false,
                pending: self.pending,
                completed: self.completed + 1,
                enqueued: self.enqueued,
            })
        } else {
            None
        }
    }

    pub const fn is_quiescent(self) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok <==> (!self.active && self.pending == 0),
            ok ==> self.completed == self.enqueued,
    {
        !self.active && self.pending == 0
    }
}

pub open spec fn spec_step_wq(s: WorkerPoolState, op: WqOp) -> WorkerPoolState {
    match op {
        WqOp::Start => WorkerPoolState { started: true, ..s },
        WqOp::Enqueue => if s.pending < usize::MAX && s.enqueued < u64::MAX {
            WorkerPoolState {
                pending: (s.pending + 1) as usize,
                enqueued: (s.enqueued + 1) as u64,
                ..s
            }
        } else {
            s
        },
        WqOp::BeginWork => if s.started && !s.active && s.pending > 0 {
            WorkerPoolState {
                active: true,
                pending: (s.pending - 1) as usize,
                ..s
            }
        } else {
            s
        },
        WqOp::FinishWork => if s.active && s.completed < u64::MAX {
            WorkerPoolState {
                active: false,
                completed: (s.completed + 1) as u64,
                ..s
            }
        } else {
            s
        },
    }
}

pub open spec fn spec_apply_wq_trace(s0: WorkerPoolState, ops: Seq<WqOp>) -> WorkerPoolState
    decreases ops.len(),
{
    if ops.len() == 0 {
        s0
    } else {
        spec_step_wq(spec_apply_wq_trace(s0, ops.drop_last()), ops.last())
    }
}

pub proof fn lemma_wq_trace_conservation(s0: WorkerPoolState, ops: Seq<WqOp>)
    requires
        s0.wf(),
    ensures
        ({
            let sf = spec_apply_wq_trace(s0, ops);
            sf.wf()
                && sf.cpu == s0.cpu
                && (sf.enqueued as int) == (sf.pending as int) + (sf.active_count() as int) + (sf.completed as int)
                && ((!sf.active && sf.pending == 0) ==> sf.completed == sf.enqueued)
        }),
    decreases ops.len(),
{
    if ops.len() > 0 {
        lemma_wq_trace_conservation(s0, ops.drop_last());
    }
}

type Work = Box<dyn TaskClosure>;
exec static POOL_CLASS: LockClass ensures true {
    LockClass::new("worker_pool")
}

pub struct Pool {
    queue: SpinLock<VecDeque<Work>>,
    wq: WaitQueue,
    pub done: AtomicU64Cell,
}

const fn new_pool(c: &'static LockClass) -> Pool {
    Pool { queue: SpinLock::new(c, VecDeque::new()), wq: WaitQueue::new(), done: AtomicU64Cell::new(0) }
}

exec static POOLS: PerCpu<Pool> ensures true {
    PerCpu::new(
        new_pool(&POOL_CLASS), new_pool(&POOL_CLASS), new_pool(&POOL_CLASS), new_pool(&POOL_CLASS),
        new_pool(&POOL_CLASS), new_pool(&POOL_CLASS), new_pool(&POOL_CLASS), new_pool(&POOL_CLASS),
    )
}

pub fn queue_work_on<F: FnOnce() + Send + 'static>(cpu: usize, f: F)
    requires
        f.requires(()),
{
    if !valid_cpu(cpu) {
        return;
    }
    let p = POOLS.on(cpu);
    p.queue.lock_irqsave().push_back(box_task_closure(f));
    p.wq.wake_one();
}

pub fn schedule_work<F: FnOnce() + Send + 'static>(f: F)
    requires
        f.requires(()),
{
    queue_work_on(this_cpu(), f);
}

/// `flush_workqueue()` for one CPU's pool.
pub fn flush(cpu: usize) {
    if !valid_cpu(cpu) {
        return;
    }
    let c = Arc::new(Completion::new());
    let c2 = c.clone();
    queue_work_on(cpu, move || c2.complete());
    c.wait();
}

#[allow(dead_code)]
pub fn completed(cpu: usize) -> u64 {
    if !valid_cpu(cpu) {
        return 0;
    }
    POOLS.on(cpu).done.load()
}

exec static NAMES: [&str; MAX_CPUS] ensures true {
    [
        "kworker/0:0", "kworker/1:0", "kworker/2:0", "kworker/3:0",
        "kworker/4:0", "kworker/5:0", "kworker/6:0", "kworker/7:0",
    ]
}

#[verifier::exec_allows_no_decreases_clause]
fn kworker_loop(cpu: usize) -> ! {
    loop {
        let p = POOLS.on(cpu);
        p.wq.wait_until(|| p.queue.lock_irqsave().len() != 0);
        loop {
            let w = p.queue.lock_irqsave().pop_front();
            let Some(mut w) = w else { break };
            w.call_mut();
            let cur = p.done.load();
            p.done.store(next_completed_count(cur));
            sched::cond_resched();
        }
    }
}

pub fn start(cpu: usize) {
    let Some(aff) = worker_affinity_mask(cpu) else {
        return;
    };
    let _ = sched::spawn(NAMES[cpu], aff, move || {
        kworker_loop(cpu);
    });
}

} // verus!
