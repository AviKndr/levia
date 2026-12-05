// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Softirqs: deferred work raised from interrupt context and run in a
//! per-CPU thread, `ksoftirqd/N`. Compare kernel/softirq.c.
//!
//! The C runs pending softirqs on the way out of every hardirq and falls
//! back to ksoftirqd only under load. Here they always run in ksoftirqd --
//! which is what PREEMPT_RT does -- so a softirq is always preemptible and
//! always in task context. The cost is a context switch per burst; the
//! benefit is that no handler runs on an interrupt's stack.
extern crate alloc;
use crate::percpu::{this_cpu, PerCpu, MAX_CPUS};
use crate::sched::{self, WaitQueue};
use alloc::string::String;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[allow(dead_code)]
pub const TIMER_SOFTIRQ: u32 = 1;
#[allow(dead_code)]
pub const TASKLET_SOFTIRQ: u32 = 6;
pub const RCU_SOFTIRQ: u32 = 9;
pub const NR_SOFTIRQS: usize = 10;
const NR: usize = NR_SOFTIRQS;
pub const VALID_SOFTIRQ_MASK: u32 = 0x3ff;

pub open spec fn spec_valid_softirq(nr: u32) -> bool {
    (nr as usize) < NR_SOFTIRQS
}

pub open spec fn spec_softirq_bit(nr: u32) -> u32 {
    1u32 << nr
}

pub open spec fn spec_valid_pending(mask: u32) -> bool {
    (mask & !VALID_SOFTIRQ_MASK) == 0u32
}

pub open spec fn spec_is_pending(mask: u32, nr: u32) -> bool {
    spec_valid_softirq(nr) && (mask & spec_softirq_bit(nr)) != 0u32
}

pub const fn is_valid_softirq(nr: u32) -> (ok: bool)
    ensures
        ok == spec_valid_softirq(nr),
{
    (nr as usize) < NR_SOFTIRQS
}

pub const fn softirq_bit(nr: u32) -> (res: Option<u32>)
    ensures
        res.is_some() == spec_valid_softirq(nr),
        res.is_some() ==> (
            res.unwrap() == spec_softirq_bit(nr)
            && res.unwrap() != 0u32
            && spec_valid_pending(res.unwrap())
        ),
{
    if (nr as usize) < NR_SOFTIRQS {
        let b = 1u32 << nr;
        proof {
            assert((1u32 << nr) != 0u32 && ((1u32 << nr) & !0x3ffu32) == 0u32) by (bit_vector)
                requires nr < 10u32;
        }
        Some(b)
    } else {
        None
    }
}

pub const fn take_pending_mask(mask: u32) -> (res: (u32, u32))
    ensures
        spec_valid_pending(res.0),
        res.1 == 0u32,
        spec_valid_pending(res.1),
        forall|k: u32| spec_valid_softirq(k) ==> (
            #[trigger] spec_is_pending(res.0, k) <==> spec_is_pending(mask, k)
        ),
{
    let taken = mask & VALID_SOFTIRQ_MASK;
    proof {
        assert((0u32 & !0x3ffu32) == 0u32) by (bit_vector);
        assert((taken & !0x3ffu32) == 0u32) by (bit_vector)
            requires taken == (mask & 0x3ffu32);
        assert forall|k: u32| spec_valid_softirq(k) implies (
            #[trigger] spec_is_pending(taken, k) <==> spec_is_pending(mask, k)
        ) by {
            let bk = 1u32 << k;
            assert(((taken & bk) != 0u32) <==> ((mask & bk) != 0u32)) by (bit_vector)
                requires taken == (mask & 0x3ffu32), bk == (1u32 << k), k < 10u32;
        };
    }
    (taken, 0)
}

pub const fn is_pending_bit(pending: u32, nr: usize) -> (ok: bool)
    requires
        nr < NR_SOFTIRQS,
    ensures
        ok == spec_is_pending(pending, nr as u32),
{
    (pending & (1u32 << (nr as u32))) != 0
}

pub const fn cpu_affinity_mask(cpu: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> cpu < 8usize,
        res.is_some() ==> (res.unwrap() == (1u64 << (cpu as u64)) && res.unwrap() != 0u64),
{
    if cpu < 8 {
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

pub proof fn lemma_softirq_constants_valid()
    ensures
        spec_valid_softirq(TIMER_SOFTIRQ),
        spec_valid_softirq(TASKLET_SOFTIRQ),
        spec_valid_softirq(RCU_SOFTIRQ),
        TIMER_SOFTIRQ != TASKLET_SOFTIRQ,
        TASKLET_SOFTIRQ != RCU_SOFTIRQ,
        TIMER_SOFTIRQ != RCU_SOFTIRQ,
{
}

pub trait SoftirqHandler: Send + Sync {
    fn run(&self);
}

exec static HANDLERS_CLASS: LockClass ensures true {
    LockClass::new("softirq_handlers")
}

const fn new_handler_slot(c: &'static LockClass) -> SpinLock<Option<&'static dyn SoftirqHandler>> {
    SpinLock::new(c, None)
}

exec static HANDLERS: [SpinLock<Option<&'static dyn SoftirqHandler>>; NR] ensures true {
    [
        new_handler_slot(&HANDLERS_CLASS), new_handler_slot(&HANDLERS_CLASS),
        new_handler_slot(&HANDLERS_CLASS), new_handler_slot(&HANDLERS_CLASS),
        new_handler_slot(&HANDLERS_CLASS), new_handler_slot(&HANDLERS_CLASS),
        new_handler_slot(&HANDLERS_CLASS), new_handler_slot(&HANDLERS_CLASS),
        new_handler_slot(&HANDLERS_CLASS), new_handler_slot(&HANDLERS_CLASS),
    ]
}

pub struct CpuSoftirq {
    pending: AtomicU32Cell,
    wq: WaitQueue,
    pub runs: AtomicU64Cell,
}

const fn new_cpu_softirq() -> CpuSoftirq {
    CpuSoftirq { pending: AtomicU32Cell::new(0), wq: WaitQueue::new(), runs: AtomicU64Cell::new(0) }
}

exec static CPU: PerCpu<CpuSoftirq> ensures true {
    PerCpu::new(
        new_cpu_softirq(), new_cpu_softirq(), new_cpu_softirq(), new_cpu_softirq(),
        new_cpu_softirq(), new_cpu_softirq(), new_cpu_softirq(), new_cpu_softirq(),
    )
}

pub fn register(nr: u32, h: &'static dyn SoftirqHandler)
{
    if !is_valid_softirq(nr) {
        return;
    }
    *HANDLERS[nr as usize].lock_irqsave() = Some(h);
}

/// `raise_softirq()`: mark pending on this CPU and wake its ksoftirqd.
pub fn raise(nr: u32) {
    let Some(bit) = softirq_bit(nr) else {
        return;
    };
    let c = CPU.this();
    let _ = c.pending.fetch_or(bit);
    if sched::STARTED.load() {
        c.wq.wake_one();
    }
}

fn run(cpu: usize) {
    if cpu >= MAX_CPUS {
        return;
    }
    let c = CPU.on(cpu);
    let (pending, _) = take_pending_mask(c.pending.swap(0));
    let mut nr: usize = 0;
    while nr < NR
        invariant
            nr <= NR,
        decreases NR - nr,
    {
        if is_pending_bit(pending, nr) {
            let h = *HANDLERS[nr].lock_irqsave();
            if let Some(h) = h {
                h.run();
            }
        }
        nr += 1;
    }
    let _ = c.runs.fetch_add(1);
}

exec static NAMES: [&str; MAX_CPUS] ensures true {
    [
        "ksoftirqd/0", "ksoftirqd/1", "ksoftirqd/2", "ksoftirqd/3",
        "ksoftirqd/4", "ksoftirqd/5", "ksoftirqd/6", "ksoftirqd/7",
    ]
}

#[verifier::exec_allows_no_decreases_clause]
fn ksoftirqd_loop(cpu: usize) -> ! {
    loop {
        let c = CPU.on(cpu);
        c.wq.wait_until(|| c.pending.load() != 0);
        run(this_cpu());
    }
}

/// Start `ksoftirqd/cpu`, bound to its CPU.
pub fn start(cpu: usize) {
    let Some(aff) = cpu_affinity_mask(cpu) else {
        return;
    };
    let _ = sched::spawn(NAMES[cpu], aff, move || {
        ksoftirqd_loop(cpu);
    });
}

fn push_spaces(s: &mut String, count: usize) {
    let mut i: usize = 0;
    while i < count
        invariant
            i <= count,
        decreases count - i,
    {
        s.push(' ');
        i += 1;
    }
}

fn push_u64_right_aligned(s: &mut String, v: u64, width: usize) {
    let mut tmp = String::new();
    vfs::vops::push_dec_u64(&mut tmp, v);
    let len = tmp.as_str().len();
    if len < width {
        push_spaces(s, width - len);
    }
    s.push_str(tmp.as_str());
}

fn push_str_right_aligned(s: &mut String, name: &str, width: usize) {
    let len = name.as_bytes().len();
    if len < width {
        push_spaces(s, width - len);
    }
    s.push_str(name);
}

pub fn proc_softirqs() -> String {
    let ncpus = crate::smp::possible();
    let mut s = String::from("                ");
    let mut c: usize = 0;
    while c < ncpus
        invariant
            c <= ncpus,
        decreases ncpus - c,
    {
        let mut cell = String::from("CPU");
        vfs::vops::push_dec_u64(&mut cell, c as u64);
        let clen = cell.as_str().len();
        s.push_str(cell.as_str());
        if clen < 11 {
            push_spaces(&mut s, 11 - clen);
        }
        c += 1;
    }
    s.push('\n');
    let names = ["HI", "TIMER", "NET_TX", "NET_RX", "BLOCK", "IRQ_POLL", "TASKLET", "SCHED", "HRTIMER", "RCU"];
    let mut i: usize = 0;
    while i < NR
        invariant
            i <= NR,
            NR == names@.len(),
        decreases NR - i,
    {
        push_str_right_aligned(&mut s, names[i], 10);
        s.push(':');
        let mut cpu_i: usize = 0;
        while cpu_i < ncpus
            invariant
                cpu_i <= ncpus,
            decreases ncpus - cpu_i,
        {
            let v = if i == RCU_SOFTIRQ as usize && cpu_i < MAX_CPUS {
                CPU.on(cpu_i).runs.load()
            } else {
                0
            };
            s.push(' ');
            push_u64_right_aligned(&mut s, v, 10);
            cpu_i += 1;
        }
        s.push('\n');
        i += 1;
    }
    s
}

} // verus!
