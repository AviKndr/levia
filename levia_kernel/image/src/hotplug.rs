// SPDX-License-Identifier: Apache-2.0
//! CPU hotplug: take a CPU offline and bring it back. Compare kernel/cpu.c
//! (`cpu_down`, `takedown_cpu`) and arch/arm64/kernel/smp.c (`__cpu_disable`,
//! `cpu_die`, `__cpu_die`).
//!
//! Down: the requester marks the CPU dying and kicks it. The dying CPU, from
//! its idle loop, hands every queued task to other CPUs, masks its GIC
//! interface and timer, leaves RCU's set of CPUs grace periods wait for,
//! marks itself offline and calls PSCI CPU_OFF, which does not return. The
//! requester waits until the firmware reports the CPU off (AFFINITY_INFO),
//! then adopts its pending timers. Up: PSCI CPU_ON again, into the same
//! secondary entry path as boot, which finds the CPU's idle task already
//! made and hands it back its parked tasks.
//!
//! Under accel=hvf, PSCI CPU_OFF returns -- which the specification forbids,
//! and which crashes the C kernel (BUG() in cpu_die(), arch/arm64/kernel/
//! smp.c; see the avos-hvf-cpu-hotplug record). QEMU reports the CPU off to
//! AFFINITY_INFO at once and powers it off asynchronously; the hvc returns
//! first. A CPU here that sees CPU_OFF return treats itself as dead anyway
//! -- it already is, to the rest of the kernel -- parks until the power-off
//! lands, and counts the event so the test that asked can say so.
use crate::percpu::MAX_CPUS;
use crate::sched::{self, CPUS};
use sync::hooks::{AtomicI64Cell, AtomicU64Cell, AtomicUsizeCell};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const HP_MAX_CPUS: usize = 8;
pub const VALID_CPU_MASK: u64 = 0xff;
pub const IDLE: usize = 0;
pub const DYING: usize = 1;
pub const DEAD: usize = 2;
pub const UP_REQUESTED: usize = 3;

#[derive(Debug, PartialEq)]
pub enum Error {
    NotOnline,
    BootCpu,
    Timeout,
    StartFailed,
    AlreadyOnline,
}

pub open spec fn spec_valid_cpu(cpu: usize) -> bool {
    cpu < HP_MAX_CPUS
}

pub open spec fn spec_valid_online_mask(mask: u64) -> bool {
    (mask & !VALID_CPU_MASK) == 0u64
}

pub open spec fn spec_cpu_bit(cpu: usize) -> u64 {
    1u64 << (cpu as u64)
}

pub open spec fn spec_is_cpu_in_mask(mask: u64, cpu: usize) -> bool {
    spec_valid_cpu(cpu) && (mask & spec_cpu_bit(cpu)) != 0u64
}

pub open spec fn spec_valid_hp_state(st: usize) -> bool {
    st == IDLE || st == DYING || st == DEAD || st == UP_REQUESTED
}

pub const fn is_valid_cpu(cpu: usize) -> (ok: bool)
    ensures
        ok == spec_valid_cpu(cpu),
{
    cpu < HP_MAX_CPUS
}

pub const fn cpu_bit_mask(cpu: usize) -> (res: Option<u64>)
    ensures
        res.is_some() == spec_valid_cpu(cpu),
        res.is_some() ==> (
            res.unwrap() == spec_cpu_bit(cpu)
            && res.unwrap() != 0u64
            && spec_valid_online_mask(res.unwrap())
        ),
{
    if cpu < HP_MAX_CPUS {
        let b = 1u64 << (cpu as u64);
        proof {
            assert((1u64 << (cpu as u64)) != 0u64 && ((1u64 << (cpu as u64)) & !0xffu64) == 0u64)
                by (bit_vector)
                requires (cpu as u64) < 8u64;
        }
        Some(b)
    } else {
        None
    }
}

pub const fn sanitize_online_mask(raw_mask: u64) -> (mask: u64)
    ensures
        mask == (raw_mask & VALID_CPU_MASK),
        spec_valid_online_mask(mask),
        forall|c: usize| spec_valid_cpu(c) ==> (
            #[trigger] spec_is_cpu_in_mask(mask, c) <==> spec_is_cpu_in_mask(raw_mask, c)
        ),
{
    let m = raw_mask & VALID_CPU_MASK;
    proof {
        assert((m & !0xffu64) == 0u64) by (bit_vector)
            requires m == (raw_mask & 0xffu64);
        assert forall|c: usize| spec_valid_cpu(c) implies (
            #[trigger] spec_is_cpu_in_mask(m, c) <==> spec_is_cpu_in_mask(raw_mask, c)
        ) by {
            let bc = 1u64 << (c as u64);
            assert(((m & bc) != 0u64) <==> ((raw_mask & bc) != 0u64)) by (bit_vector)
                requires m == (raw_mask & 0xffu64), bc == (1u64 << (c as u64)), (c as u64) < 8u64;
        };
    }
    m
}

pub const fn lowest_online_cpu(raw_mask: u64) -> (cpu: usize)
    ensures
        spec_valid_cpu(cpu),
        (raw_mask & VALID_CPU_MASK) != 0u64 ==> (
            spec_is_cpu_in_mask(raw_mask, cpu)
            && forall|k: usize| k < cpu ==> !#[trigger] spec_is_cpu_in_mask(raw_mask, k)
        ),
        (raw_mask & VALID_CPU_MASK) == 0u64 ==> cpu == 0usize,
{
    let m = raw_mask & VALID_CPU_MASK;
    let mut cpu: usize = 0;
    proof {
        assert((m & (((1u64 << 0u64) - 1u64) as u64)) == 0u64) by (bit_vector);
    }
    while cpu < HP_MAX_CPUS
        invariant
            cpu <= HP_MAX_CPUS,
            m == (raw_mask & VALID_CPU_MASK),
            (m & (((1u64 << (cpu as u64)) - 1u64) as u64)) == 0u64,
            forall|k: usize| k < cpu ==> !#[trigger] spec_is_cpu_in_mask(raw_mask, k),
        decreases HP_MAX_CPUS - cpu,
    {
        let bit = 1u64 << (cpu as u64);
        if (m & bit) != 0 {
            proof {
                assert(m != 0u64 && ((raw_mask & bit) != 0u64)) by (bit_vector)
                    requires
                        m == (raw_mask & 0xffu64),
                        bit == (1u64 << (cpu as u64)),
                        (cpu as u64) < 8u64,
                        (m & bit) != 0u64;
            }
            return cpu;
        }
        proof {
            assert((raw_mask & (1u64 << (cpu as u64))) == 0u64) by (bit_vector)
                requires
                    m == (raw_mask & 0xffu64),
                    bit == (1u64 << (cpu as u64)),
                    (cpu as u64) < 8u64,
                    (m & bit) == 0u64;
            let c1 = (cpu + 1usize) as u64;
            assert((m & (((1u64 << c1) - 1u64) as u64)) == 0u64) by (bit_vector)
                requires
                    (cpu as u64) < 8u64,
                    c1 == add(cpu as u64, 1u64),
                    bit == (1u64 << (cpu as u64)),
                    (m & bit) == 0u64,
                    (m & sub(1u64 << (cpu as u64), 1u64)) == 0u64;
        }
        cpu += 1;
    }
    proof {
        assert((raw_mask & 0xffu64) == 0u64) by (bit_vector)
            requires
                m == (raw_mask & 0xffu64),
                (m & sub(1u64 << 8u64, 1u64)) == 0u64;
    }
    0
}

pub const fn pick_heir_cpu(raw_mask: u64, dying_cpu: usize) -> (heir: usize)
    ensures
        spec_valid_cpu(heir),
        ({
            let without_dying = if dying_cpu < HP_MAX_CPUS {
                (raw_mask & VALID_CPU_MASK) & !(1u64 << (dying_cpu as u64))
            } else {
                raw_mask & VALID_CPU_MASK
            };
            (without_dying != 0u64) ==> (
                spec_is_cpu_in_mask(raw_mask, heir)
                && heir != dying_cpu
            )
        }),
{
    let m = sanitize_online_mask(raw_mask);
    let candidates = if let Some(b) = cpu_bit_mask(dying_cpu) {
        m & !b
    } else {
        m
    };
    let heir = lowest_online_cpu(candidates);
    proof {
        if dying_cpu < HP_MAX_CPUS {
            let b = 1u64 << (dying_cpu as u64);
            let without = (raw_mask & 0xffu64) & !b;
            assert(candidates == without);
            assert((without & 0xffu64) == without) by (bit_vector)
                requires without == ((raw_mask & 0xffu64) & !b);
            if without != 0u64 {
                let bh = 1u64 << (heir as u64);
                assert((without & bh) != 0u64);
                assert(((raw_mask & bh) != 0u64) && heir != dying_cpu) by (bit_vector)
                    requires
                        without == ((raw_mask & 0xffu64) & !b),
                        b == (1u64 << (dying_cpu as u64)),
                        bh == (1u64 << (heir as u64)),
                        (dying_cpu as u64) < 8u64,
                        (heir as u64) < 8u64,
                        (without & bh) != 0u64;
            }
        } else {
            assert(candidates == (raw_mask & 0xffu64));
            assert((candidates & 0xffu64) == candidates) by (bit_vector)
                requires candidates == (raw_mask & 0xffu64);
            if candidates != 0u64 {
                let bh = 1u64 << (heir as u64);
                assert(spec_is_cpu_in_mask(candidates, heir));
                assert((candidates & bh) != 0u64);
                assert(((raw_mask & bh) != 0u64)) by (bit_vector)
                    requires
                        candidates == (raw_mask & 0xffu64),
                        bh == (1u64 << (heir as u64)),
                        (heir as u64) < 8u64,
                        (candidates & bh) != 0u64;
            }
        }
    }
    heir
}

pub const fn deadline_after_secs(now_ns: u64, secs: u64) -> (deadline: u64)
    ensures
        deadline >= now_ns,
        ((now_ns as int) + (secs as int) * 1_000_000_000) <= (u64::MAX as int) ==>
            (deadline as int) == (now_ns as int) + (secs as int) * 1_000_000_000,
{
    now_ns.saturating_add(secs.saturating_mul(1_000_000_000))
}

pub const fn stack_top_addr(base: u64, size: u64) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (base as int) + (size as int) <= (u64::MAX as int),
        res.is_some() ==> res.unwrap() == base + size,
{
    base.checked_add(size)
}

pub(crate) exec static STATE: [AtomicUsizeCell; MAX_CPUS] ensures true {
    [
        AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
        AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    ]
}
pub(crate) exec static OFF_RESULT: [AtomicI64Cell; MAX_CPUS] ensures true {
    [
        AtomicI64Cell::new(0), AtomicI64Cell::new(0), AtomicI64Cell::new(0), AtomicI64Cell::new(0),
        AtomicI64Cell::new(0), AtomicI64Cell::new(0), AtomicI64Cell::new(0), AtomicI64Cell::new(0),
    ]
}

/// Each CPU's boot stack, allocated once and reused on every return.
exec static STACKS: [AtomicU64Cell; MAX_CPUS] ensures true {
    [
        AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
        AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    ]
}

/// The CPU whose tick advances jiffies: the lowest online.
pub fn timekeeper() -> usize {
    lowest_online_cpu(crate::smp::online_mask())
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn timekeeper_fast() -> usize {
    lowest_online_cpu(crate::smp::online_mask_relaxed())
}

pub fn stack_top(cpu: usize) -> u64 {
    if !is_valid_cpu(cpu) {
        return 0;
    }
    let s = STACKS[cpu].load();
    let s = if s != 0 {
        s
    } else {
        let s = match crate::memory::alloc_pages(sched::STACK_ORDER) {
            Some(v) => v,
            None => crate::memory::fatal_halt("boot stack"),
        };
        STACKS[cpu].store(s);
        s
    };
    stack_top_addr(s, sched::STACK_SIZE as u64).unwrap_or(u64::MAX)
}

/// Called by every CPU from its idle loop: is it being taken down?
pub fn maybe_die(cpu: usize) {
    if !is_valid_cpu(cpu) || STATE[cpu].load() != DYING {
        return;
    }
    let _f = crate::sysreg::irq_save();
    let _ = sched::migrate_all_from(cpu);
    let heir = pick_heir_cpu(crate::smp::online_mask(), cpu);
    crate::time::migrate_timers_to(heir);
    crate::gic::cpu_down();
    crate::time::cpu_stop();
    crate::rcu::cpu_offline(cpu);
    crate::smp::set_offline(cpu);
    STATE[cpu].store(DEAD);
    let _ = sched::arch_sched_op(sched::ArchSchedOp::HotplugCpuOffPark {
        cpu,
        hvc: crate::psci::is_hvc(),
    });
    crate::memory::fatal_halt("hotplug_cpu_off_park returned");
}

/// How many times PSCI CPU_OFF returned to its caller (the HVF defect).
pub exec static CPU_OFF_RETURNED: AtomicUsizeCell ensures true {
    AtomicUsizeCell::new(0)
}
/// ... and how many times the CPU then resumed itself at secondary_entry.
pub exec static CPU_OFF_RESUMED: AtomicUsizeCell ensures true {
    AtomicUsizeCell::new(0)
}

pub fn off_result(cpu: usize) -> i64 {
    if !is_valid_cpu(cpu) {
        return 0;
    }
    OFF_RESULT[cpu].load()
}

#[verifier::exec_allows_no_decreases_clause]
fn wait_for<F: Fn() -> bool>(cond: F, secs: u64) -> bool
    requires
        cond.requires(()),
{
    let deadline = deadline_after_secs(crate::time::now_ns(), secs);
    while !cond()
        invariant
            cond.requires(()),
    {
        if crate::time::now_ns() > deadline {
            return false;
        }
        crate::time::msleep(1);
    }
    true
}

/// `cpu_down()`.
pub fn cpu_down(cpu: usize) -> Result<(), Error> {
    if cpu == 0 {
        return Err(Error::BootCpu); // as arm64 with its boot CPU: kept online
    }
    if !is_valid_cpu(cpu) || !crate::smp::is_online(cpu) {
        return Err(Error::NotOnline);
    }
    STATE[cpu].store(DYING);
    CPUS.on(cpu).dying.store(true);
    sched::resched_cpu(cpu);
    if !wait_for(|| STATE[cpu].load() == DEAD, 10) {
        return Err(Error::Timeout);
    }
    // The firmware says when the CPU is really off.
    let mpidr = crate::smp::MPIDR[cpu].load();
    if !wait_for(|| crate::psci::affinity_info(mpidr) == 1, 10) {
        return Err(Error::Timeout);
    }
    Ok(())
}

/// `cpu_up()`.
pub fn cpu_up(cpu: usize) -> Result<(), Error> {
    if !is_valid_cpu(cpu) {
        return Err(Error::StartFailed);
    }
    if crate::smp::is_online(cpu) {
        return Err(Error::AlreadyOnline);
    }
    let top = stack_top(cpu);
    let _ = crate::smp::prepare_cpu_up(cpu, top);
    STATE[cpu].store(UP_REQUESTED);
    // wake a CPU parked in wfe after a CPU_OFF that returned (HVF).
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DsbIshSev, 0);
    let ok = crate::smp::cpu_up(cpu, top);
    STATE[cpu].store(IDLE);
    if !ok {
        return Err(Error::StartFailed);
    }
    Ok(())
}

} // verus!
