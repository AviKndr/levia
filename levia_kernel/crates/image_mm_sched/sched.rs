// SPDX-License-Identifier: Apache-2.0
//! Verified scheduler runqueue, nice/priority/timeslice math, and CPU affinity helpers.
use alloc::vec::Vec;
use vfs::errno::{EDEADLK, EINVAL, EPERM};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const STACK_ORDER: usize = 3; // 32 KiB: arm64 THREAD_SIZE is 16 KiB, but Rust frames run larger and an overflow has no guard page
pub const STACK_SIZE: usize = 4096usize << STACK_ORDER;
pub const STACK_END_MAGIC: u64 = 0x57AC6E9D;

pub const RUNNING: u32 = 0;
pub const SLEEPING: u32 = 1;
pub const DEAD: u32 = 2;

pub const TASK_RUNNING: u32 = 0;
pub const TASK_INTERRUPTIBLE: u32 = 1;
pub const TASK_ZOMBIE: u32 = 3;
pub const TASK_DEAD: u32 = 4;

pub const SCHED_MAX_CPUS: usize = 8;
pub const VALID_CPU_MASK: u64 = 0xffu64;
pub const MIN_NICE: i32 = -20;
pub const MAX_NICE: i32 = 19;
pub const DEFAULT_PRIO: i32 = 120;
pub const MIN_USER_PRIO: i32 = 100;
pub const MAX_USER_PRIO: i32 = 139;
pub const NICE_0_LOAD: u32 = 1024;
pub const ADDR_WAIT_BUCKETS: usize = 64;
pub const FAIR_WAKE_LAG_NS: u64 = 20_000_000;
/// Linux 7.3/7.4 EEVDF short-slice wakeup lag credit (4 ms <= FAIR_WAKE_LAG_NS).
pub const FAIR_SHORT_SLICE_LAG_NS: u64 = 4_000_000;

pub const NICE_SLICE: [u32; 40] = [
    64, 60, 56, 52, 48, 44, 40, 36, 33, 30,
    27, 24, 21, 18, 16, 14, 12, 10,  8,  6,
     4,  3,  2,  2,  2,  2,  1,  1,  1,  1,
     1,  1,  1,  1,  1,  1,  1,  1,  1,  1,
];

pub const PRIO_TO_WEIGHT: [u32; 40] = [
    88761, 71755, 56483, 46273, 36291, 29154, 23254, 18705, 14949, 11916,
     9548,  7620,  6100,  4904,  3906,  3121,  2501,  1991,  1586,  1277,
     1024,   820,   655,   526,   423,   335,   272,   215,   172,   137,
      110,    87,    70,    56,    45,    36,    29,    23,    18,    15,
];

pub open spec fn spec_valid_sched_state(s: u32) -> bool {
    s == RUNNING || s == SLEEPING || s == DEAD
}

pub open spec fn spec_valid_nice(nice: i32) -> bool {
    MIN_NICE <= nice && nice <= MAX_NICE
}

pub open spec fn spec_valid_cpu(cpu: usize) -> bool {
    cpu < SCHED_MAX_CPUS
}

pub open spec fn spec_cpu_bit(cpu: usize) -> u64 {
    if spec_valid_cpu(cpu) {
        (1u64 << (cpu as u64)) as u64
    } else {
        0u64
    }
}

pub open spec fn spec_nice_quantum_idx(idx: int) -> u32 {
    NICE_SLICE[idx]
}

pub open spec fn spec_nice_weight_idx(idx: int) -> u32 {
    PRIO_TO_WEIGHT[idx]
}

pub open spec fn spec_valid_weight(w: u32) -> bool {
    15u32 <= w && w <= 88761u32
}

pub const fn clamp_nice(nice: i32) -> (n: i32)
    ensures
        spec_valid_nice(n),
        spec_valid_nice(nice) ==> n == nice,
        nice < MIN_NICE ==> n == MIN_NICE,
        nice > MAX_NICE ==> n == MAX_NICE,
{
    if nice < MIN_NICE {
        MIN_NICE
    } else if nice > MAX_NICE {
        MAX_NICE
    } else {
        nice
    }
}

pub proof fn lemma_tables_bounds()
    ensures
        forall|i: int| 0 <= i && i < 40 ==> (1u32 <= #[trigger] NICE_SLICE[i] && NICE_SLICE[i] <= 64u32),
        forall|i: int| 0 <= i && i < 40 ==> spec_valid_weight(#[trigger] PRIO_TO_WEIGHT[i]),
        forall|i: int, j: int| 0 <= i && i < j && j < 40 ==> #[trigger] PRIO_TO_WEIGHT[i] > #[trigger] PRIO_TO_WEIGHT[j],
        forall|i: int, j: int| 0 <= i && i < j && j < 40 ==> #[trigger] NICE_SLICE[i] >= #[trigger] NICE_SLICE[j],
        PRIO_TO_WEIGHT[20] == NICE_0_LOAD,
        NICE_SLICE[20] == 4u32,
        NICE_SLICE[0] == 64u32,
        NICE_SLICE[39] == 1u32,
{
    assert(forall|i: int| 0 <= i && i < 40 ==> (1u32 <= #[trigger] NICE_SLICE[i] && NICE_SLICE[i] <= 64u32)) by {
        assert(NICE_SLICE[0] == 64u32 && NICE_SLICE[39] == 1u32);
    };
}

pub const fn nice_quantum(nice: i32) -> (q: u32)
    ensures
        1u32 <= q && q <= 64u32,
        q == spec_nice_quantum_idx(((if nice < MIN_NICE { MIN_NICE } else if nice > MAX_NICE { MAX_NICE } else { nice }) + 20i32) as int),
        nice == -20i32 ==> q == 64u32,
        nice == 0i32 ==> q == 4u32,
        nice == 19i32 ==> q == 1u32,
{
    let n = clamp_nice(nice);
    let idx = (n + 20) as usize;
    proof {
        lemma_tables_bounds();
    }
    NICE_SLICE[idx]
}

pub const fn nice_to_weight(nice: i32) -> (w: u32)
    ensures
        spec_valid_weight(w),
        w == spec_nice_weight_idx(((if nice < MIN_NICE { MIN_NICE } else if nice > MAX_NICE { MAX_NICE } else { nice }) + 20i32) as int),
        nice == 0i32 ==> w == NICE_0_LOAD,
{
    let n = clamp_nice(nice);
    let idx = (n + 20) as usize;
    proof {
        lemma_tables_bounds();
    }
    PRIO_TO_WEIGHT[idx]
}

pub proof fn lemma_nice_weight_monotonic(n1: i32, n2: i32)
    requires
        spec_valid_nice(n1),
        spec_valid_nice(n2),
        n1 < n2,
    ensures
        spec_nice_weight_idx((n1 + 20i32) as int) > spec_nice_weight_idx((n2 + 20i32) as int),
{
    lemma_tables_bounds();
    let i = (n1 + 20i32) as int;
    let j = (n2 + 20i32) as int;
    assert(0 <= i && i < j && j < 40);
}

pub const fn next_slice_tick(left: u32, nice: i32) -> (out: (u32, bool))
    ensures
        1u32 <= out.0 && out.0 <= 64u32,
        left > 1u32 ==> (
            out.0 == (if left - 1u32 > 64u32 { 64u32 } else { ((left - 1u32) as u32) })
            && !out.1
        ),
        (1u32 < left && left <= 65u32) ==> (out.0 == left - 1u32 && !out.1),
        left <= 1u32 ==> (
            out.1
            && out.0 == spec_nice_quantum_idx(((if nice < MIN_NICE { MIN_NICE } else if nice > MAX_NICE { MAX_NICE } else { nice }) + 20i32) as int)
        ),
{
    if left <= 1 {
        (nice_quantum(nice), true)
    } else {
        let next = left - 1;
        if next > 64 {
            (64, false)
        } else {
            (next, false)
        }
    }
}

pub const fn delta_ns(now: u64, last: u64) -> (d: u64)
    ensures
        now >= last ==> (d as int) == (now as int) - (last as int),
        now < last ==> d == 0u64,
{
    now.saturating_sub(last)
}

pub const fn calc_delta_fair(delta_exec: u64, weight: u32) -> (vdelta: u64)
    requires
        spec_valid_weight(weight),
    ensures
        delta_exec == 0u64 ==> vdelta == 0u64,
        weight == NICE_0_LOAD ==> vdelta == delta_exec,
{
    if weight == NICE_0_LOAD {
        return delta_exec;
    }
    let num: u128 = (delta_exec as u128) * (NICE_0_LOAD as u128);
    let den: u128 = weight as u128;
    let q: u128 = num / den;
    if q > (u64::MAX as u128) {
        u64::MAX
    } else {
        q as u64
    }
}

pub const fn advance_vruntime(vruntime: u64, delta_exec: u64, nice: i32) -> (new_vr: u64)
    ensures
        new_vr >= vruntime,
{
    let w = nice_to_weight(nice);
    let dv = calc_delta_fair(delta_exec, w);
    vruntime.saturating_add(dv)
}

pub const fn addr_bucket_idx(addr: usize) -> (idx: usize)
    ensures
        idx < ADDR_WAIT_BUCKETS,
{
    let h = ((addr >> 4usize) as u64).wrapping_mul(0x9e37_79b9u64) >> 26u64;
    let idx = (h & 63u64) as usize;
    proof {
        assert((h & 63u64) < 64u64) by (bit_vector);
    }
    idx
}

pub const fn valid_cpu(cpu: usize) -> (ok: bool)
    ensures
        ok == spec_valid_cpu(cpu),
{
    cpu < SCHED_MAX_CPUS
}

pub const fn cpu_bit(cpu: usize) -> (m: u64)
    ensures
        m == spec_cpu_bit(cpu),
        spec_valid_cpu(cpu) ==> (m != 0u64 && (m & VALID_CPU_MASK) == m),
{
    if cpu < SCHED_MAX_CPUS {
        let m = 1u64 << (cpu as u64);
        proof {
            assert((1u64 << (cpu as u64)) != 0u64 && ((1u64 << (cpu as u64)) & 0xffu64) == (1u64 << (cpu as u64))) by (bit_vector)
                requires cpu < 8usize;
        }
        m
    } else {
        0
    }
}

pub const fn fallback_allowed_cpu(mask: u64, last: usize) -> (cpu: usize)
    ensures
        spec_valid_cpu(cpu),
        (spec_valid_cpu(last) && (mask & spec_cpu_bit(last)) != 0u64) ==> cpu == last,
        (!(spec_valid_cpu(last) && (mask & spec_cpu_bit(last)) != 0u64) && (mask & VALID_CPU_MASK) != 0u64)
            ==> (mask & spec_cpu_bit(cpu)) != 0u64,
{
    if last < SCHED_MAX_CPUS && (mask & cpu_bit(last)) != 0 {
        return last;
    }
    let mut c: usize = 0;
    while c < SCHED_MAX_CPUS
        invariant
            c <= SCHED_MAX_CPUS,
            !(spec_valid_cpu(last) && (mask & spec_cpu_bit(last)) != 0u64),
            forall|k: usize| k < c ==> (mask & #[trigger] spec_cpu_bit(k)) == 0u64,
        decreases SCHED_MAX_CPUS - c,
    {
        if (mask & (1u64 << (c as u64))) != 0 {
            return c;
        }
        c += 1;
    }
    proof {
        let b0 = mask & (1u64 << 0u64);
        let b1 = mask & (1u64 << 1u64);
        let b2 = mask & (1u64 << 2u64);
        let b3 = mask & (1u64 << 3u64);
        let b4 = mask & (1u64 << 4u64);
        let b5 = mask & (1u64 << 5u64);
        let b6 = mask & (1u64 << 6u64);
        let b7 = mask & (1u64 << 7u64);
        assert(b0 == 0u64 && b1 == 0u64 && b2 == 0u64 && b3 == 0u64 && b4 == 0u64 && b5 == 0u64 && b6 == 0u64 && b7 == 0u64) by {
            assert((mask & spec_cpu_bit(0)) == 0u64);
            assert((mask & spec_cpu_bit(1)) == 0u64);
            assert((mask & spec_cpu_bit(2)) == 0u64);
            assert((mask & spec_cpu_bit(3)) == 0u64);
            assert((mask & spec_cpu_bit(4)) == 0u64);
            assert((mask & spec_cpu_bit(5)) == 0u64);
            assert((mask & spec_cpu_bit(6)) == 0u64);
            assert((mask & spec_cpu_bit(7)) == 0u64);
        };
        assert((mask & 0xffu64) == 0u64) by (bit_vector)
            requires
                (mask & (1u64 << 0u64)) == 0u64,
                (mask & (1u64 << 1u64)) == 0u64,
                (mask & (1u64 << 2u64)) == 0u64,
                (mask & (1u64 << 3u64)) == 0u64,
                (mask & (1u64 << 4u64)) == 0u64,
                (mask & (1u64 << 5u64)) == 0u64,
                (mask & (1u64 << 6u64)) == 0u64,
                (mask & (1u64 << 7u64)) == 0u64;
    }
    0
}

pub const fn select_cpu_pure(
    mask: u64,
    online: u64,
    dying: u64,
    last: usize,
    loads: &[usize; SCHED_MAX_CPUS],
) -> (cpu: usize)
    ensures
        spec_valid_cpu(cpu),
        ((mask & online & !dying) & VALID_CPU_MASK) != 0u64 ==> ({
            let avail = mask & online & !dying & VALID_CPU_MASK;
            (avail & spec_cpu_bit(cpu)) != 0u64
                && (forall|k: usize| k < SCHED_MAX_CPUS && (avail & #[trigger] spec_cpu_bit(k)) != 0u64 ==> loads[cpu as int] <= loads[k as int])
        }),
{
    let avail = mask & online & !dying & VALID_CPU_MASK;
    if avail == 0 {
        return fallback_allowed_cpu(mask, last);
    }
    if last < SCHED_MAX_CPUS && (avail & (1u64 << (last as u64))) != 0 && loads[last] == 0 {
        return last;
    }
    let mut best: usize = SCHED_MAX_CPUS;
    let mut best_load: usize = usize::MAX;
    let mut found_some = false;
    let mut c: usize = 0;
    while c < SCHED_MAX_CPUS
        invariant
            c <= SCHED_MAX_CPUS,
            !found_some ==> (
                best == SCHED_MAX_CPUS
                && best_load == usize::MAX
                && (forall|k: usize| k < c ==> (avail & #[trigger] spec_cpu_bit(k)) == 0u64)
            ),
            found_some ==> (
                spec_valid_cpu(best)
                && (avail & spec_cpu_bit(best)) != 0u64
                && best_load == loads[best as int]
                && (forall|k: usize| k < c && (avail & #[trigger] spec_cpu_bit(k)) != 0u64 ==> best_load <= loads[k as int])
            ),
        decreases SCHED_MAX_CPUS - c,
    {
        if (avail & (1u64 << (c as u64))) != 0 {
            let l = loads[c];
            if !found_some || l < best_load || (l == best_load && c == last) {
                best = c;
                best_load = l;
                found_some = true;
            }
        }
        c += 1;
    }
    if found_some {
        if last < SCHED_MAX_CPUS && (avail & (1u64 << (last as u64))) != 0 && loads[last] == best_load {
            return last;
        }
        best
    } else {
        proof {
            assert(
                (avail & (1u64 << 0u64)) == 0u64
                && (avail & (1u64 << 1u64)) == 0u64
                && (avail & (1u64 << 2u64)) == 0u64
                && (avail & (1u64 << 3u64)) == 0u64
                && (avail & (1u64 << 4u64)) == 0u64
                && (avail & (1u64 << 5u64)) == 0u64
                && (avail & (1u64 << 6u64)) == 0u64
                && (avail & (1u64 << 7u64)) == 0u64
            ) by {
                assert((avail & spec_cpu_bit(0)) == 0u64);
                assert((avail & spec_cpu_bit(1)) == 0u64);
                assert((avail & spec_cpu_bit(2)) == 0u64);
                assert((avail & spec_cpu_bit(3)) == 0u64);
                assert((avail & spec_cpu_bit(4)) == 0u64);
                assert((avail & spec_cpu_bit(5)) == 0u64);
                assert((avail & spec_cpu_bit(6)) == 0u64);
                assert((avail & spec_cpu_bit(7)) == 0u64);
            };
            assert((avail & 0xffu64) == 0u64) by (bit_vector)
                requires
                    (avail & (1u64 << 0u64)) == 0u64,
                    (avail & (1u64 << 1u64)) == 0u64,
                    (avail & (1u64 << 2u64)) == 0u64,
                    (avail & (1u64 << 3u64)) == 0u64,
                    (avail & (1u64 << 4u64)) == 0u64,
                    (avail & (1u64 << 5u64)) == 0u64,
                    (avail & (1u64 << 6u64)) == 0u64,
                    (avail & (1u64 << 7u64)) == 0u64;
            assert(avail == 0u64) by (bit_vector)
                requires avail == (mask & online & !dying & 0xffu64), (avail & 0xffu64) == 0u64;
        }
        0
    }
}

/// Linux 7.3/7.4 EEVDF wakeup vruntime: preserves the runqueue lag bound
/// (`vr >= min_vr - FAIR_WAKE_LAG_NS`) while granting short-burst waking tasks
/// bounded lag credit (`FAIR_SHORT_SLICE_LAG_NS`) so interactive threads preempt
/// CPU-bound batch spinners immediately.
pub const fn eevdf_wakeup_vruntime(old_vr: u64, min_vr: u64, short_burst: bool) -> (vr: u64)
    ensures
        vr as int >= (min_vr as int) - (FAIR_WAKE_LAG_NS as int),
        !short_burst ==> vr >= old_vr,
        short_burst ==> ({
            let floor: u64 = if min_vr >= FAIR_WAKE_LAG_NS { (min_vr - FAIR_WAKE_LAG_NS) as u64 } else { 0u64 };
            vr <= (if old_vr < floor { floor } else { old_vr })
        }),
{
    let floor = delta_ns(min_vr, FAIR_WAKE_LAG_NS);
    let base = if old_vr < floor { floor } else { old_vr };
    if short_burst {
        let credit = delta_ns(min_vr, FAIR_SHORT_SLICE_LAG_NS);
        if credit < base { credit } else { base }
    } else {
        base
    }
}

/// Moving a fair task from one CPU's queue to another's. Each CPU's vruntime
/// clock advances at its own rate (how many tasks share it, and their weights),
/// so an absolute vruntime from `src` means nothing on `dst`: a task carried from
/// a CPU whose clock is ahead waits until every task on `dst` catches up. Keep the
/// task's position relative to the source queue's floor instead, bounded both
/// ways by `FAIR_WAKE_LAG_NS`.
pub const fn fair_migrate_vruntime(old_vr: u64, src_min: u64, dst_min: u64) -> (vr: u64)
    ensures
        vr as int >= (dst_min as int) - (FAIR_WAKE_LAG_NS as int),
        vr as int <= (dst_min as int) + (FAIR_WAKE_LAG_NS as int),
        (old_vr >= src_min && old_vr - src_min <= FAIR_WAKE_LAG_NS
            && (dst_min as int) + ((old_vr - src_min) as int) <= u64::MAX as int)
            ==> vr as int == (dst_min as int) + ((old_vr - src_min) as int),
        (old_vr < src_min && src_min - old_vr <= FAIR_WAKE_LAG_NS && dst_min >= src_min - old_vr)
            ==> vr as int == (dst_min as int) - ((src_min - old_vr) as int),
{
    if old_vr >= src_min {
        let ahead = old_vr - src_min;
        let a = if ahead > FAIR_WAKE_LAG_NS { FAIR_WAKE_LAG_NS } else { ahead };
        dst_min.saturating_add(a)
    } else {
        let behind = src_min - old_vr;
        let b = if behind > FAIR_WAKE_LAG_NS { FAIR_WAKE_LAG_NS } else { behind };
        delta_ns(dst_min, b)
    }
}

/// Seeded symmetric CPU wakeup placement: preserves `last` affinity when idle and
/// proves minimum-load optimality across all available CPUs, while rotating tie-breaks
/// by `seed % SCHED_MAX_CPUS` to avoid hot-spotting CPU 0 under bursty wakeups.
pub const fn select_cpu_pure_seeded(
    mask: u64,
    online: u64,
    dying: u64,
    last: usize,
    loads: &[usize; SCHED_MAX_CPUS],
    seed: usize,
) -> (cpu: usize)
    ensures
        spec_valid_cpu(cpu),
        ((mask & online & !dying) & VALID_CPU_MASK) != 0u64 ==> ({
            let avail = mask & online & !dying & VALID_CPU_MASK;
            (avail & spec_cpu_bit(cpu)) != 0u64
                && (forall|k: usize| k < SCHED_MAX_CPUS && (avail & #[trigger] spec_cpu_bit(k)) != 0u64 ==> loads[cpu as int] <= loads[k as int])
        }),
{
    let avail = mask & online & !dying & VALID_CPU_MASK;
    if avail == 0 {
        return fallback_allowed_cpu(mask, last);
    }
    if last < SCHED_MAX_CPUS && (avail & (1u64 << (last as u64))) != 0 && loads[last] == 0 {
        return last;
    }
    let off = seed % SCHED_MAX_CPUS;
    let mut best: usize = SCHED_MAX_CPUS;
    let mut best_load: usize = usize::MAX;
    let mut found_some = false;
    let mut i: usize = 0;
    while i < SCHED_MAX_CPUS
        invariant
            i <= SCHED_MAX_CPUS,
            off < SCHED_MAX_CPUS,
            !found_some ==> (
                best == SCHED_MAX_CPUS
                && best_load == usize::MAX
                && (forall|j: usize| j < i ==> (avail & #[trigger] spec_cpu_bit((((j as int) + (off as int)) % (SCHED_MAX_CPUS as int)) as usize)) == 0u64)
            ),
            found_some ==> (
                spec_valid_cpu(best)
                && (avail & spec_cpu_bit(best)) != 0u64
                && best_load == loads[best as int]
                && (forall|j: usize| j < i && (avail & #[trigger] spec_cpu_bit((((j as int) + (off as int)) % (SCHED_MAX_CPUS as int)) as usize)) != 0u64 ==> best_load <= loads[(((j as int) + (off as int)) % (SCHED_MAX_CPUS as int))])
            ),
        decreases SCHED_MAX_CPUS - i,
    {
        let c = (i + off) % SCHED_MAX_CPUS;
        if (avail & (1u64 << (c as u64))) != 0 {
            let l = loads[c];
            if !found_some || l < best_load || (l == best_load && c == last) {
                best = c;
                best_load = l;
                found_some = true;
            }
        }
        i += 1;
    }
    if found_some {
        proof {
            assert forall|k: usize| k < SCHED_MAX_CPUS && (avail & #[trigger] spec_cpu_bit(k)) != 0u64
                implies loads[best as int] <= loads[k as int] by {
                let j: usize = if k >= off { (k - off) as usize } else { (k + SCHED_MAX_CPUS - off) as usize };
                assert(j < SCHED_MAX_CPUS);
                assert(((((j as int) + (off as int)) % (SCHED_MAX_CPUS as int)) as usize) == k);
                assert((avail & spec_cpu_bit((((j as int) + (off as int)) % (SCHED_MAX_CPUS as int)) as usize)) != 0u64);
            };
        }
        if last < SCHED_MAX_CPUS && (avail & (1u64 << (last as u64))) != 0 && loads[last] == best_load {
            return last;
        }
        best
    } else {
        proof {
            assert forall|k: usize| k < SCHED_MAX_CPUS implies (avail & #[trigger] spec_cpu_bit(k)) == 0u64 by {
                let j: usize = if k >= off { (k - off) as usize } else { (k + SCHED_MAX_CPUS - off) as usize };
                assert(j < SCHED_MAX_CPUS);
                assert(((((j as int) + (off as int)) % (SCHED_MAX_CPUS as int)) as usize) == k);
                assert((avail & spec_cpu_bit((((j as int) + (off as int)) % (SCHED_MAX_CPUS as int)) as usize)) == 0u64);
            };
            assert(
                (avail & (1u64 << 0u64)) == 0u64
                && (avail & (1u64 << 1u64)) == 0u64
                && (avail & (1u64 << 2u64)) == 0u64
                && (avail & (1u64 << 3u64)) == 0u64
                && (avail & (1u64 << 4u64)) == 0u64
                && (avail & (1u64 << 5u64)) == 0u64
                && (avail & (1u64 << 6u64)) == 0u64
                && (avail & (1u64 << 7u64)) == 0u64
            ) by {
                assert((avail & spec_cpu_bit(0)) == 0u64);
                assert((avail & spec_cpu_bit(1)) == 0u64);
                assert((avail & spec_cpu_bit(2)) == 0u64);
                assert((avail & spec_cpu_bit(3)) == 0u64);
                assert((avail & spec_cpu_bit(4)) == 0u64);
                assert((avail & spec_cpu_bit(5)) == 0u64);
                assert((avail & spec_cpu_bit(6)) == 0u64);
                assert((avail & spec_cpu_bit(7)) == 0u64);
            };
            assert((avail & 0xffu64) == 0u64) by (bit_vector)
                requires
                    (avail & (1u64 << 0u64)) == 0u64,
                    (avail & (1u64 << 1u64)) == 0u64,
                    (avail & (1u64 << 2u64)) == 0u64,
                    (avail & (1u64 << 3u64)) == 0u64,
                    (avail & (1u64 << 4u64)) == 0u64,
                    (avail & (1u64 << 5u64)) == 0u64,
                    (avail & (1u64 << 6u64)) == 0u64,
                    (avail & (1u64 << 7u64)) == 0u64;
            assert(avail == 0u64) by (bit_vector)
                requires avail == (mask & online & !dying & 0xffu64), (avail & 0xffu64) == 0u64;
        }
        0
    }
}

pub const fn steal_victim_order(cpu: usize, offset: usize) -> (victim: usize)
    requires
        spec_valid_cpu(cpu),
        offset < SCHED_MAX_CPUS,
    ensures
        spec_valid_cpu(victim),
        offset >= 1usize ==> victim != cpu,
{
    (cpu + offset) % SCHED_MAX_CPUS
}

// ============================================================================
// Track 7A: Scheduler Classes, EDF, Autogroup, RT Bandwidth, Scalable SMP,
//           PI Futex / Robust List Math, NTP Slewing & Watchdog Thresholds
// ============================================================================

pub const SCHED_NORMAL: u32 = 0;
pub const SCHED_OTHER: u32 = 0;
pub const SCHED_FIFO: u32 = 1;
pub const SCHED_RR: u32 = 2;
pub const SCHED_BATCH: u32 = 3;
pub const SCHED_IDLE: u32 = 5;
pub const SCHED_DEADLINE: u32 = 6;
pub const SCHED_RESET_ON_FORK: u32 = 0x4000_0000;

pub const SCHED_CLASS_DL: u8 = 0;
pub const SCHED_CLASS_RT: u8 = 1;
pub const SCHED_CLASS_FAIR: u8 = 2;
pub const SCHED_CLASS_IDLE: u8 = 3;

pub const MAX_RT_USER_PRIO: i32 = 99;
pub const MIN_RT_USER_PRIO: i32 = 1;
pub const DEFAULT_RT_PERIOD_US: i32 = 1_000_000;
pub const DEFAULT_RT_RUNTIME_US: i32 = 950_000;
pub const DEFAULT_RR_TIMESLICE_MS: i32 = 100;
pub const HZ_DEFAULT: u32 = 250;

pub const FUTEX_WAITERS: u32 = 0x8000_0000;
pub const FUTEX_OWNER_DIED: u32 = 0x4000_0000;
pub const FUTEX_TID_MASK: u32 = 0x3fff_ffff;
pub const ROBUST_LIST_LIMIT: usize = 2048;

pub const ADJ_OFFSET: u32 = 0x0001;
pub const ADJ_FREQUENCY: u32 = 0x0002;
pub const ADJ_MAXERROR: u32 = 0x0004;
pub const ADJ_ESTERROR: u32 = 0x0008;
pub const ADJ_STATUS: u32 = 0x0010;
pub const ADJ_TIMECONST: u32 = 0x0020;
pub const ADJ_TAI: u32 = 0x0080;
pub const ADJ_SETOFFSET: u32 = 0x0100;
pub const ADJ_MICRO: u32 = 0x1000;
pub const ADJ_NANO: u32 = 0x2000;
pub const ADJ_TICK: u32 = 0x4000;
pub const ADJ_ADJTIME: u32 = 0x8000;
pub const ADJ_OFFSET_SINGLESHOT: u32 = 0x8001;
pub const ADJ_OFFSET_SS_READ: u32 = 0xa001;

pub const STA_PLL: i32 = 0x0001;
pub const STA_INS: i32 = 0x0010;
pub const STA_DEL: i32 = 0x0020;
pub const STA_UNSYNC: i32 = 0x0040;
pub const STA_NANO: i32 = 0x2000;

pub const TIME_OK: i32 = 0;
pub const TIME_INS: i32 = 1;
pub const TIME_DEL: i32 = 2;
pub const TIME_ERROR: i32 = 5;

pub const MAX_TIMEX_OFFSET_US: i64 = 500_000;
pub const MAX_TIMEX_OFFSET_NS: i64 = 500_000_000;
pub const MAX_TIMEX_FREQ_SCALED: i64 = 32_768_000;
pub const MIN_TICK_USEC: i64 = 9_000;
pub const MAX_TICK_USEC: i64 = 11_000;

pub open spec fn spec_policy_base(policy: u32) -> u32 {
    policy & !SCHED_RESET_ON_FORK
}

pub open spec fn spec_policy_class(policy: u32) -> u8 {
    let base = spec_policy_base(policy);
    if base == SCHED_DEADLINE {
        SCHED_CLASS_DL
    } else if base == SCHED_FIFO || base == SCHED_RR {
        SCHED_CLASS_RT
    } else if base == SCHED_IDLE {
        SCHED_CLASS_IDLE
    } else {
        SCHED_CLASS_FAIR
    }
}

pub open spec fn spec_clamp_rt_prio(prio: i32) -> i32 {
    if prio < MIN_RT_USER_PRIO {
        MIN_RT_USER_PRIO
    } else if prio > MAX_RT_USER_PRIO {
        MAX_RT_USER_PRIO
    } else {
        prio
    }
}

pub const fn policy_base(policy: u32) -> (base: u32)
    ensures
        base == spec_policy_base(policy),
        (base & SCHED_RESET_ON_FORK) == 0u32,
{
    let base = policy & !SCHED_RESET_ON_FORK;
    proof {
        assert(((policy & !0x4000_0000u32) & 0x4000_0000u32) == 0u32) by (bit_vector);
    }
    base
}

pub const fn policy_class(policy: u32) -> (cls: u8)
    ensures
        cls == spec_policy_class(policy),
        cls <= SCHED_CLASS_IDLE,
{
    let base = policy_base(policy);
    if base == SCHED_DEADLINE {
        SCHED_CLASS_DL
    } else if base == SCHED_FIFO || base == SCHED_RR {
        SCHED_CLASS_RT
    } else if base == SCHED_IDLE {
        SCHED_CLASS_IDLE
    } else {
        SCHED_CLASS_FAIR
    }
}

pub const fn clamp_rt_prio(prio: i32) -> (p: i32)
    ensures
        p == spec_clamp_rt_prio(prio),
        MIN_RT_USER_PRIO <= p && p <= MAX_RT_USER_PRIO,
{
    if prio < MIN_RT_USER_PRIO {
        MIN_RT_USER_PRIO
    } else if prio > MAX_RT_USER_PRIO {
        MAX_RT_USER_PRIO
    } else {
        prio
    }
}

pub open spec fn spec_effective_sched_class(policy: u32, pi_prio: i32) -> u8 {
    let base_cls = spec_policy_class(policy);
    if base_cls == SCHED_CLASS_DL {
        SCHED_CLASS_DL
    } else if base_cls == SCHED_CLASS_RT || pi_prio > 0i32 {
        SCHED_CLASS_RT
    } else {
        base_cls
    }
}

pub open spec fn spec_effective_rt_prio(policy: u32, rt_prio: i32, pi_prio: i32) -> i32 {
    let base_cls = spec_policy_class(policy);
    if base_cls == SCHED_CLASS_DL {
        0i32
    } else if base_cls == SCHED_CLASS_RT {
        let base_p = spec_clamp_rt_prio(rt_prio);
        if pi_prio > 0i32 {
            let boost_p = spec_clamp_rt_prio(pi_prio);
            if boost_p > base_p { boost_p } else { base_p }
        } else {
            base_p
        }
    } else if pi_prio > 0i32 {
        spec_clamp_rt_prio(pi_prio)
    } else {
        0i32
    }
}

pub const fn effective_sched_class(policy: u32, pi_prio: i32) -> (cls: u8)
    ensures
        cls == spec_effective_sched_class(policy, pi_prio),
        cls <= SCHED_CLASS_IDLE,
        spec_policy_class(policy) == SCHED_CLASS_DL ==> cls == SCHED_CLASS_DL,
        (spec_policy_class(policy) == SCHED_CLASS_RT || pi_prio > 0i32) && spec_policy_class(policy) != SCHED_CLASS_DL
            ==> cls == SCHED_CLASS_RT,
{
    let base_cls = policy_class(policy);
    if base_cls == SCHED_CLASS_DL {
        SCHED_CLASS_DL
    } else if base_cls == SCHED_CLASS_RT || pi_prio > 0 {
        SCHED_CLASS_RT
    } else {
        base_cls
    }
}

pub const fn effective_rt_prio(policy: u32, rt_prio: i32, pi_prio: i32) -> (p: i32)
    ensures
        p == spec_effective_rt_prio(policy, rt_prio, pi_prio),
        0i32 <= p && p <= MAX_RT_USER_PRIO,
        (spec_policy_class(policy) == SCHED_CLASS_RT || (spec_policy_class(policy) != SCHED_CLASS_DL && pi_prio > 0i32))
            ==> (MIN_RT_USER_PRIO <= p && p <= MAX_RT_USER_PRIO),
{
    let base_cls = policy_class(policy);
    if base_cls == SCHED_CLASS_DL {
        0
    } else if base_cls == SCHED_CLASS_RT {
        let base_p = clamp_rt_prio(rt_prio);
        if pi_prio > 0 {
            let boost_p = clamp_rt_prio(pi_prio);
            if boost_p > base_p { boost_p } else { base_p }
        } else {
            base_p
        }
    } else if pi_prio > 0 {
        clamp_rt_prio(pi_prio)
    } else {
        0
    }
}

pub open spec fn spec_task_beats(
    cand_cls: u8,
    cand_rt: i32,
    cand_dl: u64,
    cand_vr: u64,
    cur_cls: u8,
    cur_rt: i32,
    cur_dl: u64,
    cur_vr: u64,
) -> bool {
    if cand_cls != cur_cls {
        cand_cls < cur_cls
    } else if cand_cls == SCHED_CLASS_DL {
        cand_dl < cur_dl
    } else if cand_cls == SCHED_CLASS_RT {
        cand_rt > cur_rt
    } else if cand_cls == SCHED_CLASS_FAIR {
        cand_vr < cur_vr
    } else {
        false
    }
}

pub const fn task_beats(
    cand_cls: u8,
    cand_rt: i32,
    cand_dl: u64,
    cand_vr: u64,
    cur_cls: u8,
    cur_rt: i32,
    cur_dl: u64,
    cur_vr: u64,
) -> (beats: bool)
    ensures
        beats == spec_task_beats(cand_cls, cand_rt, cand_dl, cand_vr, cur_cls, cur_rt, cur_dl, cur_vr),
        cand_cls < cur_cls ==> beats,
        cand_cls > cur_cls ==> !beats,
        (cand_cls == SCHED_CLASS_RT && cur_cls == SCHED_CLASS_RT) ==> (beats <==> cand_rt > cur_rt),
        (cand_cls == SCHED_CLASS_DL && cur_cls == SCHED_CLASS_DL) ==> (beats <==> cand_dl < cur_dl),
{
    if cand_cls != cur_cls {
        cand_cls < cur_cls
    } else if cand_cls == SCHED_CLASS_DL {
        cand_dl < cur_dl
    } else if cand_cls == SCHED_CLASS_RT {
        cand_rt > cur_rt
    } else if cand_cls == SCHED_CLASS_FAIR {
        cand_vr < cur_vr
    } else {
        false
    }
}

pub proof fn lemma_task_beats_order(
    c1: u8, r1: i32, d1: u64, v1: u64,
    c2: u8, r2: i32, d2: u64, v2: u64,
    c3: u8, r3: i32, d3: u64, v3: u64,
)
    ensures
        !spec_task_beats(c1, r1, d1, v1, c1, r1, d1, v1),
        spec_task_beats(c1, r1, d1, v1, c2, r2, d2, v2)
            ==> !spec_task_beats(c2, r2, d2, v2, c1, r1, d1, v1),
        (spec_task_beats(c1, r1, d1, v1, c2, r2, d2, v2)
            && spec_task_beats(c2, r2, d2, v2, c3, r3, d3, v3))
            ==> spec_task_beats(c1, r1, d1, v1, c3, r3, d3, v3),
        (c1 <= SCHED_CLASS_IDLE
            && c2 <= SCHED_CLASS_IDLE
            && c3 <= SCHED_CLASS_IDLE
            && !spec_task_beats(c1, r1, d1, v1, c2, r2, d2, v2)
            && !spec_task_beats(c2, r2, d2, v2, c3, r3, d3, v3))
            ==> !spec_task_beats(c1, r1, d1, v1, c3, r3, d3, v3),
{
}

// ---- VR3 Verified Live RunQueue -------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RunQueueEntry {
    pub task_id: u64,
    pub state: u32,
    pub policy: u32,
    pub sched_class: u8,
    pub rt_prio: i32,
    pub pi_prio: i32,
    pub effective_rt: i32,
    pub nice: i32,
    pub vruntime: u64,
    pub dl_abs_deadline: u64,
    pub dl_throttled: bool,
    pub cpu_mask: u64,
    pub on_cpu: bool,
}

pub open spec fn spec_valid_sched_policy(policy: u32) -> bool {
    let base = spec_policy_base(policy);
    (policy == base || policy == (base | SCHED_RESET_ON_FORK))
        && (base == SCHED_NORMAL
            || base == SCHED_FIFO
            || base == SCHED_RR
            || base == SCHED_BATCH
            || base == SCHED_IDLE
            || base == SCHED_DEADLINE)
}

pub open spec fn spec_entry_valid(e: RunQueueEntry) -> bool {
    e.task_id != 0u64
        && e.state == RUNNING
        && spec_valid_sched_policy(e.policy)
        && e.sched_class == spec_effective_sched_class(e.policy, e.pi_prio)
        && e.sched_class <= SCHED_CLASS_IDLE
        && spec_valid_nice(e.nice)
        && (0i32 <= e.pi_prio && e.pi_prio <= MAX_RT_USER_PRIO)
        && (spec_policy_class(e.policy) == SCHED_CLASS_RT
            ==> (MIN_RT_USER_PRIO <= e.rt_prio && e.rt_prio <= MAX_RT_USER_PRIO))
        && (spec_policy_class(e.policy) != SCHED_CLASS_RT ==> e.rt_prio == 0i32)
        && e.effective_rt == spec_effective_rt_prio(e.policy, e.rt_prio, e.pi_prio)
        && (e.sched_class == SCHED_CLASS_RT
            ==> (MIN_RT_USER_PRIO <= e.effective_rt && e.effective_rt <= MAX_RT_USER_PRIO))
        && (e.sched_class != SCHED_CLASS_RT ==> e.effective_rt == 0i32)
        && (e.dl_throttled ==> e.dl_abs_deadline == u64::MAX)
}

pub open spec fn spec_entry_vruntime_ok(min_vruntime: u64, e: RunQueueEntry) -> bool {
    e.sched_class == SCHED_CLASS_FAIR
        ==> e.vruntime as int >= (min_vruntime as int) - (FAIR_WAKE_LAG_NS as int)
}

pub open spec fn spec_entry_eligible(e: RunQueueEntry, rt_throttled: bool) -> bool {
    if e.sched_class == SCHED_CLASS_DL {
        !e.dl_throttled
    } else if e.sched_class == SCHED_CLASS_RT {
        !rt_throttled
    } else {
        true
    }
}

pub open spec fn spec_entry_rt_score(e: RunQueueEntry) -> i32 {
    if e.sched_class == SCHED_CLASS_DL && !e.dl_throttled {
        100i32
    } else if e.sched_class == SCHED_CLASS_RT {
        e.effective_rt
    } else {
        0i32
    }
}

pub open spec fn spec_entry_beats(cand: RunQueueEntry, cur: RunQueueEntry) -> bool {
    spec_task_beats(
        cand.sched_class,
        cand.effective_rt,
        cand.dl_abs_deadline,
        cand.vruntime,
        cur.sched_class,
        cur.effective_rt,
        cur.dl_abs_deadline,
        cur.vruntime,
    )
}

pub open spec fn spec_cpu_mask_allows(cpu_mask: u64, cpu: usize) -> bool {
    cpu < 64usize && ((cpu_mask & (1u64 << (cpu as u64))) != 0u64)
}

pub open spec fn spec_rebalance_eligible(
    e: RunQueueEntry,
    dst_cpu: usize,
    dst_rt_throttled: bool,
    min_rt_score: i32,
) -> bool {
    !e.on_cpu
        && spec_cpu_mask_allows(e.cpu_mask, dst_cpu)
        && spec_entry_eligible(e, dst_rt_throttled)
        && spec_entry_rt_score(e) > min_rt_score
}

pub open spec fn spec_no_dup_entries(entries: Seq<RunQueueEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < entries.len() ==> (#[trigger] entries[i]).task_id != (#[trigger] entries[j]).task_id
}

pub open spec fn spec_contains_task_id(entries: Seq<RunQueueEntry>, task_id: u64) -> bool {
    exists|i: int| 0 <= i < entries.len() && (#[trigger] entries[i]).task_id == task_id
}

pub open spec fn spec_all_entries_valid(entries: Seq<RunQueueEntry>, min_vruntime: u64) -> bool {
    forall|i: int| 0 <= i < entries.len() ==> (
        spec_entry_valid(#[trigger] entries[i])
            && spec_entry_vruntime_ok(min_vruntime, entries[i])
    )
}

pub open spec fn spec_pick_is_dominant(
    entries: Seq<RunQueueEntry>,
    rt_throttled: bool,
    picked: RunQueueEntry,
) -> bool {
    (forall|j: int|
        0 <= j < entries.len()
            && spec_entry_eligible(#[trigger] entries[j], rt_throttled)
            ==> !spec_entry_beats(entries[j], picked))
        && (forall|j: int|
            0 <= j < entries.len()
                && spec_entry_eligible(#[trigger] entries[j], rt_throttled)
                && entries[j].sched_class == SCHED_CLASS_DL
                ==> (picked.sched_class == SCHED_CLASS_DL
                    && picked.dl_abs_deadline <= entries[j].dl_abs_deadline))
        && (forall|j: int|
            0 <= j < entries.len()
                && spec_entry_eligible(#[trigger] entries[j], rt_throttled)
                && entries[j].sched_class == SCHED_CLASS_RT
                ==> (picked.sched_class <= SCHED_CLASS_RT
                    && (picked.sched_class == SCHED_CLASS_RT
                        ==> picked.effective_rt >= entries[j].effective_rt)))
        && (forall|j: int|
            0 <= j < entries.len()
                && spec_entry_eligible(#[trigger] entries[j], rt_throttled)
                && entries[j].sched_class == SCHED_CLASS_FAIR
                ==> (picked.sched_class <= SCHED_CLASS_FAIR
                    && (picked.sched_class == SCHED_CLASS_FAIR
                        ==> picked.vruntime <= entries[j].vruntime)))
}

pub const fn normalize_policy(policy: u32) -> (p: u32)
    ensures
        spec_valid_sched_policy(p),
        spec_policy_class(p) == spec_policy_class(policy),
        spec_valid_sched_policy(policy) ==> p == policy,
{
    let base = policy & !SCHED_RESET_ON_FORK;
    let valid_base = if base == SCHED_NORMAL
        || base == SCHED_FIFO
        || base == SCHED_RR
        || base == SCHED_BATCH
        || base == SCHED_IDLE
        || base == SCHED_DEADLINE
    {
        base
    } else {
        SCHED_NORMAL
    };
    let has_reset = (policy & SCHED_RESET_ON_FORK) != 0;
    let out = if has_reset { valid_base | SCHED_RESET_ON_FORK } else { valid_base };
    proof {
        assert(
            ((valid_base | 0x4000_0000u32) & !0x4000_0000u32) == valid_base
                && (valid_base & !0x4000_0000u32) == valid_base
                && (((policy == base || policy == (base | 0x4000_0000u32)) && base == valid_base)
                    ==> out == policy)
        ) by (bit_vector)
            requires
                valid_base <= 6u32,
                base == (policy & !0x4000_0000u32),
                has_reset == ((policy & 0x4000_0000u32) != 0u32),
                out == if has_reset { valid_base | 0x4000_0000u32 } else { valid_base };
    }
    out
}

pub const fn cpu_mask_allows(cpu_mask: u64, cpu: usize) -> (ok: bool)
    ensures
        ok == spec_cpu_mask_allows(cpu_mask, cpu),
{
    if cpu >= 64usize {
        false
    } else {
        (cpu_mask & (1u64 << (cpu as u64))) != 0
    }
}

pub const fn entry_eligible(e: &RunQueueEntry, rt_throttled: bool) -> (ok: bool)
    ensures
        ok == spec_entry_eligible(*e, rt_throttled),
{
    if e.sched_class == SCHED_CLASS_DL {
        !e.dl_throttled
    } else if e.sched_class == SCHED_CLASS_RT {
        !rt_throttled
    } else {
        true
    }
}

pub const fn entry_rt_score(e: &RunQueueEntry) -> (score: i32)
    requires
        spec_entry_valid(*e),
    ensures
        score == spec_entry_rt_score(*e),
        0i32 <= score && score <= 100i32,
{
    if e.sched_class == SCHED_CLASS_DL && !e.dl_throttled {
        100
    } else if e.sched_class == SCHED_CLASS_RT {
        e.effective_rt
    } else {
        0
    }
}

pub const fn entry_beats(cand: &RunQueueEntry, cur: &RunQueueEntry) -> (beats: bool)
    ensures
        (!(cand.sched_class == SCHED_CLASS_DL && cur.sched_class == SCHED_CLASS_DL
            && (cand.dl_throttled || cur.dl_throttled)))
            ==> (beats == spec_entry_beats(*cand, *cur)),
{
    if cand.sched_class == SCHED_CLASS_DL && cur.sched_class == SCHED_CLASS_DL {
        dl_edf_precedes(cand.dl_abs_deadline, cand.dl_throttled, cur.dl_abs_deadline, cur.dl_throttled)
    } else {
        task_beats(
            cand.sched_class,
            cand.effective_rt,
            cand.dl_abs_deadline,
            cand.vruntime,
            cur.sched_class,
            cur.effective_rt,
            cur.dl_abs_deadline,
            cur.vruntime,
        )
    }
}

pub const fn entry_is_valid(e: &RunQueueEntry) -> (ok: bool)
    ensures
        ok <==> spec_entry_valid(*e),
{
    if e.task_id == 0 || e.state != RUNNING {
        return false;
    }
    let base = e.policy & !SCHED_RESET_ON_FORK;
    if e.policy != base && e.policy != (base | SCHED_RESET_ON_FORK) {
        return false;
    }
    if base != SCHED_NORMAL
        && base != SCHED_FIFO
        && base != SCHED_RR
        && base != SCHED_BATCH
        && base != SCHED_IDLE
        && base != SCHED_DEADLINE
    {
        return false;
    }
    if e.nice < MIN_NICE || e.nice > MAX_NICE {
        return false;
    }
    if e.pi_prio < 0 || e.pi_prio > MAX_RT_USER_PRIO {
        return false;
    }
    let base_cls = policy_class(e.policy);
    if base_cls == SCHED_CLASS_RT {
        if e.rt_prio < MIN_RT_USER_PRIO || e.rt_prio > MAX_RT_USER_PRIO {
            return false;
        }
    } else if e.rt_prio != 0 {
        return false;
    }
    let eff_cls = effective_sched_class(e.policy, e.pi_prio);
    if e.sched_class != eff_cls || e.sched_class > SCHED_CLASS_IDLE {
        return false;
    }
    let eff_rt = effective_rt_prio(e.policy, e.rt_prio, e.pi_prio);
    if e.effective_rt != eff_rt {
        return false;
    }
    if e.sched_class == SCHED_CLASS_RT {
        if e.effective_rt < MIN_RT_USER_PRIO || e.effective_rt > MAX_RT_USER_PRIO {
            return false;
        }
    } else if e.effective_rt != 0 {
        return false;
    }
    if e.dl_throttled && e.dl_abs_deadline != u64::MAX {
        return false;
    }
    true
}

pub const fn make_run_queue_entry(
    raw_task_id: u64,
    policy: u32,
    rt_prio: i32,
    pi_prio: i32,
    nice: i32,
    vruntime: u64,
    dl_abs_deadline: u64,
    dl_throttled: bool,
    cpu_mask: u64,
    on_cpu: bool,
) -> (e: RunQueueEntry)
    ensures
        spec_entry_valid(e),
        raw_task_id != 0u64 ==> e.task_id == raw_task_id,
        e.vruntime == vruntime,
        e.dl_throttled == dl_throttled,
        !dl_throttled ==> e.dl_abs_deadline == dl_abs_deadline,
        e.cpu_mask == cpu_mask,
        e.on_cpu == on_cpu,
        e.sched_class == spec_effective_sched_class(policy, pi_prio),
        e.effective_rt == spec_effective_rt_prio(policy, rt_prio, pi_prio),
{
    let tid = if raw_task_id == 0 { 1 } else { raw_task_id };
    let norm_pol = normalize_policy(policy);
    let clamped_pi = if pi_prio <= 0 { 0 } else { clamp_rt_prio(pi_prio) };
    let base_cls = policy_class(norm_pol);
    let norm_rt = if base_cls == SCHED_CLASS_RT { clamp_rt_prio(rt_prio) } else { 0 };
    let eff_cls = effective_sched_class(norm_pol, clamped_pi);
    let eff_rt = effective_rt_prio(norm_pol, norm_rt, clamped_pi);
    let norm_nice = clamp_nice(nice);
    let norm_dl = if dl_throttled { u64::MAX } else { dl_abs_deadline };
    RunQueueEntry {
        task_id: tid,
        state: RUNNING,
        policy: norm_pol,
        sched_class: eff_cls,
        rt_prio: norm_rt,
        pi_prio: clamped_pi,
        effective_rt: eff_rt,
        nice: norm_nice,
        vruntime,
        dl_abs_deadline: norm_dl,
        dl_throttled,
        cpu_mask,
        on_cpu,
    }
}

pub proof fn lemma_remove_preserves_wf(
    old_s: Seq<RunQueueEntry>,
    new_s: Seq<RunQueueEntry>,
    idx: int,
    min_vr: u64,
)
    requires
        spec_no_dup_entries(old_s),
        spec_all_entries_valid(old_s, min_vr),
        0 <= idx < old_s.len(),
        new_s =~= old_s.remove(idx),
    ensures
        spec_no_dup_entries(new_s),
        spec_all_entries_valid(new_s, min_vr),
        new_s.len() + 1 == old_s.len(),
        !spec_contains_task_id(new_s, old_s[idx].task_id),
        forall|id: u64| id != old_s[idx].task_id ==> (
            spec_contains_task_id(new_s, id) <==> spec_contains_task_id(old_s, id)
        ),
{
    assert forall|i: int, j: int| 0 <= i < j < new_s.len()
        implies (#[trigger] new_s[i]).task_id != (#[trigger] new_s[j]).task_id by {
        let oi = if i < idx { i } else { i + 1 };
        let oj = if j < idx { j } else { j + 1 };
        assert(0 <= oi < oj < old_s.len());
        assert(new_s[i] == old_s[oi]);
        assert(new_s[j] == old_s[oj]);
    };
    assert forall|i: int| 0 <= i < new_s.len() implies (
        spec_entry_valid(#[trigger] new_s[i])
            && spec_entry_vruntime_ok(min_vr, new_s[i])
    ) by {
        let oi = if i < idx { i } else { i + 1 };
        assert(new_s[i] == old_s[oi]);
    };
    assert forall|i: int| 0 <= i < new_s.len()
        implies (#[trigger] new_s[i]).task_id != old_s[idx].task_id by {
        if i < idx {
            assert(0 <= i < idx < old_s.len());
            assert(new_s[i] == old_s[i]);
        } else {
            assert(0 <= idx < i + 1 < old_s.len());
            assert(new_s[i] == old_s[i + 1]);
        }
    };
    assert forall|id: u64| id != old_s[idx].task_id implies (
        spec_contains_task_id(new_s, id) <==> spec_contains_task_id(old_s, id)
    ) by {
        if spec_contains_task_id(new_s, id) {
            let i = choose|i: int| 0 <= i < new_s.len() && new_s[i].task_id == id;
            let oi = if i < idx { i } else { i + 1 };
            assert(0 <= oi < old_s.len() && old_s[oi] == new_s[i]);
        }
        if spec_contains_task_id(old_s, id) {
            let k = choose|k: int| 0 <= k < old_s.len() && old_s[k].task_id == id;
            assert(k != idx);
            let ni = if k < idx { k } else { k - 1 };
            assert(0 <= ni < new_s.len() && new_s[ni] == old_s[k]);
        }
    };
}

#[derive(Clone)]
pub struct RunQueue {
    pub entries: Vec<RunQueueEntry>,
    pub min_vruntime: u64,
}

impl RunQueue {
    pub open spec fn spec_wf(&self) -> bool {
        spec_no_dup_entries(self.entries@)
            && spec_all_entries_valid(self.entries@, self.min_vruntime)
    }

    pub const fn new() -> (rq: Self)
        ensures
            rq.spec_wf(),
            rq.entries@.len() == 0,
            rq.min_vruntime == 0u64,
    {
        RunQueue {
            entries: Vec::new(),
            min_vruntime: 0,
        }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n as int == self.entries@.len(),
    {
        self.entries.len()
    }

    pub fn is_empty(&self) -> (empty: bool)
        ensures
            empty <==> (self.entries@.len() == 0),
    {
        self.entries.len() == 0
    }

    pub const fn min_vruntime(&self) -> (vr: u64)
        ensures
            vr == self.min_vruntime,
    {
        self.min_vruntime
    }

    pub fn contains_task_id(&self, task_id: u64) -> (found: bool)
        ensures
            found <==> spec_contains_task_id(self.entries@, task_id),
    {
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.entries@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.entries@[k]).task_id != task_id,
            decreases n - i,
        {
            if self.entries[i].task_id == task_id {
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn max_rt_score(&self) -> (score: i32)
        requires
            self.spec_wf(),
        ensures
            0i32 <= score && score <= 100i32,
            forall|k: int| 0 <= k < self.entries@.len()
                ==> spec_entry_rt_score(#[trigger] self.entries@[k]) <= score,
    {
        let n = self.entries.len();
        let mut best: i32 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                0 <= i <= n,
                n == self.entries@.len(),
                0i32 <= best && best <= 100i32,
                forall|k: int| 0 <= k < i
                    ==> spec_entry_rt_score(#[trigger] self.entries@[k]) <= best,
            decreases n - i,
        {
            let sc = entry_rt_score(&self.entries[i]);
            if sc > best {
                best = sc;
            }
            i += 1;
        }
        best
    }

    pub fn advance_min_vruntime(&mut self) -> (vr: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).entries@ == old(self).entries@,
            final(self).min_vruntime >= old(self).min_vruntime,
            vr == final(self).min_vruntime,
    {
        let n = self.entries.len();
        let mut found = false;
        let mut min_fair: u64 = 0;
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                self.entries@ == old(self).entries@,
                self.min_vruntime == old(self).min_vruntime,
                0 <= i <= n,
                n == self.entries@.len(),
                found ==> (forall|k: int|
                    0 <= k < i && (#[trigger] self.entries@[k]).sched_class == SCHED_CLASS_FAIR
                        ==> min_fair <= self.entries@[k].vruntime),
                !found ==> (forall|k: int|
                    0 <= k < i ==> (#[trigger] self.entries@[k]).sched_class != SCHED_CLASS_FAIR),
            decreases n - i,
        {
            if self.entries[i].sched_class == SCHED_CLASS_FAIR {
                let cvr = self.entries[i].vruntime;
                if !found || cvr < min_fair {
                    min_fair = cvr;
                    found = true;
                }
            }
            i += 1;
        }
        if found && min_fair > self.min_vruntime {
            self.min_vruntime = min_fair;
        }
        self.min_vruntime
    }

    pub fn enqueue(&mut self, mut entry: RunQueueEntry) -> (inserted: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).min_vruntime == old(self).min_vruntime,
            (!spec_entry_valid(entry) || spec_contains_task_id(old(self).entries@, entry.task_id)) ==> (
                !inserted && final(self).entries@ == old(self).entries@
            ),
            (spec_entry_valid(entry) && !spec_contains_task_id(old(self).entries@, entry.task_id)) ==> (
                inserted
                    && final(self).entries@.len() == old(self).entries@.len() + 1
                    && spec_contains_task_id(final(self).entries@, entry.task_id)
                    && final(self).entries@[old(self).entries@.len() as int].task_id == entry.task_id
                    && (forall|k: int| 0 <= k < old(self).entries@.len()
                        ==> final(self).entries@[k] == old(self).entries@[k])
                    && (forall|id: u64| id != entry.task_id ==> (
                        spec_contains_task_id(final(self).entries@, id)
                            <==> spec_contains_task_id(old(self).entries@, id)
                    ))
            ),
    {
        if !entry_is_valid(&entry) || self.contains_task_id(entry.task_id) {
            return false;
        }
        let floor = delta_ns(self.min_vruntime, FAIR_WAKE_LAG_NS);
        if entry.sched_class == SCHED_CLASS_FAIR && entry.vruntime < floor {
            entry.vruntime = floor;
        }
        let ghost old_s = self.entries@;
        self.entries.push(entry);
        proof {
            assert(spec_entry_valid(entry));
            assert(spec_entry_vruntime_ok(self.min_vruntime, entry));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len()
                implies (#[trigger] self.entries@[i]).task_id != (#[trigger] self.entries@[j]).task_id by {
                if j < old_s.len() {
                    assert(self.entries@[i] == old_s[i]);
                    assert(self.entries@[j] == old_s[j]);
                } else {
                    assert(j == old_s.len());
                    assert(self.entries@[i] == old_s[i]);
                    assert(self.entries@[j].task_id == entry.task_id);
                }
            };
            assert(spec_contains_task_id(self.entries@, entry.task_id)) by {
                assert(0 <= old_s.len() < self.entries@.len());
                assert(self.entries@[old_s.len() as int].task_id == entry.task_id);
            };
            assert forall|id: u64| id != entry.task_id implies (
                spec_contains_task_id(self.entries@, id) <==> spec_contains_task_id(old_s, id)
            ) by {
                if spec_contains_task_id(self.entries@, id) {
                    let i = choose|i: int| 0 <= i < self.entries@.len() && self.entries@[i].task_id == id;
                    assert(i < old_s.len() && old_s[i] == self.entries@[i]);
                }
                if spec_contains_task_id(old_s, id) {
                    let k = choose|k: int| 0 <= k < old_s.len() && old_s[k].task_id == id;
                    assert(self.entries@[k] == old_s[k]);
                }
            };
        }
        true
    }

    pub fn enqueue_front(&mut self, mut entry: RunQueueEntry) -> (inserted: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).min_vruntime == old(self).min_vruntime,
            (!spec_entry_valid(entry) || spec_contains_task_id(old(self).entries@, entry.task_id)) ==> (
                !inserted && final(self).entries@ == old(self).entries@
            ),
            (spec_entry_valid(entry) && !spec_contains_task_id(old(self).entries@, entry.task_id)) ==> (
                inserted
                    && final(self).entries@.len() == old(self).entries@.len() + 1
                    && spec_contains_task_id(final(self).entries@, entry.task_id)
                    && final(self).entries@[0].task_id == entry.task_id
                    && (forall|k: int| 0 <= k < old(self).entries@.len()
                        ==> final(self).entries@[k + 1] == old(self).entries@[k])
                    && (forall|id: u64| id != entry.task_id ==> (
                        spec_contains_task_id(final(self).entries@, id)
                            <==> spec_contains_task_id(old(self).entries@, id)
                    ))
            ),
    {
        if !entry_is_valid(&entry) || self.contains_task_id(entry.task_id) {
            return false;
        }
        let floor = delta_ns(self.min_vruntime, FAIR_WAKE_LAG_NS);
        if entry.sched_class == SCHED_CLASS_FAIR && entry.vruntime < floor {
            entry.vruntime = floor;
        }
        let ghost old_s = self.entries@;
        self.entries.insert(0, entry);
        proof {
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len()
                implies (#[trigger] self.entries@[i]).task_id != (#[trigger] self.entries@[j]).task_id by {
                if i == 0 {
                    assert(self.entries@[0].task_id == entry.task_id);
                    assert(self.entries@[j] == old_s[j - 1]);
                } else {
                    assert(self.entries@[i] == old_s[i - 1]);
                    assert(self.entries@[j] == old_s[j - 1]);
                }
            };
            assert forall|i: int| 0 <= i < self.entries@.len() implies (
                spec_entry_valid(#[trigger] self.entries@[i])
                    && spec_entry_vruntime_ok(self.min_vruntime, self.entries@[i])
            ) by {
                if i > 0 {
                    assert(self.entries@[i] == old_s[i - 1]);
                }
            };
            assert(spec_contains_task_id(self.entries@, entry.task_id)) by {
                assert(0 < self.entries@.len() && self.entries@[0].task_id == entry.task_id);
            };
            assert forall|id: u64| id != entry.task_id implies (
                spec_contains_task_id(self.entries@, id) <==> spec_contains_task_id(old_s, id)
            ) by {
                if spec_contains_task_id(self.entries@, id) {
                    let i = choose|i: int| 0 <= i < self.entries@.len() && self.entries@[i].task_id == id;
                    assert(i >= 1 && old_s[i - 1] == self.entries@[i]);
                }
                if spec_contains_task_id(old_s, id) {
                    let k = choose|k: int| 0 <= k < old_s.len() && old_s[k].task_id == id;
                    assert(self.entries@[k + 1] == old_s[k]);
                }
            };
        }
        true
    }

    pub fn pick_next(&mut self, rt_throttled: bool) -> (picked: Option<RunQueueEntry>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).min_vruntime == old(self).min_vruntime,
            picked.is_none() <==> (
                forall|j: int| 0 <= j < old(self).entries@.len()
                    ==> !spec_entry_eligible(#[trigger] old(self).entries@[j], rt_throttled)
            ),
            picked.is_some() ==> ({
                let e = picked.unwrap();
                spec_entry_valid(e)
                    && spec_entry_vruntime_ok(final(self).min_vruntime, e)
                    && spec_entry_eligible(e, rt_throttled)
                    && !spec_contains_task_id(final(self).entries@, e.task_id)
                    && spec_contains_task_id(old(self).entries@, e.task_id)
                    && final(self).entries@.len() + 1 == old(self).entries@.len()
                    && spec_pick_is_dominant(old(self).entries@, rt_throttled, e)
                    && (forall|id: u64| id != e.task_id ==> (
                        spec_contains_task_id(final(self).entries@, id)
                            <==> spec_contains_task_id(old(self).entries@, id)
                    ))
            }),
    {
        let n = self.entries.len();
        let mut best_idx: usize = 0;
        let mut has_best = false;
        let mut best_entry = RunQueueEntry {
            task_id: 1,
            state: RUNNING,
            policy: SCHED_NORMAL,
            sched_class: SCHED_CLASS_FAIR,
            rt_prio: 0,
            pi_prio: 0,
            effective_rt: 0,
            nice: 0,
            vruntime: 0,
            dl_abs_deadline: u64::MAX,
            dl_throttled: false,
            cpu_mask: 0,
            on_cpu: false,
        };
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                self.entries@ == old(self).entries@,
                self.min_vruntime == old(self).min_vruntime,
                0 <= i <= n,
                n == self.entries@.len(),
                !has_best ==> (
                    forall|j: int| 0 <= j < i
                        ==> !spec_entry_eligible(#[trigger] self.entries@[j], rt_throttled)
                ),
                has_best ==> (
                    best_idx < i
                        && best_entry == self.entries@[best_idx as int]
                        && spec_entry_valid(best_entry)
                        && spec_entry_eligible(best_entry, rt_throttled)
                        && (forall|j: int|
                            0 <= j < i && spec_entry_eligible(#[trigger] self.entries@[j], rt_throttled)
                                ==> !spec_entry_beats(self.entries@[j], best_entry))
                ),
            decreases n - i,
        {
            let cur = &self.entries[i];
            if entry_eligible(cur, rt_throttled) {
                if !has_best {
                    has_best = true;
                    best_idx = i;
                    best_entry = *cur;
                } else {
                    let beats = entry_beats(cur, &best_entry);
                    if beats {
                        proof {
                            assert forall|j: int|
                                0 <= j < i && spec_entry_eligible(#[trigger] self.entries@[j], rt_throttled)
                                    implies !spec_entry_beats(self.entries@[j], *cur) by {
                                lemma_task_beats_order(
                                    self.entries@[j].sched_class,
                                    self.entries@[j].effective_rt,
                                    self.entries@[j].dl_abs_deadline,
                                    self.entries@[j].vruntime,
                                    best_entry.sched_class,
                                    best_entry.effective_rt,
                                    best_entry.dl_abs_deadline,
                                    best_entry.vruntime,
                                    cur.sched_class,
                                    cur.effective_rt,
                                    cur.dl_abs_deadline,
                                    cur.vruntime,
                                );
                            };
                        }
                        best_idx = i;
                        best_entry = *cur;
                    }
                }
            }
            i += 1;
        }
        if !has_best {
            return None;
        }
        let ghost old_s = self.entries@;
        let chosen = self.entries.remove(best_idx);
        proof {
            lemma_remove_preserves_wf(old_s, self.entries@, best_idx as int, self.min_vruntime);
            assert(chosen == old_s[best_idx as int]);
            assert(spec_contains_task_id(old_s, chosen.task_id));
            assert forall|j: int|
                0 <= j < old_s.len() && spec_entry_eligible(#[trigger] old_s[j], rt_throttled)
                    && old_s[j].sched_class == SCHED_CLASS_DL
                implies (chosen.sched_class == SCHED_CLASS_DL
                    && chosen.dl_abs_deadline <= old_s[j].dl_abs_deadline) by {
                assert(!spec_entry_beats(old_s[j], chosen));
            };
            assert forall|j: int|
                0 <= j < old_s.len() && spec_entry_eligible(#[trigger] old_s[j], rt_throttled)
                    && old_s[j].sched_class == SCHED_CLASS_RT
                implies (chosen.sched_class <= SCHED_CLASS_RT
                    && (chosen.sched_class == SCHED_CLASS_RT
                        ==> chosen.effective_rt >= old_s[j].effective_rt)) by {
                assert(!spec_entry_beats(old_s[j], chosen));
            };
            assert forall|j: int|
                0 <= j < old_s.len() && spec_entry_eligible(#[trigger] old_s[j], rt_throttled)
                    && old_s[j].sched_class == SCHED_CLASS_FAIR
                implies (chosen.sched_class <= SCHED_CLASS_FAIR
                    && (chosen.sched_class == SCHED_CLASS_FAIR
                        ==> chosen.vruntime <= old_s[j].vruntime)) by {
                assert(!spec_entry_beats(old_s[j], chosen));
            };
        }
        Some(chosen)
    }

    pub fn first_disallowed(&self, cpu: usize, skip_task_id: u64) -> (tid: Option<u64>)
        requires
            self.spec_wf(),
        ensures
            tid.is_some() ==> spec_contains_task_id(self.entries@, tid.unwrap()),
            tid.is_some() ==> (tid.unwrap() != skip_task_id && tid.unwrap() != 0u64),
    {
        if cpu >= 64usize {
            return None;
        }
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                0 <= i <= n,
                n == self.entries@.len(),
            decreases n - i,
        {
            let e = &self.entries[i];
            if e.task_id != skip_task_id && !cpu_mask_allows(e.cpu_mask, cpu) {
                proof {
                    assert(0 <= (i as int) < self.entries@.len());
                }
                return Some(e.task_id);
            }
            i += 1;
        }
        None
    }

    pub fn dequeue(&mut self, task_id: u64) -> (removed: Option<RunQueueEntry>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).min_vruntime == old(self).min_vruntime,
            removed.is_some() <==> spec_contains_task_id(old(self).entries@, task_id),
            removed.is_none() ==> final(self).entries@ == old(self).entries@,
            removed.is_some() ==> ({
                let e = removed.unwrap();
                e.task_id == task_id
                    && spec_entry_valid(e)
                    && !spec_contains_task_id(final(self).entries@, task_id)
                    && final(self).entries@.len() + 1 == old(self).entries@.len()
                    && (forall|id: u64| id != task_id ==> (
                        spec_contains_task_id(final(self).entries@, id)
                            <==> spec_contains_task_id(old(self).entries@, id)
                    ))
            }),
    {
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                self.entries@ == old(self).entries@,
                self.min_vruntime == old(self).min_vruntime,
                0 <= i <= n,
                n == self.entries@.len(),
                forall|k: int| 0 <= k < i ==> (#[trigger] self.entries@[k]).task_id != task_id,
            decreases n - i,
        {
            if self.entries[i].task_id == task_id {
                let ghost old_s = self.entries@;
                let e = self.entries.remove(i);
                proof {
                    lemma_remove_preserves_wf(old_s, self.entries@, i as int, self.min_vruntime);
                }
                return Some(e);
            }
            i += 1;
        }
        None
    }

    pub fn rebalance(
        &mut self,
        dst_cpu: usize,
        dst_rt_throttled: bool,
        min_rt_score: i32,
    ) -> (moved: Option<RunQueueEntry>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).min_vruntime == old(self).min_vruntime,
            moved.is_none() <==> (
                forall|j: int| 0 <= j < old(self).entries@.len()
                    ==> !spec_rebalance_eligible(#[trigger] old(self).entries@[j], dst_cpu, dst_rt_throttled, min_rt_score)
            ),
            moved.is_some() ==> ({
                let e = moved.unwrap();
                spec_entry_valid(e)
                    && spec_entry_vruntime_ok(final(self).min_vruntime, e)
                    && spec_rebalance_eligible(e, dst_cpu, dst_rt_throttled, min_rt_score)
                    && !spec_contains_task_id(final(self).entries@, e.task_id)
                    && spec_contains_task_id(old(self).entries@, e.task_id)
                    && final(self).entries@.len() + 1 == old(self).entries@.len()
                    && (forall|j: int|
                        0 <= j < old(self).entries@.len()
                            && spec_rebalance_eligible(#[trigger] old(self).entries@[j], dst_cpu, dst_rt_throttled, min_rt_score)
                            ==> !spec_entry_beats(old(self).entries@[j], e))
                    && (forall|id: u64| id != e.task_id ==> (
                        spec_contains_task_id(final(self).entries@, id)
                            <==> spec_contains_task_id(old(self).entries@, id)
                    ))
            }),
    {
        if dst_cpu >= 64usize {
            return None;
        }
        let n = self.entries.len();
        let mut best_idx: usize = 0;
        let mut has_best = false;
        let mut best_entry = RunQueueEntry {
            task_id: 1,
            state: RUNNING,
            policy: SCHED_NORMAL,
            sched_class: SCHED_CLASS_FAIR,
            rt_prio: 0,
            pi_prio: 0,
            effective_rt: 0,
            nice: 0,
            vruntime: 0,
            dl_abs_deadline: u64::MAX,
            dl_throttled: false,
            cpu_mask: 0,
            on_cpu: false,
        };
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                self.entries@ == old(self).entries@,
                self.min_vruntime == old(self).min_vruntime,
                0 <= i <= n,
                n == self.entries@.len(),
                dst_cpu < 64usize,
                !has_best ==> (
                    forall|j: int| 0 <= j < i
                        ==> !spec_rebalance_eligible(#[trigger] self.entries@[j], dst_cpu, dst_rt_throttled, min_rt_score)
                ),
                has_best ==> (
                    best_idx < i
                        && best_entry == self.entries@[best_idx as int]
                        && spec_entry_valid(best_entry)
                        && spec_rebalance_eligible(best_entry, dst_cpu, dst_rt_throttled, min_rt_score)
                        && (forall|j: int|
                            0 <= j < i && spec_rebalance_eligible(#[trigger] self.entries@[j], dst_cpu, dst_rt_throttled, min_rt_score)
                                ==> !spec_entry_beats(self.entries@[j], best_entry))
                ),
            decreases n - i,
        {
            let cur = &self.entries[i];
            let elig = !cur.on_cpu
                && cpu_mask_allows(cur.cpu_mask, dst_cpu)
                && entry_eligible(cur, dst_rt_throttled)
                && entry_rt_score(cur) > min_rt_score;
            if elig {
                if !has_best {
                    has_best = true;
                    best_idx = i;
                    best_entry = *cur;
                } else {
                    let beats = entry_beats(cur, &best_entry);
                    if beats {
                        proof {
                            assert forall|j: int|
                                0 <= j < i && spec_rebalance_eligible(#[trigger] self.entries@[j], dst_cpu, dst_rt_throttled, min_rt_score)
                                    implies !spec_entry_beats(self.entries@[j], *cur) by {
                                lemma_task_beats_order(
                                    self.entries@[j].sched_class,
                                    self.entries@[j].effective_rt,
                                    self.entries@[j].dl_abs_deadline,
                                    self.entries@[j].vruntime,
                                    best_entry.sched_class,
                                    best_entry.effective_rt,
                                    best_entry.dl_abs_deadline,
                                    best_entry.vruntime,
                                    cur.sched_class,
                                    cur.effective_rt,
                                    cur.dl_abs_deadline,
                                    cur.vruntime,
                                );
                            };
                        }
                        best_idx = i;
                        best_entry = *cur;
                    }
                }
            }
            i += 1;
        }
        if !has_best {
            return None;
        }
        let ghost old_s = self.entries@;
        let chosen = self.entries.remove(best_idx);
        proof {
            lemma_remove_preserves_wf(old_s, self.entries@, best_idx as int, self.min_vruntime);
            assert(chosen == old_s[best_idx as int]);
            assert(spec_contains_task_id(old_s, chosen.task_id));
        }
        Some(chosen)
    }

    pub fn refresh_entry(&mut self, entry: RunQueueEntry) -> (updated: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).min_vruntime == old(self).min_vruntime,
            final(self).entries@.len() == old(self).entries@.len(),
            forall|id: u64| spec_contains_task_id(final(self).entries@, id)
                <==> spec_contains_task_id(old(self).entries@, id),
    {
        if !entry_is_valid(&entry) {
            return false;
        }
        let floor = delta_ns(self.min_vruntime, FAIR_WAKE_LAG_NS);
        let vr = if entry.sched_class == SCHED_CLASS_FAIR && entry.vruntime < floor {
            floor
        } else {
            entry.vruntime
        };
        let norm = RunQueueEntry {
            task_id: entry.task_id,
            state: entry.state,
            policy: entry.policy,
            sched_class: entry.sched_class,
            rt_prio: entry.rt_prio,
            pi_prio: entry.pi_prio,
            effective_rt: entry.effective_rt,
            nice: entry.nice,
            vruntime: vr,
            dl_abs_deadline: entry.dl_abs_deadline,
            dl_throttled: entry.dl_throttled,
            cpu_mask: entry.cpu_mask,
            on_cpu: entry.on_cpu,
        };
        proof {
            assert(spec_entry_valid(norm));
            assert(spec_entry_vruntime_ok(self.min_vruntime, norm));
        }
        let n = self.entries.len();
        let mut i: usize = 0;
        while i < n
            invariant
                self.spec_wf(),
                self.entries@ == old(self).entries@,
                self.min_vruntime == old(self).min_vruntime,
                spec_entry_valid(norm),
                spec_entry_vruntime_ok(self.min_vruntime, norm),
                0 <= i <= n,
                n == self.entries@.len(),
            decreases n - i,
        {
            if self.entries[i].task_id == norm.task_id {
                let cur = self.entries[i];
                if cur.state == norm.state
                    && cur.policy == norm.policy
                    && cur.sched_class == norm.sched_class
                    && cur.rt_prio == norm.rt_prio
                    && cur.pi_prio == norm.pi_prio
                    && cur.effective_rt == norm.effective_rt
                    && cur.nice == norm.nice
                    && cur.vruntime == norm.vruntime
                    && cur.dl_abs_deadline == norm.dl_abs_deadline
                    && cur.dl_throttled == norm.dl_throttled
                    && cur.cpu_mask == norm.cpu_mask
                    && cur.on_cpu == norm.on_cpu
                {
                    return false;
                }
                let ghost old_s = self.entries@;
                self.entries.remove(i);
                let ghost mid_s = self.entries@;
                self.entries.insert(i, norm);
                proof {
                    assert(mid_s.len() + 1 == old_s.len());
                    assert(self.entries@.len() == old_s.len());
                    assert forall|k: int| 0 <= k < self.entries@.len()
                        implies (#[trigger] self.entries@[k]).task_id == old_s[k].task_id by {
                        if k == i as int {
                            assert(self.entries@[k] == norm);
                        } else if k < i as int {
                            assert(mid_s[k] == old_s[k]);
                            assert(self.entries@[k] == mid_s[k]);
                        } else {
                            assert(mid_s[k - 1] == old_s[k]);
                            assert(self.entries@[k] == mid_s[k - 1]);
                        }
                    };
                    assert forall|k: int| 0 <= k < self.entries@.len() implies (
                        spec_entry_valid(#[trigger] self.entries@[k])
                            && spec_entry_vruntime_ok(self.min_vruntime, self.entries@[k])
                    ) by {
                        if k == i as int {
                            assert(self.entries@[k] == norm);
                        } else if k < i as int {
                            assert(mid_s[k] == old_s[k]);
                            assert(self.entries@[k] == mid_s[k]);
                        } else {
                            assert(mid_s[k - 1] == old_s[k]);
                            assert(self.entries@[k] == mid_s[k - 1]);
                        }
                    };
                    assert forall|id: u64| spec_contains_task_id(self.entries@, id)
                        <==> spec_contains_task_id(old_s, id) by {
                        if spec_contains_task_id(self.entries@, id) {
                            let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].task_id == id;
                            assert(old_s[k].task_id == id);
                        }
                        if spec_contains_task_id(old_s, id) {
                            let k = choose|k: int| 0 <= k < old_s.len() && old_s[k].task_id == id;
                            assert(self.entries@[k].task_id == id);
                        }
                    };
                }
                return true;
            }
            i += 1;
        }
        false
    }

    pub fn clear(&mut self)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).entries@.len() == 0,
            final(self).min_vruntime == old(self).min_vruntime,
    {
        self.entries = Vec::new();
    }
}

pub proof fn theorem_runqueue_no_duplicates_and_runnable_consistency(
    rq: &RunQueue,
    i: int,
    j: int,
    k: int,
)
    requires
        rq.spec_wf(),
        0 <= i < j < rq.entries@.len(),
        0 <= k < rq.entries@.len(),
    ensures
        rq.entries@[i].task_id != rq.entries@[j].task_id,
        rq.entries@[k].task_id != 0u64,
        rq.entries@[k].state == RUNNING,
        spec_valid_sched_policy(rq.entries@[k].policy),
        rq.entries@[k].sched_class <= SCHED_CLASS_IDLE,
        rq.entries@[k].sched_class == spec_effective_sched_class(rq.entries@[k].policy, rq.entries@[k].pi_prio),
        spec_valid_nice(rq.entries@[k].nice),
        0i32 <= rq.entries@[k].pi_prio && rq.entries@[k].pi_prio <= MAX_RT_USER_PRIO,
        rq.entries@[k].sched_class == SCHED_CLASS_RT
            ==> (MIN_RT_USER_PRIO <= rq.entries@[k].effective_rt && rq.entries@[k].effective_rt <= MAX_RT_USER_PRIO),
        rq.entries@[k].sched_class == SCHED_CLASS_FAIR
            ==> rq.entries@[k].vruntime as int >= (rq.min_vruntime as int) - (FAIR_WAKE_LAG_NS as int),
{
}

pub proof fn theorem_runqueue_pick_next_class_dominance(
    pre: &RunQueue,
    post: &RunQueue,
    rt_throttled: bool,
    picked: RunQueueEntry,
    dl_idx: int,
    rt_idx: int,
    fair_idx: int,
)
    requires
        pre.spec_wf(),
        post.spec_wf(),
        spec_entry_valid(picked),
        spec_entry_eligible(picked, rt_throttled),
        spec_pick_is_dominant(pre.entries@, rt_throttled, picked),
        !spec_contains_task_id(post.entries@, picked.task_id),
        0 <= dl_idx < pre.entries@.len(),
        0 <= rt_idx < pre.entries@.len(),
        0 <= fair_idx < pre.entries@.len(),
    ensures
        (spec_entry_eligible(pre.entries@[dl_idx], rt_throttled)
            && pre.entries@[dl_idx].sched_class == SCHED_CLASS_DL) ==> (
            picked.sched_class == SCHED_CLASS_DL
                && !picked.dl_throttled
                && picked.dl_abs_deadline <= pre.entries@[dl_idx].dl_abs_deadline
        ),
        (spec_entry_eligible(pre.entries@[rt_idx], rt_throttled)
            && pre.entries@[rt_idx].sched_class == SCHED_CLASS_RT) ==> (
            picked.sched_class <= SCHED_CLASS_RT
                && (picked.sched_class == SCHED_CLASS_RT
                    ==> picked.effective_rt >= pre.entries@[rt_idx].effective_rt)
        ),
        (pre.entries@[fair_idx].sched_class == SCHED_CLASS_FAIR) ==> (
            picked.sched_class <= SCHED_CLASS_FAIR
                && (picked.sched_class == SCHED_CLASS_FAIR
                    ==> picked.vruntime <= pre.entries@[fair_idx].vruntime)
        ),
{
}

pub proof fn theorem_runqueue_rebalance_preserves_invariants(
    src_pre: &RunQueue,
    src_post: &RunQueue,
    dst_pre: &RunQueue,
    dst_post: &RunQueue,
    dst_cpu: usize,
    dst_rt_throttled: bool,
    min_rt_score: i32,
    moved: RunQueueEntry,
)
    requires
        src_pre.spec_wf(),
        src_post.spec_wf(),
        dst_pre.spec_wf(),
        dst_post.spec_wf(),
        spec_entry_valid(moved),
        spec_rebalance_eligible(moved, dst_cpu, dst_rt_throttled, min_rt_score),
        forall|j: int|
            0 <= j < src_pre.entries@.len()
                && spec_rebalance_eligible(#[trigger] src_pre.entries@[j], dst_cpu, dst_rt_throttled, min_rt_score)
                ==> !spec_entry_beats(src_pre.entries@[j], moved),
        !spec_contains_task_id(src_post.entries@, moved.task_id),
        !spec_contains_task_id(dst_pre.entries@, moved.task_id),
        spec_contains_task_id(dst_post.entries@, moved.task_id),
        dst_post.entries@.len() == dst_pre.entries@.len() + 1,
        src_post.entries@.len() + 1 == src_pre.entries@.len(),
    ensures
        !moved.on_cpu,
        spec_cpu_mask_allows(moved.cpu_mask, dst_cpu),
        spec_no_dup_entries(src_post.entries@),
        spec_no_dup_entries(dst_post.entries@),
        spec_all_entries_valid(src_post.entries@, src_post.min_vruntime),
        spec_all_entries_valid(dst_post.entries@, dst_post.min_vruntime),
{
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DlRuntime {
    pub runtime_ns: u64,
    pub deadline_ns: u64,
    pub period_ns: u64,
    pub rem_runtime_ns: u64,
    pub abs_deadline_ns: u64,
    pub throttled: bool,
}

impl DlRuntime {
    pub open spec fn wf(&self) -> bool {
        self.runtime_ns > 0u64
            && self.runtime_ns <= self.deadline_ns
            && (self.period_ns == 0u64 || self.deadline_ns <= self.period_ns)
            && self.rem_runtime_ns <= self.runtime_ns
    }
}

pub open spec fn spec_dl_params_valid(runtime_ns: u64, deadline_ns: u64, period_ns: u64) -> bool {
    runtime_ns > 0u64 && runtime_ns <= deadline_ns && (period_ns == 0u64 || deadline_ns <= period_ns)
}

pub const fn dl_params_valid(runtime_ns: u64, deadline_ns: u64, period_ns: u64) -> (ok: bool)
    ensures
        ok == spec_dl_params_valid(runtime_ns, deadline_ns, period_ns),
{
    runtime_ns > 0 && runtime_ns <= deadline_ns && (period_ns == 0 || deadline_ns <= period_ns)
}

pub const fn dl_init_state(runtime_ns: u64, deadline_ns: u64, period_ns: u64, now_ns: u64) -> (st: DlRuntime)
    requires
        spec_dl_params_valid(runtime_ns, deadline_ns, period_ns),
    ensures
        st.wf(),
        !st.throttled,
        st.rem_runtime_ns == runtime_ns,
{
    let eff_period = if period_ns == 0 { deadline_ns } else { period_ns };
    DlRuntime {
        runtime_ns,
        deadline_ns,
        period_ns: eff_period,
        rem_runtime_ns: runtime_ns,
        abs_deadline_ns: now_ns.saturating_add(deadline_ns),
        throttled: false,
    }
}

pub const fn dl_replenish_if_due(st: DlRuntime, now_ns: u64) -> (next: DlRuntime)
    requires
        st.wf(),
    ensures
        next.wf(),
        now_ns >= st.abs_deadline_ns ==> (!next.throttled && next.rem_runtime_ns == st.runtime_ns),
{
    if now_ns >= st.abs_deadline_ns {
        let step_p = if st.period_ns == 0 { st.deadline_ns } else { st.period_ns };
        let next_dl = if step_p > 0 {
            let missed = (now_ns - st.abs_deadline_ns) / step_p;
            st.abs_deadline_ns.saturating_add(missed.saturating_add(1).saturating_mul(step_p))
        } else {
            now_ns.saturating_add(st.deadline_ns)
        };
        DlRuntime {
            runtime_ns: st.runtime_ns,
            deadline_ns: st.deadline_ns,
            period_ns: st.period_ns,
            rem_runtime_ns: st.runtime_ns,
            abs_deadline_ns: next_dl,
            throttled: false,
        }
    } else {
        st
    }
}

pub const fn dl_consume_runtime(st: DlRuntime, delta_ns: u64, now_ns: u64) -> (next: DlRuntime)
    requires
        st.wf(),
    ensures
        next.wf(),
{
    let cur = dl_replenish_if_due(st, now_ns);
    if delta_ns >= cur.rem_runtime_ns {
        DlRuntime {
            runtime_ns: cur.runtime_ns,
            deadline_ns: cur.deadline_ns,
            period_ns: cur.period_ns,
            rem_runtime_ns: 0,
            abs_deadline_ns: cur.abs_deadline_ns,
            throttled: true,
        }
    } else {
        DlRuntime {
            runtime_ns: cur.runtime_ns,
            deadline_ns: cur.deadline_ns,
            period_ns: cur.period_ns,
            rem_runtime_ns: cur.rem_runtime_ns - delta_ns,
            abs_deadline_ns: cur.abs_deadline_ns,
            throttled: cur.throttled,
        }
    }
}

pub const fn dl_edf_precedes(a_dl: u64, a_throttled: bool, b_dl: u64, b_throttled: bool) -> (yes: bool)
    ensures
        a_throttled ==> !yes,
        (!a_throttled && b_throttled) ==> yes,
        (!a_throttled && !b_throttled) ==> (yes <==> a_dl < b_dl),
{
    if a_throttled {
        false
    } else if b_throttled {
        true
    } else {
        a_dl < b_dl
    }
}

// ---- Autogroup & RT Bandwidth validation/math ----

pub const fn validate_autogroup_enabled(val: i32) -> (res: Result<u32, i32>)
    ensures
        (val == 0i32 || val == 1i32) ==> (res.is_ok() && res.unwrap() == val as u32),
        (val != 0i32 && val != 1i32) ==> (res.is_err() && res.unwrap_err() == EINVAL),
{
    if val == 0 || val == 1 {
        Ok(val as u32)
    } else {
        Err(EINVAL)
    }
}

pub const fn validate_autogroup_nice(nice: i32) -> (res: Result<i32, i32>)
    ensures
        spec_valid_nice(nice) ==> (res.is_ok() && res.unwrap() == nice),
        !spec_valid_nice(nice) ==> (res.is_err() && res.unwrap_err() == EINVAL),
{
    if nice < MIN_NICE || nice > MAX_NICE {
        Err(EINVAL)
    } else {
        Ok(nice)
    }
}

pub const fn autogroup_weighted_delta(
    delta_exec: u64,
    task_nice: i32,
    ag_nice: i32,
    ag_enabled: bool,
    ag_tasks: u32,
) -> (dv: u64)
    ensures
        delta_exec == 0u64 ==> dv == 0u64,
{
    let w_task = nice_to_weight(task_nice);
    let base_dv = calc_delta_fair(delta_exec, w_task);
    if !ag_enabled || ag_tasks <= 1 {
        return base_dv;
    }
    let w_ag = nice_to_weight(ag_nice);
    proof {
        assert((base_dv as int) <= (u64::MAX as int));
        assert((NICE_0_LOAD as int) == 1024);
        assert((ag_tasks as int) <= (u32::MAX as int));
        assert(((base_dv as int) * (NICE_0_LOAD as int)) * (ag_tasks as int) <= (u128::MAX as int)) by (nonlinear_arith)
            requires
                0 <= (base_dv as int) <= (u64::MAX as int),
                (NICE_0_LOAD as int) == 1024,
                0 <= (ag_tasks as int) <= (u32::MAX as int);
    }
    let num: u128 = ((base_dv as u128) * (NICE_0_LOAD as u128)) * (ag_tasks as u128);
    let den: u128 = w_ag as u128;
    let q: u128 = num / den;
    if q > (u64::MAX as u128) {
        u64::MAX
    } else if delta_exec > 0 && q == 0 {
        1
    } else {
        q as u64
    }
}

/// Scale an EEVDF vruntime delta by `100 / cg_weight` (identity when `cg_weight == 100`).
pub const fn cgroup_weighted_delta(dv: u64, cg_weight: u32) -> (out: u64)
    ensures
        dv == 0u64 ==> out == 0u64,
{
    if dv == 0 || cg_weight == 100 || cg_weight == 0 {
        return dv;
    }
    let w: u128 = if cg_weight > 10000 { 10000u128 } else { cg_weight as u128 };
    let num: u128 = (dv as u128) * 100u128;
    let q: u128 = num / w;
    if q > (u64::MAX as u128) {
        u64::MAX
    } else if q == 0 {
        1
    } else {
        q as u64
    }
}

pub const fn validate_sched_rt_period(period_us: i32, cur_runtime_us: i32) -> (res: Result<i32, i32>)
    ensures
        res.is_ok() <==> (period_us > 0i32 && (cur_runtime_us < 0i32 || cur_runtime_us <= period_us)),
        res.is_ok() ==> res.unwrap() == period_us,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if period_us <= 0 {
        Err(EINVAL)
    } else if cur_runtime_us >= 0 && cur_runtime_us > period_us {
        Err(EINVAL)
    } else {
        Ok(period_us)
    }
}

pub const fn validate_sched_rt_runtime(runtime_us: i32, cur_period_us: i32) -> (res: Result<i32, i32>)
    ensures
        res.is_ok() <==> (runtime_us >= -1i32 && (runtime_us == -1i32 || runtime_us <= cur_period_us)),
        res.is_ok() ==> res.unwrap() == runtime_us,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if runtime_us < -1 {
        Err(EINVAL)
    } else if runtime_us >= 0 && runtime_us > cur_period_us {
        Err(EINVAL)
    } else {
        Ok(runtime_us)
    }
}

pub const fn normalize_rr_timeslice_ms(val_ms: i32) -> (ms: i32)
    ensures
        ms >= 1i32,
        val_ms <= 0i32 ==> ms == DEFAULT_RR_TIMESLICE_MS,
        val_ms > 0i32 ==> ms == val_ms,
{
    if val_ms <= 0 {
        DEFAULT_RR_TIMESLICE_MS
    } else {
        val_ms
    }
}

pub const fn rr_timeslice_ticks(ms: i32, hz: u32) -> (ticks: u32)
    ensures
        ticks >= 1u32,
{
    let eff_ms = normalize_rr_timeslice_ms(ms) as u64;
    let eff_hz = if hz == 0 { HZ_DEFAULT as u64 } else { hz as u64 };
    proof {
        assert(1 <= (eff_ms as int) <= (i32::MAX as int));
        assert(1 <= (eff_hz as int) <= (u32::MAX as int));
        assert((eff_ms as int) * (eff_hz as int) + 999 <= (u64::MAX as int)) by (nonlinear_arith)
            requires 1 <= (eff_ms as int) <= (i32::MAX as int), 1 <= (eff_hz as int) <= (u32::MAX as int);
    }
    let t = (eff_ms * eff_hz + 999u64) / 1000u64;
    if t == 0 {
        1
    } else if t > (u32::MAX as u64) {
        u32::MAX
    } else {
        t as u32
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RtBandwidthState {
    pub period_start_ns: u64,
    pub used_ns: u64,
    pub throttled: bool,
}

pub const fn rt_bw_update(
    st: RtBandwidthState,
    delta_ns: u64,
    now_ns: u64,
    period_us: i32,
    runtime_us: i32,
) -> (next: RtBandwidthState)
    ensures
        runtime_us < 0i32 ==> !next.throttled,
        runtime_us == 0i32 ==> next.throttled,
{
    if runtime_us < 0 {
        return RtBandwidthState {
            period_start_ns: now_ns,
            used_ns: 0,
            throttled: false,
        };
    }
    let eff_period_ns = if period_us <= 0 {
        (DEFAULT_RT_PERIOD_US as u64) * 1000u64
    } else {
        (period_us as u64) * 1000u64
    };
    let runtime_ns = (runtime_us as u64) * 1000u64;
    if runtime_ns == 0 {
        return RtBandwidthState {
            period_start_ns: now_ns,
            used_ns: 0,
            throttled: true,
        };
    }
    let elapsed = now_ns.saturating_sub(st.period_start_ns);
    if elapsed >= eff_period_ns {
        let used = delta_ns;
        RtBandwidthState {
            period_start_ns: now_ns,
            used_ns: used,
            throttled: used >= runtime_ns,
        }
    } else {
        let used = st.used_ns.saturating_add(delta_ns);
        RtBandwidthState {
            period_start_ns: st.period_start_ns,
            used_ns: used,
            throttled: used >= runtime_ns,
        }
    }
}

pub const SCHED_CAPACITY_SCALE: u32 = 1024;

/// Normalize raw DT `capacity-dmips-mhz` values across `0..nr_cpus` into `1..=1024`
/// (Linux `SCHED_CAPACITY_SCALE`), returning `(caps, is_asymmetric)`.
pub fn normalize_cpu_capacities(raw: &[u32; SCHED_MAX_CPUS], nr_cpus: usize) -> (res: ([u32; SCHED_MAX_CPUS], bool))
    ensures
        forall|c: int| 0 <= c < SCHED_MAX_CPUS ==> (1u32 <= res.0[c] && res.0[c] <= SCHED_CAPACITY_SCALE),
{
    let lim = if nr_cpus < SCHED_MAX_CPUS { nr_cpus } else { SCHED_MAX_CPUS };
    let mut max_raw: u32 = 0;
    let mut min_raw: u32 = u32::MAX;
    let mut i: usize = 0;
    while i < lim
        invariant
            0 <= i <= lim <= SCHED_MAX_CPUS,
        decreases lim - i,
    {
        let v = raw[i];
        if v > 0 {
            if v > max_raw { max_raw = v; }
            if v < min_raw { min_raw = v; }
        }
        i += 1;
    }
    let mut out = [SCHED_CAPACITY_SCALE; SCHED_MAX_CPUS];
    if max_raw == 0 || min_raw >= max_raw {
        return (out, false);
    }
    let mut c: usize = 0;
    while c < lim
        invariant
            0 <= c <= lim <= SCHED_MAX_CPUS,
            max_raw > 0u32,
            forall|k: int| 0 <= k < SCHED_MAX_CPUS ==> (1u32 <= out[k] && out[k] <= SCHED_CAPACITY_SCALE),
        decreases lim - c,
    {
        let v = raw[c];
        if v > 0 {
            let scaled = ((v as u64) * (SCHED_CAPACITY_SCALE as u64)) / (max_raw as u64);
            let clamped: u32 = if scaled == 0 {
                1u32
            } else if scaled > (SCHED_CAPACITY_SCALE as u64) {
                SCHED_CAPACITY_SCALE
            } else {
                scaled as u32
            };
            out[c] = clamped;
        }
        c += 1;
    }
    (out, true)
}

/// Capacity-aware CPU wakeup placement with seeded tie-breaking for asymmetric
/// ARMv8.4+ SoCs (Apple M1 P+E, Snapdragon 8 Elite Prime+Perf):
/// 1) Among idle allowed CPUs, picks the highest-capacity core (preferring `last`
///    on capacity tie, and rotating other ties by `seed % SCHED_MAX_CPUS`).
/// 2) When all allowed CPUs are busy, minimizes capacity-normalized load.
pub fn select_cpu_capacity_aware_seeded(
    allowed: u64,
    online: u64,
    dying: u64,
    last: usize,
    loads: &[usize; SCHED_MAX_CPUS],
    caps: &[u32; SCHED_MAX_CPUS],
    seed: usize,
) -> (cpu: usize)
    ensures
        cpu < SCHED_MAX_CPUS,
{
    let avail = allowed & online & !dying & VALID_CPU_MASK;
    let fallback = fallback_allowed_cpu(allowed, last);
    if avail == 0 {
        return fallback;
    }
    let off = seed % SCHED_MAX_CPUS;
    // Pass 1: highest-capacity idle CPU (preferring `last` on capacity tie, rotating other ties).
    let mut best_idle: Option<usize> = None;
    let mut best_idle_cap: u32 = 0;
    let mut i: usize = 0;
    while i < SCHED_MAX_CPUS
        invariant
            0 <= i <= SCHED_MAX_CPUS,
            off < SCHED_MAX_CPUS,
            best_idle.is_some() ==> best_idle.unwrap() < SCHED_MAX_CPUS,
        decreases SCHED_MAX_CPUS - i,
    {
        let c = (i + off) % SCHED_MAX_CPUS;
        if (avail & (1u64 << (c as u64))) != 0 && loads[c] == 0 {
            let cap = if caps[c] > 0 { caps[c] } else { 1u32 };
            let better = match best_idle {
                None => true,
                Some(bi) => cap > best_idle_cap || (cap == best_idle_cap && c == last && bi != last),
            };
            if better {
                best_idle = Some(c);
                best_idle_cap = cap;
            }
        }
        i += 1;
    }
    if let Some(bi) = best_idle {
        return bi;
    }
    // Pass 2: all allowed CPUs busy -> lowest capacity-normalized load (`(load << 20) / cap`).
    let mut best_busy: usize = fallback;
    let mut best_score: u64 = u64::MAX;
    let mut found_busy = false;
    i = 0;
    while i < SCHED_MAX_CPUS
        invariant
            0 <= i <= SCHED_MAX_CPUS,
            off < SCHED_MAX_CPUS,
            best_busy < SCHED_MAX_CPUS,
        decreases SCHED_MAX_CPUS - i,
    {
        let c = (i + off) % SCHED_MAX_CPUS;
        if (avail & (1u64 << (c as u64))) != 0 {
            let cap = if caps[c] > 0 { caps[c] as u64 } else { 1u64 };
            let score = (loads[c] as u64).saturating_mul(1_048_576u64) / cap;
            if !found_busy || score < best_score || (score == best_score && c == last) {
                found_busy = true;
                best_busy = c;
                best_score = score;
            }
        }
        i += 1;
    }
    best_busy
}

pub fn select_cpu_capacity_aware(
    allowed: u64,
    online: u64,
    dying: u64,
    last: usize,
    loads: &[usize; SCHED_MAX_CPUS],
    caps: &[u32; SCHED_MAX_CPUS],
) -> (cpu: usize)
    ensures
        cpu < SCHED_MAX_CPUS,
{
    select_cpu_capacity_aware_seeded(allowed, online, dying, last, loads, caps, 0)
}

// ---- Scalable (> 8 CPU) CPU Selection & SMP Load Balancing ----

pub open spec fn spec_mask_has_cpu(mask: &[u64], cpu: usize) -> bool {
    let w = cpu / 64usize;
    let b = (cpu % 64usize) as u64;
    w < mask@.len() && ((mask@[w as int] & (1u64 << b)) != 0u64)
}

pub const fn mask_has_cpu(mask: &[u64], cpu: usize) -> (ok: bool)
    ensures
        ok == spec_mask_has_cpu(mask, cpu),
{
    let w = cpu / 64usize;
    if w >= mask.len() {
        return false;
    }
    let b = (cpu % 64usize) as u64;
    (mask[w] & (1u64 << b)) != 0
}

pub fn select_cpu_scalable(
    allowed: &[u64],
    online: &[u64],
    dying: &[u64],
    loads: &[usize],
    cur_classes: &[u8],
    cur_rt_prios: &[i32],
    cand_class: u8,
    cand_rt_prio: i32,
    last: usize,
    nr_cpus: usize,
) -> (cpu: usize)
    requires
        nr_cpus > 0usize,
        nr_cpus <= loads@.len(),
        nr_cpus <= cur_classes@.len(),
        nr_cpus <= cur_rt_prios@.len(),
    ensures
        cpu < nr_cpus,
{
    if last < nr_cpus
        && mask_has_cpu(allowed, last)
        && mask_has_cpu(online, last)
        && !mask_has_cpu(dying, last)
        && cur_classes[last] == SCHED_CLASS_IDLE
        && loads[last] == 0
    {
        return last;
    }

    let mut best_idle: usize = nr_cpus;
    let mut best_preempt: usize = nr_cpus;
    let mut worst_cls: u8 = 0;
    let mut worst_rt: i32 = MAX_RT_USER_PRIO + 1;
    let mut best_preempt_load: usize = usize::MAX;

    let mut best_any: usize = nr_cpus;
    let mut best_any_load: usize = usize::MAX;
    let mut first_allowed: usize = nr_cpus;

    let mut c: usize = 0;
    while c < nr_cpus
        invariant
            c <= nr_cpus,
            nr_cpus > 0usize,
            nr_cpus <= loads@.len(),
            nr_cpus <= cur_classes@.len(),
            nr_cpus <= cur_rt_prios@.len(),
            best_idle <= nr_cpus,
            best_preempt <= nr_cpus,
            best_any <= nr_cpus,
            first_allowed <= nr_cpus,
        decreases nr_cpus - c,
    {
        if mask_has_cpu(allowed, c) {
            if first_allowed == nr_cpus {
                first_allowed = c;
            }
            if mask_has_cpu(online, c) && !mask_has_cpu(dying, c) {
                let l = loads[c];
                let cc = cur_classes[c];
                let cr = cur_rt_prios[c];
                if cc == SCHED_CLASS_IDLE && l == 0 {
                    if best_idle == nr_cpus || c == last {
                        best_idle = c;
                    }
                }
                if cand_class <= SCHED_CLASS_RT {
                    let can_preempt = if cand_class < cc {
                        true
                    } else if cand_class == SCHED_CLASS_RT && cc == SCHED_CLASS_RT {
                        cand_rt_prio > cr
                    } else {
                        false
                    };
                    if can_preempt {
                        let worse_victim = best_preempt == nr_cpus
                            || cc > worst_cls
                            || (cc == worst_cls && cr < worst_rt)
                            || (cc == worst_cls && cr == worst_rt && (l < best_preempt_load || (l == best_preempt_load && c == last)));
                        if worse_victim {
                            best_preempt = c;
                            worst_cls = cc;
                            worst_rt = cr;
                            best_preempt_load = l;
                        }
                    }
                }
                if best_any == nr_cpus || l < best_any_load || (l == best_any_load && c == last) {
                    best_any = c;
                    best_any_load = l;
                }
            }
        }
        c += 1;
    }

    if best_idle < nr_cpus {
        best_idle
    } else if best_preempt < nr_cpus {
        best_preempt
    } else if best_any < nr_cpus {
        best_any
    } else if first_allowed < nr_cpus {
        first_allowed
    } else if last < nr_cpus {
        last
    } else {
        0
    }
}

pub fn find_busiest_cpu_scalable(
    online: &[u64],
    dying: &[u64],
    loads: &[usize],
    dst_cpu: usize,
    nr_cpus: usize,
) -> (res: Option<(usize, usize)>)
    requires
        dst_cpu < nr_cpus,
        nr_cpus <= loads@.len(),
    ensures
        res.is_some() ==> (res.unwrap().0 < nr_cpus && res.unwrap().0 != dst_cpu),
{
    let dst_load = loads[dst_cpu];
    let mut best_cpu: usize = nr_cpus;
    let mut best_load: usize = 0;
    let mut c: usize = 0;
    while c < nr_cpus
        invariant
            c <= nr_cpus,
            dst_cpu < nr_cpus,
            nr_cpus <= loads@.len(),
            best_cpu == nr_cpus || (best_cpu < nr_cpus && best_cpu != dst_cpu),
        decreases nr_cpus - c,
    {
        if c != dst_cpu && mask_has_cpu(online, c) && !mask_has_cpu(dying, c) {
            let l = loads[c];
            let imbalance = if dst_load == 0 { l >= 2 } else { l >= dst_load.saturating_add(2) };
            if imbalance && (best_cpu == nr_cpus || l > best_load) {
                best_cpu = c;
                best_load = l;
            }
        }
        c += 1;
    }
    if best_cpu < nr_cpus {
        Some((best_cpu, best_load))
    } else {
        None
    }
}

// ---- PI Futex & Robust List Pure Helpers ----

pub open spec fn spec_pi_owner_tid(word: u32) -> u32 {
    word & FUTEX_TID_MASK
}

pub const fn pi_word_owner_tid(word: u32) -> (tid: u32)
    ensures
        tid == spec_pi_owner_tid(word),
        tid <= FUTEX_TID_MASK,
{
    let tid = word & FUTEX_TID_MASK;
    proof {
        assert((word & 0x3fff_ffffu32) <= 0x3fff_ffffu32) by (bit_vector);
    }
    tid
}

pub const fn pi_word_has_waiters(word: u32) -> (has: bool)
    ensures
        has <==> (word & FUTEX_WAITERS) != 0u32,
{
    (word & FUTEX_WAITERS) != 0
}

pub const fn pi_word_owner_died(word: u32) -> (died: bool)
    ensures
        died <==> (word & FUTEX_OWNER_DIED) != 0u32,
{
    (word & FUTEX_OWNER_DIED) != 0
}

pub const fn pi_calc_boost(sched_class: u8, rt_prio: i32) -> (boost: i32)
    ensures
        0i32 <= boost && boost <= MAX_RT_USER_PRIO,
        sched_class <= SCHED_CLASS_RT ==> boost >= MIN_RT_USER_PRIO,
{
    if sched_class == SCHED_CLASS_DL {
        MAX_RT_USER_PRIO
    } else if sched_class == SCHED_CLASS_RT {
        clamp_rt_prio(rt_prio)
    } else {
        0
    }
}

pub fn pi_top_boost(boosts: &[i32]) -> (top: i32)
    ensures
        0i32 <= top && top <= MAX_RT_USER_PRIO,
{
    let mut best: i32 = 0;
    let mut i: usize = 0;
    let n = boosts.len();
    while i < n
        invariant
            i <= n,
            n == boosts@.len(),
            0i32 <= best && best <= MAX_RT_USER_PRIO,
        decreases n - i,
    {
        let b = boosts[i];
        if b > best {
            best = if b > MAX_RT_USER_PRIO { MAX_RT_USER_PRIO } else { b };
        }
        i += 1;
    }
    best
}

pub const fn pi_lock_word_acquire(cur: u32, my_tid: u32, has_waiters: bool) -> (res: Result<u32, i32>)
    requires
        my_tid > 0u32 && my_tid <= FUTEX_TID_MASK,
    ensures
        spec_pi_owner_tid(cur) == my_tid ==> res == Err::<u32, i32>(EDEADLK),
        spec_pi_owner_tid(cur) == 0u32 ==> res.is_ok(),
{
    let owner = pi_word_owner_tid(cur);
    if owner == my_tid {
        return Err(EDEADLK);
    }
    if owner != 0 {
        return Err(EINVAL);
    }
    let died = cur & FUTEX_OWNER_DIED;
    let waiters = if has_waiters { FUTEX_WAITERS } else { 0 };
    Ok(my_tid | died | waiters)
}

pub const fn pi_lock_word_unlock(
    cur: u32,
    my_tid: u32,
    next_tid: u32,
    more_waiters: bool,
) -> (res: Result<u32, i32>)
    requires
        my_tid > 0u32 && my_tid <= FUTEX_TID_MASK,
        next_tid <= FUTEX_TID_MASK,
    ensures
        spec_pi_owner_tid(cur) != my_tid ==> res == Err::<u32, i32>(EPERM),
        spec_pi_owner_tid(cur) == my_tid ==> res.is_ok(),
{
    let owner = pi_word_owner_tid(cur);
    if owner != my_tid {
        return Err(EPERM);
    }
    if next_tid == 0 {
        Ok(0)
    } else if more_waiters {
        Ok(next_tid | FUTEX_WAITERS)
    } else {
        Ok(next_tid)
    }
}

pub const fn robust_decode_ptr(raw: u64) -> (out: (u64, bool))
    ensures
        (out.0 & 1u64) == 0u64,
        out.1 == ((raw & 1u64) != 0u64),
{
    let ptr = raw & !1u64;
    let pi = (raw & 1u64) != 0;
    proof {
        assert(((raw & !1u64) & 1u64) == 0u64) by (bit_vector);
    }
    (ptr, pi)
}

pub const fn robust_futex_addr(entry: u64, futex_offset: i64) -> (addr: Option<u64>)
    ensures
        addr.is_some() ==> (addr.unwrap() & 3u64) == 0u64,
{
    if entry == 0 {
        return None;
    }
    let sum = (entry as i128) + (futex_offset as i128);
    if sum <= 0 || sum > (u64::MAX as i128) {
        return None;
    }
    let u = sum as u64;
    let aligned = (u & 3u64) == 0u64;
    if !aligned {
        None
    } else {
        Some(u)
    }
}

pub const fn robust_death_word(cur: u32, tid: u32) -> (res: Option<u32>)
    ensures
        res.is_some() <==> (tid > 0u32 && tid <= FUTEX_TID_MASK && spec_pi_owner_tid(cur) == tid),
        res.is_some() ==> ((res.unwrap() & FUTEX_OWNER_DIED) != 0u32),
{
    if tid == 0 || tid > FUTEX_TID_MASK || pi_word_owner_tid(cur) != tid {
        None
    } else {
        let w = (cur & FUTEX_WAITERS) | FUTEX_OWNER_DIED;
        proof {
            assert((((cur & 0x8000_0000u32) | 0x4000_0000u32) & 0x4000_0000u32) != 0u32) by (bit_vector);
        }
        Some(w)
    }
}

// ---- NTP Slewing & Watchdog Thresholds ----

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NtpState {
    pub offset_ns: i64,
    pub freq_scaled: i64,
    pub maxerror: i64,
    pub esterror: i64,
    pub status: i32,
    pub constant: i64,
    pub tick: i64,
    pub tai: i32,
    pub singleshot_adj_ns: i64,
    pub accum_slew_ns: i64,
    pub last_slew_ns: u64,
}

impl NtpState {
    pub const fn new() -> (s: Self) {
        NtpState {
            offset_ns: 0,
            freq_scaled: 0,
            maxerror: 16_000_000,
            esterror: 16_000_000,
            status: STA_UNSYNC,
            constant: 2,
            tick: 10_000,
            tai: 0,
            singleshot_adj_ns: 0,
            accum_slew_ns: 0,
            last_slew_ns: 0,
        }
    }
}

const fn i64_sat_add(a: i64, b: i64) -> (sum: i64) {
    let s: i128 = (a as i128) + (b as i128);
    if s > (i64::MAX as i128) {
        i64::MAX
    } else if s < (i64::MIN as i128) {
        i64::MIN
    } else {
        s as i64
    }
}

const fn i64_sat_mul_1000(a: i64) -> (prod: i64) {
    let p: i128 = (a as i128) * 1000i128;
    if p > (i64::MAX as i128) {
        i64::MAX
    } else if p < (i64::MIN as i128) {
        i64::MIN
    } else {
        p as i64
    }
}

pub const fn ntp_validate_timex(
    modes: u32,
    tick: i64,
    set_sec: i64,
    set_sub: i64,
    freq: i64,
    cap_sys_time: bool,
) -> (res: Result<(), i32>) {
    if (modes & ADJ_ADJTIME) != 0 {
        if (modes & ADJ_OFFSET_SINGLESHOT) != ADJ_OFFSET_SINGLESHOT {
            return Err(EINVAL);
        }
        if modes != ADJ_OFFSET_SS_READ && !cap_sys_time {
            return Err(EPERM);
        }
    } else {
        if modes != 0 && !cap_sys_time {
            return Err(EPERM);
        }
        if (modes & ADJ_TICK) != 0 && (tick < MIN_TICK_USEC || tick > MAX_TICK_USEC) {
            return Err(EINVAL);
        }
    }
    if (modes & ADJ_SETOFFSET) != 0 {
        let _ = set_sec;
        let ns = if (modes & ADJ_NANO) != 0 {
            set_sub
        } else {
            i64_sat_mul_1000(set_sub)
        };
        if ns < 0 || ns >= 1_000_000_000 {
            return Err(EINVAL);
        }
    }
    // The 64-bit multiply by PPM_SCALE (65,536,000) must not overflow:
    // LLONG_MIN / PPM_SCALE <= freq <= LLONG_MAX / PPM_SCALE.
    if (modes & ADJ_FREQUENCY) != 0 && (freq < -140_737_488_355i64 || freq > 140_737_488_355i64) {
        return Err(EINVAL);
    }
    Ok(())
}

pub const fn ntp_freq_to_ppb(freq_scaled: i64, tick_usec: i64) -> (ppb: i64)
    ensures
        -200_000_000i64 <= ppb && ppb <= 200_000_000i64,
{
    let clamped_f = if freq_scaled < -MAX_TIMEX_FREQ_SCALED {
        -MAX_TIMEX_FREQ_SCALED
    } else if freq_scaled > MAX_TIMEX_FREQ_SCALED {
        MAX_TIMEX_FREQ_SCALED
    } else {
        freq_scaled
    };
    let clamped_tick = if tick_usec < MIN_TICK_USEC {
        MIN_TICK_USEC
    } else if tick_usec > MAX_TICK_USEC {
        MAX_TICK_USEC
    } else {
        tick_usec
    };
    let f_ppb = (clamped_f * 1000i64) / 65536i64;
    let tick_ppb = (clamped_tick - 10_000i64) * 100_000i64;
    f_ppb + tick_ppb
}

pub fn ntp_apply_modes(
    st: NtpState,
    modes: u32,
    offset_in: i64,
    freq_in: i64,
    maxerror_in: i64,
    esterror_in: i64,
    status_in: i32,
    constant_in: i64,
    tick_in: i64,
    tai_in: i32,
) -> (next: NtpState) {
    let mut out = st;
    if (modes & ADJ_ADJTIME) != 0 {
        if modes == ADJ_OFFSET_SINGLESHOT {
            out.singleshot_adj_ns = i64_sat_mul_1000(offset_in);
        }
        return out;
    }
    if (modes & ADJ_STATUS) != 0 {
        let mut s = (out.status & !0xff) | (status_in & 0xff);
        if (modes & ADJ_NANO) != 0 {
            s = s | STA_NANO;
        }
        if (modes & ADJ_MICRO) != 0 {
            s = s & !STA_NANO;
        }
        out.status = s;
    } else {
        if (modes & ADJ_NANO) != 0 {
            out.status = out.status | STA_NANO;
        }
        if (modes & ADJ_MICRO) != 0 {
            out.status = out.status & !STA_NANO;
        }
    }
    if (modes & ADJ_OFFSET) != 0 {
        let off_ns = if (out.status & STA_NANO) != 0 {
            offset_in
        } else {
            i64_sat_mul_1000(offset_in)
        };
        out.offset_ns = if off_ns < -MAX_TIMEX_OFFSET_NS {
            -MAX_TIMEX_OFFSET_NS
        } else if off_ns > MAX_TIMEX_OFFSET_NS {
            MAX_TIMEX_OFFSET_NS
        } else {
            off_ns
        };
    }
    if (modes & ADJ_FREQUENCY) != 0 {
        out.freq_scaled = if freq_in < -MAX_TIMEX_FREQ_SCALED {
            -MAX_TIMEX_FREQ_SCALED
        } else if freq_in > MAX_TIMEX_FREQ_SCALED {
            MAX_TIMEX_FREQ_SCALED
        } else {
            freq_in
        };
    }
    if (modes & ADJ_MAXERROR) != 0 {
        out.maxerror = if maxerror_in < 0 {
            0
        } else if maxerror_in > 16_000_000 {
            16_000_000
        } else {
            maxerror_in
        };
    }
    if (modes & ADJ_ESTERROR) != 0 {
        out.esterror = if esterror_in < 0 {
            0
        } else if esterror_in > 16_000_000 {
            16_000_000
        } else {
            esterror_in
        };
    }
    if (modes & ADJ_TIMECONST) != 0 {
        out.constant = if constant_in < 0 {
            0
        } else if constant_in > 10 {
            10
        } else {
            constant_in
        };
    }
    if (modes & ADJ_TICK) != 0 {
        out.tick = tick_in;
    }
    if (modes & ADJ_TAI) != 0 {
        out.tai = if tai_in < 0 { 0 } else { tai_in };
    }
    out
}

pub fn ntp_slew_step(st: NtpState, elapsed_ns: u64, now_ns: u64) -> (next: NtpState) {
    if elapsed_ns == 0 {
        let mut out = st;
        out.last_slew_ns = now_ns;
        return out;
    }
    let ppb = ntp_freq_to_ppb(st.freq_scaled, st.tick);
    proof {
        assert(((elapsed_ns as int) * (ppb as int)) <= (i128::MAX as int)
            && ((elapsed_ns as int) * (ppb as int)) >= (i128::MIN as int)) by (nonlinear_arith)
            requires
                0 <= (elapsed_ns as int) <= (u64::MAX as int),
                -200_000_000 <= (ppb as int) <= 200_000_000;
    }
    let freq_delta_128: i128 = ((elapsed_ns as i128) * (ppb as i128)) / 1_000_000_000i128;
    let freq_delta: i64 = if freq_delta_128 > (i64::MAX as i128) {
        i64::MAX
    } else if freq_delta_128 < (i64::MIN as i128) {
        i64::MIN
    } else {
        freq_delta_128 as i64
    };

    let cap64 = elapsed_ns / 2000u64;
    let max_slew: i64 = if cap64 == 0 {
        1
    } else if cap64 > (i64::MAX as u64) {
        i64::MAX
    } else {
        cap64 as i64
    };

    let (next_off, off_slew) = if (st.status & STA_PLL) != 0 && elapsed_ns >= 1_000_000_000u64 {
        if st.offset_ns > 0 {
            let d = if st.offset_ns < max_slew { st.offset_ns } else { max_slew };
            (st.offset_ns - d, d)
        } else if st.offset_ns < 0 {
            let abs_o = if st.offset_ns == i64::MIN { i64::MAX } else { -st.offset_ns };
            let d = if abs_o < max_slew { abs_o } else { max_slew };
            (i64_sat_add(st.offset_ns, d), -d)
        } else {
            (0, 0)
        }
    } else {
        (st.offset_ns, 0)
    };

    let (next_ss, ss_slew) = if st.singleshot_adj_ns > 0 {
        let d = if st.singleshot_adj_ns < max_slew { st.singleshot_adj_ns } else { max_slew };
        (st.singleshot_adj_ns - d, d)
    } else if st.singleshot_adj_ns < 0 {
        let abs_s = if st.singleshot_adj_ns == i64::MIN { i64::MAX } else { -st.singleshot_adj_ns };
        let d = if abs_s < max_slew { abs_s } else { max_slew };
        (i64_sat_add(st.singleshot_adj_ns, d), -d)
    } else {
        (0, 0)
    };

    NtpState {
        offset_ns: next_off,
        freq_scaled: st.freq_scaled,
        maxerror: st.maxerror,
        esterror: st.esterror,
        status: st.status,
        constant: st.constant,
        tick: st.tick,
        tai: st.tai,
        singleshot_adj_ns: next_ss,
        accum_slew_ns: i64_sat_add(i64_sat_add(i64_sat_add(st.accum_slew_ns, freq_delta), off_slew), ss_slew),
        last_slew_ns: now_ns,
    }
}

pub const fn ntp_adjtime_state(st: &NtpState) -> (ret: i32) {
    if (st.status & STA_UNSYNC) != 0 {
        TIME_ERROR
    } else if (st.status & STA_INS) != 0 {
        TIME_INS
    } else if (st.status & STA_DEL) != 0 {
        TIME_DEL
    } else {
        TIME_OK
    }
}

pub const fn validate_watchdog_thresh(val: i32) -> (res: Result<u32, i32>)
    ensures
        (0i32 <= val && val <= 600i32) ==> (res.is_ok() && res.unwrap() == val as u32),
        (val < 0i32 || val > 600i32) ==> (res.is_err() && res.unwrap_err() == EINVAL),
{
    if val < 0 || val > 600 {
        Err(EINVAL)
    } else {
        Ok(val as u32)
    }
}

pub const fn validate_hung_task_timeout(val: i64) -> (res: Result<u64, i32>)
    ensures
        (0i64 <= val && val <= 86400i64) ==> (res.is_ok() && res.unwrap() == val as u64),
        (val < 0i64 || val > 86400i64) ==> (res.is_err() && res.unwrap_err() == EINVAL),
{
    if val < 0 || val > 86400 {
        Err(EINVAL)
    } else {
        Ok(val as u64)
    }
}

pub const fn watchdog_softlockup_expired(now_ns: u64, last_touch_ns: u64, thresh_sec: u32) -> (expired: bool)
    ensures
        thresh_sec == 0u32 ==> !expired,
{
    if thresh_sec == 0 {
        false
    } else {
        let limit = (thresh_sec as u64).saturating_mul(2_000_000_000u64);
        now_ns.saturating_sub(last_touch_ns) >= limit
    }
}

pub const fn watchdog_hardlockup_expired(hrtimer_ints: u64, prev_hrtimer_ints: u64) -> (expired: bool)
    ensures
        expired <==> (hrtimer_ints == prev_hrtimer_ints),
{
    hrtimer_ints == prev_hrtimer_ints
}

pub const fn hung_task_expired(now_ns: u64, sleep_start_ns: u64, timeout_sec: u64) -> (expired: bool)
    ensures
        timeout_sec == 0u64 ==> !expired,
{
    if timeout_sec == 0 {
        false
    } else {
        let limit = timeout_sec.saturating_mul(1_000_000_000u64);
        now_ns.saturating_sub(sleep_start_ns) >= limit
    }
}

pub const UCLAMP_MAX_VAL: u32 = 1024;
pub const SCHED_FLAG_RESET_ON_FORK: u64 = 0x01;
pub const SCHED_FLAG_RECLAIM: u64 = 0x02;
pub const SCHED_FLAG_DL_OVERRUN: u64 = 0x04;
pub const SCHED_FLAG_KEEP_POLICY: u64 = 0x08;
pub const SCHED_FLAG_KEEP_PARAMS: u64 = 0x10;
pub const SCHED_FLAG_UTIL_CLAMP_MIN: u64 = 0x20;
pub const SCHED_FLAG_UTIL_CLAMP_MAX: u64 = 0x40;
pub const SCHED_FLAG_UTIL_CLAMP: u64 = SCHED_FLAG_UTIL_CLAMP_MIN | SCHED_FLAG_UTIL_CLAMP_MAX;
pub const SCHED_FLAG_ALL_SUPPORTED: u64 =
    SCHED_FLAG_RESET_ON_FORK | SCHED_FLAG_KEEP_POLICY | SCHED_FLAG_KEEP_PARAMS | SCHED_FLAG_UTIL_CLAMP;

pub open spec fn spec_valid_uclamp_pair(umin: u32, umax: u32) -> bool {
    umin <= umax && umax <= UCLAMP_MAX_VAL
}

pub const fn validate_uclamp_pair(umin: u32, umax: u32) -> (res: Result<(), i32>)
    ensures
        spec_valid_uclamp_pair(umin, umax) <==> res.is_ok(),
        !spec_valid_uclamp_pair(umin, umax) ==> res == Err::<(), i32>(EINVAL),
{
    if umax > UCLAMP_MAX_VAL || umin > umax {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

/// Resolve task + cgroup + sysctl uclamp effective bounds `(eff_min, eff_max)`.
pub const fn effective_uclamp(
    task_min: u32,
    task_max: u32,
    cg_min: u32,
    cg_max: u32,
    sys_min: u32,
    sys_max: u32,
) -> (eff: (u32, u32))
    ensures
        eff.0 <= eff.1,
        eff.1 <= UCLAMP_MAX_VAL,
{
    let tmin = if task_min > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { task_min };
    let tmax0 = if task_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { task_max };
    let tmax = if tmax0 < tmin { tmin } else { tmax0 };

    let cmin = if cg_min > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { cg_min };
    let cmax0 = if cg_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { cg_max };
    let cmax = if cmax0 < cmin { cmin } else { cmax0 };

    let smin = if sys_min > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { sys_min };
    let smax0 = if sys_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { sys_max };
    let smax = if smax0 < smin { smin } else { smax0 };

    let g_max = if cmax < smax { cmax } else { smax };
    let g_min = if cmin < smin { cmin } else { smin };

    let mut emin = if tmin > g_min { tmin } else { g_min };
    let emax = if tmax < g_max { tmax } else { g_max };
    if emin > emax {
        emin = emax;
    }
    (emin, emax)
}

/// Parse cgroup v2 `cpu.uclamp.{min,max}` (`"max"` -> 1024, or percentage `"0"`..`"100.00"` -> `0..=1024`).
pub fn parse_cgroup_uclamp(raw: &[u8]) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> res.unwrap() <= UCLAMP_MAX_VAL,
{
    let b = vfs::vops::bytes_trim(raw);
    if b.is_empty() {
        return Err(EINVAL);
    }
    if vfs::vops::bytes_eq(b, b"max") {
        return Ok(UCLAMP_MAX_VAL);
    }
    let n = b.len();
    let mut dot: Option<usize> = None;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == b@.len(),
            dot.is_some() ==> dot.unwrap() < i,
        decreases n - i,
    {
        if b[i] == b'.' {
            if dot.is_some() {
                return Err(EINVAL);
            }
            dot = Some(i);
        } else if b[i] < b'0' || b[i] > b'9' {
            return Err(EINVAL);
        }
        i += 1;
    }
    let (int_val, frac_val): (u64, u64) = match dot {
        None => {
            let v = match vfs::vops::parse_u64_dec(b) {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            (v, 0u64)
        }
        Some(di) => {
            if di == 0 || di + 1 >= n || n - (di + 1) > 2 {
                return Err(EINVAL);
            }
            let iv = match vfs::vops::parse_u64_dec(&b[0..di]) {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let flen = n - (di + 1);
            let fv0 = match vfs::vops::parse_u64_dec(&b[di + 1..n]) {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            if fv0 >= 100 || (flen == 1 && fv0 >= 10) {
                return Err(EINVAL);
            }
            let fv = if flen == 1 { fv0 * 10u64 } else { fv0 };
            (iv, fv)
        }
    };
    if int_val > 100 || frac_val >= 100 || (int_val == 100 && frac_val > 0) {
        return Err(EINVAL);
    }
    let centi = int_val * 100u64 + frac_val; // 0..=10000
    if centi > 10_000u64 {
        return Err(EINVAL);
    }
    let u = (centi * 1024u64 + 5000u64) / 10_000u64;
    if u > UCLAMP_MAX_VAL as u64 {
        Ok(UCLAMP_MAX_VAL)
    } else {
        Ok(u as u32)
    }
}

/// Format a uclamp bucket (`0..=1024`) in Linux `cpu.uclamp.{min,max}` notation (`"max\n"` or `"XX.YY\n"`).
pub fn format_cgroup_uclamp(val: u32) -> alloc::string::String {
    if val >= UCLAMP_MAX_VAL {
        return alloc::string::String::from("max\n");
    }
    let centi = ((val as u64) * 10_000u64 + (UCLAMP_MAX_VAL as u64 / 2)) / (UCLAMP_MAX_VAL as u64);
    let whole = centi / 100;
    let frac = centi % 100;
    let mut s = alloc::string::String::new();
    vfs::vops::push_dec_u64(&mut s, whole);
    s.push('.');
    vfs::vops::push_dec_u64_padded(&mut s, frac, 2, '0');
    s.push('\n');
    s
}

// ---- Phase 3: Verus-Verified PELT, Energy Model, EAS Placement, schedutil & ADPF ----

pub const PELT_PERIOD_NS: u64 = 1_024_000;
pub const PELT_MAX_UTIL: u32 = 1024;
pub const PELT_DECAY_1024: [u32; 33] = [
    1024, 1002, 980, 960, 939, 919, 899, 880,
    861, 843, 825, 807, 790, 773, 756, 740,
    724, 709, 694, 679, 664, 650, 636, 622,
    609, 596, 583, 571, 559, 547, 535, 523,
    512,
];

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PeltState {
    pub util_avg: u32,
    pub util_est: u32,
    pub last_update_ns: u64,
    pub period_contrib_ns: u32,
}

impl PeltState {
    pub const fn new() -> (s: Self)
        ensures
            spec_pelt_wf(s),
    {
        PeltState {
            util_avg: 0,
            util_est: 0,
            last_update_ns: 0,
            period_contrib_ns: 0,
        }
    }
}

pub open spec fn spec_pelt_wf(s: PeltState) -> bool {
    s.util_avg <= PELT_MAX_UTIL
        && s.util_est <= PELT_MAX_UTIL
        && (s.period_contrib_ns as u64) < PELT_PERIOD_NS
}

const fn pelt_decay_factor(rem: usize) -> (f: u32)
    requires
        rem <= 32usize,
    ensures
        512u32 <= f && f <= 1024u32,
{
    match rem {
        0 => 1024, 1 => 1002, 2 => 980, 3 => 960,
        4 => 939, 5 => 919, 6 => 899, 7 => 880,
        8 => 861, 9 => 843, 10 => 825, 11 => 807,
        12 => 790, 13 => 773, 14 => 756, 15 => 740,
        16 => 724, 17 => 709, 18 => 694, 19 => 679,
        20 => 664, 21 => 650, 22 => 636, 23 => 622,
        24 => 609, 25 => 596, 26 => 583, 27 => 571,
        28 => 559, 29 => 547, 30 => 535, 31 => 523,
        _ => 512,
    }
}

/// Decay a PELT utilization value `val <= 1024` across `periods` (32 ms half-life).
pub fn pelt_decay_util(val: u32, periods: u64) -> (out: u32)
    requires
        val <= PELT_MAX_UTIL,
    ensures
        out <= val,
        out <= PELT_MAX_UTIL,
{
    if periods == 0 || val == 0 {
        return val;
    }
    if periods >= 352 {
        return 0;
    }
    let halvings = (periods / 32u64) as u32;
    let rem = (periods % 32u64) as usize;
    let f = pelt_decay_factor(rem);
    let shifted = val >> halvings;
    proof {
        assert(shifted <= 1024u32) by (bit_vector)
            requires
                val <= 1024u32,
                halvings <= 10u32,
                shifted == (val >> halvings);
        assert(shifted <= val) by (bit_vector)
            requires
                val <= 1024u32,
                halvings <= 10u32,
                shifted == (val >> halvings);
        assert(((shifted as u64) * (f as u64)) <= 1_048_576u64) by (nonlinear_arith)
            requires
                shifted <= 1024u32,
                f <= 1024u32;
        assert((((shifted as int) * (f as int)) / 1024int) <= (shifted as int)) by (nonlinear_arith)
            requires
                shifted <= 1024u32,
                f <= 1024u32;
    }
    let scaled = ((shifted as u64) * (f as u64)) / 1024u64;
    let res = scaled as u32;
    if res > shifted {
        shifted
    } else {
        res
    }
}

/// Advance PELT `util_avg` across `[st.last_update_ns .. now_ns]` normalized by `(cpu_cap * freq_scale)`.
pub fn pelt_update(
    st: PeltState,
    now_ns: u64,
    running: bool,
    cpu_cap: u32,
    freq_scale: u32,
) -> (out: PeltState)
    requires
        spec_pelt_wf(st),
        1 <= cpu_cap <= SCHED_CAPACITY_SCALE,
        1 <= freq_scale <= SCHED_CAPACITY_SCALE,
    ensures
        spec_pelt_wf(out),
{
    if st.last_update_ns == 0 {
        return PeltState { last_update_ns: now_ns, ..st };
    }
    if now_ns <= st.last_update_ns {
        return st;
    }
    let delta = now_ns - st.last_update_ns;
    proof {
        assert(((cpu_cap as u64) * (freq_scale as u64)) <= 1_048_576u64) by (nonlinear_arith)
            requires
                cpu_cap <= 1024u32,
                freq_scale <= 1024u32;
    }
    let raw_scale = ((cpu_cap as u64) * (freq_scale as u64)) / 1024u64;
    let scale = if raw_scale == 0 {
        1u64
    } else if raw_scale > (PELT_MAX_UTIL as u64) {
        PELT_MAX_UTIL as u64
    } else {
        raw_scale
    };
    let total = (st.period_contrib_ns as u64).saturating_add(delta);
    let periods = total / PELT_PERIOD_NS;
    let rem = (total % PELT_PERIOD_NS) as u32;
    let new_util: u32 = if periods > 0 {
        let decayed = pelt_decay_util(st.util_avg, periods);
        let added_u64 = if running {
            let max_dec = pelt_decay_util(PELT_MAX_UTIL, periods);
            let contrib = PELT_MAX_UTIL - max_dec;
            proof {
                assert(((contrib as u64) * scale) <= 1_048_576u64) by (nonlinear_arith)
                    requires
                        contrib <= 1024u32,
                        scale <= 1024u64;
            }
            ((contrib as u64) * scale) / (PELT_MAX_UTIL as u64)
        } else {
            0u64
        };
        let added = if added_u64 > (PELT_MAX_UTIL as u64) {
            PELT_MAX_UTIL
        } else {
            added_u64 as u32
        };
        let sum = decayed + added;
        if sum > PELT_MAX_UTIL { PELT_MAX_UTIL } else { sum }
    } else if running {
        let d_rem = delta % PELT_PERIOD_NS;
        proof {
            assert((d_rem * 22u64) < 22_528_000u64) by (nonlinear_arith)
                requires d_rem < 1_024_000u64;
            assert((((d_rem as int) * 22int) / 1_024_000int) * (scale as int) <= 22_528int) by (nonlinear_arith)
                requires
                    d_rem < 1_024_000u64,
                    scale <= 1024u64;
        }
        let gain_u64 = (((d_rem * 22u64) / PELT_PERIOD_NS) * scale) / (PELT_MAX_UTIL as u64);
        let gain = if gain_u64 > (PELT_MAX_UTIL as u64) {
            PELT_MAX_UTIL
        } else {
            gain_u64 as u32
        };
        let cap_target = scale as u32;
        if st.util_avg < cap_target {
            let sum = st.util_avg + gain;
            if sum > cap_target { cap_target } else { sum }
        } else {
            st.util_avg
        }
    } else {
        st.util_avg
    };
    PeltState {
        util_avg: new_util,
        util_est: st.util_est,
        last_update_ns: now_ns,
        period_contrib_ns: rem,
    }
}

/// Update PELT `util_est` when a task goes to sleep (fast rise, 7/8 EWMA decay).
pub const fn pelt_util_est_on_sleep(prev_est: u32, util_avg: u32) -> (out: u32)
    ensures
        out <= PELT_MAX_UTIL,
{
    let pe = if prev_est > PELT_MAX_UTIL { PELT_MAX_UTIL } else { prev_est };
    let ua = if util_avg > PELT_MAX_UTIL { PELT_MAX_UTIL } else { util_avg };
    if ua >= pe {
        ua
    } else {
        let ewma = ((pe as u64) * 7u64 + (ua as u64)) / 8u64;
        if ewma > (PELT_MAX_UTIL as u64) {
            PELT_MAX_UTIL
        } else {
            ewma as u32
        }
    }
}

/// Compute effective clamped utilization from `max(util_avg, util_est)` and `(uclamp_min, uclamp_max)`.
pub const fn pelt_effective_util(
    util_avg: u32,
    util_est: u32,
    uclamp_min: u32,
    uclamp_max: u32,
) -> (eff: u32)
    ensures
        eff <= PELT_MAX_UTIL,
{
    let ua = if util_avg > PELT_MAX_UTIL { PELT_MAX_UTIL } else { util_avg };
    let ue = if util_est > PELT_MAX_UTIL { PELT_MAX_UTIL } else { util_est };
    let raw = if ue > ua { ue } else { ua };
    let umax = if uclamp_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { uclamp_max };
    let umin = if uclamp_min > umax { umax } else { uclamp_min };
    if raw < umin {
        umin
    } else if raw > umax {
        umax
    } else {
        raw
    }
}

pub const EM_MAX_OPPS: usize = 6;
pub const EM_MAX_CLUSTERS: usize = 4;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct OppPoint {
    pub freq_khz: u64,
    pub power_mw: u64,
    pub cap: u32,
}

impl OppPoint {
    pub const fn empty() -> (p: Self) {
        OppPoint { freq_khz: 0, power_mw: 0, cap: 0 }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ClusterEm {
    pub cpu_mask: u64,
    pub max_cap: u32,
    pub n_opps: usize,
    pub opps: [OppPoint; EM_MAX_OPPS],
}

impl ClusterEm {
    pub const fn empty() -> (c: Self) {
        ClusterEm {
            cpu_mask: 0,
            max_cap: SCHED_CAPACITY_SCALE,
            n_opps: 1,
            opps: [
                OppPoint { freq_khz: 1_400_000, power_mw: 620, cap: 1024 },
                OppPoint::empty(),
                OppPoint::empty(),
                OppPoint::empty(),
                OppPoint::empty(),
                OppPoint::empty(),
            ],
        }
    }
}

/// Select the lowest OPP index in `cl` whose compute capacity satisfies `req_util`.
pub fn em_opp_for_util(cl: &ClusterEm, req_util: u32) -> (idx: usize)
    requires
        1 <= cl.n_opps <= EM_MAX_OPPS,
    ensures
        idx < cl.n_opps,
{
    let mut i: usize = 0;
    while i + 1 < cl.n_opps
        invariant
            0 <= i < cl.n_opps <= EM_MAX_OPPS,
        decreases cl.n_opps - i,
    {
        if cl.opps[i].cap >= req_util {
            return i;
        }
        i += 1;
    }
    cl.n_opps - 1
}

/// `schedutil` frequency-selection policy: applies 25% headroom, `uclamp` bounds, and RT boost.
pub fn schedutil_target_freq(
    cl: &ClusterEm,
    rq_util: u32,
    rq_uclamp_min: u32,
    rq_uclamp_max: u32,
    rt_boost: bool,
    rt_default_min: u32,
) -> (idx: usize)
    requires
        1 <= cl.n_opps <= EM_MAX_OPPS,
    ensures
        idx < cl.n_opps,
{
    let u0 = if rq_util > PELT_MAX_UTIL { PELT_MAX_UTIL } else { rq_util };
    let u_hr = u0 + u0 / 4u32;
    let u_headroom = if u_hr > PELT_MAX_UTIL { PELT_MAX_UTIL } else { u_hr };
    let u_min0 = if rt_boost && rt_default_min > rq_uclamp_min {
        rt_default_min
    } else {
        rq_uclamp_min
    };
    let umax = if rq_uclamp_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { rq_uclamp_max };
    let umin = if u_min0 > umax { umax } else { u_min0 };
    let eff = if u_headroom < umin {
        umin
    } else if u_headroom > umax {
        umax
    } else {
        u_headroom
    };
    em_opp_for_util(cl, eff)
}

/// Determine whether a task on `cur_cpu` is misfit relative to allowed online CPUs (under-provisioned or over-provisioned).
pub fn eas_is_misfit(
    cur_cpu: usize,
    eff_util: u32,
    uclamp_min: u32,
    uclamp_max: u32,
    allowed: u64,
    online: u64,
    dying: u64,
    caps: &[u32; SCHED_MAX_CPUS],
) -> (misfit: bool) {
    let avail = allowed & online & !dying;
    if cur_cpu >= SCHED_MAX_CPUS || avail == 0 {
        return false;
    }
    let cur_cap = if caps[cur_cpu] > 0 { caps[cur_cpu] } else { 1u32 };
    let umax = if uclamp_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { uclamp_max };
    let umin = if uclamp_min > umax { umax } else { uclamp_min };
    let eu = if eff_util > PELT_MAX_UTIL { PELT_MAX_UTIL } else { eff_util };
    let need_bigger = cur_cap < umin || (((eu as u64) * 5u64 > (cur_cap as u64) * 4u64) && umax > cur_cap);
    let too_big = umax < cur_cap;
    let mut c: usize = 0;
    while c < SCHED_MAX_CPUS
        invariant 0 <= c <= SCHED_MAX_CPUS,
        decreases SCHED_MAX_CPUS - c,
    {
        if (avail & (1u64 << (c as u64))) != 0 {
            let cap = if caps[c] > 0 { caps[c] } else { 1u32 };
            if need_bigger && cap > cur_cap {
                return true;
            }
            if too_big && cap >= umax && cap < cur_cap {
                return true;
            }
        }
        c += 1;
    }
    false
}

/// Energy-Aware Scheduling (EAS) CPU placement across asymmetric clusters with uclamp + OPP energy model.
pub fn select_cpu_eas(
    allowed: u64,
    online: u64,
    dying: u64,
    last: usize,
    loads: &[usize; SCHED_MAX_CPUS],
    caps: &[u32; SCHED_MAX_CPUS],
    cpu_utils: &[u32; SCHED_MAX_CPUS],
    cluster_of: &[usize; SCHED_MAX_CPUS],
    clusters: &[ClusterEm; EM_MAX_CLUSTERS],
    n_clusters: usize,
    task_util: u32,
    uclamp_min: u32,
    uclamp_max: u32,
    seed: usize,
) -> (cpu: usize)
    requires
        1 <= n_clusters <= EM_MAX_CLUSTERS,
    ensures
        cpu < SCHED_MAX_CPUS,
{
    let avail = allowed & online & !dying & VALID_CPU_MASK;
    let fallback = fallback_allowed_cpu(allowed, last);
    if avail == 0 {
        return fallback;
    }
    let eff_util = pelt_effective_util(task_util, 0, uclamp_min, uclamp_max);
    let umax = if uclamp_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { uclamp_max };
    let umin = if uclamp_min > umax { umax } else { uclamp_min };
    let req_cap = if eff_util > umin { eff_util } else { umin };
    let off = seed % SCHED_MAX_CPUS;

    // Pass 1: fit task onto a CPU satisfying `caps[c] >= req_cap` & spare capacity, minimizing energy proxy.
    let mut best_eas: Option<usize> = None;
    let mut best_energy: u64 = u64::MAX;
    let mut i: usize = 0;
    while i < SCHED_MAX_CPUS
        invariant
            0 <= i <= SCHED_MAX_CPUS,
            off < SCHED_MAX_CPUS,
            best_eas.is_some() ==> best_eas.unwrap() < SCHED_MAX_CPUS,
        decreases SCHED_MAX_CPUS - i,
    {
        let c = (i + off) % SCHED_MAX_CPUS;
        if (avail & (1u64 << (c as u64))) != 0 {
            let cap = if caps[c] > 0 { caps[c] } else { 1u32 };
            let util_c = if cpu_utils[c] > cap { cap } else { cpu_utils[c] };
            let spare_limit = (cap as u64) + (cap as u64) / 5u64;
            let fits_spare = (loads[c] == 0) || ((util_c as u64) + (eff_util as u64) <= spare_limit);
            if cap >= req_cap && fits_spare {
                let raw_cl = cluster_of[c];
                let cl_idx = if raw_cl < n_clusters && raw_cl < EM_MAX_CLUSTERS { raw_cl } else { 0usize };
                let cl = &clusters[cl_idx];
                let cand_u0 = util_c.saturating_add(eff_util);
                let cand_u = if cand_u0 > cap { cap } else { cand_u0 };
                let req_opp_u = if cand_u > eff_util { cand_u } else { eff_util };
                let opp_idx = if cl.n_opps >= 1 && cl.n_opps <= EM_MAX_OPPS {
                    em_opp_for_util(cl, req_opp_u)
                } else {
                    0usize
                };
                let opp = &cl.opps[opp_idx];
                let opp_cap = if opp.cap > 0 { opp.cap as u64 } else { cap as u64 };
                let eu_weight = if eff_util > 0 { eff_util as u64 } else { 64u64 };
                let delta_e = opp.power_mw.saturating_mul(eu_weight).saturating_mul(1024u64) / opp_cap;
                let load_tie = (loads[c] as u64).saturating_mul(4000u64);
                let score = delta_e.saturating_add(load_tie);
                let better = match best_eas {
                    None => true,
                    Some(be) => score < best_energy || (score == best_energy && c == last && be != last),
                };
                if better {
                    best_eas = Some(c);
                    best_energy = score;
                }
            }
        }
        i += 1;
    }
    if let Some(c) = best_eas {
        return c;
    }

    // Pass 2: high demand / overutilized fallback — prefer `caps[c] >= req_cap` first, else highest-cap lowest normalized load.
    let mut best_fit_cap: Option<usize> = None;
    let mut best_fit_score: u64 = u64::MAX;
    let mut best_any: usize = fallback;
    let mut best_any_score: u64 = u64::MAX;
    let mut found_any = false;
    i = 0;
    while i < SCHED_MAX_CPUS
        invariant
            0 <= i <= SCHED_MAX_CPUS,
            off < SCHED_MAX_CPUS,
            best_fit_cap.is_some() ==> best_fit_cap.unwrap() < SCHED_MAX_CPUS,
            best_any < SCHED_MAX_CPUS,
        decreases SCHED_MAX_CPUS - i,
    {
        let c = (i + off) % SCHED_MAX_CPUS;
        if (avail & (1u64 << (c as u64))) != 0 {
            let cap = if caps[c] > 0 { caps[c] as u64 } else { 1u64 };
            let norm_load = (loads[c] as u64).saturating_mul(1_048_576u64) / cap;
            if caps[c] >= req_cap {
                let better_fit = match best_fit_cap {
                    None => true,
                    Some(bf) => norm_load < best_fit_score || (norm_load == best_fit_score && c == last && bf != last),
                };
                if better_fit {
                    best_fit_cap = Some(c);
                    best_fit_score = norm_load;
                }
            }
            if !found_any || norm_load < best_any_score || (norm_load == best_any_score && c == last) {
                found_any = true;
                best_any = c;
                best_any_score = norm_load;
            }
        }
        i += 1;
    }
    match best_fit_cap {
        Some(c) => c,
        None => best_any,
    }
}

/// Per-session ADPF frame-timing PID boost state.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AdpfHintState {
    pub target_ns: u64,
    pub integral_err_ns: i64,
    pub prev_err_ns: i64,
    pub boost_uclamp_min: u32,
    pub deadline_misses: u64,
    pub frames_reported: u64,
}

impl AdpfHintState {
    pub const fn new(target_ns: u64) -> (s: Self) {
        AdpfHintState {
            target_ns,
            integral_err_ns: 0,
            prev_err_ns: 0,
            boost_uclamp_min: 0,
            deadline_misses: 0,
            frames_reported: 0,
        }
    }
}

/// Fixed-point PID frame-hint controller: raises `boost_uclamp_min` on overrun, decays when meeting budget.
pub fn adpf_report_actual_duration(
    st: AdpfHintState,
    actual_ns: u64,
    target_ns: u64,
    rt_ceiling_min: u32,
) -> (next: AdpfHintState)
    ensures
        next.boost_uclamp_min <= UCLAMP_MAX_VAL,
        next.frames_reported == st.frames_reported.saturating_add(1),
{
    let tgt = if target_ns == 0 { 16_666_667u64 } else { target_ns };
    let tgt_c: i64 = if tgt > 1_000_000_000u64 { 1_000_000_000i64 } else { tgt as i64 };
    let act_c: i64 = if actual_ns > 1_000_000_000u64 { 1_000_000_000i64 } else { actual_ns as i64 };
    let err: i64 = act_c - tgt_c;
    let max_i: i64 = tgt_c * 4i64;
    let raw_i: i64 = i64_sat_add(st.integral_err_ns, err);
    let new_i: i64 = if raw_i > max_i {
        max_i
    } else if raw_i < -max_i {
        -max_i
    } else {
        raw_i
    };
    let prev_err_c: i64 = if st.prev_err_ns > 1_000_000_000i64 {
        1_000_000_000i64
    } else if st.prev_err_ns < -1_000_000_000i64 {
        -1_000_000_000i64
    } else {
        st.prev_err_ns
    };
    let deriv: i64 = err - prev_err_c;
    let pid_num: i128 = (err as i128) * 384i128 + (new_i as i128) * 96i128 + (deriv as i128) * 64i128;
    let pid_q: i128 = pid_num / (tgt_c as i128);
    let pid_delta: i64 = if pid_q > 4096i128 {
        4096i64
    } else if pid_q < -4096i128 {
        -4096i64
    } else {
        pid_q as i64
    };
    let floor_ceil = if rt_ceiling_min > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { rt_ceiling_min };
    let step: i64 = if err > 0 {
        if pid_delta < 64i64 { 64i64 } else { pid_delta }
    } else {
        if pid_delta > -32i64 { -32i64 } else { pid_delta }
    };
    let cur_b = if st.boost_uclamp_min > UCLAMP_MAX_VAL {
        UCLAMP_MAX_VAL as i64
    } else {
        st.boost_uclamp_min as i64
    };
    let raw_b = cur_b + step;
    let clamped_b: u32 = if raw_b <= 0i64 {
        0u32
    } else if raw_b >= (UCLAMP_MAX_VAL as i64) {
        UCLAMP_MAX_VAL
    } else {
        raw_b as u32
    };
    let new_boost = if err > 0 && clamped_b < floor_ceil {
        floor_ceil
    } else {
        clamped_b
    };
    let misses = if actual_ns > tgt {
        st.deadline_misses.saturating_add(1)
    } else {
        st.deadline_misses
    };
    AdpfHintState {
        target_ns: tgt,
        integral_err_ns: new_i,
        prev_err_ns: err,
        boost_uclamp_min: new_boost,
        deadline_misses: misses,
        frames_reported: st.frames_reported.saturating_add(1),
    }
}

/// Convert UI refresh target `(fps, duty_pct)` to verified `SCHED_DEADLINE` `(runtime_ns, deadline_ns, period_ns)`.
pub const fn adpf_deadline_params_for_fps(fps: u32, duty_pct: u32) -> (params: (u64, u64, u64))
    ensures
        spec_dl_params_valid(params.0, params.1, params.2),
{
    let f: u64 = if fps == 0 {
        60u64
    } else if fps > 240u32 {
        240u64
    } else {
        fps as u64
    };
    let d: u64 = if duty_pct < 5u32 {
        5u64
    } else if duty_pct > 80u32 {
        80u64
    } else {
        duty_pct as u64
    };
    let period: u64 = 1_000_000_000u64 / f;
    proof {
        assert(4_166_666u64 <= period && period <= 1_000_000_000u64) by (nonlinear_arith)
            requires
                1u64 <= f <= 240u64,
                period == 1_000_000_000u64 / f;
        assert((period * d) <= 80_000_000_000int && (((period as int) * (d as int)) / 100int) <= (period as int)) by (nonlinear_arith)
            requires
                4_166_666u64 <= period <= 1_000_000_000u64,
                5u64 <= d <= 80u64;
    }
    let rt0: u64 = (period * d) / 100u64;
    let runtime: u64 = if rt0 == 0 { 1u64 } else if rt0 > period { period } else { rt0 };
    (runtime, period, period)
}

} // verus!
