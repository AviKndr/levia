// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-CPU data. The CPU's logical number lives in TPIDR_EL1 -- the register
//! arm64 Linux uses for its per-CPU offset -- set once on each CPU before it
//! runs anything else, so `this_cpu()` is one `mrs`.
//!
//! `PerCpu<T>` is an array indexed by that number. A reference into it is
//! only meaningful while the task cannot migrate, so `this()` is for code
//! that has preemption or interrupts off, or that only reads a field whose
//! staleness is harmless; `on(cpu)` names a CPU explicitly.
use crate::sysreg::{read_mpidr, read_tpidr_el1, write_tpidr_el1};
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_CPUS: usize = 8;
pub const MPIDR_AFF_MASK: u64 = 0xff_00ff_ffff;

pub fn mask_mpidr_aff(raw_mpidr: u64) -> (aff: u64)
    ensures
        (aff & !MPIDR_AFF_MASK) == 0u64,
{
    let aff = raw_mpidr & MPIDR_AFF_MASK;
    proof {
        assert((aff & !0xff_00ff_ffffu64) == 0u64) by (bit_vector)
            requires aff == (raw_mpidr & 0xff_00ff_ffffu64);
    }
    aff
}

pub fn pack_mpidr_aff(aff3: u8, aff2: u8, aff1: u8, aff0: u8) -> (mpidr: u64)
    ensures
        (mpidr & !MPIDR_AFF_MASK) == 0u64,
        (mpidr & 0xffu64) == aff0 as u64,
        ((mpidr >> 8u64) & 0xffu64) == aff1 as u64,
        ((mpidr >> 16u64) & 0xffu64) == aff2 as u64,
        ((mpidr >> 32u64) & 0xffu64) == aff3 as u64,
{
    let mpidr = ((aff3 as u64) << 32)
        | ((aff2 as u64) << 16)
        | ((aff1 as u64) << 8)
        | (aff0 as u64);
    proof {
        assert(((mpidr & !0xff_00ff_ffffu64) == 0u64)
            && ((mpidr & 0xffu64) == (aff0 as u64))
            && (((mpidr >> 8u64) & 0xffu64) == (aff1 as u64))
            && (((mpidr >> 16u64) & 0xffu64) == (aff2 as u64))
            && (((mpidr >> 32u64) & 0xffu64) == (aff3 as u64))) by (bit_vector)
            requires mpidr == (((aff3 as u64) << 32u64)
                | ((aff2 as u64) << 16u64)
                | ((aff1 as u64) << 8u64)
                | (aff0 as u64));
    }
    mpidr
}

pub fn unpack_mpidr_aff(mpidr: u64) -> (affs: (u8, u8, u8, u8))
    ensures
        (((affs.0 as u64) << 32u64)
            | ((affs.1 as u64) << 16u64)
            | ((affs.2 as u64) << 8u64)
            | (affs.3 as u64)) == (mpidr & MPIDR_AFF_MASK),
{
    let aff3 = ((mpidr >> 32) & 0xff) as u8;
    let aff2 = ((mpidr >> 16) & 0xff) as u8;
    let aff1 = ((mpidr >> 8) & 0xff) as u8;
    let aff0 = (mpidr & 0xff) as u8;
    proof {
        assert(((((aff3 as u64) << 32u64)
            | ((aff2 as u64) << 16u64)
            | ((aff1 as u64) << 8u64)
            | (aff0 as u64))) == (mpidr & 0xff_00ff_ffffu64)) by (bit_vector)
            requires
                aff3 == ((mpidr >> 32u64) & 0xffu64) as u8,
                aff2 == ((mpidr >> 16u64) & 0xffu64) as u8,
                aff1 == ((mpidr >> 8u64) & 0xffu64) as u8,
                aff0 == (mpidr & 0xffu64) as u8;
    }
    (aff3, aff2, aff1, aff0)
}

pub open spec fn spec_valid_cpu(cpu: usize) -> bool {
    cpu < MAX_CPUS
}

pub const fn is_valid_cpu(cpu: usize) -> (ok: bool)
    ensures
        ok <==> spec_valid_cpu(cpu),
{
    cpu < MAX_CPUS
}

pub fn clamp_cpu_id(raw_tpidr: u64) -> (cpu: usize)
    ensures
        cpu < MAX_CPUS,
        raw_tpidr < MAX_CPUS as u64 ==> cpu as u64 == raw_tpidr,
        raw_tpidr >= MAX_CPUS as u64 ==> cpu == 0usize,
{
    if raw_tpidr < MAX_CPUS as u64 {
        raw_tpidr as usize
    } else {
        0
    }
}

pub fn checked_cpu_id(cpu: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> cpu < MAX_CPUS,
        res.is_some() ==> res.unwrap() == cpu && res.unwrap() < MAX_CPUS,
{
    if cpu < MAX_CPUS {
        Some(cpu)
    } else {
        None
    }
}

#[inline(always)]
pub fn this_cpu() -> (cpu: usize)
    ensures
        cpu < MAX_CPUS,
{
    clamp_cpu_id(read_tpidr_el1())
}

pub fn set_this_cpu(cpu: usize) {
    write_tpidr_el1(cpu as u64);
}

#[repr(align(128))]
#[verifier::reject_recursive_types_in_ground_variants(T)]
struct PerCpuSlot<T> {
    val: T,
}

#[verifier::reject_recursive_types_in_ground_variants(T)]
pub struct PerCpu<T> {
    v: [PerCpuSlot<T>; MAX_CPUS],
}

impl<T> PerCpu<T> {
    pub const fn new(
        v0: T,
        v1: T,
        v2: T,
        v3: T,
        v4: T,
        v5: T,
        v6: T,
        v7: T,
    ) -> PerCpu<T> {
        PerCpu {
            v: [
                PerCpuSlot { val: v0 },
                PerCpuSlot { val: v1 },
                PerCpuSlot { val: v2 },
                PerCpuSlot { val: v3 },
                PerCpuSlot { val: v4 },
                PerCpuSlot { val: v5 },
                PerCpuSlot { val: v6 },
                PerCpuSlot { val: v7 },
            ],
        }
    }

    #[inline(always)]
    pub fn this(&self) -> &T {
        &self.v[this_cpu()].val
    }

    #[inline(always)]
    pub fn on(&self, cpu: usize) -> &T {
        match checked_cpu_id(cpu) {
            Some(c) => &self.v[c].val,
            None => &self.v[0].val,
        }
    }
}

/// MPIDR affinity of each logical CPU; 0 is the boot CPU.
pub exec static MPIDR: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
    AtomicU64Cell::new(u64::MAX),
];
pub exec static POSSIBLE: AtomicUsizeCell = AtomicUsizeCell::new(1);

/// Normalized per-CPU compute capacity (`1..=1024`, default `1024` = symmetric).
/// Populated from DT `capacity-dmips-mhz` for big.LITTLE / Apple P+E / Snapdragon 8 Elite Prime+Perf.
pub exec static CPU_CAPACITY: [AtomicU32Cell; MAX_CPUS] = [
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
    AtomicU32Cell::new(1024),
];
pub exec static IS_ASYMMETRIC_CPU: AtomicBoolCell = AtomicBoolCell::new(false);

pub fn cpu_capacity(cpu: usize) -> u32 {
    match checked_cpu_id(cpu) {
        Some(c) => CPU_CAPACITY[c].load_relaxed(),
        None => 1024,
    }
}

pub fn is_asymmetric_cpu() -> bool {
    IS_ASYMMETRIC_CPU.load_relaxed()
}

pub fn set_cpu_capacities(caps: &[u32; MAX_CPUS], asymmetric: bool) {
    let mut i: usize = 0;
    while i < MAX_CPUS
        invariant 0 <= i <= MAX_CPUS,
        decreases MAX_CPUS - i,
    {
        CPU_CAPACITY[i].store(caps[i]);
        i += 1;
    }
    IS_ASYMMETRIC_CPU.store(asymmetric);
}

pub fn possible() -> usize {
    POSSIBLE.load()
}

pub fn current_mpidr() -> u64 {
    let _ = read_mpidr;
    MPIDR[this_cpu()].load()
}

} // verus!

// SAFETY: each element is used by its own CPU, or through T's own
// synchronisation (atomics, locks) when another CPU touches it.
unsafe impl<T: Send> Sync for PerCpu<T> {}
