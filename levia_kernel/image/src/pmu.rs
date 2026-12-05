// SPDX-License-Identifier: Apache-2.0
//! ARMv8 PMUv3 hardware performance counter driver and EL0/EL1 callchain sampler.
use alloc::string::String;
use image_io::anon::{
    perf_pmuver_supported, PERF_COUNT_HW_BRANCH_INSTRUCTIONS, PERF_COUNT_HW_BRANCH_MISSES,
    PERF_COUNT_HW_BUS_CYCLES, PERF_COUNT_HW_CACHE_MISSES, PERF_COUNT_HW_CACHE_REFERENCES,
    PERF_COUNT_HW_CPU_CYCLES, PERF_COUNT_HW_INSTRUCTIONS, PERF_COUNT_HW_REF_CPU_CYCLES,
    PERF_TYPE_HARDWARE, PERF_TYPE_HW_CACHE, PERF_TYPE_RAW,
};
use crate::percpu::MAX_CPUS;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use vfs::errno::{EACCES, EINVAL};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_PMU_SLOTS: usize = 6;
pub const PMU_SLOT_CYCLES: u8 = 31;

pub const PERF_CONTEXT_KERNEL: u64 = 0xffff_ffff_ffff_ff80u64;
pub const PERF_CONTEXT_USER: u64 = 0xffff_ffff_ffff_fe00u64;

// ARMv8 PMUv3 standard architectural / microarchitectural event codes.
pub const ARMV8_PMUV3_L1I_CACHE_REFILL: u32 = 0x01;
pub const ARMV8_PMUV3_L1D_CACHE_REFILL: u32 = 0x03;
pub const ARMV8_PMUV3_L1D_CACHE: u32 = 0x04;
pub const ARMV8_PMUV3_INST_RETIRED: u32 = 0x08;
pub const ARMV8_PMUV3_BR_MIS_PRED: u32 = 0x10;
pub const ARMV8_PMUV3_CPU_CYCLES: u32 = 0x11;
pub const ARMV8_PMUV3_BR_PRED: u32 = 0x12;
pub const ARMV8_PMUV3_L1I_CACHE: u32 = 0x14;
pub const ARMV8_PMUV3_L2D_CACHE: u32 = 0x16;
pub const ARMV8_PMUV3_L2D_CACHE_REFILL: u32 = 0x17;
pub const ARMV8_PMUV3_BUS_CYCLES: u32 = 0x1d;
pub const ARMV8_PMUV3_BR_RETIRED: u32 = 0x21;
pub const ARMV8_PMUV3_STALL_FRONTEND: u32 = 0x23;
pub const ARMV8_PMUV3_STALL_BACKEND: u32 = 0x24;

// Linux PERF_COUNT_HW_CACHE_* IDs / ops / results.
const PERF_COUNT_HW_CACHE_L1D: u64 = 0;
const PERF_COUNT_HW_CACHE_L1I: u64 = 1;
const PERF_COUNT_HW_CACHE_LL: u64 = 2;
const PERF_COUNT_HW_CACHE_BPU: u64 = 5;
const PERF_COUNT_HW_CACHE_OP_READ: u64 = 0;
const PERF_COUNT_HW_CACHE_OP_WRITE: u64 = 1;
const PERF_COUNT_HW_CACHE_RESULT_ACCESS: u64 = 0;
const PERF_COUNT_HW_CACHE_RESULT_MISS: u64 = 1;

// PMCR_EL0 / PMCCFILTR_EL0 / PMEVTYPER_EL0 filter bits.
const PMCR_E: u64 = 1 << 0;
const PMCR_P: u64 = 1 << 1;
const PMCR_C: u64 = 1 << 2;
const PMEVTYPER_EXCLUDE_EL1: u64 = 1u64 << 31;
const PMEVTYPER_EXCLUDE_EL0: u64 = 1u64 << 30;
const PMUSERENR_ALLOW: u64 = 0x0d; // EN | CR | ER

exec static PMU_SUPPORTED: AtomicBoolCell = AtomicBoolCell::new(false);
exec static PMU_NUM_COUNTERS: AtomicU32Cell = AtomicU32Cell::new(0);
exec static PMU_USER_ENABLED: AtomicBoolCell = AtomicBoolCell::new(false);
exec static ACTIVE_SLOTS: AtomicU32Cell = AtomicU32Cell::new(0);
exec static PMI_OVERFLOWS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static TIMER_SAMPLES: AtomicU64Cell = AtomicU64Cell::new(0);
exec static CTX_SWITCHES: AtomicU64Cell = AtomicU64Cell::new(0);

exec static SLOT_USED: [AtomicU32Cell; MAX_PMU_SLOTS] = [
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
];
exec static SLOT_EVTYPE: [AtomicU64Cell; MAX_PMU_SLOTS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static SLOT_SHADOW: [AtomicU64Cell; MAX_PMU_SLOTS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static SLOT_ACTIVE_TID: [AtomicU64Cell; MAX_PMU_SLOTS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

exec static LAST_EL0_PC: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static LAST_EL0_FP: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static LAST_EL0_LR: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

/// Map Linux perf `(type, config)` to an ARMv8 PMUv3 event code.
pub const fn perf_config_to_armv8_event(ty: u32, config: u64) -> Option<u32> {
    if ty == PERF_TYPE_HARDWARE {
        match config {
            PERF_COUNT_HW_CPU_CYCLES | PERF_COUNT_HW_REF_CPU_CYCLES => Some(ARMV8_PMUV3_CPU_CYCLES),
            PERF_COUNT_HW_INSTRUCTIONS => Some(ARMV8_PMUV3_INST_RETIRED),
            PERF_COUNT_HW_CACHE_REFERENCES => Some(ARMV8_PMUV3_L1D_CACHE),
            PERF_COUNT_HW_CACHE_MISSES => Some(ARMV8_PMUV3_L1D_CACHE_REFILL),
            PERF_COUNT_HW_BRANCH_INSTRUCTIONS => Some(ARMV8_PMUV3_BR_RETIRED),
            PERF_COUNT_HW_BRANCH_MISSES => Some(ARMV8_PMUV3_BR_MIS_PRED),
            PERF_COUNT_HW_BUS_CYCLES => Some(ARMV8_PMUV3_BUS_CYCLES),
            7 => Some(ARMV8_PMUV3_STALL_FRONTEND),
            8 => Some(ARMV8_PMUV3_STALL_BACKEND),
            _ => None,
        }
    } else if ty == PERF_TYPE_HW_CACHE {
        let cid = config & 0xff;
        let op = (config >> 8) & 0xff;
        let res = (config >> 16) & 0xff;
        if (op != PERF_COUNT_HW_CACHE_OP_READ && op != PERF_COUNT_HW_CACHE_OP_WRITE)
            || (res != PERF_COUNT_HW_CACHE_RESULT_ACCESS && res != PERF_COUNT_HW_CACHE_RESULT_MISS)
        {
            return None;
        }
        match cid {
            PERF_COUNT_HW_CACHE_L1D => Some(if res == PERF_COUNT_HW_CACHE_RESULT_MISS {
                ARMV8_PMUV3_L1D_CACHE_REFILL
            } else {
                ARMV8_PMUV3_L1D_CACHE
            }),
            PERF_COUNT_HW_CACHE_L1I => Some(if res == PERF_COUNT_HW_CACHE_RESULT_MISS {
                ARMV8_PMUV3_L1I_CACHE_REFILL
            } else {
                ARMV8_PMUV3_L1I_CACHE
            }),
            PERF_COUNT_HW_CACHE_LL => Some(if res == PERF_COUNT_HW_CACHE_RESULT_MISS {
                ARMV8_PMUV3_L2D_CACHE_REFILL
            } else {
                ARMV8_PMUV3_L2D_CACHE
            }),
            PERF_COUNT_HW_CACHE_BPU => Some(if res == PERF_COUNT_HW_CACHE_RESULT_MISS {
                ARMV8_PMUV3_BR_MIS_PRED
            } else {
                ARMV8_PMUV3_BR_PRED
            }),
            _ => None,
        }
    } else if ty == PERF_TYPE_RAW {
        #[verifier::truncate]
        let code = (config & 0xffffu64) as u32;
        Some(code)
    } else {
        None
    }
}

pub const fn encode_pmu_typer(ev_code: u32, exclude_kernel: bool, exclude_user: bool) -> (v: u64) {
    let mut v = (ev_code as u64) & 0xffffu64;
    if exclude_kernel {
        v |= PMEVTYPER_EXCLUDE_EL1;
    }
    if exclude_user {
        v |= PMEVTYPER_EXCLUDE_EL0;
    }
    v
}

/// Probe and enable ARMv8 PMUv3 on the current CPU.
pub fn init_cpu() {
    let dfr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Dfr0El1, 0);
    if !perf_pmuver_supported(dfr0) {
        return;
    }
    let pmcr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmcrEl0, 0);
    let raw_n = ((pmcr >> 11) & 0x1f) as usize;
    let n = if raw_n > MAX_PMU_SLOTS { MAX_PMU_SLOTS } else { raw_n };
    PMU_SUPPORTED.store(true);
    let _ = PMU_NUM_COUNTERS.fetch_max(n as u32);
    // Reset all event counters + cycle counter, enable PMU, enable CCNT.
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcrEl0, pmcr | PMCR_E | PMCR_P | PMCR_C);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmovsclrEl0, 0xffff_ffff);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcntensetEl0, 1u64 << 31);
    let user_val = if PMU_USER_ENABLED.load() { PMUSERENR_ALLOW } else { 0u64 };
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmuserenrEl0, user_val);
}

pub fn pmu_num_counters() -> usize {
    PMU_NUM_COUNTERS.load_relaxed() as usize
}

pub fn set_user_access(en: bool) {
    PMU_USER_ENABLED.store(en);
    if !PMU_SUPPORTED.load() {
        return;
    }
    let val = if en { PMUSERENR_ALLOW } else { 0u64 };
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmuserenrEl0, val);
}

/// Allocate and program a PMUv3 slot (`31` = PMCCNTR_EL0, `0..6` = PMEVCNTR<n>_EL0).
pub fn alloc_hw_slot(ty: u32, config: u64, exclude_kernel: bool, exclude_user: bool, target_tid: u64) -> Option<u8> {
    if !PMU_SUPPORTED.load() {
        return None;
    }
    if ty == PERF_TYPE_HARDWARE && (config == PERF_COUNT_HW_CPU_CYCLES || config == PERF_COUNT_HW_REF_CPU_CYCLES) {
        let mut filt = 0u64;
        if exclude_kernel {
            filt |= PMEVTYPER_EXCLUDE_EL1;
        }
        if exclude_user {
            filt |= PMEVTYPER_EXCLUDE_EL0;
        }
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmccfiltrEl0, filt);
        let en = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmcntensetEl0, 0);
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcntensetEl0, en | (1u64 << 31));
        return Some(PMU_SLOT_CYCLES);
    }
    let ev_code = perf_config_to_armv8_event(ty, config)?;
    let nc = pmu_num_counters().min(MAX_PMU_SLOTS);
    let mut i: usize = 0;
    while i < nc
        invariant 0 <= i <= nc <= MAX_PMU_SLOTS,
        decreases nc - i,
    {
        if SLOT_USED[i].compare_exchange(0, 1).is_ok() {
            let typer = encode_pmu_typer(ev_code, exclude_kernel, exclude_user);
            SLOT_EVTYPE[i].store(typer);
            SLOT_SHADOW[i].store(0);
            SLOT_ACTIVE_TID[i].store(target_tid);
            let _ = ACTIVE_SLOTS.fetch_add(1);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmselrEl0, i as u64);
            crate::sysreg::isb();
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmxevtyperEl0, typer);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmxevcntrEl0, 0);
            crate::sysreg::isb();
            let en = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmcntensetEl0, 0);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcntensetEl0, en | (1u64 << (i as u64)));
            crate::sysreg::isb();
            return Some(i as u8);
        }
        i += 1;
    }
    None
}

pub fn release_hw_slot(slot: u8) {
    if slot == PMU_SLOT_CYCLES {
        return;
    }
    let idx = slot as usize;
    if idx >= MAX_PMU_SLOTS {
        return;
    }
    if PMU_SUPPORTED.load() {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcntenclrEl0, 1u64 << (idx as u64));
    }
    SLOT_EVTYPE[idx].store(0);
    SLOT_ACTIVE_TID[idx].store(0);
    SLOT_SHADOW[idx].store(0);
    if SLOT_USED[idx].swap(0) != 0 {
        let _ = ACTIVE_SLOTS.fetch_sub(1);
    }
}

pub fn read_hw_slot(slot: u8) -> u64 {
    if !PMU_SUPPORTED.load() {
        return crate::clock::counter().saturating_mul(16);
    }
    if slot == PMU_SLOT_CYCLES {
        return crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmccntrEl0, 0);
    }
    let idx = slot as usize;
    if idx >= MAX_PMU_SLOTS || idx >= pmu_num_counters() {
        return 0;
    }
    let f = crate::sysreg::irq_save();
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmselrEl0, idx as u64);
    crate::sysreg::isb();
    let val = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmxevcntrEl0, 0);
    crate::sysreg::irq_restore(f);
    SLOT_SHADOW[idx].load_relaxed().saturating_add(val)
}

/// Zero-cost when no hardware PMU event slot is active; otherwise tracks task PMU residency.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn on_context_switch(prev_tid: u64, next_tid: u64) {
    if ACTIVE_SLOTS.load_relaxed() == 0 || !PMU_SUPPORTED.load_relaxed() {
        return;
    }
    let nc = pmu_num_counters().min(MAX_PMU_SLOTS);
    let mut i: usize = 0;
    while i < nc
        invariant 0 <= i <= nc <= MAX_PMU_SLOTS,
        decreases nc - i,
    {
        if SLOT_USED[i].load_relaxed() != 0 {
            let tid = SLOT_ACTIVE_TID[i].load_relaxed();
            if tid != 0 && tid == prev_tid {
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcntenclrEl0, 1u64 << (i as u64));
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmselrEl0, i as u64);
                let hw = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmxevcntrEl0, 0);
                let _ = SLOT_SHADOW[i].fetch_add(hw);
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmxevcntrEl0, 0);
            } else if tid == 0 || tid == next_tid {
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmselrEl0, i as u64);
                crate::sysreg::isb();
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmxevtyperEl0, SLOT_EVTYPE[i].load_relaxed());
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmcntensetEl0, 1u64 << (i as u64));
            }
        }
        i += 1;
    }
    let _ = CTX_SWITCHES.fetch_add(1);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn note_el0_irq_regs(cpu: usize, pc: u64, fp: u64, lr: u64) {
    if !crate::anon::perf_sampling_active() || cpu >= MAX_CPUS {
        return;
    }
    LAST_EL0_PC[cpu].store_relaxed(pc);
    LAST_EL0_FP[cpu].store_relaxed(fp);
    LAST_EL0_LR[cpu].store_relaxed(lr);
}

pub fn capture_callchain(from_el0: bool, ip: u64, fp: u64, lr: u64, out: &mut [u64; 32]) -> (n: usize)
    ensures n <= 32usize,
{
    let mut n: usize = 0;
    if !from_el0 {
        out[n] = PERF_CONTEXT_KERNEL;
        n += 1;
        out[n] = ip;
        n += 1;
        if lr != 0 && lr != ip {
            out[n] = lr;
            n += 1;
        }
        if let Some(t) = crate::sched::try_current() {
            let stack_base = t.stack_base();
            if stack_base != 0 {
                let stack_top = stack_base.wrapping_add(crate::sched::STACK_SIZE as u64);
                let mut cur_fp = fp;
                let mut steps: usize = 0;
                while steps < 12 && n < 16 && cur_fp >= stack_base && cur_fp.saturating_add(16) <= stack_top && (cur_fp & 7) == 0
                    invariant
                        0 <= steps <= 12,
                        n <= 16,
                    decreases 12usize - steps,
                {
                    let (next_fp, ret_lr) = crate::module::arch_exec_op(
                        crate::module::ArchExecOp::TraceReadFpPair,
                        cur_fp,
                        0,
                        0,
                        &mut [],
                        &[],
                    );
                    if ret_lr != 0 {
                        out[n] = ret_lr;
                        n += 1;
                    }
                    if next_fp <= cur_fp || next_fp.saturating_add(16) > stack_top {
                        break;
                    }
                    cur_fp = next_fp;
                    steps += 1;
                }
            }
        }
    } else if n < 30 {
        out[n] = PERF_CONTEXT_USER;
        n += 1;
        out[n] = ip;
        n += 1;
        if lr != 0 && lr != ip && n < 32 {
            out[n] = lr;
            n += 1;
        }
        let mut cur_fp = fp;
        let mut steps: usize = 0;
        let user_lim: u64 = 0x0000_8000_0000_0000u64;
        while steps < 14 && n < 32 && cur_fp >= 0x1000u64 && cur_fp < user_lim && (cur_fp & 7) == 0
            invariant
                0 <= steps <= 14,
                n <= 32,
            decreases 14usize - steps,
        {
            let mut raw = [0u8; 16];
            if crate::uaccess::copy_from_user(&mut raw, cur_fp).is_err() {
                break;
            }
            let next_fp = vfs::vops::u64_from_le([raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7]]);
            let ret_lr = vfs::vops::u64_from_le([raw[8], raw[9], raw[10], raw[11], raw[12], raw[13], raw[14], raw[15]]);
            if ret_lr != 0 && n < 32 {
                out[n] = ret_lr;
                n += 1;
            }
            if next_fp <= cur_fp || next_fp >= user_lim {
                break;
            }
            cur_fp = next_fp;
            steps += 1;
        }
    }
    n
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn handle_pmi_or_tick(cpu: usize, from_tick: bool) {
    if PMU_SUPPORTED.load_relaxed() && ACTIVE_SLOTS.load_relaxed() != 0 {
        let ov = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadPmovsclrEl0, 0);
        if (ov & 0x8000_003fu64) != 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WritePmovsclrEl0, ov);
            let _ = PMI_OVERFLOWS.fetch_add(1);
        }
    }
    if !from_tick || !crate::anon::perf_sampling_active() {
        return;
    }
    let _ = TIMER_SAMPLES.fetch_add(1);
    let in_el0 = if cpu < MAX_CPUS {
        !crate::sched::CPUS.on(cpu).in_el1_irq.load_relaxed()
    } else {
        false
    };
    let (ip, fp, lr) = if in_el0 && cpu < MAX_CPUS {
        (LAST_EL0_PC[cpu].load_relaxed(), LAST_EL0_FP[cpu].load_relaxed(), LAST_EL0_LR[cpu].load_relaxed())
    } else {
        (
            crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCurrentPc, 0),
            crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFp, 0),
            0u64,
        )
    };
    let mut chain = [0u64; 32];
    let nchain = capture_callchain(in_el0, ip, fp, lr, &mut chain);
    crate::anon::perf_on_sample_tick(cpu, ip, &chain[..nchain]);
}

pub fn proc_pmu_summary() -> String {
    let mut s = String::from("pmu_supported:\t");
    vfs::vops::push_dec_u64(&mut s, if PMU_SUPPORTED.load() { 1 } else { 0 });
    s.push_str("\npmu_counters:\t");
    vfs::vops::push_dec_u64(&mut s, pmu_num_counters() as u64);
    s.push_str("\npmuserenr_el0:\t");
    vfs::vops::push_dec_u64(&mut s, if PMU_USER_ENABLED.load() { 1 } else { 0 });
    s.push_str("\nactive_slots:\t");
    vfs::vops::push_dec_u64(&mut s, ACTIVE_SLOTS.load() as u64);
    s.push_str("\npmi_overflows:\t");
    vfs::vops::push_dec_u64(&mut s, PMI_OVERFLOWS.load());
    s.push_str("\ntimer_samples:\t");
    vfs::vops::push_dec_u64(&mut s, TIMER_SAMPLES.load());
    s.push_str("\npmu_ctx_switches:\t");
    vfs::vops::push_dec_u64(&mut s, CTX_SWITCHES.load());
    s.push_str("\nslots:\n");
    let nc = pmu_num_counters().min(MAX_PMU_SLOTS);
    let mut i: usize = 0;
    while i < nc
        invariant 0 <= i <= nc <= MAX_PMU_SLOTS,
        decreases nc - i,
    {
        s.push_str("  slot");
        vfs::vops::push_dec_u64(&mut s, i as u64);
        s.push_str(" used=");
        vfs::vops::push_dec_u64(&mut s, SLOT_USED[i].load() as u64);
        s.push_str(" evtype=0x");
        vfs::vops::push_hex_u64(&mut s, SLOT_EVTYPE[i].load());
        s.push_str(" shadow=");
        vfs::vops::push_dec_u64(&mut s, SLOT_SHADOW[i].load());
        s.push('\n');
        i += 1;
    }
    s
}

pub fn proc_pmu_write(b: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EACCES);
    }
    let trimmed = vfs::vops::bytes_trim(b);
    if vfs::vops::bytes_starts_with(trimmed, b"user=1") || vfs::vops::bytes_starts_with(trimmed, b"1") {
        set_user_access(true);
        Ok(b.len())
    } else if vfs::vops::bytes_starts_with(trimmed, b"user=0") || vfs::vops::bytes_starts_with(trimmed, b"0") {
        set_user_access(false);
        Ok(b.len())
    } else {
        Err(EINVAL)
    }
}

} // verus!
