// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Secondary CPUs: find them in the device tree, start them through PSCI,
//! and bring each to the same state the boot CPU reached -- MMU on with the
//! same tables, vectors installed, its own stack, its GIC interface and timer
//! up. Compare arch/arm64/kernel/smp.c (`__cpu_up`, `secondary_start_kernel`)
//! and head.S (`secondary_entry`).
//!
//! A starting CPU has its MMU off, so every load it makes goes to memory,
//! not to the boot CPU's cache. Everything it needs before the MMU is on is
//! therefore in one block, `BOOT`, that the boot CPU cleans to the point of
//! coherency before issuing CPU_ON -- the job `dcache_clean_poc` does for
//! `secondary_data` in the C.
extern crate alloc;
use crate::console::KLine;
use crate::percpu::{is_valid_cpu, this_cpu, MAX_CPUS};
pub use crate::percpu::{
    current_mpidr, mask_mpidr_aff, possible, MPIDR, POSSIBLE,
};
use crate::psci;
use alloc::boxed::Box;
use alloc::sync::Arc;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::vops::{bytes_eq, bytes_starts_with};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[allow(dead_code)]
pub const CACHE_LINE_SIZE: u64 = 64;

pub fn smp_cpu_bit(cpu: usize) -> (bit: Option<u64>)
    ensures
        bit.is_some() <==> cpu < MAX_CPUS,
        bit.is_some() ==> (bit.unwrap() == (1u64 << (cpu as u64)) && bit.unwrap() != 0u64 && (bit.unwrap() & !0xffu64) == 0u64),
{
    if is_valid_cpu(cpu) {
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

pub fn is_cpu_online_mask(mask: u64, cpu: usize) -> (online: bool)
    ensures
        cpu >= MAX_CPUS ==> !online,
        cpu < MAX_CPUS ==> (online <==> ((mask & (1u64 << (cpu as u64))) != 0u64)),
{
    match smp_cpu_bit(cpu) {
        Some(b) => (mask & b) != 0,
        None => false,
    }
}

pub fn count_online_mask(mask: u64) -> (cnt: usize)
    ensures
        cnt <= MAX_CPUS,
{
    let mut cnt: usize = 0;
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant
            0 <= c <= MAX_CPUS,
            cnt <= c,
        decreases MAX_CPUS - c,
    {
        if is_cpu_online_mask(mask, c) {
            cnt += 1;
        }
        c += 1;
    }
    cnt
}

pub fn should_add_secondary_cpu(aff: u64, me: u64, n: usize) -> (add: bool)
    ensures
        add <==> (aff != me && n < MAX_CPUS),
{
    aff != me && is_valid_cpu(n)
}

pub fn cache_line_align_down(addr: u64) -> (aligned: u64)
    ensures
        aligned <= addr,
        (aligned & 63u64) == 0u64,
        addr - aligned < CACHE_LINE_SIZE,
{
    let a = addr & !63;
    proof {
        assert((a <= addr) && ((a & 63u64) == 0u64) && (addr - a < 64u64)) by (bit_vector)
            requires a == (addr & !63u64);
    }
    a
}

pub fn encode_last_cpu_on(aff_before: i64, ret: i64) -> (packed: u64) {
    ((aff_before as u64) << 32) | (ret as u32 as u64)
}

/// Bit n: CPU n is online. Set by the CPU itself when it has finished coming up.
pub exec static ONLINE: AtomicU64Cell = AtomicU64Cell::new(1);

/// Read the CPUs the firmware describes (and optional DT `capacity-dmips-mhz` for
/// big.LITTLE / Apple P+E / Snapdragon 8 Elite Prime+Perf). Logical 0 is the one we are on.
pub fn enumerate(fdt: &dt::Fdt) -> usize {
    let me = mask_mpidr_aff(crate::sysreg::read_mpidr());
    MPIDR[0].store(me);
    let mut raw_caps = [0u32; MAX_CPUS];
    let mut n: usize = 1;
    let mut it = fdt.nodes();
    while let Some(node) = it.next_node()
        invariant
            it.spec_fdt() == *fdt,
            it.spec_wf(),
            1 <= n && n <= MAX_CPUS,
        decreases fdt.spec_structs_len() - it.spec_pos(),
    {
        if !bytes_starts_with(node.name(), &b"cpu@"[..]) {
            continue;
        }
        let is_cpu = match fdt.prop(node, "device_type") {
            Some(p) => match p.as_cstr_bytes() {
                Some(b) => bytes_eq(b, &b"cpu"[..]),
                None => false,
            },
            None => false,
        };
        if !is_cpu {
            continue;
        }
        let reg = match fdt.prop(node, "reg") {
            Some(p) => match p.first_u32() {
                Some(r) => r,
                None => continue,
            },
            None => continue,
        };
        let cap = match fdt.prop(node, "capacity-dmips-mhz") {
            Some(p) => match p.first_u32() {
                Some(v) => v,
                None => 0u32,
            },
            None => 0u32,
        };
        let aff = reg as u64;
        if aff == me {
            raw_caps[0] = cap;
            continue;
        }
        if !should_add_secondary_cpu(aff, me, n) || n >= MAX_CPUS {
            continue;
        }
        MPIDR[n].store(aff);
        raw_caps[n] = cap;
        n += 1;
    }
    let (norm_caps, asym) = crate::sched::normalize_cpu_capacities(&raw_caps, n);
    crate::percpu::set_cpu_capacities(&norm_caps, asym);
    // Discover explicit DT `/cpus/idle-states` (`compatible = "arm,idle-state"`) retention param
    // for real SoC PSCI standby (e.g. Snapdragon 8 Elite); platforms without DT idle-states stay on WFI.
    let mut idle_param: u32 = 0;
    let mut iit = fdt.nodes();
    while let Some(node) = iit.next_node()
        invariant
            iit.spec_fdt() == *fdt,
            iit.spec_wf(),
        decreases fdt.spec_structs_len() - iit.spec_pos(),
    {
        if fdt.node_is_compatible(node, "arm,idle-state") {
            if let Some(p) = fdt.prop(node, "arm,psci-suspend-param") {
                if let Some(v) = p.first_u32() {
                    if v != 0 && (v & psci::PSCI_STATE_TYPE_POWERDOWN) == 0 {
                        idle_param = v;
                        break;
                    }
                }
            }
        }
    }
    psci::set_dt_idle_standby_param(idle_param);
    POSSIBLE.store(n);
    n
}

/// Record the CPUs described by ACPI MADT GICC entries. Logical 0 is this CPU.
pub fn enumerate_acpi(mpidrs: &[u64]) -> usize {
    let me = mask_mpidr_aff(crate::sysreg::read_mpidr());
    MPIDR[0].store(me);
    let mut n: usize = 1;
    let mut i: usize = 0;
    let len = mpidrs.len();
    while i < len
        invariant
            i <= len,
            len == mpidrs@.len(),
            n >= 1,
        decreases len - i,
    {
        let aff = mpidrs[i];
        if should_add_secondary_cpu(aff, me, n) && n < MAX_CPUS {
            MPIDR[n].store(aff);
            n += 1;
        }
        i += 1;
    }
    POSSIBLE.store(n);
    n
}

pub fn online_mask() -> u64 {
    ONLINE.load()
}

pub fn is_online(cpu: usize) -> bool {
    is_cpu_online_mask(online_mask(), cpu)
}

pub fn num_online() -> usize {
    count_online_mask(online_mask())
}

pub fn set_offline(cpu: usize) {
    if cpu < 64 {
        let _ = ONLINE.fetch_and(!(1u64 << cpu));
    }
}

/// IPI_CPU_STOP: park this CPU for good (panic, power-off).
#[verifier::exec_allows_no_decreases_clause]
pub fn stop_this_cpu() -> ! {
    crate::sysreg::disable_irqs();
    set_offline(this_cpu());
    loop {
        crate::sysreg::wfi();
    }
}

/// (AFFINITY_INFO before, CPU_ON's return) of the last cpu_up, for reports.
pub exec static LAST_CPU_ON: AtomicU64Cell ensures true {
    AtomicU64Cell::new(0)
}

/// Record the boot CPU's translation and vector state for secondaries.
pub fn prepare_boot_params() {
    let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::SmpPrepareBootParams);
}

/// Populate `SECONDARY_BOOT.stacks[cpu]` and clean it to PoC before waking a parked CPU.
pub fn prepare_cpu_up(cpu: usize, stack_top: u64) -> u64 {
    if !is_valid_cpu(cpu) {
        return 0;
    }
    crate::sched::arch_sched_op(crate::sched::ArchSchedOp::SmpCpuUpPrepare { cpu, stack_top })
}

/// `__cpu_up()`: give `cpu` a stack and start it; wait until it says it is
/// online. Returns false if it never did.
#[verifier::exec_allows_no_decreases_clause]
pub fn cpu_up(cpu: usize, stack_top: u64) -> bool {
    if !is_valid_cpu(cpu) {
        return false;
    }
    let mpidr = MPIDR[cpu].load();
    let entry = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::SmpCpuUpPrepare { cpu, stack_top });
    let aff_before = psci::affinity_info(mpidr);
    let ret = psci::cpu_on(mpidr, entry, cpu as u64);
    LAST_CPU_ON.store(encode_last_cpu_on(aff_before, ret));
    if ret != 0 {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: CPU");
        kl.push_dec_u64(cpu as u64);
        kl.push_str(": PSCI CPU_ON (mpidr ");
        kl.push_hex_u64(mpidr);
        kl.push_str(") failed: ");
        if ret < 0 {
            kl.push_byte(b'-');
            kl.push_dec_u64(vfs::vops::i64_wrapping_neg(ret) as u64);
        } else {
            kl.push_dec_u64(ret as u64);
        }
        kl.print_line();
        return false;
    }
    let freq = crate::sysreg::read_cntfrq();
    let start = crate::sysreg::read_cntvct();
    let timeout = freq.saturating_mul(5);
    while !is_online(cpu) {
        if crate::sysreg::read_cntvct().wrapping_sub(start) > timeout {
            let mut kl = KLine::new();
            kl.push_str("avos-rust: CPU");
            kl.push_dec_u64(cpu as u64);
            kl.push_str(": failed to come online (AFFINITY_INFO ");
            kl.push_dec_u64(aff_before as u64);
            kl.push_str(" before CPU_ON, CPU_ON returned ");
            if ret < 0 {
                kl.push_byte(b'-');
                kl.push_dec_u64(vfs::vops::i64_wrapping_neg(ret) as u64);
            } else {
                kl.push_dec_u64(ret as u64);
            }
            kl.push_str(", AFFINITY_INFO now ");
            kl.push_dec_u64(psci::affinity_info(mpidr) as u64);
            kl.push_byte(b')');
            kl.print_line();
            return false;
        }
        crate::sysreg::spin_loop_hint();
    }
    true
}

/// `secondary_start_kernel()`: this CPU's idle task, interrupt controller,
/// timer, RCU membership; then it is online and idles.
#[verifier::exec_allows_no_decreases_clause]
#[cfg_attr(not(verus_keep_ghost), no_mangle)]
pub(crate) extern "C" fn secondary_start(cpu: usize) -> ! {
    crate::usermm::detach_boot_ttbr0();
    crate::usermm::enable_fp();
    crate::uaccess::enable_pan();
    crate::sched::init_idle(cpu);
    if !crate::gic::cpu_init() {
        let mut kl = KLine::new();
        kl.push_str("avos-rust: CPU");
        kl.push_dec_u64(cpu as u64);
        kl.push_str(": no GIC redistributor for mpidr ");
        kl.push_hex_u64(current_mpidr());
        kl.print_line();
        loop {
            crate::sysreg::wfi();
        }
    }
    crate::time::cpu_start();
    crate::rcu::cpu_online(cpu);
    if cpu < MAX_CPUS {
        let _ = ONLINE.fetch_or(1u64 << (cpu as u64));
        crate::sched::CPUS.on(cpu).dying.store(false);
    }
    crate::sched::unpark(cpu);
    crate::sysreg::enable_irqs();
    crate::sched::idle_loop()
}

exec static CALL_CLASS: LockClass ensures true {
    LockClass::new("call_function_data")
}
const fn new_call_slot(c: &'static LockClass) -> SpinLock<Option<Box<dyn crate::sched::TaskClosure>>> {
    SpinLock::new(c, None)
}

exec static CALLS: [SpinLock<Option<Box<dyn crate::sched::TaskClosure>>>; MAX_CPUS] ensures true {
    [
        new_call_slot(&CALL_CLASS), new_call_slot(&CALL_CLASS), new_call_slot(&CALL_CLASS), new_call_slot(&CALL_CLASS),
        new_call_slot(&CALL_CLASS), new_call_slot(&CALL_CLASS), new_call_slot(&CALL_CLASS), new_call_slot(&CALL_CLASS),
    ]
}

/// `smp_call_function_single(cpu, f, wait=1)`: run `f` on `cpu` in interrupt
/// context and wait for it.
#[verifier::exec_allows_no_decreases_clause]
pub fn call_on<F: FnOnce() + Send + 'static>(cpu: usize, f: F)
    requires
        f.requires(()),
{
    if !is_valid_cpu(cpu) {
        return;
    }
    let done = Arc::new(AtomicBoolCell::new(false));
    let d = done.clone();
    loop
        invariant
            cpu < MAX_CPUS,
            f.requires(()),
    {
        let mut slot = CALLS[cpu].lock_irqsave();
        if slot.is_none() {
            *slot = Some(crate::sched::box_task_closure(move || {
                f();
                d.store(true);
            }));
            break;
        }
        vfs::vops::drop_val(slot);
        crate::sysreg::spin_loop_hint();
    }
    if cpu == this_cpu() {
        run_call_function();
    } else {
        crate::gic::send_ipi(cpu, crate::gic::IPI_CALL_FUNC);
    }
    while !done.load() {
        crate::sysreg::spin_loop_hint();
    }
}

pub fn run_call_function() {
    let cpu = this_cpu();
    if !is_valid_cpu(cpu) {
        return;
    }
    let f = CALLS[cpu].lock_irqsave().take();
    if let Some(mut f) = f {
        f.call_mut();
    }
}

} // verus!

#[repr(C, align(64))]
pub(crate) struct BootParams {
    pub(crate) mair: u64,
    pub(crate) tcr: u64,
    pub(crate) ttbr0: u64,
    pub(crate) ttbr1: u64,
    pub(crate) sctlr: u64,
    pub(crate) vbar: u64,
    pub(crate) stacks: [u64; MAX_CPUS], // top of each CPU's boot stack
    pub(crate) pac_active: u64,         // offset 112: 1 if kernel FEAT_PAuth active
    pub(crate) apia_lo: u64,            // offset 120: boot kernel APIAKeyLo_EL1
    pub(crate) apia_hi: u64,            // offset 128: boot kernel APIAKeyHi_EL1
}

#[no_mangle]
pub(crate) static mut SECONDARY_BOOT: BootParams = BootParams {
    mair: 0, tcr: 0, ttbr0: 0, ttbr1: 0, sctlr: 0, vbar: 0, stacks: [0; MAX_CPUS],
    pac_active: 0, apia_lo: 0, apia_hi: 0,
};

core::arch::global_asm!(
    r#"
    .section .text, "ax", @progbits
    .balign 16
    .globl hotplug_cpu_off_park
hotplug_cpu_off_park:
    bti     c
    // x0 = cpu, x1 = hvc (1=hvc, 0=smc), x2 = &STATE[cpu], x3 = &OFF_RESULT[cpu],
    // x4 = &CPU_OFF_RETURNED, x5 = &CPU_OFF_RESUMED.
    // Never touches [sp] or SP_EL0 after entry: if PSCI CPU_OFF returns (e.g.
    // across kexec under HVF) after the old boot stack / Task were overwritten,
    // we wait on STATE[cpu] and branch directly to secondary_entry.
    msr     daifset, #0xf
    msr     sp_el0, xzr
    mov     x19, x0
    mov     x20, x2
    mov     x21, x3
    mov     x22, x4
    mov     x23, x5
    mov     x24, x1
    mov     x29, xzr
    mov     x30, xzr
    movz    x0, #0x0002
    movk    x0, #0x8400, lsl #16
    mov     x1, xzr
    mov     x2, xzr
    mov     x3, xzr
    cbz     x24, 1f
    hvc     #0
    b       2f
1:
    smc     #0
2:
    tlbi    vmalle1
    dsb     nsh
    isb
    stlr    x0, [x21]
3:
    ldaxr   x6, [x22]
    add     x6, x6, #1
    stlxr   w7, x6, [x22]
    cbnz    w7, 3b
4:
    ldar    x6, [x20]
    cmp     x6, #3
    b.eq    5f
    wfe
    b       4b
5:
    ldaxr   x6, [x23]
    add     x6, x6, #1
    stlxr   w7, x6, [x23]
    cbnz    w7, 5b
    mov     x0, x19
    b       secondary_entry

    .balign 16
    .globl secondary_entry
secondary_entry:
    bti     c
    // x0 = the logical CPU number PSCI passed through as context_id.
    msr     daifset, #0xf
    mov     x19, x0
    msr     tpidr_el1, x19
    adrp    x20, SECONDARY_BOOT
    add     x20, x20, :lo12:SECONDARY_BOOT
    ldr     x1, [x20, #0]
    msr     mair_el1, x1
    ldr     x1, [x20, #8]
    msr     tcr_el1, x1
    ldr     x1, [x20, #16]
    msr     ttbr0_el1, x1
    ldr     x1, [x20, #24]
    msr     ttbr1_el1, x1
    tlbi    vmalle1
    ic      iallu
    dsb     nsh
    isb
    // Install boot kernel PAC keys BEFORE enabling SCTLR_EL1.EnIA/IB/DA/DB.
    ldr     x2, [x20, #112]
    cbz     x2, .Lsec_pac_skip
    ldp     x2, x3, [x20, #120]
    msr     s3_0_c2_c1_0, x2        // APIAKeyLo_EL1
    msr     s3_0_c2_c1_1, x3        // APIAKeyHi_EL1
    msr     s3_0_c2_c1_2, x2        // APIBKeyLo_EL1
    msr     s3_0_c2_c1_3, x3        // APIBKeyHi_EL1
    msr     s3_0_c2_c2_0, x2        // APDAKeyLo_EL1
    msr     s3_0_c2_c2_1, x3        // APDAKeyHi_EL1
    msr     s3_0_c2_c2_2, x2        // APDBKeyLo_EL1
    msr     s3_0_c2_c2_3, x3        // APDBKeyHi_EL1
    msr     s3_0_c2_c3_0, x2        // APGAKeyLo_EL1
    msr     s3_0_c2_c3_1, x3        // APGAKeyHi_EL1
    isb
.Lsec_pac_skip:
    ldr     x1, [x20, #32]
    msr     sctlr_el1, x1
    isb
    ldr     x9, =secondary_high     // into the high half, as boot.rs does
    br      x9
secondary_high:
    bti     j
    .inst   0xd500419f              // MSR PAN, #1 (ARMv8.4+ mandatory FEAT_PAN)
    adrp    x20, SECONDARY_BOOT     // now a high address
    add     x20, x20, :lo12:SECONDARY_BOOT
    ldr     x1, [x20, #40]
    msr     vbar_el1, x1
    isb
    add     x2, x20, #48
    ldr     x1, [x2, x19, lsl #3]
    mov     sp, x1
    msr     sp_el0, xzr             // no current task yet on secondary bringup
    mov     x29, xzr
    mov     x30, xzr
    mov     x0, x19
    bl      secondary_start
1:  wfe
    b       1b
"#
);


