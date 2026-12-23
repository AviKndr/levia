// SPDX-License-Identifier: Apache-2.0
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
use image_mm_sched::sched::{ClusterEm, OppPoint, EM_MAX_CLUSTERS, SCHED_CAPACITY_SCALE};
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

    // Optional DT `arm,scmi-smc` doorbell discovery + `operating-points-v2` OPP extraction.
    let mut scmi_id: u64 = 0;
    let mut dt_opp_khz = [0u64; 6];
    let mut dt_opp_mw = [0u64; 6];
    let mut dt_n_opps: usize = 0;
    let mut sit = fdt.nodes();
    while let Some(node) = sit.next_node()
        invariant
            sit.spec_fdt() == *fdt,
            sit.spec_wf(),
            dt_n_opps <= 6usize,
        decreases fdt.spec_structs_len() - sit.spec_pos(),
    {
        if fdt.node_is_compatible(node, "arm,scmi-smc") && scmi_id == 0 {
            if let Some(p) = fdt.prop(node, "arm,smc-id") {
                if let Some(id) = p.first_u32() {
                    scmi_id = id as u64;
                }
            }
        } else if fdt.prop(node, "opp-hz").is_some() && dt_n_opps < 6usize {
            if let Some(p) = fdt.prop(node, "opp-hz") {
                let hz_opt = match (p.cell(0), p.cell(1)) {
                    (Some(hi), Some(lo)) => Some(((hi as u64) << 32) | (lo as u64)),
                    (Some(v), None) => Some(v as u64),
                    _ => None,
                };
                if let Some(hz) = hz_opt {
                    let khz = hz / 1000u64;
                    if khz > 0 {
                        let mw = match fdt.prop(node, "opp-microwatt") {
                            Some(mp) => match mp.first_u32() {
                                Some(uw) if uw >= 1000 => (uw as u64) / 1000u64,
                                _ => 250u64 + (dt_n_opps as u64) * 200u64,
                            },
                            None => 250u64 + (dt_n_opps as u64) * 200u64,
                        };
                        dt_opp_khz[dt_n_opps] = khz;
                        dt_opp_mw[dt_n_opps] = mw;
                        dt_n_opps += 1;
                    }
                }
            }
        }
    }
    if scmi_id != 0 {
        crate::obs::set_scmi_binding(scmi_id, 0);
    }
    if asym {
        configure_clusters_from_caps(crate::obs::TOPO_DT, &norm_caps, n, &dt_opp_khz, &dt_opp_mw, dt_n_opps);
    }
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

fn configure_clusters_from_caps(
    profile: u32,
    caps: &[u32; MAX_CPUS],
    ncpus: usize,
    dt_khz: &[u64; 6],
    dt_mw: &[u64; 6],
    dt_n: usize,
) {
    let lim = if ncpus == 0 { 1 } else if ncpus > MAX_CPUS { MAX_CPUS } else { ncpus };
    let mut cl_caps = [0u32; EM_MAX_CLUSTERS];
    let mut n_cls: usize = 0;
    let mut cpu_cl = [0usize; MAX_CPUS];
    let mut c: usize = 0;
    while c < lim
        invariant
            c <= lim <= MAX_CPUS,
            n_cls <= EM_MAX_CLUSTERS,
        decreases lim - c,
    {
        let cap = caps[c];
        let mut found: Option<usize> = None;
        let mut k: usize = 0;
        while k < n_cls
            invariant
                k <= n_cls <= EM_MAX_CLUSTERS,
                found.is_some() ==> found.unwrap() < n_cls,
            decreases n_cls - k,
        {
            if cl_caps[k] == cap {
                found = Some(k);
                break;
            }
            k += 1;
        }
        let cid = match found {
            Some(k) => k,
            None => {
                if n_cls < EM_MAX_CLUSTERS {
                    let idx = n_cls;
                    cl_caps[idx] = cap;
                    n_cls += 1;
                    idx
                } else {
                    EM_MAX_CLUSTERS - 1
                }
            }
        };
        cpu_cl[c] = cid;
        c += 1;
    }
    if n_cls == 0 {
        n_cls = 1;
        cl_caps[0] = SCHED_CAPACITY_SCALE;
    }
    let mut clusters = [
        ClusterEm::empty(), ClusterEm::empty(), ClusterEm::empty(), ClusterEm::empty(),
    ];
    let mut cl: usize = 0;
    while cl < n_cls
        invariant
            cl <= n_cls <= EM_MAX_CLUSTERS,
            lim <= MAX_CPUS,
        decreases n_cls - cl,
    {
        let mut mask: u64 = 0;
        let mut ci: usize = 0;
        while ci < lim
            invariant ci <= lim <= MAX_CPUS,
            decreases lim - ci,
        {
            if cpu_cl[ci] == cl {
                mask |= 1u64 << (ci as u64);
            }
            ci += 1;
        }
        let raw_c = cl_caps[cl];
        let max_c = if raw_c == 0 || raw_c > SCHED_CAPACITY_SCALE { SCHED_CAPACITY_SCALE } else { raw_c };
        let mut em = ClusterEm::empty();
        em.cpu_mask = mask;
        em.max_cap = max_c;
        if dt_n >= 2 && dt_n <= 6 && n_cls == 1 {
            em.n_opps = dt_n;
            let mut oi: usize = 0;
            while oi < dt_n
                invariant
                    oi <= dt_n <= 6usize,
                    1u32 <= max_c <= SCHED_CAPACITY_SCALE,
                decreases dt_n - oi,
            {
                proof {
                    assert(((max_c as u64) * ((oi + 1) as u64)) <= 7168u64) by (nonlinear_arith)
                        requires
                            max_c <= 1024u32,
                            oi < 6usize;
                }
                let num = (max_c as u64) * ((oi + 1) as u64);
                let c_step = num / (dt_n as u64);
                let c_u32: u32 = if c_step == 0 {
                    1u32
                } else if c_step > (SCHED_CAPACITY_SCALE as u64) {
                    SCHED_CAPACITY_SCALE
                } else {
                    c_step as u32
                };
                em.opps[oi] = OppPoint {
                    freq_khz: dt_khz[oi],
                    power_mw: dt_mw[oi],
                    cap: c_u32,
                };
                oi += 1;
            }
        } else {
            em.n_opps = 3;
            let f_hi: u64 = if max_c >= 900 { 2_400_000 } else if max_c >= 600 { 1_800_000 } else { 1_400_000 };
            let f_mid: u64 = (f_hi * 3u64) / 4u64;
            let f_lo: u64 = f_hi / 2u64;
            let p_hi: u64 = if max_c >= 900 { 1800 } else if max_c >= 600 { 720 } else { 260 };
            let p_mid: u64 = (p_hi * 54u64) / 100u64;
            let p_lo: u64 = (p_hi * 30u64) / 100u64;
            let c0 = (max_c * 45u32) / 100u32;
            let c1 = (max_c * 75u32) / 100u32;
            em.opps[0] = OppPoint { freq_khz: f_lo, power_mw: p_lo, cap: if c0 == 0 { 1 } else { c0 } };
            em.opps[1] = OppPoint { freq_khz: f_mid, power_mw: p_mid, cap: if c1 == 0 { 1 } else { c1 } };
            em.opps[2] = OppPoint { freq_khz: f_hi, power_mw: p_hi, cap: max_c };
        }
        clusters[cl] = em;
        cl += 1;
    }
    crate::obs::configure_energy_model(profile, n_cls, &cpu_cl, &clusters);
}

/// Apply QEMU / bring-up asymmetric topology & Energy Model override from kernel cmdline:
/// `levia.topology=biglittle | s8elite | custom:c0,c1,...`.
pub fn apply_cmdline_topology(bootargs: Option<&str>, ncpus: usize) {
    let Some(args) = bootargs else { return };
    let ab = args.as_bytes();
    let pfx = b"levia.topology=";
    if ab.len() <= pfx.len() {
        return;
    }
    let mut found_val: Option<&[u8]> = None;
    let mut tok_start: Option<usize> = None;
    let mut i: usize = 0;
    while i < ab.len()
        invariant
            i <= ab@.len(),
            tok_start.is_some() ==> tok_start.unwrap() < i,
        decreases ab@.len() - i,
    {
        if ab[i] == b' ' || ab[i] == b'\t' || ab[i] == b'\n' {
            if let Some(st) = tok_start {
                let tok = &ab[st..i];
                if tok.len() > pfx.len() && bytes_starts_with(tok, pfx) {
                    found_val = Some(&tok[pfx.len()..]);
                }
                tok_start = None;
            }
        } else if tok_start.is_none() {
            tok_start = Some(i);
        }
        i += 1;
    }
    if let Some(st) = tok_start {
        let tok = &ab[st..ab.len()];
        if tok.len() > pfx.len() && bytes_starts_with(tok, pfx) {
            found_val = Some(&tok[pfx.len()..]);
        }
    }
    let Some(val) = found_val else { return };
    let lim = if ncpus < 2 { 2 } else if ncpus > MAX_CPUS { MAX_CPUS } else { ncpus };
    if ncpus < 2 {
        return;
    }
    if bytes_eq(val, b"biglittle") {
        let split = lim / 2;
        let mut caps = [SCHED_CAPACITY_SCALE; MAX_CPUS];
        let mut cpu_cl = [0usize; MAX_CPUS];
        let mut little_mask: u64 = 0;
        let mut big_mask: u64 = 0;
        let mut c: usize = 0;
        while c < lim
            invariant c <= lim <= MAX_CPUS,
            decreases lim - c,
        {
            if c < split {
                caps[c] = 384;
                cpu_cl[c] = 0;
                little_mask |= 1u64 << (c as u64);
            } else {
                caps[c] = 1024;
                cpu_cl[c] = 1;
                big_mask |= 1u64 << (c as u64);
            }
            c += 1;
        }
        let mut little = ClusterEm::empty();
        little.cpu_mask = little_mask;
        little.max_cap = 384;
        little.n_opps = 3;
        little.opps[0] = OppPoint { freq_khz: 600_000, power_mw: 80, cap: 160 };
        little.opps[1] = OppPoint { freq_khz: 1_000_000, power_mw: 150, cap: 270 };
        little.opps[2] = OppPoint { freq_khz: 1_400_000, power_mw: 260, cap: 384 };

        let mut big = ClusterEm::empty();
        big.cpu_mask = big_mask;
        big.max_cap = 1024;
        big.n_opps = 3;
        big.opps[0] = OppPoint { freq_khz: 1_200_000, power_mw: 520, cap: 480 };
        big.opps[1] = OppPoint { freq_khz: 1_800_000, power_mw: 980, cap: 768 };
        big.opps[2] = OppPoint { freq_khz: 2_400_000, power_mw: 1800, cap: 1024 };

        let clusters = [little, big, ClusterEm::empty(), ClusterEm::empty()];
        crate::percpu::set_cpu_capacities(&caps, true);
        crate::obs::configure_energy_model(crate::obs::TOPO_BIGLITTLE, 2, &cpu_cl, &clusters);
    } else if bytes_eq(val, b"s8elite") {
        let n_prime = if lim / 4 > 0 { lim / 4 } else { 1 };
        let split = lim - n_prime;
        let mut caps = [SCHED_CAPACITY_SCALE; MAX_CPUS];
        let mut cpu_cl = [0usize; MAX_CPUS];
        let mut perf_mask: u64 = 0;
        let mut prime_mask: u64 = 0;
        let mut c: usize = 0;
        while c < lim
            invariant c <= lim <= MAX_CPUS,
            decreases lim - c,
        {
            if c < split {
                caps[c] = 768;
                cpu_cl[c] = 0;
                perf_mask |= 1u64 << (c as u64);
            } else {
                caps[c] = 1024;
                cpu_cl[c] = 1;
                prime_mask |= 1u64 << (c as u64);
            }
            c += 1;
        }
        let mut perf = ClusterEm::empty();
        perf.cpu_mask = perf_mask;
        perf.max_cap = 768;
        perf.n_opps = 3;
        perf.opps[0] = OppPoint { freq_khz: 1_100_000, power_mw: 380, cap: 240 };
        perf.opps[1] = OppPoint { freq_khz: 2_300_000, power_mw: 790, cap: 500 };
        perf.opps[2] = OppPoint { freq_khz: 3_530_000, power_mw: 1350, cap: 768 };

        let mut prime = ClusterEm::empty();
        prime.cpu_mask = prime_mask;
        prime.max_cap = 1024;
        prime.n_opps = 3;
        prime.opps[0] = OppPoint { freq_khz: 1_500_000, power_mw: 680, cap: 360 };
        prime.opps[1] = OppPoint { freq_khz: 2_900_000, power_mw: 1380, cap: 690 };
        prime.opps[2] = OppPoint { freq_khz: 4_320_000, power_mw: 2400, cap: 1024 };

        let clusters = [perf, prime, ClusterEm::empty(), ClusterEm::empty()];
        crate::percpu::set_cpu_capacities(&caps, true);
        crate::obs::configure_energy_model(crate::obs::TOPO_S8ELITE, 2, &cpu_cl, &clusters);
    } else if bytes_starts_with(val, b"custom:") {
        let rest = &val[7..];
        let mut raw = [0u32; MAX_CPUS];
        let mut ci: usize = 0;
        let mut pos: usize = 0;
        while pos < rest.len() && ci < lim
            invariant pos <= rest@.len(), ci <= lim <= MAX_CPUS,
            decreases rest@.len() - pos,
        {
            let mut end = pos;
            while end < rest.len() && rest[end] != b','
                invariant pos <= end <= rest@.len(),
                decreases rest@.len() - end,
            {
                end += 1;
            }
            if let Some(v) = vfs::vops::parse_u64_dec(&rest[pos..end]) {
                raw[ci] = if v == 0 { 1 } else if v > u32::MAX as u64 { u32::MAX } else { v as u32 };
                ci += 1;
            }
            pos = if end < rest.len() { end + 1 } else { end };
        }
        if ci == lim {
            let (norm_caps, asym) = crate::sched::normalize_cpu_capacities(&raw, lim);
            crate::percpu::set_cpu_capacities(&norm_caps, asym);
            let dummy = [0u64; 6];
            configure_clusters_from_caps(crate::obs::TOPO_CUSTOM, &norm_caps, lim, &dummy, &dummy, 0);
        }
    }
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

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn online_mask_relaxed() -> u64 {
    ONLINE.load_relaxed()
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
    crate::pmu::init_cpu();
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
exec static MEMBARRIER_CLASS: LockClass ensures true {
    LockClass::new("membarrier_ipi")
}
exec static MEMBARRIER_LOCK: SpinLock<()> = SpinLock::new(&MEMBARRIER_CLASS, ());
exec static MEMBARRIER_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);
exec static MEMBARRIER_REQ: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static MEMBARRIER_ACK: [AtomicU64Cell; MAX_CPUS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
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
    let mb_seq = MEMBARRIER_REQ[cpu].load();
    if mb_seq != MEMBARRIER_ACK[cpu].load() {
        crate::sysreg::fence_seq_cst();
        MEMBARRIER_ACK[cpu].store(mb_seq);
    }
    let f = CALLS[cpu].lock_irqsave().take();
    if let Some(mut f) = f {
        f.call_mut();
    }
}

pub fn membarrier_ipi(cpu_mask: u64) {
    if cpu_mask == 0 {
        return;
    }
    let _guard = MEMBARRIER_LOCK.lock();
    let seq = MEMBARRIER_SEQ.fetch_add(1).wrapping_add(1);
    let me = this_cpu();
    let online = ONLINE.load();
    let mut target_mask: u64 = 0;
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant
            0 <= c <= MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        if c != me && is_cpu_online_mask(online, c) && ((cpu_mask >> c) & 1u64) != 0 {
            MEMBARRIER_REQ[c].store(seq);
            target_mask |= 1u64 << c;
        }
        c += 1;
    }
    crate::sysreg::fence_seq_cst();
    let mut c2: usize = 0;
    while c2 < MAX_CPUS
        invariant
            0 <= c2 <= MAX_CPUS,
        decreases MAX_CPUS - c2,
    {
        if ((target_mask >> c2) & 1u64) != 0 {
            crate::gic::send_ipi(c2, crate::gic::IPI_CALL_FUNC);
        }
        c2 += 1;
    }
    let mut c3: usize = 0;
    while c3 < MAX_CPUS
        invariant
            0 <= c3 <= MAX_CPUS,
        decreases MAX_CPUS - c3,
    {
        if ((target_mask >> c3) & 1u64) != 0 {
            // Wait until the target acks or goes offline, as Linux
            // smp_call_function_many(wait=1) does: returning early would let
            // sys_membarrier report a barrier that never happened. Re-send the
            // IPI periodically in case the first one was coalesced or lost.
            // The u64 bound only satisfies the termination proof: it is never
            // reached in practice (2^64 spins).
            let mut spins: u64 = 0;
            while MEMBARRIER_ACK[c3].load() != seq
                && is_cpu_online_mask(ONLINE.load(), c3)
                && spins < u64::MAX
                invariant
                    0 <= c3 < MAX_CPUS,
                decreases u64::MAX - spins,
            {
                crate::sysreg::spin_loop_hint();
                spins += 1;
                if spins & 0xf_ffffu64 == 0 {
                    crate::gic::send_ipi(c3, crate::gic::IPI_CALL_FUNC);
                }
            }
        }
        c3 += 1;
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
    // offset 136, for hotplug_cpu_off_park (x6), all physical: boot_l0,
    // &park[4] (an empty kexec segment list), secondary_entry,
    // kexec_trampoline_start.
    pub(crate) park: [u64; 8],
}

#[no_mangle]
pub(crate) static mut SECONDARY_BOOT: BootParams = BootParams {
    mair: 0, tcr: 0, ttbr0: 0, ttbr1: 0, sctlr: 0, vbar: 0, stacks: [0; MAX_CPUS],
    pac_active: 0, apia_lo: 0, apia_hi: 0, park: [0; 8],
};

// hotplug_cpu_off_park: if CPU_OFF returns (HVF), the CPU waits for
// STATE[cpu] == UP_REQUESTED and then enters secondary_entry the way PSCI
// CPU_ON would, with the MMU and caches off, at its physical address: it goes
// through kexec_trampoline_start with an empty segment list.
// After a kexec the kernel's page tables it ran on are gone, so it leaves them
// before CPU_OFF: it runs from the boot identity map, which the next kernel
// builds again at the same place, and uses only physical addresses. Until
// batch 66 it read SECONDARY_BOOT.park through the old tables afterwards,
// which worked only while the TLB held that page (m12b boot 2: CPUs 1-3 never
// came back when the linker put it more than 16 KiB from STATE).
core::arch::global_asm!(
    r#"
    .section .text, "ax", @progbits
    .balign 16
    .globl hotplug_cpu_off_park
hotplug_cpu_off_park:
    bti     c
    // x0 = cpu, x1 = hvc (1=hvc, 0=smc), x2 = &STATE[cpu], x3 = &OFF_RESULT[cpu],
    // x4 = &CPU_OFF_RETURNED, x5 = &CPU_OFF_RESUMED, x6 = &SECONDARY_BOOT.park.
    // Never touches [sp] or SP_EL0 after entry: the old boot stack and Task
    // may be overwritten by then. A linear-map address is LINEAR | physical.
    msr     daifset, #0xf
    msr     sp_el0, xzr
    mov     x19, x0                 // x19-x27 survive the PSCI call (SMCCC)
    and     x20, x2, #0xffffffffffff
    and     x21, x3, #0xffffffffffff
    and     x22, x4, #0xffffffffffff
    and     x23, x5, #0xffffffffffff
    ldp     x24, x26, [x6]          // boot_l0 (maps P at P), empty segment list
    ldp     x25, x27, [x6, #16]     // secondary_entry, kexec_trampoline_start
    msr     ttbr0_el1, x24
    isb
    adr     x9, 6f
    and     x9, x9, #0xffffffffffff
    br      x9
6:  movz    x0, #0x0002
    movk    x0, #0x8400, lsl #16
    cbz     x1, 1f                  // CPU_OFF takes no arguments: x1 only picks the conduit
    hvc     #0
    b       2f
1:
    smc     #0
2:
    stlr    x0, [x21]
3:
    ldaxr   x8, [x22]
    add     x8, x8, #1
    stlxr   w7, x8, [x22]
    cbnz    w7, 3b
4:
    ldar    x8, [x20]
    cmp     x8, #3
    b.eq    5f
    wfe
    b       4b
5:
    ldaxr   x8, [x23]
    add     x8, x8, #1
    stlxr   w7, x8, [x23]
    cbnz    w7, 5b
    mov     x1, x26
    mov     x2, x25
    mov     x0, x19                 // the trampoline passes x0 on to x2
    br      x27                     // physical: MMU, caches, PAC off there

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
    mrs     x1, id_aa64pfr1_el1
    ubfx    x1, x1, #4, #4
    cmp     x1, #2
    b.hs    .Lsec_do_ssbs
    mrs     x1, midr_el1
    ubfx    x1, x1, #24, #8
    cmp     x1, #0x61               // Apple Silicon (HVF masks ID_AA64PFR1_EL1.SSBS to 0)
    b.ne    .Lsec_no_ssbs
.Lsec_do_ssbs:
    .inst   0xd503413f              // msr SSBS, #1
    isb
.Lsec_no_ssbs:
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


