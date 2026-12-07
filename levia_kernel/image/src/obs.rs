// SPDX-License-Identifier: Apache-2.0
//! Kernel observability, contention/latency histograms, and power/idle accounting.
use crate::percpu::{cpu_capacity, this_cpu, MAX_CPUS};
use alloc::string::String;
use image_mm_sched::sched::{ClusterEm, OppPoint, EM_MAX_CLUSTERS, EM_MAX_OPPS, SCHED_CAPACITY_SCALE, UCLAMP_MAX_VAL};
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep;
use vfs::errno::{EACCES, EINVAL};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SYSCALL_HIST_SLOTS: usize = 512;
pub const HIST_BUCKETS: usize = 32;

pub const WAKE_IRQ: usize = 0;
pub const WAKE_TIMER: usize = 1;
pub const WAKE_IPI: usize = 2;
pub const WAKE_FUTEX: usize = 3;
pub const WAKE_PIPE_SOCK: usize = 4;
pub const WAKE_SIGNAL: usize = 5;
pub const WAKE_OTHER: usize = 6;
pub const NUM_WAKE_REASONS: usize = 7;

pub const NUM_CSTATES: usize = 2;
pub const NUM_OPPS: usize = 5;

pub const GOV_SCHEDUTIL: u32 = 0;
pub const GOV_USERSPACE: u32 = 1;
pub const GOV_PERFORMANCE: u32 = 2;
pub const GOV_POWERSAVE: u32 = 3;

pub const TOPO_SYMMETRIC: u32 = 0;
pub const TOPO_DT: u32 = 1;
pub const TOPO_BIGLITTLE: u32 = 2;
pub const TOPO_S8ELITE: u32 = 3;
pub const TOPO_CUSTOM: u32 = 4;

struct EmClusterCells {
    cpu_mask: AtomicU64Cell,
    max_cap: AtomicU32Cell,
    n_opps: AtomicUsizeCell,
    cur_opp: AtomicU32Cell,
    gov_mode: AtomicU32Cell,
    opp_khz: [AtomicU64Cell; EM_MAX_OPPS],
    opp_mw: [AtomicU64Cell; EM_MAX_OPPS],
    opp_cap: [AtomicU32Cell; EM_MAX_OPPS],
}

impl EmClusterCells {
    const fn default_sym() -> (c: Self) {
        EmClusterCells {
            cpu_mask: AtomicU64Cell::new(0xff),
            max_cap: AtomicU32Cell::new(SCHED_CAPACITY_SCALE),
            n_opps: AtomicUsizeCell::new(5),
            cur_opp: AtomicU32Cell::new(2), // 1.4 GHz nominal starting OPP
            gov_mode: AtomicU32Cell::new(GOV_SCHEDUTIL),
            opp_khz: [
                AtomicU64Cell::new(600_000),
                AtomicU64Cell::new(1_000_000),
                AtomicU64Cell::new(1_400_000),
                AtomicU64Cell::new(1_800_000),
                AtomicU64Cell::new(2_400_000),
                AtomicU64Cell::new(0),
            ],
            opp_mw: [
                AtomicU64Cell::new(150),
                AtomicU64Cell::new(320),
                AtomicU64Cell::new(620),
                AtomicU64Cell::new(1050),
                AtomicU64Cell::new(1800),
                AtomicU64Cell::new(0),
            ],
            opp_cap: [
                AtomicU32Cell::new(256),
                AtomicU32Cell::new(427),
                AtomicU32Cell::new(597),
                AtomicU32Cell::new(768),
                AtomicU32Cell::new(1024),
                AtomicU32Cell::new(0),
            ],
        }
    }
}

exec static EM_CLUSTERS: [EmClusterCells; EM_MAX_CLUSTERS] = [
    EmClusterCells::default_sym(),
    EmClusterCells::default_sym(),
    EmClusterCells::default_sym(),
    EmClusterCells::default_sym(),
];
exec static EM_N_CLUSTERS: AtomicUsizeCell = AtomicUsizeCell::new(1);
exec static CPU_CLUSTER_MAP: [AtomicUsizeCell; MAX_CPUS] = [
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
];
exec static TOPOLOGY_PROFILE: AtomicU32Cell = AtomicU32Cell::new(TOPO_SYMMETRIC);
exec static SCMI_SMC_ID: AtomicU64Cell = AtomicU64Cell::new(0);
exec static SCMI_SHMEM_PA: AtomicU64Cell = AtomicU64Cell::new(0);
exec static EAS_PLACEMENTS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static EAS_MISFITS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static SCHEDUTIL_UPDATES: AtomicU64Cell = AtomicU64Cell::new(0);

pub struct SyscallStatRow {
    count: AtomicU64Cell,
    err: AtomicU64Cell,
    total_ns: AtomicU64Cell,
    buckets: [AtomicU64Cell; HIST_BUCKETS],
}

impl SyscallStatRow {
    const fn new() -> (r: Self) {
        SyscallStatRow {
            count: AtomicU64Cell::new(0),
            err: AtomicU64Cell::new(0),
            total_ns: AtomicU64Cell::new(0),
            buckets: [
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
            ],
        }
    }

    fn reset(&self) {
        self.count.store(0);
        self.err.store(0);
        self.total_ns.store(0);
        let mut b: usize = 0;
        while b < HIST_BUCKETS
            invariant b <= HIST_BUCKETS,
            decreases HIST_BUCKETS - b,
        {
            self.buckets[b].store(0);
            b += 1;
        }
    }
}

struct SyscallStatBlock16 {
    rows: [SyscallStatRow; 16],
}

impl SyscallStatBlock16 {
    const fn new() -> (b: Self) {
        SyscallStatBlock16 {
            rows: [
                SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(),
                SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(),
                SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(),
                SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(), SyscallStatRow::new(),
            ],
        }
    }
}

struct SyscallStatTable {
    blocks: [SyscallStatBlock16; 32],
}

impl SyscallStatTable {
    const fn new() -> (t: Self) {
        SyscallStatTable {
            blocks: [
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
                SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(), SyscallStatBlock16::new(),
            ],
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn row(&self, nr: usize) -> (r: &SyscallStatRow)
        requires nr < SYSCALL_HIST_SLOTS,
    {
        &self.blocks[nr / 16].rows[nr % 16]
    }
}

struct CpuHistRow {
    buckets: [AtomicU64Cell; HIST_BUCKETS],
}

impl CpuHistRow {
    const fn new() -> (r: Self) {
        CpuHistRow {
            buckets: [
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
            ],
        }
    }

    fn reset(&self) {
        let mut b: usize = 0;
        while b < HIST_BUCKETS
            invariant b <= HIST_BUCKETS,
            decreases HIST_BUCKETS - b,
        {
            self.buckets[b].store(0);
            b += 1;
        }
    }
}

struct CpuPowerStats {
    opp_trans: AtomicU64Cell,
    opp_time_ns: [AtomicU64Cell; NUM_OPPS],
    cstate_usage: [AtomicU64Cell; NUM_CSTATES],
    cstate_time_us: [AtomicU64Cell; NUM_CSTATES],
}

impl CpuPowerStats {
    const fn new() -> (c: Self) {
        CpuPowerStats {
            opp_trans: AtomicU64Cell::new(0),
            opp_time_ns: [
                AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
                AtomicU64Cell::new(0), AtomicU64Cell::new(0),
            ],
            cstate_usage: [AtomicU64Cell::new(0), AtomicU64Cell::new(0)],
            cstate_time_us: [AtomicU64Cell::new(0), AtomicU64Cell::new(0)],
        }
    }
}

#[repr(C, align(128))]
struct SyscallHistFlag {
    enabled: AtomicBoolCell,
}

exec static SYSCALL_HIST_ENABLED: SyscallHistFlag = SyscallHistFlag {
    enabled: AtomicBoolCell::new(false),
};
exec static SYSCALL_STATS: SyscallStatTable = SyscallStatTable::new();
exec static PERCPU_SYSCALL_BUCKETS: [CpuHistRow; MAX_CPUS] = [
    CpuHistRow::new(), CpuHistRow::new(), CpuHistRow::new(), CpuHistRow::new(),
    CpuHistRow::new(), CpuHistRow::new(), CpuHistRow::new(), CpuHistRow::new(),
];

exec static WAKE_REASONS: [AtomicU64Cell; NUM_WAKE_REASONS] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0),
];
exec static NOHZ_IDLE_BUCKETS: CpuHistRow = CpuHistRow::new();
exec static NOHZ_STOPS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static TIMERSLACK_SAVED: AtomicU64Cell = AtomicU64Cell::new(0);
exec static TIMERSLACK_COALESCED_NS: AtomicU64Cell = AtomicU64Cell::new(0);

exec static CPU_PWR: [CpuPowerStats; MAX_CPUS] = [
    CpuPowerStats::new(), CpuPowerStats::new(), CpuPowerStats::new(), CpuPowerStats::new(),
    CpuPowerStats::new(), CpuPowerStats::new(), CpuPowerStats::new(), CpuPowerStats::new(),
];

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn log2_bucket(val: u64) -> (b: usize)
    ensures b < HIST_BUCKETS,
{
    if val <= 1 {
        0
    } else {
        let lz = val.leading_zeros() as usize;
        let bit = if lz >= 63 { 0 } else { 63 - lz };
        if bit >= HIST_BUCKETS { HIST_BUCKETS - 1 } else { bit }
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn syscall_hist_enabled() -> (on: bool) {
    SYSCALL_HIST_ENABLED.enabled.load_relaxed()
}

pub fn record_syscall_lat(nr: usize, lat_ns: u64, is_err: bool) {
    if !SYSCALL_HIST_ENABLED.enabled.load_relaxed() {
        return;
    }
    let b = log2_bucket(lat_ns);
    if nr < SYSCALL_HIST_SLOTS {
        let row = SYSCALL_STATS.row(nr);
        let _ = row.count.fetch_add(1);
        if is_err {
            let _ = row.err.fetch_add(1);
        }
        let _ = row.total_ns.fetch_add(lat_ns);
        let _ = row.buckets[b].fetch_add(1);
    }
    let cpu = this_cpu();
    if cpu < MAX_CPUS {
        let _ = PERCPU_SYSCALL_BUCKETS[cpu].buckets[b].fetch_add(1);
    }
}

pub fn record_wakeup_reason(reason: usize, idle_dur_ns: u64) {
    let idx = if reason < NUM_WAKE_REASONS { reason } else { WAKE_OTHER };
    let _ = WAKE_REASONS[idx].fetch_add(1);
    if idle_dur_ns > 0 {
        let b = log2_bucket(idle_dur_ns);
        let _ = NOHZ_IDLE_BUCKETS.buckets[b].fetch_add(1);
    }
}

pub fn record_nohz_stop() {
    let _ = NOHZ_STOPS.fetch_add(1);
}

pub fn record_timerslack(coalesced_ns: u64) {
    let _ = TIMERSLACK_SAVED.fetch_add(1);
    let _ = TIMERSLACK_COALESCED_NS.fetch_add(coalesced_ns);
}

pub fn record_cstate(cpu: usize, state: usize, dur_ns: u64) {
    if cpu < MAX_CPUS && state < NUM_CSTATES {
        let _ = CPU_PWR[cpu].cstate_usage[state].fetch_add(1);
        let _ = CPU_PWR[cpu].cstate_time_us[state].fetch_add(dur_ns / 1000);
    }
}

pub fn cpu_cluster(cpu: usize) -> (cl: usize)
    ensures cl < EM_MAX_CLUSTERS,
{
    let raw = if cpu < MAX_CPUS { CPU_CLUSTER_MAP[cpu].load_relaxed() } else { 0 };
    let nc = EM_N_CLUSTERS.load_relaxed();
    if raw < nc && raw < EM_MAX_CLUSTERS { raw } else { 0 }
}

pub fn cluster_cpu_mask(cl: usize) -> u64 {
    if cl < EM_MAX_CLUSTERS {
        EM_CLUSTERS[cl].cpu_mask.load_relaxed()
    } else {
        1
    }
}

pub fn configure_energy_model(
    profile: u32,
    n_clusters: usize,
    cpu_cl: &[usize; MAX_CPUS],
    clusters: &[ClusterEm; EM_MAX_CLUSTERS],
) {
    let nc = if n_clusters == 0 {
        1
    } else if n_clusters > EM_MAX_CLUSTERS {
        EM_MAX_CLUSTERS
    } else {
        n_clusters
    };
    let mut cl: usize = 0;
    while cl < nc
        invariant cl <= nc <= EM_MAX_CLUSTERS,
        decreases nc - cl,
    {
        let src = &clusters[cl];
        let dst = &EM_CLUSTERS[cl];
        let n_op = if src.n_opps == 0 {
            1
        } else if src.n_opps > EM_MAX_OPPS {
            EM_MAX_OPPS
        } else {
            src.n_opps
        };
        dst.cpu_mask.store(src.cpu_mask);
        dst.max_cap.store(if src.max_cap == 0 { SCHED_CAPACITY_SCALE } else { src.max_cap });
        dst.n_opps.store(n_op);
        dst.gov_mode.store(GOV_SCHEDUTIL);
        let init_idx = if n_op > 1 { 1u32 } else { 0u32 };
        dst.cur_opp.store(init_idx);
        let mut oi: usize = 0;
        while oi < EM_MAX_OPPS
            invariant oi <= EM_MAX_OPPS,
            decreases EM_MAX_OPPS - oi,
        {
            dst.opp_khz[oi].store(src.opps[oi].freq_khz);
            dst.opp_mw[oi].store(src.opps[oi].power_mw);
            dst.opp_cap[oi].store(src.opps[oi].cap);
            oi += 1;
        }
        cl += 1;
    }
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant c <= MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        let mapped = if cpu_cl[c] < nc { cpu_cl[c] } else { 0 };
        CPU_CLUSTER_MAP[c].store(mapped);
        c += 1;
    }
    EM_N_CLUSTERS.store(nc);
    TOPOLOGY_PROFILE.store(profile);
}

pub fn set_scmi_binding(smc_id: u64, shmem_pa: u64) {
    SCMI_SMC_ID.store(smc_id);
    SCMI_SHMEM_PA.store(shmem_pa);
}

pub fn snapshot_energy_model() -> (res: (usize, [usize; MAX_CPUS], [ClusterEm; EM_MAX_CLUSTERS]))
    ensures
        1 <= res.0 && res.0 <= EM_MAX_CLUSTERS,
{
    let nc0 = EM_N_CLUSTERS.load_relaxed();
    let nc = if nc0 == 0 { 1 } else if nc0 > EM_MAX_CLUSTERS { EM_MAX_CLUSTERS } else { nc0 };
    let mut cpu_cl = [0usize; MAX_CPUS];
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant c <= MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        let m = CPU_CLUSTER_MAP[c].load_relaxed();
        cpu_cl[c] = if m < nc { m } else { 0 };
        c += 1;
    }
    let mut out_cls = [
        ClusterEm::empty(), ClusterEm::empty(), ClusterEm::empty(), ClusterEm::empty(),
    ];
    let mut cl: usize = 0;
    while cl < nc
        invariant cl <= nc <= EM_MAX_CLUSTERS,
        decreases nc - cl,
    {
        let s = &EM_CLUSTERS[cl];
        let n_op0 = s.n_opps.load_relaxed();
        let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
        let mut opps = [
            OppPoint::empty(), OppPoint::empty(), OppPoint::empty(),
            OppPoint::empty(), OppPoint::empty(), OppPoint::empty(),
        ];
        let mut oi: usize = 0;
        while oi < n_op
            invariant oi <= n_op <= EM_MAX_OPPS,
            decreases n_op - oi,
        {
            opps[oi] = OppPoint {
                freq_khz: s.opp_khz[oi].load_relaxed(),
                power_mw: s.opp_mw[oi].load_relaxed(),
                cap: s.opp_cap[oi].load_relaxed(),
            };
            oi += 1;
        }
        out_cls[cl] = ClusterEm {
            cpu_mask: s.cpu_mask.load_relaxed(),
            max_cap: s.max_cap.load_relaxed(),
            n_opps: n_op,
            opps,
        };
        cl += 1;
    }
    (nc, cpu_cl, out_cls)
}

pub fn cpu_freq_scale(cpu: usize) -> (scale: u32)
    ensures 1 <= scale && scale <= SCHED_CAPACITY_SCALE,
{
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let idx0 = c.cur_opp.load_relaxed() as usize;
    let idx = if idx0 >= n_op { n_op - 1 } else { idx0 };
    let opp_cap = c.opp_cap[idx].load_relaxed();
    let max_cap0 = c.max_cap.load_relaxed();
    let max_cap = if max_cap0 == 0 { SCHED_CAPACITY_SCALE } else { max_cap0 };
    let raw = ((opp_cap as u64) * (SCHED_CAPACITY_SCALE as u64)) / (max_cap as u64);
    if raw == 0 {
        1u32
    } else if raw > (SCHED_CAPACITY_SCALE as u64) {
        SCHED_CAPACITY_SCALE
    } else {
        raw as u32
    }
}

pub fn schedutil_apply_cluster(cl: usize, target_idx: usize, rep_cpu: usize) {
    if cl >= EM_MAX_CLUSTERS {
        return;
    }
    let c = &EM_CLUSTERS[cl];
    let gov = c.gov_mode.load_relaxed();
    if gov == GOV_USERSPACE {
        return;
    }
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let desired: u32 = if gov == GOV_PERFORMANCE {
        (n_op - 1) as u32
    } else if gov == GOV_POWERSAVE {
        0u32
    } else if target_idx >= n_op {
        (n_op - 1) as u32
    } else {
        target_idx as u32
    };
    let old = c.cur_opp.swap(desired);
    if old != desired {
        let mask = c.cpu_mask.load_relaxed();
        let mut ci: usize = 0;
        while ci < MAX_CPUS
            invariant ci <= MAX_CPUS,
            decreases MAX_CPUS - ci,
        {
            if (mask & (1u64 << (ci as u64))) != 0 {
                let _ = CPU_PWR[ci].opp_trans.fetch_add(1);
            }
            ci += 1;
        }
        let _ = SCHEDUTIL_UPDATES.fetch_add(1);
        let khz = c.opp_khz[desired as usize].load_relaxed();
        let smc_id = SCMI_SMC_ID.load_relaxed();
        if smc_id != 0 {
            let _ = crate::psci::scmi_smc_doorbell(smc_id, ((cl as u64) << 32) | (desired as u64));
        }
        crate::trace::on_cpu_frequency(khz, rep_cpu);
    }
}

pub fn record_eas_placement() {
    let _ = EAS_PLACEMENTS.fetch_add(1);
}

pub fn record_eas_misfit() {
    let _ = EAS_MISFITS.fetch_add(1);
}

pub fn opp_power_mw(cpu: usize) -> u64 {
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let idx0 = c.cur_opp.load_relaxed() as usize;
    let idx = if idx0 >= n_op { n_op - 1 } else { idx0 };
    c.opp_mw[idx].load_relaxed()
}

pub fn account_opp_busy(cpu: usize, delta_ns: u64) -> u64 {
    if cpu >= MAX_CPUS || delta_ns == 0 {
        return 0;
    }
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let idx0 = c.cur_opp.load_relaxed() as usize;
    let idx = if idx0 >= n_op { n_op - 1 } else { idx0 };
    let stat_idx = if idx >= NUM_OPPS { NUM_OPPS - 1 } else { idx };
    let _ = CPU_PWR[cpu].opp_time_ns[stat_idx].fetch_add_relaxed(delta_ns);
    let mw = c.opp_mw[idx].load_relaxed();
    // microjoules = milliwatts * nanoseconds / 1_000_000
    (mw.saturating_mul(delta_ns)) / 1_000_000
}

pub fn set_cpu_opp_khz(cpu: usize, khz: u64) -> Option<u64> {
    if cpu >= MAX_CPUS {
        return None;
    }
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let mut best: usize = 0;
    let mut best_diff = u64::MAX;
    let mut i: usize = 0;
    while i < n_op
        invariant
            i <= n_op <= EM_MAX_OPPS,
            best < n_op,
        decreases n_op - i,
    {
        let okhz = c.opp_khz[i].load_relaxed();
        let diff = if okhz >= khz { okhz - khz } else { khz - okhz };
        if diff < best_diff {
            best_diff = diff;
            best = i;
        }
        i += 1;
    }
    c.gov_mode.store(GOV_USERSPACE);
    let old = c.cur_opp.swap(best as u32);
    if old != (best as u32) {
        let mask = c.cpu_mask.load_relaxed();
        let mut ci: usize = 0;
        while ci < MAX_CPUS
            invariant ci <= MAX_CPUS,
            decreases MAX_CPUS - ci,
        {
            if (mask & (1u64 << (ci as u64))) != 0 {
                let _ = CPU_PWR[ci].opp_trans.fetch_add(1);
            }
            ci += 1;
        }
    }
    Some(c.opp_khz[best].load_relaxed())
}

pub fn cpu_opp_khz(cpu: usize) -> u64 {
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let idx0 = c.cur_opp.load_relaxed() as usize;
    let idx = if idx0 >= n_op { n_op - 1 } else { idx0 };
    c.opp_khz[idx].load_relaxed()
}

pub fn cpu_min_opp_khz(cpu: usize) -> u64 {
    let cl = cpu_cluster(cpu);
    EM_CLUSTERS[cl].opp_khz[0].load_relaxed()
}

pub fn cpu_max_opp_khz(cpu: usize) -> u64 {
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    c.opp_khz[n_op - 1].load_relaxed()
}

pub fn set_cpu_governor(cpu: usize, name: &[u8]) -> vfs::Result<()> {
    if cpu >= MAX_CPUS {
        return Err(EINVAL);
    }
    let t = vfs::vops::bytes_trim(name);
    let mode = if vfs::vops::bytes_eq(t, b"schedutil") {
        GOV_SCHEDUTIL
    } else if vfs::vops::bytes_eq(t, b"userspace") {
        GOV_USERSPACE
    } else if vfs::vops::bytes_eq(t, b"performance") {
        GOV_PERFORMANCE
    } else if vfs::vops::bytes_eq(t, b"powersave") {
        GOV_POWERSAVE
    } else {
        return Err(EINVAL);
    };
    let cl = cpu_cluster(cpu);
    EM_CLUSTERS[cl].gov_mode.store(mode);
    if mode == GOV_PERFORMANCE || mode == GOV_POWERSAVE {
        schedutil_apply_cluster(cl, 0, cpu);
    }
    Ok(())
}

pub fn fmt_cpu_governor(cpu: usize) -> String {
    let cl = cpu_cluster(cpu);
    let mode = EM_CLUSTERS[cl].gov_mode.load_relaxed();
    match mode {
        1 => String::from("userspace\n"),
        2 => String::from("performance\n"),
        3 => String::from("powersave\n"),
        _ => String::from("schedutil\n"),
    }
}

pub fn fmt_cpufreq_avail_cpu(cpu: usize) -> String {
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let mut s = String::new();
    let mut i: usize = 0;
    while i < n_op
        invariant i <= n_op <= EM_MAX_OPPS,
        decreases n_op - i,
    {
        if i > 0 {
            s.push(' ');
        }
        vfs::vops::push_dec_u64(&mut s, c.opp_khz[i].load_relaxed());
        i += 1;
    }
    s.push('\n');
    s
}

pub fn fmt_cpufreq_opp_power_cpu(cpu: usize) -> String {
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let mut s = String::new();
    let mut i: usize = 0;
    while i < n_op
        invariant i <= n_op <= EM_MAX_OPPS,
        decreases n_op - i,
    {
        vfs::vops::push_dec_u64(&mut s, c.opp_khz[i].load_relaxed());
        s.push(' ');
        vfs::vops::push_dec_u64(&mut s, c.opp_mw[i].load_relaxed());
        s.push('\n');
        i += 1;
    }
    s
}

pub fn fmt_cluster_cpus_list(cl: usize, poss_cpus: usize) -> String {
    let mask = cluster_cpu_mask(cl);
    let lim = if poss_cpus > MAX_CPUS { MAX_CPUS } else { poss_cpus };
    let mut s = String::new();
    let mut first = true;
    let mut c: usize = 0;
    while c < lim
        invariant c <= lim <= MAX_CPUS,
        decreases lim - c,
    {
        if (mask & (1u64 << (c as u64))) != 0 {
            if !first {
                s.push(' ');
            }
            vfs::vops::push_dec_u64(&mut s, c as u64);
            first = false;
        }
        c += 1;
    }
    s.push('\n');
    s
}

pub fn proc_eas_read() -> String {
    let prof = match TOPOLOGY_PROFILE.load_relaxed() {
        1 => "dt",
        2 => "biglittle",
        3 => "s8elite",
        4 => "custom",
        _ => "symmetric",
    };
    let mut s = String::from("profile=");
    s.push_str(prof);
    s.push_str(" clusters=");
    vfs::vops::push_dec_u64(&mut s, EM_N_CLUSTERS.load_relaxed() as u64);
    s.push_str(" eas_placements=");
    vfs::vops::push_dec_u64(&mut s, EAS_PLACEMENTS.load_relaxed());
    s.push_str(" eas_misfits=");
    vfs::vops::push_dec_u64(&mut s, EAS_MISFITS.load_relaxed());
    s.push_str(" schedutil_updates=");
    vfs::vops::push_dec_u64(&mut s, SCHEDUTIL_UPDATES.load_relaxed());
    s.push_str(" scmi_smc=0x");
    vfs::vops::push_hex_u64(&mut s, SCMI_SMC_ID.load_relaxed());
    s.push_str(" scmi_shmem=0x");
    vfs::vops::push_hex_u64(&mut s, SCMI_SHMEM_PA.load_relaxed());
    s.push('\n');

    let poss = crate::percpu::possible();
    let lim = if poss > MAX_CPUS { MAX_CPUS } else { poss };
    let mut c: usize = 0;
    while c < lim
        invariant c <= lim <= MAX_CPUS,
        decreases lim - c,
    {
        let cl = cpu_cluster(c);
        let (rq_u, rq_min, rq_max) = crate::sched::cpu_rq_eas_stats(c);
        s.push_str("cpu");
        vfs::vops::push_dec_u64(&mut s, c as u64);
        s.push_str(" cluster=");
        vfs::vops::push_dec_u64(&mut s, cl as u64);
        s.push_str(" cap=");
        vfs::vops::push_dec_u64(&mut s, cpu_capacity(c) as u64);
        s.push_str(" freq_khz=");
        vfs::vops::push_dec_u64(&mut s, cpu_opp_khz(c));
        s.push_str(" gov=");
        let g = match EM_CLUSTERS[cl].gov_mode.load_relaxed() {
            1 => "userspace",
            2 => "performance",
            3 => "powersave",
            _ => "schedutil",
        };
        s.push_str(g);
        s.push_str(" rq_util=");
        vfs::vops::push_dec_u64(&mut s, rq_u as u64);
        s.push_str(" rq_umin=");
        vfs::vops::push_dec_u64(&mut s, rq_min as u64);
        s.push_str(" rq_umax=");
        vfs::vops::push_dec_u64(&mut s, if rq_max > UCLAMP_MAX_VAL { UCLAMP_MAX_VAL } else { rq_max } as u64);
        s.push('\n');
        c += 1;
    }
    s
}

pub fn fmt_cpuidle_name(state: usize) -> String {
    if state == 0 {
        String::from("C0-WFI\n")
    } else {
        String::from("C1-RET\n")
    }
}

pub fn fmt_cpuidle_u64(cpu: usize, state: usize, field: u8) -> String {
    let mut s = String::new();
    let v = match field {
        0 => if state == 0 { 1 } else { 50 },       // latency (us)
        1 => if state == 0 { 1 } else { 200 },      // residency (us)
        2 => if cpu < MAX_CPUS && state < NUM_CSTATES {
            CPU_PWR[cpu].cstate_usage[state].load_relaxed()
        } else {
            0
        },
        _ => if cpu < MAX_CPUS && state < NUM_CSTATES {
            CPU_PWR[cpu].cstate_time_us[state].load_relaxed()
        } else {
            0
        },
    };
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

pub fn fmt_cpufreq_time_in_state(cpu: usize) -> String {
    let mut s = String::new();
    if cpu >= MAX_CPUS {
        return s;
    }
    let cl = cpu_cluster(cpu);
    let c = &EM_CLUSTERS[cl];
    let n_op0 = c.n_opps.load_relaxed();
    let n_op = if n_op0 == 0 { 1 } else if n_op0 > EM_MAX_OPPS { EM_MAX_OPPS } else { n_op0 };
    let mut i: usize = 0;
    while i < n_op
        invariant
            cpu < MAX_CPUS,
            i <= n_op <= EM_MAX_OPPS,
        decreases n_op - i,
    {
        vfs::vops::push_dec_u64(&mut s, c.opp_khz[i].load_relaxed());
        s.push(' ');
        let stat_idx = if i >= NUM_OPPS { NUM_OPPS - 1 } else { i };
        vfs::vops::push_dec_u64(&mut s, CPU_PWR[cpu].opp_time_ns[stat_idx].load_relaxed() / 1_000_000);
        s.push('\n');
        i += 1;
    }
    s
}

pub fn fmt_cpufreq_total_trans(cpu: usize) -> String {
    let mut s = String::new();
    let v = if cpu < MAX_CPUS { CPU_PWR[cpu].opp_trans.load_relaxed() } else { 0 };
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

pub fn proc_lockstat_read() -> String {
    let mut s = String::from("# lockstat enabled=");
    vfs::vops::push_dec_u64(&mut s, if lockdep::lockstat_counters_enabled() { 1 } else { 0 });
    s.push_str(" classes=");
    vfs::vops::push_dec_u64(&mut s, lockdep::classes() as u64);
    s.push('\n');
    let mut cid: u32 = 1;
    while (cid as usize) <= lockdep::MAX_CLASSES
        invariant 1 <= cid <= (lockdep::MAX_CLASSES as u32) + 1,
        decreases (lockdep::MAX_CLASSES as u32) + 1 - cid,
    {
        let (name, acq, contend, wait_ns, max_wait_ns, hold_ns, max_hold_ns) = lockdep::lockstat_read_class(cid);
        if acq > 0 {
            s.push_str(name);
            s.push_str(" acq=");
            vfs::vops::push_dec_u64(&mut s, acq);
            s.push_str(" contend=");
            vfs::vops::push_dec_u64(&mut s, contend);
            s.push_str(" wait_ns=");
            vfs::vops::push_dec_u64(&mut s, wait_ns);
            s.push_str(" max_wait_ns=");
            vfs::vops::push_dec_u64(&mut s, max_wait_ns);
            s.push_str(" hold_ns=");
            vfs::vops::push_dec_u64(&mut s, hold_ns);
            s.push_str(" max_hold_ns=");
            vfs::vops::push_dec_u64(&mut s, max_hold_ns);
            s.push('\n');
        }
        cid += 1;
    }
    s
}

pub fn proc_lockstat_write(b: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EACCES);
    }
    let t = vfs::vops::bytes_trim(b);
    if vfs::vops::bytes_eq(t, b"1") || vfs::vops::bytes_eq(t, b"enable") {
        lockdep::lockstat_set_enabled(true);
        Ok(b.len())
    } else if vfs::vops::bytes_eq(t, b"0") || vfs::vops::bytes_eq(t, b"disable") {
        lockdep::lockstat_set_enabled(false);
        Ok(b.len())
    } else if vfs::vops::bytes_eq(t, b"reset") {
        lockdep::lockstat_reset();
        Ok(b.len())
    } else {
        Err(EINVAL)
    }
}

pub fn proc_syscalls_read() -> String {
    let mut s = String::from("# syscalls enabled=");
    vfs::vops::push_dec_u64(&mut s, if SYSCALL_HIST_ENABLED.enabled.load_relaxed() { 1 } else { 0 });
    s.push('\n');
    let mut nr: usize = 0;
    while nr < SYSCALL_HIST_SLOTS
        invariant nr <= SYSCALL_HIST_SLOTS,
        decreases SYSCALL_HIST_SLOTS - nr,
    {
        let row = SYSCALL_STATS.row(nr);
        let cnt = row.count.load_relaxed();
        if cnt > 0 {
            let err = row.err.load_relaxed();
            let tot = row.total_ns.load_relaxed();
            s.push_str("nr=");
            vfs::vops::push_dec_u64(&mut s, nr as u64);
            s.push_str(" count=");
            vfs::vops::push_dec_u64(&mut s, cnt);
            s.push_str(" err=");
            vfs::vops::push_dec_u64(&mut s, err);
            s.push_str(" total_ns=");
            vfs::vops::push_dec_u64(&mut s, tot);
            s.push_str(" hist=");
            let mut b: usize = 0;
            let mut first = true;
            while b < HIST_BUCKETS
                invariant b <= HIST_BUCKETS,
                decreases HIST_BUCKETS - b,
            {
                let v = row.buckets[b].load_relaxed();
                if v > 0 {
                    if !first {
                        s.push(',');
                    }
                    vfs::vops::push_dec_u64(&mut s, b as u64);
                    s.push(':');
                    vfs::vops::push_dec_u64(&mut s, v);
                    first = false;
                }
                b += 1;
            }
            s.push('\n');
        }
        nr += 1;
    }
    let mut c: usize = 0;
    while c < MAX_CPUS
        invariant c <= MAX_CPUS,
        decreases MAX_CPUS - c,
    {
        let mut tot: u64 = 0;
        let mut b: usize = 0;
        while b < HIST_BUCKETS
            invariant
                c < MAX_CPUS,
                b <= HIST_BUCKETS,
            decreases HIST_BUCKETS - b,
        {
            tot = tot.saturating_add(PERCPU_SYSCALL_BUCKETS[c].buckets[b].load_relaxed());
            b += 1;
        }
        if tot > 0 {
            s.push_str("cpu");
            vfs::vops::push_dec_u64(&mut s, c as u64);
            s.push_str(" total=");
            vfs::vops::push_dec_u64(&mut s, tot);
            s.push('\n');
        }
        c += 1;
    }
    s
}

pub fn proc_syscalls_write(b: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EACCES);
    }
    let t = vfs::vops::bytes_trim(b);
    if vfs::vops::bytes_eq(t, b"1") || vfs::vops::bytes_eq(t, b"enable") {
        SYSCALL_HIST_ENABLED.enabled.store(true);
        Ok(b.len())
    } else if vfs::vops::bytes_eq(t, b"0") || vfs::vops::bytes_eq(t, b"disable") {
        SYSCALL_HIST_ENABLED.enabled.store(false);
        Ok(b.len())
    } else if vfs::vops::bytes_eq(t, b"reset") {
        let mut nr: usize = 0;
        while nr < SYSCALL_HIST_SLOTS
            invariant nr <= SYSCALL_HIST_SLOTS,
            decreases SYSCALL_HIST_SLOTS - nr,
        {
            SYSCALL_STATS.row(nr).reset();
            nr += 1;
        }
        let mut c: usize = 0;
        while c < MAX_CPUS
            invariant c <= MAX_CPUS,
            decreases MAX_CPUS - c,
        {
            PERCPU_SYSCALL_BUCKETS[c].reset();
            c += 1;
        }
        Ok(b.len())
    } else {
        Err(EINVAL)
    }
}

pub fn proc_wakeups_read() -> String {
    let mut s = String::from("wake_irq:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_IRQ].load_relaxed());
    s.push_str("\nwake_timer:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_TIMER].load_relaxed());
    s.push_str("\nwake_ipi:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_IPI].load_relaxed());
    s.push_str("\nwake_futex:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_FUTEX].load_relaxed());
    s.push_str("\nwake_pipe_sock:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_PIPE_SOCK].load_relaxed());
    s.push_str("\nwake_signal:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_SIGNAL].load_relaxed());
    s.push_str("\nwake_other:\t");
    vfs::vops::push_dec_u64(&mut s, WAKE_REASONS[WAKE_OTHER].load_relaxed());
    s.push_str("\nnohz_stops:\t");
    vfs::vops::push_dec_u64(&mut s, NOHZ_STOPS.load_relaxed());
    s.push_str("\ntimerslack_saved:\t");
    vfs::vops::push_dec_u64(&mut s, TIMERSLACK_SAVED.load_relaxed());
    s.push_str("\ntimerslack_coalesced_ns:\t");
    vfs::vops::push_dec_u64(&mut s, TIMERSLACK_COALESCED_NS.load_relaxed());
    s.push_str("\nnohz_idle_hist:\t");
    let mut b: usize = 0;
    let mut first = true;
    while b < HIST_BUCKETS
        invariant b <= HIST_BUCKETS,
        decreases HIST_BUCKETS - b,
    {
        let v = NOHZ_IDLE_BUCKETS.buckets[b].load_relaxed();
        if v > 0 {
            if !first {
                s.push(',');
            }
            vfs::vops::push_dec_u64(&mut s, b as u64);
            s.push(':');
            vfs::vops::push_dec_u64(&mut s, v);
            first = false;
        }
        b += 1;
    }
    s.push('\n');
    s
}

pub fn proc_wakeups_write(b: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EACCES);
    }
    let t = vfs::vops::bytes_trim(b);
    if vfs::vops::bytes_eq(t, b"reset") {
        let mut r: usize = 0;
        while r < NUM_WAKE_REASONS
            invariant r <= NUM_WAKE_REASONS,
            decreases NUM_WAKE_REASONS - r,
        {
            WAKE_REASONS[r].store(0);
            r += 1;
        }
        NOHZ_STOPS.store(0);
        TIMERSLACK_SAVED.store(0);
        TIMERSLACK_COALESCED_NS.store(0);
        NOHZ_IDLE_BUCKETS.reset();
        Ok(b.len())
    } else {
        Err(EINVAL)
    }
}

} // verus!
