// SPDX-License-Identifier: Apache-2.0
//! NUMA memory policies, ARM64 POE protection keys, MTE tagged-address control,
//! SWIOTLB bounce buffers, memory hotplug state, and hwpoison sysfs/syscall support.
extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use image_mm_sched::mm_ext::{
    BtiHelpers, HwpoisonStats, MemBlockState, MemHotplugTable, MteCtrl, PkeyTable, SwiotlbPool,
    MAX_SWIOTLB_SLOTS, MEM_BLOCK_BYTES, PKEY_DISABLE_ACCESS, PKEY_DISABLE_WRITE, PROT_BTI,
    PROT_MTE, PR_MTE_TAG_SHIFT, PR_MTE_TCF_SYNC, PR_TAGGED_ADDR_ENABLE, PTE_GP,
    SWIOTLB_SLOT_BYTES, validate_tagged_addr_ctrl, vma_pte_bti_mte_flags,
};
use image_mm_sched::numa::{
    mask_first_set, mask_nth_set, mask_popcount, select_node, validate_mempolicy, MemPolicy,
    NumaTopology, MAX_NODES, MPOL_BIND, MPOL_DEFAULT, MPOL_F_ADDR, MPOL_F_GET_VALID,
    MPOL_F_MEMS_ALLOWED, MPOL_F_NODE, MPOL_INTERLEAVE, MPOL_LOCAL, MPOL_MF_MOVE,
    MPOL_MF_MOVE_ALL, MPOL_MF_STRICT, MPOL_MF_VALID, MPOL_MODE_FLAGS_MASK, MPOL_PREFERRED,
    MPOL_PREFERRED_MANY, MPOL_WEIGHTED_INTERLEAVE,
};
use image_mm_sched::usermm::{
    checked_page_up, frame_read_bytes_checked, frame_write_bytes_checked, page_chunk, page_down,
    PAGE, PROT_EXEC, PROT_READ, PROT_WRITE, TASK_SIZE,
};
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;
use vfs::vops;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const CAP_SYS_ADMIN_NR: u32 = crate::perm::CAP_SYS_ADMIN;
pub const CAP_SYS_NICE_NR: u32 = crate::perm::CAP_SYS_NICE;

#[derive(Clone, Copy)]
struct VmaPolicyRange {
    start: u64,
    end: u64,
    policy: MemPolicy,
}

#[derive(Clone)]
struct ProcNumaState {
    process_policy: MemPolicy,
    vma_policies: Vec<VmaPolicyRange>,
    interleave_seq: u64,
}

impl ProcNumaState {
    fn new() -> Self {
        ProcNumaState {
            process_policy: MemPolicy::default_policy(),
            vma_policies: Vec::new(),
            interleave_seq: 0,
        }
    }

    fn set_vma_policy(&mut self, start: u64, end: u64, policy: MemPolicy) {
        if start >= end {
            return;
        }
        let mut out: Vec<VmaPolicyRange> = Vec::new();
        let mut inserted = false;
        let n = self.vma_policies.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.vma_policies@.len(),
            decreases n - i,
        {
            let e = self.vma_policies[i];
            if e.end <= start {
                out.push(e);
            } else if e.start >= end {
                if !inserted {
                    out.push(VmaPolicyRange { start, end, policy });
                    inserted = true;
                }
                out.push(e);
            } else {
                if e.start < start {
                    out.push(VmaPolicyRange {
                        start: e.start,
                        end: start,
                        policy: e.policy,
                    });
                }
                if !inserted {
                    out.push(VmaPolicyRange { start, end, policy });
                    inserted = true;
                }
                if e.end > end {
                    out.push(VmaPolicyRange {
                        start: end,
                        end: e.end,
                        policy: e.policy,
                    });
                }
            }
            i += 1;
        }
        if !inserted {
            out.push(VmaPolicyRange { start, end, policy });
        }
        self.vma_policies = out;
    }

    fn policy_for_addr(&self, addr: u64) -> MemPolicy {
        let n = self.vma_policies.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.vma_policies@.len(),
            decreases n - i,
        {
            let e = self.vma_policies[i];
            if e.start <= addr && addr < e.end {
                return e.policy;
            }
            i += 1;
        }
        self.process_policy
    }

    /// The policy an mbind() set on the range holding `addr`, if any:
    /// __get_vma_policy(), which get_mempolicy(MPOL_F_ADDR) reports.
    fn vma_policy_at(&self, addr: u64) -> (r: Option<MemPolicy>)
        ensures
            r.is_some() ==> exists|i: int| 0 <= i < self.vma_policies@.len()
                && (#[trigger] self.vma_policies@[i]).start <= addr && addr < self.vma_policies@[i].end
                && self.vma_policies@[i].policy == r.unwrap(),
    {
        let n = self.vma_policies.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.vma_policies@.len(),
            decreases n - i,
        {
            let e = self.vma_policies[i];
            if e.start <= addr && addr < e.end {
                return Some(e.policy);
            }
            i += 1;
        }
        None
    }

    fn set_home_node_range(&mut self, start: u64, end: u64, home_node: i8) -> Result<(), i32> {
        if start >= end {
            return Ok(());
        }
        let mut pos = start;
        let n = self.vma_policies.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.vma_policies@.len(),
            decreases n - i,
        {
            let e = self.vma_policies[i];
            if e.end <= pos {
                i += 1;
                continue;
            }
            if e.start > pos {
                return Err(EOPNOTSUPP);
            }
            if e.policy.mode != MPOL_BIND && e.policy.mode != MPOL_PREFERRED_MANY {
                return Err(EOPNOTSUPP);
            }
            if e.end >= end {
                pos = end;
                break;
            }
            pos = e.end;
            i += 1;
        }
        if pos < end {
            return Err(EOPNOTSUPP);
        }

        let mut out: Vec<VmaPolicyRange> = Vec::new();
        let mut j: usize = 0;
        while j < n
            invariant
                0 <= j <= n,
                n == self.vma_policies@.len(),
            decreases n - j,
        {
            let e = self.vma_policies[j];
            if e.end <= start || e.start >= end {
                out.push(e);
            } else {
                if e.start < start {
                    out.push(VmaPolicyRange {
                        start: e.start,
                        end: start,
                        policy: e.policy,
                    });
                }
                let ms = if e.start > start { e.start } else { start };
                let me = if e.end < end { e.end } else { end };
                let mut npol = e.policy;
                npol.home_node = home_node;
                out.push(VmaPolicyRange {
                    start: ms,
                    end: me,
                    policy: npol,
                });
                if e.end > end {
                    out.push(VmaPolicyRange {
                        start: end,
                        end: e.end,
                        policy: e.policy,
                    });
                }
            }
            j += 1;
        }
        self.vma_policies = out;
        Ok(())
    }
}

#[derive(Clone, Copy)]
struct VmaPkeyRange {
    start: u64,
    end: u64,
    pkey: u8,
}

#[derive(Clone)]
struct ProcPkeyState {
    table: PkeyTable,
    vma_pkeys: Vec<VmaPkeyRange>,
}

impl ProcPkeyState {
    fn new() -> Self {
        ProcPkeyState {
            table: PkeyTable::new(),
            vma_pkeys: Vec::new(),
        }
    }

    fn set_range_pkey(&mut self, start: u64, end: u64, pkey: u8) {
        if start >= end {
            return;
        }
        let mut out: Vec<VmaPkeyRange> = Vec::new();
        let mut inserted = false;
        let n = self.vma_pkeys.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.vma_pkeys@.len(),
            decreases n - i,
        {
            let e = self.vma_pkeys[i];
            if e.end <= start {
                out.push(e);
            } else if e.start >= end {
                if !inserted {
                    out.push(VmaPkeyRange { start, end, pkey });
                    inserted = true;
                }
                out.push(e);
            } else {
                if e.start < start {
                    out.push(VmaPkeyRange {
                        start: e.start,
                        end: start,
                        pkey: e.pkey,
                    });
                }
                if !inserted {
                    out.push(VmaPkeyRange { start, end, pkey });
                    inserted = true;
                }
                if e.end > end {
                    out.push(VmaPkeyRange {
                        start: end,
                        end: e.end,
                        pkey: e.pkey,
                    });
                }
            }
            i += 1;
        }
        if !inserted {
            out.push(VmaPkeyRange { start, end, pkey });
        }
        self.vma_pkeys = out;
    }

    fn pkey_for_va(&self, va: u64) -> u8 {
        let n = self.vma_pkeys.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.vma_pkeys@.len(),
            decreases n - i,
        {
            let e = self.vma_pkeys[i];
            if e.start <= va && va < e.end {
                return e.pkey;
            }
            i += 1;
        }
        0u8
    }
}

#[derive(Clone, Copy)]
struct SwiotlbMapMeta {
    orig_pa: u64,
    len: usize,
    start_slot: usize,
    n_slots: usize,
}

struct SwiotlbState {
    pool: SwiotlbPool,
    base_va: u64,
    base_pa: u64,
    order: usize,
    maps: BTreeMap<u64, SwiotlbMapMeta>,
}

impl SwiotlbState {
    const fn new() -> (s: Self)
        ensures
            s.pool.spec_wf(),
    {
        SwiotlbState {
            pool: SwiotlbPool::new(0),
            base_va: 0,
            base_pa: 0,
            order: 0,
            maps: BTreeMap::new(),
        }
    }
}

struct NumaTopoInv;
impl LockInv<NumaTopology> for NumaTopoInv {
    open spec fn inv(v: &NumaTopology) -> bool {
        v.spec_wf()
    }
}

struct MemHotplugInv;
impl LockInv<MemHotplugTable> for MemHotplugInv {
    open spec fn inv(v: &MemHotplugTable) -> bool {
        v.spec_wf()
    }
}

struct HwpoisonInv;
impl LockInv<HwpoisonStats> for HwpoisonInv {
    open spec fn inv(v: &HwpoisonStats) -> bool {
        v.spec_wf()
    }
}

struct SwiotlbInv;
impl LockInv<SwiotlbState> for SwiotlbInv {
    closed spec fn inv(v: &SwiotlbState) -> bool {
        v.pool.spec_wf()
    }
}

exec static NUMA_TOPO_CLASS: LockClass = LockClass::new("numa_topo");
exec static NUMA_TOPO: SpinLock<NumaTopology, NumaTopoInv> =
    SpinLock::new_inv(&NUMA_TOPO_CLASS, NumaTopology::default_single_node(1, 0));

exec static NUMA_PROC_CLASS: LockClass = LockClass::new("numa_proc");
exec static NUMA_PROC: SpinLock<BTreeMap<u32, ProcNumaState>> =
    SpinLock::new(&NUMA_PROC_CLASS, BTreeMap::new());
exec static NUMA_PROC_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

exec static PKEY_PROC_CLASS: LockClass = LockClass::new("pkey_proc");
exec static PKEY_PROC: SpinLock<BTreeMap<u32, ProcPkeyState>> =
    SpinLock::new(&PKEY_PROC_CLASS, BTreeMap::new());
pub exec static PKEY_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

exec static MTE_PROC_CLASS: LockClass = LockClass::new("mte_proc");
exec static MTE_PROC: SpinLock<BTreeMap<u32, MteCtrl>> =
    SpinLock::new(&MTE_PROC_CLASS, BTreeMap::new());
exec static MTE_PROC_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

exec static HOTPLUG_CLASS: LockClass = LockClass::new("mem_hotplug");
exec static MEM_HOTPLUG: SpinLock<MemHotplugTable, MemHotplugInv> =
    SpinLock::new_inv(&HOTPLUG_CLASS, MemHotplugTable::new());

exec static HWPOISON_CLASS: LockClass = LockClass::new("hwpoison_stats");
exec static HWPOISON: SpinLock<HwpoisonStats, HwpoisonInv> =
    SpinLock::new_inv(&HWPOISON_CLASS, HwpoisonStats::new());

exec static SWIOTLB_CLASS: LockClass = LockClass::new("swiotlb");
exec static SWIOTLB: SpinLock<SwiotlbState, SwiotlbInv> =
    SpinLock::new_inv(&SWIOTLB_CLASS, SwiotlbState::new());

exec static WEIGHTS_CLASS: LockClass = LockClass::new("numa_weights");
exec static NODE_WEIGHTS: SpinLock<[u8; MAX_NODES]> = SpinLock::new(&WEIGHTS_CLASS, [1u8; MAX_NODES]);
exec static WEIGHTED_AUTO: AtomicBoolCell = AtomicBoolCell::new(true);

exec static NUMA_HIT: AtomicU64Cell = AtomicU64Cell::new(0);
exec static NUMA_MISS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static NUMA_FOREIGN: AtomicU64Cell = AtomicU64Cell::new(0);
exec static INTERLEAVE_HIT: AtomicU64Cell = AtomicU64Cell::new(0);
exec static LOCAL_NODE: AtomicU64Cell = AtomicU64Cell::new(0);
exec static OTHER_NODE: AtomicU64Cell = AtomicU64Cell::new(0);
exec static COMPACT_RUNS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static RECLAIM_RUNS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static POISONS_CLASS: LockClass = LockClass::new("hwpoison_pfns");
exec static POISON_PFNS: SpinLock<Vec<u64>> = SpinLock::new(&POISONS_CLASS, Vec::new());

fn current_pid_or_zero() -> u32 {
    match crate::process::current_process() {
        Some(p) => p.pid,
        None => 0u32,
    }
}

fn current_tid_or_pid() -> u32 {
    match crate::process::current_thread() {
        Some(t) => t.tid,
        None => current_pid_or_zero(),
    }
}

fn current_online_mask() -> (mask: u64)
    ensures
        (mask & 1u64) != 0u64,
        (mask & 0xffu64) != 0u64,
        (mask & !0xffu64) == 0u64,
{
    let g = NUMA_TOPO.lock_irqsave_inv();
    let m = g.borrow().online_mask;
    g.unlock();
    proof {
        assert((m & 0xffu64) != 0u64) by (bit_vector)
            requires (m & 1u64) != 0u64;
    }
    m
}

pub fn init() {
    let cpus = crate::smp::possible();
    let total_bytes = (crate::memory::total_kb() as u64).saturating_mul(1024u64);
    init_topology_from_fdt(cpus, total_bytes);
}

pub fn init_topology_from_fdt(ncpus: usize, total_ram_bytes: u64) {
    let pages = total_ram_bytes / PAGE;
    let topo = NumaTopology::default_single_node(ncpus, pages);
    {
        let mut g = NUMA_TOPO.lock_irqsave_inv();
        *g.borrow_mut() = topo;
        g.unlock();
    }
    let hp = MemHotplugTable::init(total_ram_bytes);
    {
        let mut hg = MEM_HOTPLUG.lock_irqsave_inv();
        *hg.borrow_mut() = hp;
        hg.unlock();
    }
    if total_ram_bytes > 0u64 && crate::memory::total_kb() > 0usize {
        swiotlb_init();
    }
}

pub fn on_process_exit(pid: u32) {
    if NUMA_PROC_ACTIVE.load_relaxed() {
        NUMA_PROC.lock_irqsave().remove(&pid);
    }
    if PKEY_ACTIVE.load_relaxed() {
        PKEY_PROC.lock_irqsave().remove(&pid);
    }
    if MTE_PROC_ACTIVE.load_relaxed() {
        MTE_PROC.lock_irqsave().remove(&pid);
    }
}

pub fn on_fork_inherit(parent_pid: u32, child_pid: u32) {
    if NUMA_PROC_ACTIVE.load_relaxed() {
        let numa_copy = match NUMA_PROC.lock_irqsave().get(&parent_pid) {
            Some(st) => Some(st.clone()),
            None => None,
        };
        if let Some(st) = numa_copy {
            NUMA_PROC.lock_irqsave().insert(child_pid, st);
        }
    }

    if PKEY_ACTIVE.load_relaxed() {
        let pkey_copy = match PKEY_PROC.lock_irqsave().get(&parent_pid) {
            Some(st) => Some(st.clone()),
            None => None,
        };
        if let Some(st) = pkey_copy {
            PKEY_PROC.lock_irqsave().insert(child_pid, st);
        }
    }

    if MTE_PROC_ACTIVE.load_relaxed() {
        let mte_copy = match MTE_PROC.lock_irqsave().get(&parent_pid) {
            Some(&c) => Some(c),
            None => None,
        };
        if let Some(c) = mte_copy {
            MTE_PROC.lock_irqsave().insert(child_pid, c);
        }
    }
}

pub fn select_node_for_current(va: u64) -> u8 {
    let pid = current_pid_or_zero();
    let cpu = crate::percpu::this_cpu();
    let (online_mask, cur_node) = {
        let g = NUMA_TOPO.lock_irqsave_inv();
        let m = g.borrow().online_mask;
        let cn = g.borrow().cpu_node(cpu);
        g.unlock();
        proof {
            assert((m & 0xffu64) != 0u64) by (bit_vector)
                requires (m & 1u64) != 0u64;
        }
        (m, cn)
    };
    let (pol, il_idx) = {
        let mut np = NUMA_PROC.lock_irqsave();
        if let Some(st) = np.get_mut(&pid) {
            let p = st.policy_for_addr(va);
            let seq = st.interleave_seq;
            st.interleave_seq = seq.wrapping_add(1u64);
            (p, seq)
        } else {
            (MemPolicy::default_policy(), 0u64)
        }
    };
    let chosen = select_node(&pol, online_mask, cur_node, il_idx);
    NUMA_HIT.fetch_add(1u64);
    if pol.mode == MPOL_INTERLEAVE || pol.mode == MPOL_WEIGHTED_INTERLEAVE {
        INTERLEAVE_HIT.fetch_add(1u64);
    }
    if chosen == cur_node {
        LOCAL_NODE.fetch_add(1u64);
    } else {
        OTHER_NODE.fetch_add(1u64);
    }
    chosen
}

fn read_user_nodemask(nodemask_ptr: u64, maxnode: u64) -> Result<u64, i32> {
    if nodemask_ptr == 0u64 {
        return Ok(0u64);
    }
    if maxnode == 0u64 || maxnode > 32768u64 {
        return Err(EINVAL);
    }
    let nr_bits = maxnode - 1u64;
    if nr_bits == 0u64 {
        return Ok(0u64);
    }
    let nlongs = ((nr_bits + 63u64) / 64u64) as usize;
    if !crate::uaccess::access_ok(nodemask_ptr, nlongs * 8usize) {
        return Err(EFAULT);
    }
    let mut word0 = match crate::uaccess::read_val::<u64>(nodemask_ptr) {
        Ok(v) => v,
        Err(()) => return Err(EFAULT),
    };
    if nr_bits < 64u64 {
        proof {
            assert((1u64 << nr_bits) >= 1u64) by (bit_vector)
                requires nr_bits < 64u64;
        }
        let mask = (1u64 << nr_bits) - 1u64;
        word0 = word0 & mask;
    }
    let mut i: usize = 1;
    while i < nlongs
        invariant
            1 <= i <= nlongs,
        decreases nlongs - i,
    {
        let off = (i as u64).saturating_mul(8u64);
        let addr = match nodemask_ptr.checked_add(off) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        if crate::uaccess::read_val::<u64>(addr).is_err() {
            return Err(EFAULT);
        }
        i += 1;
    }
    Ok(word0)
}

fn write_user_nodemask(nodemask_ptr: u64, maxnode: u64, mask: u64) -> Result<(), i32> {
    if nodemask_ptr == 0u64 {
        return Ok(());
    }
    if maxnode < 2u64 || maxnode > 32768u64 {
        return Err(EINVAL);
    }
    let nr_bits = maxnode - 1u64;
    if nr_bits < 64u64 {
        proof {
            assert((1u64 << nr_bits) >= 1u64) by (bit_vector)
                requires nr_bits < 64u64;
        }
        let fit_mask = (1u64 << nr_bits) - 1u64;
        if (mask & !fit_mask) != 0u64 {
            return Err(EINVAL);
        }
    }
    let nlongs = ((nr_bits + 63u64) / 64u64) as usize;
    if !crate::uaccess::access_ok(nodemask_ptr, nlongs * 8usize) {
        return Err(EFAULT);
    }
    if crate::uaccess::write_val::<u64>(nodemask_ptr, &mask).is_err() {
        return Err(EFAULT);
    }
    let zero: u64 = 0u64;
    let mut i: usize = 1;
    while i < nlongs
        invariant
            1 <= i <= nlongs,
        decreases nlongs - i,
    {
        let off = (i as u64).saturating_mul(8u64);
        let addr = match nodemask_ptr.checked_add(off) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        if crate::uaccess::write_val::<u64>(addr, &zero).is_err() {
            return Err(EFAULT);
        }
        i += 1;
    }
    Ok(())
}

fn split_mode_and_flags(raw_mode: u64) -> Result<(u16, u16), i32> {
    let flags_bits = raw_mode & (MPOL_MODE_FLAGS_MASK as u64);
    let base = raw_mode & !(MPOL_MODE_FLAGS_MASK as u64);
    if base > (u16::MAX as u64) {
        return Err(EINVAL);
    }
    Ok((base as u16, flags_bits as u16))
}

pub fn sys_set_mempolicy(mode_arg: i32, nodemask_ptr: u64, maxnode: u64) -> Result<i64, i32> {
    let (base_mode, mode_flags) = split_mode_and_flags((mode_arg as u32) as u64)?;
    let nodemask = read_user_nodemask(nodemask_ptr, maxnode)?;
    let online_mask = current_online_mask();
    let mut pol = validate_mempolicy(base_mode, mode_flags, nodemask, online_mask)?;
    pol.weights = *NODE_WEIGHTS.lock_irqsave();
    let pid = current_pid_or_zero();
    let mut np = NUMA_PROC.lock_irqsave();
    if let Some(st) = np.get_mut(&pid) {
        st.process_policy = pol;
    } else {
        let mut st = ProcNumaState::new();
        st.process_policy = pol;
        np.insert(pid, st);
        NUMA_PROC_ACTIVE.store(true);
    }
    Ok(0)
}

pub fn sys_get_mempolicy(
    mode_ptr: u64,
    nodemask_ptr: u64,
    maxnode: u64,
    addr: u64,
    flags: u64,
) -> Result<i64, i32> {
    if (flags & !(MPOL_F_GET_VALID as u64)) != 0u64 {
        return Err(EINVAL);
    }
    let f32 = flags as u32;
    if (f32 & MPOL_F_MEMS_ALLOWED) != 0u32 {
        if (f32 & (MPOL_F_NODE | MPOL_F_ADDR)) != 0u32 || addr != 0u64 {
            return Err(EINVAL);
        }
        let online_mask = current_online_mask();
        if mode_ptr != 0u64 {
            if !crate::uaccess::access_ok(mode_ptr, 4usize) {
                return Err(EFAULT);
            }
            let z: i32 = 0;
            if crate::uaccess::write_val::<i32>(mode_ptr, &z).is_err() {
                return Err(EFAULT);
            }
        }
        write_user_nodemask(nodemask_ptr, maxnode, online_mask)?;
        return Ok(0);
    }
    if (f32 & MPOL_F_ADDR) == 0u32 && addr != 0u64 {
        return Err(EINVAL);
    }

    let pid = current_pid_or_zero();
    let online_mask = current_online_mask();
    let cur_cpu = crate::percpu::this_cpu();
    let cur_node = {
        let tg = NUMA_TOPO.lock_irqsave_inv();
        let cn = tg.borrow().cpu_node(cur_cpu);
        tg.unlock();
        cn
    };

    if (f32 & MPOL_F_ADDR) != 0u32 {
        let mm = match crate::process::current_mm() {
            Some(m) => m,
            None => return Err(EFAULT),
        };
        let mapped = {
            let g = mm.lock();
            g.find(addr).is_some()
        };
        if !mapped {
            return Err(EFAULT);
        }
    }

    let (pol, il_seq) = {
        let np = NUMA_PROC.lock_irqsave();
        match np.get(&pid) {
            Some(st) => {
                // do_get_mempolicy(): with MPOL_F_ADDR, a range mbind() never
                // set reports the default policy, not the task's.
                let p = if (f32 & MPOL_F_ADDR) != 0u32 {
                    match st.vma_policy_at(addr) {
                        Some(vp) => vp,
                        None => MemPolicy::default_policy(),
                    }
                } else {
                    st.process_policy
                };
                (p, st.interleave_seq)
            }
            None => (MemPolicy::default_policy(), 0u64),
        }
    };

    let out_mode: i32 = if (f32 & MPOL_F_NODE) != 0u32 {
        if (f32 & MPOL_F_ADDR) != 0u32 {
            select_node(&pol, online_mask, cur_node, il_seq) as i32
        } else if pol.mode == MPOL_INTERLEAVE || pol.mode == MPOL_WEIGHTED_INTERLEAVE {
            select_node(&pol, online_mask, cur_node, il_seq) as i32
        } else {
            return Err(EINVAL);
        }
    } else {
        ((pol.mode as u32) | (pol.flags as u32)) as i32
    };

    // get_policy_nodemask(): empty for the default policy and MPOL_LOCAL
    // (which MPOL_PREFERRED with no node becomes), else the policy's nodes.
    let out_mask = if pol.mode == MPOL_DEFAULT || pol.mode == MPOL_LOCAL {
        0u64
    } else {
        pol.nodemask
    };

    if mode_ptr != 0u64 {
        if !crate::uaccess::access_ok(mode_ptr, 4usize) {
            return Err(EFAULT);
        }
        if crate::uaccess::write_val::<i32>(mode_ptr, &out_mode).is_err() {
            return Err(EFAULT);
        }
    }
    write_user_nodemask(nodemask_ptr, maxnode, out_mask)?;
    Ok(0)
}

pub fn sys_mbind(
    start: u64,
    len: u64,
    mode_arg: u64,
    nodemask_ptr: u64,
    maxnode: u64,
    flags: u32,
) -> Result<i64, i32> {
    if (flags & !MPOL_MF_VALID) != 0u32 {
        return Err(EINVAL);
    }
    if (flags & MPOL_MF_MOVE_ALL) != 0u32
        && !crate::perm::has(CAP_SYS_NICE_NR)
        && !crate::perm::has(CAP_SYS_ADMIN_NR)
    {
        return Err(EPERM);
    }
    if (start & (PAGE - 1u64)) != 0u64 {
        return Err(EINVAL);
    }
    let aligned_len = match checked_page_up(len) {
        Ok(v) => v,
        Err(_) => return Err(EINVAL),
    };
    let end = match start.checked_add(aligned_len) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if end > TASK_SIZE {
        return Err(EINVAL);
    }
    let (base_mode, mode_flags) = split_mode_and_flags(mode_arg)?;
    let nodemask = read_user_nodemask(nodemask_ptr, maxnode)?;
    let online_mask = current_online_mask();
    let mut pol = validate_mempolicy(base_mode, mode_flags, nodemask, online_mask)?;
    pol.weights = *NODE_WEIGHTS.lock_irqsave();

    if aligned_len == 0u64 {
        return Ok(0);
    }
    let mm = match crate::process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let mapped = {
        let g = mm.lock();
        g.is_mapped(start, end)
    };
    if !mapped {
        return Err(ENOMEM);
    }
    if (flags & MPOL_MF_STRICT) != 0u32 && (pol.mode == MPOL_BIND || pol.nodemask != 0u64) {
        let cur_cpu = crate::percpu::this_cpu();
        let cur_node = {
            let tg = NUMA_TOPO.lock_irqsave_inv();
            let cn = tg.borrow().cpu_node(cur_cpu);
            tg.unlock();
            cn
        };
        if (flags & (MPOL_MF_MOVE | MPOL_MF_MOVE_ALL)) == 0u32
            && (pol.nodemask & (1u64 << (cur_node as u64))) == 0u64
        {
            return Err(EIO);
        }
    }

    let pid = current_pid_or_zero();
    let mut np = NUMA_PROC.lock_irqsave();
    if let Some(st) = np.get_mut(&pid) {
        st.set_vma_policy(start, end, pol);
    } else {
        let mut st = ProcNumaState::new();
        st.set_vma_policy(start, end, pol);
        np.insert(pid, st);
        NUMA_PROC_ACTIVE.store(true);
    }
    Ok(0)
}

pub fn sys_set_mempolicy_home_node(
    start: u64,
    len: u64,
    home_node: u64,
    flags: u64,
) -> Result<i64, i32> {
    if flags != 0u64 || (start & (PAGE - 1u64)) != 0u64 || len == 0u64 {
        return Err(EINVAL);
    }
    let aligned_len = match checked_page_up(len) {
        Ok(v) => v,
        Err(_) => return Err(EINVAL),
    };
    let end = match start.checked_add(aligned_len) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if end > TASK_SIZE {
        return Err(EINVAL);
    }
    let online_mask = current_online_mask();
    if home_node >= (MAX_NODES as u64) || ((online_mask >> home_node) & 1u64) == 0u64 {
        return Err(EINVAL);
    }
    let mm = match crate::process::current_mm() {
        Some(m) => m,
        None => return Err(ENOMEM),
    };
    let mapped = {
        let g = mm.lock();
        g.is_mapped(start, end)
    };
    if !mapped {
        return Err(ENOMEM);
    }

    let pid = current_pid_or_zero();
    let mut np = NUMA_PROC.lock_irqsave();
    match np.get_mut(&pid) {
        Some(st) => {
            st.set_home_node_range(start, end, home_node as i8)?;
            Ok(0)
        }
        None => Err(EOPNOTSUPP),
    }
}

pub fn sys_migrate_pages(
    pid: i32,
    maxnode: u64,
    old_nodes_ptr: u64,
    new_nodes_ptr: u64,
) -> Result<i64, i32> {
    // kernel_migrate_pages(): both masks are read first (a NULL mask is
    // empty), then the task is found (no task for a negative pid: ESRCH).
    let _old_mask = read_user_nodemask(old_nodes_ptr, maxnode)?;
    let new_mask = read_user_nodemask(new_nodes_ptr, maxnode)?;
    let target = if pid == 0i32 {
        match crate::process::current_process() {
            Some(p) => p,
            None => return Err(ESRCH),
        }
    } else if pid < 0i32 {
        return Err(ESRCH);
    } else {
        match crate::process::find_process(pid as u32) {
            Some(p) => p,
            None => return Err(ESRCH),
        }
    };
    if pid != 0i32 && target.pid != current_pid_or_zero() {
        let cur = crate::perm::current();
        let tc = target.cred();
        if !cur.has(CAP_SYS_NICE_NR)
            && !cur.has(CAP_SYS_ADMIN_NR)
            && cur.euid != tc.uid
            && cur.euid != tc.suid
            && cur.uid != tc.uid
            && cur.uid != tc.suid
        {
            return Err(EPERM);
        }
    }
    let online_mask = current_online_mask();
    // Nodes outside the task's allowed set need CAP_SYS_NICE.
    if (new_mask & !online_mask) != 0u64 && !crate::perm::has(CAP_SYS_NICE_NR) {
        return Err(EPERM);
    }
    if (new_mask & online_mask) == 0u64 {
        return Err(EINVAL);
    }
    Ok(0)
}

pub fn sys_move_pages(
    pid: i32,
    nr_pages: u64,
    pages_ptr: u64,
    nodes_ptr: u64,
    status_ptr: u64,
    flags: i32,
) -> Result<i64, i32> {
    if pid < 0i32 {
        return Err(EINVAL);
    }
    let uflags = flags as u32;
    if (uflags & !(MPOL_MF_MOVE | MPOL_MF_MOVE_ALL)) != 0u32 {
        return Err(EINVAL);
    }
    if (uflags & MPOL_MF_MOVE_ALL) != 0u32
        && !crate::perm::has(CAP_SYS_NICE_NR)
        && !crate::perm::has(CAP_SYS_ADMIN_NR)
    {
        return Err(EPERM);
    }
    let target = if pid == 0i32 {
        match crate::process::current_process() {
            Some(p) => p,
            None => return Err(ESRCH),
        }
    } else {
        match crate::process::find_process(pid as u32) {
            Some(p) => p,
            None => return Err(ESRCH),
        }
    };
    if nodes_ptr != 0u64 && pid != 0i32 && target.pid != current_pid_or_zero() {
        let cur = crate::perm::current();
        let tc = target.cred();
        if !cur.has(CAP_SYS_NICE_NR)
            && !cur.has(CAP_SYS_ADMIN_NR)
            && cur.euid != tc.uid
            && cur.euid != tc.suid
            && cur.uid != tc.uid
            && cur.uid != tc.suid
        {
            return Err(EPERM);
        }
    }
    if nr_pages == 0u64 {
        return Ok(0);
    }
    if nr_pages > 65536u64 {
        return Err(ENOMEM);
    }
    if pages_ptr == 0u64 || status_ptr == 0u64 {
        return Err(EFAULT);
    }
    let n = nr_pages as usize;
    if !crate::uaccess::access_ok(pages_ptr, n * 8usize)
        || !crate::uaccess::access_ok(status_ptr, n * 4usize)
        || (nodes_ptr != 0u64 && !crate::uaccess::access_ok(nodes_ptr, n * 4usize))
    {
        return Err(EFAULT);
    }

    let mut addrs: Vec<u64> = Vec::with_capacity(n);
    let mut target_nodes: Vec<i32> = Vec::new();
    let online_mask = current_online_mask();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            addrs@.len() == i,
        decreases n - i,
    {
        let off_p = (i as u64).checked_mul(8u64).ok_or(EFAULT)?;
        let p_addr = match pages_ptr.checked_add(off_p) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        let va = match crate::uaccess::read_val::<u64>(p_addr) {
            Ok(v) => v,
            Err(()) => return Err(EFAULT),
        };
        addrs.push(crate::uaccess::untagged_user_va(va));
        if nodes_ptr != 0u64 {
            let off_n = (i as u64).checked_mul(4u64).ok_or(EFAULT)?;
            let n_addr = match nodes_ptr.checked_add(off_n) {
                Some(a) => a,
                None => return Err(EFAULT),
            };
            let dst_node = match crate::uaccess::read_val::<i32>(n_addr) {
                Ok(v) => v,
                Err(()) => return Err(EFAULT),
            };
            if dst_node < 0i32
                || dst_node >= (MAX_NODES as i32)
                || ((online_mask >> (dst_node as u64)) & 1u64) == 0u64
            {
                return Err(ENODEV);
            }
            target_nodes.push(dst_node);
        }
        i += 1;
    }

    let mm = target.mm.lock_irqsave().clone();
    let mut statuses: Vec<i32> = Vec::with_capacity(n);
    {
        let g = mm.lock();
        let mut j: usize = 0;
        while j < n
            invariant
                0 <= j <= n,
                addrs@.len() == n,
                statuses@.len() == j,
            decreases n - j,
        {
            let va = addrs[j];
            let st = if va >= TASK_SIZE || g.find(va).is_none() {
                -EFAULT
            } else if !g.has_page(page_down(va)) {
                -ENOENT
            } else if nodes_ptr != 0u64 && j < target_nodes.len() {
                target_nodes[j]
            } else {
                0i32
            };
            statuses.push(st);
            j += 1;
        }
    }

    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            statuses@.len() == n,
        decreases n - k,
    {
        let off_s = (k as u64).checked_mul(4u64).ok_or(EFAULT)?;
        let s_addr = match status_ptr.checked_add(off_s) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        let st = statuses[k];
        if crate::uaccess::write_val::<i32>(s_addr, &st).is_err() {
            return Err(EFAULT);
        }
        k += 1;
    }
    Ok(0)
}

fn push_policy_name_and_mask(out: &mut String, pol: &MemPolicy) {
    match pol.mode {
        MPOL_DEFAULT => {
            out.push_str("default");
            return;
        }
        MPOL_PREFERRED => out.push_str("prefer:"),
        MPOL_BIND => out.push_str("bind:"),
        MPOL_INTERLEAVE => out.push_str("interleave:"),
        MPOL_LOCAL => {
            out.push_str("local");
            return;
        }
        MPOL_PREFERRED_MANY => out.push_str("prefer (many):"),
        MPOL_WEIGHTED_INTERLEAVE => out.push_str("weighted interleave:"),
        _ => {
            out.push_str("default");
            return;
        }
    }
    if pol.nodemask == 0u64 {
        vops::push_dec_u64(out, pol.preferred_node as u64);
        return;
    }
    let cnt = mask_popcount(pol.nodemask);
    if cnt <= 1u32 {
        let first = match mask_first_set(pol.nodemask) {
            Some(b) => b,
            None => 0u8,
        };
        vops::push_dec_u64(out, first as u64);
        return;
    }
    let mut k: u32 = 0;
    while k < cnt
        invariant
            0 <= k <= cnt,
        decreases cnt - k,
    {
        if k > 0u32 {
            out.push(',');
        }
        let bit = match mask_nth_set(pol.nodemask, k) {
            Some(b) => b,
            None => 0u8,
        };
        vops::push_dec_u64(out, bit as u64);
        k += 1u32;
    }
}

pub fn format_numa_maps(pid: u32) -> String {
    let Some(p) = crate::process::find_process(pid) else {
        return String::new();
    };
    let st = {
        let np = NUMA_PROC.lock_irqsave();
        match np.get(&pid) {
            Some(s) => s.clone(),
            None => ProcNumaState::new(),
        }
    };
    let mm = p.mm.lock_irqsave().clone();
    let g = mm.lock();
    let mut out = String::new();
    let vkeys = vops::btree_keys(&g.vmas);
    let mut vki: usize = 0;
    while vki < vkeys.len()
        invariant 0 <= vki <= vkeys@.len(),
        decreases vkeys@.len() - vki,
    {
        let v_opt = g.vmas.get(&vkeys[vki]);
        vki += 1;
        let Some(v) = v_opt else { continue; };
        let pol = st.policy_for_addr(v.start);
        let stats = crate::usermm::smaps_vma_stats(&g, v);
        let rss_pages = stats.rss_kb / 4u64;
        let anon_pages = stats.anonymous_kb / 4u64;
        let dirty_pages = stats.private_dirty_kb.saturating_add(stats.shared_dirty_kb) / 4u64;
        let mapped_pages = rss_pages.saturating_sub(anon_pages);

        vops::push_hex_u64_padded(&mut out, v.start, 8usize, false);
        out.push(' ');
        push_policy_name_and_mask(&mut out, &pol);

        if let Some((ref f, _)) = v.file {
            out.push_str(" file=");
            out.push_str(f.path.as_str());
        } else if let Some((name, _, _)) = v.special {
            out.push_str(" file=");
            out.push_str(name);
        } else if v.is_brk {
            out.push_str(" heap");
        } else if v.grows_down {
            out.push_str(" stack");
        } else {
            out.push_str(" anon=");
            vops::push_dec_u64(&mut out, anon_pages);
        }
        if v.file.is_some() && anon_pages > 0u64 {
            out.push_str(" anon=");
            vops::push_dec_u64(&mut out, anon_pages);
        }
        if dirty_pages > 0u64 {
            out.push_str(" dirty=");
            vops::push_dec_u64(&mut out, dirty_pages);
        }
        if mapped_pages > 0u64 {
            out.push_str(" mapped=");
            vops::push_dec_u64(&mut out, mapped_pages);
        }
        if rss_pages > 0u64 {
            out.push_str(" N0=");
            vops::push_dec_u64(&mut out, rss_pages);
        }
        out.push_str(" kernelpagesize_kB=4\n");
    }
    vops::drop_val(g);
    out
}

// ---- ARM64 POE Protection Keys ---------------------------------------------

pub fn sys_pkey_alloc(flags: u32, init_val: u32) -> Result<i64, i32> {
    if crate::process::current_process().is_none() {
        return Err(EINVAL);
    }
    let pid = current_pid_or_zero();
    let mut pm = PKEY_PROC.lock_irqsave();
    if !pm.contains_key(&pid) {
        pm.insert(pid, ProcPkeyState::new());
    }
    let Some(st) = pm.get_mut(&pid) else {
        return Err(ENOMEM);
    };
    if !st.table.wf() {
        st.table = PkeyTable::new();
    }
    let pk = st.table.alloc(flags, init_val)?;
    PKEY_ACTIVE.store(true);
    Ok(pk as i64)
}

pub fn sys_pkey_free(pkey: i32) -> Result<i64, i32> {
    if crate::process::current_process().is_none() {
        return Err(EINVAL);
    }
    let pid = current_pid_or_zero();
    let mut pm = PKEY_PROC.lock_irqsave();
    let st = match pm.get_mut(&pid) {
        Some(s) => s,
        None => return Err(EINVAL),
    };
    if !st.table.wf() {
        st.table = PkeyTable::new();
    }
    st.table.free(pkey)?;
    Ok(0)
}

pub fn pkey_set_rights_for_pid(pid: u32, pkey: i32, rights: u32) -> Result<(), i32> {
    let mut pm = PKEY_PROC.lock_irqsave();
    if !pm.contains_key(&pid) {
        pm.insert(pid, ProcPkeyState::new());
    }
    let Some(st) = pm.get_mut(&pid) else {
        return Err(ENOMEM);
    };
    if !st.table.wf() {
        st.table = PkeyTable::new();
    }
    st.table.set_rights(pkey, rights)?;
    PKEY_ACTIVE.store(true);
    Ok(())
}

pub fn pkey_get_rights_for_pid(pid: u32, pkey: i32) -> u32 {
    let pm = PKEY_PROC.lock_irqsave();
    match pm.get(&pid) {
        Some(st) => {
            if st.table.wf() {
                st.table.get_rights(pkey)
            } else {
                0u32
            }
        }
        None => 0u32,
    }
}

pub fn sys_pkey_mprotect(addr: u64, len: u64, prot: u32, pkey: i32) -> Result<i64, i32> {
    if (addr & (PAGE - 1u64)) != 0u64 {
        return Err(EINVAL);
    }
    if (prot & PROT_MTE) != 0u32 && !hw_mte_supported() {
        return Err(EINVAL);
    }
    let valid_prot: u32 =
        PROT_READ | PROT_WRITE | PROT_EXEC | PROT_BTI | PROT_MTE | 0x0100_0000u32 | 0x0200_0000u32;
    if (prot & !valid_prot) != 0u32 {
        return Err(EINVAL);
    }
    let pid = current_pid_or_zero();
    let eff_prot = {
        let pm = PKEY_PROC.lock_irqsave();
        let table = match pm.get(&pid) {
            Some(st) => {
                if st.table.wf() {
                    st.table
                } else {
                    PkeyTable::new()
                }
            }
            None => PkeyTable::new(),
        };
        if !table.wf() || !table.is_allocated(pkey) {
            return Err(EINVAL);
        }
        let base_prot = prot & (PROT_READ | PROT_WRITE | PROT_EXEC);
        table.effective_prot(base_prot, pkey)
    };
    let _is_bti = BtiHelpers::is_bti_prot(prot);
    let _is_mte = BtiHelpers::is_mte_prot(prot);
    let _arch_pte_flags = vma_pte_bti_mte_flags(prot, hw_mte_supported());

    if len == 0u64 {
        return Ok(0);
    }
    let plen = checked_page_up(len)?;
    let end = match addr.checked_add(plen) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    if end > TASK_SIZE {
        return Err(ENOMEM);
    }
    let mm = match crate::process::current_mm() {
        Some(m) => m,
        None => return Err(EINVAL),
    };
    {
        let mut g = mm.lock();
        if g.range_sealed(addr, end) {
            return Err(EPERM);
        }
        if (prot & PROT_WRITE) != 0u32 {
            let add_bytes = crate::syscall_mm::vmas_mprotect_check_write(&g.vmas, addr, end)?;
            if add_bytes > 0 && !crate::usermm::check_overcommit(add_bytes / 1024, false) {
                return Err(ENOMEM);
            }
        }
        if !g.protect(addr, end, eff_prot) {
            return Err(ENOMEM);
        }
    }
    let mut pm = PKEY_PROC.lock_irqsave();
    if !pm.contains_key(&pid) {
        pm.insert(pid, ProcPkeyState::new());
    }
    let Some(st) = pm.get_mut(&pid) else {
        return Err(ENOMEM);
    };
    st.set_range_pkey(addr, end, pkey as u8);
    PKEY_ACTIVE.store(true);
    Ok(0)
}

pub fn effective_pkey_for_va(pid: u32, va: u64) -> u8 {
    if !PKEY_ACTIVE.load_relaxed() {
        return 0u8;
    }
    let pm = PKEY_PROC.lock_irqsave();
    match pm.get(&pid) {
        Some(st) => st.pkey_for_va(va),
        None => 0u8,
    }
}

pub fn check_pkey_fault(pid: u32, va: u64, prot_write: bool, _is_exec: bool) -> Option<i32> {
    if !PKEY_ACTIVE.load_relaxed() {
        return None;
    }
    let pm = PKEY_PROC.lock_irqsave();
    let st = match pm.get(&pid) {
        Some(s) => s,
        None => return None,
    };
    let pk = st.pkey_for_va(va) as i32;
    if !st.table.wf() {
        return None;
    }
    if !st.table.check_access(pk, prot_write) {
        Some(crate::signal::SIGSEGV as i32)
    } else {
        None
    }
}

// ---- ARM64 MTE Tagged Address Control --------------------------------------

pub fn hw_mte_level() -> u64 {
    let pfr1 = crate::exceptions::arm64_id_regs().pfr1;
    (pfr1 >> 8u64) & 0xfu64
}

pub fn hw_mte_supported() -> bool {
    false
}

pub fn hw_bti_supported() -> bool {
    let pfr1 = crate::exceptions::arm64_id_regs().pfr1;
    (pfr1 & 0xfu64) >= 1u64
}

pub fn prctl_tagged_addr(set: bool, val: u64) -> Result<i64, i32> {
    let tid = current_tid_or_pid();
    let pid = current_pid_or_zero();
    if set {
        let mte_ok = hw_mte_supported();
        let mut mc = {
            let mm = MTE_PROC.lock_irqsave();
            match mm.get(&tid) {
                Some(&c) => c,
                None => match mm.get(&pid) {
                    Some(&c) => c,
                    None => MteCtrl::new(),
                },
            }
        };
        if !mc.wf() {
            mc = MteCtrl::new();
        }
        let sanitized = mc.set(val, mte_ok)?;
        MTE_PROC.lock_irqsave().insert(tid, mc);
        MTE_PROC_ACTIVE.store(true);
        let _ = sanitized;
        Ok(0)
    } else {
        if val != 0u64 {
            return Err(EINVAL);
        }
        let mm = MTE_PROC.lock_irqsave();
        let ctrl = match mm.get(&tid) {
            Some(c) => c.ctrl,
            None => match mm.get(&pid) {
                Some(c) => c.ctrl,
                None => 0u64,
            },
        };
        Ok(ctrl as i64)
    }
}

// ---- Hardware Memory Failure & /sys/devices/system/{node,memory} -----------

pub fn memory_failure_record(pfn: u64, soft: bool, recovered: bool) {
    {
        let mut g = HWPOISON.lock_irqsave_inv();
        g.borrow_mut().record(soft, recovered, false);
        g.unlock();
    }
    let mut pfns = POISON_PFNS.lock_irqsave();
    if pfns.len() < 1024usize {
        pfns.push(pfn);
    }
}

pub fn fmt_node_meminfo() -> String {
    let st = crate::usermm::meminfo_stats();
    let used = st.total_kb.saturating_sub(st.free_kb);
    let hp_bytes = {
        let hg = MEM_HOTPLUG.lock_irqsave_inv();
        let b = hg.borrow().online_bytes();
        hg.unlock();
        b
    };
    let node_total_kb = if st.total_kb > 0u64 {
        st.total_kb
    } else {
        hp_bytes / 1024u64
    };
    let mut s = String::new();
    s.push_str("Node 0 MemTotal:       ");
    vops::push_dec_u64_padded(&mut s, node_total_kb, 8usize, ' ');
    s.push_str(" kB\nNode 0 MemFree:        ");
    vops::push_dec_u64_padded(&mut s, st.free_kb, 8usize, ' ');
    s.push_str(" kB\nNode 0 MemUsed:        ");
    vops::push_dec_u64_padded(&mut s, used, 8usize, ' ');
    s.push_str(" kB\nNode 0 AnonPages:      ");
    vops::push_dec_u64_padded(&mut s, st.anon_pages_kb, 8usize, ' ');
    s.push_str(" kB\nNode 0 Mapped:         ");
    vops::push_dec_u64_padded(&mut s, st.mapped_kb, 8usize, ' ');
    s.push_str(" kB\nNode 0 Slab:           ");
    vops::push_dec_u64_padded(&mut s, st.slab_kb, 8usize, ' ');
    s.push_str(" kB\n");
    s
}

pub fn fmt_node_numastat() -> String {
    let mut s = String::from("numa_hit ");
    vops::push_dec_u64(&mut s, NUMA_HIT.load());
    s.push_str("\nnuma_miss ");
    vops::push_dec_u64(&mut s, NUMA_MISS.load());
    s.push_str("\nnuma_foreign ");
    vops::push_dec_u64(&mut s, NUMA_FOREIGN.load());
    s.push_str("\ninterleave_hit ");
    vops::push_dec_u64(&mut s, INTERLEAVE_HIT.load());
    s.push_str("\nlocal_node ");
    vops::push_dec_u64(&mut s, LOCAL_NODE.load());
    s.push_str("\nother_node ");
    vops::push_dec_u64(&mut s, OTHER_NODE.load());
    s.push('\n');
    s
}

pub fn fmt_node_vmstat() -> String {
    let st = crate::usermm::meminfo_stats();
    let mut s = String::from("nr_free_pages ");
    vops::push_dec_u64(&mut s, st.free_kb / 4u64);
    s.push_str("\nnr_anon_pages ");
    vops::push_dec_u64(&mut s, st.anon_pages_kb / 4u64);
    s.push_str("\nnr_mapped ");
    vops::push_dec_u64(&mut s, st.mapped_kb / 4u64);
    s.push_str("\nnr_file_pages ");
    vops::push_dec_u64(&mut s, st.cached_kb / 4u64);
    s.push_str("\nnr_dirty ");
    vops::push_dec_u64(&mut s, st.dirty_kb / 4u64);
    s.push_str("\nnr_page_table_pages ");
    vops::push_dec_u64(&mut s, st.page_tables_kb / 4u64);
    s.push('\n');
    s
}

pub fn fmt_node_distance() -> String {
    let tg = NUMA_TOPO.lock_irqsave_inv();
    let nr = tg.borrow().nr_nodes;
    let mut s = String::new();
    let mut i: usize = 0;
    while i < nr && i < MAX_NODES
        invariant
            0 <= i <= nr,
            tg@.spec_wf(),
        decreases nr - i,
    {
        if i > 0usize {
            s.push(' ');
        }
        vops::push_dec_u64(&mut s, tg.borrow().distance(0usize, i) as u64);
        i += 1usize;
    }
    tg.unlock();
    s.push('\n');
    s
}

pub fn fmt_memfail_field(field: &str) -> String {
    let g = HWPOISON.lock_irqsave_inv();
    let st = *g.borrow();
    g.unlock();
    let val = if vops::str_eq(field, "total") {
        st.total
    } else if vops::str_eq(field, "ignored") {
        st.ignored
    } else if vops::str_eq(field, "failed") {
        st.failed
    } else if vops::str_eq(field, "delayed") {
        st.delayed
    } else if vops::str_eq(field, "recovered") {
        st.recovered
    } else {
        0u64
    };
    let mut s = String::new();
    vops::push_dec_u64(&mut s, val);
    s.push('\n');
    s
}

pub fn trigger_node_compact(data: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(CAP_SYS_ADMIN_NR) {
        return Err(EPERM);
    }
    let trimmed = vops::bytes_trim(data);
    if vops::parse_u64_dec(trimmed).is_none() {
        return Err(EINVAL);
    }
    let _ = crate::usermm::compact_zone();
    COMPACT_RUNS.fetch_add(1u64);
    Ok(data.len())
}

pub fn trigger_node_reclaim(data: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(CAP_SYS_ADMIN_NR) {
        return Err(EPERM);
    }
    let trimmed = vops::bytes_trim(data);
    let target = match vops::parse_u64_dec(trimmed) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    let pages = if target == 0u64 {
        64usize
    } else if target > 4096u64 {
        4096usize
    } else {
        target as usize
    };
    let _ = crate::usermm::reclaim_pages(pages);
    RECLAIM_RUNS.fetch_add(1u64);
    Ok(data.len())
}

pub fn fmt_memory_block_field(idx: usize, field: &str) -> String {
    let hg = MEM_HOTPLUG.lock_irqsave_inv();
    let cnt = hg.borrow().block_count();
    let rem = hg.borrow().is_removable(idx);
    let st_name = hg.borrow().state_name(idx);
    hg.unlock();

    if idx >= cnt {
        return String::new();
    }
    let mut s = String::new();
    if vops::str_eq(field, "removable") {
        s.push_str(if rem { "1\n" } else { "0\n" });
    } else if vops::str_eq(field, "phys_device") {
        s.push_str("0\n");
    } else if vops::str_eq(field, "phys_index") {
        vops::push_hex_u64_padded(&mut s, idx as u64, 8usize, false);
        s.push('\n');
    } else if vops::str_eq(field, "state") {
        s.push_str(st_name);
        s.push('\n');
    } else if vops::str_eq(field, "valid_zones") {
        if idx == 0usize {
            s.push_str("Normal\n");
        } else {
            s.push_str("Normal Movable\n");
        }
    } else if vops::str_eq(field, "block_size_bytes") {
        vops::push_hex_u64(&mut s, MEM_BLOCK_BYTES);
        s.push('\n');
    }
    s
}

pub fn write_memory_block_state(idx: usize, data: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(CAP_SYS_ADMIN_NR) {
        return Err(EPERM);
    }
    let trimmed = vops::bytes_trim(data);
    let next = if vops::bytes_eq(trimmed, &b"offline"[..]) {
        MemBlockState::Offline
    } else if vops::bytes_eq(trimmed, &b"online"[..]) {
        MemBlockState::Online
    } else if vops::bytes_eq(trimmed, &b"online_movable"[..]) {
        MemBlockState::OnlineMovable
    } else {
        return Err(EINVAL);
    };
    let mut hg = MEM_HOTPLUG.lock_irqsave_inv();
    let res = hg.borrow_mut().set_state(idx, next);
    hg.unlock();
    res?;
    Ok(data.len())
}

fn parse_u64_hex_or_dec(raw: &[u8]) -> Option<u64> {
    let t = vops::bytes_trim(raw);
    if t.len() >= 2usize && t[0] == b'0' && (t[1] == b'x' || t[1] == b'X') {
        vops::parse_u64_hex(&t[2..])
    } else {
        vops::parse_u64_dec(t)
    }
}

pub fn handle_offline_page_sysfs(soft: bool, data: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(CAP_SYS_ADMIN_NR) {
        return Err(EPERM);
    }
    let val = match parse_u64_hex_or_dec(data) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    let pfn = if val >= PAGE { val / PAGE } else { val };
    let in_ram = if crate::memory::total_kb() == 0usize {
        true
    } else {
        ram_page_is_mapped(pfn.saturating_mul(PAGE))
    };
    memory_failure_record(pfn, soft, in_ram);
    if !in_ram {
        return Err(ENXIO);
    }
    Ok(data.len())
}

pub fn fmt_weighted_interleave_auto() -> String {
    if WEIGHTED_AUTO.load() {
        String::from("true\n")
    } else {
        String::from("false\n")
    }
}

pub fn fmt_weighted_interleave_node(node: usize) -> String {
    let w = if node < MAX_NODES {
        NODE_WEIGHTS.lock_irqsave()[node]
    } else {
        1u8
    };
    let mut s = String::new();
    vops::push_dec_u64(&mut s, w as u64);
    s.push('\n');
    s
}

pub fn write_weighted_interleave_node(node: usize, data: &[u8]) -> vfs::Result<usize> {
    if !crate::perm::has(CAP_SYS_ADMIN_NR) {
        return Err(EPERM);
    }
    if node >= MAX_NODES {
        return Err(EINVAL);
    }
    let t = vops::bytes_trim(data);
    let val = match vops::parse_u64_dec(t) {
        Some(v) if 1u64 <= v && v <= 255u64 => v as u8,
        _ => return Err(EINVAL),
    };
    NODE_WEIGHTS.lock_irqsave()[node] = val;
    WEIGHTED_AUTO.store(false);
    Ok(data.len())
}

// ---- Live SWIOTLB DMA Bounce Buffers ---------------------------------------

fn ram_page_is_mapped(page_pa: u64) -> bool {
    if crate::memory::total_kb() == 0usize {
        return false;
    }
    let va = crate::memory::p2v(page_pa);
    if va > (usize::MAX as u64) {
        return false;
    }
    let g = crate::memory::lock_alloc_inv();
    let ok = match &g.borrow().zone {
        Some(z) => z.pfn_of_va(va as usize).is_some(),
        None => false,
    };
    g.unlock();
    ok
}

fn bounce_copy_pa_to_va(src_pa: u64, dst_va: u64, len: usize) {
    let mut buf = [0u8; 4096];
    let mut off: usize = 0;
    while off < len
        invariant
            0 <= off <= len,
            buf@.len() == 4096usize,
        decreases len - off,
    {
        let cur_pa = match src_pa.checked_add(off as u64) {
            Some(a) => a,
            None => break,
        };
        let (page_pa, pg_off, take) = page_chunk(cur_pa, len - off);
        if !ram_page_is_mapped(page_pa) {
            break;
        }
        let src_va = crate::memory::p2v(page_pa);
        if !frame_read_bytes_checked(mm::addr_to_ptr(src_va as usize), pg_off, &mut buf[..take]) {
            break;
        }
        let cur_dst = match dst_va.checked_add(off as u64) {
            Some(a) => a,
            None => break,
        };
        let (dst_page_va, dst_off, dst_take) = page_chunk(cur_dst, take);
        let _ = frame_write_bytes_checked(mm::addr_to_ptr(dst_page_va as usize), dst_off, &buf[..dst_take]);
        if dst_take < take {
            let cur_dst2 = match cur_dst.checked_add(dst_take as u64) {
                Some(a) => a,
                None => break,
            };
            let (dst_page_va2, dst_off2, dst_take2) = page_chunk(cur_dst2, take - dst_take);
            let _ = frame_write_bytes_checked(
                mm::addr_to_ptr(dst_page_va2 as usize),
                dst_off2,
                &buf[dst_take..dst_take + dst_take2],
            );
        }
        off += take;
    }
}

fn bounce_copy_va_to_pa(src_va: u64, dst_pa: u64, len: usize) {
    let mut buf = [0u8; 4096];
    let mut off: usize = 0;
    while off < len
        invariant
            0 <= off <= len,
            buf@.len() == 4096usize,
        decreases len - off,
    {
        let cur_pa = match dst_pa.checked_add(off as u64) {
            Some(a) => a,
            None => break,
        };
        let (page_pa, pg_off, take) = page_chunk(cur_pa, len - off);
        if !ram_page_is_mapped(page_pa) {
            break;
        }
        let cur_src = match src_va.checked_add(off as u64) {
            Some(a) => a,
            None => break,
        };
        let (src_page_va, src_off, src_take) = page_chunk(cur_src, take);
        if !frame_read_bytes_checked(
            mm::addr_to_ptr(src_page_va as usize),
            src_off,
            &mut buf[..src_take],
        ) {
            break;
        }
        if src_take < take {
            let cur_src2 = match cur_src.checked_add(src_take as u64) {
                Some(a) => a,
                None => break,
            };
            let (src_page_va2, src_off2, src_take2) = page_chunk(cur_src2, take - src_take);
            if !frame_read_bytes_checked(
                mm::addr_to_ptr(src_page_va2 as usize),
                src_off2,
                &mut buf[src_take..src_take + src_take2],
            ) {
                break;
            }
        }
        let dst_va = crate::memory::p2v(page_pa);
        let _ = frame_write_bytes_checked(mm::addr_to_ptr(dst_va as usize), pg_off, &buf[..take]);
        off += take;
    }
}

pub fn swiotlb_init() {
    let already = {
        let sg = SWIOTLB.lock_irqsave_inv();
        let has = sg.borrow().base_va != 0u64;
        sg.unlock();
        has
    };
    if already || crate::memory::total_kb() == 0usize {
        return;
    }
    let orders: [(usize, usize); 5] = [
        (10usize, MAX_SWIOTLB_SLOTS),
        (9usize, 1024usize),
        (8usize, 512usize),
        (6usize, 128usize),
        (4usize, 32usize),
    ];
    let mut chosen_va: u64 = 0u64;
    let mut chosen_order: usize = 0usize;
    let mut chosen_slots: usize = 0usize;
    let mut oi: usize = 0;
    while oi < 5usize
        invariant
            0 <= oi <= 5usize,
            chosen_order <= 10usize,
        decreases 5usize - oi,
    {
        let (ord, slots) = orders[oi];
        if ord <= 10usize {
            if let Some(va) = crate::memory::alloc_pages(ord) {
                chosen_va = va;
                chosen_order = ord;
                chosen_slots = slots;
                break;
            }
        }
        oi += 1usize;
    }
    if chosen_va == 0u64 {
        return;
    }
    let nr_pages = 1usize << chosen_order;
    let zero = [0u8; 4096];
    let mut pi: usize = 0;
    while pi < nr_pages
        invariant
            0 <= pi <= nr_pages,
            zero@.len() == 4096usize,
        decreases nr_pages - pi,
    {
        let page_va = chosen_va.saturating_add((pi as u64).saturating_mul(PAGE));
        let _ = frame_write_bytes_checked(mm::addr_to_ptr(page_va as usize), 0usize, &zero);
        pi += 1usize;
    }
    let pa = crate::memory::v2p(chosen_va);
    let mut should_free = false;
    {
        let mut sg = SWIOTLB.lock_irqsave_inv();
        let st = sg.borrow_mut();
        if st.base_va == 0u64 {
            st.base_va = chosen_va;
            st.base_pa = pa;
            st.order = chosen_order;
            st.pool = SwiotlbPool::new(chosen_slots);
        } else {
            should_free = true;
        }
        sg.unlock();
    }
    if should_free {
        crate::memory::free_pages(chosen_va, chosen_order);
    }
}

pub fn swiotlb_map(pa: u64, len: usize) -> Option<u64> {
    if len == 0usize || len > MAX_SWIOTLB_SLOTS * SWIOTLB_SLOT_BYTES {
        return None;
    }
    swiotlb_init();
    let n_slots = (len + SWIOTLB_SLOT_BYTES - 1usize) / SWIOTLB_SLOT_BYTES;
    let res = {
        let mut sg = SWIOTLB.lock_irqsave_inv();
        let st = sg.borrow_mut();
        let out = if st.base_va == 0u64 {
            None
        } else if let Some(start_slot) = st.pool.alloc_slots(n_slots) {
            let off = (start_slot as u64).saturating_mul(SWIOTLB_SLOT_BYTES as u64);
            let dma_pa = st.base_pa.saturating_add(off);
            let bounce_va = st.base_va.saturating_add(off);
            st.maps.insert(
                dma_pa,
                SwiotlbMapMeta {
                    orig_pa: pa,
                    len,
                    start_slot,
                    n_slots,
                },
            );
            Some((dma_pa, bounce_va))
        } else {
            None
        };
        sg.unlock();
        out
    };
    match res {
        Some((dma_pa, bounce_va)) => {
            bounce_copy_pa_to_va(pa, bounce_va, len);
            Some(dma_pa)
        }
        None => None,
    }
}

pub fn swiotlb_unmap(dma_addr: u64, len: usize) {
    let meta_opt = {
        let mut sg = SWIOTLB.lock_irqsave_inv();
        let st = sg.borrow_mut();
        let out = if st.base_va != 0u64 {
            match st.maps.remove(&dma_addr) {
                Some(m) => {
                    let off = (m.start_slot as u64).saturating_mul(SWIOTLB_SLOT_BYTES as u64);
                    let bounce_va = st.base_va.saturating_add(off);
                    Some((m, bounce_va))
                }
                None => None,
            }
        } else {
            None
        };
        sg.unlock();
        out
    };
    if let Some((m, bounce_va)) = meta_opt {
        let copy_len = if len < m.len { len } else { m.len };
        if copy_len > 0usize {
            bounce_copy_va_to_pa(bounce_va, m.orig_pa, copy_len);
        }
        let mut sg = SWIOTLB.lock_irqsave_inv();
        sg.borrow_mut().pool.free_slots(m.start_slot, m.n_slots);
        sg.unlock();
    }
}

pub fn swiotlb_stats() -> (usize, usize) {
    let sg = SWIOTLB.lock_irqsave_inv();
    let st = sg.borrow();
    let res = (st.pool.used_slots(), st.pool.free_slots_count());
    sg.unlock();
    res
}

// ---- KUnit Self-Test Suite for Track 9A MM Tail ----------------------------

fn kunit_check(cond: bool, pass: &mut u32, fail: &mut u32) {
    if cond {
        *pass = pass.saturating_add(1u32);
    } else {
        *fail = fail.saturating_add(1u32);
    }
}

pub fn kunit_run_mm_tail() -> (u32, u32) {
    let mut pass: u32 = 0;
    let mut fail: u32 = 0;

    // 1. NUMA topology & node selection
    let t1 = NumaTopology::default_single_node(4usize, 32768u64);
    let t2 = NumaTopology::from_fdt_hints(2usize, 0b11u64, 4usize, 1024u64);
    kunit_check(t1.cpu_node(0usize) == 0u8 && t1.distance(0usize, 0usize) == 10u8, &mut pass, &mut fail);
    kunit_check(t2.cpu_node(1usize) == 1u8 && t2.distance(0usize, 1usize) == 20u8, &mut pass, &mut fail);
    kunit_check(mask_popcount(0b101u64) == 2u32, &mut pass, &mut fail);
    kunit_check(mask_first_set(0b100u64) == Some(2u8), &mut pass, &mut fail);
    kunit_check(mask_nth_set(0b1010u64, 1u32) == Some(3u8), &mut pass, &mut fail);

    proof {
        assert((1u64 & 0xffu64) != 0u64 && (0b11u64 & 0xffu64) != 0u64) by (bit_vector);
    }
    let p_def = MemPolicy::default_policy();
    kunit_check(select_node(&p_def, 1u64, 0u8, 0u64) == 0u8, &mut pass, &mut fail);
    let bind_res = validate_mempolicy(MPOL_BIND, 0u16, 0b10u64, 0b11u64);
    kunit_check(bind_res.is_ok(), &mut pass, &mut fail);
    if let Ok(pb) = bind_res {
        kunit_check(select_node(&pb, 0b11u64, 0u8, 0u64) == 1u8, &mut pass, &mut fail);
    }
    let il_res = validate_mempolicy(MPOL_INTERLEAVE, 0u16, 0b11u64, 0b11u64);
    kunit_check(il_res.is_ok(), &mut pass, &mut fail);
    if let Ok(pil) = il_res {
        kunit_check(
            select_node(&pil, 0b11u64, 0u8, 0u64) == 0u8
                && select_node(&pil, 0b11u64, 0u8, 1u64) == 1u8,
            &mut pass,
            &mut fail,
        );
    }

    // 2. PkeyTable
    let mut pt = PkeyTable::new();
    kunit_check(pt.wf() && pt.is_allocated(0i32) && pt.free(0i32).is_err(), &mut pass, &mut fail);
    let pk_res = pt.alloc(0u32, PKEY_DISABLE_WRITE);
    kunit_check(pk_res.is_ok(), &mut pass, &mut fail);
    if let Ok(pk) = pk_res {
        kunit_check(
            pk >= 1i32
                && !pt.check_access(pk, true)
                && pt.check_access(pk, false)
                && pt.effective_prot(PROT_READ | PROT_WRITE, pk) == PROT_READ,
            &mut pass,
            &mut fail,
        );
        kunit_check(pt.set_rights(pk, PKEY_DISABLE_ACCESS).is_ok(), &mut pass, &mut fail);
        kunit_check(pt.get_rights(pk) == PKEY_DISABLE_ACCESS, &mut pass, &mut fail);
        kunit_check(pt.free(pk).is_ok(), &mut pass, &mut fail);
    }

    // 3. SwiotlbPool + live swiotlb_map / swiotlb_unmap
    let mut sp = SwiotlbPool::new(8usize);
    kunit_check(sp.used_slots() == 0usize && sp.free_slots_count() == 8usize, &mut pass, &mut fail);
    let s_opt = sp.alloc_slots(3usize);
    kunit_check(s_opt == Some(0usize) && sp.used_slots() == 3usize, &mut pass, &mut fail);
    if let Some(s) = s_opt {
        sp.free_slots(s, 3usize);
    }
    kunit_check(sp.free_slots_count() == 8usize, &mut pass, &mut fail);

    if crate::memory::total_kb() > 0usize {
        swiotlb_init();
        let (used0, free0) = swiotlb_stats();
        kunit_check(free0 > 0usize, &mut pass, &mut fail);
        if let Some(test_va) = crate::memory::alloc_pages(0usize) {
            let pat = [0x5au8; 64];
            let _ = frame_write_bytes_checked(mm::addr_to_ptr(test_va as usize), 0usize, &pat);
            let test_pa = crate::memory::v2p(test_va);
            if let Some(dma) = swiotlb_map(test_pa, 64usize) {
                let (used1, _) = swiotlb_stats();
                kunit_check(used1 > used0 && (used1 - used0) == 1usize, &mut pass, &mut fail);
                swiotlb_unmap(dma, 64usize);
                let (used2, _) = swiotlb_stats();
                let mut rb = [0u8; 64];
                let _ = frame_read_bytes_checked(mm::addr_to_ptr(test_va as usize), 0usize, &mut rb);
                kunit_check(used2 == used0 && vops::bytes_eq(&rb, &pat), &mut pass, &mut fail);
            } else {
                kunit_check(false, &mut pass, &mut fail);
            }
            crate::memory::free_pages(test_va, 0usize);
        }
    }

    // 4. MemHotplugTable
    let mut hp = MemHotplugTable::init(256u64 * 1024u64 * 1024u64);
    kunit_check(
        hp.block_count() == 2usize
            && !hp.is_removable(0usize)
            && vops::str_eq(hp.state_name(0usize), "online")
            && hp.online_bytes() == 256u64 * 1024u64 * 1024u64,
        &mut pass,
        &mut fail,
    );
    kunit_check(hp.set_state(0usize, MemBlockState::Offline).is_err(), &mut pass, &mut fail);
    kunit_check(hp.set_state(1usize, MemBlockState::Offline).is_ok(), &mut pass, &mut fail);
    kunit_check(hp.online_bytes() == 128u64 * 1024u64 * 1024u64, &mut pass, &mut fail);

    // 5. HwpoisonStats
    let mut hw = HwpoisonStats::new();
    hw.record(false, true, false);
    hw.record(true, false, false);
    kunit_check(
        hw.total == 2u64 && hw.recovered == 1u64 && hw.ignored == 1u64,
        &mut pass,
        &mut fail,
    );

    // 6. MteCtrl & BtiHelpers
    let valid_val = PR_TAGGED_ADDR_ENABLE | PR_MTE_TCF_SYNC | (0x00ffu64 << PR_MTE_TAG_SHIFT);
    kunit_check(validate_tagged_addr_ctrl(valid_val).is_ok(), &mut pass, &mut fail);
    let mut mc = MteCtrl::new();
    kunit_check(
        mc.wf()
            && mc.set(valid_val, true).is_ok()
            && mc.is_tagged_addr_enabled()
            && mc.tcf_mode() == PR_MTE_TCF_SYNC
            && mc.tag_mask() == 0x00ffu64,
        &mut pass,
        &mut fail,
    );
    kunit_check(
        BtiHelpers::is_bti_prot(PROT_BTI)
            && BtiHelpers::is_mte_prot(PROT_MTE)
            && (vma_pte_bti_mte_flags(PROT_BTI, false) & PTE_GP) != 0u64,
        &mut pass,
        &mut fail,
    );

    // 7. Live numa_mm formatters & state helpers
    let _ = hw_mte_level();
    let _ = hw_bti_supported();
    let _ = select_node_for_current(0u64);
    let _ = fmt_node_meminfo();
    let _ = fmt_node_numastat();
    let _ = fmt_node_vmstat();
    let _ = fmt_node_distance();
    let _ = fmt_memfail_field("total");
    let _ = fmt_memory_block_field(0usize, "state");
    let _ = fmt_weighted_interleave_auto();
    let _ = fmt_weighted_interleave_node(0usize);
    let _ = format_numa_maps(0u32);
    let _ = effective_pkey_for_va(0u32, 0u64);
    let _ = check_pkey_fault(0u32, 0u64, false, false);
    let _ = pkey_set_rights_for_pid(u32::MAX, 0i32, 0u32);
    let _ = pkey_get_rights_for_pid(u32::MAX, 0i32);
    let _ = prctl_tagged_addr(false, 0u64);
    on_fork_inherit(u32::MAX, u32::MAX - 1u32);
    on_process_exit(u32::MAX - 1u32);
    on_process_exit(u32::MAX);

    (pass, fail)
}

} // verus!
