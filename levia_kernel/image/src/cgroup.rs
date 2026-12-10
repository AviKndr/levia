// SPDX-License-Identifier: Apache-2.0
//! Unified cgroup v2 (`/sys/fs/cgroup`) and v1 compat hierarchies (`-t cgroup`),
//! task membership, resource limits/accounting (`pids`, `memory`, `cpu`, `cpuacct`,
//! `io`/`blkio`, `cpuset`, `freezer`, `devices`, `hugetlb`, `perf_event`),
//! `CLONE_INTO_CGROUP`, `/proc/cgroups`, and cgroupns `/proc/<pid>/cgroup` virtualization.
extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::*;

pub use image_mm_sched::cgroup::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

const CTRL_CPU: u32 = 1 << 0;
const CTRL_CPUACCT: u32 = 1 << 1;
const CTRL_CPUSET: u32 = 1 << 2;
const CTRL_IO: u32 = 1 << 3;
const CTRL_BLKIO: u32 = 1 << 4;
const CTRL_MEMORY: u32 = 1 << 5;
const CTRL_DEVICES: u32 = 1 << 6;
const CTRL_FREEZER: u32 = 1 << 7;
const CTRL_PIDS: u32 = 1 << 8;
const CTRL_HUGETLB: u32 = 1 << 9;
const CTRL_PERFEVENT: u32 = 1 << 10;
#[allow(dead_code)]
const CTRL_NETCLS: u32 = 1 << 11;
#[allow(dead_code)]
const CTRL_NETPRIO: u32 = 1 << 12;
const CTRL_MISC: u32 = 1 << 13;
const CTRL_RDMA: u32 = 1 << 14;
#[allow(dead_code)]
const CTRL_DEBUG: u32 = 1 << 15;
const CTRL_V2_MASK: u32 = CTRL_CPU | CTRL_CPUSET | CTRL_IO | CTRL_MEMORY | CTRL_HUGETLB | CTRL_PIDS;
const CTRL_V1_ALL: u32 = CTRL_CPU | CTRL_CPUACCT | CTRL_CPUSET | CTRL_IO | CTRL_BLKIO
    | CTRL_MEMORY | CTRL_DEVICES | CTRL_FREEZER | CTRL_PIDS | CTRL_HUGETLB | CTRL_PERFEVENT;

const VIS_V2: u32 = 1 << 29;
const VIS_V1_BASE: u32 = 1 << 30;
const VIS_BOTH: u32 = VIS_V2 | VIS_V1_BASE;

/// `(name, kind, mode, visibility_mask)` where `kind` 1..=254 fits in the low 8 bits of `enc_file`.
const CONTROLS: [(&str, u8, u32, u32); 83] = [
    // Base / common
    ("cgroup.procs", 1, 0o644, VIS_BOTH),
    ("cgroup.threads", 2, 0o644, VIS_V2),
    ("cgroup.controllers", 3, 0o444, VIS_V2),
    ("cgroup.subtree_control", 4, 0o644, VIS_V2),
    ("cgroup.events", 5, 0o444, VIS_V2),
    ("cgroup.type", 6, 0o444, VIS_V2),
    ("cgroup.stat", 7, 0o444, VIS_V2),
    ("cgroup.kill", 8, 0o200, VIS_V2),
    ("cgroup.freeze", 9, 0o644, VIS_V2),
    ("tasks", 21, 0o644, VIS_V1_BASE),
    ("cgroup.clone_children", 22, 0o644, VIS_V1_BASE),
    ("notify_on_release", 23, 0o644, VIS_V1_BASE),
    ("release_agent", 24, 0o644, VIS_V1_BASE),
    // Memory
    ("memory.max", 10, 0o644, VIS_V2),
    ("memory.current", 11, 0o444, VIS_V2),
    ("memory.high", 12, 0o644, VIS_V2),
    ("memory.low", 13, 0o644, VIS_V2),
    ("memory.min", 14, 0o644, VIS_V2),
    ("memory.swap.max", 15, 0o644, VIS_V2),
    ("memory.events", 20, 0o444, VIS_V2),
    ("memory.stat", 25, 0o444, VIS_V2 | CTRL_MEMORY),
    ("memory.limit_in_bytes", 26, 0o644, CTRL_MEMORY),
    ("memory.usage_in_bytes", 27, 0o444, CTRL_MEMORY),
    ("memory.max_usage_in_bytes", 28, 0o444, CTRL_MEMORY),
    ("memory.use_hierarchy", 29, 0o644, CTRL_MEMORY),
    ("memory.failcnt", 30, 0o644, CTRL_MEMORY),
    ("memory.memsw.limit_in_bytes", 31, 0o644, CTRL_MEMORY),
    ("memory.memsw.usage_in_bytes", 32, 0o444, CTRL_MEMORY),
    ("memory.swappiness", 33, 0o644, CTRL_MEMORY),
    ("memory.oom_control", 34, 0o644, CTRL_MEMORY),
    ("memory.kmem.usage_in_bytes", 35, 0o444, CTRL_MEMORY),
    ("memory.kmem.limit_in_bytes", 36, 0o644, CTRL_MEMORY),
    // PIDs
    ("pids.max", 16, 0o644, VIS_V2 | CTRL_PIDS),
    ("pids.current", 17, 0o444, VIS_V2 | CTRL_PIDS),
    ("pids.events", 37, 0o444, VIS_V2 | CTRL_PIDS),
    ("pids.peak", 38, 0o444, VIS_V2 | CTRL_PIDS),
    // CPU / cpuacct
    ("cpu.weight", 18, 0o644, VIS_V2),
    ("cpu.max", 19, 0o644, VIS_V2),
    ("cpu.stat", 39, 0o444, VIS_V2 | CTRL_CPU),
    ("cpu.cfs_quota_us", 40, 0o644, CTRL_CPU),
    ("cpu.cfs_period_us", 41, 0o644, CTRL_CPU),
    ("cpu.shares", 42, 0o644, CTRL_CPU),
    ("cpuacct.usage", 43, 0o644, CTRL_CPUACCT),
    ("cpuacct.usage_percpu", 44, 0o444, CTRL_CPUACCT),
    ("cpuacct.stat", 45, 0o444, CTRL_CPUACCT),
    // IO / blkio
    ("io.max", 46, 0o644, VIS_V2 | CTRL_IO),
    ("io.stat", 47, 0o444, VIS_V2 | CTRL_IO),
    ("blkio.weight", 48, 0o644, CTRL_BLKIO),
    ("blkio.throttle.io_service_bytes", 49, 0o444, CTRL_BLKIO),
    // Cpuset
    ("cpuset.cpus", 50, 0o644, VIS_V2 | CTRL_CPUSET),
    ("cpuset.mems", 51, 0o644, VIS_V2 | CTRL_CPUSET),
    ("cpuset.cpus.effective", 52, 0o444, VIS_V2),
    ("cpuset.mems.effective", 53, 0o444, VIS_V2),
    ("cpuset.effective_cpus", 54, 0o444, CTRL_CPUSET),
    ("cpuset.effective_mems", 55, 0o444, CTRL_CPUSET),
    ("cpuset.memory_migrate", 56, 0o644, CTRL_CPUSET),
    // Freezer / Devices / Hugetlb
    ("freezer.state", 57, 0o644, CTRL_FREEZER),
    ("freezer.self_freezing", 58, 0o444, CTRL_FREEZER),
    ("freezer.parent_freezing", 59, 0o444, CTRL_FREEZER),
    ("devices.allow", 60, 0o200, CTRL_DEVICES),
    ("devices.deny", 61, 0o200, CTRL_DEVICES),
    ("devices.list", 62, 0o444, CTRL_DEVICES),
    ("hugetlb.2MB.max", 63, 0o644, VIS_V2),
    ("hugetlb.2MB.current", 64, 0o444, VIS_V2),
    ("hugetlb.2MB.events", 65, 0o444, VIS_V2),
    ("hugetlb.2MB.limit_in_bytes", 66, 0o644, CTRL_HUGETLB),
    ("hugetlb.2MB.usage_in_bytes", 67, 0o444, CTRL_HUGETLB),
    ("hugetlb.2MB.failcnt", 68, 0o444, CTRL_HUGETLB),
    ("hugetlb.2MB.max_usage_in_bytes", 69, 0o644, CTRL_HUGETLB),
    // Extra memory & blkio throttle v1
    ("memory.soft_limit_in_bytes", 73, 0o644, CTRL_MEMORY),
    ("memory.force_empty", 74, 0o200, CTRL_MEMORY),
    ("blkio.throttle.read_bps_device", 75, 0o644, CTRL_BLKIO),
    ("blkio.throttle.write_bps_device", 76, 0o644, CTRL_BLKIO),
    ("blkio.throttle.read_iops_device", 77, 0o644, CTRL_BLKIO),
    ("blkio.throttle.write_iops_device", 78, 0o644, CTRL_BLKIO),
    // PSI & uclamp (v2)
    ("cpu.pressure", 79, 0o644, VIS_V2),
    ("memory.pressure", 80, 0o644, VIS_V2),
    ("io.pressure", 81, 0o644, VIS_V2),
    ("cpu.uclamp.min", 82, 0o644, VIS_V2),
    ("cpu.uclamp.max", 83, 0o644, VIS_V2),
    ("cpu.energy_uj", 84, 0o444, VIS_V2),
    ("memory.zram_refaults", 85, 0o444, VIS_V2),
    ("wakeup.count", 86, 0o444, VIS_V2),
];

struct CgNode {
    parent: u64,
    name: String,
    children: BTreeMap<String, u64>,
    uid: u32,
    gid: u32,
    mode: u32,
    subtree_control: Vec<String>,
    memory_max_bytes: Option<u64>,
    memory_high_bytes: Option<u64>,
    memory_low_bytes: Option<u64>,
    memory_min: String,
    swap_max: String,
    memory_peak_bytes: u64,
    charged_bytes: u64,
    ev_low: u64,
    ev_high: u64,
    ev_max: u64,
    ev_oom: u64,
    ev_oom_kill: u64,
    pids_max_val: Option<u64>,
    subtree_pids: u64,
    pids_peak: u64,
    ev_pids_max: u64,
    cpu_weight_val: u32,
    cpu_max_quota_us: Option<u64>,
    cpu_max_period_us: u64,
    cpu_period_start_ns: u64,
    cpu_throttled_in_period: bool,
    cpu_usage_ns: u64,
    cpu_period_usage_ns: u64,
    cpu_nr_periods: u64,
    cpu_nr_throttled: u64,
    cpu_throttled_ns: u64,
    cpu_energy_uj: u64,
    zram_refaults: u64,
    zram_refault_ns: u64,
    wakeup_count: u64,
    cpuset_cpus_mask: u64,
    bpf_types: u64,
    cpuset_mems_mask: u64,
    cpuset_mem_migrate: bool,
    io_max_rules: BTreeMap<(u32, u32), (Option<u64>, Option<u64>, Option<u64>, Option<u64>)>,
    io_read_bytes: u64,
    io_write_bytes: u64,
    io_read_ios: u64,
    io_write_ios: u64,
    frozen: bool,
    clone_children: bool,
    notify_on_release: bool,
    memory_use_hierarchy: bool,
    devices_rules: String,
    devices_ops: Vec<(bool, u8, Option<u32>, Option<u32>, u8)>,
    memory_soft_limit_bytes: Option<u64>,
    hugetlb_max_bytes: Option<u64>,
    uclamp_min: u32,
    uclamp_max: u32,
    pid_count: u32,
    events_gen: u64,
    file_attr: BTreeMap<u8, (u32, u32, u32)>,
}

struct TreeStats {
    bytes: u64,
    cpu_ns: u64,
    energy_uj: u64,
    wakeup_count: u64,
    pids: usize,
    descendants: usize,
    has_live: bool,
}

struct Hierarchy {
    hier_id: u32,
    subsys_mask: u32,
    subsys_label: String,
    refs: usize,
    next_id: u64,
    nodes: BTreeMap<u64, CgNode>,
    pid_to_cg: BTreeMap<u32, u64>,
    tid_to_cg: BTreeMap<u32, u64>,
    release_agent: String,
}

fn control_find_by_name(name: &str, is_v1: bool, subsys_mask: u32) -> Option<u8> {
    let mut i: usize = 0;
    while i < CONTROLS.len()
        decreases CONTROLS.len() - i,
    {
        let (cname, k, _, vis) = CONTROLS[i];
        if vfs::vops::str_eq(cname, name) {
            let visible = if is_v1 {
                (vis & VIS_V1_BASE) != 0 || (vis & subsys_mask) != 0
            } else {
                (vis & VIS_V2) != 0
            };
            if visible {
                return Some(k);
            }
        }
        i += 1;
    }
    None
}

fn control_default_mode(kind: u8) -> Option<u32> {
    let mut i: usize = 0;
    while i < CONTROLS.len()
        decreases CONTROLS.len() - i,
    {
        if CONTROLS[i].1 == kind {
            return Some(CONTROLS[i].2);
        }
        i += 1;
    }
    None
}

fn control_name_exists(name: &str) -> bool {
    let mut i: usize = 0;
    while i < CONTROLS.len()
        decreases CONTROLS.len() - i,
    {
        if vfs::vops::str_eq(CONTROLS[i].0, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_contains_u64(v: &Vec<u64>, val: u64) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v.len() - i,
    {
        if v[i] == val {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_contains_str(v: &Vec<String>, val: &str) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        decreases v.len() - i,
    {
        if vfs::vops::str_eq(v[i].as_str(), val) {
            return true;
        }
        i += 1;
    }
    false
}

fn push_kv_u64(out: &mut String, key: &str, v: u64) {
    out.push_str(key);
    vfs::vops::push_dec_u64(out, v);
    out.push('\n');
}

fn line_u64(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

fn line_opt_limit(v: Option<u64>, none_line: &str) -> String {
    match v {
        None => String::from(none_line),
        Some(x) => line_u64(x),
    }
}

fn push_str_line(val: &str) -> String {
    let mut s = String::from(val);
    s.push('\n');
    s
}

fn bytes_to_clean_line(b: &[u8]) -> core::result::Result<String, i32> {
    let mut s = vfs::vops::bytes_slice_to_utf8_string(b)?;
    s.push('\n');
    Ok(s)
}

pub exec static DEVICES_RESTRICTED: AtomicBoolCell = AtomicBoolCell::new(false);

fn parse_dev_id_part(b: &[u8]) -> Option<Option<u32>> {
    let s = vfs::vops::bytes_trim(b);
    if vfs::vops::bytes_eq(s, b"*") {
        Some(None)
    } else {
        let v = vfs::vops::parse_u64_dec(s)?;
        if v > (u32::MAX as u64) {
            None
        } else {
            Some(Some(v as u32))
        }
    }
}

fn parse_device_rule(b: &[u8]) -> Result<(u8, Option<u32>, Option<u32>, u8)> {
    let s = vfs::vops::bytes_trim(b);
    if s.len() < 5 {
        return Err(EINVAL);
    }
    let kind: u8 = if s[0] == b'a' {
        0
    } else if s[0] == b'c' {
        1
    } else if s[0] == b'b' {
        2
    } else {
        return Err(EINVAL);
    };
    let mut i: usize = 1;
    if i >= s.len() || (s[i] != b' ' && s[i] != b'\t') {
        return Err(EINVAL);
    }
    while i < s.len() && (s[i] == b' ' || s[i] == b'\t')
        decreases s@.len() - i,
    {
        i += 1;
    }
    let id_start = i;
    while i < s.len() && s[i] != b' ' && s[i] != b'\t'
        decreases s@.len() - i,
    {
        i += 1;
    }
    if i <= id_start || i > s.len() {
        return Err(EINVAL);
    }
    let id_tok = &s[id_start..i];
    let mut colon: Option<usize> = None;
    let mut ci: usize = 0;
    while ci < id_tok.len()
        decreases id_tok@.len() - ci,
    {
        if id_tok[ci] == b':' {
            colon = Some(ci);
            break;
        }
        ci += 1;
    }
    let cpos = colon.ok_or(EINVAL)?;
    if cpos == 0 || cpos >= id_tok.len() || cpos + 1 >= id_tok.len() {
        return Err(EINVAL);
    }
    let maj = parse_dev_id_part(&id_tok[..cpos]).ok_or(EINVAL)?;
    let min = parse_dev_id_part(&id_tok[cpos + 1..]).ok_or(EINVAL)?;
    while i < s.len() && (s[i] == b' ' || s[i] == b'\t')
        decreases s@.len() - i,
    {
        i += 1;
    }
    if i >= s.len() {
        return Err(EINVAL);
    }
    let mut perms: u8 = 0;
    while i < s.len()
        decreases s@.len() - i,
    {
        if s[i] == b'r' {
            perms |= 1;
        } else if s[i] == b'w' {
            perms |= 2;
        } else if s[i] == b'm' {
            perms |= 4;
        } else {
            return Err(EINVAL);
        }
        i += 1;
    }
    if perms == 0 {
        return Err(EINVAL);
    }
    Ok((kind, maj, min, perms))
}

fn device_rule_matches(
    r_kind: u8,
    r_maj: Option<u32>,
    r_min: Option<u32>,
    is_blk: bool,
    maj: u32,
    min: u32,
) -> bool {
    let kind_ok = r_kind == 0 || (r_kind == 2 && is_blk) || (r_kind == 1 && !is_blk);
    if !kind_ok {
        return false;
    }
    let maj_ok = match r_maj {
        None => true,
        Some(m) => m == maj,
    };
    let min_ok = match r_min {
        None => true,
        Some(m) => m == min,
    };
    maj_ok && min_ok
}

fn eval_device_ops(
    ops: &Vec<(bool, u8, Option<u32>, Option<u32>, u8)>,
    is_blk: bool,
    maj: u32,
    min: u32,
) -> u8 {
    let mut mask: u8 = 0;
    let mut i: usize = 0;
    while i < ops.len()
        invariant 0 <= i <= ops@.len(),
        decreases ops@.len() - i,
    {
        let (allow, rk, rmaj, rmin, rperms) = ops[i];
        if device_rule_matches(rk, rmaj, rmin, is_blk, maj, min) {
            if allow {
                mask |= rperms;
            } else {
                mask &= !rperms;
            }
        }
        i += 1;
    }
    mask
}

fn format_device_ops(ops: &Vec<(bool, u8, Option<u32>, Option<u32>, u8)>) -> String {
    let mut out = String::new();
    let mut allow_all = false;
    let mut i: usize = 0;
    while i < ops.len()
        invariant 0 <= i <= ops@.len(),
        decreases ops@.len() - i,
    {
        let (allow, rk, rmaj, rmin, rp) = ops[i];
        if allow && rk == 0 && rmaj.is_none() && rmin.is_none() && rp == 7 {
            allow_all = true;
            out.clear();
        } else if !allow && rk == 0 && rmaj.is_none() && rmin.is_none() && rp == 7 {
            allow_all = false;
            out.clear();
        } else if allow {
            out.push(if rk == 0 { 'a' } else if rk == 1 { 'c' } else { 'b' });
            out.push(' ');
            match rmaj {
                None => out.push('*'),
                Some(m) => vfs::vops::push_dec_u64(&mut out, m as u64),
            }
            out.push(':');
            match rmin {
                None => out.push('*'),
                Some(m) => vfs::vops::push_dec_u64(&mut out, m as u64),
            }
            out.push(' ');
            if (rp & 1) != 0 { out.push('r'); }
            if (rp & 2) != 0 { out.push('w'); }
            if (rp & 4) != 0 { out.push('m'); }
            out.push('\n');
        }
        i += 1;
    }
    if allow_all && out.is_empty() {
        String::from("a *:* rwm\n")
    } else {
        out
    }
}

fn parse_blkio_throttle_line(b: &[u8]) -> Result<(u32, u32, u64)> {
    let s = vfs::vops::bytes_trim(b);
    let mut i: usize = 0;
    while i < s.len() && s[i] != b' ' && s[i] != b'\t'
        decreases s@.len() - i,
    {
        i += 1;
    }
    if i == 0 || i >= s.len() {
        return Err(EINVAL);
    }
    let dev_tok = &s[..i];
    let mut colon: Option<usize> = None;
    let mut ci: usize = 0;
    while ci < dev_tok.len()
        decreases dev_tok@.len() - ci,
    {
        if dev_tok[ci] == b':' {
            colon = Some(ci);
            break;
        }
        ci += 1;
    }
    let cpos = colon.ok_or(EINVAL)?;
    if cpos == 0 || cpos >= dev_tok.len() || cpos + 1 >= dev_tok.len() {
        return Err(EINVAL);
    }
    let maj64 = vfs::vops::parse_u64_dec(&dev_tok[..cpos]).ok_or(EINVAL)?;
    let min64 = vfs::vops::parse_u64_dec(&dev_tok[cpos + 1..]).ok_or(EINVAL)?;
    if maj64 > (u32::MAX as u64) || min64 > (u32::MAX as u64) {
        return Err(EINVAL);
    }
    while i < s.len() && (s[i] == b' ' || s[i] == b'\t')
        decreases s@.len() - i,
    {
        i += 1;
    }
    if i >= s.len() {
        return Err(EINVAL);
    }
    let rate = vfs::vops::parse_u64_dec(&s[i..]).ok_or(EINVAL)?;
    Ok((maj64 as u32, min64 as u32, rate))
}

pub const CHECK_DEV_MKNOD: u32 = u32::MAX;

pub fn check_device_allowed(is_blk: bool, major: u32, minor: u32, open_flags: u32) -> core::result::Result<(), i32> {
    let is_mknod = open_flags == CHECK_DEV_MKNOD;
    if !is_mknod && (open_flags & 0o1000_0000) != 0 {
        return Ok(());
    }
    let (need_perms, bpf_acc): (u8, u32) = if is_mknod {
        (4u8, 1u32)
    } else {
        let acc = open_flags & 3;
        let want_r = acc == 0 || acc == 2 || acc == 3;
        let want_w = acc == 1 || acc == 2 || acc == 3 || (open_flags & 0o1000) != 0;
        let np = (if want_r { 1u8 } else { 0u8 }) | (if want_w { 2u8 } else { 0u8 });
        let bp = (if want_r { 2u32 } else { 0u32 }) | (if want_w { 4u32 } else { 0u32 });
        (np, bp)
    };
    if (crate::bpf::CGROUP_BPF_MASK.load_relaxed() & (1u64 << (crate::bpf::BPF_CGROUP_DEVICE as u64))) != 0 {
        let raw_cg = if crate::sched::STARTED.load_relaxed() {
            crate::sched::current_cg_v2_raw()
        } else {
            0
        };
        let dev_type = if is_blk { 1u32 } else { 2u32 };
        crate::bpf::run_cgroup_device(raw_cg, dev_type, bpf_acc, major, minor)?;
    }
    if !DEVICES_RESTRICTED.load() || need_perms == 0 {
        return Ok(());
    }
    let pid = match crate::process::current_process() {
        Some(p) => p.pid,
        None => return Ok(()),
    };
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else { return Ok(()) };
    let hids = vfs::vops::btree_keys(&st.v1_hiers);
    let mut hi: usize = 0;
    while hi < hids.len()
        invariant 0 <= hi <= hids@.len(),
        decreases hids@.len() - hi,
    {
        if let Some(h) = st.v1_hiers.get(&hids[hi]) {
            if (h.subsys_mask & CTRL_DEVICES) != 0 {
                let vcg = match h.pid_to_cg.get(&pid) {
                    Some(&c) => c,
                    None => 0,
                };
                if let Some(n) = h.nodes.get(&vcg) {
                    let allowed = eval_device_ops(&n.devices_ops, is_blk, major, minor);
                    if (allowed & need_perms) != need_perms {
                        return Err(EPERM);
                    }
                }
            }
        }
        hi += 1;
    }
    Ok(())
}

fn join_strings(parts: &Vec<String>, sep: &str) -> String {
    let mut out = String::new();
    let mut i: usize = 0;
    while i < parts.len()
        decreases parts.len() - i,
    {
        if i > 0 {
            out.push_str(sep);
        }
        out.push_str(parts[i].as_str());
        i += 1;
    }
    out
}

fn split_byte_ranges(b: &[u8], sep: u8) -> (res: Vec<(usize, usize)>)
    ensures
        forall|k: int| 0 <= k < res@.len() ==> (#[trigger] res@[k]).0 <= res@[k].1 && res@[k].1 <= b@.len(),
{
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    let mut start: usize = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= start <= i <= b@.len(),
            forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 && ranges@[k].1 <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == sep {
            ranges.push((start, i));
            start = i + 1;
        }
        i += 1;
    }
    ranges.push((start, b.len()));
    ranges
}

spec fn spec_is_ws_byte(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

fn is_ws_byte(c: u8) -> (ok: bool)
    ensures
        ok == spec_is_ws_byte(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

fn split_ws_ranges(b: &[u8]) -> (res: Vec<(usize, usize)>)
    ensures
        forall|k: int| 0 <= k < res@.len() ==> (#[trigger] res@[k]).0 <= res@[k].1 && res@[k].1 <= b@.len(),
{
    let mut ranges: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            0 <= i <= n,
            n == b@.len(),
            forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 && ranges@[k].1 <= b@.len(),
        decreases n - i,
    {
        let ghost i0 = i;
        while i < n && is_ws_byte(b[i])
            invariant
                i0 <= i <= n,
                n == b@.len(),
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            break;
        }
        let s = i;
        while i < n && !is_ws_byte(b[i])
            invariant
                i0 <= s <= i <= n,
                n == b@.len(),
                i == s ==> (s < n && !spec_is_ws_byte(b[s as int])),
            decreases n - i,
        {
            i += 1;
        }
        ranges.push((s, i));
    }
    ranges
}

fn fmt_cpulist(mask: u64) -> String {
    if mask == 0 {
        return String::from("\n");
    }
    let mut out = String::new();
    let mut first = true;
    let mut b: u32 = 0;
    while b < 64
        invariant
            0 <= b <= 64,
        decreases 64u32 - b,
    {
        if (mask & (1u64 << (b as u64))) != 0 {
            let start = b;
            while b + 1 < 64 && (mask & (1u64 << ((b + 1) as u64))) != 0
                invariant
                    0 <= start <= b < 64,
                decreases 64u32 - b,
            {
                b += 1;
            }
            if !first {
                out.push(',');
            }
            first = false;
            vfs::vops::push_dec_u64(&mut out, start as u64);
            if start != b {
                out.push('-');
                vfs::vops::push_dec_u64(&mut out, b as u64);
            }
        }
        b += 1;
    }
    out.push('\n');
    out
}

fn log_oom_kill(p: &Arc<crate::process::Process>, limit: u64) {
    let name = p.comm.lock_irqsave().clone();
    let mut ln = image_arch::console::KLine::new();
    ln.push_str("Memory cgroup out of memory: Killed process ");
    ln.push_dec_u64(p.pid as u64);
    ln.push_str(" (");
    ln.push_str(name.as_str());
    ln.push_str(") limit=");
    ln.push_dec_u64(limit / 1024);
    ln.push_str("kB");
    ln.print_line();
}

fn default_cg_node(
    parent: u64,
    name: String,
    mode: u32,
    cpuset_cpus_mask: u64,
    cpuset_mems_mask: u64,
    clone_children: bool,
    memory_use_hierarchy: bool,
) -> CgNode {
    CgNode {
        parent,
        name,
        children: BTreeMap::new(),
        uid: 0,
        gid: 0,
        mode,
        subtree_control: Vec::new(),
        memory_max_bytes: None,
        memory_high_bytes: None,
        memory_low_bytes: None,
        memory_min: String::from("0\n"),
        swap_max: String::from("max\n"),
        memory_peak_bytes: 0,
        charged_bytes: 0,
        ev_low: 0,
        ev_high: 0,
        ev_max: 0,
        ev_oom: 0,
        ev_oom_kill: 0,
        pids_max_val: None,
        subtree_pids: 0,
        pids_peak: 0,
        ev_pids_max: 0,
        cpu_weight_val: 100,
        cpu_max_quota_us: None,
        cpu_max_period_us: CPU_PERIOD_DEFAULT_US,
        cpu_period_start_ns: 0,
        cpu_throttled_in_period: false,
        cpu_usage_ns: 0,
        cpu_period_usage_ns: 0,
        cpu_nr_periods: 0,
        cpu_nr_throttled: 0,
        cpu_throttled_ns: 0,
        cpu_energy_uj: 0,
        zram_refaults: 0,
        zram_refault_ns: 0,
        wakeup_count: 0,
        cpuset_cpus_mask,
        cpuset_mems_mask,
        cpuset_mem_migrate: false,
        io_max_rules: BTreeMap::new(),
        io_read_bytes: 0,
        io_write_bytes: 0,
        io_read_ios: 0,
        io_write_ios: 0,
        frozen: false,
        clone_children,
        notify_on_release: false,
        memory_use_hierarchy,
        devices_rules: String::from("a *:* rwm\n"),
        devices_ops: {
            let mut v = Vec::new();
            v.push((true, 0u8, None, None, 7u8));
            v
        },
        memory_soft_limit_bytes: None,
        hugetlb_max_bytes: None,
        uclamp_min: 0,
        uclamp_max: crate::sched::UCLAMP_MAX_VAL,
        bpf_types: 0,
        pid_count: 0,
        events_gen: 0,
        file_attr: BTreeMap::new(),
    }
}

impl Hierarchy {
    #[verifier::exec_allows_no_decreases_clause]
    fn tree_stats(&self, cg: u64) -> TreeStats {
        if !self.nodes.contains_key(&cg) {
            return TreeStats { bytes: 0, cpu_ns: 0, energy_uj: 0, wakeup_count: 0, pids: 0, descendants: 0, has_live: false };
        }
        let mut out = TreeStats { bytes: 0, cpu_ns: 0, energy_uj: 0, wakeup_count: 0, pids: 0, descendants: 0, has_live: false };
        let mut stack: Vec<u64> = Vec::new();
        stack.push(cg);
        let mut subtree: BTreeMap<u64, ()> = BTreeMap::new();
        while stack.len() > 0
        {
            let Some(cur) = stack.pop() else { break };
            if subtree.contains_key(&cur) {
                continue;
            }
            subtree.insert(cur, ());
            if let Some(n) = self.nodes.get(&cur) {
                out.bytes = out.bytes.saturating_add(n.charged_bytes);
                out.cpu_ns = out.cpu_ns.saturating_add(n.cpu_usage_ns);
                out.energy_uj = out.energy_uj.saturating_add(n.cpu_energy_uj);
                out.wakeup_count = out.wakeup_count.saturating_add(n.wakeup_count);
                if self.hier_id == 0 && cur == 0 {
                    let mut c: usize = 0;
                    while c < crate::percpu::MAX_CPUS
                        invariant 0 <= c <= crate::percpu::MAX_CPUS,
                        decreases crate::percpu::MAX_CPUS - c,
                    {
                        let s = ROOT_CG_STATS.on(c);
                        out.cpu_ns = out.cpu_ns.saturating_add(s.cpu_ns.load_relaxed());
                        out.energy_uj = out.energy_uj.saturating_add(s.energy_uj.load_relaxed());
                        c += 1;
                    }
                }
                if self.hier_id == 0 && (cur as usize) < CG_FAST_N {
                    let fs = &CG_FAST_STATS[cur as usize];
                    if cur > 0 {
                        let f_add = fs.anon_add.load_relaxed();
                        let f_sub = fs.anon_sub.load_relaxed();
                        out.bytes = out.bytes.saturating_add(f_add.saturating_sub(f_sub));
                    }
                    out.wakeup_count = out.wakeup_count.saturating_add(fs.wakeups.load_relaxed());
                    out.cpu_ns = out.cpu_ns.saturating_add(fs.cpu_ns.load_relaxed());
                    out.energy_uj = out.energy_uj.saturating_add(fs.energy_uj.load_relaxed());
                }
                out.descendants = out.descendants.saturating_add(n.children.len());
                let mut cit = n.children.iter();
                while let Some((_, &ch)) = cit.next()
                {
                    stack.push(ch);
                }
            }
        }
        let mut pit = self.pid_to_cg.iter();
        while let Some((_, &c)) = pit.next()
        {
            if subtree.contains_key(&c) {
                out.pids = out.pids.saturating_add(1);
                out.has_live = true;
            }
        }
        out
    }

    fn check_limit(&mut self, cg: u64, delta: u64) -> Option<u64> {
        let mut chain_cgs = Vec::new();
        let mut usages = Vec::new();
        let mut limits = Vec::new();
        let mut cur_cg = cg;
        let mut step: usize = 0;
        while step < CG_MAX_DEPTH
            invariant
                0 <= step <= CG_MAX_DEPTH,
                chain_cgs@.len() == usages@.len(),
                usages@.len() == limits@.len(),
            decreases CG_MAX_DEPTH - step,
        {
            let Some(n) = self.nodes.get(&cur_cg) else { break };
            let limit = n.memory_max_bytes;
            let parent = n.parent;
            chain_cgs.push(cur_cg);
            usages.push(self.tree_stats(cur_cg).bytes);
            limits.push(limit);
            if cur_cg == 0 || parent == cur_cg {
                break;
            }
            cur_cg = parent;
            step += 1;
        }
        if let Some(lim) = check_hierarchy_limit(&usages, &limits, delta) {
            let mut idx: usize = 0;
            while idx < chain_cgs.len()
                invariant
                    0 <= idx <= chain_cgs@.len(),
                    usages@.len() == chain_cgs@.len(),
                    limits@.len() == chain_cgs@.len(),
                decreases chain_cgs@.len() - idx,
            {
                let hit_cg = chain_cgs[idx];
                let hit = match limits[idx] {
                    Some(l) => l == lim && usages[idx].saturating_add(delta) > lim,
                    None => false,
                };
                if hit {
                    if let Some(n) = self.nodes.get_mut(&hit_cg) {
                        n.ev_max = n.ev_max.saturating_add(1);
                        n.ev_oom = n.ev_oom.saturating_add(1);
                        n.ev_oom_kill = n.ev_oom_kill.saturating_add(1);
                    }
                    break;
                }
                idx += 1;
            }
            return Some(lim);
        }
        None
    }

    fn path_of(&self, mut cg: u64) -> String {
        if cg == 0 || !self.nodes.contains_key(&cg) {
            return String::from("/");
        }
        let mut parts: Vec<String> = Vec::new();
        let mut step: usize = 0;
        while cg != 0 && step < CG_MAX_DEPTH
            invariant
                0 <= step <= CG_MAX_DEPTH,
            decreases CG_MAX_DEPTH - step,
        {
            let Some(n) = self.nodes.get(&cg) else { break };
            parts.push(n.name.clone());
            cg = n.parent;
            step += 1;
        }
        let mut s = String::new();
        while parts.len() > 0
            decreases parts.len(),
        {
            if let Some(p) = parts.pop() {
                s.push('/');
                s.push_str(p.as_str());
            }
        }
        if s.is_empty() { String::from("/") } else { s }
    }

    fn collect_ancestors(&self, mut cg: u64, out: &mut Vec<u64>) {
        let mut step: usize = 0;
        while step < CG_MAX_DEPTH
            decreases CG_MAX_DEPTH - step,
        {
            let Some(n) = self.nodes.get(&cg) else { break };
            if !vec_contains_u64(out, cg) {
                out.push(cg);
            }
            if cg == 0 {
                break;
            }
            cg = n.parent;
            step += 1;
        }
    }

    fn add_subtree_pids(&mut self, start_cg: u64, delta: i64, notify: &mut Vec<u64>, record_notify: bool) {
        let mut cur = start_cg;
        let mut step: usize = 0;
        while step < CG_MAX_DEPTH
            invariant 0 <= step <= CG_MAX_DEPTH,
            decreases CG_MAX_DEPTH - step,
        {
            let Some(n) = self.nodes.get_mut(&cur) else { break };
            let next_p = n.parent;
            let prev = n.subtree_pids;
            let next = if delta > 0 {
                let nv = prev.saturating_add(delta as u64);
                if nv > n.pids_peak {
                    n.pids_peak = nv;
                }
                nv
            } else if delta < 0 {
                let sub_amt = if delta == i64::MIN { u64::MAX } else { (-delta) as u64 };
                prev.saturating_sub(sub_amt)
            } else {
                prev
            };
            n.subtree_pids = next;
            if record_notify && ((delta > 0 && prev == 0 && next > 0) || (delta < 0 && prev > 0 && next == 0)) {
                n.events_gen = n.events_gen.wrapping_add(1);
                if !vec_contains_u64(notify, cur) {
                    notify.push(cur);
                }
            }
            if cur == 0 || next_p == cur {
                break;
            }
            cur = next_p;
            step += 1;
        }
    }

    fn track_pid_insert(&mut self, pid: u32, cg: u64) -> Option<u64> {
        let prev = self.pid_to_cg.insert(pid, cg);
        let changed = match prev {
            Some(old_cg) => old_cg != cg,
            None => true,
        };
        if changed {
            if let Some(old_cg) = prev {
                if let Some(on) = self.nodes.get_mut(&old_cg) {
                    on.pid_count = on.pid_count.saturating_sub(1);
                }
            }
            if let Some(nn) = self.nodes.get_mut(&cg) {
                nn.pid_count = nn.pid_count.saturating_add(1);
            }
        }
        prev
    }

    fn track_pid_remove(&mut self, pid: u32) -> Option<u64> {
        let prev = self.pid_to_cg.remove(&pid);
        if let Some(old_cg) = prev {
            if let Some(on) = self.nodes.get_mut(&old_cg) {
                on.pid_count = on.pid_count.saturating_sub(1);
            }
        }
        prev
    }
}

struct State {
    v2: Hierarchy,
    next_hier_id: u32,
    v1_hiers: BTreeMap<u32, Hierarchy>,
    v1_mounts: BTreeMap<String, String>,
    proc_anon: BTreeMap<u32, u64>,
    tmpfs_files: BTreeMap<(usize, u64), (u64, u64)>,
    io_throttle_buckets: BTreeMap<(u64, u32, u32, bool), (u64, u64, u64)>,
}

exec static CG_CLASS: LockClass = LockClass::new("cgroup2");
exec static CG_STATE: SpinLock<Option<State>> = SpinLock::new(&CG_CLASS, None);
exec static FREEZE_WQ_CLASS: LockClass = LockClass::new("cgroup_freeze_wq");
exec static FREEZE_WQ: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&FREEZE_WQ_CLASS);
exec static CPU_THROTTLE_WQ_CLASS: LockClass = LockClass::new("cgroup_cpu_throttle_wq");
exec static CPU_THROTTLE_WQ: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&CPU_THROTTLE_WQ_CLASS);
exec static MEM_HIGH_WQ_CLASS: LockClass = LockClass::new("cgroup_mem_high_wq");
exec static MEM_HIGH_WQ: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&MEM_HIGH_WQ_CLASS);
exec static IO_THROTTLE_WQ_CLASS: LockClass = LockClass::new("cgroup_io_throttle_wq");
exec static IO_THROTTLE_WQ: crate::sched::WaitQueue = crate::sched::WaitQueue::with_class(&IO_THROTTLE_WQ_CLASS);
pub exec static CPU_WEIGHT_CUSTOM: AtomicBoolCell = AtomicBoolCell::new(false);
pub exec static IO_MAX_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static CG_CPU_WEIGHTS: [AtomicU64Cell; 64] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static MEM_LIMIT_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static PIDS_LIMIT_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static V1_PIDS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub exec static FROZEN_COUNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static CG_FS_ID: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static CPUSET_CUSTOM: AtomicBoolCell = AtomicBoolCell::new(false);
exec static IO_MULTI_CG: AtomicBoolCell = AtomicBoolCell::new(false);
exec static V1_IO_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
pub(crate) exec static UCLAMP_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static MEM_SLOW_PATH: AtomicBoolCell = AtomicBoolCell::new(false);
exec static TMPFS_CHARGED_ANY: AtomicBoolCell = AtomicBoolCell::new(false);
exec static V1_MEM_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static PROC_ANON_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static V1_HIERS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static V1_CPU_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static CPU_QUOTA_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
const CG_FAST_BITS_WORDS: usize = 128;
const CG_FAST_BITS_CAP: usize = 8192;

exec static CG_CPU_QUOTA_BITS: [AtomicU64Cell; 128] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static CG_CPU_QUOTA_OVERFLOW: AtomicBoolCell = AtomicBoolCell::new(false);
exec static CG_MEM_LIMIT_BITS: [AtomicU64Cell; 128] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static CG_MEM_LIMIT_OVERFLOW: AtomicBoolCell = AtomicBoolCell::new(false);
exec static CG_UCLAMP_BITS: [AtomicU64Cell; 128] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];
exec static CG_UCLAMP_OVERFLOW: AtomicBoolCell = AtomicBoolCell::new(false);

fn set_cg_fast_bit(bits: &[AtomicU64Cell; 128], overflow: &AtomicBoolCell, id: u64) {
    if (id as usize) < CG_FAST_BITS_CAP {
        let nu = id as usize;
        let wi = nu >> 6usize;
        let bi = (nu & 63usize) as u64;
        proof {
            assert((nu >> 6usize) < 128usize && (nu & 63usize) < 64usize) by (bit_vector)
                requires nu < 8192usize;
        }
        let cur = bits[wi].load_relaxed();
        bits[wi].store(cur | (1u64 << bi));
    } else {
        overflow.store(true);
    }
}

fn clear_cg_fast_bit(bits: &[AtomicU64Cell; 128], id: u64) {
    if (id as usize) < CG_FAST_BITS_CAP {
        let nu = id as usize;
        let wi = nu >> 6usize;
        let bi = (nu & 63usize) as u64;
        proof {
            assert((nu >> 6usize) < 128usize && (nu & 63usize) < 64usize) by (bit_vector)
                requires nu < 8192usize;
        }
        let cur = bits[wi].load_relaxed();
        bits[wi].store(cur & !(1u64 << bi));
    }
}

fn ancestor_has_cpu_quota(v2: &Hierarchy, start_cg: u64) -> bool {
    let mut cur = start_cg;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        invariant 0 <= step <= CG_MAX_DEPTH,
        decreases CG_MAX_DEPTH - step,
    {
        let Some(n) = v2.nodes.get(&cur) else { return false; };
        if n.cpu_max_quota_us.is_some() {
            return true;
        }
        if cur == 0 || n.parent == cur {
            return false;
        }
        cur = n.parent;
        step += 1;
    }
    false
}

fn ancestor_has_mem_limit(v2: &Hierarchy, start_cg: u64) -> bool {
    let mut cur = start_cg;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        invariant 0 <= step <= CG_MAX_DEPTH,
        decreases CG_MAX_DEPTH - step,
    {
        let Some(n) = v2.nodes.get(&cur) else { return false; };
        if n.memory_max_bytes.is_some() || n.memory_high_bytes.is_some() {
            return true;
        }
        if cur == 0 || n.parent == cur {
            return false;
        }
        cur = n.parent;
        step += 1;
    }
    false
}

fn ancestor_has_uclamp(v2: &Hierarchy, start_cg: u64) -> bool {
    let mut cur = start_cg;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        invariant 0 <= step <= CG_MAX_DEPTH,
        decreases CG_MAX_DEPTH - step,
    {
        let Some(n) = v2.nodes.get(&cur) else { return false; };
        if n.uclamp_min > 0 || n.uclamp_max < crate::sched::UCLAMP_MAX_VAL {
            return true;
        }
        if cur == 0 || n.parent == cur {
            return false;
        }
        cur = n.parent;
        step += 1;
    }
    false
}

fn rebuild_cpu_quota_bits(v2: &Hierarchy) {
    let mut tmp = [0u64; 128];
    let mut overflow = false;
    let mut any_quota = false;
    let nids = vfs::vops::btree_keys(&v2.nodes);
    let mut ni: usize = 0;
    while ni < nids.len()
        invariant
            0 <= ni <= nids@.len(),
            tmp@.len() == 128,
        decreases nids@.len() - ni,
    {
        let nid = nids[ni];
        let has_q = ancestor_has_cpu_quota(v2, nid);
        if has_q {
            any_quota = true;
            if (nid as usize) < CG_FAST_BITS_CAP {
                let nu = nid as usize;
                let wi = nu >> 6usize;
                let bi = (nu & 63usize) as u64;
                proof {
                    assert((nu >> 6usize) < 128usize && (nu & 63usize) < 64usize) by (bit_vector)
                        requires nu < 8192usize;
                }
                tmp[wi] = tmp[wi] | (1u64 << bi);
            } else {
                overflow = true;
            }
        }
        ni += 1;
    }
    let mut k: usize = 0;
    while k < CG_FAST_BITS_WORDS
        invariant 0 <= k <= 128usize,
        decreases 128usize - k,
    {
        CG_CPU_QUOTA_BITS[k].store(tmp[k]);
        k += 1;
    }
    CG_CPU_QUOTA_OVERFLOW.store(overflow);
    CPU_QUOTA_ACTIVE.store(any_quota);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn cg_has_cpu_quota(cg: u64) -> bool {
    if !CPU_QUOTA_ACTIVE.load_relaxed() {
        return false;
    }
    if (cg as usize) >= CG_FAST_BITS_CAP {
        return CG_CPU_QUOTA_OVERFLOW.load_relaxed();
    }
    let cu = cg as usize;
    let wi = cu >> 6usize;
    let bi = (cu & 63usize) as u64;
    proof {
        assert((cu >> 6usize) < 128usize && (cu & 63usize) < 64usize) by (bit_vector)
            requires cu < 8192usize;
    }
    (CG_CPU_QUOTA_BITS[wi].load_relaxed() & (1u64 << bi)) != 0
}

fn rebuild_mem_limit_bits(v2: &Hierarchy) {
    let mut tmp = [0u64; 128];
    let mut overflow = false;
    let nids = vfs::vops::btree_keys(&v2.nodes);
    let mut ni: usize = 0;
    while ni < nids.len()
        invariant
            0 <= ni <= nids@.len(),
            tmp@.len() == 128,
        decreases nids@.len() - ni,
    {
        let nid = nids[ni];
        let has_m = ancestor_has_mem_limit(v2, nid);
        if has_m {
            if (nid as usize) < CG_FAST_BITS_CAP {
                let nu = nid as usize;
                let wi = nu >> 6usize;
                let bi = (nu & 63usize) as u64;
                proof {
                    assert((nu >> 6usize) < 128usize && (nu & 63usize) < 64usize) by (bit_vector)
                        requires nu < 8192usize;
                }
                tmp[wi] = tmp[wi] | (1u64 << bi);
            } else {
                overflow = true;
            }
        }
        ni += 1;
    }
    let mut k: usize = 0;
    while k < CG_FAST_BITS_WORDS
        invariant 0 <= k <= 128usize,
        decreases 128usize - k,
    {
        CG_MEM_LIMIT_BITS[k].store(tmp[k]);
        k += 1;
    }
    CG_MEM_LIMIT_OVERFLOW.store(overflow);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn cg_has_mem_limit(cg: u64) -> bool {
    if MEM_LIMIT_COUNT.load_relaxed() == 0 && !MEM_SLOW_PATH.load_relaxed() {
        return false;
    }
    if (cg as usize) >= CG_FAST_BITS_CAP {
        return CG_MEM_LIMIT_OVERFLOW.load_relaxed();
    }
    let cu = cg as usize;
    let wi = cu >> 6usize;
    let bi = (cu & 63usize) as u64;
    proof {
        assert((cu >> 6usize) < 128usize && (cu & 63usize) < 64usize) by (bit_vector)
            requires cu < 8192usize;
    }
    (CG_MEM_LIMIT_BITS[wi].load_relaxed() & (1u64 << bi)) != 0
}

fn rebuild_uclamp_bits(v2: &Hierarchy) {
    let mut tmp = [0u64; 128];
    let mut overflow = false;
    let mut any_uc = false;
    let nids = vfs::vops::btree_keys(&v2.nodes);
    let mut ni: usize = 0;
    while ni < nids.len()
        invariant
            0 <= ni <= nids@.len(),
            tmp@.len() == 128,
        decreases nids@.len() - ni,
    {
        let nid = nids[ni];
        let has_u = ancestor_has_uclamp(v2, nid);
        if has_u {
            any_uc = true;
            if (nid as usize) < CG_FAST_BITS_CAP {
                let nu = nid as usize;
                let wi = nu >> 6usize;
                let bi = (nu & 63usize) as u64;
                proof {
                    assert((nu >> 6usize) < 128usize && (nu & 63usize) < 64usize) by (bit_vector)
                        requires nu < 8192usize;
                }
                tmp[wi] = tmp[wi] | (1u64 << bi);
            } else {
                overflow = true;
            }
        }
        ni += 1;
    }
    let mut k: usize = 0;
    while k < CG_FAST_BITS_WORDS
        invariant 0 <= k <= 128usize,
        decreases 128usize - k,
    {
        CG_UCLAMP_BITS[k].store(tmp[k]);
        k += 1;
    }
    CG_UCLAMP_OVERFLOW.store(overflow);
    UCLAMP_ACTIVE.store(any_uc);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn cg_has_uclamp(cg: u64) -> bool {
    if !UCLAMP_ACTIVE.load_relaxed() {
        return false;
    }
    if (cg as usize) >= CG_FAST_BITS_CAP {
        return CG_UCLAMP_OVERFLOW.load_relaxed();
    }
    let cu = cg as usize;
    let wi = cu >> 6usize;
    let bi = (cu & 63usize) as u64;
    proof {
        assert((cu >> 6usize) < 128usize && (cu & 63usize) < 64usize) by (bit_vector)
            requires cu < 8192usize;
    }
    (CG_UCLAMP_BITS[wi].load_relaxed() & (1u64 << bi)) != 0
}

fn flush_fast_anon_into_v2(v2: &mut Hierarchy) {
    let mut i: usize = 1;
    while i < CG_FAST_N
        invariant 1 <= i <= CG_FAST_N,
        decreases CG_FAST_N - i,
    {
        let add = CG_FAST_STATS[i].anon_add.swap(0);
        let sub = CG_FAST_STATS[i].anon_sub.swap(0);
        if add != sub {
            let key = i as u64;
            if let Some(n) = v2.nodes.get_mut(&key) {
                if add >= sub {
                    n.charged_bytes = n.charged_bytes.saturating_add(add - sub);
                    if n.charged_bytes > n.memory_peak_bytes {
                        n.memory_peak_bytes = n.charged_bytes;
                    }
                } else {
                    n.charged_bytes = n.charged_bytes.saturating_sub(sub - add);
                }
            }
        }
        i += 1;
    }
}

const CG_FAST_N: usize = 256;
struct CgFastStats {
    wakeups: AtomicU64Cell,
    anon_add: AtomicU64Cell,
    anon_sub: AtomicU64Cell,
    io_rbytes: AtomicU64Cell,
    io_wbytes: AtomicU64Cell,
    io_rios: AtomicU64Cell,
    io_wios: AtomicU64Cell,
    cpu_ns: AtomicU64Cell,
    energy_uj: AtomicU64Cell,
}

exec static CG_FAST_STATS: [CgFastStats; 256] = [
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
    CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) }, CgFastStats { wakeups: AtomicU64Cell::new(0), anon_add: AtomicU64Cell::new(0), anon_sub: AtomicU64Cell::new(0), io_rbytes: AtomicU64Cell::new(0), io_wbytes: AtomicU64Cell::new(0), io_rios: AtomicU64Cell::new(0), io_wios: AtomicU64Cell::new(0), cpu_ns: AtomicU64Cell::new(0), energy_uj: AtomicU64Cell::new(0) },
];

exec static PID_TO_CG_CACHE: [AtomicU64Cell; 256] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn pid_cg_slot(pid: u32) -> (idx: usize)
    ensures idx < 256usize,
{
    #[verifier::truncate]
    let idx = (pid as usize) & 255usize;
    proof {
        assert((((pid as usize) & 255usize) < 256usize)) by (bit_vector);
    }
    idx
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pid_cg_cache_set(pid: u32, cg: u64) {
    let idx = pid_cg_slot(pid);
    let val = if cg <= 0x7fff_fffe {
        ((pid as u64) << 32) | (cg + 1)
    } else {
        0
    };
    PID_TO_CG_CACHE[idx].store_relaxed(val);
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pid_cg_cache_get(pid: u32) -> Option<u64> {
    let v = PID_TO_CG_CACHE[pid_cg_slot(pid)].load_relaxed();
    let low = v & 0xffff_ffff;
    if v != 0 && (v >> 32) == (pid as u64) && low > 0 {
        Some(low - 1)
    } else {
        None
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pid_cg_cache_clear(pid: u32) {
    let idx = pid_cg_slot(pid);
    let cur = PID_TO_CG_CACHE[idx].load_relaxed();
    if (cur >> 32) == (pid as u64) {
        PID_TO_CG_CACHE[idx].store_relaxed(0);
    }
}

pub fn tmpfs_charged_any() -> bool {
    TMPFS_CHARGED_ANY.load_relaxed()
}

exec static CGROUP_BPF_TYPE_BUCKETS: [AtomicU64Cell; 512] = [
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
];

pub fn enc_dir_pub(id: u64) -> u64 {
    if id <= CG_MAX_ID { enc_dir(id) } else { enc_dir(0) }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn v2_raw_has_bpf_type(raw: u64, attach_type: u32) -> bool {
    if attach_type >= 64 {
        return true;
    }
    #[verifier::truncate]
    let idx = (raw as usize) & 511usize;
    proof {
        assert((((raw as usize) & 511usize) < 512usize)) by (bit_vector);
    }
    (CGROUP_BPF_TYPE_BUCKETS[idx].load_relaxed() & (1u64 << (attach_type as u64))) != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
pub fn rebuild_bpf_type_buckets(attached: &[(u64, u32)]) {
    let mut direct: BTreeMap<u64, u64> = BTreeMap::new();
    let mut ai: usize = 0;
    while ai < attached.len()
        invariant 0 <= ai <= attached@.len(),
        decreases attached@.len() - ai,
    {
        let (cg_ino, at) = attached[ai];
        if at < 64 {
            let raw_cg = match dec_ino(cg_ino) {
                Some((c, 0)) => c,
                _ => cg_ino,
            };
            let cur_m = match direct.get(&raw_cg) {
                Some(&v) => v,
                None => 0u64,
            };
            direct.insert(raw_cg, cur_m | (1u64 << (at as u64)));
        }
        ai += 1;
    }
    let mut tmp = [0u64; 512];
    {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        if let Some(ref mut st) = *cg_g {
            let nids = vfs::vops::btree_keys(&st.v2.nodes);
            let mut ni: usize = 0;
            while ni < nids.len()
                invariant 0 <= ni <= nids@.len(),
                decreases nids@.len() - ni,
            {
                let nid = nids[ni];
                let mut eff: u64 = 0;
                let mut cur = nid;
                let mut step: usize = 0;
                while step < CG_MAX_DEPTH
                    invariant 0 <= step <= CG_MAX_DEPTH,
                    decreases CG_MAX_DEPTH - step,
                {
                    if let Some(&dm) = direct.get(&cur) {
                        eff |= dm;
                    }
                    let Some(n) = st.v2.nodes.get(&cur) else { break };
                    if cur == 0 || n.parent == cur {
                        break;
                    }
                    cur = n.parent;
                    step += 1;
                }
                if let Some(node) = st.v2.nodes.get_mut(&nid) {
                    node.bpf_types = eff;
                }
                if eff != 0 {
                    #[verifier::truncate]
                    let bidx = (nid as usize) & 511usize;
                    proof {
                        assert((((nid as usize) & 511usize) < 512usize)) by (bit_vector);
                    }
                    tmp[bidx] = tmp[bidx] | eff;
                }
                ni += 1;
            }
        }
    }
    let mut bi: usize = 0;
    while bi < 512
        decreases 512usize - bi,
    {
        CGROUP_BPF_TYPE_BUCKETS[bi].store(tmp[bi]);
        bi += 1;
    }
}

struct CpuRootCgStats {
    io_rbytes: AtomicU64Cell,
    io_wbytes: AtomicU64Cell,
    io_rios: AtomicU64Cell,
    io_wios: AtomicU64Cell,
    anon_add: AtomicU64Cell,
    anon_sub: AtomicU64Cell,
    cpu_ns: AtomicU64Cell,
    energy_uj: AtomicU64Cell,
}

const fn new_cpu_root_cg_stats() -> CpuRootCgStats {
    CpuRootCgStats {
        io_rbytes: AtomicU64Cell::new(0),
        io_wbytes: AtomicU64Cell::new(0),
        io_rios: AtomicU64Cell::new(0),
        io_wios: AtomicU64Cell::new(0),
        anon_add: AtomicU64Cell::new(0),
        anon_sub: AtomicU64Cell::new(0),
        cpu_ns: AtomicU64Cell::new(0),
        energy_uj: AtomicU64Cell::new(0),
    }
}

exec static ROOT_CG_STATS: crate::percpu::PerCpu<CpuRootCgStats> = crate::percpu::PerCpu::new(
    new_cpu_root_cg_stats(), new_cpu_root_cg_stats(),
    new_cpu_root_cg_stats(), new_cpu_root_cg_stats(),
    new_cpu_root_cg_stats(), new_cpu_root_cg_stats(),
    new_cpu_root_cg_stats(), new_cpu_root_cg_stats(),
);
exec static ROOT_ANON_PEAK: AtomicU64Cell = AtomicU64Cell::new(0);

fn root_anon_total() -> u64 {
    let om = crate::smp::online_mask_relaxed();
    let mut m = if om != 0 { om } else { 1u64 };
    let mut add_tot: u64 = 0;
    let mut sub_tot: u64 = 0;
    let mut c: usize = 0;
    while m != 0 && c < crate::percpu::MAX_CPUS
        invariant
            0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        if (m & 1u64) != 0 {
            let s = ROOT_CG_STATS.on(c);
            add_tot = add_tot.saturating_add(s.anon_add.load_relaxed());
            sub_tot = sub_tot.saturating_add(s.anon_sub.load_relaxed());
        }
        m >>= 1u64;
        c += 1;
    }
    add_tot.saturating_sub(sub_tot)
}

fn root_io_totals() -> (u64, u64, u64, u64) {
    let mut rb: u64 = 0;
    let mut wb: u64 = 0;
    let mut ri: u64 = 0;
    let mut wi: u64 = 0;
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant 0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        let s = ROOT_CG_STATS.on(c);
        rb = rb.saturating_add(s.io_rbytes.load_relaxed());
        wb = wb.saturating_add(s.io_wbytes.load_relaxed());
        ri = ri.saturating_add(s.io_rios.load_relaxed());
        wi = wi.saturating_add(s.io_wios.load_relaxed());
        c += 1;
    }
    (rb, wb, ri, wi)
}

const MEMCG_STOCK_BATCH: u64 = 256 * 4096;

#[repr(align(128))]
struct MemcgFastStock {
    packed: AtomicU64Cell,
}

const fn pack_memcg_tag(pid: u32, gen: u64) -> u64 {
    (((pid as u64) & 0x3f_ffffu64) << 42u64) | ((gen & 0x3f_ffffu64) << 20u64)
}

exec static MEMCG_STOCK: crate::percpu::PerCpu<MemcgFastStock> = crate::percpu::PerCpu::new(
    MemcgFastStock { packed: AtomicU64Cell::new(0) }, MemcgFastStock { packed: AtomicU64Cell::new(0) },
    MemcgFastStock { packed: AtomicU64Cell::new(0) }, MemcgFastStock { packed: AtomicU64Cell::new(0) },
    MemcgFastStock { packed: AtomicU64Cell::new(0) }, MemcgFastStock { packed: AtomicU64Cell::new(0) },
    MemcgFastStock { packed: AtomicU64Cell::new(0) }, MemcgFastStock { packed: AtomicU64Cell::new(0) },
);
exec static MEMCG_STOCK_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
exec static MEMCG_STOCK_NONEMPTY: AtomicU32Cell = AtomicU32Cell::new(0);

fn uncharge_in_state_v2(st: &mut State, pid: u32, bytes: u64) {
    if bytes == 0 {
        return;
    }
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    let cur_proc = match st.proc_anon.get(&pid) {
        Some(&v) => v,
        None => {
            if cg > 0 && (cg as usize) < CG_FAST_N {
                let _ = CG_FAST_STATS[cg as usize].anon_sub.fetch_add(bytes);
            } else {
                let _ = ROOT_CG_STATS.this().anon_sub.fetch_add(bytes);
            }
            return;
        }
    };
    let (sub, fast_sub) = if cur_proc >= bytes { (bytes, 0u64) } else { (cur_proc, bytes - cur_proc) };
    if fast_sub > 0 {
        if cg > 0 && (cg as usize) < CG_FAST_N {
            let _ = CG_FAST_STATS[cg as usize].anon_sub.fetch_add(fast_sub);
        } else {
            let _ = ROOT_CG_STATS.this().anon_sub.fetch_add(fast_sub);
        }
    }
    if sub == 0 {
        return;
    }
    let cur_cg = match st.v2.nodes.get(&cg) {
        Some(n) => n.charged_bytes,
        None => 0,
    };
    let (_s, new_proc, new_cg) = uncharge_anon_step(cur_proc, cur_cg, sub);
    st.proc_anon.insert(pid, new_proc);
    PROC_ANON_ACTIVE.store(true);
    if let Some(n) = st.v2.nodes.get_mut(&cg) {
        n.charged_bytes = new_cg;
    }
}

fn drain_all_memcg_stocks() {
    if MEMCG_STOCK_NONEMPTY.load_relaxed() == 0 {
        return;
    }
    if MEMCG_STOCK_NONEMPTY.swap(0) == 0 {
        return;
    }
    let mut drained = [(0u32, 0u64); crate::percpu::MAX_CPUS];
    let mut any = false;
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant 0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        let s = MEMCG_STOCK.on(c);
        if s.packed.load_relaxed() != 0 {
            let v = s.packed.swap(0);
            let pages = v & 0xf_ffffu64;
            if pages > 0 {
                let spid_u = (v >> 42u64) & 0x3f_ffffu64;
                #[verifier::truncate]
                let spid = spid_u as u32;
                drained[c] = (spid, pages << 12u64);
                any = true;
            }
        }
        c += 1;
    }
    if !any {
        return;
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return };
    let mut i: usize = 0;
    while i < crate::percpu::MAX_CPUS
        invariant 0 <= i <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - i,
    {
        if drained[i].1 > 0 {
            uncharge_in_state_v2(st, drained[i].0, drained[i].1);
        }
        i += 1;
    }
}

fn is_mem_control_kind(kind: u8) -> bool {
    kind == 11 || kind == 20 || kind == 25 || kind == 27 || kind == 28
        || kind == 32 || kind == 35 || kind == 64 || kind == 67 || kind == 69
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn init_state_cold(slot: &mut Option<State>) {
    let cpu_mask = crate::smp::online_mask().max(1);
    let mut nodes = BTreeMap::new();
    nodes.insert(0, default_cg_node(0, String::from("/"), 0o755, cpu_mask, 1, false, true));
    *slot = Some(State {
        v2: Hierarchy {
            hier_id: 0,
            subsys_mask: CTRL_V2_MASK,
            subsys_label: String::new(),
            refs: 1,
            next_id: 1,
            nodes,
            pid_to_cg: BTreeMap::new(),
            tid_to_cg: BTreeMap::new(),
            release_agent: String::from("\n"),
        },
        next_hier_id: 1,
        v1_hiers: BTreeMap::new(),
        v1_mounts: BTreeMap::new(),
        proc_anon: BTreeMap::new(),
        tmpfs_files: BTreeMap::new(),
        io_throttle_buckets: BTreeMap::new(),
    });
}

fn set_cg_cpu_weight_fast(cg: u64, w: u32) {
    if w != 100 {
        CPU_WEIGHT_CUSTOM.store(true);
    }
    if cg >= 256u64 {
        return;
    }
    let idx = cg as usize;
    let wi = idx / 4usize;
    let shift = ((idx % 4usize) * 16usize) as u64;
    let lane_mask = !(0xffffu64 << shift);
    let val16 = (w & 0xffffu32) as u64;
    let cur = CG_CPU_WEIGHTS[wi].load_relaxed();
    CG_CPU_WEIGHTS[wi].store((cur & lane_mask) | (val16 << shift));
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn cpu_weight_of_raw(raw_cg: u64) -> u32 {
    if !CPU_WEIGHT_CUSTOM.load_relaxed() || raw_cg >= 256u64 {
        return 100;
    }
    let idx = raw_cg as usize;
    let wi = idx / 4usize;
    let shift = ((idx % 4usize) * 16usize) as u64;
    #[verifier::truncate]
    let w16 = ((CG_CPU_WEIGHTS[wi].load_relaxed() >> shift) & 0xffffu64) as u32;
    if w16 == 0 { 100 } else { w16 }
}

fn ensure_state(slot: &mut Option<State>) {
    if slot.is_none() {
        init_state_cold(slot);
    }
}

fn hier_move_pid_charge(h: &mut Hierarchy, old_cg: u64, new_cg: u64, anon: u64) {
    let old_c = match h.nodes.get(&old_cg) {
        Some(n) => n.charged_bytes,
        None => 0,
    };
    let new_c = match h.nodes.get(&new_cg) {
        Some(n) => n.charged_bytes,
        None => 0,
    };
    let (old_after, new_after) = move_pid_charge_step(old_c, new_c, anon);
    if let Some(on) = h.nodes.get_mut(&old_cg) {
        on.charged_bytes = old_after;
    }
    if let Some(nn) = h.nodes.get_mut(&new_cg) {
        nn.charged_bytes = new_after;
    }
}

fn hier_refresh_peaks(h: &mut Hierarchy, ancs: &Vec<u64>) {
    let mut i: usize = 0;
    while i < ancs.len()
        decreases ancs.len() - i,
    {
        let a = ancs[i];
        let ts = h.tree_stats(a);
        if let Some(n) = h.nodes.get_mut(&a) {
            if (ts.pids as u64) > n.pids_peak {
                n.pids_peak = ts.pids as u64;
            }
            if ts.bytes > n.memory_peak_bytes {
                n.memory_peak_bytes = ts.bytes;
            }
        }
        i += 1;
    }
}

fn notify_events(cgs: &[u64]) {
    let fs_id = CG_FS_ID.load();
    if fs_id == 0 {
        return;
    }
    let mut any = false;
    let mut i: usize = 0;
    while i < cgs.len()
        decreases cgs.len() - i,
    {
        let cg = cgs[i];
        if cg <= CG_MAX_ID {
            any = true;
            crate::anon::inotify_notify_loc((fs_id, enc_file(cg, 5)), "", 0x2);
        }
        i += 1;
    }
    if any {
        crate::anon::global_poll_hub().notify();
    }
}

pub fn cgroup_event_gen(fs_name: &str, ino: u64) -> Option<u64> {
    if !vfs::vops::str_eq(fs_name, "cgroup2") {
        return None;
    }
    let (cg, kind) = match dec_ino(ino) {
        Some(v) => v,
        None => return None,
    };
    if kind != 5 {
        return None;
    }
    let cg_g = CG_STATE.lock_irqsave();
    let Some(ref st) = *cg_g else {
        return None;
    };
    match st.v2.nodes.get(&cg) {
        Some(n) => Some(n.events_gen),
        None => None,
    }
}

pub fn try_fork_admit(parent_pid: u32, target_cg: Option<u64>) -> core::result::Result<(), i32> {
    if target_cg.is_none() && PIDS_LIMIT_COUNT.load_relaxed() == 0 && !V1_PIDS_ACTIVE.load_relaxed() {
        return Ok(());
    }
    let mut notify_cgs: Vec<u64> = Vec::new();
    let res = {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Ok(()) };
        let v2_cg = match target_cg {
            Some(c) => c,
            None => match st.v2.pid_to_cg.get(&parent_pid) {
                Some(&c) => c,
                None => 0,
            },
        };
        if !st.v2.nodes.contains_key(&v2_cg) {
            Err(ENOENT)
        } else {
            let mut hiers_to_check: Vec<(u32, u64)> = Vec::new();
            hiers_to_check.push((0, v2_cg));
            let v1_hids = vfs::vops::btree_keys(&st.v1_hiers);
            let mut vhi: usize = 0;
            while vhi < v1_hids.len()
                invariant 0 <= vhi <= v1_hids@.len(),
                decreases v1_hids@.len() - vhi,
            {
                let hid = v1_hids[vhi];
                if let Some(h) = st.v1_hiers.get(&hid) {
                    if (h.subsys_mask & CTRL_PIDS) != 0 {
                        let vcg = match h.pid_to_cg.get(&parent_pid) {
                            Some(&c) => c,
                            None => 0,
                        };
                        hiers_to_check.push((hid, vcg));
                    }
                }
                vhi += 1;
            }
            let mut out_res: core::result::Result<(), i32> = Ok(());
            let mut hi: usize = 0;
            while hi < hiers_to_check.len()
                decreases hiers_to_check.len() - hi,
            {
                let (hid, start_cg) = hiers_to_check[hi];
                let h = if hid == 0 {
                    &mut st.v2
                } else {
                    match st.v1_hiers.get_mut(&hid) {
                        Some(v) => v,
                        None => {
                            hi += 1;
                            continue;
                        }
                    }
                };
                let mut chain = Vec::new();
                let mut cur_vec = Vec::new();
                let mut max_vec = Vec::new();
                let mut cur_cg = start_cg;
                let mut step: usize = 0;
                while step < CG_MAX_DEPTH
                    invariant
                        0 <= step <= CG_MAX_DEPTH,
                        chain@.len() == cur_vec@.len(),
                        cur_vec@.len() == max_vec@.len(),
                    decreases CG_MAX_DEPTH - step,
                {
                    let Some(n) = h.nodes.get(&cur_cg) else { break };
                    let pcnt = n.subtree_pids;
                    chain.push(cur_cg);
                    cur_vec.push(pcnt);
                    max_vec.push(n.pids_max_val);
                    if cur_cg == 0 || n.parent == cur_cg {
                        break;
                    }
                    cur_cg = n.parent;
                    step += 1;
                }
                if pids_admit(&cur_vec, &max_vec).is_err() {
                    let mut ci: usize = 0;
                    while ci < chain.len()
                        invariant
                            0 <= ci <= chain@.len(),
                            cur_vec@.len() == chain@.len(),
                            max_vec@.len() == chain@.len(),
                        decreases chain@.len() - ci,
                    {
                        let anc = chain[ci];
                        let over = match max_vec[ci] {
                            Some(m) => cur_vec[ci] >= m,
                            None => false,
                        };
                        if over {
                            if let Some(n) = h.nodes.get_mut(&anc) {
                                n.ev_pids_max = n.ev_pids_max.saturating_add(1);
                            }
                            if hid == 0 {
                                notify_cgs.push(anc);
                            }
                            break;
                        }
                        ci += 1;
                    }
                    out_res = Err(EAGAIN);
                    break;
                }
                hi += 1;
            }
            out_res
        }
    };
    if !notify_cgs.is_empty() {
        notify_events(notify_cgs.as_slice());
    }
    res
}

pub fn on_fork(parent_pid: u32, child_pid: u32) {
    let mut notify_cgs: Vec<u64> = Vec::new();
    let (child_frozen, dst_cg) = {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return };
        let cg = match st.v2.pid_to_cg.get(&parent_pid) {
            Some(&c) => c,
            None => 0,
        };
        let dst = if st.v2.nodes.contains_key(&cg) { cg } else { 0 };
        match st.v2.track_pid_insert(child_pid, dst) {
            Some(old_cg) => {
                if old_cg != dst {
                    st.v2.add_subtree_pids(old_cg, -1, &mut notify_cgs, true);
                    st.v2.add_subtree_pids(dst, 1, &mut notify_cgs, true);
                }
            }
            None => {
                st.v2.add_subtree_pids(dst, 1, &mut notify_cgs, true);
            }
        }
        let hids = vfs::vops::btree_keys(&st.v1_hiers);
        let mut hi: usize = 0;
        let mut dummy_v1: Vec<u64> = Vec::new();
        while hi < hids.len()
            decreases hids.len() - hi,
        {
            if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
                let vcg = match h.pid_to_cg.get(&parent_pid) {
                    Some(&c) => c,
                    None => 0,
                };
                let vdst = if h.nodes.contains_key(&vcg) { vcg } else { 0 };
                match h.track_pid_insert(child_pid, vdst) {
                    Some(vold) => {
                        if vold != vdst {
                            h.add_subtree_pids(vold, -1, &mut dummy_v1, false);
                            h.add_subtree_pids(vdst, 1, &mut dummy_v1, false);
                        }
                    }
                    None => {
                        h.add_subtree_pids(vdst, 1, &mut dummy_v1, false);
                    }
                }
            }
            hi += 1;
        }
        let frz = FROZEN_COUNT.load_relaxed() > 0 && state_is_pid_frozen(st, child_pid);
        (frz, dst)
    };
    if child_frozen || dst_cg != 0 {
        if let Some(p) = crate::process::find_process(child_pid) {
            if child_frozen {
                p.cg_frozen.store(true);
            }
            if dst_cg != 0 {
                p.cg_v2_raw.store_relaxed(dst_cg);
            }
        }
    }
    pid_cg_cache_set(child_pid, dst_cg);
    if !notify_cgs.is_empty() {
        notify_events(notify_cgs.as_slice());
    }
}

pub fn on_exit(pid: u32) {
    if !IO_MULTI_CG.load_relaxed()
        && !PROC_ANON_ACTIVE.load_relaxed()
        && !V1_HIERS_ACTIVE.load_relaxed()
        && MEMCG_STOCK_NONEMPTY.load_relaxed() == 0
    {
        return;
    }
    pid_cg_cache_clear(pid);
    drain_all_memcg_stocks();
    let mut cgs: Vec<u64> = Vec::new();
    {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return };
        let anon = match st.proc_anon.remove(&pid) {
            Some(v) => v,
            None => 0,
        };
        if let Some(cg) = st.v2.track_pid_remove(pid) {
            if let Some(n) = st.v2.nodes.get_mut(&cg) {
                let (_, _, new_cg) = uncharge_anon_step(anon, n.charged_bytes, anon);
                n.charged_bytes = new_cg;
            }
            st.v2.add_subtree_pids(cg, -1, &mut cgs, true);
        } else if anon > 0 {
            if let Some(n) = st.v2.nodes.get_mut(&0) {
                let (_, _, new_cg) = uncharge_anon_step(anon, n.charged_bytes, anon);
                n.charged_bytes = new_cg;
            }
        }
        st.v2.tid_to_cg.remove(&pid);
        if !st.v1_hiers.is_empty() {
            let hids = vfs::vops::btree_keys(&st.v1_hiers);
            let mut hi: usize = 0;
            let mut dummy_v1: Vec<u64> = Vec::new();
            while hi < hids.len()
                decreases hids.len() - hi,
            {
                if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
                    if let Some(vcg) = h.track_pid_remove(pid) {
                        if let Some(n) = h.nodes.get_mut(&vcg) {
                            let (_, _, new_cg) = uncharge_anon_step(anon, n.charged_bytes, anon);
                            n.charged_bytes = new_cg;
                        }
                        h.add_subtree_pids(vcg, -1, &mut dummy_v1, false);
                    }
                    h.tid_to_cg.remove(&pid);
                }
                hi += 1;
            }
        }
    }
    if !cgs.is_empty() {
        notify_events(cgs.as_slice());
    }
}

pub fn on_thread_exit(tid: u32) {
    let mut cg_g = CG_STATE.lock_irqsave();
    let Some(ref mut st) = *cg_g else { return };
    st.v2.tid_to_cg.remove(&tid);
    if !st.v1_hiers.is_empty() {
        let hids = vfs::vops::btree_keys(&st.v1_hiers);
        let mut hi: usize = 0;
        while hi < hids.len()
            decreases hids.len() - hi,
        {
            if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
                h.tid_to_cg.remove(&tid);
            }
            hi += 1;
        }
    }
}

pub fn move_pid(pid: u32, cg: u64) {
    let _ = MEMCG_STOCK_GEN.fetch_add(1);
    drain_all_memcg_stocks();
    let mut peak_ancs: Vec<u64> = Vec::new();
    let mut notify_cgs: Vec<u64> = Vec::new();
    let mut freeze_upd: Option<(u32, bool)> = None;
    {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return };
        if st.v2.nodes.contains_key(&cg) {
            let anon = match st.proc_anon.get(&pid) {
                Some(&v) => v,
                None => 0,
            };
            if let Some(old) = st.v2.track_pid_insert(pid, cg) {
                if old != cg {
                    hier_move_pid_charge(&mut st.v2, old, cg, anon);
                    st.v2.collect_ancestors(old, &mut peak_ancs);
                    st.v2.add_subtree_pids(old, -1, &mut notify_cgs, true);
                    st.v2.add_subtree_pids(cg, 1, &mut notify_cgs, true);
                }
            } else {
                if anon > 0 {
                    hier_move_pid_charge(&mut st.v2, 0, cg, anon);
                }
                st.v2.add_subtree_pids(cg, 1, &mut notify_cgs, true);
            }
            st.v2.collect_ancestors(cg, &mut peak_ancs);
            hier_refresh_peaks(&mut st.v2, &peak_ancs);
            freeze_upd = Some((pid, state_is_pid_frozen(st, pid)));
        }
    }
    if let Some(p) = crate::process::find_process(pid) {
        p.cg_v2_raw.store_relaxed(cg);
    }
    pid_cg_cache_set(pid, cg);
    if let Some((fpid, frz)) = freeze_upd {
        let mut upd: Vec<(u32, bool)> = Vec::new();
        upd.push((fpid, frz));
        apply_freeze_updates(upd.as_slice());
    }
    if !notify_cgs.is_empty() {
        notify_events(notify_cgs.as_slice());
    }
}

fn charge_in_state(st: &mut State, pid: u32, bytes: u64, check: bool) -> core::result::Result<(u64, u64), u64> {
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    if check {
        if let Some(limit) = st.v2.check_limit(cg, bytes) {
            return Err(limit);
        }
    }
    let cur_proc = match st.proc_anon.get(&pid) {
        Some(&v) => v,
        None => 0,
    };
    let cur_cg = match st.v2.nodes.get(&cg) {
        Some(n) => n.charged_bytes,
        None => 0,
    };
    let mut max_high_over: u64 = 0;
    let mut max_high_lim: u64 = 0;
    match charge_anon_step(cur_proc, cur_cg, bytes) {
        Ok((new_proc, new_cg)) => {
            st.proc_anon.insert(pid, new_proc);
            PROC_ANON_ACTIVE.store(true);
            if let Some(n) = st.v2.nodes.get_mut(&cg) {
                n.charged_bytes = new_cg;
                if new_cg > n.memory_peak_bytes {
                    n.memory_peak_bytes = new_cg;
                }
            }
            let mut stack_ancs = [0u64; 32];
            let mut depth: usize = 0;
            let mut cur_a = cg;
            let mut walked_all = true;
            while depth < 32
                invariant 0 <= depth <= 32,
                decreases 32 - depth,
            {
                let Some(n) = st.v2.nodes.get(&cur_a) else { break };
                stack_ancs[depth] = cur_a;
                depth += 1;
                if cur_a == 0 {
                    break;
                }
                cur_a = n.parent;
                if depth == 32 && st.v2.nodes.contains_key(&cur_a) {
                    walked_all = false;
                }
            }
            if walked_all {
                let mut ai: usize = 0;
                while ai < depth
                    invariant 0 <= ai <= depth <= 32,
                    decreases depth - ai,
                {
                    let a = stack_ancs[ai];
                    let cur_tot = st.v2.tree_stats(a).bytes;
                    if let Some(n) = st.v2.nodes.get_mut(&a) {
                        if cur_tot > n.memory_peak_bytes {
                            n.memory_peak_bytes = cur_tot;
                        }
                        let ev = check_memory_thresholds(
                            cur_tot,
                            n.memory_low_bytes,
                            n.memory_high_bytes,
                            n.memory_max_bytes,
                        );
                        if (ev & MEM_EV_HIGH) != 0 {
                            n.ev_high = n.ev_high.saturating_add(1);
                            if let Some(hb) = n.memory_high_bytes {
                                let ov = cur_tot.saturating_sub(hb);
                                if ov > max_high_over {
                                    max_high_over = ov;
                                    max_high_lim = hb;
                                }
                            }
                        }
                        if (ev & MEM_EV_LOW) != 0 {
                            n.ev_low = n.ev_low.saturating_add(1);
                        }
                    }
                    ai += 1;
                }
            } else {
                let mut ancs = Vec::new();
                st.v2.collect_ancestors(cg, &mut ancs);
                let mut ai: usize = 0;
                while ai < ancs.len()
                    decreases ancs.len() - ai,
                {
                    let a = ancs[ai];
                    let cur_tot = st.v2.tree_stats(a).bytes;
                    if let Some(n) = st.v2.nodes.get_mut(&a) {
                        if cur_tot > n.memory_peak_bytes {
                            n.memory_peak_bytes = cur_tot;
                        }
                        let ev = check_memory_thresholds(
                            cur_tot,
                            n.memory_low_bytes,
                            n.memory_high_bytes,
                            n.memory_max_bytes,
                        );
                        if (ev & MEM_EV_HIGH) != 0 {
                            n.ev_high = n.ev_high.saturating_add(1);
                            if let Some(hb) = n.memory_high_bytes {
                                let ov = cur_tot.saturating_sub(hb);
                                if ov > max_high_over {
                                    max_high_over = ov;
                                    max_high_lim = hb;
                                }
                            }
                        }
                        if (ev & MEM_EV_LOW) != 0 {
                            n.ev_low = n.ev_low.saturating_add(1);
                        }
                    }
                    ai += 1;
                }
            }
            if !st.v1_hiers.is_empty() {
                let hids = vfs::vops::btree_keys(&st.v1_hiers);
                let mut hi: usize = 0;
                while hi < hids.len()
                    decreases hids.len() - hi,
                {
                    if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
                        if (h.subsys_mask & CTRL_MEMORY) != 0 {
                            let vcg = match h.pid_to_cg.get(&pid) {
                                Some(&c) => c,
                                None => 0,
                            };
                            if let Some(n) = h.nodes.get_mut(&vcg) {
                                n.charged_bytes = n.charged_bytes.saturating_add(bytes);
                                if n.charged_bytes > n.memory_peak_bytes {
                                    n.memory_peak_bytes = n.charged_bytes;
                                }
                            }
                        }
                    }
                    hi += 1;
                }
            }
            Ok((max_high_over, max_high_lim))
        }
        Err(_) => Err(0u64),
    }
}

pub fn charge_anon(pid: u32, bytes: u64) -> core::result::Result<(), i32> {
    let v1_active = V1_MEM_ACTIVE.load_relaxed();
    let check = MEM_LIMIT_COUNT.load_relaxed() > 0;
    if !v1_active && !IO_MULTI_CG.load_relaxed() && !check && !MEM_SLOW_PATH.load_relaxed() {
        let prev = ROOT_CG_STATS.this().anon_add.fetch_add_relaxed(bytes);
        let cur_cpu = prev.saturating_add(bytes);
        if ((prev ^ cur_cpu) & !0xf_ffffu64) != 0 {
            let tot = root_anon_total();
            let pk = ROOT_ANON_PEAK.load_relaxed();
            if tot > pk {
                let _ = ROOT_ANON_PEAK.compare_exchange(pk, tot);
            }
        }
        return Ok(());
    }
    let cur_gen = MEMCG_STOCK_GEN.load_relaxed();
    let can_stock_4k = !v1_active
        && bytes > 0
        && (bytes & 4095u64) == 0
        && pid > 0
        && pid < 0x40_0000u32;
    let want_pages = bytes >> 12u64;
    let want_tag = pack_memcg_tag(pid, cur_gen);
    if check && can_stock_4k && want_pages <= 512u64 {
        let s = MEMCG_STOCK.this();
        let cur = s.packed.load_relaxed();
        if (cur & !0xf_ffffu64) == want_tag && (cur & 0xf_ffffu64) >= want_pages {
            let next = if (cur & 0xf_ffffu64) == want_pages { 0u64 } else { cur.saturating_sub(want_pages) };
            if s.packed.compare_exchange(cur, next).is_ok() {
                return Ok(());
            }
        }
    }
    if !v1_active {
        let cg = if !IO_MULTI_CG.load_relaxed() {
            0
        } else if crate::sched::STARTED.load_relaxed() && crate::sched::current_pid_fast() == pid {
            crate::sched::current_cg_v2_raw()
        } else {
            match pid_cg_cache_get(pid) {
                Some(c) => c,
                None => {
                    let mut cg_g = CG_STATE.lock_irqsave();
                    ensure_state(&mut *cg_g);
                    match *cg_g {
                        Some(ref st) => {
                            let c = match st.v2.pid_to_cg.get(&pid) {
                                Some(&x) => x,
                                None => 0,
                            };
                            pid_cg_cache_set(pid, c);
                            c
                        }
                        None => 0,
                    }
                }
            }
        };
        if !cg_has_mem_limit(cg) {
            if cg == 0 {
                let prev = ROOT_CG_STATS.this().anon_add.fetch_add(bytes);
                let cur_cpu = prev.saturating_add(bytes);
                if ((prev ^ cur_cpu) & !0x1_ffffu64) != 0 {
                    let tot = root_anon_total();
                    let pk = ROOT_ANON_PEAK.load_relaxed();
                    if tot > pk {
                        let _ = ROOT_ANON_PEAK.compare_exchange(pk, tot);
                    }
                }
                return Ok(());
            }
            if (cg as usize) < CG_FAST_N {
                let _ = CG_FAST_STATS[cg as usize].anon_add.fetch_add(bytes);
                return Ok(());
            }
            MEM_SLOW_PATH.store(true);
        }
    }
    let use_stock = false;
    let first_res = {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Ok(()) };
        if can_stock_4k {
            let prev = MEMCG_STOCK.this().packed.swap(0);
            let prev_pages = prev & 0xf_ffffu64;
            if prev_pages > 0 {
                let prev_pid_u = (prev >> 42u64) & 0x3f_ffffu64;
                #[verifier::truncate]
                let prev_pid = prev_pid_u as u32;
                uncharge_in_state_v2(st, prev_pid, prev_pages << 12u64);
            }
        }
        charge_in_state(st, pid, bytes, check)
    };
    let oom = match first_res {
        Ok((over, lim)) => {
            let _ = (use_stock, cur_gen, want_tag, want_pages);
            Ok((over, lim))
        }
        Err(lim) => {
            if MEMCG_STOCK_NONEMPTY.load_relaxed() > 0 {
                drain_all_memcg_stocks();
                let mut cg_g = CG_STATE.lock_irqsave();
                ensure_state(&mut *cg_g);
                match *cg_g {
                    Some(ref mut st) => charge_in_state(st, pid, bytes, check),
                    None => Ok((0u64, 0u64)),
                }
            } else {
                Err(lim)
            }
        }
    };
    match oom {
        Ok((over, lim)) => {
            if over > 0 {
                if let Some(p) = crate::process::current_process() {
                    if p.pid == pid {
                        p.cg_mem_high_over.store_relaxed(over);
                        p.cg_mem_high_limit.store_relaxed(lim);
                    }
                }
            }
            Ok(())
        }
        Err(limit) => {
            if limit != 0 {
                if let Some(p) = crate::process::current_process() {
                    log_oom_kill(&p, limit);
                    crate::signal::send_process(&p, crate::signal::SIGKILL);
                }
            }
            Err(ENOMEM)
        }
    }
}

pub fn uncharge_anon(pid: u32, bytes: u64) {
    if bytes == 0 {
        return;
    }
    let can_stock_4k = !V1_MEM_ACTIVE.load_relaxed()
        && (bytes & 4095u64) == 0
        && bytes <= MEMCG_STOCK_BATCH
        && pid > 0
        && pid < 0x40_0000u32;
    let cur_gen = MEMCG_STOCK_GEN.load_relaxed();
    let want_tag = pack_memcg_tag(pid, cur_gen);
    let add_pages = bytes >> 12u64;
    if can_stock_4k && MEM_LIMIT_COUNT.load_relaxed() > 0 {
        let s = MEMCG_STOCK.this();
        let cur = s.packed.load_relaxed();
        let cur_pages = cur & 0xf_ffffu64;
        if (cur & !0xf_ffffu64) == want_tag && cur_pages.saturating_add(add_pages) <= 512u64 {
            if s.packed.compare_exchange(cur, cur.saturating_add(add_pages)).is_ok() {
                if MEMCG_STOCK_NONEMPTY.load_relaxed() == 0 {
                    MEMCG_STOCK_NONEMPTY.store(1);
                }
                return;
            }
        }
    }
    if !V1_MEM_ACTIVE.load_relaxed() {
        if !IO_MULTI_CG.load_relaxed() && MEM_LIMIT_COUNT.load_relaxed() == 0 && !MEM_SLOW_PATH.load_relaxed() {
            let _ = ROOT_CG_STATS.this().anon_sub.fetch_add_relaxed(bytes);
            return;
        }
        let cg = if !IO_MULTI_CG.load_relaxed() {
            0
        } else if crate::sched::STARTED.load_relaxed() && crate::sched::current_pid_fast() == pid {
            crate::sched::current_cg_v2_raw()
        } else {
            match pid_cg_cache_get(pid) {
                Some(c) => c,
                None => {
                    let mut cg_g = CG_STATE.lock_irqsave();
                    ensure_state(&mut *cg_g);
                    match *cg_g {
                        Some(ref st) => {
                            let c = match st.v2.pid_to_cg.get(&pid) {
                                Some(&x) => x,
                                None => 0,
                            };
                            pid_cg_cache_set(pid, c);
                            c
                        }
                        None => 0,
                    }
                }
            }
        };
        if !cg_has_mem_limit(cg) {
            if cg == 0 {
                let _ = ROOT_CG_STATS.this().anon_sub.fetch_add_relaxed(bytes);
                return;
            }
            if (cg as usize) < CG_FAST_N {
                let _ = CG_FAST_STATS[cg as usize].anon_sub.fetch_add(bytes);
                return;
            }
        }
    }
    if can_stock_4k {
        let s = MEMCG_STOCK.this();
        let cur = s.packed.load_relaxed();
        let cur_pages = cur & 0xf_ffffu64;
        if cur == 0 {
            if s.packed.compare_exchange(0, want_tag | add_pages).is_ok() {
                if MEMCG_STOCK_NONEMPTY.load_relaxed() == 0 {
                    MEMCG_STOCK_NONEMPTY.store(1);
                }
                return;
            }
        } else if (cur & !0xf_ffffu64) == want_tag && cur_pages.saturating_add(add_pages) <= 512u64 {
            if s.packed.compare_exchange(cur, cur.saturating_add(add_pages)).is_ok() {
                if MEMCG_STOCK_NONEMPTY.load_relaxed() == 0 {
                    MEMCG_STOCK_NONEMPTY.store(1);
                }
                return;
            }
        }
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return };
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    let cur_proc = match st.proc_anon.get(&pid) {
        Some(&v) => v,
        None => {
            if cg > 0 && (cg as usize) < CG_FAST_N {
                let _ = CG_FAST_STATS[cg as usize].anon_sub.fetch_add(bytes);
            } else {
                let _ = ROOT_CG_STATS.this().anon_sub.fetch_add(bytes);
            }
            return;
        }
    };
    let (slow_sub, fast_sub) = if cur_proc >= bytes { (bytes, 0u64) } else { (cur_proc, bytes - cur_proc) };
    if fast_sub > 0 {
        if cg > 0 && (cg as usize) < CG_FAST_N {
            let _ = CG_FAST_STATS[cg as usize].anon_sub.fetch_add(fast_sub);
        } else {
            let _ = ROOT_CG_STATS.this().anon_sub.fetch_add(fast_sub);
        }
    }
    if slow_sub == 0 {
        return;
    }
    let cur_cg = match st.v2.nodes.get(&cg) {
        Some(n) => n.charged_bytes,
        None => 0,
    };
    let (_sub, new_proc, new_cg) = uncharge_anon_step(cur_proc, cur_cg, slow_sub);
    st.proc_anon.insert(pid, new_proc);
    PROC_ANON_ACTIVE.store(true);
    if let Some(n) = st.v2.nodes.get_mut(&cg) {
        n.charged_bytes = new_cg;
    }
    if !st.v1_hiers.is_empty() {
        let hids = vfs::vops::btree_keys(&st.v1_hiers);
        let mut hi: usize = 0;
        while hi < hids.len()
            decreases hids.len() - hi,
        {
            if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
                if (h.subsys_mask & CTRL_MEMORY) != 0 {
                    let vcg = match h.pid_to_cg.get(&pid) {
                        Some(&c) => c,
                        None => 0,
                    };
                    if let Some(n) = h.nodes.get_mut(&vcg) {
                        n.charged_bytes = n.charged_bytes.saturating_sub(slow_sub);
                    }
                }
            }
            hi += 1;
        }
    }
}

pub fn charge_tmpfs(fs_id: usize, ino: u64, new_size: u64) -> core::result::Result<(), i32> {
    let check = MEM_LIMIT_COUNT.load_relaxed() > 0;
    if !check && !IO_MULTI_CG.load_relaxed() && !MEM_SLOW_PATH.load_relaxed() {
        return Ok(());
    }
    let (pid, fast_cg) = if crate::sched::STARTED.load_relaxed() {
        (crate::sched::current_pid_fast(), Some(crate::sched::current_cg_v2_raw()))
    } else {
        let p = match crate::process::current_process() {
            Some(p) => p.pid,
            None => 0,
        };
        (p, None)
    };
    let mut oom = {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Ok(()) };
        let cg = match fast_cg {
            Some(c) => c,
            None => match st.v2.pid_to_cg.get(&pid) {
                Some(&c) => c,
                None => 0,
            },
        };
        let key = (fs_id, ino);
        let old = match st.tmpfs_files.get(&key) {
            Some(&x) => Some(x),
            None => None,
        };
        let old_size = match old {
            Some(x) => x.1,
            None => 0,
        };
        let delta = tmpfs_delta_up(old_size, new_size);
        if delta == 0 {
            Ok(())
        } else if check {
            if let Some(limit) = st.v2.check_limit(cg, delta) {
                Err(limit)
            } else {
                let owner_cg = match old {
                    Some(x) => if st.v2.nodes.contains_key(&x.0) { x.0 } else { cg },
                    None => cg,
                };
                st.tmpfs_files.insert(key, (owner_cg, new_size));
                TMPFS_CHARGED_ANY.store(true);
                if let Some(n) = st.v2.nodes.get_mut(&owner_cg) {
                    n.charged_bytes = n.charged_bytes.saturating_add(delta);
                    if n.charged_bytes > n.memory_peak_bytes {
                        n.memory_peak_bytes = n.charged_bytes;
                    }
                }
                Ok(())
            }
        } else {
            let owner_cg = match old {
                Some(x) => if st.v2.nodes.contains_key(&x.0) { x.0 } else { cg },
                None => cg,
            };
            st.tmpfs_files.insert(key, (owner_cg, new_size));
            TMPFS_CHARGED_ANY.store(true);
            if let Some(n) = st.v2.nodes.get_mut(&owner_cg) {
                n.charged_bytes = n.charged_bytes.saturating_add(delta);
                if n.charged_bytes > n.memory_peak_bytes {
                    n.memory_peak_bytes = n.charged_bytes;
                }
            }
            Ok(())
        }
    };
    if oom.is_err() && MEMCG_STOCK_NONEMPTY.load_relaxed() > 0 {
        drain_all_memcg_stocks();
        oom = {
            let mut cg_g = CG_STATE.lock_irqsave();
            ensure_state(&mut *cg_g);
            let Some(ref mut st) = *cg_g else { return Ok(()) };
            let cg = match st.v2.pid_to_cg.get(&pid) {
                Some(&c) => c,
                None => 0,
            };
            let key = (fs_id, ino);
            let old = match st.tmpfs_files.get(&key) {
                Some(&x) => Some(x),
                None => None,
            };
            let old_size = match old {
                Some(x) => x.1,
                None => 0,
            };
            let delta = tmpfs_delta_up(old_size, new_size);
            if delta == 0 {
                Ok(())
            } else if let Some(limit) = st.v2.check_limit(cg, delta) {
                Err(limit)
            } else {
                let owner_cg = match old {
                    Some(x) => if st.v2.nodes.contains_key(&x.0) { x.0 } else { cg },
                    None => cg,
                };
                st.tmpfs_files.insert(key, (owner_cg, new_size));
                TMPFS_CHARGED_ANY.store(true);
                if let Some(n) = st.v2.nodes.get_mut(&owner_cg) {
                    n.charged_bytes = n.charged_bytes.saturating_add(delta);
                    if n.charged_bytes > n.memory_peak_bytes {
                        n.memory_peak_bytes = n.charged_bytes;
                    }
                }
                Ok(())
            }
        };
    }
    if let Err(limit) = oom {
        if let Some(p) = crate::process::current_process() {
            log_oom_kill(&p, limit);
            crate::signal::send_process(&p, crate::signal::SIGKILL);
        }
        return Err(ENOMEM);
    }
    Ok(())
}

pub fn uncharge_tmpfs(fs_id: usize, ino: u64, new_size: u64) {
    if !TMPFS_CHARGED_ANY.load_relaxed() {
        return;
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return };
    let key = (fs_id, ino);
    if new_size == 0 {
        if let Some((cg, bytes)) = st.tmpfs_files.remove(&key) {
            if let Some(n) = st.v2.nodes.get_mut(&cg) {
                n.charged_bytes = n.charged_bytes.saturating_sub(bytes);
            }
        }
    } else if let Some((cg, bytes)) = st.tmpfs_files.get_mut(&key) {
        let cur_cg = *cg;
        let cur_b = *bytes;
        let delta = tmpfs_delta_down(cur_b, new_size);
        if delta > 0 {
            *bytes = new_size;
            if let Some(n) = st.v2.nodes.get_mut(&cur_cg) {
                n.charged_bytes = n.charged_bytes.saturating_sub(delta);
            }
        }
    }
}

/// Accounts CPU execution time in `delta_ns` and returns `Some(throttle_until_ns)` if `cpu.max` quota is exceeded.
pub fn account_cpu_ns(pid: u32, delta_ns: u64) -> Option<u64> {
    if delta_ns == 0 {
        return None;
    }
    let uj = crate::obs::opp_power_mw(crate::percpu::this_cpu()).saturating_mul(delta_ns) / 1_000_000;
    if !V1_CPU_ACTIVE.load_relaxed() {
        let fast_cg = if !IO_MULTI_CG.load_relaxed() {
            Some(0u64)
        } else if crate::sched::STARTED.load_relaxed() && crate::sched::current_pid_fast() == pid {
            Some(crate::sched::current_cg_v2_raw())
        } else {
            pid_cg_cache_get(pid)
        };
        if let Some(cg) = fast_cg {
            if !cg_has_cpu_quota(cg) {
                if cg == 0 {
                    let s = ROOT_CG_STATS.this();
                    let _ = s.cpu_ns.fetch_add_relaxed(delta_ns);
                    let _ = s.energy_uj.fetch_add_relaxed(uj);
                    return None;
                }
                if (cg as usize) < CG_FAST_N {
                    let fs = &CG_FAST_STATS[cg as usize];
                    let _ = fs.cpu_ns.fetch_add(delta_ns);
                    let _ = fs.energy_uj.fetch_add(uj);
                    return None;
                }
            }
        }
    }
    let now = crate::time::now_ns();
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return None };
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    pid_cg_cache_set(pid, cg);
    if !V1_CPU_ACTIVE.load_relaxed() && !cg_has_cpu_quota(cg) {
        if cg == 0 {
            let s = ROOT_CG_STATS.this();
            let _ = s.cpu_ns.fetch_add(delta_ns);
            let _ = s.energy_uj.fetch_add(uj);
            return None;
        }
        if (cg as usize) < CG_FAST_N {
            let fs = &CG_FAST_STATS[cg as usize];
            let _ = fs.cpu_ns.fetch_add(delta_ns);
            let _ = fs.energy_uj.fetch_add(uj);
            return None;
        }
    }
    if let Some(n) = st.v2.nodes.get_mut(&cg) {
        n.cpu_usage_ns = n.cpu_usage_ns.saturating_add(delta_ns);
        n.cpu_energy_uj = n.cpu_energy_uj.saturating_add(uj);
    }
    let mut ancs = Vec::new();
    st.v2.collect_ancestors(cg, &mut ancs);
    let mut max_until: u64 = 0;
    let mut ai: usize = 0;
    while ai < ancs.len()
        decreases ancs.len() - ai,
    {
        let a = ancs[ai];
        if let Some(n) = st.v2.nodes.get_mut(&a) {
            if let Some(q_us) = n.cpu_max_quota_us {
                let raw_p = n.cpu_max_period_us.saturating_mul(1000);
                let period_ns = if raw_p < 1_000_000 { 1_000_000 } else { raw_p };
                if n.cpu_period_start_ns == 0 || now >= n.cpu_period_start_ns.saturating_add(period_ns) {
                    n.cpu_period_start_ns = now;
                    n.cpu_period_usage_ns = 0;
                    n.cpu_throttled_in_period = false;
                    n.cpu_nr_periods = n.cpu_nr_periods.saturating_add(1);
                }
                n.cpu_period_usage_ns = n.cpu_period_usage_ns.saturating_add(delta_ns);
                if cpu_quota_throttle(n.cpu_period_usage_ns, Some(q_us), n.cpu_max_period_us) {
                    if !n.cpu_throttled_in_period {
                        n.cpu_throttled_in_period = true;
                        n.cpu_nr_throttled = n.cpu_nr_throttled.saturating_add(1);
                    }
                    let until = n.cpu_period_start_ns.saturating_add(period_ns);
                    let rem = until.saturating_sub(now);
                    n.cpu_throttled_ns = n.cpu_throttled_ns.saturating_add(if rem > 0 { rem } else { delta_ns });
                    if until > max_until {
                        max_until = until;
                    }
                }
            }
        }
        ai += 1;
    }
    let hids = vfs::vops::btree_keys(&st.v1_hiers);
    let mut hi: usize = 0;
    while hi < hids.len()
        decreases hids.len() - hi,
    {
        if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
            if (h.subsys_mask & (CTRL_CPU | CTRL_CPUACCT)) != 0 {
                let vcg = match h.pid_to_cg.get(&pid) {
                    Some(&c) => c,
                    None => 0,
                };
                if let Some(n) = h.nodes.get_mut(&vcg) {
                    n.cpu_usage_ns = n.cpu_usage_ns.saturating_add(delta_ns);
                }
            }
        }
        hi += 1;
    }
    if max_until > 0 { Some(max_until) } else { None }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn cpu_or_mem_throttle_pending() -> bool {
    let Some(p) = crate::sched::current_process_fast() else { return false; };
    p.cg_cpu_throttle_until.load_relaxed() != 0 || p.cg_mem_high_over.load_relaxed() != 0
}

pub fn maybe_throttle_current_cpu() {
    let Some(p) = crate::process::current_process() else { return; };
    let until = p.cg_cpu_throttle_until.load_relaxed();
    if until == 0 {
        return;
    }
    if crate::signal::fatal_pending_for_current() || crate::time::now_ns() >= until {
        p.cg_cpu_throttle_until.store_relaxed(0);
        return;
    }
    if crate::sched::locks_held() == 0 && crate::sched::preempt_count() == 0 {
        let mut iter: usize = 0;
        while iter < 1024
            invariant 0usize <= iter <= 1024usize,
            decreases 1024usize - iter,
        {
            let now = crate::time::now_ns();
            if now >= until || crate::signal::fatal_pending_for_current() {
                break;
            }
            let _ = CPU_THROTTLE_WQ.wait_until_deadline(
                || crate::time::now_ns() >= until || crate::signal::fatal_pending_for_current(),
                Some(until),
                true,
            );
            iter += 1;
        }
        p.cg_cpu_throttle_until.store_relaxed(0);
    }
}

pub fn sleep_mem_high(delay_ns: u64) {
    if delay_ns == 0 || crate::sched::locks_held() != 0 || crate::sched::preempt_count() != 0 {
        return;
    }
    let deadline = crate::time::now_ns().saturating_add(delay_ns);
    let _ = MEM_HIGH_WQ.wait_until_deadline(
        || crate::time::now_ns() >= deadline || crate::signal::fatal_pending_for_current(),
        Some(deadline),
        true,
    );
}

pub fn throttle_io(major: u32, minor: u32, is_write: bool, bytes: u64) -> core::result::Result<(), i32> {
    if !IO_MAX_ACTIVE.load_relaxed() || bytes == 0 {
        return Ok(());
    }
    let pid = match crate::process::current_process() {
        Some(p) => p.pid,
        None => return Ok(()),
    };
    let now = crate::time::now_ns();
    let max_wait = {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Ok(()) };
        let mut wait_ns: u64 = 0;
        let cg = match st.v2.pid_to_cg.get(&pid) {
            Some(&c) => c,
            None => 0,
        };
        let mut ancs = Vec::new();
        st.v2.collect_ancestors(cg, &mut ancs);
        let mut ai: usize = 0;
        while ai < ancs.len()
            invariant 0usize <= ai <= ancs@.len(),
            decreases ancs@.len() - ai,
        {
            let a = ancs[ai];
            let rule_opt = match st.v2.nodes.get(&a) {
                Some(n) => match n.io_max_rules.get(&(major, minor)) {
                    Some(&r) => Some(r),
                    None => None,
                },
                None => None,
            };
            if let Some((rb, wb, ri, wi)) = rule_opt {
                let (bps_lim, iops_lim) = if is_write { (wb, wi) } else { (rb, ri) };
                if bps_lim.is_some() || iops_lim.is_some() {
                    let bkey = (a, major, minor, is_write);
                    let (tb, ti, last_ns) = match st.io_throttle_buckets.get(&bkey) {
                        Some(&s) => s,
                        None => (
                            match bps_lim { Some(l) => l, None => 0 },
                            match iops_lim { Some(l) => l, None => 0 },
                            now,
                        ),
                    };
                    let (nb, ni, nlast, w) = io_throttle_step(tb, ti, last_ns, now, bps_lim, iops_lim, bytes);
                    st.io_throttle_buckets.insert(bkey, (nb, ni, nlast));
                    if w > wait_ns {
                        wait_ns = w;
                    }
                }
            }
            ai += 1;
        }
        wait_ns
    };
    if max_wait > 0 && crate::sched::locks_held() == 0 && crate::sched::preempt_count() == 0 {
        let deadline = crate::time::now_ns().saturating_add(max_wait);
        let _ = IO_THROTTLE_WQ.wait_until_deadline(
            || crate::time::now_ns() >= deadline || crate::signal::fatal_pending_for_current(),
            Some(deadline),
            true,
        );
        if crate::signal::fatal_pending_for_current() {
            return Err(EINTR);
        }
    }
    Ok(())
}

pub fn account_zram_refault(pid: u32, ns: u64) {
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return };
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    if let Some(n) = st.v2.nodes.get_mut(&cg) {
        n.zram_refaults = n.zram_refaults.saturating_add(1);
        n.zram_refault_ns = n.zram_refault_ns.saturating_add(ns);
    }
}

pub fn account_wakeup_pid(pid: u32) {
    if pid == 0 {
        return;
    }
    if !IO_MULTI_CG.load_relaxed() {
        let _ = CG_FAST_STATS[0].wakeups.fetch_add(1);
        return;
    }
    if let Some(cg) = pid_cg_cache_get(pid) {
        if (cg as usize) < CG_FAST_N {
            let _ = CG_FAST_STATS[cg as usize].wakeups.fetch_add(1);
            return;
        }
    }
    let Some(mut cg_g) = CG_STATE.try_lock_irqsave() else { return };
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return };
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    pid_cg_cache_set(pid, cg);
    if (cg as usize) < CG_FAST_N {
        let _ = CG_FAST_STATS[cg as usize].wakeups.fetch_add(1);
    } else if let Some(n) = st.v2.nodes.get_mut(&cg) {
        n.wakeup_count = n.wakeup_count.saturating_add(1);
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn account_io_char_current(is_write: bool, bytes: u64) {
    if crate::sched::STARTED.load_relaxed() {
        crate::sched::current_account_io_fast(is_write, bytes);
    }
    if V1_IO_ACTIVE.load_relaxed() {
        account_io_current(is_write, bytes);
    }
}

pub fn account_io_current(is_write: bool, bytes: u64) {
    if crate::sched::STARTED.load_relaxed() {
        crate::sched::current_account_io_fast(is_write, bytes);
    }
    if !V1_IO_ACTIVE.load_relaxed() {
        let cg = if !IO_MULTI_CG.load_relaxed() {
            0
        } else if crate::sched::STARTED.load_relaxed() {
            crate::sched::current_cg_v2_raw()
        } else {
            0
        };
        if cg == 0 {
            let s = ROOT_CG_STATS.this();
            if is_write {
                s.io_wbytes.store_relaxed(s.io_wbytes.load_relaxed().wrapping_add(bytes));
                s.io_wios.store_relaxed(s.io_wios.load_relaxed().wrapping_add(1));
            } else {
                s.io_rbytes.store_relaxed(s.io_rbytes.load_relaxed().wrapping_add(bytes));
                s.io_rios.store_relaxed(s.io_rios.load_relaxed().wrapping_add(1));
            }
            return;
        }
        if (cg as usize) < CG_FAST_N {
            let fs = &CG_FAST_STATS[cg as usize];
            if is_write {
                fs.io_wbytes.fetch_add_relaxed(bytes);
                fs.io_wios.fetch_add_relaxed(1);
            } else {
                fs.io_rbytes.fetch_add_relaxed(bytes);
                fs.io_rios.fetch_add_relaxed(1);
            }
            return;
        }
    }
    if !IO_MULTI_CG.load_relaxed() {
        let s = ROOT_CG_STATS.this();
        if is_write {
            s.io_wbytes.fetch_add_relaxed(bytes);
            s.io_wios.fetch_add_relaxed(1);
        } else {
            s.io_rbytes.fetch_add_relaxed(bytes);
            s.io_rios.fetch_add_relaxed(1);
        }
        return;
    }
    if let Some(p) = crate::process::current_process() {
        let _ = account_io(p.pid, is_write, bytes);
    }
}

pub fn account_io(pid: u32, is_write: bool, bytes: u64) -> core::result::Result<(), i32> {
    if !V1_IO_ACTIVE.load_relaxed() {
        if let Some(cg) = pid_cg_cache_get(pid) {
            if cg == 0 {
                let s = ROOT_CG_STATS.this();
                if is_write {
                    s.io_wbytes.fetch_add(bytes);
                    s.io_wios.fetch_add(1);
                } else {
                    s.io_rbytes.fetch_add(bytes);
                    s.io_rios.fetch_add(1);
                }
                return Ok(());
            }
            if (cg as usize) < CG_FAST_N {
                let fs = &CG_FAST_STATS[cg as usize];
                if is_write {
                    fs.io_wbytes.fetch_add(bytes);
                    fs.io_wios.fetch_add(1);
                } else {
                    fs.io_rbytes.fetch_add(bytes);
                    fs.io_rios.fetch_add(1);
                }
                return Ok(());
            }
        }
    }
    if !IO_MULTI_CG.load_relaxed() {
        let s = ROOT_CG_STATS.this();
        if is_write {
            s.io_wbytes.fetch_add(bytes);
            s.io_wios.fetch_add(1);
        } else {
            s.io_rbytes.fetch_add(bytes);
            s.io_rios.fetch_add(1);
        }
        return Ok(());
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref mut st) = *cg_g else { return Ok(()) };
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    pid_cg_cache_set(pid, cg);
    if !V1_IO_ACTIVE.load_relaxed() {
        if cg == 0 {
            let s = ROOT_CG_STATS.this();
            if is_write {
                s.io_wbytes.fetch_add(bytes);
                s.io_wios.fetch_add(1);
            } else {
                s.io_rbytes.fetch_add(bytes);
                s.io_rios.fetch_add(1);
            }
            return Ok(());
        }
        if (cg as usize) < CG_FAST_N {
            let fs = &CG_FAST_STATS[cg as usize];
            if is_write {
                fs.io_wbytes.fetch_add(bytes);
                fs.io_wios.fetch_add(1);
            } else {
                fs.io_rbytes.fetch_add(bytes);
                fs.io_rios.fetch_add(1);
            }
            return Ok(());
        }
    }
    if let Some(n) = st.v2.nodes.get_mut(&cg) {
        if is_write {
            n.io_write_bytes = n.io_write_bytes.saturating_add(bytes);
            n.io_write_ios = n.io_write_ios.saturating_add(1);
        } else {
            n.io_read_bytes = n.io_read_bytes.saturating_add(bytes);
            n.io_read_ios = n.io_read_ios.saturating_add(1);
        }
    }
    if !st.v1_hiers.is_empty() {
        let hids = vfs::vops::btree_keys(&st.v1_hiers);
        let mut hi: usize = 0;
        while hi < hids.len()
            decreases hids.len() - hi,
        {
            if let Some(h) = st.v1_hiers.get_mut(&hids[hi]) {
                if (h.subsys_mask & (CTRL_BLKIO | CTRL_IO)) != 0 {
                    let vcg = match h.pid_to_cg.get(&pid) {
                        Some(&c) => c,
                        None => 0,
                    };
                    if let Some(n) = h.nodes.get_mut(&vcg) {
                        if is_write {
                            n.io_write_bytes = n.io_write_bytes.saturating_add(bytes);
                            n.io_write_ios = n.io_write_ios.saturating_add(1);
                        } else {
                            n.io_read_bytes = n.io_read_bytes.saturating_add(bytes);
                            n.io_read_ios = n.io_read_ios.saturating_add(1);
                        }
                    }
                }
            }
            hi += 1;
        }
    }
    Ok(())
}

pub fn psi_kind_of_ino(ino: u64) -> Option<(u64, crate::psi::PsiResource)> {
    let (cg, kind) = dec_ino(ino)?;
    match kind {
        79 => Some((cg, crate::psi::PsiResource::Cpu)),
        80 => Some((cg, crate::psi::PsiResource::Memory)),
        81 => Some((cg, crate::psi::PsiResource::Io)),
        _ => None,
    }
}

pub fn current_v2_id() -> u64 {
    if crate::sched::STARTED.load_relaxed() {
        return crate::sched::current_cg_v2_raw();
    }
    let Some(p) = crate::process::current_process() else {
        return 0;
    };
    p.cg_v2_raw.load_relaxed()
}

pub fn v2_ancestor_ids(cg_id: u64) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    if cg_id == 0 || cg_id == enc_dir(0) {
        out.push(enc_dir(0));
        return out;
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else {
        out.push(enc_dir(0));
        return out;
    };
    let mut cur = match dec_ino(cg_id) {
        Some((c, 0)) => c,
        _ => cg_id,
    };
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        invariant 0 <= step <= CG_MAX_DEPTH,
        decreases CG_MAX_DEPTH - step,
    {
        let Some(n) = st.v2.nodes.get(&cur) else {
            if out.is_empty() {
                out.push(cg_id);
            }
            break;
        };
        out.push(if cur <= CG_MAX_ID { enc_dir(cur) } else { enc_dir(0) });
        if cur == 0 || n.parent == cur {
            break;
        }
        cur = n.parent;
        step += 1;
    }
    if out.is_empty() {
        out.push(enc_dir(0));
    }
    out
}

pub fn v2_uclamp_bounds(cg_id: u64) -> (u32, u32) {
    if !cg_has_uclamp(cg_id) {
        return (0, crate::sched::UCLAMP_MAX_VAL);
    }
    let cg_g = CG_STATE.lock_irqsave();
    let Some(ref st) = *cg_g else {
        return (0, crate::sched::UCLAMP_MAX_VAL);
    };
    let mut min_v: u32 = 0;
    let mut max_v: u32 = crate::sched::UCLAMP_MAX_VAL;
    let mut cur = cg_id;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        invariant 0 <= step <= CG_MAX_DEPTH,
        decreases CG_MAX_DEPTH - step,
    {
        let Some(n) = st.v2.nodes.get(&cur) else {
            break;
        };
        if n.uclamp_min > min_v {
            min_v = n.uclamp_min;
        }
        if n.uclamp_max < max_v {
            max_v = n.uclamp_max;
        }
        if cur == 0 || n.parent == cur {
            break;
        }
        cur = n.parent;
        step += 1;
    }
    if min_v > max_v {
        min_v = max_v;
    }
    (min_v, max_v)
}

fn hier_cg_frozen(h: &Hierarchy, start_cg: u64) -> bool {
    let mut cur = start_cg;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        decreases CG_MAX_DEPTH - step,
    {
        let Some(n) = h.nodes.get(&cur) else { break };
        if n.frozen {
            return true;
        }
        if cur == 0 || n.parent == cur {
            break;
        }
        cur = n.parent;
        step += 1;
    }
    false
}

fn hier_is_descendant_of(h: &Hierarchy, start_cg: u64, target: u64) -> bool {
    let mut cur = start_cg;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        decreases CG_MAX_DEPTH - step,
    {
        if cur == target {
            return true;
        }
        let Some(n) = h.nodes.get(&cur) else { break };
        if cur == 0 || n.parent == cur {
            break;
        }
        cur = n.parent;
        step += 1;
    }
    false
}

fn state_is_pid_frozen(st: &State, pid: u32) -> bool {
    let v2_cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    if hier_cg_frozen(&st.v2, v2_cg) {
        return true;
    }
    let v1_hids = vfs::vops::btree_keys(&st.v1_hiers);
    let mut vhi: usize = 0;
    while vhi < v1_hids.len()
        invariant 0 <= vhi <= v1_hids@.len(),
        decreases v1_hids@.len() - vhi,
    {
        let h_opt = st.v1_hiers.get(&v1_hids[vhi]);
        vhi += 1;
        let Some(h) = h_opt else { continue };
        if (h.subsys_mask & CTRL_FREEZER) != 0 {
            let vcg = match h.pid_to_cg.get(&pid) {
                Some(&c) => c,
                None => 0,
            };
            if hier_cg_frozen(h, vcg) {
                return true;
            }
        }
    }
    false
}

fn collect_subtree_pids(h: &Hierarchy, cg: u64, out: &mut Vec<u32>) {
    let ents = vfs::vops::btree_entries(&h.pid_to_cg);
    let mut i: usize = 0;
    while i < ents.len()
        invariant 0 <= i <= ents@.len(),
        decreases ents@.len() - i,
    {
        let (pid, pcg) = ents[i];
        if hier_is_descendant_of(h, pcg, cg) {
            out.push(pid);
        }
        i += 1;
    }
}

fn collect_subtree_freeze_updates(st: &State, hid: u32, cg: u64, out: &mut Vec<(u32, bool)>) {
    let h = if hid == 0 {
        &st.v2
    } else {
        match st.v1_hiers.get(&hid) {
            Some(x) => x,
            None => return,
        }
    };
    let mut pids: Vec<u32> = Vec::new();
    collect_subtree_pids(h, cg, &mut pids);
    let mut i: usize = 0;
    while i < pids.len()
        invariant 0 <= i <= pids@.len(),
        decreases pids@.len() - i,
    {
        let pid = pids[i];
        out.push((pid, state_is_pid_frozen(st, pid)));
        i += 1;
    }
}

fn apply_freeze_updates(updates: &[(u32, bool)]) {
    let mut any_froze = false;
    let mut any_thawed = false;
    let mut i: usize = 0;
    while i < updates.len()
        invariant 0 <= i <= updates@.len(),
        decreases updates@.len() - i,
    {
        let (pid, frz) = updates[i];
        if let Some(p) = crate::process::find_process(pid) {
            let old = p.cg_frozen.swap(frz);
            crate::binder::on_cgroup_freeze(pid, frz);
            if !old && frz {
                any_froze = true;
            } else if old && !frz {
                any_thawed = true;
            }
        }
        i += 1;
    }
    if any_thawed {
        FREEZE_WQ.wake_all();
    }
    if any_froze {
        let mut wi: usize = 0;
        while wi < updates.len()
            invariant 0 <= wi <= updates@.len(),
            decreases updates@.len() - wi,
        {
            let (pid, frz) = updates[wi];
            if frz {
                if let Some(p) = crate::process::find_process(pid) {
                    let ths = p.threads.lock_irqsave().clone();
                    let mut ti: usize = 0;
                    while ti < ths.len()
                        invariant 0 <= ti <= ths@.len(),
                        decreases ths@.len() - ti,
                    {
                        if let Some(task) = ths[ti].task_get() {
                            let _ = crate::sched::wake_up(&task);
                        }
                        ti += 1;
                    }
                }
            }
            wi += 1;
        }
        crate::sched::resched_all_other_online();
    }
}

fn all_pids_stopped(pids: &[u32]) -> bool {
    let mut i: usize = 0;
    while i < pids.len()
        invariant 0 <= i <= pids@.len(),
        decreases pids@.len() - i,
    {
        if let Some(p) = crate::process::find_process(pids[i]) {
            if !p.zombie.load() && !p.exiting.load() {
                let ths = p.threads.lock_irqsave().clone();
                let mut ti: usize = 0;
                while ti < ths.len()
                    invariant 0 <= ti <= ths@.len(),
                    decreases ths@.len() - ti,
                {
                    if let Some(task) = ths[ti].task_get() {
                        if task.state.load() == crate::sched::RUNNING || task.on_cpu.load() {
                            return false;
                        }
                    }
                    ti += 1;
                }
            }
        }
        i += 1;
    }
    true
}

pub fn wake_freezer_waiters() {
    FREEZE_WQ.wake_all();
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn is_current_frozen() -> bool {
    (crate::sched::current_syscall_fast_flags() & crate::sched::SFLAG_FROZEN) != 0
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn should_freeze_current() -> bool {
    if crate::signal::fatal_pending_for_current() {
        return false;
    }
    if is_current_frozen() {
        return true;
    }
    match crate::process::current_process() {
        Some(p) => p.cg_frozen.load(),
        None => false,
    }
}

/// Zero-wakeup cgroup freezer park: sleeps uninterruptibly without any timer
/// (zero wakeups/sec and zero hung-task warnings) until thawed or killed.
pub fn park_if_frozen() {
    let Some(p) = crate::process::current_process() else { return };
    if !p.cg_frozen.load() || crate::signal::fatal_pending_for_current() {
        return;
    }
    let _ = p.cg_parked_threads.fetch_add(1);
    crate::sysreg::fence_seq_cst();
    FREEZE_WQ.wait_until_no_hung_task(
        || !p.cg_frozen.load() || crate::signal::fatal_pending_for_current(),
    );
    let _ = p.cg_parked_threads.fetch_sub(1);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn has_custom_cpuset() -> bool {
    CPUSET_CUSTOM.load_relaxed()
}

pub fn effective_cpu_mask(pid: u32, proc_mask: u64) -> u64 {
    if !CPUSET_CUSTOM.load() {
        return cpuset_affinity_intersect(proc_mask, crate::smp::online_mask().max(1));
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else {
        return cpuset_affinity_intersect(proc_mask, crate::smp::online_mask().max(1));
    };
    let v2_cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    let mut eff = eff_cpuset_mask(&st.v2, v2_cg, true);
    let v1_hids = vfs::vops::btree_keys(&st.v1_hiers);
    let mut vhi: usize = 0;
    while vhi < v1_hids.len()
        invariant 0 <= vhi <= v1_hids@.len(),
        decreases v1_hids@.len() - vhi,
    {
        if let Some(h) = st.v1_hiers.get(&v1_hids[vhi]) {
            if (h.subsys_mask & CTRL_CPUSET) != 0 {
                let vcg = match h.pid_to_cg.get(&pid) {
                    Some(&c) => c,
                    None => 0,
                };
                let vm = eff_cpuset_mask(h, vcg, true);
                if vm != 0 {
                    eff = cpuset_effective_mask(eff, vm);
                }
            }
        }
        vhi += 1;
    }
    cpuset_affinity_intersect(proc_mask, eff)
}

fn eff_cpuset_mask(h: &Hierarchy, cg: u64, is_cpus: bool) -> u64 {
    let mut chain = [0u64; CG_MAX_DEPTH];
    let mut clen: usize = 0;
    let mut cur = cg;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        invariant
            0 <= clen <= CG_MAX_DEPTH,
            0 <= step <= CG_MAX_DEPTH,
        decreases CG_MAX_DEPTH - step,
    {
        if clen >= CG_MAX_DEPTH {
            break;
        }
        let Some(n) = h.nodes.get(&cur) else { break };
        chain[clen] = if is_cpus { n.cpuset_cpus_mask } else { n.cpuset_mems_mask };
        clen += 1;
        if cur == 0 || n.parent == cur {
            break;
        }
        cur = n.parent;
        step += 1;
    }
    let mut eff = if clen == 0 { 1 } else { chain[clen - 1] };
    if eff == 0 {
        eff = if is_cpus { crate::smp::online_mask().max(1) } else { 1 };
    }
    let mut i = clen.saturating_sub(1);
    while i > 0
        invariant
            clen <= CG_MAX_DEPTH,
            clen == 0 ==> i == 0,
            clen > 0 ==> i < clen,
        decreases i,
    {
        i -= 1;
        eff = cpuset_effective_mask(eff, chain[i]);
    }
    eff
}

pub fn cgroup_id_of_pid(pid: u32) -> u64 {
    if !IO_MULTI_CG.load_relaxed() {
        return enc_dir(0);
    }
    if crate::sched::STARTED.load_relaxed() && crate::sched::current_pid_fast() == pid {
        return enc_dir_pub(crate::sched::current_cg_v2_raw());
    }
    if let Some(cg) = pid_cg_cache_get(pid) {
        return enc_dir_pub(cg);
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else { return enc_dir(0) };
    let cg = match st.v2.pid_to_cg.get(&pid) {
        Some(&c) => c,
        None => 0,
    };
    pid_cg_cache_set(pid, cg);
    if cg <= CG_MAX_ID { enc_dir(cg) } else { enc_dir(0) }
}

pub fn proc_cgroup(pid: u32, tid: u32) -> String {
    let ns_root = crate::nsproxy::current().cgroup.root_cg;
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else { return String::from("0::/\n") };
    let cg = if tid != 0 {
        match st.v2.tid_to_cg.get(&tid) {
            Some(&c) => c,
            None => match st.v2.pid_to_cg.get(&pid) {
                Some(&c) => c,
                None => 0,
            },
        }
    } else {
        match st.v2.pid_to_cg.get(&pid) {
            Some(&c) => c,
            None => 0,
        }
    };
    let rel = if ns_root == 0 || !st.v2.nodes.contains_key(&ns_root) {
        st.v2.path_of(cg)
    } else if cg == ns_root {
        String::from("/")
    } else {
        let full = st.v2.path_of(cg);
        let rootp = st.v2.path_of(ns_root);
        let fb = full.as_str().as_bytes();
        let rb = rootp.as_str().as_bytes();
        if vfs::vops::bytes_starts_with(fb, rb) && rb.len() < fb.len() && fb[rb.len()] == b'/' {
            match vfs::vops::bytes_slice_to_utf8_string(&fb[rb.len()..]) {
                Ok(s) => s,
                Err(_) => String::from("/"),
            }
        } else {
            // Target outside cgroupns root: prefix "/.." per depth difference to root
            let mut out = String::new();
            let mut cur = ns_root;
            let mut step: usize = 0;
            while cur != 0 && step < CG_MAX_DEPTH
                invariant
                    0 <= step <= CG_MAX_DEPTH,
                decreases CG_MAX_DEPTH - step,
            {
                out.push_str("/..");
                cur = match st.v2.nodes.get(&cur) {
                    Some(n) => n.parent,
                    None => 0,
                };
                step += 1;
            }
            if !vfs::vops::str_eq(full.as_str(), "/") {
                out.push_str(full.as_str());
            }
            if out.is_empty() { String::from("/") } else { out }
        }
    };
    let mut s = String::from("0::");
    s.push_str(rel.as_str());
    s.push('\n');
    let hids = vfs::vops::btree_keys(&st.v1_hiers);
    let mut hi: usize = 0;
    while hi < hids.len()
        invariant
            0 <= hi <= hids@.len(),
        decreases hids@.len() - hi,
    {
        let hid = hids[hi];
        hi += 1;
        if let Some(h) = st.v1_hiers.get(&hid) {
            let vcg = if tid != 0 {
                match h.tid_to_cg.get(&tid) {
                    Some(&c) => c,
                    None => match h.pid_to_cg.get(&pid) {
                        Some(&c) => c,
                        None => 0,
                    },
                }
            } else {
                match h.pid_to_cg.get(&pid) {
                    Some(&c) => c,
                    None => 0,
                }
            };
            vfs::vops::push_dec_u64(&mut s, hid as u64);
            s.push(':');
            s.push_str(h.subsys_label.as_str());
            s.push(':');
            s.push_str(h.path_of(vcg).as_str());
            s.push('\n');
        }
    }
    s
}

pub fn proc_cgroups() -> String {
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else {
        return String::from("#subsys_name\thierarchy\tnum_cgroups\tenabled\n");
    };
    let v2_cnt = st.v2.nodes.len();
    let rows: [(&str, u32); 11] = [
        ("cpuset", CTRL_CPUSET),
        ("cpu", CTRL_CPU),
        ("cpuacct", CTRL_CPUACCT),
        ("blkio", CTRL_BLKIO | CTRL_IO),
        ("memory", CTRL_MEMORY),
        ("devices", CTRL_DEVICES),
        ("freezer", CTRL_FREEZER),
        ("perf_event", CTRL_PERFEVENT),
        ("hugetlb", CTRL_HUGETLB),
        ("pids", CTRL_PIDS),
        ("misc", CTRL_MISC),
    ];
    let mut out = String::from("#subsys_name\thierarchy\tnum_cgroups\tenabled\n");
    let v1_hids = vfs::vops::btree_keys(&st.v1_hiers);
    let mut ri: usize = 0;
    while ri < 11
        decreases 11usize - ri,
    {
        let (name, bit) = rows[ri];
        let mut hid_found: Option<(u32, usize)> = None;
        let mut vhi: usize = 0;
        while vhi < v1_hids.len()
            invariant 0 <= vhi <= v1_hids@.len(),
            decreases v1_hids@.len() - vhi,
        {
            let hid = v1_hids[vhi];
            if let Some(h) = st.v1_hiers.get(&hid) {
                if (h.subsys_mask & bit) != 0 {
                    hid_found = Some((hid, h.nodes.len()));
                    break;
                }
            }
            vhi += 1;
        }
        let (hid, cnt) = match hid_found {
            Some(pair) => pair,
            None => (0, if (bit & CTRL_V2_MASK) != 0 { v2_cnt } else { 1 }),
        };
        out.push_str(name);
        out.push('\t');
        vfs::vops::push_dec_u64(&mut out, hid as u64);
        out.push('\t');
        vfs::vops::push_dec_u64(&mut out, cnt as u64);
        out.push_str("\t1\n");
        ri += 1;
    }
    out
}

pub fn cgroup_of_ino(ino: Ino) -> Option<u64> {
    let (cg, kind) = dec_ino(ino)?;
    if kind != 0 {
        return None;
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else { return None };
    if st.v2.nodes.contains_key(&cg) { Some(cg) } else { None }
}

pub struct CgroupFs {
    sb_id: usize,
    pub hier_id: u32,
    pub is_v1: bool,
    pub subsys_mask: u32,
    pub noprefix: bool,
}

exec static CG_SINGLETON_CLASS: LockClass = LockClass::new("cgroup2_fs");
exec static CG_FS: SpinLock<Option<Arc<CgroupFs>>> = SpinLock::new(&CG_SINGLETON_CLASS, None);

pub fn fs() -> Arc<CgroupFs> {
    let mut g = CG_FS.lock_irqsave();
    if let Some(ref existing) = *g {
        return existing.clone();
    }
    {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
    }
    let a = Arc::new(CgroupFs {
        sb_id: vfs::alloc_sb_id(),
        hier_id: 0,
        is_v1: false,
        subsys_mask: CTRL_V2_MASK,
        noprefix: false,
    });
    CG_FS_ID.store(a.sb_id());
    *g = Some(a.clone());
    a
}

pub fn fs_v1(target: Option<&str>, opts: &str) -> Result<Arc<CgroupFs>> {
    let mut mask: u32 = 0;
    let mut noprefix = false;
    let mut allow_none = false;
    let mut name_opt: Option<String> = None;
    let mut agent_opt: Option<String> = None;
    let mut parts: Vec<String> = Vec::new();
    let v2_mounted = CG_FS_ID.load() != 0;
    let default_v1_mask = if v2_mounted {
        CTRL_CPUACCT | CTRL_DEVICES | CTRL_FREEZER | CTRL_PERFEVENT
    } else {
        CTRL_V1_ALL
    };
    let trimmed = vfs::vops::bytes_trim(opts.as_bytes());
    if trimmed.is_empty() {
        mask = default_v1_mask;
    } else {
        let ranges = split_byte_ranges(trimmed, b',');
        let mut ri: usize = 0;
        while ri < ranges.len()
            invariant
                0 <= ri <= ranges@.len(),
                forall|k: int| 0 <= k < ranges@.len() ==> (#[trigger] ranges@[k]).0 <= ranges@[k].1 && ranges@[k].1 <= trimmed@.len(),
            decreases ranges@.len() - ri,
        {
            proof {
                assert(ranges@[ri as int].0 <= ranges@[ri as int].1 && ranges@[ri as int].1 <= trimmed@.len());
            }
            let (rs, re) = ranges[ri];
            let tok_b = vfs::vops::bytes_trim(&trimmed[rs..re]);
            ri += 1;
            if tok_b.is_empty() {
                continue;
            }
            if vfs::vops::bytes_eq(tok_b, b"all") {
                mask |= default_v1_mask;
                continue;
            }
            if vfs::vops::bytes_eq(tok_b, b"none") {
                allow_none = true;
                parts.push(String::from("none"));
                continue;
            }
            if vfs::vops::bytes_eq(tok_b, b"noprefix") {
                noprefix = true;
                parts.push(String::from("noprefix"));
                continue;
            }
            if vfs::vops::bytes_eq(tok_b, b"rw")
                || vfs::vops::bytes_eq(tok_b, b"ro")
                || vfs::vops::bytes_eq(tok_b, b"relatime")
                || vfs::vops::bytes_eq(tok_b, b"nosuid")
                || vfs::vops::bytes_eq(tok_b, b"nodev")
                || vfs::vops::bytes_eq(tok_b, b"noexec")
            {
                continue;
            }
            if vfs::vops::bytes_eq(tok_b, b"xattr")
                || vfs::vops::bytes_eq(tok_b, b"clone_children")
                || vfs::vops::bytes_eq(tok_b, b"cpuset_v2_mode")
                || vfs::vops::bytes_eq(tok_b, b"memory_recursive_stat")
            {
                parts.push(vfs::vops::bytes_slice_to_utf8_string(tok_b)?);
                continue;
            }
            if vfs::vops::bytes_starts_with(tok_b, b"name=") {
                if tok_b.len() == 5 {
                    return Err(EINVAL);
                }
                name_opt = Some(vfs::vops::bytes_slice_to_utf8_string(&tok_b[5..])?);
                parts.push(vfs::vops::bytes_slice_to_utf8_string(tok_b)?);
                continue;
            }
            if vfs::vops::bytes_starts_with(tok_b, b"release_agent=") {
                agent_opt = Some(vfs::vops::bytes_slice_to_utf8_string(&tok_b[14..])?);
                continue;
            }
            if !is_valid_cgroup_ctrl(tok_b, false) {
                return Err(EINVAL);
            }
            let bit = if vfs::vops::bytes_eq(tok_b, b"cpu") {
                CTRL_CPU
            } else if vfs::vops::bytes_eq(tok_b, b"cpuacct") {
                CTRL_CPUACCT
            } else if vfs::vops::bytes_eq(tok_b, b"cpuset") {
                CTRL_CPUSET
            } else if vfs::vops::bytes_eq(tok_b, b"io") {
                CTRL_IO | CTRL_BLKIO
            } else if vfs::vops::bytes_eq(tok_b, b"blkio") {
                CTRL_BLKIO
            } else if vfs::vops::bytes_eq(tok_b, b"memory") {
                CTRL_MEMORY
            } else if vfs::vops::bytes_eq(tok_b, b"devices") {
                CTRL_DEVICES
            } else if vfs::vops::bytes_eq(tok_b, b"freezer") {
                CTRL_FREEZER
            } else if vfs::vops::bytes_eq(tok_b, b"pids") {
                CTRL_PIDS
            } else if vfs::vops::bytes_eq(tok_b, b"hugetlb") {
                CTRL_HUGETLB
            } else if vfs::vops::bytes_eq(tok_b, b"perf_event") {
                CTRL_PERFEVENT
            } else if vfs::vops::bytes_eq(tok_b, b"misc") {
                CTRL_MISC
            } else if vfs::vops::bytes_eq(tok_b, b"rdma") {
                CTRL_RDMA
            } else {
                return Err(EINVAL);
            };
            mask |= bit;
            parts.push(vfs::vops::bytes_slice_to_utf8_string(tok_b)?);
        }
    }
    if mask == 0 && !allow_none {
        return Err(EINVAL);
    }
    let label = if let Some(ref nm) = name_opt {
        let mut s = String::from("name=");
        s.push_str(nm.as_str());
        s
    } else if !parts.is_empty() {
        join_strings(&parts, ",")
    } else if v2_mounted {
        String::from("cpuacct,devices,freezer,perf_event")
    } else {
        String::from("cpu,cpuacct,cpuset,memory,devices,freezer,pids,hugetlb,perf_event,blkio")
    };
    let hid = {
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Err(ENOMEM) };
        let mut found_existing: Option<u32> = None;
        let mut conflict = false;
        let v1_hids = vfs::vops::btree_keys(&st.v1_hiers);
        let mut vhi: usize = 0;
        while vhi < v1_hids.len()
            invariant 0 <= vhi <= v1_hids@.len(),
            decreases v1_hids@.len() - vhi,
        {
            let id = v1_hids[vhi];
            if let Some(h) = st.v1_hiers.get(&id) {
                if h.subsys_mask == mask && vfs::vops::str_eq(h.subsys_label.as_str(), label.as_str()) {
                    found_existing = Some(id);
                    break;
                }
                if mask != 0 && (h.subsys_mask & mask) != 0 {
                    conflict = true;
                }
            }
            vhi += 1;
        }
        if let Some(existing) = found_existing {
            if let Some(t) = target {
                st.v1_mounts.insert(String::from(t), label.clone());
            }
            if let Some(h) = st.v1_hiers.get_mut(&existing) {
                h.refs = h.refs.saturating_add(1);
                if let Some(ref ra) = agent_opt {
                    h.release_agent = push_str_line(ra.as_str());
                }
            }
            existing
        } else if conflict {
            return Err(EBUSY);
        } else {
            let hid = st.next_hier_id;
            st.next_hier_id = st.next_hier_id.saturating_add(1);
            let cpu_mask = crate::smp::online_mask().max(1);
            let mut nodes = BTreeMap::new();
            nodes.insert(0, default_cg_node(0, String::from("/"), 0o755, cpu_mask, 1, false, true));
            let rel_agent = match agent_opt {
                Some(ref r) => push_str_line(r.as_str()),
                None => String::from("\n"),
            };
            st.v1_hiers.insert(hid, Hierarchy {
                hier_id: hid,
                subsys_mask: mask,
                subsys_label: label.clone(),
                refs: 1,
                next_id: 1,
                nodes,
                pid_to_cg: BTreeMap::new(),
                tid_to_cg: BTreeMap::new(),
                release_agent: rel_agent,
            });
            V1_HIERS_ACTIVE.store(true);
            if let Some(t) = target {
                st.v1_mounts.insert(String::from(t), label);
            }
            if (mask & CTRL_CPUSET) != 0 {
                CPUSET_CUSTOM.store(true);
            }
            if (mask & (CTRL_BLKIO | CTRL_IO)) != 0 {
                IO_MULTI_CG.store(true);
                V1_IO_ACTIVE.store(true);
            }
            if (mask & (CTRL_CPU | CTRL_CPUACCT)) != 0 {
                V1_CPU_ACTIVE.store(true);
            }
            if (mask & CTRL_MEMORY) != 0 {
                V1_MEM_ACTIVE.store(true);
                let _ = MEMCG_STOCK_GEN.fetch_add(1);
            }
            if (mask & CTRL_PIDS) != 0 {
                V1_PIDS_ACTIVE.store(true);
            }
            hid
        }
    };
    if V1_MEM_ACTIVE.load_relaxed() {
        drain_all_memcg_stocks();
    }
    Ok(Arc::new(CgroupFs {
        sb_id: vfs::alloc_sb_id(),
        hier_id: hid,
        is_v1: true,
        subsys_mask: mask,
        noprefix,
    }))
}

pub fn mount_opts_for(fstype: &str, target: &str, source: &str) -> Option<String> {
    if !vfs::vops::str_eq(fstype, "cgroup") {
        return None;
    }
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else { return None };
    let target_k = String::from(target);
    if let Some(s) = st.v1_mounts.get(&target_k) {
        return Some(s.clone());
    }
    if !source.is_empty() && !vfs::vops::str_eq(source, "cgroup") && !vfs::vops::str_eq(source, "none") {
        let v1_hids = vfs::vops::btree_keys(&st.v1_hiers);
        let mut vhi: usize = 0;
        while vhi < v1_hids.len()
            invariant 0 <= vhi <= v1_hids@.len(),
            decreases v1_hids@.len() - vhi,
        {
            if let Some(h) = st.v1_hiers.get(&v1_hids[vhi]) {
                if vfs::vops::str_eq(h.subsys_label.as_str(), source) {
                    return Some(h.subsys_label.clone());
                }
            }
            vhi += 1;
        }
        if is_valid_cgroup_ctrl(source.as_bytes(), false) {
            return Some(String::from(source));
        }
    }
    let mut it = st.v1_hiers.iter();
    if let Some((_, h)) = it.next() {
        Some(h.subsys_label.clone())
    } else {
        None
    }
}

fn popcount_u64_min1(mask: u64) -> u32 {
    let mut cnt: u32 = 0;
    let mut b: u32 = 0;
    while b < 64
        invariant
            0 <= cnt <= b <= 64,
        decreases 64u32 - b,
    {
        if (mask & (1u64 << (b as u64))) != 0 {
            cnt += 1;
        }
        b += 1;
    }
    if cnt == 0 { 1 } else { cnt }
}

fn highest_cpu_bit(mask: u64) -> (res: u32)
    ensures
        res < 64u32,
{
    let mut best: u32 = 0;
    let mut b: u32 = 0;
    while b < 64
        invariant
            0 <= best < 64,
            0 <= b <= 64,
        decreases 64u32 - b,
    {
        if (mask & (1u64 << (b as u64))) != 0 {
            best = b;
        }
        b += 1;
    }
    best
}

fn push_io_opt(out: &mut String, prefix: &str, v: Option<u64>) {
    out.push_str(prefix);
    match v {
        None => out.push_str("max"),
        Some(x) => vfs::vops::push_dec_u64(out, x),
    }
}

fn remove_str_matching(vec: &mut Vec<String>, target: &str) {
    let mut i: usize = 0;
    while i < vec.len()
        decreases vec.len() - i,
    {
        if vfs::vops::str_eq(vec[i].as_str(), target) {
            let _ = vec.remove(i);
        } else {
            i += 1;
        }
    }
}

fn strip_cpuset_prefix(cname: &str) -> &str {
    if vfs::vops::str_eq(cname, "cpuset.cpus") {
        "cpus"
    } else if vfs::vops::str_eq(cname, "cpuset.mems") {
        "mems"
    } else if vfs::vops::str_eq(cname, "cpuset.effective_cpus") {
        "effective_cpus"
    } else if vfs::vops::str_eq(cname, "cpuset.effective_mems") {
        "effective_mems"
    } else if vfs::vops::str_eq(cname, "cpuset.memory_migrate") {
        "memory_migrate"
    } else if vfs::vops::str_eq(cname, "cpuset.cpus.effective") {
        "cpus.effective"
    } else if vfs::vops::str_eq(cname, "cpuset.mems.effective") {
        "mems.effective"
    } else {
        cname
    }
}

fn noprefix_cpuset_kind(name: &str) -> Option<u8> {
    if vfs::vops::str_eq(name, "cpus") {
        Some(50)
    } else if vfs::vops::str_eq(name, "mems") {
        Some(51)
    } else if vfs::vops::str_eq(name, "effective_cpus") {
        Some(54)
    } else if vfs::vops::str_eq(name, "effective_mems") {
        Some(55)
    } else if vfs::vops::str_eq(name, "memory_migrate") {
        Some(56)
    } else {
        None
    }
}

fn read_control(st: &State, fs: &CgroupFs, cg: u64, kind: u8) -> Result<Vec<u8>> {
    let h = if fs.hier_id == 0 {
        &st.v2
    } else {
        st.v1_hiers.get(&fs.hier_id).ok_or(ENOENT)?
    };
    let n = h.nodes.get(&cg).ok_or(ENOENT)?;
    let ts = h.tree_stats(cg);
    let s = match kind {
        1 | 2 | 21 => {
            let mut out = String::new();
            let pid_ents = vfs::vops::btree_entries(&h.pid_to_cg);
            let mut pei: usize = 0;
            while pei < pid_ents.len()
                invariant 0 <= pei <= pid_ents@.len(),
                decreases pid_ents@.len() - pei,
            {
                let (p, c) = pid_ents[pei];
                if c == cg {
                    let alive = match crate::process::find_process(p) {
                        Some(x) => !x.zombie.load(),
                        None => false,
                    };
                    if alive {
                        vfs::vops::push_dec_u64(&mut out, p as u64);
                        out.push('\n');
                    }
                }
                pei += 1;
            }
            if cg == 0 && out.is_empty() {
                let procs = crate::process::PROCS.lock_irqsave();
                let proc_pids = vfs::vops::btree_keys(&*procs);
                let mut mi: usize = 0;
                while mi < proc_pids.len()
                    invariant 0 <= mi <= proc_pids@.len(),
                    decreases proc_pids@.len() - mi,
                {
                    let p = proc_pids[mi];
                    if !h.pid_to_cg.contains_key(&p) {
                        vfs::vops::push_dec_u64(&mut out, p as u64);
                        out.push('\n');
                    }
                    mi += 1;
                }
            }
            if kind == 2 || kind == 21 {
                let tid_ents = vfs::vops::btree_entries(&h.tid_to_cg);
                let mut tei: usize = 0;
                while tei < tid_ents.len()
                    invariant 0 <= tei <= tid_ents@.len(),
                    decreases tid_ents@.len() - tei,
                {
                    let (t, c) = tid_ents[tei];
                    if c == cg {
                        vfs::vops::push_dec_u64(&mut out, t as u64);
                        out.push('\n');
                    }
                    tei += 1;
                }
            }
            out
        }
        3 => String::from("cpuset cpu io memory hugetlb pids\n"),
        4 => {
            if n.subtree_control.is_empty() {
                String::from("\n")
            } else {
                let mut o = join_strings(&n.subtree_control, " ");
                o.push('\n');
                o
            }
        }
        5 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "populated ", if ts.has_live { 1 } else { 0 });
            push_kv_u64(&mut out, "frozen ", if n.frozen { 1 } else { 0 });
            out
        }
        6 => String::from("domain\n"),
        7 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "nr_descendants ", ts.descendants as u64);
            out.push_str("nr_dying_descendants 0\n");
            out
        }
        9 => line_u64(if n.frozen { 1 } else { 0 }),
        10 | 63 => {
            let lim = if kind == 10 { n.memory_max_bytes } else { n.hugetlb_max_bytes };
            line_opt_limit(lim, "max\n")
        }
        11 => {
            let b = if fs.hier_id == 0 && cg == 0 { ts.bytes.saturating_add(root_anon_total()) } else { ts.bytes };
            line_u64(b)
        }
        12 => line_opt_limit(n.memory_high_bytes, "max\n"),
        13 => line_opt_limit(n.memory_low_bytes, "max\n"),
        14 => n.memory_min.clone(),
        15 => n.swap_max.clone(),
        16 => line_opt_limit(n.pids_max_val, "max\n"),
        17 => line_u64(ts.pids as u64),
        18 => line_u64(n.cpu_weight_val as u64),
        19 => {
            let mut out = String::new();
            match n.cpu_max_quota_us {
                None => out.push_str("max "),
                Some(q) => {
                    vfs::vops::push_dec_u64(&mut out, q);
                    out.push(' ');
                }
            }
            vfs::vops::push_dec_u64(&mut out, n.cpu_max_period_us);
            out.push('\n');
            out
        }
        20 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "low ", n.ev_low);
            push_kv_u64(&mut out, "high ", n.ev_high);
            push_kv_u64(&mut out, "max ", n.ev_max);
            push_kv_u64(&mut out, "oom ", n.ev_oom);
            push_kv_u64(&mut out, "oom_kill ", n.ev_oom_kill);
            out.push_str("oom_group_kill 0\n");
            out
        }
        22 => line_u64(if n.clone_children { 1 } else { 0 }),
        23 => line_u64(if n.notify_on_release { 1 } else { 0 }),
        24 => h.release_agent.clone(),
        25 => {
            let b = if fs.hier_id == 0 && cg == 0 { ts.bytes.saturating_add(root_anon_total()) } else { ts.bytes };
            let mut out = String::new();
            push_kv_u64(&mut out, "anon ", b);
            out.push_str("file 0\nkernel 0\nslab 0\npcfault 0\npgmajfault 0\n");
            out
        }
        26 | 31 | 36 | 66 => line_opt_limit(n.memory_max_bytes, "9223372036854771712\n"),
        27 | 32 | 35 | 64 | 67 => {
            let b = if fs.hier_id == 0 && cg == 0 { ts.bytes.saturating_add(root_anon_total()) } else { ts.bytes };
            line_u64(b)
        }
        28 | 69 => {
            let mut pk = n.memory_peak_bytes;
            if fs.hier_id == 0 && cg == 0 {
                let fp = ROOT_ANON_PEAK.load();
                if fp > pk { pk = fp; }
                let cur = ts.bytes.saturating_add(root_anon_total());
                if cur > pk { pk = cur; }
            }
            line_u64(pk)
        }
        29 => line_u64(if n.memory_use_hierarchy { 1 } else { 0 }),
        30 | 68 => line_u64(n.ev_max),
        33 => String::from("60\n"),
        34 => String::from("oom_kill_disable 0\nunder_oom 0\noom_kill 0\n"),
        37 | 65 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "max ", n.ev_pids_max);
            out
        }
        38 => line_u64(n.pids_peak),
        39 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "usage_usec ", ts.cpu_ns / 1000);
            push_kv_u64(&mut out, "user_usec ", ts.cpu_ns / 1000);
            out.push_str("system_usec 0\n");
            push_kv_u64(&mut out, "nr_periods ", n.cpu_nr_periods);
            push_kv_u64(&mut out, "nr_throttled ", n.cpu_nr_throttled);
            push_kv_u64(&mut out, "throttled_usec ", n.cpu_throttled_ns / 1000);
            push_kv_u64(&mut out, "energy_uj ", ts.energy_uj);
            out
        }
        40 => line_opt_limit(n.cpu_max_quota_us, "-1\n"),
        41 => line_u64(n.cpu_max_period_us),
        42 => line_u64((n.cpu_weight_val as u64).saturating_mul(1024) / 100),
        43 => line_u64(ts.cpu_ns),
        44 => {
            let ncpus = popcount_u64_min1(crate::smp::online_mask());
            let mut out = String::new();
            vfs::vops::push_dec_u64(&mut out, ts.cpu_ns);
            let mut ci: u32 = 1;
            while ci < ncpus
                decreases ncpus - ci,
            {
                out.push_str(" 0");
                ci += 1;
            }
            out.push('\n');
            out
        }
        45 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "user ", ts.cpu_ns / 10_000_000);
            out.push_str("system 0\n");
            out
        }
        46 => {
            let mut out = String::new();
            let rules = vfs::vops::btree_entries(&n.io_max_rules);
            let mut rli: usize = 0;
            while rli < rules.len()
                invariant 0 <= rli <= rules@.len(),
                decreases rules@.len() - rli,
            {
                let ((maj, min), (rb, wb, ri, wi)) = rules[rli];
                vfs::vops::push_dec_u64(&mut out, maj as u64);
                out.push(':');
                vfs::vops::push_dec_u64(&mut out, min as u64);
                push_io_opt(&mut out, " rbps=", rb);
                push_io_opt(&mut out, " wbps=", wb);
                push_io_opt(&mut out, " riops=", ri);
                push_io_opt(&mut out, " wiops=", wi);
                out.push('\n');
                rli += 1;
            }
            out
        }
        47 => {
            let (rb, wb, ri, wi) = if h.hier_id == 0 && cg == 0 {
                let (trb, twb, tri, twi) = root_io_totals();
                (
                    n.io_read_bytes.saturating_add(trb),
                    n.io_write_bytes.saturating_add(twb),
                    n.io_read_ios.saturating_add(tri),
                    n.io_write_ios.saturating_add(twi),
                )
            } else if h.hier_id == 0 && (cg as usize) < CG_FAST_N {
                let fs = &CG_FAST_STATS[cg as usize];
                (
                    n.io_read_bytes.saturating_add(fs.io_rbytes.load_relaxed()),
                    n.io_write_bytes.saturating_add(fs.io_wbytes.load_relaxed()),
                    n.io_read_ios.saturating_add(fs.io_rios.load_relaxed()),
                    n.io_write_ios.saturating_add(fs.io_wios.load_relaxed()),
                )
            } else {
                (n.io_read_bytes, n.io_write_bytes, n.io_read_ios, n.io_write_ios)
            };
            let mut out = String::from("254:0 rbytes=");
            vfs::vops::push_dec_u64(&mut out, rb);
            out.push_str(" wbytes=");
            vfs::vops::push_dec_u64(&mut out, wb);
            out.push_str(" rios=");
            vfs::vops::push_dec_u64(&mut out, ri);
            out.push_str(" wios=");
            vfs::vops::push_dec_u64(&mut out, wi);
            out.push_str(" dbytes=0 dios=0\n");
            out
        }
        48 => line_u64(n.cpu_weight_val as u64),
        49 => {
            let (rb, wb) = if h.hier_id == 0 && cg == 0 {
                let (trb, twb, _, _) = root_io_totals();
                (
                    n.io_read_bytes.saturating_add(trb),
                    n.io_write_bytes.saturating_add(twb),
                )
            } else if h.hier_id == 0 && (cg as usize) < CG_FAST_N {
                let fs = &CG_FAST_STATS[cg as usize];
                (
                    n.io_read_bytes.saturating_add(fs.io_rbytes.load_relaxed()),
                    n.io_write_bytes.saturating_add(fs.io_wbytes.load_relaxed()),
                )
            } else {
                (n.io_read_bytes, n.io_write_bytes)
            };
            let mut out = String::new();
            push_kv_u64(&mut out, "254:0 Read ", rb);
            push_kv_u64(&mut out, "254:0 Write ", wb);
            push_kv_u64(&mut out, "254:0 Total ", rb.saturating_add(wb));
            out
        }
        50 => fmt_cpulist(n.cpuset_cpus_mask),
        51 => fmt_cpulist(n.cpuset_mems_mask),
        52 | 54 => fmt_cpulist(eff_cpuset_mask(h, cg, true)),
        53 | 55 => fmt_cpulist(eff_cpuset_mask(h, cg, false)),
        56 => line_u64(if n.cpuset_mem_migrate { 1 } else { 0 }),
        57 => {
            let mut frz = n.frozen;
            let mut cur = n.parent;
            if !frz && cur != cg {
                let mut step: usize = 0;
                while step < CG_MAX_DEPTH
                    decreases CG_MAX_DEPTH - step,
                {
                    let Some(pn) = h.nodes.get(&cur) else { break };
                    if pn.frozen {
                        frz = true;
                        break;
                    }
                    if cur == 0 || pn.parent == cur {
                        break;
                    }
                    cur = pn.parent;
                    step += 1;
                }
            }
            String::from(if frz { "FROZEN\n" } else { "THAWED\n" })
        }
        58 => line_u64(if n.frozen { 1 } else { 0 }),
        59 => {
            let mut p_frz = false;
            let mut cur = n.parent;
            if cur != cg {
                let mut step: usize = 0;
                while step < CG_MAX_DEPTH
                    decreases CG_MAX_DEPTH - step,
                {
                    let Some(pn) = h.nodes.get(&cur) else { break };
                    if pn.frozen {
                        p_frz = true;
                        break;
                    }
                    if cur == 0 || pn.parent == cur {
                        break;
                    }
                    cur = pn.parent;
                    step += 1;
                }
            }
            line_u64(if p_frz { 1 } else { 0 })
        }
        62 => n.devices_rules.clone(),
        73 => line_opt_limit(n.memory_soft_limit_bytes, "9223372036854771712\n"),
        74 => String::new(),
        75 | 76 | 77 | 78 => {
            let mut out = String::new();
            let rules = vfs::vops::btree_entries(&n.io_max_rules);
            let mut rli: usize = 0;
            while rli < rules.len()
                invariant 0 <= rli <= rules@.len(),
                decreases rules@.len() - rli,
            {
                let ((maj, min), (rb, wb, ri, wi)) = rules[rli];
                let val_opt = if kind == 75 {
                    rb
                } else if kind == 76 {
                    wb
                } else if kind == 77 {
                    ri
                } else {
                    wi
                };
                if let Some(v) = val_opt {
                    vfs::vops::push_dec_u64(&mut out, maj as u64);
                    out.push(':');
                    vfs::vops::push_dec_u64(&mut out, min as u64);
                    out.push(' ');
                    vfs::vops::push_dec_u64(&mut out, v);
                    out.push('\n');
                }
                rli += 1;
            }
            out
        }
        82 => crate::sched::format_cgroup_uclamp(n.uclamp_min),
        83 => crate::sched::format_cgroup_uclamp(n.uclamp_max),
        84 => line_u64(ts.energy_uj),
        85 => {
            let mut out = String::new();
            push_kv_u64(&mut out, "count ", n.zram_refaults);
            push_kv_u64(&mut out, "time_ns ", n.zram_refault_ns);
            out
        }
        86 => line_u64(ts.wakeup_count),
        _ => return Err(ENOENT),
    };
    Ok(vfs::vops::vec_from_slice(s.as_str().as_bytes()))
}

fn check_cg_write_attr(h: &Hierarchy, cg: u64, kind: u8, def_mode: u32) -> Result<()> {
    let n = h.nodes.get(&cg).ok_or(ENOENT)?;
    let (uid, gid, mode) = match n.file_attr.get(&kind) {
        Some(&t) => t,
        None => (n.uid, n.gid, def_mode),
    };
    let attr = Attr {
        ino: cg,
        mode: S_IFREG | mode,
        nlink: 1,
        uid,
        gid,
        rdev: 0,
        size: 0,
        blocks: 0,
        blksize: 4096,
        atime: 0,
        mtime: 0,
        ctime: 0,
    };
    crate::perm::check(&attr, vfs::MAY_WRITE)
}

fn lowest_common_cg(h: &Hierarchy, a: u64, b: u64) -> u64 {
    let mut ancs_a = Vec::new();
    h.collect_ancestors(a, &mut ancs_a);
    let mut cur = b;
    let mut step: usize = 0;
    while step < CG_MAX_DEPTH
        decreases CG_MAX_DEPTH - step,
    {
        if vec_contains_u64(&ancs_a, cur) {
            return cur;
        }
        if cur == 0 {
            break;
        }
        let Some(n) = h.nodes.get(&cur) else { break };
        cur = n.parent;
        step += 1;
    }
    0
}

pub(crate) fn check_cgroup_clone_perm(dst_cg: u64) -> Result<()> {
    if crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Ok(());
    }
    let cur_pid = match crate::process::current_process() {
        Some(p) => p.pid,
        None => return Err(ESRCH),
    };
    let def_mode = match control_default_mode(1u8) {
        Some(m) => m,
        None => 0o644,
    };
    let mut cg_g = CG_STATE.lock_irqsave();
    ensure_state(&mut *cg_g);
    let Some(ref st) = *cg_g else { return Err(ENOENT) };
    let src_cg = match st.v2.pid_to_cg.get(&cur_pid) {
        Some(&c) => c,
        None => 0,
    };
    let lca = lowest_common_cg(&st.v2, src_cg, dst_cg);
    check_cg_write_attr(&st.v2, dst_cg, 1u8, def_mode)?;
    check_cg_write_attr(&st.v2, lca, 1u8, def_mode)?;
    Ok(())
}

impl FileSystem for CgroupFs {
    fn name(&self) -> &'static str {
        if self.is_v1 { "cgroup" } else { "cgroup2" }
    }

    fn sb_id(&self) -> usize {
        self.sb_id
    }

    fn root(&self) -> Ino {
        enc_dir(0)
    }

    fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
        let (cg, kind) = dec_ino(dir).ok_or(ENOENT)?;
        if kind != 0 {
            return Err(ENOTDIR);
        }
        let matched = if self.is_v1 && self.noprefix && (self.subsys_mask & CTRL_CPUSET) != 0 {
            match noprefix_cpuset_kind(name) {
                Some(k) => Some(k),
                None => control_find_by_name(name, self.is_v1, self.subsys_mask),
            }
        } else {
            control_find_by_name(name, self.is_v1, self.subsys_mask)
        };
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref st) = *cg_g else { return Err(ENOENT) };
        let h = if self.hier_id == 0 {
            &st.v2
        } else {
            st.v1_hiers.get(&self.hier_id).ok_or(ENOENT)?
        };
        let n = h.nodes.get(&cg).ok_or(ENOENT)?;
        if vfs::vops::str_eq(name, ".") {
            Ok(dir)
        } else if vfs::vops::str_eq(name, "..") {
            if n.parent <= CG_MAX_ID { Ok(enc_dir(n.parent)) } else { Err(ENOENT) }
        } else {
            let name_k = String::from(name);
            if let Some(&ch) = n.children.get(&name_k) {
                return if ch <= CG_MAX_ID { Ok(enc_dir(ch)) } else { Err(ENOENT) };
            }
            if let Some(k) = matched {
                if k == 24 && cg != 0 {
                    return Err(ENOENT);
                }
                return Ok(enc_file(cg, k));
            }
            Err(ENOENT)
        }
    }

    fn getattr(&self, ino: Ino) -> Result<Attr> {
        let (cg, kind) = dec_ino(ino).ok_or(ENOENT)?;
        if kind == 0 {
            let mut cg_g = CG_STATE.lock_irqsave();
            ensure_state(&mut *cg_g);
            let Some(ref st) = *cg_g else { return Err(ENOENT) };
            let h = if self.hier_id == 0 {
                &st.v2
            } else {
                st.v1_hiers.get(&self.hier_id).ok_or(ENOENT)?
            };
            let n = h.nodes.get(&cg).ok_or(ENOENT)?;
            return Ok(Attr {
                ino,
                mode: S_IFDIR | n.mode,
                nlink: 2u32.saturating_add(if n.children.len() <= u32::MAX as usize { n.children.len() as u32 } else { u32::MAX }),
                uid: n.uid,
                gid: n.gid,
                rdev: 0,
                size: 0,
                blocks: 0,
                blksize: 4096,
                atime: 0,
                mtime: 0,
                ctime: 0,
            });
        }
        let default_mode = control_default_mode(kind).ok_or(ENOENT)?;
        if is_mem_control_kind(kind) {
            drain_all_memcg_stocks();
        }
        let (uid, gid, mode) = {
            let mut cg_g = CG_STATE.lock_irqsave();
            ensure_state(&mut *cg_g);
            let Some(ref st) = *cg_g else { return Err(ENOENT) };
            let h = if self.hier_id == 0 {
                &st.v2
            } else {
                st.v1_hiers.get(&self.hier_id).ok_or(ENOENT)?
            };
            let n = h.nodes.get(&cg).ok_or(ENOENT)?;
            match n.file_attr.get(&kind) {
                Some(&t) => t,
                None => (n.uid, n.gid, default_mode),
            }
        };
        let data_len = if default_mode == 0o200 {
            0
        } else {
            self.read_control_resolved(cg, kind)?.len()
        };
        Ok(Attr {
            ino,
            mode: S_IFREG | mode,
            nlink: 1,
            uid,
            gid,
            rdev: 0,
            size: data_len as u64,
            blocks: 0,
            blksize: 4096,
            atime: 0,
            mtime: 0,
            ctime: 0,
        })
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize> {
        let (cg, kind) = dec_ino(ino).ok_or(ENOENT)?;
        if kind == 0 {
            return Err(EISDIR);
        }
        if is_mem_control_kind(kind) {
            drain_all_memcg_stocks();
        }
        let data = self.read_control_resolved(cg, kind)?;
        if off >= data.len() as u64 {
            return Ok(0);
        }
        let start = off as usize;
        let avail = data.len() - start;
        let k = if buf.len() < avail { buf.len() } else { avail };
        if k > 0 {
            vfs::vops::slice_copy_from_slice(&mut buf[..k], &data[start..start + k]);
        }
        Ok(k)
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn write(&self, ino: Ino, _off: u64, buf: &[u8]) -> Result<usize> {
        let (cg, kind) = dec_ino(ino).ok_or(ENOENT)?;
        if kind == 0 {
            return Err(EISDIR);
        }
        if !vfs::vops::is_valid_utf8(buf) {
            return Err(EINVAL);
        }
        let s = vfs::vops::bytes_trim(buf);
        let mut kill_pids: Vec<u32> = Vec::new();
        let mut notify_cgs: Vec<u64> = Vec::new();
        let mut freeze_updates: Vec<(u32, bool)> = Vec::new();
        let mut uclamp_sync_cgs: Vec<(u64, u32)> = Vec::new();
        let mut uclamp_move_pid: Option<(u64, u32)> = None;
        let mut resolved_pid_tid: Option<(u32, u32, Vec<u32>)> = None;
        if kind == 1 || kind == 2 || kind == 21 {
            let raw_pid = vfs::vops::parse_u64_dec(s).ok_or(EINVAL)?;
            if raw_pid > (u32::MAX as u64) {
                return Err(EINVAL);
            }
            if kind == 1 {
                let target_id = if raw_pid == 0 {
                    crate::process::current_process().ok_or(EINVAL)?.pid
                } else {
                    crate::nsproxy::host_pid_for_current(raw_pid as u32).ok_or(ESRCH)?
                };
                let proc_arc = match crate::process::find_process(target_id) {
                    Some(p) => p,
                    None => {
                        let tids = crate::process::TIDS.lock_irqsave();
                        match tids.get(&target_id) {
                            Some(t) => t.process.clone(),
                            None => return Err(ESRCH),
                        }
                    }
                };
                let move_pid = proc_arc.pid;
                let mut clear_tids: Vec<u32> = Vec::new();
                {
                    let thsg = proc_arc.threads.lock_irqsave();
                    let ths = thsg.borrow();
                    let tlen = ths.len();
                    let mut ti: usize = 0;
                    while ti < tlen
                        invariant
                            0 <= ti <= tlen,
                            tlen == ths@.len(),
                        decreases tlen - ti,
                    {
                        clear_tids.push(ths[ti].tid);
                        ti += 1;
                    }
                }
                resolved_pid_tid = Some((move_pid, 0u32, clear_tids));
            } else {
                let (move_pid, move_tid) = if raw_pid == 0 {
                    let p = crate::process::current_process().ok_or(EINVAL)?;
                    let t = crate::process::current_thread().ok_or(EINVAL)?;
                    (p.pid, t.tid)
                } else {
                    let host_id = crate::nsproxy::host_pid_for_current(raw_pid as u32).ok_or(ESRCH)?;
                    let tid_proc = {
                        let tids = crate::process::TIDS.lock_irqsave();
                        match tids.get(&host_id) {
                            Some(t) => Some(t.process.pid),
                            None => None,
                        }
                    };
                    if let Some(ppid) = tid_proc {
                        (ppid, host_id)
                    } else if let Some(p) = crate::process::find_process(host_id) {
                        (p.pid, p.pid)
                    } else {
                        return Err(ESRCH);
                    }
                };
                resolved_pid_tid = Some((move_pid, move_tid, Vec::new()));
            }
        }
        let mut migrate_creds: Option<(crate::perm::Cred, crate::perm::Cred, bool)> = None;
        if let Some((ref move_pid, _, _)) = resolved_pid_tid {
            let has_sys_admin = crate::perm::has(crate::perm::CAP_SYS_ADMIN);
            if !has_sys_admin {
                let has_sys_nice = crate::perm::has(crate::perm::CAP_SYS_NICE);
                let caller = crate::perm::current();
                let tp = crate::process::find_process(*move_pid).ok_or(ESRCH)?;
                let tc = tp.cred();
                migrate_creds = Some((caller, tc, has_sys_nice));
            }
        }
        let hid = self.hier_id;
        {
            let mut cg_g = CG_STATE.lock_irqsave();
            ensure_state(&mut *cg_g);
            let Some(ref mut st) = *cg_g else { return Err(ENOENT) };
            let contains = if hid == 0 {
                st.v2.nodes.contains_key(&cg)
            } else {
                match st.v1_hiers.get(&hid) {
                    Some(h) => h.nodes.contains_key(&cg),
                    None => return Err(ENOENT),
                }
            };
            if !contains {
                return Err(ENOENT);
            }
            if let Some((caller, tc, has_sys_nice)) = migrate_creds {
                let (pid, _, _) = resolved_pid_tid.as_ref().ok_or(EINVAL)?;
                if caller.userns != tc.userns
                    || (!has_sys_nice
                        && caller.euid != tc.uid
                        && caller.euid != tc.suid
                        && caller.fsuid != tc.uid)
                {
                    return Err(EACCES);
                }
                let def_mode = match control_default_mode(kind) {
                    Some(m) => m,
                    None => 0o644,
                };
                let h_ro = if hid == 0 {
                    &st.v2
                } else {
                    st.v1_hiers.get(&hid).ok_or(ENOENT)?
                };
                check_cg_write_attr(h_ro, cg, kind, def_mode)?;
                if !has_sys_nice {
                    let src_cg = match h_ro.pid_to_cg.get(pid) {
                        Some(&c) => c,
                        None => 0,
                    };
                    let lca = lowest_common_cg(h_ro, src_cg, cg);
                    check_cg_write_attr(h_ro, src_cg, kind, def_mode)?;
                    check_cg_write_attr(h_ro, lca, kind, def_mode)?;
                }
            }
            match kind {
                1 | 2 | 21 => {
                    let (pid, move_tid, clear_tids) = resolved_pid_tid.ok_or(EINVAL)?;
                    if (kind == 2 || kind == 21) && move_tid != 0 && move_tid != pid {
                        let h = if hid == 0 {
                            &mut st.v2
                        } else {
                            st.v1_hiers.get_mut(&hid).ok_or(ENOENT)?
                        };
                        h.tid_to_cg.insert(move_tid, cg);
                    } else {
                        let anon = if hid == 0 {
                            match st.proc_anon.get(&pid) {
                                Some(&v) => v,
                                None => 0,
                            }
                        } else {
                            0
                        };
                        let h = if hid == 0 {
                            &mut st.v2
                        } else {
                            st.v1_hiers.get_mut(&hid).ok_or(ENOENT)?
                        };
                        h.tid_to_cg.remove(&pid);
                        if kind == 1 {
                            let mut cti: usize = 0;
                            while cti < clear_tids.len()
                                invariant 0 <= cti <= clear_tids@.len(),
                                decreases clear_tids@.len() - cti,
                            {
                                h.tid_to_cg.remove(&clear_tids[cti]);
                                cti += 1;
                            }
                        }
                        if let Some(old) = h.track_pid_insert(pid, cg) {
                            if old != cg {
                                if anon > 0 {
                                    hier_move_pid_charge(h, old, cg, anon);
                                }
                                h.add_subtree_pids(old, -1, &mut notify_cgs, hid == 0);
                                h.add_subtree_pids(cg, 1, &mut notify_cgs, hid == 0);
                            }
                        } else {
                            if anon > 0 {
                                hier_move_pid_charge(h, 0, cg, anon);
                            }
                            h.add_subtree_pids(cg, 1, &mut notify_cgs, hid == 0);
                        }
                        let mut ancs = Vec::new();
                        h.collect_ancestors(cg, &mut ancs);
                        hier_refresh_peaks(h, &ancs);
                        if FROZEN_COUNT.load_relaxed() > 0 {
                            freeze_updates.push((pid, state_is_pid_frozen(st, pid)));
                        } else {
                            freeze_updates.push((pid, false));
                        }
                        if hid == 0 {
                            uclamp_move_pid = Some((cg, pid));
                        }
                    }
                }
                4 => {
                    let h = if hid == 0 {
                        &mut st.v2
                    } else {
                        st.v1_hiers.get_mut(&hid).ok_or(ENOENT)?
                    };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    let toks = split_ws_ranges(s);
                    let mut ti: usize = 0;
                    while ti < toks.len()
                        invariant
                            0 <= ti <= toks@.len(),
                            forall|k: int| 0 <= k < toks@.len() ==> (#[trigger] toks@[k]).0 <= toks@[k].1 && toks@[k].1 <= s@.len(),
                        decreases toks@.len() - ti,
                    {
                        proof {
                            assert(toks@[ti as int].0 <= toks@[ti as int].1 && toks@[ti as int].1 <= s@.len());
                        }
                        let (ts, te) = toks[ti];
                        let tok = &s[ts..te];
                        if !tok.is_empty() && tok[0] == b'+' {
                            let cname_b = &tok[1..];
                            if !is_valid_cgroup_ctrl(cname_b, true) {
                                return Err(ENOENT);
                            }
                            let cname = vfs::vops::bytes_slice_to_utf8_string(cname_b)?;
                            if !vec_contains_str(&n.subtree_control, cname.as_str()) {
                                n.subtree_control.push(cname);
                            }
                        } else if !tok.is_empty() && tok[0] == b'-' {
                            let cname = vfs::vops::bytes_slice_to_utf8_string(&tok[1..])?;
                            remove_str_matching(&mut n.subtree_control, cname.as_str());
                        } else {
                            return Err(EINVAL);
                        }
                        ti += 1;
                    }
                }
                8 => {
                    if parse_bool_flag(buf)? {
                        let h = if hid == 0 {
                            &mut st.v2
                        } else {
                            st.v1_hiers.get_mut(&hid).ok_or(ENOENT)?
                        };
                        let mut stack: Vec<u64> = Vec::new();
                        stack.push(cg);
                        while stack.len() > 0
                        {
                            let Some(cur) = stack.pop() else { break };
                            let mut pit = h.pid_to_cg.iter();
                            while let Some((&p, &c)) = pit.next()
                            {
                                if c == cur {
                                    kill_pids.push(p);
                                }
                            }
                            if let Some(n) = h.nodes.get(&cur) {
                                let mut cit = n.children.iter();
                                while let Some((_, &ch)) = cit.next()
                                {
                                    stack.push(ch);
                                }
                            }
                        }
                    }
                }
                9 => {
                    let f = parse_bool_flag(buf)?;
                    let h = if hid == 0 {
                        &mut st.v2
                    } else {
                        st.v1_hiers.get_mut(&hid).ok_or(ENOENT)?
                    };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    let was = n.frozen;
                    n.frozen = f;
                    if !was && f {
                        let _ = FROZEN_COUNT.fetch_add(1);
                    } else if was && !f {
                        let _ = FROZEN_COUNT.fetch_sub(1);
                    }
                    if was != f {
                        n.events_gen = n.events_gen.wrapping_add(1);
                    }
                    if hid == 0 {
                        notify_cgs.push(cg);
                    }
                    if was != f {
                        collect_subtree_freeze_updates(st, hid, cg, &mut freeze_updates);
                    }
                }
                10 | 26 | 31 | 36 => {
                    let max_bytes = if kind != 10 && vfs::vops::bytes_eq(s, b"-1") {
                        None
                    } else {
                        parse_cgroup_max_limit(buf)?
                    };
                    let delta = {
                        let h = if hid == 0 {
                            &mut st.v2
                        } else {
                            st.v1_hiers.get_mut(&hid).ok_or(ENOENT)?
                        };
                        let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                        let was_some = n.memory_max_bytes.is_some();
                        n.memory_max_bytes = max_bytes;
                        if hid == 0 {
                            mem_limit_count_delta(was_some, max_bytes.is_some())
                        } else {
                            0
                        }
                    };
                    if hid == 0 {
                        if max_bytes.is_some() {
                            flush_fast_anon_into_v2(&mut st.v2);
                        }
                        if delta > 0 {
                            MEM_LIMIT_COUNT.fetch_add(1);
                        } else if delta < 0 {
                            MEM_LIMIT_COUNT.fetch_sub(1);
                        }
                        rebuild_mem_limit_bits(&st.v2);
                    }
                }
                12 => {
                    let lim = parse_cgroup_max_limit(buf)?;
                    if hid == 0 {
                        flush_fast_anon_into_v2(&mut st.v2);
                    }
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.memory_high_bytes = lim;
                    if hid == 0 {
                        if lim.is_some() {
                            MEM_SLOW_PATH.store(true);
                        }
                        rebuild_mem_limit_bits(&st.v2);
                    }
                }
                13 => {
                    let lim = parse_cgroup_max_limit(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.memory_low_bytes = lim;
                }
                14 => {
                    let line = bytes_to_clean_line(s)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.memory_min = line;
                }
                15 => {
                    let line = bytes_to_clean_line(s)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.swap_max = line;
                }
                16 => {
                    let lim = parse_cgroup_max_limit(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    let was_some = n.pids_max_val.is_some();
                    n.pids_max_val = lim;
                    if hid == 0 {
                        let d = mem_limit_count_delta(was_some, lim.is_some());
                        if d > 0 {
                            PIDS_LIMIT_COUNT.fetch_add(1);
                        } else if d < 0 {
                            PIDS_LIMIT_COUNT.fetch_sub(1);
                        }
                    }
                }
                18 => {
                    let w = parse_cpu_weight(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpu_weight_val = w;
                    if hid == 0 {
                        set_cg_cpu_weight_fast(cg, w);
                    }
                }
                19 => {
                    let (q, p) = parse_cpu_max(buf)?;
                    {
                        let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                        let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                        n.cpu_max_quota_us = q;
                        n.cpu_max_period_us = p;
                        n.cpu_period_start_ns = 0;
                        n.cpu_period_usage_ns = 0;
                        n.cpu_throttled_in_period = false;
                    }
                    if hid == 0 {
                        rebuild_cpu_quota_bits(&st.v2);
                    } else if q.is_some() {
                        CPU_QUOTA_ACTIVE.store(true);
                        CG_CPU_QUOTA_OVERFLOW.store(true);
                    }
                }
                22 => {
                    let fl = parse_bool_flag(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.clone_children = fl;
                }
                23 => {
                    let fl = parse_bool_flag(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.notify_on_release = fl;
                }
                24 => {
                    if cg != 0 {
                        return Err(ENOENT);
                    }
                    let line = bytes_to_clean_line(s)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.release_agent = line;
                }
                29 => {
                    let fl = parse_bool_flag(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.memory_use_hierarchy = fl;
                }
                40 => {
                    let q = if vfs::vops::bytes_eq(s, b"-1") {
                        None
                    } else {
                        let v = vfs::vops::parse_u64_dec(s).ok_or(EINVAL)?;
                        if v == 0 {
                            return Err(EINVAL);
                        }
                        Some(v)
                    };
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpu_max_quota_us = q;
                    if q.is_some() {
                        CPU_QUOTA_ACTIVE.store(true);
                    }
                }
                41 => {
                    let p = vfs::vops::parse_u64_dec(s).ok_or(EINVAL)?;
                    if p < CPU_PERIOD_MIN_US || p > CPU_PERIOD_MAX_US {
                        return Err(EINVAL);
                    }
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpu_max_period_us = p;
                }
                42 | 48 => {
                    let sh = vfs::vops::parse_u64_dec(s).ok_or(EINVAL)?;
                    let raw_w = sh.saturating_mul(100) / 1024;
                    let w = if raw_w < (CPU_WEIGHT_MIN as u64) {
                        CPU_WEIGHT_MIN
                    } else if raw_w > (CPU_WEIGHT_MAX as u64) {
                        CPU_WEIGHT_MAX
                    } else {
                        raw_w as u32
                    };
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpu_weight_val = w;
                    if hid == 0 {
                        set_cg_cpu_weight_fast(cg, w);
                    }
                }
                43 => {
                    if vfs::vops::bytes_eq(s, b"0") {
                        let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                        h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpu_usage_ns = 0;
                    } else {
                        return Err(EINVAL);
                    }
                }
                46 => {
                    let (maj, min, rb, wb, ri, wi) = parse_io_max_line(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.io_max_rules.insert((maj, min), (rb, wb, ri, wi));
                    if rb.is_some() || wb.is_some() || ri.is_some() || wi.is_some() {
                        IO_MAX_ACTIVE.store(true);
                    }
                    st.io_throttle_buckets.remove(&(cg, maj, min, false));
                    st.io_throttle_buckets.remove(&(cg, maj, min, true));
                }
                50 => {
                    let ncpus = crate::smp::online_mask().max(1);
                    let max_cpu = highest_cpu_bit(ncpus);
                    let m = parse_cpuset_list(buf, max_cpu)?;
                    if hid != 0 || cg != 0 || m != ncpus {
                        CPUSET_CUSTOM.store(true);
                    }
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpuset_cpus_mask = m;
                }
                51 => {
                    let m = parse_cpuset_list(buf, 0)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpuset_mems_mask = m;
                }
                56 => {
                    let fl = parse_bool_flag(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.cpuset_mem_migrate = fl;
                }
                57 => {
                    let frz = if vfs::vops::bytes_eq(s, b"FROZEN") {
                        true
                    } else if vfs::vops::bytes_eq(s, b"THAWED") {
                        false
                    } else {
                        return Err(EINVAL);
                    };
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    let was = n.frozen;
                    n.frozen = frz;
                    if !was && frz {
                        let _ = FROZEN_COUNT.fetch_add(1);
                    } else if was && !frz {
                        let _ = FROZEN_COUNT.fetch_sub(1);
                    }
                    if was != frz {
                        collect_subtree_freeze_updates(st, hid, cg, &mut freeze_updates);
                    }
                }
                60 | 61 => {
                    let rule = parse_device_rule(s)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    n.devices_ops.push((kind == 60, rule.0, rule.1, rule.2, rule.3));
                    n.devices_rules = format_device_ops(&n.devices_ops);
                    if kind == 61 {
                        DEVICES_RESTRICTED.store(true);
                    }
                }
                63 | 66 => {
                    let max_b = if kind == 66 && vfs::vops::bytes_eq(s, b"-1") {
                        None
                    } else {
                        parse_cgroup_max_limit(buf)?
                    };
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.hugetlb_max_bytes = max_b;
                }
                73 => {
                    let lim = if vfs::vops::bytes_eq(s, b"-1") {
                        None
                    } else {
                        parse_cgroup_max_limit(buf)?
                    };
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.memory_soft_limit_bytes = lim;
                }
                74 => {
                    let _v = vfs::vops::parse_u64_dec(s).ok_or(EINVAL)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    n.memory_peak_bytes = n.charged_bytes;
                }
                75 | 76 | 77 | 78 => {
                    let (maj, min, rate) = parse_blkio_throttle_line(s)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
                    let prev = match n.io_max_rules.get(&(maj, min)) {
                        Some(&x) => x,
                        None => (None, None, None, None),
                    };
                    let val = if rate == 0 { None } else { Some(rate) };
                    let next = if kind == 75 {
                        (val, prev.1, prev.2, prev.3)
                    } else if kind == 76 {
                        (prev.0, val, prev.2, prev.3)
                    } else if kind == 77 {
                        (prev.0, prev.1, val, prev.3)
                    } else {
                        (prev.0, prev.1, prev.2, val)
                    };
                    n.io_max_rules.insert((maj, min), next);
                    if next.0.is_some() || next.1.is_some() || next.2.is_some() || next.3.is_some() {
                        IO_MAX_ACTIVE.store(true);
                    }
                }
                79 | 80 | 81 => {
                    let _ = crate::psi::parse_psi_trigger(buf, true)?;
                }
                82 => {
                    let v = crate::sched::parse_cgroup_uclamp(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.uclamp_min = v;
                    if hid == 0 {
                        let mut stack: Vec<u64> = Vec::new();
                        stack.push(cg);
                        while stack.len() > 0 {
                            let Some(cur_cg) = stack.pop() else { break };
                            let mut pit = h.pid_to_cg.iter();
                            while let Some((&p, &pc)) = pit.next() {
                                if pc == cur_cg {
                                    uclamp_sync_cgs.push((cur_cg, p));
                                }
                            }
                            if let Some(node) = h.nodes.get(&cur_cg) {
                                let mut cit = node.children.iter();
                                while let Some((_, &ch)) = cit.next() {
                                    stack.push(ch);
                                }
                            }
                        }
                        rebuild_uclamp_bits(h);
                    }
                }
                83 => {
                    let v = crate::sched::parse_cgroup_uclamp(buf)?;
                    let h = if hid == 0 { &mut st.v2 } else { st.v1_hiers.get_mut(&hid).ok_or(ENOENT)? };
                    h.nodes.get_mut(&cg).ok_or(ENOENT)?.uclamp_max = v;
                    if hid == 0 {
                        let mut stack: Vec<u64> = Vec::new();
                        stack.push(cg);
                        while stack.len() > 0 {
                            let Some(cur_cg) = stack.pop() else { break };
                            let mut pit = h.pid_to_cg.iter();
                            while let Some((&p, &pc)) = pit.next() {
                                if pc == cur_cg {
                                    uclamp_sync_cgs.push((cur_cg, p));
                                }
                            }
                            if let Some(node) = h.nodes.get(&cur_cg) {
                                let mut cit = node.children.iter();
                                while let Some((_, &ch)) = cit.next() {
                                    stack.push(ch);
                                }
                            }
                        }
                        rebuild_uclamp_bits(h);
                    }
                }
                _ => return Err(EACCES),
            }
        }
        if !freeze_updates.is_empty() {
            apply_freeze_updates(freeze_updates.as_slice());
        }
        notify_events(notify_cgs.as_slice());
        if let Some((mc, mp)) = uclamp_move_pid {
            if let Some(p) = crate::process::find_process(mp) {
                p.cg_v2_raw.store_relaxed(mc);
            }
            pid_cg_cache_set(mp, mc);
            uclamp_sync_cgs.push((mc, mp));
        }
        let mut ui: usize = 0;
        while ui < uclamp_sync_cgs.len()
            decreases uclamp_sync_cgs.len() - ui,
        {
            let (sync_cg, sync_pid) = uclamp_sync_cgs[ui];
            if let Some(p) = crate::process::find_process(sync_pid) {
                let ths = p.threads.lock_irqsave().clone();
                let mut ti: usize = 0;
                while ti < ths.len()
                    decreases ths.len() - ti,
                {
                    let th = &ths[ti];
                    if let Some(k) = th.task_get() {
                        crate::sched::set_task_uclamp(&k, th.uclamp_min.load(), th.uclamp_max.load(), sync_cg);
                    }
                    ti += 1;
                }
            }
            ui += 1;
        }
        let mut ki: usize = 0;
        while ki < kill_pids.len()
            decreases kill_pids.len() - ki,
        {
            if let Some(p) = crate::process::find_process(kill_pids[ki]) {
                crate::signal::send_process(&p, crate::signal::SIGKILL);
            }
            ki += 1;
        }
        Ok(buf.len())
    }

    fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> {
        let (cg, kind) = dec_ino(dir).ok_or(ENOENT)?;
        if kind != 0 {
            return Err(ENOTDIR);
        }
        if cg > CG_MAX_ID {
            return Err(ENOENT);
        }
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref st) = *cg_g else { return Err(ENOENT) };
        let h = if self.hier_id == 0 {
            &st.v2
        } else {
            st.v1_hiers.get(&self.hier_id).ok_or(ENOENT)?
        };
        let n = h.nodes.get(&cg).ok_or(ENOENT)?;
        let mut out: Vec<DirEntry> = Vec::new();
        out.push(DirEntry { name: String::from("."), ino: dir, dtype: dtype_of(S_IFDIR) });
        let parent_ino = if n.parent <= CG_MAX_ID { enc_dir(n.parent) } else { enc_dir(0) };
        out.push(DirEntry { name: String::from(".."), ino: parent_ino, dtype: dtype_of(S_IFDIR) });
        let ch_ents = vfs::vops::btree_entries(&n.children);
        let mut chi: usize = 0;
        while chi < ch_ents.len()
            invariant 0 <= chi <= ch_ents@.len(),
            decreases ch_ents@.len() - chi,
        {
            let ch = ch_ents[chi].1;
            if ch <= CG_MAX_ID {
                out.push(DirEntry { name: ch_ents[chi].0.clone(), ino: enc_dir(ch), dtype: dtype_of(S_IFDIR) });
            }
            chi += 1;
        }
        let mut ci: usize = 0;
        while ci < CONTROLS.len()
            invariant
                0 <= ci <= CONTROLS.len(),
                cg <= CG_MAX_ID,
            decreases CONTROLS.len() - ci,
        {
            let (cname, k, _, vis) = CONTROLS[ci];
            ci += 1;
            if k == 24 && cg != 0 {
                continue;
            }
            let show = if self.is_v1 {
                (vis & VIS_V1_BASE) != 0 || (vis & self.subsys_mask) != 0
            } else {
                (vis & VIS_V2) != 0
            };
            if show {
                let disp = if self.is_v1 && self.noprefix && (self.subsys_mask & CTRL_CPUSET) != 0 {
                    strip_cpuset_prefix(cname)
                } else {
                    cname
                };
                out.push(DirEntry {
                    name: String::from(disp),
                    ino: enc_file(cg, k),
                    dtype: dtype_of(S_IFREG),
                });
            }
        }
        Ok(out)
    }

    fn create(&self, _dir: Ino, _name: &str, _mode: u32, _rdev: u32) -> Result<Ino> {
        Err(EPERM)
    }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> Result<Ino> {
        if !is_valid_cgroup_name(name.as_bytes()) {
            return Err(EINVAL);
        }
        let (cg, kind) = dec_ino(dir).ok_or(ENOENT)?;
        if kind != 0 {
            return Err(ENOTDIR);
        }
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Err(ENOENT) };
        let h = if self.hier_id == 0 {
            &mut st.v2
        } else {
            st.v1_hiers.get_mut(&self.hier_id).ok_or(ENOENT)?
        };
        if !h.nodes.contains_key(&cg) {
            return Err(ENOENT);
        }
        let parent_path = h.path_of(cg);
        let child_path = if vfs::vops::str_eq(parent_path.as_str(), "/") {
            let mut s = String::from("/");
            s.push_str(name);
            s
        } else {
            let mut s = parent_path;
            s.push('/');
            s.push_str(name);
            s
        };
        validate_cgroup2_path(child_path.as_str().as_bytes())?;
        let p = h.nodes.get(&cg).ok_or(ENOENT)?;
        let name_k = String::from(name);
        if p.children.contains_key(&name_k)
            || control_name_exists(name)
            || (self.is_v1
                && self.noprefix
                && (self.subsys_mask & CTRL_CPUSET) != 0
                && noprefix_cpuset_kind(name).is_some())
        {
            return Err(EEXIST);
        }
        if h.next_id > CG_MAX_ID {
            return Err(ENOSPC);
        }
        let clone_children = p.clone_children;
        let use_hier = p.memory_use_hierarchy;
        let p_cpus = if self.is_v1 && clone_children { p.cpuset_cpus_mask } else { 0 };
        let p_mems = if self.is_v1 && clone_children { p.cpuset_mems_mask } else { 0 };
        let p_dev_ops = p.devices_ops.clone();
        let p_dev_rules = p.devices_rules.clone();
        let p_bpf_types = p.bpf_types;
        let id = h.next_id;
        h.next_id += 1;
        let mut child_node = default_cg_node(cg, String::from(name), mode & 0o777, p_cpus, p_mems, clone_children, use_hier);
        child_node.devices_ops = p_dev_ops;
        child_node.devices_rules = p_dev_rules;
        child_node.bpf_types = p_bpf_types;
        h.nodes.insert(id, child_node);
        h.nodes.get_mut(&cg).ok_or(ENOENT)?.children.insert(String::from(name), id);
        if !self.is_v1 && p_bpf_types != 0 {
            #[verifier::truncate]
            let bidx = (id as usize) & 511usize;
            proof {
                assert((((id as usize) & 511usize) < 512usize)) by (bit_vector);
            }
            let _ = CGROUP_BPF_TYPE_BUCKETS[bidx].fetch_or(p_bpf_types);
        }
        if !self.is_v1 && CPU_QUOTA_ACTIVE.load_relaxed() && ancestor_has_cpu_quota(h, cg) {
            set_cg_fast_bit(&CG_CPU_QUOTA_BITS, &CG_CPU_QUOTA_OVERFLOW, id);
        }
        if !self.is_v1 && (MEM_LIMIT_COUNT.load_relaxed() > 0 || MEM_SLOW_PATH.load_relaxed()) && ancestor_has_mem_limit(h, cg) {
            set_cg_fast_bit(&CG_MEM_LIMIT_BITS, &CG_MEM_LIMIT_OVERFLOW, id);
        }
        if !self.is_v1 && UCLAMP_ACTIVE.load_relaxed() && ancestor_has_uclamp(h, cg) {
            set_cg_fast_bit(&CG_UCLAMP_BITS, &CG_UCLAMP_OVERFLOW, id);
        }
        IO_MULTI_CG.store(true);
        if self.is_v1 && (self.subsys_mask & CTRL_CPUSET) != 0 {
            CPUSET_CUSTOM.store(true);
        }
        Ok(enc_dir(id))
    }

    fn unlink(&self, _dir: Ino, _name: &str) -> Result<()> {
        Err(EPERM)
    }

    fn rmdir(&self, dir: Ino, name: &str) -> Result<()> {
        let (cg, kind) = dec_ino(dir).ok_or(ENOENT)?;
        if kind != 0 {
            return Err(ENOTDIR);
        }
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Err(ENOENT) };
        let h = if self.hier_id == 0 {
            &mut st.v2
        } else {
            st.v1_hiers.get_mut(&self.hier_id).ok_or(ENOENT)?
        };
        let name_k = String::from(name);
        let ch = match h.nodes.get(&cg) {
            Some(n) => match n.children.get(&name_k) {
                Some(&c) => c,
                None => return Err(ENOENT),
            },
            None => return Err(ENOENT),
        };
        let node = h.nodes.get(&ch).ok_or(ENOENT)?;
        if !node.children.is_empty() || node.pid_count > 0 {
            return Err(EBUSY);
        }
        let _ = h.nodes.get_mut(&cg).ok_or(ENOENT)?.children.remove(&name_k);
        let removed = h.nodes.remove(&ch);
        if let Some(ref rn) = removed {
            if rn.frozen {
                let _ = FROZEN_COUNT.fetch_sub(1);
            }
        }
        if self.hier_id == 0 {
            clear_cg_fast_bit(&CG_CPU_QUOTA_BITS, ch);
            clear_cg_fast_bit(&CG_MEM_LIMIT_BITS, ch);
            clear_cg_fast_bit(&CG_UCLAMP_BITS, ch);
            if let Some(rn) = removed {
                if rn.memory_max_bytes.is_some() {
                    MEM_LIMIT_COUNT.fetch_sub(1);
                }
                if rn.pids_max_val.is_some() {
                    PIDS_LIMIT_COUNT.fetch_sub(1);
                }
                if (MEM_LIMIT_COUNT.load_relaxed() > 0 || MEM_SLOW_PATH.load_relaxed())
                    && (rn.memory_max_bytes.is_some()
                        || rn.memory_high_bytes.is_some()
                        || ((ch as usize) >= CG_FAST_BITS_CAP && CG_MEM_LIMIT_OVERFLOW.load_relaxed()))
                {
                    rebuild_mem_limit_bits(&st.v2);
                }
                if UCLAMP_ACTIVE.load_relaxed()
                    && (rn.uclamp_min > 0
                        || rn.uclamp_max < crate::sched::UCLAMP_MAX_VAL
                        || ((ch as usize) >= CG_FAST_BITS_CAP && CG_UCLAMP_OVERFLOW.load_relaxed()))
                {
                    rebuild_uclamp_bits(&st.v2);
                }
                if CPU_QUOTA_ACTIVE.load_relaxed()
                    && (rn.cpu_max_quota_us.is_some()
                        || ((ch as usize) >= CG_FAST_BITS_CAP && CG_CPU_QUOTA_OVERFLOW.load_relaxed()))
                {
                    rebuild_cpu_quota_bits(&st.v2);
                }
            }
        }
        Ok(())
    }

    fn rename(&self, _odir: Ino, _oname: &str, _ndir: Ino, _nname: &str) -> Result<()> {
        Err(EPERM)
    }

    fn symlink(&self, _dir: Ino, _name: &str, _target: &str) -> Result<Ino> {
        Err(EPERM)
    }

    fn readlink(&self, _ino: Ino) -> Result<String> {
        Err(EINVAL)
    }

    fn link(&self, _ino: Ino, _dir: Ino, _name: &str) -> Result<()> {
        Err(EPERM)
    }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> Result<()> {
        let (cg, kind) = dec_ino(ino).ok_or(ENOENT)?;
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return Err(ENOENT) };
        let h = if self.hier_id == 0 {
            &mut st.v2
        } else {
            st.v1_hiers.get_mut(&self.hier_id).ok_or(ENOENT)?
        };
        let n = h.nodes.get_mut(&cg).ok_or(ENOENT)?;
        if kind == 0 {
            if let Some(u) = a.uid {
                n.uid = u;
            }
            if let Some(g) = a.gid {
                n.gid = g;
            }
            if let Some(m) = a.mode {
                n.mode = m & 0o777;
            }
        } else {
            let def = match control_default_mode(kind) {
                Some(m) => m,
                None => 0o644,
            };
            let cur = match n.file_attr.get(&kind) {
                Some(&t) => t,
                None => (n.uid, n.gid, def),
            };
            let nu = match a.uid { Some(u) => u, None => cur.0 };
            let ng = match a.gid { Some(g) => g, None => cur.1 };
            let nm = match a.mode { Some(m) => m & 0o777, None => cur.2 };
            n.file_attr.insert(kind, (nu, ng, nm));
        }
        Ok(())
    }

    fn statfs(&self) -> StatFs {
        StatFs {
            fs_type: if self.is_v1 { CGROUP1_SUPER_MAGIC } else { CGROUP2_SUPER_MAGIC },
            bsize: 4096,
            blocks: 0,
            bfree: 0,
            files: 0,
            ffree: 0,
            namelen: 255,
        }
    }
}

impl CgroupFs {
    fn read_control_resolved(&self, cg: u64, kind: u8) -> Result<Vec<u8>> {
        if kind == 79 || kind == 80 || kind == 81 {
            let res = if kind == 79 {
                crate::psi::PsiResource::Cpu
            } else if kind == 80 {
                crate::psi::PsiResource::Memory
            } else {
                crate::psi::PsiResource::Io
            };
            let s = crate::psi::format_group(res, cg);
            return Ok(vfs::vops::vec_from_slice(s.as_str().as_bytes()));
        }
        if kind == 5 || kind == 57 {
            let (has_live, eff_frozen, pids) = {
                let mut cg_g = CG_STATE.lock_irqsave();
                ensure_state(&mut *cg_g);
                let Some(ref st) = *cg_g else { return Err(ENOENT) };
                let h = if self.hier_id == 0 {
                    &st.v2
                } else {
                    st.v1_hiers.get(&self.hier_id).ok_or(ENOENT)?
                };
                if !h.nodes.contains_key(&cg) {
                    return Err(ENOENT);
                }
                let ts = h.tree_stats(cg);
                let eff_frozen = hier_cg_frozen(h, cg);
                let mut pids: Vec<u32> = Vec::new();
                if eff_frozen {
                    collect_subtree_pids(h, cg, &mut pids);
                }
                (ts.has_live, eff_frozen, pids)
            };
            let all_stopped = if eff_frozen {
                all_pids_stopped(pids.as_slice())
            } else {
                false
            };
            let s = if kind == 5 {
                let mut out = String::new();
                push_kv_u64(&mut out, "populated ", if has_live { 1 } else { 0 });
                push_kv_u64(&mut out, "frozen ", if eff_frozen && all_stopped { 1 } else { 0 });
                out
            } else if !eff_frozen {
                String::from("THAWED\n")
            } else if all_stopped {
                String::from("FROZEN\n")
            } else {
                String::from("FREEZING\n")
            };
            return Ok(vfs::vops::vec_from_slice(s.as_str().as_bytes()));
        }
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref st) = *cg_g else { return Err(ENOENT) };
        read_control(st, self, cg, kind)
    }

    fn drop_inner(&mut self) {
        if !self.is_v1 {
            return;
        }
        let mut cg_g = CG_STATE.lock_irqsave();
        ensure_state(&mut *cg_g);
        let Some(ref mut st) = *cg_g else { return };
        let remove_lbl = if let Some(h) = st.v1_hiers.get_mut(&self.hier_id) {
            h.refs = h.refs.saturating_sub(1);
            if h.refs == 0 {
                Some(h.subsys_label.clone())
            } else {
                None
            }
        } else {
            None
        };
        if let Some(lbl) = remove_lbl {
            let _ = st.v1_hiers.remove(&self.hier_id);
            let mut rm_keys: Vec<String> = Vec::new();
            let m_ents = vfs::vops::btree_entries(&st.v1_mounts);
            let mut mei: usize = 0;
            while mei < m_ents.len()
                invariant 0 <= mei <= m_ents@.len(),
                decreases m_ents@.len() - mei,
            {
                if vfs::vops::str_eq(m_ents[mei].1.as_str(), lbl.as_str()) {
                    rm_keys.push(m_ents[mei].0.clone());
                }
                mei += 1;
            }
            let mut ri: usize = 0;
            while ri < rm_keys.len()
                invariant
                    0 <= ri <= rm_keys@.len(),
                decreases rm_keys@.len() - ri,
            {
                let _ = st.v1_mounts.remove(&rm_keys[ri]);
                ri += 1;
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for CgroupFs {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

} // verus!
