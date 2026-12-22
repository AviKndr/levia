// SPDX-License-Identifier: Apache-2.0
//! Runtime Pressure Stall Information (PSI) accumulators and EPOLLPRI triggers.
extern crate alloc;

pub use image_mm_sched::psi::*;

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::EPERM;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

const PSI_PERIOD_NS: u64 = 2_000_000_000;
const PSI_MAX_TRIGGERS: usize = 256;

#[derive(Clone, Copy)]
struct PsiAcc {
    some_total_ns: u64,
    full_total_ns: u64,
    some_avgs: [u64; 3],
    full_avgs: [u64; 3],
    last_decay_ns: u64,
    period_some_ns: u64,
    period_full_ns: u64,
}

impl PsiAcc {
    const fn empty(now_ns: u64) -> (s: Self)
        ensures
            s.some_total_ns == 0 && s.full_total_ns == 0 && s.last_decay_ns == now_ns,
    {
        PsiAcc {
            some_total_ns: 0,
            full_total_ns: 0,
            some_avgs: [0, 0, 0],
            full_avgs: [0, 0, 0],
            last_decay_ns: now_ns,
            period_some_ns: 0,
            period_full_ns: 0,
        }
    }
}

pub struct PsiTriggerState {
    pub res: PsiResource,
    pub cg_id: u64,
    pub trigger: SpinLock<Option<PsiTrigger>>,
    pub window_start_ns: AtomicU64Cell,
    pub last_base_us: AtomicU64Cell,
    pub last_report_ns: AtomicU64Cell,
    pub triggered: AtomicBoolCell,
    pub edge_gen: AtomicU64Cell,
    pub hub: crate::anon::PollHub,
}

impl PsiTriggerState {
    pub fn new(res: PsiResource, cg_id: u64) -> Self {
        PsiTriggerState {
            res,
            cg_id,
            trigger: SpinLock::new(&PSI_TRIG_CLASS, None),
            window_start_ns: AtomicU64Cell::new(0),
            last_base_us: AtomicU64Cell::new(0),
            last_report_ns: AtomicU64Cell::new(0),
            triggered: AtomicBoolCell::new(false),
            edge_gen: AtomicU64Cell::new(0),
            hub: crate::anon::PollHub::new(),
        }
    }

    pub fn write_trigger(self_sh: &Shared<Self>, raw: &[u8]) -> Result<usize, i32> {
        let is_root = self_sh.cg_id == 0;
        if is_root && !crate::perm::has(crate::perm::CAP_SYS_RESOURCE) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
            let _ = parse_psi_trigger(raw, true)?;
            return Err(EPERM);
        }
        let trig = parse_psi_trigger(raw, true)?;
        let now = crate::time::now_ns();
        let cur_us = total_us_for(self_sh.res, self_sh.cg_id, trig.full);
        *self_sh.trigger.lock_irqsave() = Some(trig);
        self_sh.window_start_ns.store(now);
        self_sh.last_base_us.store(cur_us);
        self_sh.last_report_ns.store(0);
        self_sh.triggered.store(false);
        register_trigger_watch(self_sh);
        Ok(raw.len())
    }

    pub fn poll_pri(&self, consume: bool) -> u16 {
        let trig_opt = *self.trigger.lock_irqsave();
        let Some(trig) = trig_opt else {
            return 0;
        };
        if self.triggered.load_relaxed() {
            if consume {
                self.triggered.store(false);
            }
            return crate::syscall::POLLPRI;
        }
        let now = crate::time::now_ns();
        let cur_us = total_us_for(self.res, self.cg_id, trig.full);
        let base_us = self.last_base_us.load_relaxed();
        let w_start = self.window_start_ns.load_relaxed();
        let w_ns = trig.window_us.saturating_mul(1000u64);
        if now.saturating_sub(w_start) >= w_ns {
            let growth = cur_us.saturating_sub(base_us);
            self.window_start_ns.store(now);
            self.last_base_us.store(cur_us);
            if growth >= trig.stall_us {
                if !consume {
                    self.triggered.store(true);
                }
                self.last_report_ns.store(now);
                return crate::syscall::POLLPRI;
            }
            return 0;
        }
        if cur_us.saturating_sub(base_us) >= trig.stall_us {
            let last_rep = self.last_report_ns.load_relaxed();
            if now.saturating_sub(last_rep) >= w_ns {
                self.last_base_us.store(cur_us);
                self.window_start_ns.store(now);
                self.last_report_ns.store(now);
                if !consume {
                    self.triggered.store(true);
                }
                return crate::syscall::POLLPRI;
            }
        }
        0
    }
}

exec static PSI_STATE_CLASS: LockClass = LockClass::new("psi_state");
exec static PSI_TRIG_CLASS: LockClass = LockClass::new("psi_trig");
exec static PSI_WATCH_CLASS: LockClass = LockClass::new("psi_watches");

exec static PSI_STATE: SpinLock<BTreeMap<(u8, u64), PsiAcc>> = SpinLock::new(&PSI_STATE_CLASS, BTreeMap::new());
exec static PSI_WATCHES: SpinLock<Vec<WeakShared<PsiTriggerState>>> = SpinLock::new(&PSI_WATCH_CLASS, Vec::new());
pub exec static PSI_HAS_WATCHES: AtomicBoolCell = AtomicBoolCell::new(false);

exec static PROC_CPU_INO: AtomicU64Cell = AtomicU64Cell::new(0);
exec static PROC_MEM_INO: AtomicU64Cell = AtomicU64Cell::new(0);
exec static PROC_IO_INO: AtomicU64Cell = AtomicU64Cell::new(0);

const fn res_code(res: PsiResource) -> (r: u8)
    ensures
        r <= 2,
{
    match res {
        PsiResource::Cpu => 0,
        PsiResource::Memory => 1,
        PsiResource::Io => 2,
    }
}

pub fn register_proc_inos(cpu_ino: u64, mem_ino: u64, io_ino: u64) {
    PROC_CPU_INO.store(cpu_ino);
    PROC_MEM_INO.store(mem_ino);
    PROC_IO_INO.store(io_ino);
}

pub fn open_psi_for_inode(fs_name: &str, ino: u64) -> Option<Shared<PsiTriggerState>> {
    if vfs::vops::str_eq(fs_name, "proc") {
        let res = if ino != 0 && ino == PROC_CPU_INO.load_relaxed() {
            PsiResource::Cpu
        } else if ino != 0 && ino == PROC_MEM_INO.load_relaxed() {
            PsiResource::Memory
        } else if ino != 0 && ino == PROC_IO_INO.load_relaxed() {
            PsiResource::Io
        } else {
            return None;
        };
        return Some(Shared::new(PsiTriggerState::new(res, 0)));
    }
    if vfs::vops::str_eq(fs_name, "cgroup2") {
        if let Some((cg_id, res)) = crate::cgroup::psi_kind_of_ino(ino) {
            return Some(Shared::new(PsiTriggerState::new(res, cg_id)));
        }
    }
    None
}

fn register_trigger_watch(st: &Shared<PsiTriggerState>) {
    let mut wg = PSI_WATCHES.lock_irqsave();
    let ptr = Shared::id(st);
    let mut kept: Vec<WeakShared<PsiTriggerState>> = Vec::new();
    let mut found = false;
    {
        let wgv = &*wg;
        let wn = wgv.len();
        let mut i: usize = 0;
        while i < wn
            invariant 0 <= i <= wn, wn == wgv@.len(),
            decreases wn - i,
        {
            if let Some(a) = wgv[i].upgrade() {
                if Shared::id(&a) == ptr {
                    found = true;
                }
                kept.push(wgv[i].clone());
            }
            i += 1;
        }
    }
    if !found && kept.len() < PSI_MAX_TRIGGERS {
        kept.push(Shared::downgrade(st));
    }
    *wg = kept;
    PSI_HAS_WATCHES.store(!(&*wg).is_empty());
}

fn decay_acc(acc: &mut PsiAcc, now_ns: u64) {
    let elapsed = now_ns.saturating_sub(acc.last_decay_ns);
    if elapsed < PSI_PERIOD_NS {
        return;
    }
    let periods = elapsed / PSI_PERIOD_NS;
    let total_window_ns = periods.saturating_mul(PSI_PERIOD_NS);
    let some_pct = if total_window_ns > 0 {
        let p = acc.period_some_ns.saturating_mul(100) / PSI_PERIOD_NS;
        if p > 100 { 100 } else { p }
    } else {
        0
    };
    let full_pct = if total_window_ns > 0 {
        let p = acc.period_full_ns.saturating_mul(100) / PSI_PERIOD_NS;
        if p > 100 { 100 } else { p }
    } else {
        0
    };
    acc.some_avgs = calc_load_n(acc.some_avgs, some_pct, 1);
    acc.full_avgs = calc_load_n(acc.full_avgs, full_pct, 1);
    if periods > 1 {
        acc.some_avgs = calc_load_n(acc.some_avgs, 0, periods - 1);
        acc.full_avgs = calc_load_n(acc.full_avgs, 0, periods - 1);
    }
    acc.period_some_ns = 0;
    acc.period_full_ns = 0;
    acc.last_decay_ns = acc.last_decay_ns.saturating_add(total_window_ns);
}

fn update_acc_key(map: &mut BTreeMap<(u8, u64), PsiAcc>, key: (u8, u64), some_ns: u64, full_ns: u64, now_ns: u64) {
    let mut acc = match map.get(&key) {
        Some(&a) => a,
        None => PsiAcc::empty(now_ns),
    };
    decay_acc(&mut acc, now_ns);
    acc.some_total_ns = acc.some_total_ns.saturating_add(some_ns);
    acc.full_total_ns = acc.full_total_ns.saturating_add(full_ns);
    acc.period_some_ns = acc.period_some_ns.saturating_add(some_ns);
    acc.period_full_ns = acc.period_full_ns.saturating_add(full_ns);
    map.insert(key, acc);
}

fn total_us_raw(res: PsiResource, cg_id: u64, full: bool) -> u64 {
    let g = PSI_STATE.lock_irqsave();
    let Some(acc) = g.get(&(res_code(res), cg_id)) else {
        return 0;
    };
    if full { acc.full_total_ns / 1000 } else { acc.some_total_ns / 1000 }
}

pub fn total_us_for(res: PsiResource, cg_id: u64, full: bool) -> u64 {
    if matches!(res, PsiResource::Cpu) {
        let pend = crate::sched::take_cpu_stall_pending_ns();
        if pend > 0 {
            record_stall_ns(PsiResource::Cpu, 0, pend, 0);
        }
    }
    total_us_raw(res, cg_id, full)
}

/// Tasks waiting for memory now, and since when the time at least one of them
/// waited has not been counted yet.
struct MemStall {
    tasks: u32,
    since_ns: u64,
}

impl MemStall {
    fn enter(&mut self, now_ns: u64)
        ensures
            old(self).tasks < u32::MAX ==> final(self).tasks == old(self).tasks + 1,
            old(self).tasks > 0 ==> final(self).since_ns == old(self).since_ns,
            old(self).tasks == 0 ==> final(self).since_ns == now_ns,
    {
        if self.tasks == 0 {
            self.since_ns = now_ns;
        }
        self.tasks = self.tasks.saturating_add(1);
    }

    /// The time to count: overlapping waits count once.
    fn leave(&mut self, now_ns: u64) -> (span_ns: u64)
        ensures
            old(self).tasks > 0 ==> final(self).tasks == old(self).tasks - 1,
            span_ns <= now_ns,
            old(self).tasks > 0 && now_ns >= old(self).since_ns ==> old(self).since_ns + span_ns == now_ns && final(self).since_ns == now_ns,
    {
        if self.tasks == 0 {
            return 0;
        }
        self.tasks -= 1;
        let span = now_ns.saturating_sub(self.since_ns);
        if now_ns > self.since_ns {
            self.since_ns = now_ns;
        }
        span
    }
}

exec static MEM_STALL_CLASS: LockClass = LockClass::new("psi_memstall");
exec static MEM_STALL: SpinLock<MemStall> = SpinLock::new(&MEM_STALL_CLASS, MemStall { tasks: 0, since_ns: 0 });

/// The current task begins to wait for memory (Linux's psi_memstall_enter()).
pub fn memstall_enter() {
    let now = crate::time::now_ns();
    MEM_STALL.lock_irqsave().enter(now);
}

/// Ends what memstall_enter() began. The time counts as "full" when no other
/// task runs or waits to run as it ends.
pub fn memstall_leave() {
    let now = crate::time::now_ns();
    let span = MEM_STALL.lock_irqsave().leave(now);
    let full = if crate::sched::others_runnable() { 0 } else { span };
    record_stall_ns(PsiResource::Memory, crate::cgroup::current_v2_id(), span, full);
}

pub fn record_stall_ns(res: PsiResource, cg_id: u64, some_ns: u64, full_ns: u64) {
    if some_ns == 0 && full_ns == 0 {
        return;
    }
    let now = crate::time::now_ns();
    let rc = res_code(res);
    {
        let mut g = PSI_STATE.lock_irqsave();
        update_acc_key(&mut *g, (rc, 0), some_ns, full_ns, now);
        if cg_id != 0 {
            update_acc_key(&mut *g, (rc, cg_id), some_ns, full_ns, now);
        }
    }
    if !PSI_HAS_WATCHES.load_relaxed() {
        return;
    }
    let mut active: Vec<Shared<PsiTriggerState>> = Vec::new();
    {
        let mut wg = PSI_WATCHES.lock_irqsave();
        let mut kept: Vec<WeakShared<PsiTriggerState>> = Vec::new();
        {
            let wgv = &*wg;
            let wn = wgv.len();
            let mut i: usize = 0;
            while i < wn
                invariant 0 <= i <= wn, wn == wgv@.len(),
                decreases wn - i,
            {
                if let Some(a) = wgv[i].upgrade() {
                    if res_code(a.res) == rc && (a.cg_id == 0 || a.cg_id == cg_id) {
                        active.push(a);
                    }
                    kept.push(wgv[i].clone());
                }
                i += 1;
            }
        }
        *wg = kept;
        PSI_HAS_WATCHES.store(!(&*wg).is_empty());
    }
    let mut ai: usize = 0;
    while ai < active.len()
        invariant 0 <= ai <= active@.len(),
        decreases active@.len() - ai,
    {
        let st = &active[ai];
        let trig_opt = *st.trigger.lock_irqsave();
        if let Some(trig) = trig_opt {
            let cur_us = total_us_raw(st.res, st.cg_id, trig.full);
            let w_ns = trig.window_us.saturating_mul(1000u64);
            // Only what was lost within one window counts, and it is reported once.
            if now.saturating_sub(st.window_start_ns.load_relaxed()) >= w_ns {
                let this_us = if trig.full { full_ns / 1000 } else { some_ns / 1000 };
                st.window_start_ns.store(now);
                st.last_base_us.store(cur_us.saturating_sub(this_us));
            }
            let base_us = st.last_base_us.load_relaxed();
            if cur_us.saturating_sub(base_us) >= trig.stall_us
                && now.saturating_sub(st.last_report_ns.load_relaxed()) >= w_ns
            {
                st.last_base_us.store(cur_us);
                st.last_report_ns.store(now);
                st.triggered.store(true);
                let _ = st.edge_gen.fetch_add(1);
                st.hub.notify();
            }
        }
        ai += 1;
    }
}

pub fn format_group(res: PsiResource, cg_id: u64) -> String {
    if matches!(res, PsiResource::Cpu) {
        let pend = crate::sched::take_cpu_stall_pending_ns();
        if pend > 0 {
            record_stall_ns(PsiResource::Cpu, 0, pend, 0);
        }
    }
    let now = crate::time::now_ns();
    let key = (res_code(res), cg_id);
    let mut g = PSI_STATE.lock_irqsave();
    let mut acc = match g.get(&key) {
        Some(&a) => a,
        None => PsiAcc::empty(now),
    };
    decay_acc(&mut acc, now);
    g.insert(key, acc);
    let some_c = [
        fixed_to_centipct(acc.some_avgs[0]),
        fixed_to_centipct(acc.some_avgs[1]),
        fixed_to_centipct(acc.some_avgs[2]),
    ];
    let full_c = [
        fixed_to_centipct(acc.full_avgs[0]),
        fixed_to_centipct(acc.full_avgs[1]),
        fixed_to_centipct(acc.full_avgs[2]),
    ];
    let include_full = cg_id != 0 || !matches!(res, PsiResource::Cpu) || true;
    format_psi_text(
        include_full,
        some_c,
        acc.some_total_ns / 1000,
        full_c,
        acc.full_total_ns / 1000,
    )
}

pub fn format_proc(res: PsiResource) -> String {
    format_group(res, 0)
}

pub fn write_proc_trigger(res: PsiResource, raw: &[u8]) -> Result<usize, i32> {
    let _ = parse_psi_trigger(raw, true)?;
    let _ = res;
    if !crate::perm::has(crate::perm::CAP_SYS_RESOURCE) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EPERM);
    }
    Ok(raw.len())
}

} // verus!
