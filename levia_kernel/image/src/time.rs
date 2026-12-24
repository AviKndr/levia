// SPDX-License-Identifier: Apache-2.0
//! Time: the clocksource, jiffies, the per-CPU tick, and hrtimers.
//! Compare drivers/clocksource/arm_arch_timer.c, kernel/time/timekeeping.c,
//! kernel/time/tick-common.c and kernel/time/hrtimer.c.
//!
//! The clocksource is the virtual counter, `arch_sys_counter` as the C names
//! it: one `mrs`, monotonic, the same on every CPU. Nanoseconds are computed
//! exactly with a 128-bit multiply rather than the C's mult/shift pair, which
//! trades a few cycles for no rounding analysis.
//!
//! Each CPU has one clock event -- its virtual timer -- programmed one-shot
//! for the earlier of its next tick and its earliest hrtimer. The tick is
//! periodic at HZ = 250, as the C kernel is configured; CPU 0's tick advances
//! jiffies (the C's tick_do_timer_cpu). NO_HZ_IDLE, which stops the tick on
//! an idle CPU, is left out: it is a power optimisation, and nothing in M4's
//! exit depends on it.
extern crate alloc;
use crate::percpu::{this_cpu, PerCpu, MAX_CPUS};
use crate::sched::{self, box_task_closure, Task, TaskClosure};
use alloc::boxed::Box;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI64Cell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::WeakShared;
use sync::spin::SpinLock;
pub use crate::clock::{
    boot_cnt, calc_mult, cnt_to_ns, counter, freq, now_ns, ns_to_cnt, vdso_base, BOOT_CNT,
    CLOCKSOURCE, FREQ, HZ, MULT, NSEC_PER_SEC,
};
#[cfg(verus_keep_ghost)]
use crate::clock::USEC_PER_SEC;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[allow(dead_code)]
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Timespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

#[allow(dead_code)]
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Timeval {
    pub tv_sec: i64,
    pub tv_usec: i64,
}

#[allow(dead_code)]
#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Itimerspec {
    pub it_interval: Timespec,
    pub it_value: Timespec,
}

pub open spec fn spec_valid_timespec(ts: Timespec) -> bool {
    0i64 <= ts.tv_nsec && ts.tv_nsec < (NSEC_PER_SEC as i64)
}

pub open spec fn spec_valid_timeval(tv: Timeval) -> bool {
    0i64 <= tv.tv_usec && tv.tv_usec < (USEC_PER_SEC as i64)
}

pub open spec fn spec_timespec_ns_int(ts: Timespec) -> int {
    (ts.tv_sec as int) * (NSEC_PER_SEC as int) + (ts.tv_nsec as int)
}

pub open spec fn spec_timeval_us_int(tv: Timeval) -> int {
    (tv.tv_sec as int) * (USEC_PER_SEC as int) + (tv.tv_usec as int)
}

#[allow(dead_code)]
pub fn normalize_timespec(sec: i64, nsec: i64) -> (res: Option<Timespec>)
    ensures
        res.is_some() ==> ({
            let ts = res.unwrap();
            spec_valid_timespec(ts)
                && spec_timespec_ns_int(ts)
                    == (sec as int) * (NSEC_PER_SEC as int) + (nsec as int)
        }),
{
    let n: i128 = NSEC_PER_SEC as i128;
    let ns128: i128 = nsec as i128;
    let (extra, rem) = if ns128 >= 0 {
        (ns128 / n, ns128 % n)
    } else {
        let neg = -ns128;
        let q = neg / n;
        let r = neg % n;
        if r == 0 {
            (-q, 0)
        } else {
            (-q - 1, n - r)
        }
    };
    let tot_sec: i128 = (sec as i128) + extra;
    proof {
        assert(0 <= rem && rem < n);
        assert((extra as int) * (n as int) + (rem as int) == (ns128 as int));
        assert((tot_sec as int) * (n as int) + (rem as int)
            == (sec as int) * (n as int) + (nsec as int)) by (nonlinear_arith)
            requires
                (tot_sec as int) == (sec as int) + (extra as int),
                (extra as int) * (n as int) + (rem as int) == (nsec as int);
    }
    if tot_sec < (i64::MIN as i128) || tot_sec > (i64::MAX as i128) {
        None
    } else {
        Some(Timespec {
            tv_sec: tot_sec as i64,
            tv_nsec: rem as i64,
        })
    }
}

pub const fn itimerspec_next_expiry_sat(
    now_ns: u64,
    expiry_ns: u64,
    interval_ns: u64,
) -> (res: (u64, u64))
    ensures
        interval_ns == 0u64 ==> (res.0 == 0u64 && res.1 == 0u64),
        (interval_ns > 0u64 && now_ns < expiry_ns) ==> (res.0 == expiry_ns && res.1 == 0u64),
        (interval_ns > 0u64 && now_ns >= expiry_ns) ==> ({
            let next_exp = res.0;
            let missed = res.1;
            (missed as int) == ((now_ns - expiry_ns) as int) / (interval_ns as int)
                && next_exp >= expiry_ns
                && (((expiry_ns as int) + ((missed as int) + 1) * (interval_ns as int)) <= (u64::MAX as int)
                    ==> (next_exp > now_ns && next_exp - now_ns <= interval_ns))
        }),
{
    if interval_ns == 0 {
        return (0, 0);
    }
    if now_ns < expiry_ns {
        return (expiry_ns, 0);
    }
    let elapsed = now_ns - expiry_ns;
    let missed = elapsed / interval_ns;
    let steps = missed.saturating_add(1);
    let advance = steps.saturating_mul(interval_ns);
    let next_exp = expiry_ns.saturating_add(advance);
    proof {
        let m = missed as int;
        let iv = interval_ns as int;
        let el = elapsed as int;
        let r = el % iv;
        assert(0 <= r && r < iv && el == m * iv + r) by (nonlinear_arith)
            requires iv > 0, el >= 0, m == el / iv, r == el % iv;
        if (expiry_ns as int) + (m + 1) * iv <= (u64::MAX as int) {
            assert(m < (u64::MAX as int) && (m + 1) * iv <= (u64::MAX as int)) by (nonlinear_arith)
                requires
                    iv >= 1,
                    m >= 0,
                    (expiry_ns as int) >= 0,
                    (expiry_ns as int) + (m + 1) * iv <= (u64::MAX as int);
            assert((steps as int) == m + 1);
            assert((advance as int) == (m + 1) * iv);
            assert((next_exp as int) == (expiry_ns as int) + (m + 1) * iv);
            assert((next_exp as int) - (now_ns as int) == iv - r) by (nonlinear_arith)
                requires
                    el == (now_ns as int) - (expiry_ns as int),
                    el == m * iv + r,
                    (next_exp as int) == (expiry_ns as int) + (m + 1) * iv;
        }
    }
    (next_exp, missed)
}

pub const fn tick_period_safe(freq: u64) -> (p: u64)
    ensures
        p >= 1u64,
        freq >= HZ ==> p == freq / HZ,
        freq < HZ ==> p == 1u64,
{
    let raw = freq / HZ;
    if raw == 0 { 1 } else { raw }
}

pub const fn next_tick_step(now: u64, next_tick: u64, period: u64) -> (res: (u64, u64))
    requires
        period > 0u64,
        now >= next_tick,
    ensures
        ({
            let (new_next, missed) = res;
            (missed as int) == ((now - next_tick) as int) / (period as int)
                && (((next_tick as int) + ((missed as int) + 1) * (period as int)) <= (u64::MAX as int)
                    ==> (new_next > now && new_next - now <= period))
        }),
{
    itimerspec_next_expiry_sat(now, next_tick, period)
}

#[repr(C, align(128))]
struct RealtimeCoarseCache {
    sec: AtomicU64Cell,
    ns: AtomicU64Cell,
    packed: AtomicU64Cell,
}

exec static REALTIME_BASE: AtomicU64Cell = AtomicU64Cell::new(0);
exec static REALTIME_BASE_SET: AtomicBoolCell = AtomicBoolCell::new(false);
exec static RT_COARSE: RealtimeCoarseCache = RealtimeCoarseCache {
    sec: AtomicU64Cell::new(0),
    ns: AtomicU64Cell::new(0),
    packed: AtomicU64Cell::new(0),
};
exec static REALTIME_INIT_CLASS: LockClass = LockClass::new("realtime_init");
exec static REALTIME_INIT_LOCK: SpinLock<()> = SpinLock::new(&REALTIME_INIT_CLASS, ());

#[cfg_attr(not(verus_keep_ghost), inline)]
fn pack_realtime_coarse(ns: u64) -> u64 {
    let sec = ns / 1_000_000_000;
    let rem = (ns % 1_000_000_000) as u32;
    let q = (rem / 4_000_000u32) * 4_000_000u32;
    if sec != 0 && sec < (1u64 << 34) {
        (sec << 30) | (q as u64)
    } else {
        0
    }
}

/// CLOCK_REALTIME less CLOCK_MONOTONIC (the wall clock's offset).
pub fn realtime_base() -> u64 {
    if REALTIME_BASE_SET.load_relaxed() {
        return REALTIME_BASE.load_relaxed();
    }
    // from the RTC at first use -- but only once there is one: the vDSO's
    // first update comes before the probe, and must not fix the clock at 1970
    if !crate::rtc::present() {
        return crate::rtc::real_seconds().saturating_mul(1_000_000_000).wrapping_sub(now_ns());
    }
    let _g = REALTIME_INIT_LOCK.lock_irqsave();
    if REALTIME_BASE_SET.load() {
        return REALTIME_BASE.load();
    }
    let sec = crate::rtc::real_seconds();
    let b = sec.saturating_mul(1_000_000_000).wrapping_sub(now_ns());
    REALTIME_BASE.store(b);
    if sec != 0 {
        RT_COARSE.sec.store(sec);
    }
    let ns0 = sec.saturating_mul(1_000_000_000);
    RT_COARSE.ns.store_relaxed(ns0);
    RT_COARSE.packed.store_relaxed(pack_realtime_coarse(ns0));
    REALTIME_BASE_SET.store(true);
    b
}

pub exec static JIFFIES: AtomicU64Cell = AtomicU64Cell::new(0);

pub fn jiffies() -> u64 {
    let j = JIFFIES.load();
    let tick_ns = 1_000_000_000u64 / (HZ as u64);
    let from_cnt = if tick_ns > 0 { now_ns() / tick_ns } else { 0 };
    if from_cnt > j { from_cnt } else { j }
}

/// Verified range-timer coalescing: picks an expiry inside `[soft, soft + slack_ticks]`,
/// preferring an already-pending timer in range, or snapping to a `slack_ticks` epoch
/// grid when `align_grid` is true (background timerslack >= 1 ms).
pub fn coalesce_expiry_ticks(
    soft: u64,
    slack_ticks: u64,
    align_grid: bool,
    existing_in_range: Option<u64>,
) -> (res: u64)
    ensures
        soft <= res,
        res <= soft.saturating_add(slack_ticks),
{
    let hard = soft.saturating_add(slack_ticks);
    if slack_ticks == 0 {
        return soft;
    }
    if let Some(ex) = existing_in_range {
        if ex >= soft && ex <= hard {
            return ex;
        }
    }
    if align_grid {
        let rem = soft % slack_ticks;
        if rem == 0 {
            soft
        } else {
            let aligned = soft.saturating_add(slack_ticks - rem);
            if aligned <= hard { aligned } else { hard }
        }
    } else {
        soft
    }
}

fn find_timer_in_range(q: &Vec<Timer>, soft: u64, hard: u64) -> (res: Option<u64>)
    ensures
        res.is_none() || (soft <= res.unwrap() && res.unwrap() <= hard),
{
    let mut best: Option<u64> = None;
    let mut i: usize = 0;
    while i < q.len()
        invariant
            0 <= i <= q@.len(),
            best.is_none() || (soft <= best.unwrap() && best.unwrap() <= hard),
        decreases q@.len() - i,
    {
        let exp = q[i].expires;
        if exp >= soft && exp <= hard {
            best = match best {
                Some(b) => if exp < b { Some(exp) } else { Some(b) },
                None => Some(exp),
            };
        }
        i += 1;
    }
    best
}

pub fn current_timerslack_ns() -> u64 {
    let cur = sched::current();
    let pol = sched::policy_base(cur.policy.load_relaxed());
    if pol == sched::SCHED_FIFO || pol == sched::SCHED_RR || pol == sched::SCHED_DEADLINE {
        return 0;
    }
    match crate::process::current_process() {
        Some(p) => p.timerslack_ns.load_relaxed(),
        None => 0,
    }
}

/// What an hrtimer does when it fires.
pub enum Action {
    Wake(Arc<Task>),
    Call(Box<dyn TaskClosure>),
    TimerFd(WeakShared<crate::anon::TimerFdCore>, u64, u32),
    #[allow(dead_code)]
    Empty,
}

impl Action {
    pub fn call<F: FnOnce() + Send + 'static>(f: F) -> (out: Self)
        requires
            f.requires(()),
    {
        Action::Call(box_task_closure(f))
    }
}

struct Timer {
    expires: u64, // counter value
    seq: u64,
    action: Action,
}

fn timer_less(a_exp: u64, a_seq: u64, b_exp: u64, b_seq: u64) -> (less: bool)
    ensures
        less ==> a_exp <= b_exp,
        a_exp == b_exp ==> less == (a_seq < b_seq),
        a_exp != b_exp ==> less == (a_exp < b_exp),
{
    a_exp < b_exp || (a_exp == b_exp && a_seq < b_seq)
}

fn vec_swap_timer(q: &mut Vec<Timer>, i: usize, j: usize)
    requires
        i < old(q)@.len(),
        j < old(q)@.len(),
    ensures
        final(q)@.len() == old(q)@.len(),
{
    #[cfg(verus_keep_ghost)]
    {
        if i != j {
            let mut tmp = Timer { expires: 0, seq: 0, action: Action::Empty };
            q.set_and_swap(i, &mut tmp);
            q.set_and_swap(j, &mut tmp);
            q.set_and_swap(i, &mut tmp);
        }
    }
    #[cfg(not(verus_keep_ghost))]
    {
        q.swap(i, j);
    }
}

fn timer_sift_up(q: &mut Vec<Timer>, start: usize)
    requires
        start < old(q)@.len(),
    ensures
        final(q)@.len() == old(q)@.len(),
{
    let mut i = start;
    while i > 0
        invariant
            i < q@.len(),
            q@.len() == old(q)@.len(),
        decreases i,
    {
        let p = (i - 1) / 2;
        if timer_less(q[i].expires, q[i].seq, q[p].expires, q[p].seq) {
            vec_swap_timer(q, i, p);
            i = p;
        } else {
            break;
        }
    }
}

fn timer_sift_down(q: &mut Vec<Timer>, start: usize)
    requires
        start < old(q)@.len(),
    ensures
        final(q)@.len() == old(q)@.len(),
{
    let n = q.len();
    let mut i = start;
    while i < n
        invariant
            i < n,
            n == q@.len(),
            n == old(q)@.len(),
        decreases n - i,
    {
        if i > (usize::MAX - 1) / 2 {
            break;
        }
        let l = 2 * i + 1;
        if l >= n {
            break;
        }
        let mut best = i;
        if timer_less(q[l].expires, q[l].seq, q[best].expires, q[best].seq) {
            best = l;
        }
        if l + 1 < n {
            let r = l + 1;
            if timer_less(q[r].expires, q[r].seq, q[best].expires, q[best].seq) {
                best = r;
            }
        }
        if best != i {
            vec_swap_timer(q, i, best);
            i = best;
        } else {
            break;
        }
    }
}

fn timer_push_desc(q: &mut Vec<Timer>, item: Timer) {
    let idx = q.len();
    q.push(item);
    timer_sift_up(q, idx);
}

fn timer_peek_expires(q: &Vec<Timer>) -> Option<u64> {
    if q.len() == 0 {
        None
    } else {
        Some(q[0].expires)
    }
}

fn timer_pop_ready(q: &mut Vec<Timer>, now_cnt: u64, seq_limit: u64) -> Option<Timer> {
    let n = q.len();
    if n == 0 {
        return None;
    }
    if q[0].expires <= now_cnt && q[0].seq < seq_limit {
        if n > 1 {
            vec_swap_timer(q, 0, n - 1);
        }
        let out = q.pop();
        if q.len() > 0 {
            timer_sift_down(q, 0);
        }
        out
    } else {
        None
    }
}

fn timer_remove_by_seq(q: &mut Vec<Timer>, seq: u64) -> (bool, bool, u64, Option<Timer>) {
    let n = q.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == q@.len(),
        decreases n - i,
    {
        if q[i].seq == seq {
            let was_head = i == 0;
            let exp = q[i].expires;
            if i + 1 < n {
                vec_swap_timer(q, i, n - 1);
            }
            let popped = q.pop();
            if i < q.len() {
                timer_sift_up(q, i);
                timer_sift_down(q, i);
            }
            return (true, was_head, exp, popped);
        }
        i += 1;
    }
    (false, false, 0, None)
}

const NOHZ_MAX_SLEEP_NS: u64 = 30_000_000;

pub struct CpuTime {
    next_tick: AtomicU64Cell,
    tick_stopped: AtomicBoolCell,
    earliest_timer: AtomicU64Cell,
    armed_cval: AtomicU64Cell,
    need_reprog: AtomicBoolCell,
    local_seq: AtomicU64Cell,
    timers: SpinLock<Vec<Timer>>,
    pub fired: AtomicU64Cell,
    hrtimer_ints: AtomicU64Cell,
    prev_hrtimer_ints: AtomicU64Cell,
    last_hl_check_ns: AtomicU64Cell,
}
exec static TIMERS_CLASS: LockClass = LockClass::new("hrtimer_bases");

const fn new_cpu_time(c: &'static LockClass) -> CpuTime {
    CpuTime {
        next_tick: AtomicU64Cell::new(0),
        tick_stopped: AtomicBoolCell::new(false),
        earliest_timer: AtomicU64Cell::new(u64::MAX),
        armed_cval: AtomicU64Cell::new(0),
        need_reprog: AtomicBoolCell::new(false),
        local_seq: AtomicU64Cell::new(1),
        timers: SpinLock::new(c, Vec::new()),
        fired: AtomicU64Cell::new(0),
        hrtimer_ints: AtomicU64Cell::new(0),
        prev_hrtimer_ints: AtomicU64Cell::new(0),
        last_hl_check_ns: AtomicU64Cell::new(0),
    }
}

pub exec static CPU_TIME: PerCpu<CpuTime> = PerCpu::new(
    new_cpu_time(&TIMERS_CLASS), new_cpu_time(&TIMERS_CLASS),
    new_cpu_time(&TIMERS_CLASS), new_cpu_time(&TIMERS_CLASS),
    new_cpu_time(&TIMERS_CLASS), new_cpu_time(&TIMERS_CLASS),
    new_cpu_time(&TIMERS_CLASS), new_cpu_time(&TIMERS_CLASS),
);

exec static NTP_CLASS: LockClass = LockClass::new("ntp_time");
exec static NTP_STATE: SpinLock<sched::NtpState> = SpinLock::new(&NTP_CLASS, sched::NtpState::new());
exec static NTP_SLEW_NS: AtomicI64Cell = AtomicI64Cell::new(0);
exec static NTP_SLEW_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

exec static WATCHDOG_THRESH: AtomicU32Cell = AtomicU32Cell::new(10);
exec static SOFT_WATCHDOG_ENABLED: AtomicBoolCell = AtomicBoolCell::new(true);
pub exec static HUNG_TASK_TIMEOUT_SECS: AtomicU64Cell = AtomicU64Cell::new(120);
pub exec static HUNG_TASK_COUNT: AtomicU64Cell = AtomicU64Cell::new(0);
exec static SOFT_LOCKUP_COUNT: AtomicU64Cell = AtomicU64Cell::new(0);
exec static HARD_LOCKUP_COUNT: AtomicU64Cell = AtomicU64Cell::new(0);

struct KernelTimerHook;
impl crate::timer::TimerIrqHook for KernelTimerHook {
    fn on_timer_irq(&self) {
        timer_interrupt();
    }
}
exec static KERNEL_TIMER_HOOK: KernelTimerHook = KernelTimerHook;

/// Once, on the boot CPU.
pub fn init() {
    let f = crate::sysreg::read_cntfrq();
    FREQ.store(f);
    MULT.store(calc_mult(f));
    BOOT_CNT.store(counter());
    crate::timer::set_irq_hook(&KERNEL_TIMER_HOOK);
}

/// Each CPU, as it comes up: arm its first tick.
pub fn cpu_start() {
    // arch_counter_set_user_access(): EL0 may read the virtual counter (the
    // vDSO does), plus enable the architectural timer event stream
    // (`EVNTEN=1` bit 2, `EVNTI=4` bits [7:4] -> ~0.5-1.3 us wakeup cadence)
    // so contended `WFE` waiters never stall indefinitely.
    let k = (crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadCntkctlEl1, 0) & !0x2f7u64) | 0x46u64;
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteCntkctlEl1, k);
    let t = CPU_TIME.this();
    t.next_tick.store(counter().saturating_add(tick_period_safe(freq())));
    reprogram();
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteCntvCtlEl0, 1); // ENABLE, IMASK clear
    crate::sysreg::isb();
}

/// And as it goes down.
pub fn cpu_stop() {
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteCntvCtlEl0, 2); // IMASK
    crate::sysreg::isb();
}

fn advance_timekeeper_ticks(cpu: usize, missed: u64, now_cnt: u64, mono_ns: u64) {
    let tk = crate::hotplug::timekeeper();
    let is_tk = cpu == tk;
    if is_tk {
        let slew_active = NTP_SLEW_ACTIVE.load_relaxed();
        if slew_active {
            let mut ntp = NTP_STATE.lock_irqsave();
            let el = mono_ns.saturating_sub(ntp.last_slew_ns);
            if el > 0 {
                let next_ntp = sched::ntp_slew_step(*ntp, el, mono_ns);
                *ntp = next_ntp;
                NTP_SLEW_NS.store(ntp.accum_slew_ns);
            }
        }
        let delta_j = missed.saturating_add(1);
        let _ = JIFFIES.fetch_add(delta_j);
    }
    if REALTIME_BASE_SET.load_relaxed()
        && (is_tk || (tk < MAX_CPUS && CPU_TIME.on(tk).tick_stopped.load_relaxed()))
    {
        let rns = realtime_base()
            .wrapping_add(mono_ns)
            .wrapping_add(NTP_SLEW_NS.load() as u64);
        RT_COARSE.ns.store_relaxed(rns);
        RT_COARSE.packed.store_relaxed(pack_realtime_coarse(rns));
        let rs = rns / 1_000_000_000;
        if rs != RT_COARSE.sec.load_relaxed() {
            RT_COARSE.sec.store(rs);
        }
    }
    // update_vsyscall() runs at every timekeeping update, so the vDSO's
    // coarse clocks are at most a tick old. b102 updated the page every 32
    // ticks, and only on the timekeeper, and CLOCK_REALTIME_COARSE read up to
    // 122 ms behind CLOCK_REALTIME (p85.c; stock: 7 ms). glibc's time() reads
    // it: across a 3 s wait it counted 2 s in 12 of 66 trials started 10 to
    // 110 ms after a second boundary (p86.c; stock and b103: none), which
    // pidfd_test's whole-second checks would fail on. While the
    // timekeeper's tick is stopped a ticking CPU keeps the page current, as
    // it does RT_COARSE; vdso::update() never moves it backwards.
    if is_tk || (tk < MAX_CPUS && CPU_TIME.on(tk).tick_stopped.load_relaxed()) {
        crate::vdso::update(now_cnt);
    }
}

/// Program the CPU's timer for its earliest event (respecting `NO_HZ_IDLE` tick stop).
/// Lock-free: reads cached per-CPU `earliest_timer` updated under `timers` lock.
pub fn reprogram() {
    let t = CPU_TIME.this();
    let mut next = if t.tick_stopped.load_relaxed() {
        counter().saturating_add(ns_to_cnt(NOHZ_MAX_SLEEP_NS).max(1))
    } else {
        t.next_tick.load()
    };
    let exp = t.earliest_timer.load_relaxed();
    if exp < next {
        next = exp;
    }
    if t.armed_cval.load_relaxed() == next {
        return;
    }
    t.armed_cval.store_relaxed(next);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteCntvCvalEl0, next);
    crate::sysreg::isb();
}

pub fn reprogram_if_needed() {
    if CPU_TIME.this().need_reprog.swap(false) {
        reprogram();
    }
}

/// `tick_nohz_idle_enter()`: called from `sched::idle_loop()` with IRQs masked.
/// Stops the periodic 250 Hz tick on this idle CPU and arms `CNTV_CVAL_EL0` only
/// for the earliest pending hrtimer (or `NOHZ_MAX_SLEEP_NS`).
pub fn tick_nohz_idle_enter() -> bool {
    if !sched::STARTED.load_relaxed() || crate::rcu::has_callbacks() {
        return false;
    }
    let t = CPU_TIME.this();
    t.tick_stopped.store(true);
    crate::obs::record_nohz_stop();
    reprogram();
    true
}

/// `tick_nohz_idle_exit()`: called from `sched::idle_loop()` with IRQs masked
/// after `wfi` / `cpu_suspend_standby` and IRQ delivery. Restarts the periodic
/// tick and catches up timekeeping / watchdog timestamps.
pub fn tick_nohz_idle_exit() {
    let t = CPU_TIME.this();
    if !t.tick_stopped.swap(false) {
        return;
    }
    let cpu = this_cpu();
    let now = counter();
    let mono = cnt_to_ns(crate::clock::elapsed_cnt_safe(now, boot_cnt()));
    let nt = t.next_tick.load();
    if now >= nt {
        let p = tick_period_safe(freq());
        let (new_next, missed) = next_tick_step(now, nt, p);
        t.next_tick.store(new_next);
        advance_timekeeper_ticks(cpu, missed, now, mono);
    } else if REALTIME_BASE_SET.load_relaxed() {
        let tk = crate::hotplug::timekeeper_fast();
        if cpu == tk || (tk < MAX_CPUS && CPU_TIME.on(tk).tick_stopped.load_relaxed()) {
            let rns = realtime_base()
                .wrapping_add(mono)
                .wrapping_add(NTP_SLEW_NS.load() as u64);
            RT_COARSE.ns.store_relaxed(rns);
            RT_COARSE.packed.store_relaxed(pack_realtime_coarse(rns));
            let rs = rns / 1_000_000_000;
            if rs != RT_COARSE.sec.load_relaxed() {
                RT_COARSE.sec.store(rs);
            }
        }
    }
    sched::CPUS.on(cpu).watchdog_touch_ns.store(mono);
    t.hrtimer_ints.fetch_add(1);
    reprogram();
}

/// Arm a timer on this CPU with range `[ns, ns + slack_ns]`, returning its `(cpu, seq)` handle.
pub fn start_timer_range_id(ns: u64, slack_ns: u64, action: Action) -> (usize, u64) {
    let f = crate::sysreg::irq_save();
    let cpu = this_cpu();
    let ticks = if ns == 0 { 0 } else { ns_to_cnt(ns).max(1) };
    let soft = counter().saturating_add(ticks);
    let slack_ticks = if ns == 0 || slack_ns == 0 { 0 } else { ns_to_cnt(slack_ns) };
    let align_grid = slack_ns >= 1_000_000 && ns >= 1_000_000 && slack_ticks > 0;
    let t = CPU_TIME.on(cpu);
    let (need_reprog, seq) = {
        let mut q = t.timers.lock_irqsave();
        let seq = t.local_seq.load_relaxed();
        let next_seq = if seq == u64::MAX { 1u64 } else { seq.wrapping_add(1) };
        t.local_seq.store_relaxed(next_seq);
        let qv = &mut *q;
        let expires = if slack_ticks > 0 {
            let hard = soft.saturating_add(slack_ticks);
            let ex = find_timer_in_range(qv, soft, hard);
            let co = coalesce_expiry_ticks(soft, slack_ticks, align_grid, ex);
            if co > soft {
                crate::obs::record_timerslack(cnt_to_ns(co - soft));
            }
            co
        } else {
            soft
        };
        timer_push_desc(qv, Timer { expires, seq, action });
        let ne = match timer_peek_expires(qv) {
            Some(e) => e,
            None => u64::MAX,
        };
        t.earliest_timer.store_relaxed(ne);
        let is_head = qv.len() > 0 && qv[0].seq == seq;
        (is_head && (t.tick_stopped.load_relaxed() || expires < t.next_tick.load_relaxed()), seq)
    };
    if need_reprog {
        reprogram();
    }
    crate::sysreg::irq_restore(f);
    (cpu, seq)
}

/// Arm a timer on this CPU `ns` from now, returning its `(cpu, seq)` cancel handle.
pub fn start_timer_id(ns: u64, action: Action) -> (usize, u64) {
    start_timer_range_id(ns, 0, action)
}

/// Cancel a previously armed timer by `(cpu, seq)` handle.
pub fn cancel_timer(cpu: usize, seq: u64) -> bool {
    if seq == 0 || cpu >= MAX_CPUS {
        return false;
    }
    let t = CPU_TIME.on(cpu);
    if t.earliest_timer.load_relaxed() == u64::MAX {
        return false;
    }
    let (removed, was_head, exp, popped) = {
        let mut q = t.timers.lock_irqsave();
        let res = timer_remove_by_seq(&mut q, seq);
        let ne = match timer_peek_expires(&q) {
            Some(e) => e,
            None => u64::MAX,
        };
        t.earliest_timer.store_relaxed(ne);
        res
    };
    vfs::vops::drop_val(popped);
    if removed && was_head && cpu == this_cpu() {
        let f = crate::sysreg::irq_save();
        if t.tick_stopped.load_relaxed() || exp < t.next_tick.load_relaxed() {
            reprogram();
        }
        crate::sysreg::irq_restore(f);
    }
    removed
}

/// Arm a timer on this CPU `ns` from now.
pub fn start_timer(ns: u64, action: Action) {
    let _ = start_timer_id(ns, action);
}

/// The per-CPU timer interrupt.
#[verifier::exec_allows_no_decreases_clause]
pub fn timer_interrupt() {
    let cpu = this_cpu();
    let t = CPU_TIME.this();
    t.armed_cval.store_relaxed(0);
    t.hrtimer_ints.fetch_add(1);
    let now = counter();
    let next_tick = t.next_tick.load();
    let mut did_tick = false;
    if !t.tick_stopped.load_relaxed() && now >= next_tick {
        // Missed ticks are counted, not replayed one interrupt each.
        let p = tick_period_safe(freq());
        let (new_next, missed) = next_tick_step(now, next_tick, p);
        t.next_tick.store(new_next);
        let mono = cnt_to_ns(crate::clock::elapsed_cnt_safe(now, boot_cnt()));
        advance_timekeeper_ticks(cpu, missed, now, mono);
        if sched::STARTED.load() {
            let thresh = WATCHDOG_THRESH.load();
            if SOFT_WATCHDOG_ENABLED.load() && thresh > 0 {
                let touch = sched::CPUS.on(cpu).watchdog_touch_ns.load();
                if touch != 0 && sched::watchdog_softlockup_expired(mono, touch, thresh) {
                    SOFT_LOCKUP_COUNT.fetch_add(1);
                    sched::CPUS.on(cpu).watchdog_touch_ns.store(mono);
                }
                let last_hl = t.last_hl_check_ns.load();
                if last_hl == 0 {
                    t.last_hl_check_ns.store(mono);
                } else if mono.saturating_sub(last_hl) >= (thresh as u64).saturating_mul(1_000_000_000) {
                    t.last_hl_check_ns.store(mono);
                    let mut oc: usize = 0;
                    while oc < MAX_CPUS
                        decreases MAX_CPUS - oc,
                    {
                        if oc != cpu && crate::smp::is_online(oc) {
                            let ot = CPU_TIME.on(oc);
                            if ot.tick_stopped.load_relaxed() {
                                ot.prev_hrtimer_ints.store(ot.hrtimer_ints.load());
                            } else {
                                let hr = ot.hrtimer_ints.load();
                                let prev_hr = ot.prev_hrtimer_ints.swap(hr);
                                if prev_hr != 0 && sched::watchdog_hardlockup_expired(hr, prev_hr) {
                                    HARD_LOCKUP_COUNT.fetch_add(1);
                                }
                            }
                        }
                        oc += 1;
                    }
                }
            }
        }
        // A tick that interrupted preemptible code interrupted no RCU reader.
        if sched::preempt_count() == 0 {
            crate::rcu::note_qs(cpu);
        }
        if sched::STARTED.load_relaxed() && sched::CPUS.on(cpu).in_el1_irq.load_relaxed() {
            sched::account_current_stime_tick(1_000_000_000u64 / (HZ as u64));
        }
        sched::CPUS.on(cpu).tick_now_ns.store_relaxed(mono);
        sched::tick();
        crate::pmu::handle_pmi_or_tick(cpu, true);
        crate::trace::poll_pipe_wake();
        crate::rcu::tick(cpu);
        did_tick = true;
    }
    let et = t.earliest_timer.load_relaxed();
    if et != u64::MAX {
        let mut cur_cnt = if did_tick { counter() } else { now };
        if et <= cur_cnt {
            let seq_limit = t.local_seq.load_relaxed();
            let mut first_iter = true;
            loop
            {
                if first_iter {
                    first_iter = false;
                } else {
                    cur_cnt = counter();
                }
                let fire = {
                    let mut q = t.timers.lock_irqsave();
                    let popped = timer_pop_ready(&mut q, cur_cnt, seq_limit);
                    let ne = match timer_peek_expires(&q) {
                        Some(e) => e,
                        None => u64::MAX,
                    };
                    t.earliest_timer.store_relaxed(ne);
                    popped
                };
                let Some(timer) = fire else { break };
                t.fired.fetch_add(1);
                crate::trace::on_hrtimer_expire(timer.seq, cnt_to_ns(crate::clock::elapsed_cnt_safe(cur_cnt, boot_cnt())));
                match timer.action {
                    Action::Wake(task) => { sched::wake_up(&task); }
                    Action::Call(mut f) => { f.call_mut(); }
                    Action::TimerFd(w, gen, clock) => { crate::anon::timerfd_fire_cb(w, gen, clock); }
                    Action::Empty => {}
                }
            }
        }
    }
    reprogram();
}

/// `hrtimers_cpu_dying()`: run ON the dying CPU, interrupts off, moving
/// every pending timer to `target` and asking it to reprogram. It must be the
/// dying CPU that does this, before it stops: a first version had the CPU
/// that requested the takedown adopt the timers afterwards -- and when that
/// requester was itself running on the dying CPU, its own msleep() timer was
/// among them, so it waited forever for a wakeup only it would have sent.
pub fn migrate_timers_to(target: usize) -> usize {
    let mut moved: Vec<Timer> = Vec::new();
    {
        let this_t = CPU_TIME.this();
        let mut guard = this_t.timers.lock_irqsave();
        let g = guard.borrow_mut();
        while g.len() > 0
            decreases g@.len(),
        {
            if let Some(t) = g.pop() {
                moved.push(t);
            }
        }
        this_t.earliest_timer.store_relaxed(u64::MAX);
    }
    let n = moved.len();
    if n > 0 {
        let tgt_t = CPU_TIME.on(target);
        let mut dst = tgt_t.timers.lock_irqsave();
        let mut cur_seq = tgt_t.local_seq.load_relaxed();
        while moved.len() > 0
            decreases moved.len(),
        {
            if let Some(t) = moved.pop() {
                if t.seq >= cur_seq {
                    cur_seq = t.seq.saturating_add(1);
                }
                timer_push_desc(&mut dst, t);
            }
        }
        tgt_t.local_seq.store_relaxed(cur_seq);
        let ne = match timer_peek_expires(&dst) {
            Some(e) => e,
            None => u64::MAX,
        };
        tgt_t.earliest_timer.store_relaxed(ne);
        tgt_t.need_reprog.store(true);
    }
    crate::gic::send_ipi(target, crate::gic::IPI_RESCHEDULE); // reprograms on arrival if needed
    n
}

/// `schedule_hrtimeout()`: sleep until `ns` from now. Returns when the time
/// has passed, however many spurious wakeups come first.
#[verifier::exec_allows_no_decreases_clause]
pub fn sleep_ns(ns: u64) {
    sync::lockdep::might_sleep("hrtimer_nanosleep");
    let deadline = counter().saturating_add(ns_to_cnt(ns));
    loop
    {
        let now = counter();
        if now >= deadline {
            return;
        }
        let me = sched::current_arc();
        let f = crate::sysreg::irq_save();
        me.state.store(sched::SLEEPING);
        let (tcpu, tseq) = start_timer_id(cnt_to_ns(deadline - now), Action::Wake(me));
        crate::sysreg::irq_restore(f);
        sched::schedule();
        let _ = cancel_timer(tcpu, tseq);
    }
}

pub fn msleep(ms: u64) {
    sleep_ns(ms.saturating_mul(1_000_000));
}

/// `/proc/uptime`'s first number, in hundredths of a second.
pub fn uptime_centis() -> u64 {
    now_ns() / 10_000_000
}

/// `hrtimer_nanosleep()` for a user task: sleep until `deadline` (in
/// `now_ns()` time) or a signal. False if a signal cut it short.
#[verifier::exec_allows_no_decreases_clause]
pub fn sleep_until_interruptible(deadline: u64) -> bool {
    sync::lockdep::might_sleep("hrtimer_nanosleep");
    loop
    {
        if sched::locks_held() == 0 {
            crate::signal::maybe_stop_current();
            if crate::cgroup::should_freeze_current() {
                crate::cgroup::park_if_frozen();
            }
        }
        let now = now_ns();
        if now >= deadline {
            return true;
        }
        if crate::signal::pending_for_current() {
            return false;
        }
        let me = sched::current_arc();
        let f = crate::sysreg::irq_save();
        me.state.store(sched::SLEEPING);
        crate::sysreg::fence_seq_cst();
        let sigwait_hit = if let Some(t) = crate::process::current_thread() {
            let sw = t.sigwait_mask.load();
            sw != 0 && ((t.pending.load() | t.process.pending.load()) & sw) != 0
        } else {
            false
        };
        if crate::signal::pending_for_current() || sigwait_hit {
            me.state.store(sched::RUNNING);
            crate::sysreg::irq_restore(f);
            return false;
        }
        if sched::locks_held() == 0 && crate::cgroup::should_freeze_current() {
            me.state.store(sched::RUNNING);
            crate::sysreg::irq_restore(f);
            vfs::vops::drop_val(me);
            crate::cgroup::park_if_frozen();
            continue;
        }
        let rem = deadline.saturating_sub(now_ns());
        if rem == 0 {
            me.state.store(sched::RUNNING);
            crate::sysreg::irq_restore(f);
            return true;
        }
        let slack = current_timerslack_ns();
        let (tcpu, tseq) = start_timer_range_id(rem, slack, Action::Wake(me));
        crate::sysreg::irq_restore(f);
        sched::schedule();
        let _ = cancel_timer(tcpu, tseq);
    }
}

/// CLOCK_REALTIME in ns: the RTC's seconds at first use, carried forward by
/// the arch counter plus NTP slewing offset.
pub fn realtime_ns() -> u64 {
    realtime_base()
        .wrapping_add(now_ns())
        .wrapping_add(NTP_SLEW_NS.load() as u64)
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn realtime_sec_fast() -> u64 {
    let c = RT_COARSE.sec.load_relaxed();
    if c != 0 {
        c
    } else {
        let s = realtime_ns() / 1_000_000_000;
        if s != 0 {
            RT_COARSE.sec.store(s);
        }
        s
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn realtime_coarse_sec_nsec() -> (i64, u32) {
    let p = RT_COARSE.packed.load_relaxed();
    if p != 0 {
        return ((p >> 30) as i64, (p & 0x3fff_ffffu64) as u32);
    }
    let ns = realtime_ns();
    if ns != 0 {
        RT_COARSE.ns.store_relaxed(ns);
        RT_COARSE.packed.store_relaxed(pack_realtime_coarse(ns));
    }
    let rem = (ns % 1_000_000_000) as u32;
    ((ns / 1_000_000_000) as i64, (rem / 4_000_000u32) * 4_000_000u32)
}

pub fn set_realtime_ns(ns: u64) {
    {
        let _g = REALTIME_INIT_LOCK.lock_irqsave();
        REALTIME_BASE.store(ns.wrapping_sub(now_ns()));
        RT_COARSE.sec.store(ns / 1_000_000_000);
        RT_COARSE.ns.store_relaxed(ns);
        RT_COARSE.packed.store_relaxed(pack_realtime_coarse(ns));
        REALTIME_BASE_SET.store(true);
    }
    {
        let mut ntp = NTP_STATE.lock_irqsave();
        ntp.accum_slew_ns = 0;
        ntp.last_slew_ns = now_ns();
        NTP_SLEW_NS.store(0);
    }
    crate::vdso::update(0);
}

/// Apply `adjtimex(2)` / `clock_adjtime(2)` modes with NTP slewing state & validation.
/// Returns `([offset, freq, maxerror, esterror, status, constant, tick, tai], adjtime_ret, realtime_ns)`.
pub fn adjtimex_apply(
    modes: u32,
    offset: i64,
    freq: i64,
    maxerror: i64,
    esterror: i64,
    status: i32,
    constant: i64,
    tick: i64,
    tai: i32,
    set_sec: i64,
    set_sub: i64,
) -> Result<([i64; 8], i32, u64), i32> {
    sched::ntp_validate_timex(modes, tick, set_sec, set_sub, freq, crate::perm::has(crate::perm::CAP_SYS_TIME))?;
    if modes & sched::ADJ_SETOFFSET != 0 {
        let ns = if modes & sched::ADJ_NANO != 0 {
            set_sub
        } else {
            vfs::vops::i64_saturating_mul(set_sub, 1000)
        };
        let cur = realtime_ns() as i128;
        let next = cur + (set_sec as i128) * 1_000_000_000 + (ns as i128);
        set_realtime_ns(next.max(0) as u64);
    }
    let mono = now_ns();
    let (st, ret_state) = {
        let mut ntp = NTP_STATE.lock_irqsave();
        let el = mono.saturating_sub(ntp.last_slew_ns);
        let slewed = sched::ntp_slew_step(*ntp, el, mono);
        let updated = sched::ntp_apply_modes(
            slewed, modes, offset, freq, maxerror, esterror, status, constant, tick, tai,
        );
        let _ppb = sched::ntp_freq_to_ppb(updated.freq_scaled, updated.tick);
        *ntp = updated;
        NTP_SLEW_NS.store(updated.accum_slew_ns);
        (updated, sched::ntp_adjtime_state(&updated))
    };
    if modes != 0 {
        NTP_SLEW_ACTIVE.store(true);
        crate::vdso::update(0);
    }
    let off_out = if (modes & sched::ADJ_ADJTIME) != 0 {
        st.singleshot_adj_ns / 1000
    } else if (st.status & sched::STA_NANO) != 0 {
        st.offset_ns
    } else {
        st.offset_ns / 1000
    };
    Ok((
        [
            off_out,
            st.freq_scaled,
            st.maxerror,
            st.esterror,
            st.status as i64,
            st.constant,
            st.tick,
            st.tai as i64,
        ],
        ret_state,
        realtime_ns(),
    ))
}

fn fmt_u64_line(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

fn fmt_i64_line(v: i64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_i64(&mut s, v);
    s.push('\n');
    s
}

/// Read/write watchdog & hung-task sysctls or read lockup/hung-task counters:
/// `which`: `0` = `watchdog_thresh`, `1` = `soft_watchdog`, `2` = `hung_task_timeout_secs`,
/// `3` = stats (`soft hard hung`), `4` = touch current CPU softlockup watchdog.
pub fn sysctl_watchdog(which: u32, write: Option<&[u8]>) -> Result<String, i32> {
    if which == 3 {
        let mut s = String::new();
        vfs::vops::push_dec_u64(&mut s, SOFT_LOCKUP_COUNT.load());
        s.push(' ');
        vfs::vops::push_dec_u64(&mut s, HARD_LOCKUP_COUNT.load());
        s.push(' ');
        vfs::vops::push_dec_u64(&mut s, HUNG_TASK_COUNT.load());
        s.push('\n');
        return Ok(s);
    }
    if which == 4 {
        sched::CPUS.this().watchdog_touch_ns.store(now_ns());
        return Ok(String::from("ok\n"));
    }
    match write {
        None => match which {
            0 => Ok(fmt_u64_line(WATCHDOG_THRESH.load() as u64)),
            1 => Ok(fmt_u64_line(if SOFT_WATCHDOG_ENABLED.load() { 1 } else { 0 })),
            2 => Ok(fmt_u64_line(HUNG_TASK_TIMEOUT_SECS.load())),
            _ => Err(vfs::errno::EINVAL),
        },
        Some(b) => {
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(vfs::errno::EPERM);
            }
            if !vfs::vops::is_valid_utf8(b) {
                return Err(vfs::errno::EINVAL);
            }
            let trimmed = vfs::vops::bytes_trim(b);
            let parsed = vfs::vops::parse_i64_dec(trimmed);
            let v = match parsed {
                Some(x) => x,
                None => return Err(vfs::errno::EINVAL),
            };
            match which {
                0 => {
                    if v < (i32::MIN as i64) || v > (i32::MAX as i64) {
                        return Err(vfs::errno::EINVAL);
                    }
                    let ok = sched::validate_watchdog_thresh(v as i32)?;
                    WATCHDOG_THRESH.store(ok);
                    Ok(fmt_u64_line(ok as u64))
                }
                1 => {
                    if v < (i32::MIN as i64) || v > (i32::MAX as i64) {
                        return Err(vfs::errno::EINVAL);
                    }
                    let ok = sched::validate_autogroup_enabled(v as i32)?;
                    SOFT_WATCHDOG_ENABLED.store(ok != 0);
                    Ok(fmt_i64_line(ok as i64))
                }
                2 => {
                    let ok = sched::validate_hung_task_timeout(v)?;
                    HUNG_TASK_TIMEOUT_SECS.store(ok);
                    Ok(fmt_u64_line(ok))
                }
                _ => Err(vfs::errno::EINVAL),
            }
        }
    }
}

} // verus!
