// SPDX-License-Identifier: Apache-2.0
//! M4's exit, as in-kernel tests. PLAN.md: "kernel threads schedule across
//! all CPUs; the boot-suite's CPU hotplug and timer checks are reproduced as
//! in-kernel Rust tests; lockdep-equivalent catches a deliberately inverted
//! lock pair." Each check prints `[PASS]`, `[FAIL]` or `[SKIP]` in the boot
//! suite's own format (avos/vm/init.sh), and the last line is a verdict the
//! harness can grep, as `AVOS_TEST_RESULT:` is for the C kernel.
extern crate alloc;
use crate::console::{print_bytes, KLine};
use crate::percpu::this_cpu;
use crate::sched::{self, Completion, Mutex};
use crate::{hotplug, rcu, smp, time, workqueue};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::{self, LockClass};
use sync::spin::SpinLock;
use vfs::vops::{bytes_eq, bytes_trim, push_dec_u64, push_dec_u64_padded};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const M5_PAYLOAD_LEN: usize = 200_000;

pub fn m5_pattern_byte(i: u32) -> (b: u8) {
    ((i.wrapping_mul(31).wrapping_add(7)) & 0xff) as u8
}

pub fn all_checks_passed(fail: usize) -> (ok: bool)
    ensures ok <==> fail == 0usize,
{
    fail == 0
}

pub fn tick_ns_for_hz(hz: u64) -> (ns: Option<u64>)
    ensures
        hz == 0u64 <==> ns.is_none(),
        hz > 0u64 ==> ns == Some(1_000_000_000u64 / hz),
{
    if hz == 0 {
        None
    } else {
        Some(1_000_000_000 / hz)
    }
}

pub fn elapsed_ms_bounds_ok(elapsed_ns: u64) -> (ok: bool)
    ensures
        ok <==> (1_000_000_000u64 <= elapsed_ns && elapsed_ns < 1_500_000_000u64),
{
    elapsed_ns >= 1_000_000_000 && elapsed_ns < 1_500_000_000
}

pub fn jiffies_window_ok(dj: u64, hz: u64) -> (ok: bool)
    ensures
        ok <==> (
            ((hz as int) * 9) / 10 <= (dj as int)
            && (dj as int) <= ((hz as int) * 13) / 10
        ),
{
    let lo = ((hz as u128) * 9) / 10;
    let hi = ((hz as u128) * 13) / 10;
    let dj128 = dj as u128;
    dj128 >= lo && dj128 <= hi
}

pub fn preemption_fairness_ok(lo: u64, hi: u64) -> (ok: bool)
    ensures
        lo <= u64::MAX / 5u64 ==> (ok <==> lo * 5u64 >= hi),
{
    lo.saturating_mul(5) >= hi
}

pub fn median_of_sorted_20(d: &[u64; 20]) -> (median: u64)
    ensures
        d[9] <= d[10] ==> (d[9] <= median && median <= d[10]),
{
    let sum = (d[9] as u128) + (d[10] as u128);
    (sum / 2) as u64
}

pub fn exit_stacks_returned_ok(free0: usize, free1: usize) -> (ok: bool)
    ensures
        free1 <= usize::MAX - 64usize ==> (ok <==> free1 + 64usize >= free0),
{
    free1.saturating_add(64) >= free0
}

pub fn disk_capacity_mb(sectors: u64) -> (mb: u64)
    ensures
        mb == sectors / 2048u64,
{
    sectors / 2048
}

exec static PASS: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static FAIL: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static SKIP: AtomicUsizeCell = AtomicUsizeCell::new(0);

fn emit_pass(msg: &str) {
    PASS.fetch_add(1);
    let mut out = String::from("[PASS] ");
    out.push_str(msg);
    out.push('\n');
    print_bytes(out.as_str().as_bytes());
}

fn emit_fail(msg: &str) {
    FAIL.fetch_add(1);
    let mut out = String::from("[FAIL] ");
    out.push_str(msg);
    out.push('\n');
    print_bytes(out.as_str().as_bytes());
}

fn emit_skip(msg: &str) {
    SKIP.fetch_add(1);
    let mut out = String::from("[SKIP] ");
    out.push_str(msg);
    out.push('\n');
    print_bytes(out.as_str().as_bytes());
}

fn check_msg(cond: bool, msg: &str) {
    if cond {
        emit_pass(msg);
    } else {
        emit_fail(msg);
    }
}

fn emit_plain(msg: &str) {
    let mut out = String::from(msg);
    out.push('\n');
    print_bytes(out.as_str().as_bytes());
}

fn bytes_contains(hay: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() {
        return true;
    }
    if needle.len() > hay.len() {
        return false;
    }
    let lim = hay.len() - needle.len();
    let mut i: usize = 0;
    while i <= lim
        invariant
            needle@.len() >= 1,
            hay@.len() <= usize::MAX,
            lim == hay@.len() - needle@.len(),
            0 <= i <= lim + 1,
        decreases lim + 1 - i,
    {
        let mut j: usize = 0;
        let mut ok = true;
        while j < needle.len()
            invariant
                i <= lim,
                needle@.len() >= 1,
                hay@.len() <= usize::MAX,
                lim == hay@.len() - needle@.len(),
                0 <= j <= needle@.len(),
            decreases needle@.len() - j,
        {
            if hay[i + j] != needle[j] {
                ok = false;
                break;
            }
            j += 1;
        }
        if ok {
            return true;
        }
        i += 1;
    }
    false
}

fn sort_20_u64(d: &mut [u64; 20]) {
    let mut i: usize = 1;
    while i < 20
        invariant
            1 <= i <= 20usize,
        decreases 20usize - i,
    {
        let mut j = i;
        while j > 0
            invariant
                0 <= j <= i < 20usize,
            decreases j,
        {
            let a = d[j - 1];
            let b = d[j];
            if a > b {
                d[j - 1] = b;
                d[j] = a;
            } else {
                break;
            }
            j -= 1;
        }
        i += 1;
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn busy_for(ns: u64) {
    let end = time::now_ns().saturating_add(ns);
    let mut x = 0u64;
    while time::now_ns() < end {
        x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
        let _ = x;
    }
}

fn online_cpus() -> Vec<usize> {
    let n = smp::possible();
    let mut out: Vec<usize> = Vec::new();
    let mut c: usize = 0;
    while c < n
        invariant
            0 <= c <= n,
        decreases n - c,
    {
        if smp::is_online(c) {
            out.push(c);
        }
        c += 1;
    }
    out
}

// ---- the boot suite's CPU and timer checks -----------------------------------

fn cpus_online() {
    let n = smp::possible();
    let on = smp::num_online();
    let mut s = String::from("SMP: all ");
    push_dec_u64(&mut s, n as u64);
    s.push_str(" firmware-described CPUs online (PSCI bringup), ");
    push_dec_u64(&mut s, on as u64);
    s.push_str(" online");
    check_msg(on == n, s.as_str());
}

fn timer_advances() {
    let t1 = time::uptime_centis();
    let j1 = time::jiffies();
    let n1 = time::now_ns();
    time::msleep(1000);
    let t2 = time::uptime_centis();
    let j2 = time::jiffies();
    let elapsed = time::now_ns().saturating_sub(n1);

    let mut s1 = String::from("arch timer advances (");
    push_dec_u64(&mut s1, t1 / 100);
    s1.push('.');
    push_dec_u64_padded(&mut s1, t1 % 100, 2, '0');
    s1.push_str(" -> ");
    push_dec_u64(&mut s1, t2 / 100);
    s1.push('.');
    push_dec_u64_padded(&mut s1, t2 % 100, 2, '0');
    s1.push(')');
    check_msg(t2 > t1, s1.as_str());

    let mut s2 = String::from("msleep(1000) slept ");
    push_dec_u64(&mut s2, elapsed / 1_000_000);
    s2.push_str(" ms");
    check_msg(elapsed_ms_bounds_ok(elapsed), s2.as_str());

    let dj = j2.saturating_sub(j1);
    let mut s3 = String::from("jiffies advance at HZ=");
    push_dec_u64(&mut s3, time::HZ);
    s3.push_str(": ");
    push_dec_u64(&mut s3, dj);
    s3.push_str(" in ");
    push_dec_u64(&mut s3, elapsed / 1_000_000);
    s3.push_str(" ms");
    check_msg(jiffies_window_ok(dj, time::HZ), s3.as_str());

    let mut s4 = String::from("clocksource: ");
    s4.push_str(time::CLOCKSOURCE);
    s4.push_str(" at ");
    push_dec_u64(&mut s4, time::freq());
    s4.push_str(" Hz");
    check_msg(time::freq() > 0, s4.as_str());
}

/// The median, not the worst: a tick-driven sleep wakes at the next tick
/// boundary, so its median is about half a tick, while one host stall of the
/// vCPU thread (macOS under load deschedules it for milliseconds) moves the
/// worst past a whole tick without saying anything about the kernel. The
/// worst is still printed.
fn hrtimer_resolution() {
    let tick_ns = match tick_ns_for_hz(time::HZ) {
        Some(v) => v,
        None => 4_000_000,
    };
    let mut d = [0u64; 20];
    let mut i: usize = 0;
    while i < 20
        invariant
            0 <= i <= 20usize,
        decreases 20usize - i,
    {
        let t0 = time::now_ns();
        time::sleep_ns(200_000);
        let dt = time::now_ns().saturating_sub(t0);
        d[i] = dt;
        if dt < 200_000 {
            let mut msg = String::from("hrtimer: a 200 us sleep returned after ");
            push_dec_u64(&mut msg, dt);
            msg.push_str(" ns");
            emit_fail(msg.as_str());
            return;
        }
        i += 1;
    }
    sort_20_u64(&mut d);
    let median = median_of_sorted_20(&d);
    let mut msg = String::from("hrtimer: 200 us sleeps return in a median ");
    push_dec_u64(&mut msg, median / 1000);
    msg.push_str(" us (worst ");
    push_dec_u64(&mut msg, d[19] / 1000);
    msg.push_str(" us), under half a ");
    push_dec_u64(&mut msg, tick_ns / 1000);
    msg.push_str(" us tick");
    check_msg(median < tick_ns / 2, msg.as_str());
}

// ---- scheduling across CPUs ---------------------------------------------------------

/// The boot suite's "N parallel workers ran": one busy worker per CPU; every
/// CPU must accumulate busy time, and the workers must have spread out.
fn parallel_workers() {
    let cpus = online_cpus();
    let n = cpus.len();
    let npos = smp::possible();
    let mut busy0: Vec<u64> = Vec::with_capacity(npos);
    let mut c: usize = 0;
    while c < npos
        invariant
            0 <= c <= npos,
            busy0@.len() == c,
        decreases npos - c,
    {
        busy0.push(sched::CPUS.on(c).busy_ns.load());
        c += 1;
    }
    let mut ws: Vec<Arc<sched::Task>> = Vec::with_capacity(n);
    let mut wi: usize = 0;
    while wi < n
        invariant
            0 <= wi <= n,
        decreases n - wi,
    {
        if let Ok(wt) = sched::spawn("worker", 0, || busy_for(300_000_000)) {
            ws.push(wt);
        }
        wi += 1;
    }
    let mut ji: usize = 0;
    while ji < ws.len()
        invariant
            0 <= ji <= ws@.len(),
        decreases ws@.len() - ji,
    {
        sched::join(&ws[ji]);
        ji += 1;
    }
    let mut all = true;
    let mut report = String::new();
    let mut ci: usize = 0;
    while ci < cpus.len()
        invariant
            0 <= ci <= cpus@.len(),
            busy0@.len() == npos,
        decreases cpus@.len() - ci,
    {
        let cpu = cpus[ci];
        let b0 = if cpu < busy0.len() { busy0[cpu] } else { 0 };
        let d = sched::CPUS.on(cpu).busy_ns.load().saturating_sub(b0);
        if d < 100_000_000 {
            all = false;
        }
        report.push_str(" cpu");
        push_dec_u64(&mut report, cpu as u64);
        report.push('=');
        push_dec_u64(&mut report, d / 1_000_000);
        report.push_str("ms");
        ci += 1;
    }
    let mut mask: u64 = 0;
    let mut wi2: usize = 0;
    while wi2 < ws.len()
        invariant
            0 <= wi2 <= ws@.len(),
        decreases ws@.len() - wi2,
    {
        mask |= ws[wi2].cpus_run.load();
        wi2 += 1;
    }
    let used = mask.count_ones();
    let mut hdr = String::from("SMP: ");
    push_dec_u64(&mut hdr, n as u64);
    hdr.push_str(" parallel workers ran, busy time on every CPU:");
    hdr.push_str(report.as_str());
    check_msg(all, hdr.as_str());
    if !all {
        let mut wi3: usize = 0;
        while wi3 < ws.len()
            invariant
                0 <= wi3 <= ws@.len(),
            decreases ws@.len() - wi3,
        {
            let w = &ws[wi3];
            let mut wl = KLine::new();
            wl.push_str("  worker ");
            wl.push_dec_u64(wi3 as u64);
            wl.push_str(": cpus ");
            wl.push_hex_u64(w.cpus_run.load());
            wl.push_str(" runtime ");
            wl.push_dec_u64(w.runtime_ns.load() / 1_000_000);
            wl.push_str(" ms switches ");
            wl.push_dec_u64(w.switches.load());
            wl.print_line();
            wi3 += 1;
        }
        let mut ci2: usize = 0;
        while ci2 < cpus.len()
            invariant
                0 <= ci2 <= cpus@.len(),
            decreases cpus@.len() - ci2,
        {
            let cpu = cpus[ci2];
            let s = sched::CPUS.on(cpu);
            let mut cl = KLine::new();
            cl.push_str("  cpu");
            cl.push_dec_u64(cpu as u64);
            cl.push_str(": ticks ");
            cl.push_dec_u64(s.ticks.load());
            cl.push_str(" switches ");
            cl.push_dec_u64(s.switches.load());
            cl.print_line();
            ci2 += 1;
        }
    }
    let mut s_used = String::from("SMP: kernel threads scheduled across all ");
    push_dec_u64(&mut s_used, n as u64);
    s_used.push_str(" CPUs (used ");
    push_dec_u64(&mut s_used, used as u64);
    s_used.push(')');
    check_msg(used as usize == n, s_used.as_str());
}

/// More runnable threads than CPUs, none of which ever yields: only
/// preemption lets them all make progress together, and a sleeper still
/// wakes promptly.
fn preemption() {
    let n_online = smp::num_online();
    let n = if n_online <= 1024 { n_online * 3 } else { n_online };
    let go = Arc::new(AtomicBoolCell::new(true));
    let mut pvec: Vec<AtomicU64Cell> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
        decreases n - i,
    {
        pvec.push(AtomicU64Cell::new(0));
        i += 1;
    }
    let progress = Arc::new(pvec);
    let mut ws: Vec<Arc<sched::Task>> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            0 <= j <= n,
        decreases n - j,
    {
        let go2 = go.clone();
        let p2 = progress.clone();
        let idx = j;
        if let Ok(st) = sched::spawn("spinner", 0, move || {
            let mut cap: u64 = 0;
            while go2.load() && cap < 1_000_000_000_000u64
                invariant
                    0 <= cap <= 1_000_000_000_000u64,
                decreases 1_000_000_000_000u64 - cap,
            {
                if idx < p2.len() {
                    p2[idx].fetch_add(1);
                }
                cap += 1;
            }
        }) {
            ws.push(st);
        }
        j += 1;
    }
    time::msleep(20); // let them saturate every CPU
    let t0 = time::now_ns();
    time::msleep(10);
    let late = time::now_ns().saturating_sub(t0);
    time::msleep(400);
    go.store(false);
    let mut ji: usize = 0;
    while ji < ws.len()
        invariant
            0 <= ji <= ws@.len(),
        decreases ws@.len() - ji,
    {
        sched::join(&ws[ji]);
        ji += 1;
    }
    let mut starved: usize = 0;
    let mut pi: usize = 0;
    while pi < progress.len()
        invariant
            0 <= pi <= progress@.len(),
            starved <= pi,
        decreases progress@.len() - pi,
    {
        if progress[pi].load() == 0 {
            starved += 1;
        }
        pi += 1;
    }
    let mut s1 = String::from("preemption: ");
    push_dec_u64(&mut s1, n as u64);
    s1.push_str(" never-yielding threads on ");
    push_dec_u64(&mut s1, smp::num_online() as u64);
    s1.push_str(" CPUs all ran");
    check_msg(starved == 0, s1.as_str());

    let mut s2 = String::from("preemption: a 10 ms sleep under full load woke after ");
    push_dec_u64(&mut s2, late / 1_000_000);
    s2.push_str(" ms");
    check_msg(late < 60_000_000, s2.as_str());

    let mut lo = u64::MAX;
    let mut hi = 0u64;
    let mut wi: usize = 0;
    while wi < ws.len()
        invariant
            0 <= wi <= ws@.len(),
        decreases ws@.len() - wi,
    {
        let r = ws[wi].runtime_ns.load();
        if r < lo { lo = r; }
        if r > hi { hi = r; }
        wi += 1;
    }
    if ws.is_empty() {
        lo = 0;
    }
    let mut s3 = String::from("preemption: runtime shared, least ");
    push_dec_u64(&mut s3, lo / 1_000_000);
    s3.push_str(" ms against most ");
    push_dec_u64(&mut s3, hi / 1_000_000);
    s3.push_str(" ms");
    check_msg(preemption_fairness_ok(lo, hi), s3.as_str());
}

exec static TEST_MUTEX_CLASS: LockClass = LockClass::new("m4_test_mutex");
exec static TEST_SPIN_CLASS: LockClass = LockClass::new("m4_test_spin");

fn locks_under_contention() {
    let n_online = smp::num_online();
    let n = if n_online <= 1024 { n_online * 2 } else { n_online };
    let m = Arc::new(Mutex::new(&TEST_MUTEX_CLASS, 0u64));
    let s = Arc::new(SpinLock::new(&TEST_SPIN_CLASS, 0u64));
    let mut ws: Vec<Arc<sched::Task>> = Vec::with_capacity(n);
    let mut wi: usize = 0;
    while wi < n
        invariant
            0 <= wi <= n,
        decreases n - wi,
    {
        let m2 = m.clone();
        let s2 = s.clone();
        if let Ok(lt) = sched::spawn("locker", 0, move || {
            let mut i: u64 = 0;
            while i < 2000u64
                invariant
                    0 <= i <= 2000u64,
                decreases 2000u64 - i,
            {
                {
                    let mut g = m2.lock();
                    let v = *g;
                    if i % 64 == 0 {
                        sched::cond_resched();
                    }
                    *g = v.wrapping_add(1);
                }
                {
                    let mut sg = s2.lock_irqsave();
                    let sv_cur = *sg;
                    *sg = sv_cur.wrapping_add(1);
                }
                i += 1;
            }
        }) {
            ws.push(lt);
        }
        wi += 1;
    }
    let mut ji: usize = 0;
    while ji < ws.len()
        invariant
            0 <= ji <= ws@.len(),
        decreases ws@.len() - ji,
    {
        sched::join(&ws[ji]);
        ji += 1;
    }
    let mv = *m.lock();
    let sv = *s.lock_irqsave();
    let n_u64 = n as u64;
    let expected = if n_u64 <= 1_000_000u64 { 2000u64 * n_u64 } else { u64::MAX };

    let mut sm = String::from("mutex: ");
    push_dec_u64(&mut sm, n as u64);
    sm.push_str(" sleeping lockers, ");
    push_dec_u64(&mut sm, mv);
    sm.push_str(" increments, none lost");
    check_msg(mv == expected, sm.as_str());

    let mut ss = String::from("spinlock: ");
    push_dec_u64(&mut ss, n as u64);
    ss.push_str(" contending CPUs' threads, ");
    push_dec_u64(&mut ss, sv);
    ss.push_str(" increments, none lost");
    check_msg(sv == expected, ss.as_str());
}

fn completion_ping_pong() {
    let a = Arc::new(Completion::new());
    let b = Arc::new(Completion::new());
    let a2 = a.clone();
    let b2 = b.clone();
    let rounds: u64 = 2000;
    if let Ok(t) = sched::spawn("pong", 0, move || {
        let mut i: u64 = 0;
        while i < rounds
            invariant
                0 <= i <= rounds,
            decreases rounds - i,
        {
            a2.wait();
            b2.complete();
            i += 1;
        }
    }) {
        let t0 = time::now_ns();
        let mut i: u64 = 0;
        while i < rounds
            invariant
                0 <= i <= rounds,
            decreases rounds - i,
        {
            a.complete();
            b.wait();
            i += 1;
        }
        sched::join(&t);
        let per = time::now_ns().saturating_sub(t0) / rounds / 2;
        let mut msg = String::from("completion: ");
        push_dec_u64(&mut msg, rounds);
        msg.push_str(" round trips between two threads, ");
        push_dec_u64(&mut msg, per / 1000);
        msg.push_str(" us per wakeup");
        emit_pass(msg.as_str());
    }
}

/// `fork`/`exit` without a userspace: many short threads, all joined, and
/// every stack back in the page allocator afterwards.
fn exit_and_join() {
    let (free0, _) = crate::memory::meminfo();
    let hits = Arc::new(AtomicUsizeCell::new(0));
    let mut ws: Vec<Arc<sched::Task>> = Vec::with_capacity(200);
    let mut i: usize = 0;
    while i < 200
        invariant
            0 <= i <= 200usize,
        decreases 200usize - i,
    {
        let h = hits.clone();
        if let Ok(st) = sched::spawn("short", 0, move || {
            h.fetch_add(1);
        }) {
            ws.push(st);
        }
        i += 1;
    }
    let mut ji: usize = 0;
    while ji < ws.len()
        invariant
            0 <= ji <= ws@.len(),
        decreases ws@.len() - ji,
    {
        sched::join(&ws[ji]);
        ji += 1;
    }
    let mut all_exited = true;
    let mut ei: usize = 0;
    while ei < ws.len()
        invariant
            0 <= ei <= ws@.len(),
        decreases ws@.len() - ei,
    {
        if !ws[ei].exited.load() {
            all_exited = false;
            break;
        }
        ei += 1;
    }
    vfs::vops::drop_val(ws);
    time::msleep(20); // let the last switches free the last stacks
    crate::highmap::drain_kstack_caches();
    let (free1, _) = crate::memory::meminfo();
    let h = hits.load();

    let mut s1 = String::from("exit: 200 kernel threads created, ran, exited and were joined (");
    push_dec_u64(&mut s1, h as u64);
    s1.push_str(" ran, all exited: ");
    s1.push_str(if all_exited { "true" } else { "false" });
    s1.push(')');
    check_msg(h == 200 && all_exited, s1.as_str());

    let mut s2 = String::from("exit: their stacks returned (");
    push_dec_u64(&mut s2, free0 as u64);
    s2.push_str(" kB free before, ");
    push_dec_u64(&mut s2, free1 as u64);
    s2.push_str(" kB after)");
    check_msg(exit_stacks_returned_ok(free0, free1), s2.as_str());
}

fn workqueues_and_ipis() {
    let cpus = online_cpus();
    let n = cpus.len();
    let mut rvec: Vec<AtomicUsizeCell> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
        decreases n - i,
    {
        rvec.push(AtomicUsizeCell::new(usize::MAX));
        i += 1;
    }
    let ran_on = Arc::new(rvec);
    let mut i2: usize = 0;
    while i2 < n
        invariant
            0 <= i2 <= n,
            n == cpus@.len(),
        decreases n - i2,
    {
        let c = cpus[i2];
        let r = ran_on.clone();
        let idx = i2;
        workqueue::queue_work_on(c, move || {
            if idx < r.len() {
                r[idx].store(this_cpu());
            }
        });
        i2 += 1;
    }
    let mut i3: usize = 0;
    while i3 < n
        invariant
            0 <= i3 <= n,
            n == cpus@.len(),
        decreases n - i3,
    {
        workqueue::flush(cpus[i3]);
        i3 += 1;
    }
    let mut right = true;
    let mut i4: usize = 0;
    while i4 < n
        invariant
            0 <= i4 <= n,
            n == cpus@.len(),
        decreases n - i4,
    {
        if i4 >= ran_on.len() || ran_on[i4].load() != cpus[i4] {
            right = false;
            break;
        }
        i4 += 1;
    }
    let mut swq = String::from("workqueue: work queued on each of ");
    push_dec_u64(&mut swq, n as u64);
    swq.push_str(" CPUs ran there, flushed");
    check_msg(right, swq.as_str());

    let mut svec: Vec<AtomicUsizeCell> = Vec::with_capacity(n);
    let mut j: usize = 0;
    while j < n
        invariant
            0 <= j <= n,
        decreases n - j,
    {
        svec.push(AtomicUsizeCell::new(usize::MAX));
        j += 1;
    }
    let seen = Arc::new(svec);
    let mut j2: usize = 0;
    while j2 < n
        invariant
            0 <= j2 <= n,
            n == cpus@.len(),
        decreases n - j2,
    {
        let c = cpus[j2];
        let s = seen.clone();
        let idx = j2;
        smp::call_on(c, move || {
            if idx < s.len() {
                s[idx].store(this_cpu());
            }
        });
        j2 += 1;
    }
    let mut right2 = true;
    let mut j3: usize = 0;
    while j3 < n
        invariant
            0 <= j3 <= n,
            n == cpus@.len(),
        decreases n - j3,
    {
        if j3 >= seen.len() || seen[j3].load() != cpus[j3] {
            right2 = false;
            break;
        }
        j3 += 1;
    }
    let mut sipi = String::from("IPI: smp_call_function_single reached each of ");
    push_dec_u64(&mut sipi, n as u64);
    sipi.push_str(" CPUs");
    check_msg(right2, sipi.as_str());
}

// ---- RCU --------------------------------------------------------------------------

/// A reader on one CPU must hold up a grace period until it leaves, and a
/// grace period must complete once it has.
fn rcu_grace_periods() {
    let t0 = time::now_ns();
    rcu::synchronize_rcu();
    let d = time::now_ns().saturating_sub(t0);
    let mut s0 = String::from("RCU: synchronize_rcu() completed in ");
    push_dec_u64(&mut s0, d / 1000);
    s0.push_str(" us");
    check_msg(d < 1_000_000_000, s0.as_str());

    if smp::num_online() < 2 {
        emit_skip("RCU: reader-delays-grace-period needs two CPUs");
    } else {
        let in_reader = Arc::new(AtomicBoolCell::new(false));
        let left_at = Arc::new(AtomicU64Cell::new(0));
        let ir = in_reader.clone();
        let la = left_at.clone();
        if let Ok(r) = sched::spawn("rcu_reader", 0, move || {
            rcu::read_lock();
            ir.store(true);
            busy_for(150_000_000);
            la.store(time::now_ns());
            rcu::read_unlock();
        }) {
            let mut tries: u32 = 0;
            while !in_reader.load() && tries < 10_000_000u32
                invariant
                    0 <= tries <= 10_000_000u32,
                decreases 10_000_000u32 - tries,
            {
                sched::cond_resched();
                time::sleep_ns(100_000);
                tries += 1;
            }
            rcu::synchronize_rcu();
            let done = time::now_ns();
            sched::join(&r);
            let left = left_at.load();
            let delta = if done > left { (done - left) / 1000 } else { 0 };
            let mut s1 = String::from("RCU: a grace period waited for a reader on another CPU (");
            push_dec_u64(&mut s1, delta);
            s1.push_str(" us after it left)");
            check_msg(left != 0 && done >= left, s1.as_str());
        }
    }

    let fired = Arc::new(AtomicUsizeCell::new(0));
    let mut ci: usize = 0;
    while ci < 100
        invariant
            0 <= ci <= 100usize,
        decreases 100usize - ci,
    {
        let f = fired.clone();
        rcu::call_rcu(move || {
            f.fetch_add(1);
        });
        ci += 1;
    }
    rcu::synchronize_rcu();
    time::msleep(20);
    check_msg(
        fired.load() == 100,
        "RCU: 100 call_rcu() callbacks invoked after a grace period, from RCU_SOFTIRQ",
    );

    // The allocator's M3 trait, now answered by the real RCU.
    use mm::kfree_rcu::GracePeriods;
    let mut g = rcu::KernelRcu;
    let ck = g.get_state();
    let before = g.poll_state(ck);
    g.synchronize();
    check_msg(
        !before && g.poll_state(ck),
        "RCU: mm's GracePeriods cookie waits for a full grace period (the real one, not M3's Uniprocessor)",
    );
}

// ---- lockdep -------------------------------------------------------------------------

exec static LD_A: LockClass = LockClass::new("m4_lock_a");
exec static LD_B: LockClass = LockClass::new("m4_lock_b");
exec static LD_ATOMIC: LockClass = LockClass::new("m4_lock_atomic");

fn lockdep_inverted_pair() {
    let a = Arc::new(SpinLock::new(&LD_A, ()));
    let b = Arc::new(SpinLock::new(&LD_B, ()));
    let r0 = lockdep::reports();
    // Path one, on one thread: A then B. Repeated -- a consistent order is silent.
    let a1 = a.clone();
    let b1 = b.clone();
    if let Ok(t) = sched::spawn("lockdep_ab", 0, move || {
        let mut i: usize = 0;
        while i < 10
            invariant
                0 <= i <= 10usize,
            decreases 10usize - i,
        {
            let _x = a1.lock();
            let _y = b1.lock();
            i += 1;
        }
    }) {
        sched::join(&t);
    }
    let quiet = lockdep::reports() == r0;
    check_msg(quiet, "lockdep: A -> B taken ten times, no report");
    // Path two, on another thread and later: B then A. Never concurrent with
    // path one, so it cannot deadlock here -- and must be reported anyway.
    let a2 = a.clone();
    let b2 = b.clone();
    if let Ok(t2) = sched::spawn("lockdep_ba", 0, move || {
        let _y = b2.lock();
        let _x = a2.lock();
    }) {
        sched::join(&t2);
    }
    check_msg(
        lockdep::reports() > r0,
        "lockdep: the inverted pair B -> A was caught before it could deadlock",
    );

    let s = SpinLock::new(&LD_ATOMIC, ());
    let r1 = lockdep::reports();
    {
        let _g = s.lock();
        lockdep::might_sleep("msleep");
    }
    check_msg(
        lockdep::reports() > r1,
        "lockdep: sleeping under a spinlock reported",
    );
    let mut okm = String::from("lockdep: ");
    push_dec_u64(&mut okm, lockdep::classes() as u64);
    okm.push_str(" lock classes, ");
    push_dec_u64(&mut okm, lockdep::edges() as u64);
    okm.push_str(" dependencies recorded");
    emit_pass(okm.as_str());
}

// ---- CPU hotplug ----------------------------------------------------------------

fn cpu_hotplug() {
    let n = smp::possible();
    if n < 2 {
        emit_skip("CPU hotplug: one CPU");
        return;
    }
    let cpu = n - 1;
    let resumed0 = hotplug::CPU_OFF_RESUMED.load();
    match hotplug::cpu_down(cpu) {
        Err(_) => {
            let mut s = String::from("CPU hotplug: offlining CPU");
            push_dec_u64(&mut s, cpu as u64);
            s.push_str(" failed");
            emit_fail(s.as_str());
            return;
        }
        Ok(()) => {}
    }
    let mut s_off = String::from("CPU hotplug: CPU");
    push_dec_u64(&mut s_off, cpu as u64);
    s_off.push_str(" offline");
    check_msg(!smp::is_online(cpu), s_off.as_str());

    let nw = smp::num_online().saturating_mul(2);
    let mut ws: Vec<Arc<sched::Task>> = Vec::with_capacity(nw);
    let mut wi: usize = 0;
    while wi < nw
        invariant
            0 <= wi <= nw,
        decreases nw - wi,
    {
        if let Ok(wt) = sched::spawn("hp_worker", 0, || busy_for(50_000_000)) {
            ws.push(wt);
        }
        wi += 1;
    }
    let mut ji: usize = 0;
    while ji < ws.len()
        invariant
            0 <= ji <= ws@.len(),
        decreases ws@.len() - ji,
    {
        sched::join(&ws[ji]);
        ji += 1;
    }
    let cpu_bit = if cpu < 64 { 1u64 << (cpu as u64) } else { 0u64 };
    let mut touched = false;
    let mut ti: usize = 0;
    while ti < ws.len()
        invariant
            0 <= ti <= ws@.len(),
        decreases ws@.len() - ti,
    {
        if (ws[ti].cpus_run.load() & cpu_bit) != 0 {
            touched = true;
            break;
        }
        ti += 1;
    }
    let mut s_nt = String::from("CPU hotplug: nothing scheduled on offline CPU");
    push_dec_u64(&mut s_nt, cpu as u64);
    check_msg(!touched, s_nt.as_str());

    // A thread bound to the dead CPU parks, and runs when it returns.
    let ran = Arc::new(AtomicBoolCell::new(false));
    let r = ran.clone();
    let bound_res = sched::spawn("hp_bound", cpu_bit, move || r.store(true));
    time::msleep(50);
    let parked = !ran.load();
    match hotplug::cpu_up(cpu) {
        Ok(()) => {
            let mut su = String::from("CPU hotplug: CPU");
            push_dec_u64(&mut su, cpu as u64);
            su.push_str(" back online");
            emit_pass(su.as_str());
        }
        Err(_) => {
            let mut se = String::from("CPU hotplug: onlining CPU");
            push_dec_u64(&mut se, cpu as u64);
            se.push_str(" failed");
            emit_fail(se.as_str());
            return;
        }
    }
    let bound_ok = if let Ok(bound) = bound_res {
        sched::join(&bound);
        parked && ran.load() && bound.cpus_run.load() == cpu_bit
    } else {
        false
    };
    let mut s_bd = String::from("CPU hotplug: a thread bound to CPU");
    push_dec_u64(&mut s_bd, cpu as u64);
    s_bd.push_str(" waited while it was down and ran there after");
    check_msg(bound_ok, s_bd.as_str());

    let t0 = time::now_ns();
    rcu::synchronize_rcu();
    let mut s_rcu = String::from("CPU hotplug: RCU grace periods include CPU");
    push_dec_u64(&mut s_rcu, cpu as u64);
    s_rcu.push_str(" again");
    check_msg(time::now_ns().saturating_sub(t0) < 1_000_000_000, s_rcu.as_str());

    if hotplug::CPU_OFF_RESUMED.load() > resumed0 {
        // Said out loud, so a pass under HVF cannot hide the defect.
        let mut note = String::from("--- note: PSCI CPU_OFF returned to CPU");
        push_dec_u64(&mut note, cpu as u64);
        note.push_str(" (");
        #[verifier::truncate]
        let off_code: u64 = hotplug::off_result(cpu) as u64;
        push_dec_u64(&mut note, off_code);
        note.push_str(") when CPU_ON was issued, instead of restarting it at the entry point -- forbidden by PSCI, and accel=hvf's behaviour; the CPU entered secondary_entry itself");
        emit_plain(note.as_str());
    }
}

// ---- M5: storage --------------------------------------------------------------

/// The M5 payload: 200,000 bytes, byte i = (31 i + 7) mod 256. The host-side
/// check (rust_kernel/tools/m5-verify.sh) recomputes its md5 independently.
pub fn m5_pattern() -> Vec<u8> {
    let mut out: Vec<u8> = Vec::with_capacity(M5_PAYLOAD_LEN);
    let mut i: usize = 0;
    while i < M5_PAYLOAD_LEN
        invariant
            0 <= i <= M5_PAYLOAD_LEN,
            out@.len() == i,
        decreases M5_PAYLOAD_LEN - i,
    {
        out.push(m5_pattern_byte(i as u32));
        i += 1;
    }
    out
}

fn ascii_trim_lossy(raw: &[u8]) -> String {
    let trimmed = bytes_trim(raw);
    let mut out = String::new();
    let mut i: usize = 0;
    while i < trimmed.len()
        invariant
            0 <= i <= trimmed@.len(),
        decreases trimmed@.len() - i,
    {
        let c = trimmed[i];
        out.push(if c >= 0x20 && c < 0x7f { c as char } else { '?' });
        i += 1;
    }
    out
}

fn m5_file_path(i: usize) -> String {
    let mut p = String::from("/mnt/disk/rust-m5/f");
    push_dec_u64_padded(&mut p, i as u64, 2, '0');
    p
}

fn m5_file_body(i: usize) -> Vec<u8> {
    let mut s = String::from("file ");
    push_dec_u64(&mut s, i as u64);
    s.push('\n');
    vfs::vops::vec_from_slice(s.as_str().as_bytes())
}

fn storage_tests(rep: &crate::storage::Report) {
    use crate::storage;
    match &rep.initramfs {
        Some(u) => {
            let v = storage::ns();
            let init = v.resolve(v.root(), "/init", true).is_ok();
            let mut s = String::from("initramfs: unpacked ");
            push_dec_u64(&mut s, u.files as u64);
            s.push_str(" files, ");
            push_dec_u64(&mut s, u.dirs as u64);
            s.push_str(" dirs, ");
            push_dec_u64(&mut s, u.links as u64);
            s.push_str(" symlinks into rootfs; /init present");
            check_msg(u.files > 0 && init, s.as_str());
        }
        None => {
            let mut s = String::from("initramfs: none given");
            if let Some(n) = rep.initramfs_note {
                s.push_str(" (");
                s.push_str(n);
                s.push(')');
            }
            emit_skip(s.as_str());
        }
    }
    let v = storage::ns();
    let r = v.root();
    let up = match v.read_file(r, "/proc/uptime") {
        Ok(b) => b,
        Err(_) => Vec::new(),
    };
    let mut su = String::from("/proc/uptime: ");
    if up.is_empty() {
        su.push('?');
    } else {
        let t = ascii_trim_lossy(up.as_slice());
        su.push_str(t.as_str());
    }
    check_msg(!up.is_empty(), su.as_str());

    let online = match v.read_file(r, "/sys/devices/system/cpu/online") {
        Ok(b) => b,
        Err(_) => Vec::new(),
    };
    let mut so = String::from("/sys/devices/system/cpu/online: ");
    if online.is_empty() {
        so.push('?');
    } else {
        let t = ascii_trim_lossy(online.as_slice());
        so.push_str(t.as_str());
    }
    check_msg(!online.is_empty(), so.as_str());

    if !rep.disk {
        emit_skip("storage: no virtio-blk disk attached");
        return;
    }
    let Some(d) = storage::disk() else {
        check_msg(false, "ext4: disk missing");
        return;
    };
    let mut sd = String::from("virtio-blk: vda, ");
    push_dec_u64(&mut sd, d.capacity);
    sd.push_str(" sectors (");
    push_dec_u64(&mut sd, disk_capacity_mb(d.capacity));
    sd.push_str(" MB), found on PCI");
    emit_pass(sd.as_str());

    let mut sm = String::from("ext4: /dev/vda mounted on /mnt/disk (");
    if let Err(e) = rep.mounted {
        sm.push_str("err=");
        let neg_e: i64 = -(e as i64);
        #[verifier::truncate]
        let code: u64 = neg_e as u64;
        push_dec_u64(&mut sm, code);
    } else {
        sm.push_str("ok");
    }
    sm.push(')');
    check_msg(rep.mounted.is_ok(), sm.as_str());
    if rep.mounted.is_err() {
        return;
    }
    let mounts = match v.read_file(r, "/proc/mounts") {
        Ok(b) => b,
        Err(_) => Vec::new(),
    };
    check_msg(
        bytes_contains(mounts.as_slice(), b"/dev/vda /mnt/disk ext4"),
        "/proc/mounts lists /dev/vda on /mnt/disk as ext4",
    );
    let hello = v.read_file(r, "/mnt/disk/HELLO");
    let hello_ok = match hello {
        Ok(ref b) => bytes_eq(b.as_slice(), b"hello-from-ext4-on-virtio-blk\n"),
        Err(_) => false,
    };
    check_msg(
        hello_ok,
        "ext4: /mnt/disk/HELLO reads \"hello-from-ext4-on-virtio-blk\"",
    );

    // Write: a file, and a directory of files, replacing any from a previous run.
    let pat = m5_pattern();
    let t0 = time::now_ns();
    let w1 = v.write_file(r, "/mnt/disk/RUST-M5", pat.as_slice());
    let w2 = v.write_file(r, "/mnt/disk/RUST-M5.txt", b"written by the avos Rust kernel (Lane B, M5)\n");
    if let Ok(dir) = v.resolve(r, "/mnt/disk/rust-m5", true) {
        if let Ok(ents) = v.fs(dir).readdir(dir.ino) {
            let mut ei: usize = 0;
            while ei < ents.len()
                invariant
                    0 <= ei <= ents@.len(),
                decreases ents@.len() - ei,
            {
                let ename = ents[ei].name.as_str();
                if !vfs::vops::str_eq(ename, ".") && !vfs::vops::str_eq(ename, "..") {
                    let _ = v.unlink(dir, ename);
                }
                ei += 1;
            }
        }
        let _ = v.rmdir(r, "/mnt/disk/rust-m5");
    }
    let mk = v.mkdir(r, "/mnt/disk/rust-m5", 0o755);
    let mut fw: usize = 0;
    let mut fi: usize = 0;
    while fi < 50
        invariant
            0 <= fi <= 50usize,
            fw <= fi,
        decreases 50usize - fi,
    {
        let p = m5_file_path(fi);
        let body = m5_file_body(fi);
        if v.write_file(r, p.as_str(), body.as_slice()).is_ok() {
            fw += 1;
        }
        fi += 1;
    }
    let flush0 = d.flushes.load();
    let synced = v.sync_all();
    let ms = time::now_ns().saturating_sub(t0) / 1_000_000;
    let mut sw = String::from("ext4: wrote a 200,000-byte file, a note and 50 files in a new directory, synced (");
    push_dec_u64(&mut sw, ms);
    sw.push_str(" ms)");
    check_msg(
        w1.is_ok() && w2.is_ok() && mk.is_ok() && fw == 50 && synced.is_ok(),
        sw.as_str(),
    );
    check_msg(
        d.flushes.load() > flush0,
        "virtio-blk: sync issued a cache FLUSH to the device",
    );

    // Unmount and remount from the device: what is read now came off the disk.
    let Ok(at) = v.resolve(r, "/mnt/disk", true) else {
        check_msg(false, "ext4: resolve /mnt/disk failed");
        return;
    };
    let um = v.umount(at);
    let mm = crate::storage::mount_disk(&v, "/mnt/disk");
    let mut sum = String::from("ext4: umount and a fresh mount of /dev/vda (um=");
    sum.push_str(if um.is_ok() { "ok" } else { "err" });
    sum.push_str(", mm=");
    sum.push_str(if mm.is_ok() { "ok" } else { "err" });
    sum.push(')');
    check_msg(um.is_ok() && mm.is_ok(), sum.as_str());

    let back = v.read_file(r, "/mnt/disk/RUST-M5");
    let back_ok = match back {
        Ok(ref b) => bytes_eq(b.as_slice(), pat.as_slice()),
        Err(_) => false,
    };
    check_msg(
        back_ok,
        "ext4: the 200,000-byte file reads back intact after remount",
    );

    let mut files_ok = true;
    let mut ri: usize = 0;
    while ri < 50
        invariant
            0 <= ri <= 50usize,
        decreases 50usize - ri,
    {
        let p = m5_file_path(ri);
        let exp = m5_file_body(ri);
        match v.read_file(r, p.as_str()) {
            Ok(ref b) if bytes_eq(b.as_slice(), exp.as_slice()) => {}
            _ => {
                files_ok = false;
                break;
            }
        }
        ri += 1;
    }
    check_msg(files_ok, "ext4: all 50 files read back after remount");
    let _ = v.sync_all();
}

pub fn run(storage: &crate::storage::Report) -> bool {
    let mut hdr = String::from("avos-rust: M4 self-tests on ");
    push_dec_u64(&mut hdr, smp::num_online() as u64);
    hdr.push_str(" CPUs");
    emit_plain(hdr.as_str());
    cpus_online();
    timer_advances();
    hrtimer_resolution();
    parallel_workers();
    preemption();
    locks_under_contention();
    completion_ping_pong();
    exit_and_join();
    workqueues_and_ipis();
    rcu_grace_periods();
    lockdep_inverted_pair();
    cpu_hotplug();
    emit_plain("avos-rust: M5 self-tests");
    storage_tests(storage);
    let p = PASS.load();
    let f = FAIL.load();
    let s = SKIP.load();
    let mut summ = String::from("PASS=");
    push_dec_u64(&mut summ, p as u64);
    summ.push_str(" FAIL=");
    push_dec_u64(&mut summ, f as u64);
    summ.push_str(" SKIP=");
    push_dec_u64(&mut summ, s as u64);
    emit_plain(summ.as_str());
    let mut res = String::from("AVOS_M4_TEST_RESULT: ");
    res.push_str(if all_checks_passed(f) { "ALL PASS" } else { "FAILURES" });
    emit_plain(res.as_str());
    all_checks_passed(f)
}

} // verus!
