// SPDX-License-Identifier: Apache-2.0
//! Signals: sending, blocking, delivering, returning. Compare kernel/signal.c
//! and arch/arm64/kernel/signal.c (setup_rt_frame, rt_sigreturn). The frame
//! is arm64's `struct rt_sigframe` byte for byte -- siginfo, then a ucontext
//! whose uc_mcontext carries an fpsimd_context record -- because musl and
//! anything that inspects a ucontext read it.
extern crate alloc;
use crate::process::{self, current_thread, Process, Thread};
use crate::uaccess;
use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use uapi::PtRegs;
use vfs::errno::EAGAIN;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_proc::signal::*;

verus! {


/// From the calling process: si_pid and si_uid filled.
pub fn info_from_current(sig: u32, code: i32) -> Info {
    match current_thread() {
        Some(t) => info_with_sender(sig, code, t.process.pid, crate::sched::current_cred_uid_fast()),
        None => info(sig, code),
    }
}

/// Fast-path SI_USER / kill info when `pid` and `uid` are already known in the root PID namespace.
pub fn info_from_process_fast(sig: u32, code: i32, pid: u32, uid: u32) -> Info {
    info_with_sender(sig, code, pid, uid)
}

fn thread_comm_str(t: &Thread) -> alloc::string::String {
    match t.comm.try_lock_irqsave() {
        Some(c) => c.clone(),
        None => alloc::string::String::new(),
    }
}

fn proc_comm_str(p: &Process) -> alloc::string::String {
    match p.threads.try_lock_irqsave() {
        Some(th) => {
            let th_v = &*th;
            if th_v.is_empty() {
                alloc::string::String::new()
            } else {
                thread_comm_str(&th_v[0])
            }
        }
        None => alloc::string::String::new(),
    }
}

fn notify_parent_state(p: &Process, status: i32) {
    let parent = p.parent_proc();
    if let Some(parent) = parent {
        let esig = p.exit_signal.load();
        let (sa_handler, sa_flags) = {
            let sh = parent.sighand.lock_irqsave().clone();
            let act = sh.lock_irqsave()[SIGCHLD as usize];
            (act.sa_handler, act.sa_flags)
        };
        if should_notify_parent_chld(esig, sa_handler, sa_flags) {
            let vpid = parent.ns.lock_irqsave().pid.vpid_of(p.pid);
            let info = chld_info(vpid, p.cred().uid, status, p.utime_ns.load());
            if valid_sig(SIGCHLD) && !parent.zombie.load() {
                send_process_info_body(&parent, SIGCHLD, info, SIG_ANY_THREAD);
            }
        }
        parent.child_wq.wake_all();
    }
}

/// The processes in group `pgid`, with what will_become_orphaned_pgrp() and
/// has_stopped_jobs() look at. A process whose parent is gone counts as
/// init's child.
pub fn pgrp_members(pgid: u32) -> (out: Vec<PgrpMember>)
    ensures
        forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).pgid == pgid,
{
    let procs = process::all_processes();
    let mut out: Vec<PgrpMember> = Vec::new();
    let mut i: usize = 0;
    while i < procs.len()
        invariant
            0 <= i <= procs@.len(),
            forall|k: int| 0 <= k < out@.len() ==> (#[trigger] out@[k]).pgid == pgid,
        decreases procs@.len() - i,
    {
        let q = &procs[i];
        if q.pgid.load() == pgid {
            let (ppid, ppgid, psid) = match q.parent_proc() {
                Some(pp) => (pp.pid, pp.pgid.load(), pp.sid.load()),
                None => (1u32, 0u32, 0u32),
            };
            out.push(PgrpMember {
                pgid,
                pid: q.pid,
                sid: q.sid.load(),
                parent_pid: ppid,
                parent_pgid: ppgid,
                parent_sid: psid,
                alive: !q.zombie.load(),
                stopped: q.stopped.load(),
            });
        }
        i += 1;
    }
    out
}

/// What prepare_signal() does when a signal is sent, before it is queued:
/// SIGCONT ends a stop whatever the mask and drops queued stop signals, a stop
/// signal drops a queued SIGCONT, and SIGKILL wakes a stopped process.
fn handle_cont_or_kill(p: &Process, sig: u32) {
    if sig == SIGCONT {
        // Counted first: a stop signal already dequeued, whose stop has not
        // begun, sees this and abandons the stop (see StopProcess).
        let _ = p.cont_seq.fetch_add(1);
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
        let stop_bits = stop_signals_mask();
        {
            let mut g = p.sigq.lock_irqsave();
            sigq_remove_mask(&mut *g, stop_bits);
            let _ = p.pending.fetch_and(!stop_bits);
        }
        let ths = p.threads.lock_irqsave().clone();
        let mut ti: usize = 0;
        while ti < ths.len()
            invariant
                0 <= ti <= ths@.len(),
            decreases ths.len() - ti,
        {
            {
                let mut g = ths[ti].sigq.lock_irqsave();
                sigq_remove_mask(&mut *g, stop_bits);
                let _ = ths[ti].pending.fetch_and(!stop_bits);
            }
            ti += 1;
        }
        if p.stopped.swap(false) {
            p.stop_sig.store(0);
            p.stop_reported.store(false);
            p.continued.store(true);
            p.stop_wq.wake_all();
            let mut wi: usize = 0;
            while wi < ths.len()
                invariant
                    0 <= wi <= ths@.len(),
                decreases ths.len() - wi,
            {
                if let Some(task) = ths[wi].task_get() {
                    crate::sched::wake_up(&task);
                }
                wi += 1;
            }
            // Linux reports CLD_CONTINUED from get_signal() of the continued
            // process, which an exiting one never reaches.
            if !p.exiting.load() {
                notify_parent_state(p, 0xffff);
            }
        }
    } else if is_stop_signal(sig) {
        // Stamped before it is queued, so a SIGCONT sent after this signal
        // has a higher count than its stamp.
        let k = (sig - SIGSTOP) as usize;
        p.stop_stamp[k].store(p.cont_seq.load());
        let cont_bit = bit(SIGCONT);
        {
            let mut g = p.sigq.lock_irqsave();
            sigq_remove_mask(&mut *g, cont_bit);
            let _ = p.pending.fetch_and(!cont_bit);
        }
        let ths = p.threads.lock_irqsave().clone();
        let mut ti: usize = 0;
        while ti < ths.len()
            invariant
                0 <= ti <= ths@.len(),
            decreases ths.len() - ti,
        {
            {
                let mut g = ths[ti].sigq.lock_irqsave();
                sigq_remove_mask(&mut *g, cont_bit);
                let _ = ths[ti].pending.fetch_and(!cont_bit);
            }
            ti += 1;
        }
    } else if sig == SIGKILL {
        p.stopped.store(false);
        p.stop_wq.wake_all();
        let ths = p.threads.lock_irqsave().clone();
        let mut wi: usize = 0;
        while wi < ths.len()
            invariant
                0 <= wi <= ths@.len(),
            decreases ths.len() - wi,
        {
            if let Some(task) = ths[wi].task_get() {
                crate::sched::wake_up(&task);
            }
            wi += 1;
        }
    }
}

/// Queue `info` for `sig` on `q`: a standard signal already pending is not
/// queued again; a real-time one always is (up to RLIMIT_SIGPENDING-ish).
fn enqueue(q: &SpinLock<Vec<(u32, Info)>>, pending: &AtomicU64Cell, sig: u32, info: Info) {
    let mut g = q.lock_irqsave();
    let was = (pending.fetch_or(bit(sig)) & bit(sig)) != 0;
    enqueue_sigq_entry(&mut *g, was, sig, info);
}

/// Take one `sig` from `q`, clearing its pending bit when none are left.
fn dequeue(q: &SpinLock<Vec<(u32, Info)>>, pending: &AtomicU64Cell, sig: u32) -> Info {
    let i = {
        let mut g = q.lock_irqsave();
        let (i, still_has) = dequeue_sigq_entry(&mut *g, sig);
        // Under the queue's lock, as enqueue() sets it: cleared after it, a
        // signal sent in between would be lost.
        if !still_has { let _ = pending.fetch_and(!bit(sig)); }
        i
    };
    if info_code(&i) == SI_TIMER {
        let mut out = i;
        let id = decode_si_timer_id(&out);
        if let Some(t) = current_thread() {
            let p = t.process.clone();
            let meta = match p.timers.lock_irqsave().get(&id) {
                Some(tm) => Some((tm.clock, tm.creator_tid)),
                None => None,
            };
            let now_opt = match meta {
                Some((clk, ctid)) => Some(clock_now_for(&p, clk, ctid)),
                None => None,
            };
            let rearm = {
                let mut ts = p.timers.lock_irqsave();
                if let Some(tm) = ts.get_mut(&id) {
                    // posixtimer_rearm() forwards the timer before the overrun is
                    // reported, so the periods missed while queued count here.
                    let mut total = tm.overrun;
                    tm.overrun = 0;
                    tm.queued = false;
                    let rearm_at = if tm.expiry != 0 && tm.interval > 0 {
                        let now = match now_opt {
                            Some(n) => n,
                            None => clock_now_for(&p, tm.clock, tm.creator_tid),
                        };
                        if now >= tm.expiry {
                            // tm.expiry itself passed unsignalled: hrtimer_forward()
                            // counts it with the later periods.
                            let (missed, next_exp) = timer_next_expiry_step(tm.expiry, tm.interval, now);
                            total = timer_clamp_overrun_add(total, missed, 1);
                            tm.expiry = next_exp;
                        }
                        Some((tm.expiry, tm.gen, tm.clock))
                    } else {
                        None
                    };
                    tm.last_overrun = total;
                    out = patch_timer_si_overrun(out, total);
                    rearm_at
                } else {
                    None
                }
            };
            if let Some((at, gen, clock)) = rearm {
                let ctid = match p.timers.lock_irqsave().get(&id) {
                    Some(tm) => tm.creator_tid,
                    None => 0,
                };
                let now = clock_now_for(&p, clock, ctid);
                let adj = timer_min_rearm_at(at, now);
                timer_arm(&p, id, adj, gen, clock);
            }
        }
        out
    } else {
        i
    }
}

pub fn send_thread(t: &Arc<Thread>, sig: u32) { send_thread_info(t, sig, info(sig, SI_KERNEL)) }

pub fn send_thread_info(t: &Arc<Thread>, sig: u32, i: Info) {
    if !valid_sig(sig) { return; }
    handle_cont_or_kill(&t.process, sig);
    let sigmask = t.sigmask.load();
    let sigwait_mask = t.sigwait_mask.load();
    let traced = t.ptracer_pid.load() != 0;
    let sa_handler = if t.process.pid == 1 {
        let h = t.process.sighand.lock_irqsave().clone();
        let a = h.lock_irqsave()[sig as usize];
        a.sa_handler
    } else {
        SIG_DFL
    };
    let sig_errno = vfs::vops::i32_from_le([i[4], i[5], i[6], i[7]]);
    let sig_code = info_code(&i);
    if should_drop_thread_signal(sig, t.process.pid, sa_handler, sigmask, sigwait_mask, traced) {
        crate::trace::on_signal_generate(sig, sig_errno, sig_code, || thread_comm_str(t), t.tid, 0, 1);
        return;
    }
    enqueue(&t.sigq, &t.pending, sig, i);
    crate::trace::on_signal_generate(sig, sig_errno, sig_code, || thread_comm_str(t), t.tid, 0, 0);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
    if sig == SIGKILL {
        crate::cgroup::wake_freezer_waiters();
    }
    if t.process.has_signalfd.load_relaxed() {
        t.process.signalfd_hub.notify();
        if crate::anon::SIGNALFD_CROSS_PROC.load_relaxed() {
            crate::anon::global_poll_hub().notify();
        }
    }
    if let Some(task) = t.task_get() {
        crate::sched::wake_up(&task);
        if task.on_cpu.load_relaxed() {
            let tcpu = task.cpu.load_relaxed();
            if tcpu < crate::percpu::MAX_CPUS {
                crate::sched::resched_cpu(tcpu);
            }
        }
    }
}

pub fn send_current_thread(sig: u32) {
    if let Some(t) = current_thread() { send_thread(&t, sig); }
}

pub fn send_process(p: &Arc<Process>, sig: u32) { send_process_info(p, sig, info(sig, SI_KERNEL)) }

pub fn send_process_info(p: &Arc<Process>, sig: u32, i: Info) {
    send_process_info_to(p, sig, i, SIG_ANY_THREAD);
}

/// Which thread a process's signal wakes, before the first that takes it.
/// Linux sends a timer's signal to the thread the timer interrupted
/// (posixtimer_get_target(), check_process_timers()), so that it does not
/// wake an idle one.
#[derive(Clone, Copy)]
pub struct SigTarget {
    /// This thread, if it is running: the one a thread's CPU clock counts. 0: none.
    pub tid: u32,
    /// The current thread.
    pub current: bool,
    /// Any running thread. A CPU timer here can fire on another CPU than the
    /// one that uses the time.
    pub running: bool,
}

const SIG_ANY_THREAD: SigTarget = SigTarget { tid: 0, current: false, running: false };

pub fn send_process_info_to(p: &Arc<Process>, sig: u32, i: Info, to: SigTarget) {
    if !valid_sig(sig) || p.zombie.load() { return; }
    handle_cont_or_kill(p, sig);
    send_process_info_body(p, sig, i, to);
}

/// The index in `ths` of the thread to wake for a process's `sig`.
fn signal_wake_index(ths: &Vec<Arc<Thread>>, sig: u32, to: SigTarget, cur_tid: u32) -> (r: Option<usize>)
    ensures
        r matches Some(i) ==> i < ths@.len(),
{
    let n = ths.len();
    let mut best: Option<usize> = None;
    let mut best_rank: u32 = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == ths@.len(),
            best matches Some(b) ==> b < n,
        decreases n - i,
    {
        let t = &ths[i];
        if should_wake_thread_for_process_sig(sig, t.sigmask.load(), t.sigwait_mask.load()) {
            let on_cpu = match t.task_get() {
                Some(task) => task.on_cpu.load_relaxed(),
                None => false,
            };
            let rank: u32 = if on_cpu && to.tid != 0 && t.tid == to.tid {
                4
            } else if to.current && cur_tid != 0 && t.tid == cur_tid {
                3
            } else if on_cpu && to.running {
                2
            } else {
                1
            };
            if rank > best_rank {
                best = Some(i);
                best_rank = rank;
            }
        }
        i += 1;
    }
    best
}

pub fn send_self_user_signal(sig: u32, cur_pid: u32) -> Result<(), i32> {
    let t = match current_thread() {
        Some(th) => th,
        None => return Err(vfs::errno::ESRCH),
    };
    let p = &t.process;
    if p.zombie.load_relaxed() {
        return Ok(());
    }
    if sig == 0 {
        return Ok(());
    }
    let si = info_from_process_fast(sig, SI_USER, cur_pid, crate::sched::current_cred_uid_fast());
    if valid_sig(sig)
        && sig != SIGKILL
        && !is_stop_signal(sig)
        && sig != SIGCONT
        && p.thread_count.load_relaxed() == 1
        && t.ptracer_pid.load_relaxed() == 0
    {
        let fast_caught = p.sighand_unshared.load_relaxed()
            && (p.sig_caught_mask.load_relaxed() & bit(sig)) != 0;
        let caught = if fast_caught {
            true
        } else {
            let sa_handler = {
                let h = p.sighand.lock_irqsave().clone();
                let a = h.lock_irqsave()[sig as usize];
                a.sa_handler
            };
            sa_handler != SIG_DFL && sa_handler != SIG_IGN
        };
        if caught {
            enqueue(&p.sigq, &p.pending, sig, si);
            crate::trace::on_signal_generate(sig, 0, SI_USER, || proc_comm_str(p), p.pid, 1, 0);
            if p.has_signalfd.load_relaxed() {
                p.signalfd_hub.notify();
                if crate::anon::SIGNALFD_CROSS_PROC.load_relaxed() {
                    crate::anon::global_poll_hub().notify();
                }
            }
            return Ok(());
        }
    }
    send_process_info(p, sig, si);
    Ok(())
}

fn send_process_info_body(p: &Arc<Process>, sig: u32, i: Info, to: SigTarget)
    requires spec_valid_sig(sig),
{
    // an ignored signal is dropped -- unless blocked everywhere or being waited
    // on by sigtimedwait (sig_ignored() skips blocked signals, even for init)
    let cur_t = current_thread();
    let self_single = match &cur_t {
        Some(ct) => ct.process.pid == p.pid,
        None => false,
    };
    let (sigwait, blocked_all, traced, is_single_self) = {
        let th = p.threads.lock_irqsave();
        let ths = &*th;
        let tn = ths.len();
        if self_single && tn == 1 {
            let ct = &ths[0];
            let sw = (ct.sigwait_mask.load_relaxed() & bit(sig)) != 0;
            let ba = (ct.sigmask.load_relaxed() & bit(sig)) != 0;
            let tr = ct.ptracer_pid.load_relaxed() != 0;
            (sw, ba, tr, true)
        } else {
            let mut sw = false;
            let mut ba = !ths.is_empty();
            let mut tr = false;
            let mut ti: usize = 0;
            while ti < tn
                invariant
                    0 <= ti <= tn,
                    tn == ths@.len(),
                decreases tn - ti,
            {
                if (ths[ti].sigwait_mask.load() & bit(sig)) != 0 {
                    sw = true;
                }
                if (ths[ti].sigmask.load() & bit(sig)) == 0 {
                    ba = false;
                }
                if ths[ti].ptracer_pid.load_relaxed() != 0 {
                    tr = true;
                }
                ti += 1;
            }
            (sw, ba, tr, false)
        }
    };
    let sa_handler = {
        let h = p.sighand.lock_irqsave().clone();
        let a = h.lock_irqsave()[sig as usize];
        a.sa_handler
    };
    let sig_errno = vfs::vops::i32_from_le([i[4], i[5], i[6], i[7]]);
    let sig_code = info_code(&i);
    if should_drop_process_signal(sig, p.pid, sa_handler, sigwait, blocked_all, traced) {
        crate::trace::on_signal_generate(sig, sig_errno, sig_code, || proc_comm_str(p), p.pid, 1, 1);
        return;
    }
    enqueue(&p.sigq, &p.pending, sig, i);
    crate::trace::on_signal_generate(sig, sig_errno, sig_code, || proc_comm_str(p), p.pid, 1, 0);
    if sig == SIGKILL {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
        crate::cgroup::wake_freezer_waiters();
    }
    if p.has_signalfd.load_relaxed() {
        p.signalfd_hub.notify();
        if crate::anon::SIGNALFD_CROSS_PROC.load_relaxed() {
            crate::anon::global_poll_hub().notify();
        }
    }
    if is_single_self {
        return;
    }
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
    // wake a thread that does not block it or is waiting for it, or all if SIGKILL / stop signal
    let wake_all = sig == SIGKILL || is_stop_signal(sig);
    let ths = p.threads.lock_irqsave();
    let thv = &*ths;
    let tn = thv.len();
    let cur_tid = match &cur_t {
        Some(ct) => ct.tid,
        None => 0,
    };
    let one = if wake_all { None } else { signal_wake_index(thv, sig, to, cur_tid) };
    let mut ti: usize = match one {
        Some(k) => k,
        None => if wake_all { 0 } else { tn },
    };
    while ti < tn
        invariant
            0 <= ti <= tn,
            tn == thv@.len(),
        decreases tn - ti,
    {
        let t = &thv[ti];
        if wake_all || one.is_some() {
            if let Some(task) = t.task_get() {
                crate::sched::wake_up(&task);
                if task.on_cpu.load_relaxed() {
                    let tcpu = task.cpu.load_relaxed();
                    if tcpu < crate::percpu::MAX_CPUS {
                        crate::sched::resched_cpu(tcpu);
                    }
                }
            }
            if !wake_all { break; }
        }
        ti += 1;
    }
}

/// Pause calling thread while its process is group-stopped (`locks_held() == 0` required).
#[verifier::exec_allows_no_decreases_clause]
pub fn maybe_stop_current() {
    if crate::sched::locks_held() != 0 {
        return;
    }
    let t = match current_thread() {
        Some(th) => th,
        None => return,
    };
    let p = &t.process;
    // do_jobctl_trap(): a traced thread takes part in a group stop by
    // stopping for its tracer, once per group stop, with the stop signal as
    // its code (and PTRACE_EVENT_STOP when seized). When the tracer resumes
    // it, it runs while untraced threads stay stopped, and the signal the
    // tracer resumes it with is dropped (p82.c).
    if t.ptracer_pid.load_relaxed() != 0 {
        let seq = p.gstop_seq.load();
        if p.stopped.load()
            && t.gstop_trapped_seq.load() != seq
            && !has_fatal_signal(t.pending.load(), p.pending.load(), p.exiting.load())
        {
            t.gstop_trapped_seq.store(seq);
            let sig = p.stop_sig.load();
            let sig = if sig <= 64 { sig } else { SIGSTOP };
            let seized = t.ptrace_seized.load();
            let code = group_stop_trap_code(sig, seized);
            if seized {
                // ptrace_do_notify(): the stop signal, its code, and the
                // tracee's pid and uid.
                let mut si = info(sig, code as i32);
                let self_vtid = p.ns.lock_irqsave().pid.vpid_of(t.tid);
                crate::ptrace::ptrace_put_u32_le(&mut si, 16, self_vtid);
                crate::ptrace::ptrace_put_u32_le(&mut si, 20, crate::nsproxy::uid_to_ns(crate::perm::current_uid()));
                *t.ptrace_siginfo.lock_irqsave() = si;
            }
            t.ptrace_no_siginfo.store(!seized);
            t.ptrace_stop_sig.store(code);
            t.ptrace_stop_reported.store(false);
            t.ptrace_resume_sig.store(0);
            t.ptrace_stopped.store(true);
            // No stop for a tracer that has exited (see ptrace_notify_event()).
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if t.ptracer_pid.load() == 0 {
                t.ptrace_stopped.store(false);
            } else {
                let tpid = t.ptracer_pid.load();
                if let Some(tracer) = process::find_process(tpid) {
                    let (sa_handler, sa_flags) = {
                        let sh = tracer.sighand.lock_irqsave().clone();
                        let act = sh.lock_irqsave()[SIGCHLD as usize];
                        (act.sa_handler, act.sa_flags)
                    };
                    if should_send_chld_sig(sa_handler, sa_flags) {
                        // do_notify_parent_cldstop(for_ptracer, CLD_STOPPED)
                        let vpid = tracer.ns.lock_irqsave().pid.vpid_of(t.tid);
                        let cinfo = chld_info(vpid, p.cred().uid, crate::process::encode_wait_stop(sig), p.utime_ns.load());
                        send_process_info(&tracer, SIGCHLD, cinfo);
                    }
                    tracer.child_wq.wake_all();
                }
                while t.ptrace_stopped.load()
                    && ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) == 0
                {
                    t.ptrace_wq.wait_until(|| {
                        !t.ptrace_stopped.load()
                            || ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) != 0
                    });
                }
            }
            t.ptrace_no_siginfo.store(false);
            let _ = t.ptrace_resume_sig.swap(0);
        }
        if t.ptracer_pid.load() != 0 {
            return;
        }
    }
    while should_continue_group_stop_wait(
        p.stopped.load() && !(t.ptracer_pid.load_relaxed() != 0 && t.gstop_trapped_seq.load() == p.gstop_seq.load()),
        t.pending.load(),
        p.pending.load(),
        p.exiting.load(),
    ) {
        p.stop_wq.wait_until(|| {
            !should_continue_group_stop_wait(
                p.stopped.load(),
                t.pending.load(),
                p.pending.load(),
                p.exiting.load(),
            )
        });
    }
}

/// True if `do_signal()` / return-to-user work has pending signals or group/ptrace stop.
pub fn exit_work_pending() -> bool {
    let deliv = pending_for_current();
    match current_thread() {
        // A traced thread that has trapped for this group stop runs on.
        Some(t) => has_exit_work(
            deliv,
            t.process.stopped.load()
                && !(t.ptracer_pid.load_relaxed() != 0
                    && t.gstop_trapped_seq.load() == t.process.gstop_seq.load()),
            t.ptrace_stopped.load(),
        ),
        None => has_exit_work(deliv, false, false),
    }
}

/// Any unblocked signal or ptrace interrupt pending for the calling thread?
pub fn pending_for_current() -> bool {
    match current_thread() {
        Some(t) => {
            t.ptrace_interrupt.load_relaxed()
                || deliverable_nonzero(
                    t.pending.load(),
                    t.process.pending.load(),
                    t.sigmask.load(),
                )
        }
        None => false,
    }
}

/// Whether `deliverable` holds a signal whose action in `acts` is the default and kills.
/// Linux's complete_signal() turns such a signal into SIGKILL for the group when it is
/// queued to an untraced process, so fatal_signal_pending() and TASK_KILLABLE waits see
/// it; Levia keeps the original signal, so a killable wait asks this.
pub fn default_fatal_in(deliverable: u64, acts: &[uapi::Sigaction; 65]) -> (yes: bool)
    ensures
        deliverable == 0u64 ==> !yes,
{
    if deliverable == 0 {
        return false;
    }
    let mut sig: u32 = 1;
    while sig <= 64
        invariant
            1 <= sig <= 65,
            deliverable != 0u64,
        decreases 65 - sig,
    {
        if (deliverable & bit(sig)) != 0 && acts[sig as usize].sa_handler == SIG_DFL && kills_by_default(sig) {
            return true;
        }
        sig += 1;
    }
    false
}

/// Fatal signal (SIGKILL) pending or process already exiting.
pub fn fatal_pending_for_current() -> bool {
    match current_thread() {
        Some(t) => has_fatal_signal(
            t.pending.load(),
            t.process.pending.load(),
            t.process.exiting.load(),
        ),
        None => false,
    }
}

fn log_unhandled_signal(t: &Thread, sig: u32, addr: u64, esr: u64, regs: &PtRegs) {
    let comm = t.comm.lock_irqsave().clone();
    let mut l1 = crate::console::KLine::new();
    l1.push_str(&comm);
    l1.push_str("[");
    l1.push_dec_u64(t.tid as u64);
    l1.push_str("]: unhandled signal ");
    l1.push_dec_u64(sig as u64);
    l1.push_str(" code 0x0 at 0x");
    l1.push_hex_u64(addr);
    l1.push_str(", pc 0x");
    l1.push_hex_u64(regs.user_regs.pc);
    l1.push_str(" sp 0x");
    l1.push_hex_u64(regs.user_regs.sp);
    l1.push_str(" lr 0x");
    l1.push_hex_u64(regs.user_regs.regs[30]);
    l1.push_str(" esr 0x");
    l1.push_hex_u64(esr);
    l1.print_line();

    let r = &regs.user_regs.regs;
    let insn: u32 = match crate::uaccess::read_val(regs.user_regs.pc) {
        Ok(v) => v,
        Err(_) => 0,
    };
    let mut l2 = crate::console::KLine::new();
    l2.push_str("  insn ");
    l2.push_hex_u64(insn as u64);
    l2.push_str(" x0 "); l2.push_hex_u64(r[0]);
    l2.push_str(" x1 "); l2.push_hex_u64(r[1]);
    l2.push_str(" x2 "); l2.push_hex_u64(r[2]);
    l2.push_str(" x3 "); l2.push_hex_u64(r[3]);
    l2.push_str(" x4 "); l2.push_hex_u64(r[4]);
    l2.push_str(" x5 "); l2.push_hex_u64(r[5]);
    l2.push_str(" x8 "); l2.push_hex_u64(r[8]);
    l2.push_str(" x19 "); l2.push_hex_u64(r[19]);
    l2.push_str(" x20 "); l2.push_hex_u64(r[20]);
    l2.push_str(" x21 "); l2.push_hex_u64(r[21]);
    l2.push_str(" x29 "); l2.push_hex_u64(r[29]);
    l2.print_line();
}

/// Synchronous fault signal with explicit `esr_el1` value recorded for `esr_context`.
pub fn force_with_esr(regs: &mut PtRegs, sig: u32, addr: u64, esr: u64, code: i32) {
    if !valid_sig(sig) { return; }
    let t = match current_thread() {
        Some(th) => th,
        None => return,
    };
    let p = t.process.clone();
    let h = p.sighand.lock_irqsave().clone();
    let unhandled = {
        let a = h.lock_irqsave();
        a[sig as usize].sa_handler == SIG_DFL || a[sig as usize].sa_handler == SIG_IGN
    };
    if unhandled && t.ptracer_pid.load() == 0 {
        log_unhandled_signal(&t, sig, addr, esr, regs);
    }
    let cur_mask = t.sigmask.load();
    let (new_mask, i) = {
        let mut acts = h.lock_irqsave();
        let (reset_to_dfl, new_mask, si) = match prepare_force_sig(sig, acts[sig as usize].sa_handler, cur_mask, addr) {
            Some(v) => v,
            None => return,
        };
        if reset_to_dfl {
            let mut a_copy = acts[sig as usize];
            a_copy.sa_handler = SIG_DFL;
            acts[sig as usize] = a_copy;
        }
        let mut si_coded = si;
        if code != 0 {
            let cu = code as u32;
            si_coded[8] = (cu & 0xff) as u8;
            si_coded[9] = ((cu >> 8) & 0xff) as u8;
            si_coded[10] = ((cu >> 16) & 0xff) as u8;
            si_coded[11] = ((cu >> 24) & 0xff) as u8;
        }
        (new_mask, si_coded)
    };
    t.sigmask.store(new_mask);
    t.fault_addr.store(addr);
    t.fault_esr.store(esr);
    enqueue(&t.sigq, &t.pending, sig, i);
}

/// force_sig_info_to_task(HANDLER_CURRENT) with the caller's siginfo: a
/// blocked or ignored signal is unblocked and reset to SIG_DFL, so it is
/// always taken (force_sig_seccomp()).
pub fn force_info(sig: u32, i: Info) -> (queued: bool)
    ensures
        queued ==> (1u32 <= sig && sig <= 64u32),
{
    if !valid_sig(sig) { return false; }
    let t = match current_thread() {
        Some(th) => th,
        None => return false,
    };
    let h = t.process.sighand.lock_irqsave().clone();
    let cur_mask = t.sigmask.load();
    let new_mask = {
        let mut acts = h.lock_irqsave();
        let (reset_to_dfl, new_mask, _) = match prepare_force_sig(sig, acts[sig as usize].sa_handler, cur_mask, 0) {
            Some(v) => v,
            None => return false,
        };
        if reset_to_dfl {
            let mut a_copy = acts[sig as usize];
            a_copy.sa_handler = SIG_DFL;
            acts[sig as usize] = a_copy;
        }
        new_mask
    };
    t.sigmask.store(new_mask);
    enqueue(&t.sigq, &t.pending, sig, i);
    true
}

/// A synchronous fault: the signal must be taken, so a blocked or ignored
/// one reverts to its default (force_sig_fault()).
pub fn force(regs: &mut PtRegs, sig: u32, addr: u64) {
    let esr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadEsrEl1, 0);
    force_with_esr(regs, sig, addr, esr, 0);
}

#[derive(Clone, Copy)]
struct RestartBlock {
    deadline_ns: u64,
    clockid: u32,
    rmtp: u64,
}
exec static RESTART_CLASS: LockClass = LockClass::new("signal_restart_block");
exec static RESTART_BLOCKS: SpinLock<BTreeMap<u32, RestartBlock>> = SpinLock::new(&RESTART_CLASS, BTreeMap::new());
exec static RESTART_BLOCKS_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

/// Save thread restart state before returning `-ERESTART_RESTARTBLOCK`.
pub fn set_restart_block(deadline_ns: u64, clockid: u32, rmtp: u64) {
    if let Some(t) = current_thread() {
        RESTART_BLOCKS.lock_irqsave().insert(t.tid, RestartBlock { deadline_ns, clockid, rmtp });
        RESTART_BLOCKS_ACTIVE.store(true);
    }
}

/// `__NR_restart_syscall` (ARM64 128): resume interrupted `clock_nanosleep` with original deadline.
pub fn sys_restart_syscall() -> i64 {
    let t = match current_thread() {
        Some(th) => th,
        None => return -(EINTR as i64),
    };
    let rb = {
        let mut g = RESTART_BLOCKS.lock_irqsave();
        let r = g.remove(&t.tid);
        if g.is_empty() {
            RESTART_BLOCKS_ACTIVE.store(false);
        }
        match r {
            Some(r) => r,
            None => return -(EINTR as i64),
        }
    };
    let _ = rb.clockid;
    if crate::time::sleep_until_interruptible(rb.deadline_ns) {
        return 0;
    }
    if rb.rmtp != 0 {
        let ts = restart_remaining_timespec(rb.deadline_ns, crate::time::now_ns());
        let _ = uaccess::write_val(rb.rmtp, &ts);
    }
    RESTART_BLOCKS.lock_irqsave().insert(t.tid, rb);
    RESTART_BLOCKS_ACTIVE.store(true);
    -(ERESTART_RESTARTBLOCK as i64)
}

// ---- the frame ------------------------------------------------------------------

/// `rt_sigreturn()`: the frame is at the user's sp.
pub fn sigreturn(regs: &mut PtRegs) -> i64 {
    let t = match current_thread() {
        Some(th) => th,
        None => return -22,
    };
    let sp = regs.user_regs.sp;
    if !sigreturn_sp_aligned(sp) {
        force(regs, SIGSEGV, sp);
        return 0;
    }
    let mut fbuf = [0u8; COMPACT_FRAME_SIZE];
    if uaccess::copy_from_user(&mut fbuf, sp).is_err() {
        force(regs, SIGSEGV, sp);
        return 0;
    }
    let (restored_mask, fp_opt, need_full) = unpack_rt_sigframe_slice(&fbuf, regs);
    let (restored_mask, fp_opt) = if !need_full {
        (restored_mask, fp_opt)
    } else {
        let mut f = vfs::vops::vec_zeroed(FRAME_SIZE as usize);
        if uaccess::copy_from_user(&mut f, sp).is_err() {
            force(regs, SIGSEGV, sp);
            return 0;
        }
        unpack_rt_sigframe(&f, regs)
    };
    if t.sigmask.load_relaxed() != restored_mask {
        t.sigmask.store(restored_mask);
    }
    if let Some(fp_vals) = fp_opt {
        t.fp_restore(&fp_vals);
        crate::sched::load_fp_now(&t);
    }
    regs.user_regs.regs[0] as i64
}

fn expand_core_pattern(pat: &str, vpid: u32, comm: &str) -> alloc::string::String {
    let pb = pat.as_bytes();
    let plen = pb.len();
    let mut out: Vec<u8> = Vec::new();
    let mut pi: usize = 0;
    while pi < plen
        invariant
            0 <= pi <= plen,
            plen == pb@.len(),
        decreases plen - pi,
    {
        if pb[pi] == b'%' {
            if pi + 1 < plen {
                let nc = pb[pi + 1];
                if nc == b'p' {
                    let mut ds = alloc::string::String::new();
                    vfs::vops::push_dec_u64(&mut ds, vpid as u64);
                    vfs::vops::vec_extend_from_slice(&mut out, ds.as_str().as_bytes());
                } else if nc == b'e' {
                    vfs::vops::vec_extend_from_slice(&mut out, comm.as_bytes());
                } else if nc == b'%' {
                    out.push(b'%');
                } else {
                    out.push(b'%');
                    out.push(nc);
                }
                pi += 2;
            } else {
                out.push(b'%');
                pi += 1;
            }
        } else {
            out.push(pb[pi]);
            pi += 1;
        }
    }
    match vfs::vops::bytes_to_utf8_string(out) {
        Ok(s) => s,
        Err(_) => alloc::string::String::new(),
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn deliver_signal_loop(regs: &mut PtRegs, mut handled_ret: Option<i64>) -> Option<i32> {
    let t = match current_thread() {
        Some(th) => th,
        None => return None,
    };
    let p = &t.process;
    let continue_addr: u64 = regs.user_regs.pc;
    let mut pre_restarted = false;
    if let Some(r) = handled_ret {
        if is_restart_errno(r) {
            restart(regs);
            pre_restarted = true;
        }
    }
    loop {
        if t.ptrace_interrupt.swap(false) && t.ptracer_pid.load_relaxed() != 0 {
            let stop_sig: u32 = SIGTRAP | (128u32 << 8);
            // ptrace_do_notify(): si_code is the stop's exit code.
            let si = info(SIGTRAP, stop_sig as i32);
            *t.ptrace_siginfo.lock_irqsave() = si;
            t.ptrace_stop_sig.store(stop_sig);
            t.ptrace_stop_reported.store(false);
            t.ptrace_resume_sig.store(0);
            t.ptrace_stopped.store(true);
            // No stop for a tracer that has exited (see ptrace_notify_event()).
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if t.ptracer_pid.load() == 0 {
                t.ptrace_stopped.store(false);
                continue;
            }
            let tpid = t.ptracer_pid.load();
            if let Some(tracer) = process::find_process(tpid) {
                let (sa_handler, sa_flags) = {
                    let sh = tracer.sighand.lock_irqsave().clone();
                    let act = sh.lock_irqsave()[SIGCHLD as usize];
                    (act.sa_handler, act.sa_flags)
                };
                if should_send_chld_sig(sa_handler, sa_flags) {
                    let vpid = tracer.ns.lock_irqsave().pid.vpid_of(t.tid);
                    let cinfo = chld_trapped_info(vpid, p.cred().uid, stop_sig, p.utime_ns.load());
                    send_process_info(&tracer, SIGCHLD, cinfo);
                }
                tracer.child_wq.wake_all();
            }
            while t.ptrace_stopped.load()
                && ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) == 0
            {
                t.ptrace_wq.wait_until(|| {
                    !t.ptrace_stopped.load()
                        || ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) != 0
                });
            }
            if ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) != 0 {
                return Some(SIGKILL as i32);
            }
            if pre_restarted && regs.user_regs.pc != continue_addr.wrapping_sub(4) {
                handled_ret = None;
                pre_restarted = false;
            }
            let rsig = t.ptrace_resume_sig.swap(0);
            if valid_sig(rsig) {
                send_thread(&t, rsig);
            }
            continue;
        }
        let blocked = t.sigmask.load_relaxed();
        let own = t.pending.load_relaxed();
        let shared = p.pending.load_relaxed();
        let (mut sig, from_own) = match next_deliverable_pair(own, shared, blocked) {
            Some(pair) => pair,
            None => {
                if t.has_saved_mask.load_relaxed() {
                    t.has_saved_mask.store(false);
                    if let Some(saved) = vfs::vops::mem_replace(&mut *t.saved_mask.lock_irqsave(), None) {
                        t.sigmask.store(sanitize_sigmask(saved));
                    }
                }
                if let Some(r) = handled_ret {
                    if pre_restarted {
                        if r == -(ERESTART_RESTARTBLOCK as i64) {
                            regs.user_regs.regs[8] = NR_RESTART_SYSCALL;
                        }
                    } else {
                        apply_pending_restart_no_signal(regs, r);
                    }
                }
                return None;
            }
        };
        let mut si = if from_own { dequeue(&t.sigq, &t.pending, sig) } else { dequeue(&p.sigq, &p.pending, sig) };
        // A stop signal the tracer resumes with is checked against SIGCONTs
        // sent since this stop began, not since the signal was sent: SIGCONT
        // during a signal-delivery stop clears JOBCTL_STOP_DEQUEUED, which
        // ptrace_signal() sets, but one sent before it does not (p81.c).
        let mut from_tracer = false;
        let mut cont_snap: u64 = 0;
        if sig != SIGKILL && t.ptracer_pid.load_relaxed() != 0 {
            *t.ptrace_siginfo.lock_irqsave() = si;
            t.ptrace_stop_sig.store(sig);
            t.ptrace_stop_reported.store(false);
            t.ptrace_resume_sig.store(0);
            cont_snap = p.cont_seq.load();
            t.ptrace_stopped.store(true);
            // No stop for a tracer that has exited (see
            // ptrace_notify_event()): the signal is acted on as if untraced.
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if t.ptracer_pid.load() == 0 {
                t.ptrace_stopped.store(false);
            } else {
                let tpid = t.ptracer_pid.load();
                if let Some(tracer) = process::find_process(tpid) {
                    let (sa_handler, sa_flags) = {
                        let sh = tracer.sighand.lock_irqsave().clone();
                        let act = sh.lock_irqsave()[SIGCHLD as usize];
                        (act.sa_handler, act.sa_flags)
                    };
                    if should_send_chld_sig(sa_handler, sa_flags) {
                        let vpid = tracer.ns.lock_irqsave().pid.vpid_of(t.tid);
                        let cinfo = chld_trapped_info(vpid, p.cred().uid, sig, p.utime_ns.load());
                        send_process_info(&tracer, SIGCHLD, cinfo);
                    }
                    tracer.child_wq.wake_all();
                }
                while t.ptrace_stopped.load()
                    && ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) == 0
                {
                    t.ptrace_wq.wait_until(|| {
                        !t.ptrace_stopped.load()
                            || ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) != 0
                    });
                }
                if ((p.pending.load() | t.pending.load()) & bit(SIGKILL)) != 0 {
                    return Some(SIGKILL as i32);
                }
                if pre_restarted && regs.user_regs.pc != continue_addr.wrapping_sub(4) {
                    handled_ret = None;
                    pre_restarted = false;
                }
                let rsig = t.ptrace_resume_sig.swap(0);
                if !valid_sig(rsig) {
                    continue;
                }
                sig = rsig;
                si = *t.ptrace_siginfo.lock_irqsave();
                from_tracer = true;
            }
        }
        let act = {
            let h = p.sighand.lock_irqsave();
            let a = h.lock_irqsave()[sig as usize];
            a
        };
        match plan_signal_delivery(p.pid, sig, act.sa_handler) {
            DeliveryPlan::ContinueLoop => continue,
            DeliveryPlan::StopProcess { status } => {
                // get_signal(): the job-control stop signals do nothing in an
                // orphaned process group; SIGSTOP always stops.
                if sig != SIGSTOP {
                    let pg = p.pgid.load();
                    let ms = pgrp_members(pg);
                    if pgrp_will_be_orphaned(&ms, pg, 0) {
                        continue;
                    }
                }
                // A SIGCONT sent after this signal ends the stop, even one sent
                // between its dequeue and here, which found nothing stopped:
                // do_signal_stop() gives up once SIGCONT has cleared
                // JOBCTL_STOP_DEQUEUED.
                let stamp = if !is_stop_signal(sig) {
                    0u64
                } else if from_tracer {
                    cont_snap
                } else {
                    p.stop_stamp[(sig - SIGSTOP) as usize].load()
                };
                if is_stop_signal(sig) && p.cont_seq.load() != stamp {
                    continue;
                }
                // A tracer that is the real parent hears of the stop from its
                // group-stop trap, not as a group stop: Linux sends the real
                // parent CLD_STOPPED only for an untraced or reparented task.
                let tpid_now = t.ptracer_pid.load();
                let traced_by_parent = tpid_now != 0 && match p.parent_proc() {
                    Some(pp) => pp.pid == tpid_now,
                    None => false,
                };
                p.stop_sig.store(sig);
                p.stop_reported.store(traced_by_parent);
                p.continued.store(false);
                let _ = p.gstop_seq.fetch_add(1);
                p.stopped.store(true);
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
                // A SIGCONT that saw `stopped` still false resumed nothing, so
                // check again; a sibling may already sleep on `stopped`.
                if is_stop_signal(sig) && p.cont_seq.load() != stamp {
                    if p.stopped.swap(false) {
                        p.stop_sig.store(0);
                        p.stop_wq.wake_all();
                    }
                    continue;
                }
                if !traced_by_parent {
                    notify_parent_state(p, status);
                }
                let ths = p.threads.lock_irqsave().clone();
                let mut ti: usize = 0;
                while ti < ths.len()
                    decreases ths.len() - ti,
                {
                    let th = &ths[ti];
                    if th.tid != t.tid {
                        if let Some(tk) = th.task_get() {
                            crate::sched::wake_up(&tk);
                            let tcpu = tk.cpu.load();
                            if tcpu < crate::percpu::MAX_CPUS {
                                crate::sched::resched_cpu(tcpu);
                            }
                        }
                    }
                    ti += 1;
                }
                // Stopped here, or, traced, trapped for the tracer.
                maybe_stop_current();
                continue;
            }
            DeliveryPlan::Terminate { status, try_core } => {
                let dumped = if try_core {
                    let rlim_core = p.rlimits.lock_irqsave()[4][0];
                    let (dumpable, cfilter) = {
                        let pr = p.prctl.lock_irqsave();
                        let v3 = match pr.get(&3) { Some(&v) => v, None => 0 };
                        let v_cf = match pr.get(&0x10003) { Some(&v) => v, None => 0x33 };
                        (v3 == 0, v_cf)
                    };
                    let pat = crate::storage::core_pattern();
                    if let Some(max_bytes) = coredump_allowed_max_bytes(
                        rlim_core,
                        dumpable,
                        pat.is_empty(),
                        vfs::vops::str_starts_with(&pat, "|"),
                    ) {
                        let vpid = crate::nsproxy::vpid_for_current(p.pid);
                        let comm = p.comm.lock_irqsave().clone();
                        let path = expand_core_pattern(&pat, vpid, &comm);
                        let _ = cfilter;
                        let (cwd, root, umask) = { let f = p.fs.lock_irqsave(); (f.cwd, f.root, f.umask) };
                        let base = if vfs::vops::str_starts_with(&path, "/") { root } else { cwd };
                        let ns = crate::syscall_fs::proc_vfs(p);
                        let cred = p.cred();
                        let par_ok = match ns.resolve_parent(base, &path) {
                            Ok((par, _)) => match ns.stat(par) {
                                Ok(pa) => crate::perm::check_loc(&ns.fs(par), par.ino, &pa, vfs::MAY_WRITE | vfs::MAY_EXEC).is_ok(),
                                Err(_) => false,
                            },
                            Err(_) => false,
                        };
                        if !par_ok {
                            false
                        } else if let Ok((l, _, created)) = ns.open_with_info(base, &path, Some(0o600 & !umask), false, false) {
                            let fs = ns.fs(l);
                            let safe = match fs.getattr(l.ino) {
                                Ok(a) if created => {
                                    let _ = fs.setattr(l.ino, &vfs::SetAttr { uid: Some(cred.fsuid), gid: Some(cred.fsgid), ..core::default::Default::default() });
                                    vfs::is_reg(a.mode)
                                }
                                Ok(a) => {
                                    vfs::is_reg(a.mode)
                                        && a.nlink == 1
                                        && a.uid == cred.fsuid
                                        && crate::perm::check_loc(&fs, l.ino, &a, vfs::MAY_WRITE).is_ok()
                                }
                                Err(_) => false,
                            };
                            if safe && fs.setattr(l.ino, &vfs::SetAttr { size: Some(0), ..core::default::Default::default() }).is_ok() {
                                crate::elf::write_core_dump(p, sig, Some(regs), max_bytes, &fs, l.ino)
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                } else {
                    false
                };
                let exit_st = status | if dumped { 0x80 } else { 0 };
                return Some(exit_st);
            }
            DeliveryPlan::RunHandler => {}
        }
        // A handled signal interrupting a syscall: restart or EINTR.
        if let Some(r) = vfs::vops::mem_replace(&mut handled_ret, None) {
            if pre_restarted {
                let keep_restart = (r == -(ERESTARTSYS as i64) && (act.sa_flags & SA_RESTART) != 0)
                    || r == -(ERESTARTNOINTR as i64);
                if !keep_restart {
                    regs.user_regs.pc = continue_addr;
                    regs.user_regs.regs[0] = (-(EINTR as i64)) as u64;
                    if r == -(ERESTART_RESTARTBLOCK as i64) && RESTART_BLOCKS_ACTIVE.load_relaxed() {
                        let mut g = RESTART_BLOCKS.lock_irqsave();
                        g.remove(&t.tid);
                        if g.is_empty() {
                            RESTART_BLOCKS_ACTIVE.store(false);
                        }
                    }
                }
            } else if apply_handled_restart(regs, r, act.sa_flags) && RESTART_BLOCKS_ACTIVE.load_relaxed() {
                let mut g = RESTART_BLOCKS.lock_irqsave();
                g.remove(&t.tid);
                if g.is_empty() {
                    RESTART_BLOCKS_ACTIVE.store(false);
                }
            }
        }
        let saved = if t.has_saved_mask.load_relaxed() {
            t.has_saved_mask.store(false);
            vfs::vops::mem_replace(&mut *t.saved_mask.lock_irqsave(), None)
        } else {
            None
        };
        let oldmask = resolve_handler_oldmask(saved, t.sigmask.load_relaxed());
        let frame_ok = {
            let (ss_sp, ss_size, ss_flags) = if t.has_altstack.load_relaxed() {
                *t.altstack.lock_irqsave()
            } else {
                (0u64, 0u64, 2u32)
            };
            if let Some((sp, record, on_alt)) = compute_rt_sigframe_layout(
                regs.user_regs.sp,
                act.sa_flags,
                ss_sp,
                ss_size,
                ss_flags as i32,
            ) {
                let fault_addr = if t.fault_addr.load_relaxed() != 0 {
                    t.fault_addr.swap(0)
                } else {
                    0
                };
                let fault_esr = if t.fault_esr.load_relaxed() != 0 {
                    t.fault_esr.swap(0)
                } else {
                    0
                };
                crate::sched::save_fp_only(&t);
                let fp = t.fp_snapshot();
                let mut fbuf = [0u8; COMPACT_FRAME_SIZE];
                pack_rt_sigframe_into(
                    &mut fbuf,
                    sig,
                    &si,
                    ss_sp,
                    ss_size,
                    ss_flags as i32,
                    on_alt,
                    oldmask,
                    fault_addr,
                    fault_esr,
                    &regs.user_regs,
                    &fp,
                );
                let rb = encode_frame_record(regs.user_regs.regs[29], regs.user_regs.pc);
                if uaccess::copy_to_user(sp, &fbuf).is_ok() && uaccess::copy_to_user(record, &rb).is_ok() {
                    let (vdso_base, sigtramp) = if (act.sa_flags & SA_RESTORER) != 0 {
                        (0u64, 0u64)
                    } else {
                        let vb = t.process.vdso_base.load_relaxed();
                        let st = if vb != 0 {
                            match crate::vdso::get() {
                                Some(v) => v.sigtramp,
                                None => 0,
                            }
                        } else {
                            0
                        };
                        (vb, st)
                    };
                    setup_sigframe_regs(regs, sig, sp, record, &act, vdso_base, sigtramp);
                    true
                } else {
                    false
                }
            } else {
                false
            }
        };
        if !frame_ok {
            return Some(SIGSEGV as i32);
        }
        let newmask = next_handler_sigmask(t.sigmask.load_relaxed(), act.sa_mask, act.sa_flags, sig);
        if t.sigmask.load_relaxed() != newmask {
            t.sigmask.store(newmask);
        }
        if should_reset_handler(act.sa_flags) {
            let h = p.sighand.lock_irqsave();
            let mut acts = h.lock_irqsave();
            let mut a_copy = acts[sig as usize];
            a_copy.sa_handler = SIG_DFL;
            acts[sig as usize] = a_copy;
            let _ = p.sig_caught_mask.fetch_and(!bit(sig));
        }
        return None;
    }
}

/// On every return to user: deliver what is pending (`do_signal()`).
pub fn do_signal(regs: &mut PtRegs, syscall_ret: Option<i64>) {
    maybe_stop_current();
    let handled_ret = syscall_ret;
    if RESTART_BLOCKS_ACTIVE.load_relaxed() && handled_ret != Some(-(ERESTART_RESTARTBLOCK as i64)) {
        if let Some(t) = current_thread() {
            let mut g = RESTART_BLOCKS.lock_irqsave();
            g.remove(&t.tid);
            if g.is_empty() {
                RESTART_BLOCKS_ACTIVE.store(false);
            }
        }
    }
    let exit_code = deliver_signal_loop(regs, handled_ret);
    if let Some(status) = exit_code {
        let group_exit = match current_thread() {
            Some(t) => {
                let et = t.process.exec_tid.load();
                et == 0 || et == t.tid
            }
            None => true,
        };
        process::exit_thread(if group_exit { status } else { 0 }, group_exit);
    }
}

/// Security contract: `SIGKILL` (9) and `SIGSTOP` (19) can never be masked out or caught.
pub proof fn theorem_sigkill_sigstop_unblockable(mask: u64)
    ensures
        (spec_sanitize_mask(mask) & spec_sig_bit(SIGKILL)) == 0u64,
        (spec_sanitize_mask(mask) & spec_sig_bit(SIGSTOP)) == 0u64,
{
    assert(
        ((mask & !((1u64 << 8u64) | (1u64 << 18u64))) & (1u64 << 8u64)) == 0u64
        && ((mask & !((1u64 << 8u64) | (1u64 << 18u64))) & (1u64 << 18u64)) == 0u64
    ) by (bit_vector);
}

pub fn set_action(sig: u32, new: Option<uapi::Sigaction>) -> (res: Result<uapi::Sigaction, i32>)
    ensures
        (!spec_valid_sig(sig) || (new.is_some() && (sig == SIGKILL || sig == SIGSTOP)))
            ==> res == Err::<uapi::Sigaction, i32>(vfs::errno::EINVAL),
{
    let prepared = prepare_sigaction(sig, new)?;
    let p = match process::current_process() {
        Some(proc_arc) => proc_arc,
        None => return Err(22),
    };
    let h = p.sighand.lock_irqsave().clone();
    let mut acts = h.lock_irqsave();
    let old = acts[sig as usize];
    if let Some((n, clear_pending)) = prepared {
        acts[sig as usize] = n;
        let b = bit(sig);
        if n.sa_handler != SIG_DFL && n.sa_handler != SIG_IGN {
            let _ = p.sig_caught_mask.fetch_or(b);
        } else {
            let _ = p.sig_caught_mask.fetch_and(!b);
        }
        if clear_pending {
            let _ = p.pending.fetch_and(!b);
        }
    }
    Ok(old)
}

// ---- waiting for signals ----------------------------------------------------------------

/// The lowest signal of `set` pending for the caller, dequeued with its info.
pub fn take_pending(set: u64) -> Option<(u32, Info)> {
    let t = match current_thread() {
        Some(th) => th,
        None => return None,
    };
    let own = t.pending.load() & set;
    if let Some(sig) = next_in_set(own) {
        return Some((sig, dequeue(&t.sigq, &t.pending, sig)));
    }
    let sh = t.process.pending.load() & set;
    if let Some(sig) = next_in_set(sh) {
        return Some((sig, dequeue(&t.process.sigq, &t.process.pending, sig)));
    }
    None
}

/// Is any signal of `set` pending for the caller?
pub fn pending_in(set: u64) -> bool {
    match current_thread() {
        Some(t) => has_pending_in(t.pending.load(), t.process.pending.load(), set),
        None => false,
    }
}

/// rt_sigtimedwait(): the set is unblocked for the wait, as the C does with
/// real_blocked, so its signals wake us; they are then taken, not handled.
#[verifier::exec_allows_no_decreases_clause]
pub fn timedwait(set: u64, deadline: Option<u64>) -> Result<(u32, Info), i32> {
    let t = match current_thread() {
        Some(th) => th,
        None => return Err(EINTR),
    };
    let old = t.sigmask.load();
    let (set, wait_sigmask) = timedwait_masks(old, set);
    if let Some(x) = take_pending(set) { return Ok(x); }
    t.sigwait_mask.store(set);
    t.sigmask.store(wait_sigmask);
    let r: Result<(), i32>;
    loop {
        if pending_in(set) {
            r = Ok(());
            break;
        }
        if pending_for_current() {
            r = Err(ERESTARTNOHAND);
            break;
        }
        let expired = match deadline {
            Some(d) => crate::time::now_ns() >= d,
            None => false,
        };
        if expired {
            r = Err(EAGAIN);
            break;
        }
        let dl_or_max = match deadline {
            Some(d) => d,
            None => u64::MAX,
        };
        let d = dl_or_max.min(crate::time::now_ns().saturating_add(1_000_000_000));
        crate::time::sleep_until_interruptible(d);
    }
    t.sigmask.store(old);
    t.sigwait_mask.store(0);
    r?;
    match take_pending(set) {
        Some(v) => Ok(v),
        None => Err(EINTR),
    }
}

// ---- POSIX timers (kernel/time/posix-timers.c) --------------------------------------------

pub struct PTimer {
    pub clock: u32,
    pub signo: u32,
    pub notify: i32,  // SIGEV_SIGNAL 0, SIGEV_NONE 1, SIGEV_THREAD_ID 4
    pub tid: u32,
    pub creator_tid: u32,
    pub value: u64,   // sigev_value
    pub expiry: u64,  // clock time, 0 = disarmed
    pub interval: u64,
    pub gen: u64,
    pub overrun: i32,
    pub last_overrun: i32,
    pub queued: bool,
    /// The process's creation count when it was made: /proc/<pid>/timers
    /// lists the newest first.
    pub seq: u64,
}

pub fn clock_now_for(p: &Process, c: u32, creator_tid: u32) -> u64 {
    if let Some((per_thread, is_dyn, pid)) = decode_cpu_clock_id(c as i32) {
        if !is_dyn {
            if per_thread {
                let ths = p.threads.lock_irqsave();
                let thv = &*ths;
                let tn = thv.len();
                let mut ti: usize = 0;
                while ti < tn
                    invariant
                        0 <= ti <= tn,
                        tn == thv@.len(),
                    decreases tn - ti,
                {
                    if thv[ti].tid == creator_tid {
                        if let Some(tk) = thv[ti].task_get() {
                            return tk.runtime();
                        }
                        break;
                    }
                    ti += 1;
                }
            }
            return p.cpu_ns();
        }
        let target_pid = if pid == 0 {
            if per_thread { creator_tid } else { p.pid }
        } else {
            match crate::nsproxy::host_pid_for_current(pid) {
                Some(hp) => hp,
                None => pid,
            }
        };
        return if per_thread {
            let tids = process::TIDS.lock_irqsave();
            match tids.get(&target_pid) {
                Some(th) => match th.task_get() {
                    Some(tk) => tk.runtime(),
                    None => 0,
                },
                None => 0,
            }
        } else {
            match process::find_process(target_pid) {
                Some(tp) => tp.cpu_ns(),
                None => 0,
            }
        };
    }
    if clock_is_wall_time(c) { crate::time::realtime_ns() } else { crate::time::now_ns() }
}

#[verifier::exec_allows_no_decreases_clause]
fn posix_timer_cb(pid: u32, pidfd_id: u64, id: i32, gen: u64, clock: u32) {
    let p = match process::find_process(pid) {
        Some(proc_arc) if proc_arc.pidfd_id == pidfd_id => proc_arc,
        _ => return,
    };
    let ctid = match p.timers.lock_irqsave().get(&id) {
        Some(tm) => tm.creator_tid,
        None => return,
    };
    let now = clock_now_for(&p, clock, ctid);
    let (send, next) = {
        let mut ts = p.timers.lock_irqsave();
        let tm = match ts.get_mut(&id) {
            Some(t) => t,
            None => return,
        };
        if tm.gen != gen || tm.clock != clock || tm.expiry == 0 { return; }
        if now < tm.expiry {
            (None, Some(tm.expiry))
        } else {
            let (missed, next) = if tm.interval > 0 {
                let (m, next_exp) = timer_next_expiry_step(tm.expiry, tm.interval, now);
                tm.expiry = next_exp;
                (m, if tm.notify == 1 { Some(timer_min_rearm_at(tm.expiry, now)) } else { None })
            } else {
                tm.expiry = 0;
                (0, None)
            };
            let send = if tm.notify == 1 {
                None
            } else if tm.queued {
                tm.overrun = timer_clamp_overrun_add(tm.overrun, missed, 1);
                None
            } else {
                tm.overrun = timer_clamp_overrun_add(tm.overrun, missed, 0);
                tm.queued = true;
                let i = timer_info(tm.signo, id, tm.value);
                Some((tm.signo, i, tm.notify, tm.tid))
            };
            (send, next)
        }
    };
    if let Some((sig, i, notify, tid)) = send {
        let target = if notify == 4 {
            let ths = p.threads.lock_irqsave();
            let thv = &*ths;
            let tn = thv.len();
            let mut found: Option<Arc<Thread>> = None;
            let mut ti: usize = 0;
            while ti < tn
                invariant
                    0 <= ti <= tn,
                    tn == thv@.len(),
                decreases tn - ti,
            {
                if thv[ti].tid == tid {
                    found = Some(thv[ti].clone());
                    break;
                }
                ti += 1;
            }
            found
        } else {
            None
        };
        match target {
            Some(t) => send_thread_info(&t, sig, i),
            None => {
                let to = match decode_cpu_clock_id(clock as i32) {
                    Some((per_thread, is_dyn, _)) => SigTarget {
                        tid: if per_thread && !is_dyn { ctid } else { 0 },
                        current: true,
                        running: true,
                    },
                    None => SigTarget { tid: 0, current: true, running: false },
                };
                send_process_info_to(&p, sig, i, to);
            }
        }
    }
    if let Some(at) = next { timer_arm(&p, id, at, gen, clock); }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn timer_arm(p: &Arc<Process>, id: i32, at: u64, gen: u64, clock: u32) {
    let pid = p.pid;
    let pidfd_id = p.pidfd_id;
    let ctid = match p.timers.lock_irqsave().get(&id) {
        Some(tm) => tm.creator_tid,
        None => 0,
    };
    let cur = clock_now_for(p, clock, ctid);
    let delay = match decode_cpu_clock_id(clock as i32) {
        Some((false, false, _)) => p.cpu_timer_delay(at, cur),
        Some(_) => timer_arm_delay_ns(at, cur, true),
        None => timer_arm_delay_ns(at, cur, false),
    };
    crate::time::start_timer(delay, crate::time::Action::call(move || {
        posix_timer_cb(pid, pidfd_id, id, gen, clock);
    }));
}

} // verus!
