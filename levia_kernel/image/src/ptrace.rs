// SPDX-License-Identifier: Apache-2.0
//! ptrace(2) (`kernel/ptrace.c` and `arch/arm64/kernel/ptrace.c`).
extern crate alloc;
use crate::perm::{PTRACE_MODE_ATTACH, SUID_DUMP_DISABLE, SUID_DUMP_USER};
use crate::process::{self, Process};
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use alloc::collections::BTreeMap;
use alloc::sync::Arc;
use sync::hooks::AtomicU64Cell;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

type R = Result<i64, i32>;

pub use image_proc::ptrace::*;

verus! {



#[derive(Clone, Copy)]
struct PtraceMeta {
    event_msg: u64,
    singlestep: bool,
    syscall_trace: bool,
}

fn ptrace_meta_default() -> PtraceMeta {
    PtraceMeta {
        event_msg: 0,
        singlestep: false,
        syscall_trace: false,
    }
}

#[repr(C, align(128))]
pub(crate) struct AlignedCpuMask {
    pub(crate) val: AtomicU64Cell,
}

exec static PTRACE_META_CLASS: LockClass = LockClass::new("ptrace_meta");
exec static PTRACE_META: SpinLock<BTreeMap<u32, PtraceMeta>> =
    SpinLock::new(&PTRACE_META_CLASS, BTreeMap::new());
pub(crate) exec static SS_CPU_MASK: AlignedCpuMask = AlignedCpuMask { val: AtomicU64Cell::new(0) };

fn ptrace_set_event_msg(id: u32, msg: u64) {
    let mut map = PTRACE_META.lock_irqsave();
    let mut m = match map.get(&id) {
        Some(v) => *v,
        None => ptrace_meta_default(),
    };
    m.event_msg = msg;
    map.insert(id, m);
}

fn ptrace_set_trace(id: u32, step: bool, syscall: bool) {
    let mut map = PTRACE_META.lock_irqsave();
    let mut m = match map.get(&id) {
        Some(v) => *v,
        None => ptrace_meta_default(),
    };
    m.singlestep = step;
    m.syscall_trace = syscall;
    map.insert(id, m);
}

pub(crate) fn ptrace_put_u32_le(buf: &mut [u8; 128], off: usize, v: u32)
    requires
        off + 4 <= 128,
{
    let le = vfs::vops::u32_to_le(v);
    let mut k: usize = 0;
    while k < 4
        invariant
            0 <= k <= 4,
            off + 4 <= 128,
        decreases 4 - k,
    {
        buf[off + k] = le[k];
        k += 1;
    }
}

fn ptrace_put_u64_si_le(buf: &mut [u8; 128], off: usize, v: u64)
    requires
        off + 8 <= 128,
{
    let le = vfs::vops::u64_to_le(v);
    let mut k: usize = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            off + 8 <= 128,
        decreases 8 - k,
    {
        buf[off + k] = le[k];
        k += 1;
    }
}

fn ptrace_copy_prefix_to_user(addr: u64, raw: &[u8], len: usize) -> Result<(), i32>
    requires
        len <= raw@.len(),
{
    let mut buf = alloc::vec::Vec::with_capacity(len);
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len <= raw@.len(),
        decreases len - i,
    {
        buf.push(raw[i]);
        i += 1;
    }
    copy_to_user(addr, buf.as_slice()).map_err(|_| EFAULT)
}

fn ptrace_read_prefix_from_user(addr: u64, len: usize) -> (res: Result<alloc::vec::Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == len,
{
    let mut buf = vfs::vops::vec_zeroed(len);
    copy_from_user(buf.as_mut_slice(), addr).map_err(|_| EFAULT)?;
    Ok(buf)
}

pub fn clear_thread_meta(tid: u32) {
    let _ = PTRACE_META.lock_irqsave().remove(&tid);
}

pub(crate) fn ptrace_may_access(me: &Arc<Process>, target: &Arc<Process>) -> Result<(), i32> {
    ptrace_may_access_mode(me, target, PTRACE_MODE_ATTACH)
}

pub(crate) fn ptrace_may_access_mode(me: &Arc<Process>, target: &Arc<Process>, mode: u32) -> Result<(), i32> {
    if me.pid == target.pid {
        return Ok(());
    }
    // __ptrace_may_access(): current_cred(), the calling thread's.
    let mc = crate::perm::current();
    let tc = target.cred();
    // PR_GET_DUMPABLE is stored inverted (0 => dumpable)
    let dumpable_mode = match target.prctl.lock_irqsave().get(&3) {
        Some(&v) if v != 0 => SUID_DUMP_DISABLE,
        _ => SUID_DUMP_USER,
    };
    let target_userns = target.ns.lock_irqsave().user.clone();
    let ns_has_ptrace = crate::nsproxy::ns_capable(&target_userns, crate::perm::CAP_SYS_PTRACE);
    crate::perm::ptrace_may_access_cred(&mc, &tc, mode, dumpable_mode, ns_has_ptrace)?;
    crate::landlock::landlock_may_ptrace(target)
}

pub fn ptrace_syscall_enter(_regs: &mut uapi::PtRegs) {
    ptrace_notify_event(PTRACE_NOTIFY_SYSCALL_ENTER, PTRACE_EVENTMSG_SYSCALL_ENTRY, None);
}

pub fn ptrace_syscall_exit(_regs: &mut uapi::PtRegs) {
    ptrace_notify_event(PTRACE_NOTIFY_SYSCALL_EXIT, PTRACE_EVENTMSG_SYSCALL_EXIT, None);
}

#[verifier::exec_allows_no_decreases_clause]
pub fn ptrace_notify_event(event: u32, msg: u64, regs: Option<&mut uapi::PtRegs>) {
    let Some(th) = process::current_thread() else { return };
    let p = th.process.clone();

    if event == PTRACE_NOTIFY_SINGLESTEP_TRAP {
        if let Some(m) = PTRACE_META.lock_irqsave().get_mut(&th.tid) {
            m.singlestep = false;
        }
        let mdscr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadMdscrEl1, 0);
        if (mdscr & MDSCR_EL1_SS) != 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteMdscrEl1, mdscr & !MDSCR_EL1_SS);
        }
        if let Some(r) = regs {
            r.user_regs.pstate = r.user_regs.pstate & !DBG_SPSR_SS;
        }
        let mut si = crate::signal::info(crate::signal::SIGTRAP, 2); // TRAP_TRACE = 2
        ptrace_put_u64_si_le(&mut si, 16, msg);
        crate::signal::send_thread_info(&th, crate::signal::SIGTRAP, si);
        return;
    }

    if event == PTRACE_NOTIFY_PREPARE_ERET {
        let cpu = crate::percpu::this_cpu();
        let cpu_bit = if cpu < 64 { 1u64 << (cpu as u64) } else { 0 };
        let traced = th.ptracer_pid.load() != 0;
        let cpu_ss = cpu_bit != 0 && (SS_CPU_MASK.val.load() & cpu_bit) != 0;
        if !traced && !cpu_ss {
            return;
        }
        let ss = if traced {
            match PTRACE_META.lock_irqsave().get(&th.tid) {
                Some(m) => m.singlestep,
                None => false,
            }
        } else {
            false
        };
        if ss {
            if let Some(r) = regs {
                r.user_regs.pstate = r.user_regs.pstate | DBG_SPSR_SS;
            }
            if cpu_bit != 0 {
                let _ = SS_CPU_MASK.val.fetch_or(cpu_bit);
            }
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteOslarEl1, 0);
            let mdscr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadMdscrEl1, 0);
            if (mdscr & MDSCR_EL1_SS) == 0 {
                let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteMdscrEl1, mdscr | MDSCR_EL1_SS);
            }
        } else {
            if let Some(r) = regs {
                r.user_regs.pstate = r.user_regs.pstate & !DBG_SPSR_SS;
            }
            if cpu_ss {
                let mdscr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadMdscrEl1, 0);
                if (mdscr & MDSCR_EL1_SS) != 0 {
                    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteMdscrEl1, mdscr & !MDSCR_EL1_SS);
                }
                let _ = SS_CPU_MASK.val.fetch_and(!cpu_bit);
            }
        }
        return;
    }

    let tpid = th.ptracer_pid.load();
    if tpid == 0 {
        return;
    }
    let opts = th.ptrace_opts.load();
    let is_syscall_stop = event == PTRACE_NOTIFY_SYSCALL_ENTER || event == PTRACE_NOTIFY_SYSCALL_EXIT;
    let stop_sig = if is_syscall_stop {
        let meta_sys = match PTRACE_META.lock_irqsave().get(&th.tid) {
            Some(m) => m.syscall_trace,
            None => false,
        };
        if !meta_sys && !th.ptrace_syscall.load() {
            return;
        }
        // ptrace_report_syscall(): PTRACE_GETEVENTMSG gives ENTRY or EXIT during the stop.
        ptrace_set_event_msg(th.tid, msg);
        ptrace_syscall_stop_sig(opts)
    } else if event == PTRACE_EVENT_EXEC {
        let opt_bit = ptrace_event_opt_bit(event);
        if (opts & opt_bit) != 0 {
            ptrace_set_event_msg(th.tid, msg);
            crate::signal::SIGTRAP | (event << 8)
        } else {
            // Classic PTRACE_TRACEME / PTRACE_ATTACH without O_TRACEEXEC still stops on execve with SIGTRAP.
            crate::signal::SIGTRAP
        }
    } else {
        let opt_bit = ptrace_event_opt_bit(event);
        if opt_bit == 0 {
            return;
        }
        if (opts & opt_bit) == 0 && event != PTRACE_EVENT_SECCOMP {
            return;
        }
        ptrace_set_event_msg(th.tid, msg);
        crate::signal::SIGTRAP | (event << 8)
    };

    // ptrace_do_notify(): the stop's siginfo carries its exit code as si_code,
    // and the tracee's own pid and uid (task_pid_vnr(current), current_uid()).
    let mut si = crate::signal::info(crate::signal::SIGTRAP, stop_sig as i32);
    let self_vtid = p.ns.lock_irqsave().pid.vpid_of(th.tid);
    ptrace_put_u32_le(&mut si, 16, self_vtid);
    ptrace_put_u32_le(&mut si, 20, crate::nsproxy::uid_to_ns(crate::perm::current_uid()));
    *th.ptrace_siginfo.lock_irqsave() = si;
    th.ptrace_stop_sig.store(stop_sig);
    th.ptrace_stop_reported.store(false);
    th.ptrace_resume_sig.store(0);
    th.ptrace_stopped.store(true);
    // A tracer that exits detaches its tracees (exit_ptrace()), so none stays
    // stopped for it. Its exit clears ptracer_pid and then ptrace_stopped
    // (process.rs): with this store before the reread, either the reread
    // sees the tracer gone or that clearing comes after the store and ends
    // the stop. b98 and b101 each showed a tracee left in tracing stop with
    // TracerPid 0 after its tracer exited (ptrace.skip_after).
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
    if th.ptracer_pid.load() == 0 {
        th.ptrace_stopped.store(false);
        if is_syscall_stop {
            ptrace_set_event_msg(th.tid, 0);
        }
        return;
    }

    if let Some(tracer) = process::find_process(tpid) {
        let (ign, nocldstop) = {
            let sh = tracer.sighand.lock_irqsave().clone();
            let act = sh.lock_irqsave()[crate::signal::SIGCHLD as usize];
            (act.sa_handler == 1, (act.sa_flags & 1) != 0)
        };
        if !ign && !nocldstop {
            let vpid = tracer.ns.lock_irqsave().pid.vpid_of(th.tid);
            let mut cinfo = crate::signal::info(crate::signal::SIGCHLD, 4); // CLD_TRAPPED = 4
            ptrace_put_u32_le(&mut cinfo, 16, vpid);
            ptrace_put_u32_le(&mut cinfo, 20, p.cred().uid);
            ptrace_put_u32_le(&mut cinfo, 24, stop_sig);
            crate::signal::send_process_info(&tracer, crate::signal::SIGCHLD, cinfo);
        }
        tracer.child_wq.wake_all();
    }

    while th.ptrace_stopped.load()
        && ((p.pending.load() | th.pending.load()) & (1u64 << (crate::signal::SIGKILL - 1))) == 0
    {
        let p_ref = &p;
        let th_ref = &th;
        let pred = || -> bool {
            !th_ref.ptrace_stopped.load()
                || ((p_ref.pending.load() | th_ref.pending.load()) & (1u64 << (crate::signal::SIGKILL - 1))) != 0
        };
        th.ptrace_wq.wait_until(pred);
    }
    if is_syscall_stop {
        ptrace_set_event_msg(th.tid, 0);
    }
    let rsig = th.ptrace_resume_sig.swap(0);
    if rsig > 0 && rsig <= 64 && rsig != crate::signal::SIGKILL {
        crate::signal::send_thread(&th, rsig);
    }
}

pub fn sys_ptrace(request: i64, pid: i64, addr: u64, data: u64) -> R {
    let me = process::current_process().ok_or(ESRCH)?;

    if request == PTRACE_TRACEME {
        let me_th = process::current_thread().ok_or(ESRCH)?;
        if me_th.ptracer_pid.load() != 0 {
            return Err(EPERM);
        }
        let parent = me.parent_proc().ok_or(EPERM)?;
        if me_th.ptracer_pid.compare_exchange(0, parent.pid).is_err() {
            return Err(EPERM);
        }
        me_th.ptrace_seized.store(false);
        {
            let mut pts_g = parent.ptraced.lock_irqsave();
            let pts = pts_g.borrow_mut();
            let mut has_me = false;
            let mut i: usize = 0;
            while i < pts.len()
                invariant 0 <= i <= pts@.len(),
                decreases pts@.len() - i,
            {
                if pts[i] == me_th.tid {
                    has_me = true;
                    break;
                }
                i += 1;
            }
            if !has_me {
                pts.push(me_th.tid);
            }
        }
        return Ok(0);
    }

    if pid <= 0 {
        return Err(ESRCH);
    }
    let hpid = crate::nsproxy::host_pid_for_current(pid as u32).ok_or(ESRCH)?;
    let target_th = process::find_thread(hpid).ok_or(ESRCH)?;
    let target = target_th.process.clone();
    let th_id = target_th.tid;

    if request == PTRACE_ATTACH || request == PTRACE_SEIZE {
        let seize_opts = if request == PTRACE_SEIZE {
            ptrace_validate_options(data)?
        } else {
            0
        };
        if (seize_opts & PTRACE_O_SUSPEND_SECCOMP) != 0
            && (!crate::perm::has(crate::perm::CAP_SYS_ADMIN) || (match crate::process::current_thread() { Some(ct) => ct.seccomp_mode.load_relaxed(), None => 0u32 }) != 0)
        {
            return Err(EPERM);
        }
        validate_attach_preconditions(
            request == PTRACE_SEIZE,
            addr,
            target.pid == me.pid,
            target.zombie.load(),
            target_th.ptracer_pid.load(),
        )?;
        if target.exec_tid.load() != 0 {
            return Err(EPERM);
        }
        ptrace_may_access(&me, &target)?;
        if target_th.ptracer_pid.compare_exchange(0, me.pid).is_err() {
            return Err(EPERM);
        }
        if target.exec_tid.load() != 0 || ptrace_may_access(&me, &target).is_err() {
            target_th.ptracer_pid.store(0);
            return Err(EPERM);
        }
        {
            let mut pts_g = me.ptraced.lock_irqsave();
            let pts = pts_g.borrow_mut();
            let mut has_target = false;
            let mut i: usize = 0;
            while i < pts.len()
                invariant
                    0 <= i <= pts@.len(),
                decreases pts@.len() - i,
            {
                if pts[i] == th_id {
                    has_target = true;
                    break;
                }
                i += 1;
            }
            if !has_target {
                pts.push(th_id);
            }
        }
        if request == PTRACE_ATTACH {
            target_th.ptrace_seized.store(false);
            let si = crate::signal::info_from_current(crate::signal::SIGSTOP, crate::signal::SI_USER);
            crate::signal::send_thread_info(&target_th, crate::signal::SIGSTOP, si);
        } else {
            target_th.ptrace_seized.store(true);
            target_th.ptrace_opts.store(seize_opts);
        }
        return Ok(0);
    }

    if target_th.ptracer_pid.load() != me.pid {
        return Err(ESRCH);
    }

    if request == PTRACE_KILL {
        crate::signal::send_process(&target, crate::signal::SIGKILL);
        target_th.ptrace_interrupt.store(false);
        target_th.ptrace_resume_sig.store(0);
        target_th.ptrace_stopped.store(false);
        target_th.ptrace_wq.wake_all();
        return Ok(0);
    }

    if request == PTRACE_INTERRUPT {
        if !target_th.ptrace_stopped.load() {
            target_th.ptrace_interrupt.store(true);
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if let Some(task) = target_th.task_get() {
                crate::sched::wake_up(&task);
                if task.on_cpu.load_relaxed() {
                    let tcpu = task.cpu.load_relaxed();
                    if tcpu < crate::percpu::MAX_CPUS {
                        crate::sched::resched_cpu(tcpu);
                    }
                }
            }
        }
        return Ok(0);
    }

    if !target_th.ptrace_stopped.load() {
        return Err(ESRCH);
    }

    match request {
        PTRACE_PEEKTEXT | PTRACE_PEEKDATA => {
            let mm = target.mm.lock_irqsave().clone();
            let mut buf = [0u8; 8];
            mm.lock().read_bytes(addr, &mut buf)?;
            let word = vfs::vops::u64_from_le(buf);
            write_val(data, &word).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_POKETEXT | PTRACE_POKEDATA => {
            let mm = target.mm.lock_irqsave().clone();
            let le = vfs::vops::u64_to_le(data);
            mm.lock().write_bytes(addr, &le)?;
            Ok(0)
        }
        PTRACE_PEEKUSR | PTRACE_POKEUSR => Err(EIO),
        0x4209 => {
            // PTRACE_PEEKSIGINFO, ptrace_peek_siginfo(): struct
            // ptrace_peeksiginfo_args { u64 off; u32 flags; s32 nr; } at addr.
            let mut a = [0u8; 16];
            copy_from_user(&mut a, addr).map_err(|_| EFAULT)?;
            let off = vfs::vops::u64_from_le([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]);
            let flags = (a[8] as u32) | ((a[9] as u32) << 8u32) | ((a[10] as u32) << 16u32) | ((a[11] as u32) << 24u32);
            let nr_raw = (a[12] as u32) | ((a[13] as u32) << 8u32) | ((a[14] as u32) << 16u32) | ((a[15] as u32) << 24u32);
            // PTRACE_PEEKSIGINFO_SHARED is the only flag; nr is signed.
            if flags & !1u32 != 0 { return Err(EINVAL); }
            if nr_raw > 0x7fff_ffffu32 { return Err(EINVAL); }
            let q: alloc::vec::Vec<(u32, crate::signal::Info)> = if flags & 1u32 != 0 {
                target.sigq.lock_irqsave().clone()
            } else {
                target_th.sigq.lock_irqsave().clone()
            };
            let nr_u = nr_raw as usize;
            let mut i: usize = 0;
            while i < nr_u
                invariant i <= nr_u,
                decreases nr_u - i,
            {
                let idx = match off.checked_add(i as u64) {
                    Some(x) => x,
                    None => break,
                };
                if idx >= q.len() as u64 { break; }
                let si = q[idx as usize].1;
                let step = match (i as u64).checked_mul(128u64) {
                    Some(x) => x,
                    None => break,
                };
                let dst = match data.checked_add(step) {
                    Some(d) => d,
                    None => break,
                };
                if copy_to_user(dst, &si).is_err() {
                    if i == 0 { return Err(EFAULT); }
                    break;
                }
                i += 1;
            }
            Ok(i as i64)
        }
        PTRACE_GETSIGINFO => {
            // A group-stop trap of a tracee not seized has no siginfo.
            if target_th.ptrace_no_siginfo.load() {
                return Err(EINVAL);
            }
            let si = *target_th.ptrace_siginfo.lock_irqsave();
            copy_to_user(data, &si).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_SETSIGINFO => {
            let mut si = [0u8; 128];
            copy_from_user(&mut si, data).map_err(|_| EFAULT)?;
            if target_th.ptrace_no_siginfo.load() {
                return Err(EINVAL);
            }
            *target_th.ptrace_siginfo.lock_irqsave() = si;
            Ok(0)
        }
        PTRACE_CONT | PTRACE_SYSCALL | PTRACE_SINGLESTEP => {
            let rsig = ptrace_validate_resume_sig(data)?;
            let is_syscall = request == PTRACE_SYSCALL;
            let is_step = request == PTRACE_SINGLESTEP;
            target_th.ptrace_syscall.store(is_syscall);
            ptrace_set_trace(th_id, is_step, is_syscall);
            if let Some(task) = target_th.task_get() {
                let frame = task.user_frame();
                let mut pt_regs = uapi::PtRegs::default();
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs {
                    frame,
                    out: &mut pt_regs,
                });
                if is_step {
                    pt_regs.user_regs.pstate = pt_regs.user_regs.pstate | DBG_SPSR_SS;
                } else {
                    pt_regs.user_regs.pstate = pt_regs.user_regs.pstate & !DBG_SPSR_SS;
                }
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::WritePtRegs {
                    frame,
                    regs: &pt_regs,
                });
            }
            target_th.ptrace_interrupt.store(false);
            target_th.ptrace_resume_sig.store(rsig);
            target_th.ptrace_stopped.store(false);
            target_th.ptrace_wq.wake_all();
            Ok(0)
        }
        PTRACE_DETACH => {
            let rsig = ptrace_validate_resume_sig(data)?;
            {
                let mut pts_g = me.ptraced.lock_irqsave();
                let pts = pts_g.borrow_mut();
                let mut filtered: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
                let mut i: usize = 0;
                while i < pts.len()
                    invariant
                        0 <= i <= pts@.len(),
                    decreases pts@.len() - i,
                {
                    let ctid = pts[i];
                    if ctid != th_id {
                        filtered.push(ctid);
                    }
                    i += 1;
                }
                *pts = filtered;
            }
            {
                let mut map = PTRACE_META.lock_irqsave();
                let _ = map.remove(&th_id);
            }
            target_th.ptracer_pid.store(0);
            target_th.ptrace_opts.store(0);
            target_th.ptrace_syscall.store(false);
            target_th.ptrace_interrupt.store(false);
            target_th.ptrace_resume_sig.store(rsig);
            target_th.ptrace_stopped.store(false);
            target_th.ptrace_stop_reported.store(false);
            target_th.ptrace_seized.store(false);
            target_th.ptrace_wq.wake_all();
            Ok(0)
        }
        PTRACE_SETOPTIONS => {
            let opts = ptrace_validate_options(data)?;
            if (opts & PTRACE_O_SUSPEND_SECCOMP) != 0
                && (!crate::perm::has(crate::perm::CAP_SYS_ADMIN) || (match crate::process::current_thread() { Some(ct) => ct.seccomp_mode.load_relaxed(), None => 0u32 }) != 0)
            {
                return Err(EPERM);
            }
            target_th.ptrace_opts.store(opts);
            Ok(0)
        }
        PTRACE_SECCOMP_GET_METADATA => {
            // seccomp_get_metadata(): CAP_SYS_ADMIN and no seccomp of the caller's own;
            // addr is the size of struct seccomp_metadata { filter_off, flags }.
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) || (match crate::process::current_thread() { Some(ct) => ct.seccomp_mode.load_relaxed(), None => 0u32 }) != 0 {
                return Err(EACCES);
            }
            let size: usize = if addr < 16 { addr as usize } else { 16usize };
            if size < 8 {
                return Err(EINVAL);
            }
            let off: u64 = read_val(data).map_err(|_| EFAULT)?;
            let flags = crate::seccomp::filter_log_flag_nth(&*target_th, off)?;
            let mut md = [0u8; 16];
            let offb = vfs::vops::u64_to_le(off);
            let flb = vfs::vops::u64_to_le(flags as u64);
            let mut bi: usize = 0;
            while bi < 8usize
                invariant
                    0 <= bi <= 8usize,
                decreases 8usize - bi,
            {
                md[bi] = offb[bi];
                md[bi + 8] = flb[bi];
                bi += 1;
            }
            ptrace_copy_prefix_to_user(data, &md, size)?;
            Ok(size as i64)
        }
        PTRACE_GET_SYSCALL_INFO | PTRACE_SET_SYSCALL_INFO => {
            let msg = match PTRACE_META.lock_irqsave().get(&th_id) {
                Some(m) => m.event_msg,
                None => 0,
            };
            let op = syscall_info_op(target_th.ptrace_stop_sig.load(), msg);
            let task = target_th.task_get().ok_or(ESRCH)?;
            let frame = task.user_frame();
            let mut r = uapi::PtRegs::default();
            crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs { frame, out: &mut r });
            if request == PTRACE_GET_SYSCALL_INFO {
                // ptrace_get_syscall_info()
                let mut info = [0u8; 88];
                let mut words: [u64; 11] = [0u64; 11];
                words[0] = (op as u64) | ((AUDIT_ARCH_AARCH64_PTRACE as u64) << 32);
                words[1] = r.user_regs.pc;
                words[2] = r.user_regs.sp;
                if op == PTRACE_SYSCALL_INFO_ENTRY || op == PTRACE_SYSCALL_INFO_SECCOMP {
                    // syscall_get_nr() and syscall_get_arguments(): orig_x0, x1..x5.
                    words[3] = (r.syscallno as i64) as u64;
                    words[4] = r.orig_x0;
                    words[5] = r.user_regs.regs[1];
                    words[6] = r.user_regs.regs[2];
                    words[7] = r.user_regs.regs[3];
                    words[8] = r.user_regs.regs[4];
                    words[9] = r.user_regs.regs[5];
                    if op == PTRACE_SYSCALL_INFO_SECCOMP {
                        words[10] = msg & 0xffff_ffff;
                    }
                } else if op == PTRACE_SYSCALL_INFO_EXIT {
                    // syscall_get_error(): an error value is IS_ERR_VALUE(x0).
                    let x0 = r.user_regs.regs[0];
                    words[3] = x0;
                    words[4] = if x0 >= ((-4095i64) as u64) { 1 } else { 0 };
                }
                let mut wi: usize = 0;
                while wi < 11usize
                    invariant
                        0 <= wi <= 11usize,
                    decreases 11usize - wi,
                {
                    let b = vfs::vops::u64_to_le(words[wi]);
                    let mut bi: usize = 0;
                    while bi < 8usize
                        invariant
                            0 <= bi <= 8usize,
                            0 <= wi < 11usize,
                        decreases 8usize - bi,
                    {
                        info[wi * 8 + bi] = b[bi];
                        bi += 1;
                    }
                    wi += 1;
                }
                let actual = syscall_info_size(op);
                let wsize: usize = if addr < actual as u64 { addr as usize } else { actual };
                ptrace_copy_prefix_to_user(data, &info, wsize)?;
                Ok(actual as i64)
            } else {
                // ptrace_set_syscall_info()
                if addr < PTRACE_SYSCALL_INFO_SIZE as u64 {
                    return Err(EINVAL);
                }
                let raw = ptrace_read_prefix_from_user(data, PTRACE_SYSCALL_INFO_SIZE)?;
                // Reserved for future use: reserved and flags.
                if raw[1] != 0 || raw[2] != 0 || raw[3] != 0 {
                    return Err(EINVAL);
                }
                // Changing the type of the stop is not supported.
                if raw[0] != op {
                    return Err(EINVAL);
                }
                let mut words: [u64; 7] = [0u64; 7];
                let mut wi: usize = 0;
                while wi < 7usize
                    invariant
                        0 <= wi <= 7usize,
                        raw@.len() == PTRACE_SYSCALL_INFO_SIZE,
                    decreases 7usize - wi,
                {
                    let mut b = [0u8; 8];
                    let mut bi: usize = 0;
                    while bi < 8usize
                        invariant
                            0 <= bi <= 8usize,
                            0 <= wi < 7usize,
                            raw@.len() == PTRACE_SYSCALL_INFO_SIZE,
                        decreases 8usize - bi,
                    {
                        b[bi] = raw[24 + wi * 8 + bi];
                        bi += 1;
                    }
                    words[wi] = vfs::vops::u64_from_le(b);
                    wi += 1;
                }
                if op == PTRACE_SYSCALL_INFO_ENTRY || op == PTRACE_SYSCALL_INFO_SECCOMP {
                    // ptrace_set_syscall_info_entry(): nr must be an int or a sign-extended one.
                    #[verifier::truncate]
                    let nr = words[0] as i32;
                    if ((nr as i64) as u64) != words[0] {
                        return Err(ERANGE);
                    }
                    // syscall_set_nr(): -1 skips the syscall with -ENOSYS as its result,
                    // and the arguments are left alone (x0 holds the result).
                    r.syscallno = nr;
                    if nr == -1 {
                        r.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
                    } else {
                        // syscall_set_arguments(): x0..x5, and orig_x0 = x0.
                        let mut ai: usize = 0;
                        while ai < 6usize
                            invariant
                                0 <= ai <= 6usize,
                            decreases 6usize - ai,
                        {
                            r.user_regs.regs[ai] = words[ai + 1];
                            ai += 1;
                        }
                        r.orig_x0 = words[1];
                    }
                } else if op == PTRACE_SYSCALL_INFO_EXIT {
                    // ptrace_set_syscall_info_exit(): rval is the result either way.
                    r.user_regs.regs[0] = words[0];
                } else {
                    return Err(EINVAL);
                }
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::WritePtRegs { frame, regs: &r });
                Ok(0)
            }
        }
        PTRACE_GETEVENTMSG => {
            let msg = {
                let map = PTRACE_META.lock_irqsave();
                match map.get(&th_id) {
                    Some(m) => m.event_msg,
                    None => match map.get(&target.pid) {
                        Some(m) => m.event_msg,
                        None => 0,
                    },
                }
            };
            write_val(data, &msg).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_GETREGSET | PTRACE_SETREGSET => {
            let mut iov: UserIov = read_val(data).map_err(|_| EFAULT)?;
            let len = validate_regset_request(addr, iov.iov_len)?;
            if addr == NT_ARM_TLS {
                if request == PTRACE_GETREGSET {
                    let tls = vfs::vops::u64_to_le(target_th.tpidr.load());
                    ptrace_copy_prefix_to_user(iov.iov_base, &tls, len)?;
                } else {
                    let mut tls = vfs::vops::u64_to_le(target_th.tpidr.load());
                    let in_buf = ptrace_read_prefix_from_user(iov.iov_base, len)?;
                    let mut bi: usize = 0;
                    while bi < len
                        invariant
                            0 <= bi <= len,
                            len <= USER_TLS_SIZE,
                            in_buf@.len() == len,
                        decreases len - bi,
                    {
                        tls[bi] = in_buf[bi];
                        bi += 1;
                    }
                    target_th.tpidr.store(vfs::vops::u64_from_le(tls));
                }
            } else if addr == NT_ARM_SYSTEM_CALL {
                // system_call_get()/system_call_set(): the stopped task's syscallno,
                // which the syscall path uses after a syscall-entry or seccomp stop.
                let task = target_th.task_get().ok_or(ESRCH)?;
                let frame = task.user_frame();
                let mut pt_regs = uapi::PtRegs::default();
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs {
                    frame,
                    out: &mut pt_regs,
                });
                let mut nr = vfs::vops::i32_to_le(pt_regs.syscallno);
                if request == PTRACE_GETREGSET {
                    ptrace_copy_prefix_to_user(iov.iov_base, &nr, len)?;
                } else {
                    let in_buf = ptrace_read_prefix_from_user(iov.iov_base, len)?;
                    let mut bi: usize = 0;
                    while bi < len
                        invariant
                            0 <= bi <= len,
                            len <= USER_SYSCALL_SIZE,
                            in_buf@.len() == len,
                        decreases len - bi,
                    {
                        nr[bi] = in_buf[bi];
                        bi += 1;
                    }
                    pt_regs.syscallno = vfs::vops::i32_from_le(nr);
                    crate::sched::arch_sched_op(crate::sched::ArchSchedOp::WritePtRegs {
                        frame,
                        regs: &pt_regs,
                    });
                }
            } else if addr == NT_ARM_PAC_MASK || addr == NT_ARM_PAC_ENABLED_KEYS
                || addr == NT_ARM_PACA_KEYS || addr == NT_ARM_PACG_KEYS
            {
                // pac_mask_get(), pac_enabled_keys_get/set(), pac_address_keys_get/set(),
                // pac_generic_keys_get/set(): EINVAL without pointer authentication.
                if crate::sched::arch_sched_op(crate::sched::ArchSchedOp::KernelPacStatus) == 0 {
                    return Err(EINVAL);
                }
                if addr == NT_ARM_PAC_MASK {
                    // ptrauth_user_pac_mask(): bits 54 to 48 (48-bit user addresses,
                    // TBI on), the same for data and instructions. No set.
                    if request == PTRACE_SETREGSET {
                        return Err(EOPNOTSUPP);
                    }
                    let m = vfs::vops::u64_to_le(0x007f_0000_0000_0000u64);
                    let mut raw: alloc::vec::Vec<u8> = alloc::vec::Vec::new();
                    let mut k: usize = 0;
                    while k < 16
                        invariant 0 <= k <= 16, raw@.len() == k,
                        decreases 16 - k,
                    {
                        raw.push(m[k % 8]);
                        k += 1;
                    }
                    ptrace_copy_prefix_to_user(iov.iov_base, &raw, len)?;
                } else if addr == NT_ARM_PAC_ENABLED_KEYS {
                    // Levia keeps all four address keys enabled (PR_PAC_APIAKEY |
                    // APIBKEY | APDAKEY | APDBKEY); a write that disables one is
                    // refused, where Linux would apply it.
                    let cur = vfs::vops::u64_to_le(0xfu64);
                    if request == PTRACE_GETREGSET {
                        ptrace_copy_prefix_to_user(iov.iov_base, &cur, len)?;
                    } else if len == USER_PAC_ENABLED_SIZE {
                        let in_buf = ptrace_read_prefix_from_user(iov.iov_base, len)?;
                        let v = vfs::vops::u64_from_le([
                            in_buf[0], in_buf[1], in_buf[2], in_buf[3],
                            in_buf[4], in_buf[5], in_buf[6], in_buf[7],
                        ]);
                        if v != 0xf {
                            return Err(EINVAL);
                        }
                    }
                } else {
                    // The keys as user_pac_*_keys lays them out: each __uint128_t
                    // little endian, low word first, in pac_keys' order (APIA, APIB,
                    // APDA, APDB, then APGA).
                    let first: usize = if addr == NT_ARM_PACA_KEYS { 0 } else { 8 };
                    let words: usize = if addr == NT_ARM_PACA_KEYS { 8 } else { 2 };
                    let mut raw: alloc::vec::Vec<u8> = alloc::vec::Vec::new();
                    let mut w: usize = 0;
                    while w < words
                        invariant
                            0 <= w <= words,
                            words <= 8,
                            first + words <= 10,
                            raw@.len() == w * 8,
                        decreases words - w,
                    {
                        let b = vfs::vops::u64_to_le(target_th.pac_keys[first + w].load());
                        let mut k: usize = 0;
                        while k < 8
                            invariant
                                0 <= k <= 8,
                                raw@.len() == w * 8 + k,
                            decreases 8 - k,
                        {
                            raw.push(b[k]);
                            k += 1;
                        }
                        w += 1;
                    }
                    if request == PTRACE_GETREGSET {
                        ptrace_copy_prefix_to_user(iov.iov_base, &raw, len)?;
                    } else {
                        // A short write replaces the keys it covers and keeps the rest.
                        let in_buf = ptrace_read_prefix_from_user(iov.iov_base, len)?;
                        let mut bi: usize = 0;
                        while bi < len
                            invariant
                                0 <= bi <= len,
                                len <= raw@.len(),
                                in_buf@.len() == len,
                                raw@.len() == words * 8,
                            decreases len - bi,
                        {
                            vfs::vops::vec_set(&mut raw, bi, in_buf[bi]);
                            bi += 1;
                        }
                        let mut w2: usize = 0;
                        while w2 < words
                            invariant
                                0 <= w2 <= words,
                                words <= 8,
                                first + words <= 10,
                                raw@.len() == words * 8,
                            decreases words - w2,
                        {
                            let o = w2 * 8;
                            let v = vfs::vops::u64_from_le([
                                raw[o], raw[o + 1], raw[o + 2], raw[o + 3],
                                raw[o + 4], raw[o + 5], raw[o + 6], raw[o + 7],
                            ]);
                            target_th.pac_keys[first + w2].store(v);
                            w2 += 1;
                        }
                        // A new key ID: the next switch to the thread installs them.
                        target_th.pac_key_id.store(crate::process::PAC_KEY_SEQ.fetch_add(1));
                    }
                }
            } else {
                let task = target_th.task_get().ok_or(ESRCH)?;
                let frame = task.user_frame();
                let mut pt_regs = uapi::PtRegs::default();
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs {
                    frame,
                    out: &mut pt_regs,
                });
                let mut regs = pt_regs.user_regs;
                let mut fp_raw = target_th.fp_snapshot();
                if request == PTRACE_GETREGSET {
                    if addr == NT_PRSTATUS {
                        let raw = encode_user_pt_regs(&regs);
                        ptrace_copy_prefix_to_user(iov.iov_base, &raw, len)?;
                    } else {
                        let raw = encode_user_fpsimd(&fp_raw);
                        ptrace_copy_prefix_to_user(iov.iov_base, &raw, len)?;
                    }
                } else {
                    if addr == NT_PRSTATUS {
                        let mut raw = encode_user_pt_regs(&regs);
                        let in_buf = ptrace_read_prefix_from_user(iov.iov_base, len)?;
                        let mut bi: usize = 0;
                        while bi < len
                            invariant
                                0 <= bi <= len,
                                len <= USER_PT_REGS_SIZE,
                                in_buf@.len() == len,
                            decreases len - bi,
                        {
                            raw[bi] = in_buf[bi];
                            bi += 1;
                        }
                        regs = decode_user_pt_regs(&raw);
                        validate_user_pstate(regs.pstate)?;
                    } else {
                        let mut raw = encode_user_fpsimd(&fp_raw);
                        let in_buf = ptrace_read_prefix_from_user(iov.iov_base, len)?;
                        let mut bi: usize = 0;
                        while bi < len
                            invariant
                                0 <= bi <= len,
                                len <= USER_FPSIMD_SIZE,
                                in_buf@.len() == len,
                            decreases len - bi,
                        {
                            raw[bi] = in_buf[bi];
                            bi += 1;
                        }
                        decode_user_fpsimd(&raw, &mut fp_raw);
                    }
                    if addr == NT_PRSTATUS {
                        pt_regs.user_regs = regs;
                        crate::sched::arch_sched_op(crate::sched::ArchSchedOp::WritePtRegs {
                            frame,
                            regs: &pt_regs,
                        });
                    } else {
                        target_th.fp_restore(&fp_raw);
                    }
                }
            }
            iov.iov_len = len as u64;
            write_val(data, &iov).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_GETSIGMASK => {
            validate_sigmask_addr(addr)?;
            let mask = target_th.sigmask.load();
            write_val(data, &mask).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_SETSIGMASK => {
            validate_sigmask_addr(addr)?;
            let mask: u64 = read_val(data).map_err(|_| EFAULT)?;
            target_th.sigmask.store(sanitize_ptrace_sigmask(mask));
            Ok(0)
        }
        PTRACE_LISTEN => Ok(0),
        _ => Err(EIO),
    }
}

} // verus!
