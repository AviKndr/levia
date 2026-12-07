// SPDX-License-Identifier: Apache-2.0
//! ptrace(2) (`kernel/ptrace.c` and `arch/arm64/kernel/ptrace.c`).
extern crate alloc;
use crate::perm::{PTRACE_MODE_ATTACH, SUID_DUMP_DISABLE, SUID_DUMP_USER};
use crate::process::{self, Process, Thread};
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

fn ptrace_put_u32_le(buf: &mut [u8; 128], off: usize, v: u32)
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

fn find_thread_in_proc(p: &Arc<Process>, tid: u32) -> Option<Arc<Thread>> {
    let ts_g = p.threads.lock_irqsave();
    let ts = ts_g.borrow();
    let mut i: usize = 0;
    while i < ts.len()
        invariant
            0 <= i <= ts@.len(),
        decreases ts@.len() - i,
    {
        if ts[i].tid == tid {
            return Some(ts[i].clone());
        }
        i += 1;
    }
    None
}

fn first_thread_in_proc(p: &Arc<Process>) -> Option<Arc<Thread>> {
    let ts_g = p.threads.lock_irqsave();
    let ts = ts_g.borrow();
    if ts.len() > 0 {
        Some(ts[0].clone())
    } else {
        None
    }
}

pub(crate) fn ptrace_may_access(me: &Arc<Process>, target: &Arc<Process>) -> Result<(), i32> {
    if me.pid == target.pid {
        return Ok(());
    }
    let mc = me.cred();
    let tc = target.cred();
    // PR_GET_DUMPABLE is stored inverted (0 => dumpable)
    let dumpable_mode = match target.prctl.lock_irqsave().get(&3) {
        Some(&v) if v != 0 => SUID_DUMP_DISABLE,
        _ => SUID_DUMP_USER,
    };
    crate::perm::ptrace_may_access_cred(&mc, &tc, PTRACE_MODE_ATTACH, dumpable_mode)?;
    crate::landlock::landlock_may_ptrace(target)
}

pub fn ptrace_syscall_enter(_regs: &mut uapi::PtRegs) {
    ptrace_notify_event(PTRACE_NOTIFY_SYSCALL_ENTER, 0, None);
}

pub fn ptrace_syscall_exit(_regs: &mut uapi::PtRegs) {
    ptrace_notify_event(PTRACE_NOTIFY_SYSCALL_EXIT, 0, None);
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
        let traced = p.ptracer_pid.load() != 0;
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

    let tpid = p.ptracer_pid.load();
    if tpid == 0 {
        return;
    }
    let opts = p.ptrace_opts.load();
    let stop_sig = if event == PTRACE_NOTIFY_SYSCALL_ENTER || event == PTRACE_NOTIFY_SYSCALL_EXIT {
        let meta_sys = match PTRACE_META.lock_irqsave().get(&th.tid) {
            Some(m) => m.syscall_trace,
            None => false,
        };
        if !meta_sys && !p.ptrace_syscall.load() {
            return;
        }
        ptrace_syscall_stop_sig(opts)
    } else if event == PTRACE_EVENT_EXEC {
        let opt_bit = ptrace_event_opt_bit(event);
        if (opts & opt_bit) != 0 {
            ptrace_set_event_msg(th.tid, msg);
            ptrace_set_event_msg(p.pid, msg);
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
        ptrace_set_event_msg(p.pid, msg);
        crate::signal::SIGTRAP | (event << 8)
    };

    let si = crate::signal::info(crate::signal::SIGTRAP, ((stop_sig as i32) << 8) | 0x7f);
    *p.ptrace_siginfo.lock_irqsave() = si;
    p.ptrace_stop_sig.store(stop_sig);
    p.ptrace_stop_reported.store(false);
    p.ptrace_resume_sig.store(0);
    p.ptrace_stopped.store(true);

    if let Some(tracer) = process::find_process(tpid) {
        let (ign, nocldstop) = {
            let sh = tracer.sighand.lock_irqsave().clone();
            let act = sh.lock_irqsave()[crate::signal::SIGCHLD as usize];
            (act.sa_handler == 1, (act.sa_flags & 1) != 0)
        };
        if !ign && !nocldstop {
            let vpid = tracer.ns.lock_irqsave().pid.vpid_of(p.pid);
            let mut cinfo = crate::signal::info(crate::signal::SIGCHLD, 4); // CLD_TRAPPED = 4
            ptrace_put_u32_le(&mut cinfo, 16, vpid);
            ptrace_put_u32_le(&mut cinfo, 20, p.cred().uid);
            ptrace_put_u32_le(&mut cinfo, 24, stop_sig);
            crate::signal::send_process_info(&tracer, crate::signal::SIGCHLD, cinfo);
        }
        tracer.child_wq.wake_all();
    }

    while p.ptrace_stopped.load()
        && (p.pending.load() & (1u64 << (crate::signal::SIGKILL - 1))) == 0
    {
        let p_ref = &p;
        let pred = || -> bool {
            !p_ref.ptrace_stopped.load()
                || (p_ref.pending.load() & (1u64 << (crate::signal::SIGKILL - 1))) != 0
        };
        p.ptrace_wq.wait_until(pred);
    }
    let rsig = p.ptrace_resume_sig.swap(0);
    if rsig > 0 && rsig <= 64 && rsig != crate::signal::SIGKILL {
        crate::signal::send_thread(&th, rsig);
    }
}

pub fn sys_ptrace(request: i64, pid: i64, addr: u64, data: u64) -> R {
    let me = process::current_process().ok_or(ESRCH)?;

    if request == PTRACE_TRACEME {
        if me.ptracer_pid.load() != 0 {
            return Err(EPERM);
        }
        let parent = me.parent_proc().ok_or(EPERM)?;
        if me.ptracer_pid.compare_exchange(0, parent.pid).is_err() {
            return Err(EPERM);
        }
        return Ok(0);
    }

    if pid <= 0 {
        return Err(ESRCH);
    }
    let hpid = crate::nsproxy::host_pid_for_current(pid as u32).ok_or(ESRCH)?;
    let (target, target_th): (Arc<Process>, Option<Arc<Thread>>) =
        if let Some(p) = process::find_process(hpid) {
            let th = match find_thread_in_proc(&p, hpid) {
                Some(t) => Some(t),
                None => first_thread_in_proc(&p),
            };
            (p, th)
        } else {
            let procs = process::all_processes();
            let mut found: Option<(Arc<Process>, Option<Arc<Thread>>)> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let p = procs[pi].clone();
                if let Some(th) = find_thread_in_proc(&p, hpid) {
                    found = Some((p, Some(th)));
                    break;
                }
                pi += 1;
            }
            found.ok_or(ESRCH)?
        };

    if request == PTRACE_ATTACH || request == PTRACE_SEIZE {
        validate_attach_preconditions(
            request == PTRACE_SEIZE,
            addr,
            target.pid == me.pid,
            target.zombie.load(),
            target.ptracer_pid.load(),
        )?;
        ptrace_may_access(&me, &target)?;
        if target.ptracer_pid.compare_exchange(0, me.pid).is_err() {
            return Err(EPERM);
        }
        {
            let mut pts_g = me.ptraced.lock_irqsave();
            let pts = pts_g.borrow_mut();
            let mut next_pts: alloc::vec::Vec<u32> = alloc::vec::Vec::new();
            let mut has_target = false;
            let mut i: usize = 0;
            while i < pts.len()
                invariant
                    0 <= i <= pts@.len(),
                decreases pts@.len() - i,
            {
                let cpid = pts[i];
                let keep = match process::find_process(cpid) {
                    Some(cp) => cp.ptracer_pid.load() == me.pid,
                    None => false,
                };
                if keep {
                    if cpid == target.pid {
                        has_target = true;
                    }
                    next_pts.push(cpid);
                }
                i += 1;
            }
            if !has_target {
                next_pts.push(target.pid);
            }
            *pts = next_pts;
        }
        if request == PTRACE_ATTACH {
            let si = crate::signal::info_from_current(crate::signal::SIGSTOP, crate::signal::SI_USER);
            crate::signal::send_process_info(&target, crate::signal::SIGSTOP, si);
        } else {
            let opts = ptrace_validate_options(data)?;
            target.ptrace_opts.store(opts);
        }
        return Ok(0);
    }

    if target.ptracer_pid.load() != me.pid {
        return Err(ESRCH);
    }

    if request == PTRACE_KILL {
        crate::signal::send_process(&target, crate::signal::SIGKILL);
        target.ptrace_interrupt.store(false);
        target.ptrace_resume_sig.store(0);
        target.ptrace_stopped.store(false);
        target.ptrace_wq.wake_all();
        return Ok(0);
    }

    if request == PTRACE_INTERRUPT {
        target.ptrace_interrupt.store(true);
        crate::signal::wake_process_threads(&target);
        return Ok(0);
    }

    if !target.ptrace_stopped.load() {
        return Err(ESRCH);
    }

    let th_id = match &target_th {
        Some(t) => t.tid,
        None => target.pid,
    };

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
        PTRACE_GETSIGINFO => {
            let si = *target.ptrace_siginfo.lock_irqsave();
            copy_to_user(data, &si).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_SETSIGINFO => {
            let mut si = [0u8; 128];
            copy_from_user(&mut si, data).map_err(|_| EFAULT)?;
            *target.ptrace_siginfo.lock_irqsave() = si;
            Ok(0)
        }
        PTRACE_CONT | PTRACE_SYSCALL | PTRACE_SINGLESTEP => {
            let rsig = ptrace_validate_resume_sig(data)?;
            let is_syscall = request == PTRACE_SYSCALL;
            let is_step = request == PTRACE_SINGLESTEP;
            target.ptrace_syscall.store(is_syscall);
            ptrace_set_trace(th_id, is_step, is_syscall);
            if let Some(ref th) = target_th {
                if let Some(task) = th.task_get() {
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
            }
            target.ptrace_interrupt.store(false);
            target.ptrace_resume_sig.store(rsig);
            target.ptrace_stopped.store(false);
            target.ptrace_wq.wake_all();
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
                    let cpid = pts[i];
                    let keep = match process::find_process(cpid) {
                        Some(p) => p.pid != target.pid,
                        None => false,
                    };
                    if keep {
                        filtered.push(cpid);
                    }
                    i += 1;
                }
                *pts = filtered;
            }
            {
                let mut map = PTRACE_META.lock_irqsave();
                let _ = map.remove(&th_id);
                let _ = map.remove(&target.pid);
            }
            target.ptracer_pid.store(0);
            target.ptrace_syscall.store(false);
            target.ptrace_interrupt.store(false);
            target.ptrace_resume_sig.store(rsig);
            target.ptrace_stopped.store(false);
            target.ptrace_stop_reported.store(false);
            target.ptrace_wq.wake_all();
            Ok(0)
        }
        PTRACE_SETOPTIONS => {
            let opts = ptrace_validate_options(data)?;
            target.ptrace_opts.store(opts);
            Ok(0)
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
            let th = target_th.ok_or(ESRCH)?;
            if addr == NT_ARM_TLS {
                if request == PTRACE_GETREGSET {
                    let tls = vfs::vops::u64_to_le(th.tpidr.load());
                    ptrace_copy_prefix_to_user(iov.iov_base, &tls, len)?;
                } else {
                    let mut tls = vfs::vops::u64_to_le(th.tpidr.load());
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
                    th.tpidr.store(vfs::vops::u64_from_le(tls));
                }
            } else {
                let task = th.task_get().ok_or(ESRCH)?;
                let frame = task.user_frame();
                let mut pt_regs = uapi::PtRegs::default();
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs {
                    frame,
                    out: &mut pt_regs,
                });
                let mut regs = pt_regs.user_regs;
                let mut fp_raw = th.fp_snapshot();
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
                        th.fp_restore(&fp_raw);
                    }
                }
            }
            iov.iov_len = len as u64;
            write_val(data, &iov).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_GETSIGMASK => {
            validate_sigmask_addr(addr)?;
            let th = target_th.ok_or(ESRCH)?;
            let mask = th.sigmask.load();
            write_val(data, &mask).map_err(|_| EFAULT)?;
            Ok(0)
        }
        PTRACE_SETSIGMASK => {
            validate_sigmask_addr(addr)?;
            let mask: u64 = read_val(data).map_err(|_| EFAULT)?;
            let th = target_th.ok_or(ESRCH)?;
            th.sigmask.store(sanitize_ptrace_sigmask(mask));
            Ok(0)
        }
        PTRACE_LISTEN => Ok(0),
        _ => Err(EIO),
    }
}

} // verus!
