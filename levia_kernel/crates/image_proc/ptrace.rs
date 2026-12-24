// SPDX-License-Identifier: Apache-2.0
//! Verified ptrace request/option validators, arm64 regset offsets, and tracee FSM.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use uapi::UserPtRegs;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


global size_of UserPtRegs == 272;

pub const PTRACE_TRACEME: i64 = 0;
pub const PTRACE_PEEKTEXT: i64 = 1;
pub const PTRACE_PEEKDATA: i64 = 2;
pub const PTRACE_PEEKUSR: i64 = 3;
pub const PTRACE_POKETEXT: i64 = 4;
pub const PTRACE_POKEDATA: i64 = 5;
pub const PTRACE_POKEUSR: i64 = 6;
pub const PTRACE_CONT: i64 = 7;
pub const PTRACE_KILL: i64 = 8;
pub const PTRACE_SINGLESTEP: i64 = 9;
pub const PTRACE_ATTACH: i64 = 16;
pub const PTRACE_DETACH: i64 = 17;
pub const PTRACE_SYSCALL: i64 = 24;

pub const PTRACE_SETOPTIONS: i64 = 0x4200;
pub const PTRACE_GETEVENTMSG: i64 = 0x4201;
pub const PTRACE_GETSIGINFO: i64 = 0x4202;
pub const PTRACE_SETSIGINFO: i64 = 0x4203;
pub const PTRACE_GETREGSET: i64 = 0x4204;
pub const PTRACE_SETREGSET: i64 = 0x4205;
pub const PTRACE_SEIZE: i64 = 0x4206;
pub const PTRACE_INTERRUPT: i64 = 0x4207;
pub const PTRACE_LISTEN: i64 = 0x4208;
pub const PTRACE_GETSIGMASK: i64 = 0x420a;
pub const PTRACE_SECCOMP_GET_METADATA: i64 = 0x420d;
pub const PTRACE_GET_SYSCALL_INFO: i64 = 0x420e;
pub const PTRACE_SET_SYSCALL_INFO: i64 = 0x4212;
pub const PTRACE_SYSCALL_INFO_NONE: u8 = 0;
pub const PTRACE_SYSCALL_INFO_ENTRY: u8 = 1;
pub const PTRACE_SYSCALL_INFO_EXIT: u8 = 2;
pub const PTRACE_SYSCALL_INFO_SECCOMP: u8 = 3;
/// sizeof(struct ptrace_syscall_info) since Linux 6.16 (seccomp.reserved2 included).
pub const PTRACE_SYSCALL_INFO_SIZE: usize = 88;
/// AUDIT_ARCH_AARCH64, syscall_get_arch() on arm64.
pub const AUDIT_ARCH_AARCH64_PTRACE: u32 = 0xC000_00B7;

/// The stop code of a syscall stop under PTRACE_O_TRACESYSGOOD: SIGTRAP | 0x80.
pub const PTRACE_SYSGOOD_STOP_CODE: u32 = 0x85;
/// The stop code of a seccomp stop: SIGTRAP | (PTRACE_EVENT_SECCOMP << 8).
pub const PTRACE_SECCOMP_STOP_CODE: u32 = 0x705;

/// ptrace_get_syscall_info_op(): the kind of syscall stop, from the stop's si_code
/// (its exit code) and ptrace_message. Syscall stops count only with PTRACE_O_TRACESYSGOOD.
pub const fn syscall_info_op(stop_code: u32, event_msg: u64) -> (op: u8)
    ensures
        (stop_code == PTRACE_SYSGOOD_STOP_CODE && event_msg == PTRACE_EVENTMSG_SYSCALL_ENTRY) ==> op == PTRACE_SYSCALL_INFO_ENTRY,
        (stop_code == PTRACE_SYSGOOD_STOP_CODE && event_msg == PTRACE_EVENTMSG_SYSCALL_EXIT) ==> op == PTRACE_SYSCALL_INFO_EXIT,
        stop_code == PTRACE_SECCOMP_STOP_CODE ==> op == PTRACE_SYSCALL_INFO_SECCOMP,
        (stop_code != PTRACE_SYSGOOD_STOP_CODE && stop_code != PTRACE_SECCOMP_STOP_CODE) ==> op == PTRACE_SYSCALL_INFO_NONE,
        op <= 3u8,
{
    if stop_code == PTRACE_SYSGOOD_STOP_CODE {
        if event_msg == PTRACE_EVENTMSG_SYSCALL_ENTRY {
            PTRACE_SYSCALL_INFO_ENTRY
        } else if event_msg == PTRACE_EVENTMSG_SYSCALL_EXIT {
            PTRACE_SYSCALL_INFO_EXIT
        } else {
            PTRACE_SYSCALL_INFO_NONE
        }
    } else if stop_code == PTRACE_SECCOMP_STOP_CODE {
        PTRACE_SYSCALL_INFO_SECCOMP
    } else {
        PTRACE_SYSCALL_INFO_NONE
    }
}

/// The size PTRACE_GET_SYSCALL_INFO returns for each op: offsetof(entry),
/// offsetofend(entry.args), offsetofend(exit.is_error), offsetofend(seccomp.reserved2).
pub const fn syscall_info_size(op: u8) -> (n: usize)
    ensures
        op == PTRACE_SYSCALL_INFO_ENTRY ==> n == 80usize,
        op == PTRACE_SYSCALL_INFO_EXIT ==> n == 33usize,
        op == PTRACE_SYSCALL_INFO_SECCOMP ==> n == 88usize,
        op > 3u8 || op == PTRACE_SYSCALL_INFO_NONE ==> n == 24usize,
        n <= PTRACE_SYSCALL_INFO_SIZE,
{
    if op == PTRACE_SYSCALL_INFO_ENTRY {
        80
    } else if op == PTRACE_SYSCALL_INFO_EXIT {
        33
    } else if op == PTRACE_SYSCALL_INFO_SECCOMP {
        88
    } else {
        24
    }
}
pub const PTRACE_SETSIGMASK: i64 = 0x420b;

pub const PTRACE_O_TRACESYSGOOD: u32 = 1 << 0;
pub const PTRACE_O_TRACEFORK: u32 = 1 << 1;
pub const PTRACE_O_TRACEVFORK: u32 = 1 << 2;
pub const PTRACE_O_TRACECLONE: u32 = 1 << 3;
pub const PTRACE_O_TRACEEXEC: u32 = 1 << 4;
pub const PTRACE_O_TRACEVFORKDONE: u32 = 1 << 5;
pub const PTRACE_O_TRACEEXIT: u32 = 1 << 6;
pub const PTRACE_O_TRACESECCOMP: u32 = 1 << 7;
#[allow(dead_code)]
pub const PTRACE_O_EXITKILL: u32 = 1 << 20;
pub const PTRACE_O_SUSPEND_SECCOMP: u32 = 1 << 21;
pub const PTRACE_O_MASK: u32 = 0x0030_00ff;

pub const PTRACE_EVENT_FORK: u32 = 1;
pub const PTRACE_EVENT_VFORK: u32 = 2;
pub const PTRACE_EVENT_CLONE: u32 = 3;
pub const PTRACE_EVENT_EXEC: u32 = 4;
pub const PTRACE_EVENT_VFORK_DONE: u32 = 5;
pub const PTRACE_EVENT_EXIT: u32 = 6;
pub const PTRACE_EVENT_SECCOMP: u32 = 7;

pub const PTRACE_NOTIFY_SYSCALL_ENTER: u32 = 0x102;
pub const PTRACE_NOTIFY_SYSCALL_EXIT: u32 = 0x103;
pub const PTRACE_NOTIFY_SINGLESTEP_TRAP: u32 = 0x100;
pub const PTRACE_NOTIFY_PREPARE_ERET: u32 = 0x101;

pub const DBG_SPSR_SS: u64 = 1u64 << 21;
pub const MDSCR_EL1_SS: u64 = 1u64 << 0;

/// PTRACE_GETEVENTMSG at a syscall-entry and a syscall-exit stop (ptrace_report_syscall()).
pub const PTRACE_EVENTMSG_SYSCALL_ENTRY: u64 = 1;
pub const PTRACE_EVENTMSG_SYSCALL_EXIT: u64 = 2;
pub const NT_PRSTATUS: u64 = 1;
pub const NT_PRFPREG: u64 = 2;
pub const NT_ARM_TLS: u64 = 0x401;
/// The syscall number a tracer may change at a syscall stop (arm64 `regs->syscallno`).
pub const NT_ARM_SYSTEM_CALL: u64 = 0x404;
/// FEAT_PAuth regsets (arch/arm64/kernel/ptrace.c): the bits a PAC takes (read only),
/// the four address keys, the generic key, and which address keys are enabled.
pub const NT_ARM_PAC_MASK: u64 = 0x406;
pub const NT_ARM_PACA_KEYS: u64 = 0x407;
pub const NT_ARM_PACG_KEYS: u64 = 0x408;
pub const NT_ARM_PAC_ENABLED_KEYS: u64 = 0x40a;
/// struct user_pac_mask: two u64s.
pub const USER_PAC_MASK_SIZE: usize = 16;
/// struct user_pac_address_keys: four __uint128_t.
pub const USER_PACA_KEYS_SIZE: usize = 64;
/// struct user_pac_generic_keys: one __uint128_t.
pub const USER_PACG_KEYS_SIZE: usize = 16;
/// The enabled-keys regset is one long.
pub const USER_PAC_ENABLED_SIZE: usize = 8;
#[allow(dead_code)]
pub const USER_PT_REGS_X_COUNT: usize = 31;
pub const USER_PT_REGS_SP_OFF: usize = 248;
pub const USER_PT_REGS_PC_OFF: usize = 256;
pub const USER_PT_REGS_PSTATE_OFF: usize = 264;
pub const USER_PT_REGS_SIZE: usize = 272;
#[allow(dead_code)]
pub const USER_PT_REGS_WORDS: usize = 34;
pub const USER_FPSIMD_SIZE: usize = 528;
pub const USER_TLS_SIZE: usize = 8;
/// NT_ARM_SYSTEM_CALL is one `int`.
pub const USER_SYSCALL_SIZE: usize = 4;

pub const PTRACE_MAX_SIG: u64 = 64;
pub const PTRACE_SIGMASK_BYTES: u64 = 8;
pub const PSTATE_MODE_MASK: u64 = 0x1f;
pub const PSTATE_DAIF_MASK: u64 = 0x3c0;
pub const PSTATE_PRIV_MASK: u64 =
    PSTATE_MODE_MASK | PSTATE_DAIF_MASK | (1u64 << 22) | (1u64 << 23) | 0xffff_ffff_0000_0000u64;
pub const UNBLOCKABLE_SIG_MASK: u64 = (1u64 << 8) | (1u64 << 18);

#[repr(C)]
#[derive(Clone, Copy)]
pub struct UserIov {
    pub iov_base: u64,
    pub iov_len: u64,
}

global size_of UserIov == 16;

pub open spec fn spec_valid_reg_offset(off: usize) -> bool {
    off < USER_PT_REGS_SIZE && (off % 8usize) == 0usize
}

pub open spec fn spec_valid_regset_span(off: usize, len: usize) -> bool {
    off <= USER_PT_REGS_SIZE && len <= USER_PT_REGS_SIZE - off
}

pub proof fn lemma_user_pt_regs_layout()
    ensures
        vstd::layout::size_of::<uapi::UserPtRegs>() == USER_PT_REGS_SIZE,
        USER_PT_REGS_X_COUNT * 8usize == USER_PT_REGS_SP_OFF,
        USER_PT_REGS_SP_OFF + 8usize == USER_PT_REGS_PC_OFF,
        USER_PT_REGS_PC_OFF + 8usize == USER_PT_REGS_PSTATE_OFF,
        USER_PT_REGS_PSTATE_OFF + 8usize == USER_PT_REGS_SIZE,
        USER_PT_REGS_WORDS * 8usize == USER_PT_REGS_SIZE,
{
}

pub open spec fn spec_regset_copy_len(iov_len: u64) -> usize {
    if iov_len >= (USER_PT_REGS_SIZE as u64) {
        USER_PT_REGS_SIZE
    } else {
        iov_len as usize
    }
}

pub const fn regset_copy_len(iov_len: u64, max_len: usize) -> (len: usize)
    ensures
        len <= max_len,
        (len as u64) <= iov_len,
{
    if iov_len >= max_len as u64 {
        max_len
    } else {
        iov_len as usize
    }
}

pub const fn validate_regset_request(addr: u64, iov_len: u64) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (addr == NT_PRSTATUS || addr == NT_PRFPREG || addr == NT_ARM_TLS
            || (addr == NT_ARM_SYSTEM_CALL && iov_len % (USER_SYSCALL_SIZE as u64) == 0u64)
            || ((addr == NT_ARM_PAC_MASK || addr == NT_ARM_PAC_ENABLED_KEYS) && iov_len % 8u64 == 0u64)
            || ((addr == NT_ARM_PACA_KEYS || addr == NT_ARM_PACG_KEYS) && iov_len % 16u64 == 0u64)),
        res.is_ok() ==> (
            (addr == NT_PRSTATUS ==> res.unwrap() <= USER_PT_REGS_SIZE)
            && (addr == NT_PRFPREG ==> res.unwrap() <= USER_FPSIMD_SIZE)
            && (addr == NT_ARM_TLS ==> res.unwrap() <= USER_TLS_SIZE)
            && (addr == NT_ARM_SYSTEM_CALL ==> res.unwrap() <= USER_SYSCALL_SIZE)
            && (addr == NT_ARM_PAC_MASK ==> res.unwrap() <= USER_PAC_MASK_SIZE)
            && (addr == NT_ARM_PACA_KEYS ==> res.unwrap() <= USER_PACA_KEYS_SIZE)
            && (addr == NT_ARM_PACG_KEYS ==> res.unwrap() <= USER_PACG_KEYS_SIZE)
            && (addr == NT_ARM_PAC_ENABLED_KEYS ==> res.unwrap() <= USER_PAC_ENABLED_SIZE)
            && (res.unwrap() as u64) <= iov_len
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if addr == NT_PRSTATUS {
        Ok(regset_copy_len(iov_len, USER_PT_REGS_SIZE))
    } else if addr == NT_PRFPREG {
        Ok(regset_copy_len(iov_len, USER_FPSIMD_SIZE))
    } else if addr == NT_ARM_TLS {
        Ok(regset_copy_len(iov_len, USER_TLS_SIZE))
    } else if addr == NT_ARM_SYSTEM_CALL {
        // ptrace_regset(): the length must be a whole number of 4-byte entries.
        if iov_len % (USER_SYSCALL_SIZE as u64) != 0 {
            Err(EINVAL)
        } else {
            Ok(regset_copy_len(iov_len, USER_SYSCALL_SIZE))
        }
    } else if addr == NT_ARM_PAC_MASK || addr == NT_ARM_PAC_ENABLED_KEYS {
        // entries of 8 bytes
        if iov_len % 8 != 0 {
            Err(EINVAL)
        } else if addr == NT_ARM_PAC_MASK {
            Ok(regset_copy_len(iov_len, USER_PAC_MASK_SIZE))
        } else {
            Ok(regset_copy_len(iov_len, USER_PAC_ENABLED_SIZE))
        }
    } else if addr == NT_ARM_PACA_KEYS || addr == NT_ARM_PACG_KEYS {
        // entries of 16 bytes (__uint128_t)
        if iov_len % 16 != 0 {
            Err(EINVAL)
        } else if addr == NT_ARM_PACA_KEYS {
            Ok(regset_copy_len(iov_len, USER_PACA_KEYS_SIZE))
        } else {
            Ok(regset_copy_len(iov_len, USER_PACG_KEYS_SIZE))
        }
    } else {
        Err(EINVAL)
    }
}

pub const fn ptrace_validate_options(opts: u64) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (opts & !(PTRACE_O_MASK as u64)) == 0u64,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (opts & !(PTRACE_O_MASK as u64)) != 0 {
        Err(EINVAL)
    } else {
        Ok(opts as u32)
    }
}

pub const fn ptrace_syscall_stop_sig(opts: u32) -> (sig: u32)
    ensures
        (opts & PTRACE_O_TRACESYSGOOD) != 0u32 ==> sig == 0x85u32,
        (opts & PTRACE_O_TRACESYSGOOD) == 0u32 ==> sig == 5u32,
{
    if (opts & PTRACE_O_TRACESYSGOOD) != 0 { 0x85u32 } else { 5u32 }
}

/// What exit_notify() tells a traced task's tracer when the task exits.
/// Nothing apart: the task is its process's leader and the tracer is its
/// parent, which reaps the zombie anyway.
pub const PTRACE_EXIT_NONE: u8 = 0;
/// The thread's exit, at once: the task is not its process's leader.
pub const PTRACE_EXIT_NOW: u8 = 1;
/// The process's exit, once it is a zombie (delay_group_leader()): the task
/// is the leader and its parent is another task.
pub const PTRACE_EXIT_AT_ZOMBIE: u8 = 2;

/// Which exit report a tracer gets for a traced task that is (`is_leader`)
/// or is not its process's leader, traced by its parent or by another task.
pub const fn ptrace_exit_report(is_leader: bool, tracer_is_parent: bool) -> (r: u8)
    ensures
        !is_leader ==> r == PTRACE_EXIT_NOW,
        is_leader && tracer_is_parent ==> r == PTRACE_EXIT_NONE,
        is_leader && !tracer_is_parent ==> r == PTRACE_EXIT_AT_ZOMBIE,
{
    if !is_leader {
        PTRACE_EXIT_NOW
    } else if tracer_is_parent {
        PTRACE_EXIT_NONE
    } else {
        PTRACE_EXIT_AT_ZOMBIE
    }
}

pub const fn ptrace_event_opt_bit(event: u32) -> (bit: u32) {
    match event {
        PTRACE_EVENT_FORK => PTRACE_O_TRACEFORK,
        PTRACE_EVENT_VFORK => PTRACE_O_TRACEVFORK,
        PTRACE_EVENT_CLONE => PTRACE_O_TRACECLONE,
        PTRACE_EVENT_EXEC => PTRACE_O_TRACEEXEC,
        PTRACE_EVENT_VFORK_DONE => PTRACE_O_TRACEVFORKDONE,
        PTRACE_EVENT_EXIT => PTRACE_O_TRACEEXIT,
        PTRACE_EVENT_SECCOMP => PTRACE_O_TRACESECCOMP,
        _ => 0,
    }
}

fn put_u64_le(buf: &mut [u8; 272], off: usize, v: u64)
    requires
        off + 8 <= 272,
{
    let mut k: usize = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            off + 8 <= 272,
        decreases 8 - k,
    {
        #[verifier::truncate]
        let b = (v >> ((k as u64) * 8u64)) as u8;
        buf[off + k] = b;
        k += 1;
    }
}

fn get_u64_le(buf: &[u8; 272], off: usize) -> (v: u64)
    requires
        off + 8 <= 272,
{
    let mut v: u64 = 0;
    let mut k: usize = 0;
    while k < 8
        invariant
            0 <= k <= 8,
            off + 8 <= 272,
        decreases 8 - k,
    {
        v |= (buf[off + k] as u64) << ((k as u64) * 8u64);
        k += 1;
    }
    v
}

pub fn encode_user_pt_regs(regs: &uapi::UserPtRegs) -> (out: [u8; 272]) {
    let mut out = [0u8; 272];
    let mut i: usize = 0;
    while i < 31
        invariant
            0 <= i <= 31,
        decreases 31 - i,
    {
        put_u64_le(&mut out, i * 8, regs.regs[i]);
        i += 1;
    }
    put_u64_le(&mut out, USER_PT_REGS_SP_OFF, regs.sp);
    put_u64_le(&mut out, USER_PT_REGS_PC_OFF, regs.pc);
    put_u64_le(&mut out, USER_PT_REGS_PSTATE_OFF, regs.pstate);
    out
}

pub fn decode_user_pt_regs(buf: &[u8; 272]) -> (regs: uapi::UserPtRegs) {
    let mut regs = [0u64; 31];
    let mut i: usize = 0;
    while i < 31
        invariant
            0 <= i <= 31,
        decreases 31 - i,
    {
        regs[i] = get_u64_le(buf, i * 8);
        i += 1;
    }
    uapi::UserPtRegs {
        regs,
        sp: get_u64_le(buf, USER_PT_REGS_SP_OFF),
        pc: get_u64_le(buf, USER_PT_REGS_PC_OFF),
        pstate: get_u64_le(buf, USER_PT_REGS_PSTATE_OFF),
    }
}

pub fn encode_user_fpsimd(fp: &[u128; 33]) -> (out: [u8; 528]) {
    let mut out = [0u8; 528];
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        let v = fp[i];
        let mut k: usize = 0;
        while k < 16
            invariant
                0 <= k <= 16,
                i < 32,
            decreases 16 - k,
        {
            #[verifier::truncate]
            let b = (v >> ((k as u32) * 8u32)) as u8;
            out[i * 16 + k] = b;
            k += 1;
        }
        i += 1;
    }
    let meta = fp[32];
    #[verifier::truncate]
    let fpsr = meta as u32;
    #[verifier::truncate]
    let fpcr = (meta >> 64u32) as u32;
    let mut j: usize = 0;
    while j < 4
        invariant
            0 <= j <= 4,
        decreases 4 - j,
    {
        #[verifier::truncate]
        let br = (fpsr >> ((j as u32) * 8u32)) as u8;
        #[verifier::truncate]
        let bc = (fpcr >> ((j as u32) * 8u32)) as u8;
        out[512 + j] = br;
        out[516 + j] = bc;
        j += 1;
    }
    out
}

pub fn decode_user_fpsimd(buf: &[u8; 528], fp: &mut [u128; 33]) {
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        let mut v: u128 = 0;
        let mut k: usize = 0;
        while k < 16
            invariant
                0 <= k <= 16,
                i < 32,
            decreases 16 - k,
        {
            v |= (buf[i * 16 + k] as u128) << ((k as u32) * 8u32);
            k += 1;
        }
        fp[i] = v;
        i += 1;
    }
    let mut fpsr: u64 = 0;
    let mut fpcr: u64 = 0;
    let mut j: usize = 0;
    while j < 4
        invariant
            0 <= j <= 4,
        decreases 4 - j,
    {
        fpsr |= (buf[512 + j] as u64) << ((j as u64) * 8u64);
        fpcr |= (buf[516 + j] as u64) << ((j as u64) * 8u64);
        j += 1;
    }
    fp[32] = (fpsr as u128) | ((fpcr as u128) << 64u32);
}

pub const fn validate_user_pstate(pstate: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (pstate & PSTATE_PRIV_MASK) == 0u64,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (pstate & PSTATE_PRIV_MASK) != 0 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn validate_sigmask_addr(addr: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> addr == PTRACE_SIGMASK_BYTES,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if addr != PTRACE_SIGMASK_BYTES {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn sanitize_ptrace_sigmask(mask: u64) -> (clean: u64)
    ensures
        clean == (mask & !UNBLOCKABLE_SIG_MASK),
        (clean & (1u64 << 8u64)) == 0u64,
        (clean & (1u64 << 18u64)) == 0u64,
{
    let clean = mask & !UNBLOCKABLE_SIG_MASK;
    proof {
        assert((clean & (1u64 << 8u64)) == 0u64 && (clean & (1u64 << 18u64)) == 0u64) by (bit_vector)
            requires clean == (mask & !((1u64 << 8u64) | (1u64 << 18u64)));
    }
    clean
}

pub const fn ptrace_validate_resume_sig(sig: u64) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> sig <= PTRACE_MAX_SIG,
        res.is_ok() ==> res.unwrap() == (sig as u32) && res.unwrap() <= 64u32,
        res.is_err() ==> res.unwrap_err() == EIO,
{
    if sig > PTRACE_MAX_SIG {
        Err(EIO)
    } else {
        Ok(sig as u32)
    }
}

pub const fn validate_attach_preconditions(
    is_seize: bool,
    addr: u64,
    same_pid: bool,
    target_zombie: bool,
    cur_tracer: u32,
) -> (res: Result<(), i32>)
    ensures
        (is_seize && addr != 0u64) ==> res == Err::<(), i32>(EIO),
        (!(is_seize && addr != 0u64) && same_pid) ==> res == Err::<(), i32>(EPERM),
        (!(is_seize && addr != 0u64) && !same_pid && target_zombie) ==> res == Err::<(), i32>(ESRCH),
        (!(is_seize && addr != 0u64) && !same_pid && !target_zombie && cur_tracer != 0u32) ==> res == Err::<(), i32>(EPERM),
        res.is_ok() <==> (!(is_seize && addr != 0u64) && !same_pid && !target_zombie && cur_tracer == 0u32),
{
    if is_seize && addr != 0 {
        return Err(EIO);
    }
    if same_pid {
        return Err(EPERM);
    }
    if target_zombie {
        return Err(ESRCH);
    }
    if cur_tracer != 0 {
        return Err(EPERM);
    }
    Ok(())
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct TraceeState {
    pub tracer_pid: u32,
    pub stopped: bool,
    pub stop_reported: bool,
    pub stop_sig: u32,
    pub resume_sig: u32,
    pub syscall_trace: bool,
    pub seized: bool,
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum TraceeEvent {
    Attach { tracer_pid: u32, seize: bool, addr: u64 },
    Traceme { parent_pid: u32 },
    EnterStop { sig: u32 },
    ReportWait,
    Cont { caller_pid: u32, sig: u64, syscall: bool },
    Detach { caller_pid: u32, sig: u64 },
    Kill { caller_pid: u32 },
    Interrupt { caller_pid: u32 },
    TracerExit,
}

impl TraceeState {
    pub open spec fn spec_wf(self) -> bool {
        (self.tracer_pid == 0u32 ==> (
            !self.stopped
            && !self.stop_reported
            && !self.syscall_trace
            && !self.seized
        ))
        && (self.stop_reported ==> self.stopped)
        && self.stop_sig <= 64u32
        && self.resume_sig <= 64u32
    }

    #[allow(dead_code)]
    pub const fn unattached() -> (st: Self)
        ensures
            st.spec_wf(),
            st.tracer_pid == 0u32,
            !st.stopped,
    {
        TraceeState {
            tracer_pid: 0,
            stopped: false,
            stop_reported: false,
            stop_sig: 0,
            resume_sig: 0,
            syscall_trace: false,
            seized: false,
        }
    }
}

#[allow(dead_code)]
pub const fn step_tracee_state(st: TraceeState, ev: TraceeEvent) -> (res: Result<TraceeState, i32>)
    requires
        st.spec_wf(),
    ensures
        res.is_ok() ==> res.unwrap().spec_wf(),
        ({
            match ev {
                TraceeEvent::Attach { tracer_pid, seize, addr } => {
                    res.is_ok() <==> (tracer_pid != 0u32 && st.tracer_pid == 0u32 && (!seize || addr == 0u64))
                }
                TraceeEvent::Traceme { parent_pid } => {
                    res.is_ok() <==> (parent_pid != 0u32 && st.tracer_pid == 0u32)
                }
                TraceeEvent::EnterStop { sig } => {
                    (res.is_ok() <==> (st.tracer_pid != 0u32 && 1u32 <= sig && sig <= 64u32 && sig != 9u32))
                        && (res.is_ok() ==> (
                            res.unwrap().stopped
                            && !res.unwrap().stop_reported
                            && res.unwrap().stop_sig == sig
                            && res.unwrap().resume_sig == 0u32
                        ))
                }
                TraceeEvent::ReportWait => {
                    (res.is_ok() <==> (st.tracer_pid != 0u32 && st.stopped && !st.stop_reported))
                        && (res.is_ok() ==> res.unwrap().stop_reported && res.unwrap().stopped)
                }
                TraceeEvent::Cont { caller_pid, sig, syscall } => {
                    (res.is_ok() <==> (caller_pid != 0u32 && st.tracer_pid == caller_pid && st.stopped && sig <= 64u64))
                        && (res.is_ok() ==> (
                            !res.unwrap().stopped
                            && !res.unwrap().stop_reported
                            && res.unwrap().resume_sig == (sig as u32)
                            && res.unwrap().syscall_trace == syscall
                            && res.unwrap().tracer_pid == st.tracer_pid
                        ))
                }
                TraceeEvent::Detach { caller_pid, sig } => {
                    (res.is_ok() <==> (caller_pid != 0u32 && st.tracer_pid == caller_pid && st.stopped && sig <= 64u64))
                        && (res.is_ok() ==> (
                            res.unwrap().tracer_pid == 0u32
                            && !res.unwrap().stopped
                            && !res.unwrap().stop_reported
                            && !res.unwrap().syscall_trace
                            && res.unwrap().resume_sig == (sig as u32)
                        ))
                }
                TraceeEvent::Kill { caller_pid } => {
                    (res.is_ok() <==> (caller_pid != 0u32 && st.tracer_pid == caller_pid))
                        && (res.is_ok() ==> (
                            !res.unwrap().stopped
                            && !res.unwrap().stop_reported
                            && res.unwrap().resume_sig == 0u32
                        ))
                }
                TraceeEvent::Interrupt { caller_pid } => {
                    res.is_ok() <==> (caller_pid != 0u32 && st.tracer_pid == caller_pid)
                }
                TraceeEvent::TracerExit => {
                    res.is_ok() && res.unwrap().tracer_pid == 0u32 && !res.unwrap().stopped
                }
            }
        }),
{
    match ev {
        TraceeEvent::Attach { tracer_pid, seize, addr } => {
            if seize && addr != 0 {
                return Err(EIO);
            }
            if tracer_pid == 0 || st.tracer_pid != 0 {
                return Err(EPERM);
            }
            Ok(TraceeState {
                tracer_pid,
                stopped: false,
                stop_reported: false,
                stop_sig: 0,
                resume_sig: 0,
                syscall_trace: false,
                seized: seize,
            })
        }
        TraceeEvent::Traceme { parent_pid } => {
            if parent_pid == 0 || st.tracer_pid != 0 {
                return Err(EPERM);
            }
            Ok(TraceeState {
                tracer_pid: parent_pid,
                stopped: false,
                stop_reported: false,
                stop_sig: 0,
                resume_sig: 0,
                syscall_trace: false,
                seized: false,
            })
        }
        TraceeEvent::EnterStop { sig } => {
            if st.tracer_pid == 0 || sig == 0 || sig > 64 || sig == 9 {
                return Err(EINVAL);
            }
            Ok(TraceeState {
                tracer_pid: st.tracer_pid,
                stopped: true,
                stop_reported: false,
                stop_sig: sig,
                resume_sig: 0,
                syscall_trace: st.syscall_trace,
                seized: st.seized,
            })
        }
        TraceeEvent::ReportWait => {
            if st.tracer_pid == 0 || !st.stopped || st.stop_reported {
                return Err(ESRCH);
            }
            Ok(TraceeState {
                tracer_pid: st.tracer_pid,
                stopped: true,
                stop_reported: true,
                stop_sig: st.stop_sig,
                resume_sig: st.resume_sig,
                syscall_trace: st.syscall_trace,
                seized: st.seized,
            })
        }
        TraceeEvent::Cont { caller_pid, sig, syscall } => {
            if caller_pid == 0 || st.tracer_pid != caller_pid || !st.stopped {
                return Err(ESRCH);
            }
            let rsig = match ptrace_validate_resume_sig(sig) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(TraceeState {
                tracer_pid: st.tracer_pid,
                stopped: false,
                stop_reported: false,
                stop_sig: st.stop_sig,
                resume_sig: rsig,
                syscall_trace: syscall,
                seized: st.seized,
            })
        }
        TraceeEvent::Detach { caller_pid, sig } => {
            if caller_pid == 0 || st.tracer_pid != caller_pid || !st.stopped {
                return Err(ESRCH);
            }
            let rsig = match ptrace_validate_resume_sig(sig) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            Ok(TraceeState {
                tracer_pid: 0,
                stopped: false,
                stop_reported: false,
                stop_sig: 0,
                resume_sig: rsig,
                syscall_trace: false,
                seized: false,
            })
        }
        TraceeEvent::Kill { caller_pid } => {
            if caller_pid == 0 || st.tracer_pid != caller_pid {
                return Err(ESRCH);
            }
            Ok(TraceeState {
                tracer_pid: st.tracer_pid,
                stopped: false,
                stop_reported: false,
                stop_sig: st.stop_sig,
                resume_sig: 0,
                syscall_trace: st.syscall_trace,
                seized: st.seized,
            })
        }
        TraceeEvent::Interrupt { caller_pid } => {
            if caller_pid == 0 || st.tracer_pid != caller_pid {
                return Err(ESRCH);
            }
            Ok(st)
        }
        TraceeEvent::TracerExit => {
            Ok(TraceeState::unattached())
        }
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<UserIov>() == 16);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<uapi::UserPtRegs>() == 272);
