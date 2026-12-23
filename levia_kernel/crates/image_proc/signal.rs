// SPDX-License-Identifier: Apache-2.0
//! Verified signal mask, sigaction, rt_sigframe, and POSIX timer pure logic.
extern crate alloc;
use alloc::vec::Vec;
use uapi::PtRegs;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const SIGHUP: u32 = 1;
pub const SIGINT: u32 = 2;
pub const SIGQUIT: u32 = 3;
pub const SIGILL: u32 = 4;
pub const SIGTRAP: u32 = 5;
pub const SIGABRT: u32 = 6;
pub const SIGBUS: u32 = 7;
pub const SIGFPE: u32 = 8;
pub const SIGKILL: u32 = 9;
#[allow(dead_code)]
pub const SIGUSR1: u32 = 10;
pub const SIGSEGV: u32 = 11;
#[allow(dead_code)]
pub const SIGUSR2: u32 = 12;
pub const SIGPIPE: u32 = 13;
pub const SIGALRM: u32 = 14;
#[allow(dead_code)]
pub const SIGTERM: u32 = 15;
pub const SIGCHLD: u32 = 17;
pub const SIGCONT: u32 = 18;
pub const SIGSTOP: u32 = 19;
pub const SIGTSTP: u32 = 20;
pub const SIGTTIN: u32 = 21;
pub const SIGTTOU: u32 = 22;
pub const SIGURG: u32 = 23;
pub const SIGXCPU: u32 = 24;
pub const SIGXFSZ: u32 = 25;
pub const SIGWINCH: u32 = 28;
pub const SIGIO: u32 = 29;
pub const SIGSYS: u32 = 31;

/// Returned by a sleeping syscall a signal interrupted: restarted, or
/// turned into EINTR, depending on the handler's SA_RESTART (kernel-internal).
pub const ERESTARTSYS: i32 = 512;
pub const ERESTARTNOINTR: i32 = 513;
pub const ERESTARTNOHAND: i32 = 514;
pub const ERESTART_RESTARTBLOCK: i32 = 516;
pub const NR_RESTART_SYSCALL: u64 = 128;
pub const EINTR: i32 = 4;

/// A call that sets a signal mask for its duration (ppoll, pselect6,
/// epoll_pwait) leaves that mask in force past its return only when a
/// signal interrupted it; it is then restored once the signal is handled.
/// Any other result restores it at once: restore_saved_sigmask_unless() in
/// poll_select_finish() and epoll_pwait().
pub fn call_mask_outlives_return(err: i32) -> (res: bool)
    ensures
        res <==> (err == EINTR || err == ERESTARTSYS || err == ERESTARTNOHAND),
{
    err == EINTR || err == ERESTARTSYS || err == ERESTARTNOHAND
}

pub const SA_NOCLDSTOP: u64 = 1;
#[allow(dead_code)]
pub const SA_SIGINFO: u64 = 4;
pub const SA_ONSTACK: u64 = 0x0800_0000;
pub const SA_RESTART: u64 = 0x1000_0000;
pub const SA_NODEFER: u64 = 0x4000_0000;
pub const SA_RESETHAND: u64 = 0x8000_0000;
pub const SA_RESTORER: u64 = 0x0400_0000;
pub const SIG_DFL: usize = 0;
pub const SIG_IGN: usize = 1;

pub const SIG_BLOCK: i32 = 0;
pub const SIG_UNBLOCK: i32 = 1;
pub const SIG_SETMASK: i32 = 2;

#[allow(dead_code)]
pub const SS_ONSTACK: i32 = 1;
pub const SS_DISABLE: i32 = 2;
/// arm64's MINSIGSTKSZ (arch/arm64/include/uapi/asm/signal.h), also the
/// AT_MINSIGSTKSZ the ELF loader reports.
pub const MINSIGSTKSZ: u64 = 5120;
/// SS_AUTODISARM: accepted as Linux accepts it; Levia does not disarm the
/// stack during the handler (README known gaps).
pub const SS_AUTODISARM: i32 = i32::MIN;

pub const UNBLOCKABLE: u64 = (1u64 << (SIGKILL - 1u32)) | (1u64 << (SIGSTOP - 1u32));

/// A siginfo_t as the arm64 ABI lays it out (128 bytes).
pub type Info = [u8; 128];

pub const SI_USER: i32 = 0;
pub const SI_KERNEL: i32 = 0x80;
/// SIGPOLL si_code values: the reason kill_fasync() was called.
pub const POLL_IN: i32 = 1;
pub const POLL_OUT: i32 = 2;
pub const POLL_MSG: i32 = 3;
pub const POLL_ERR: i32 = 4;
pub const POLL_PRI: i32 = 5;
pub const POLL_HUP: i32 = 6;

/// band_table[] in fs/fcntl.c: the poll bits si_band carries for each POLL_* reason
/// (~0 for any other, as send_sigio_to_task() does).
pub const fn poll_reason_band(reason: i32) -> (band: u64)
    ensures
        reason == POLL_IN ==> band == 0x41u64,
        reason == POLL_OUT ==> band == 0x304u64,
        reason == POLL_MSG ==> band == 0x441u64,
        reason == POLL_ERR ==> band == 0x8u64,
        reason == POLL_PRI ==> band == 0x82u64,
        reason == POLL_HUP ==> band == 0x18u64,
        (reason < POLL_IN || reason > POLL_HUP) ==> band == 0xffff_ffff_ffff_ffffu64,
{
    if reason == POLL_IN {
        0x41 // EPOLLIN | EPOLLRDNORM
    } else if reason == POLL_OUT {
        0x304 // EPOLLOUT | EPOLLWRNORM | EPOLLWRBAND
    } else if reason == POLL_MSG {
        0x441 // EPOLLIN | EPOLLRDNORM | EPOLLMSG
    } else if reason == POLL_ERR {
        0x8 // EPOLLERR
    } else if reason == POLL_PRI {
        0x82 // EPOLLPRI | EPOLLRDBAND
    } else if reason == POLL_HUP {
        0x18 // EPOLLHUP | EPOLLERR
    } else {
        0xffff_ffff_ffff_ffff
    }
}
#[allow(dead_code)]
pub const SI_QUEUE: i32 = -1;
pub const SI_TIMER: i32 = -2;
pub const SI_TKILL: i32 = -6;
#[allow(dead_code)]
pub const BUS_ADRALN: i32 = 1;
pub const BUS_ADRERR: i32 = 2;

pub const SIGINFO_SIZE: u64 = 128;
pub const UC_MCONTEXT: u64 = 176;         // in struct ucontext
pub const SC_RESERVED: u64 = 288;         // in struct sigcontext
pub const FRAME_SIZE: u64 = SIGINFO_SIZE + UC_MCONTEXT + SC_RESERVED + 4096; // 4688
pub const FPSIMD_MAGIC: u32 = 0x4650_8001;
pub const FPSIMD_SIZE: u32 = 528;
pub const ESR_MAGIC: u32 = 0x4553_5201;
pub const ESR_SIZE: u32 = 16;

pub open spec fn spec_valid_sig(sig: u32) -> bool {
    1u32 <= sig && sig <= 64u32
}

pub open spec fn spec_sig_bit(sig: u32) -> u64 {
    if spec_valid_sig(sig) {
        (1u64 << ((sig - 1u32) as u64)) as u64
    } else {
        0u64
    }
}

pub open spec fn spec_is_unblockable(sig: u32) -> bool {
    sig == SIGKILL || sig == SIGSTOP
}

pub open spec fn spec_sanitize_mask(mask: u64) -> u64 {
    mask & !UNBLOCKABLE
}

pub open spec fn spec_deliverable_mask(pending: u64, blocked: u64) -> u64 {
    pending & !spec_sanitize_mask(blocked)
}

spec fn spec_low_mask(n: u32) -> u64 {
    if n == 0u32 {
        0u64
    } else if n >= 64u32 {
        u64::MAX
    } else {
        ((1u64 << (n as u64)) - 1u64) as u64
    }
}

pub proof fn lemma_unblockable_invariants()
    ensures
        spec_sig_bit(SIGKILL) == 256u64,
        spec_sig_bit(SIGSTOP) == 262144u64,
        (UNBLOCKABLE & spec_sig_bit(SIGKILL)) == spec_sig_bit(SIGKILL),
        (UNBLOCKABLE & spec_sig_bit(SIGSTOP)) == spec_sig_bit(SIGSTOP),
        (!UNBLOCKABLE & spec_sig_bit(SIGKILL)) == 0u64,
        (!UNBLOCKABLE & spec_sig_bit(SIGSTOP)) == 0u64,
{
    assert((1u64 << 8u64) == 256u64) by (bit_vector);
    assert((1u64 << 18u64) == 262144u64) by (bit_vector);
    assert((UNBLOCKABLE & (1u64 << 8u64)) == (1u64 << 8u64)) by (bit_vector);
    assert((UNBLOCKABLE & (1u64 << 18u64)) == (1u64 << 18u64)) by (bit_vector);
    assert((!UNBLOCKABLE & (1u64 << 8u64)) == 0u64) by (bit_vector);
    assert((!UNBLOCKABLE & (1u64 << 18u64)) == 0u64) by (bit_vector);
}

pub proof fn lemma_unblockable_other_sig(sig: u32)
    requires
        spec_valid_sig(sig),
        sig != SIGKILL,
        sig != SIGSTOP,
    ensures
        (UNBLOCKABLE & spec_sig_bit(sig)) == 0u64,
        (!UNBLOCKABLE & spec_sig_bit(sig)) == spec_sig_bit(sig),
{
    let b = (1u64 << ((sig - 1u32) as u64)) as u64;
    assert(UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64))) by (bit_vector);
    assert((UNBLOCKABLE & b) == 0u64 && (!UNBLOCKABLE & b) == b) by (bit_vector)
        requires
            1u32 <= sig && sig <= 64u32,
            sig != 9u32,
            sig != 19u32,
            b == (1u64 << ((sig - 1u32) as u64)),
            UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
}

pub proof fn lemma_rt_sigframe_offsets()
    ensures
        FRAME_SIZE == 4688u64,
        (FRAME_SIZE % 16u64) == 0u64,
        (FRAME_SIZE & 15u64) == 0u64,
        SIGINFO_SIZE + 40u64 + 8u64 <= SIGINFO_SIZE + UC_MCONTEXT,
        SIGINFO_SIZE + UC_MCONTEXT + 272u64 + 8u64 <= SIGINFO_SIZE + UC_MCONTEXT + SC_RESERVED,
        SIGINFO_SIZE + UC_MCONTEXT + SC_RESERVED + 16u64 + 16u64 * 32u64 == SIGINFO_SIZE + UC_MCONTEXT + SC_RESERVED + (FPSIMD_SIZE as u64),
        SIGINFO_SIZE + UC_MCONTEXT + SC_RESERVED + (FPSIMD_SIZE as u64) + (ESR_SIZE as u64) + 8u64 <= FRAME_SIZE,
{
    assert((4688u64 & 15u64) == 0u64) by (bit_vector);
}

pub const fn valid_sig(sig: u32) -> (ok: bool)
    ensures
        ok == spec_valid_sig(sig),
        ok == uapi::spec_valid_sig(sig),
{
    sig >= 1 && sig <= 64
}

pub const fn bit(sig: u32) -> (b: u64)
    ensures
        b == spec_sig_bit(sig),
        spec_valid_sig(sig) ==> (b == uapi::spec_sig_bit(sig) && b != 0u64),
        !spec_valid_sig(sig) ==> b == 0u64,
        sig == SIGKILL ==> (b & UNBLOCKABLE) == b,
        sig == SIGSTOP ==> (b & UNBLOCKABLE) == b,
{
    if sig >= 1 && sig <= 64 {
        let b = 1u64 << (sig - 1);
        proof {
            assert((1u64 << ((sig - 1u32) as u64)) != 0u64) by (bit_vector)
                requires 1u32 <= sig && sig <= 64u32;
            lemma_unblockable_invariants();
            if sig == SIGKILL {
                assert((b & UNBLOCKABLE) == b) by (bit_vector)
                    requires b == (1u64 << 8u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
            }
            if sig == SIGSTOP {
                assert((b & UNBLOCKABLE) == b) by (bit_vector)
                    requires b == (1u64 << 18u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
            }
        }
        b
    } else {
        0
    }
}

pub const fn can_catch_or_ignore(sig: u32) -> (ok: bool)
    ensures
        ok == (spec_valid_sig(sig) && !spec_is_unblockable(sig)),
        sig == SIGKILL ==> !ok,
        sig == SIGSTOP ==> !ok,
{
    sig >= 1 && sig <= 64 && sig != SIGKILL && sig != SIGSTOP
}

pub const fn is_sync_fault_sig(sig: u32) -> (ok: bool)
    ensures
        ok == (sig == SIGSEGV || sig == SIGBUS || sig == SIGILL || sig == SIGFPE || sig == SIGTRAP || sig == SIGSYS),
{
    sig == SIGSEGV || sig == SIGBUS || sig == SIGILL || sig == SIGFPE || sig == SIGTRAP || sig == SIGSYS
}

const fn fault_si_code(sig: u32) -> (code: i32)
    ensures
        sig == SIGBUS ==> code == BUS_ADRERR,
        (sig == SIGSEGV || sig == SIGILL || sig == SIGTRAP || sig == SIGFPE) ==> code == 1i32,
        !(sig == SIGSEGV || sig == SIGBUS || sig == SIGILL || sig == SIGTRAP || sig == SIGFPE) ==> code == SI_KERNEL,
{
    if sig == SIGBUS {
        BUS_ADRERR
    } else if sig == SIGSEGV || sig == SIGILL || sig == SIGTRAP || sig == SIGFPE {
        1
    } else {
        SI_KERNEL
    }
}

pub enum Default { Term, Core, Ignore, Stop, Cont }

pub const fn default_action(sig: u32) -> Default {
    if sig == SIGCHLD || sig == SIGURG || sig == SIGWINCH {
        Default::Ignore
    } else if sig == SIGCONT {
        Default::Cont
    } else if sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU {
        Default::Stop
    } else if sig == SIGQUIT || sig == SIGILL || sig == SIGTRAP || sig == SIGABRT
        || sig == SIGBUS || sig == SIGFPE || sig == SIGSEGV
        || sig == SIGXCPU || sig == SIGXFSZ || sig == SIGSYS {
        Default::Core
    } else {
        Default::Term
    }
}

pub const fn is_default_ignore(sig: u32) -> bool {
    sig == SIGCHLD || sig == SIGURG || sig == SIGWINCH
}

pub const fn is_default_core(sig: u32) -> bool {
    sig == SIGQUIT || sig == SIGILL || sig == SIGTRAP || sig == SIGABRT
        || sig == SIGBUS || sig == SIGFPE || sig == SIGSEGV
        || sig == SIGXCPU || sig == SIGXFSZ || sig == SIGSYS
}

pub const fn sanitize_sigmask(mask: u64) -> (out: u64)
    ensures
        out == spec_sanitize_mask(mask),
        (out & spec_sig_bit(SIGKILL)) == 0u64,
        (out & spec_sig_bit(SIGSTOP)) == 0u64,
        !uapi::spec_sig_contains(out, SIGKILL),
        !uapi::spec_sig_contains(out, SIGSTOP),
{
    let out = mask & !UNBLOCKABLE;
    proof {
        lemma_unblockable_invariants();
        assert((out & spec_sig_bit(SIGKILL)) == 0u64) by (bit_vector)
            requires out == (mask & !UNBLOCKABLE), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
        assert((out & spec_sig_bit(SIGSTOP)) == 0u64) by (bit_vector)
            requires out == (mask & !UNBLOCKABLE), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
    }
    out
}

pub const fn apply_sigmask(how: i32, cur: u64, set: u64) -> (res: Result<u64, i32>)
    ensures
        how == SIG_BLOCK ==> res == Ok::<u64, i32>(spec_sanitize_mask(cur | set)),
        how == SIG_UNBLOCK ==> res == Ok::<u64, i32>(spec_sanitize_mask(cur & !set)),
        how == SIG_SETMASK ==> res == Ok::<u64, i32>(spec_sanitize_mask(set)),
        (how != SIG_BLOCK && how != SIG_UNBLOCK && how != SIG_SETMASK) ==> res == Err::<u64, i32>(-22i32),
        res.is_ok() ==> (
            !uapi::spec_sig_contains(res.unwrap(), SIGKILL)
            && !uapi::spec_sig_contains(res.unwrap(), SIGSTOP)
        ),
{
    if how == SIG_BLOCK {
        Ok(sanitize_sigmask(cur | set))
    } else if how == SIG_UNBLOCK {
        Ok(sanitize_sigmask(cur & !set))
    } else if how == SIG_SETMASK {
        Ok(sanitize_sigmask(set))
    } else {
        Err(-22)
    }
}

pub const fn sigset_from_u64(mask: u64) -> (s: uapi::SigsetT)
    ensures
        s.sig[0] == mask,
{
    uapi::SigsetT { sig: [mask] }
}

pub const fn sigset_sanitize(s: uapi::SigsetT) -> (out: uapi::SigsetT)
    ensures
        out.sig[0] == spec_sanitize_mask(s.sig[0]),
        !uapi::spec_sig_contains(out.sig[0], SIGKILL),
        !uapi::spec_sig_contains(out.sig[0], SIGSTOP),
{
    uapi::SigsetT { sig: [sanitize_sigmask(s.sig[0])] }
}

pub proof fn lemma_unblockable_never_masked_across_ops(
    cur: u64,
    set: u64,
    sa_mask: uapi::SigsetT,
    sa_flags: u64,
    sig: u32,
    pending: u64,
)
    ensures
        !uapi::spec_sig_contains(spec_sanitize_mask(cur | set), SIGKILL),
        !uapi::spec_sig_contains(spec_sanitize_mask(cur | set), SIGSTOP),
        !uapi::spec_sig_contains(spec_sanitize_mask(cur & !set), SIGKILL),
        !uapi::spec_sig_contains(spec_sanitize_mask(cur & !set), SIGSTOP),
        !uapi::spec_sig_contains(spec_sanitize_mask(set), SIGKILL),
        !uapi::spec_sig_contains(spec_sanitize_mask(set), SIGSTOP),
        !uapi::spec_sig_contains(
            spec_sanitize_mask(cur | sa_mask.sig[0] | (if (sa_flags & SA_NODEFER) == 0u64 { spec_sig_bit(sig) } else { 0u64 })),
            SIGKILL,
        ),
        !uapi::spec_sig_contains(
            spec_sanitize_mask(cur | sa_mask.sig[0] | (if (sa_flags & SA_NODEFER) == 0u64 { spec_sig_bit(sig) } else { 0u64 })),
            SIGSTOP,
        ),
        (pending & spec_sig_bit(SIGKILL)) != 0u64 ==> (spec_deliverable_mask(pending, spec_sanitize_mask(cur)) & spec_sig_bit(SIGKILL)) != 0u64,
        (pending & spec_sig_bit(SIGSTOP)) != 0u64 ==> (spec_deliverable_mask(pending, spec_sanitize_mask(cur)) & spec_sig_bit(SIGSTOP)) != 0u64,
{
    lemma_unblockable_invariants();
    let k = spec_sig_bit(SIGKILL);
    let s = spec_sig_bit(SIGSTOP);
    let h = cur | sa_mask.sig[0] | (if (sa_flags & SA_NODEFER) == 0u64 { spec_sig_bit(sig) } else { 0u64 });
    assert((spec_sanitize_mask(cur | set) & k) == 0u64 && (spec_sanitize_mask(cur | set) & s) == 0u64) by (bit_vector)
        requires k == (1u64 << 8u64), s == (1u64 << 18u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
    assert((spec_sanitize_mask(cur & !set) & k) == 0u64 && (spec_sanitize_mask(cur & !set) & s) == 0u64) by (bit_vector)
        requires k == (1u64 << 8u64), s == (1u64 << 18u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
    assert((spec_sanitize_mask(set) & k) == 0u64 && (spec_sanitize_mask(set) & s) == 0u64) by (bit_vector)
        requires k == (1u64 << 8u64), s == (1u64 << 18u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
    assert((spec_sanitize_mask(h) & k) == 0u64 && (spec_sanitize_mask(h) & s) == 0u64) by (bit_vector)
        requires k == (1u64 << 8u64), s == (1u64 << 18u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
    assert((pending & k) != 0u64 ==> (spec_deliverable_mask(pending, spec_sanitize_mask(cur)) & k) != 0u64) by (bit_vector)
        requires k == (1u64 << 8u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
    assert((pending & s) != 0u64 ==> (spec_deliverable_mask(pending, spec_sanitize_mask(cur)) & s) != 0u64) by (bit_vector)
        requires s == (1u64 << 18u64), UNBLOCKABLE == ((1u64 << 8u64) | (1u64 << 18u64));
}

pub const fn sigprocmask_sigset(how: i32, cur: uapi::SigsetT, set: uapi::SigsetT) -> (res: Result<uapi::SigsetT, i32>)
    ensures
        how == SIG_BLOCK ==> res == Ok::<uapi::SigsetT, i32>(uapi::SigsetT { sig: [spec_sanitize_mask(cur.sig[0] | set.sig[0])] }),
        how == SIG_UNBLOCK ==> res == Ok::<uapi::SigsetT, i32>(uapi::SigsetT { sig: [spec_sanitize_mask(cur.sig[0] & !set.sig[0])] }),
        how == SIG_SETMASK ==> res == Ok::<uapi::SigsetT, i32>(uapi::SigsetT { sig: [spec_sanitize_mask(set.sig[0])] }),
        res.is_ok() ==> (
            !uapi::spec_sig_contains(res.unwrap().sig[0], SIGKILL)
            && !uapi::spec_sig_contains(res.unwrap().sig[0], SIGSTOP)
        ),
        res.is_err() <==> (how != SIG_BLOCK && how != SIG_UNBLOCK && how != SIG_SETMASK),
{
    match apply_sigmask(how, cur.sig[0], set.sig[0]) {
        Ok(m) => Ok(uapi::SigsetT { sig: [m] }),
        Err(e) => Err(e),
    }
}

pub const fn next_in_set(set: u64) -> (res: Option<u32>)
    ensures
        res.is_none() <==> set == 0u64,
        res.is_some() ==> (
            spec_valid_sig(res.unwrap())
            && (set & spec_sig_bit(res.unwrap())) != 0u64
            && (forall|k: u32| 1u32 <= k && k < res.unwrap() ==> (set & #[trigger] spec_sig_bit(k)) == 0u64)
        ),
{
    let mut i: u32 = 0;
    proof {
        assert((set & 0u64) == 0u64) by (bit_vector);
    }
    while i < 64
        invariant
            i <= 64u32,
            (set & spec_low_mask(i)) == 0u64,
            forall|k: u32| 1u32 <= k && k <= i ==> (set & #[trigger] spec_sig_bit(k)) == 0u64,
        decreases 64u32 - i,
    {
        let m = 1u64 << i;
        if (set & m) != 0 {
            let sig = i + 1;
            proof {
                assert(spec_valid_sig(sig));
                assert(spec_sig_bit(sig) == m);
                assert(set != 0u64) by (bit_vector)
                    requires (set & m) != 0u64;
            }
            return Some(sig);
        }
        proof {
            if i < 63u32 {
                assert((set & (((1u64 << ((i + 1u32) as u64)) - 1u64) as u64)) == 0u64) by (bit_vector)
                    requires
                        i < 63u32,
                        (set & (1u64 << (i as u64))) == 0u64,
                        i == 0u32 || (set & (((1u64 << (i as u64)) - 1u64) as u64)) == 0u64;
            } else {
                assert((set & u64::MAX) == 0u64) by (bit_vector)
                    requires
                        i == 63u32,
                        (set & (1u64 << 63u64)) == 0u64,
                        (set & (((1u64 << 63u64) - 1u64) as u64)) == 0u64;
            }
            assert forall|k: u32| 1u32 <= k && k <= i + 1u32 implies (set & #[trigger] spec_sig_bit(k)) == 0u64 by {
                if k == i + 1u32 {
                    assert(spec_sig_bit(k) == m);
                }
            };
        }
        i += 1;
    }
    proof {
        assert(set == 0u64) by (bit_vector)
            requires (set & u64::MAX) == 0u64;
    }
    None
}

pub const fn next_deliverable(pending: u64, blocked: u64) -> (res: Option<u32>)
    ensures
        res.is_none() <==> spec_deliverable_mask(pending, blocked) == 0u64,
        res.is_some() ==> (
            spec_valid_sig(res.unwrap())
            && (pending & spec_sig_bit(res.unwrap())) != 0u64
            && (spec_sanitize_mask(blocked) & spec_sig_bit(res.unwrap())) == 0u64
            && (forall|k: u32| 1u32 <= k && k < res.unwrap() ==> (spec_deliverable_mask(pending, blocked) & #[trigger] spec_sig_bit(k)) == 0u64)
        ),
        (pending & spec_sig_bit(SIGKILL)) != 0u64 ==> (res.is_some() && res.unwrap() <= SIGKILL),
        (pending & spec_sig_bit(SIGSTOP)) != 0u64 ==> (res.is_some() && res.unwrap() <= SIGSTOP),
{
    let eff_blocked = sanitize_sigmask(blocked);
    let deliv = pending & !eff_blocked;
    let res = next_in_set(deliv);
    proof {
        lemma_unblockable_invariants();
        if let Some(s) = res {
            let b = spec_sig_bit(s);
            assert((pending & b) != 0u64 && (eff_blocked & b) == 0u64) by (bit_vector)
                requires
                    1u32 <= s && s <= 64u32,
                    b == (1u64 << ((s - 1u32) as u64)),
                    deliv == (pending & !eff_blocked),
                    (deliv & b) != 0u64;
        }
        if (pending & spec_sig_bit(SIGKILL)) != 0u64 {
            let bk = spec_sig_bit(SIGKILL);
            assert((deliv & bk) != 0u64 && deliv != 0u64) by (bit_vector)
                requires
                    deliv == (pending & !eff_blocked),
                    (eff_blocked & bk) == 0u64,
                    (pending & bk) != 0u64;
            assert(res.is_some());
            if res.unwrap() > SIGKILL {
                assert(1u32 <= SIGKILL && SIGKILL < res.unwrap());
                assert((deliv & spec_sig_bit(SIGKILL)) == 0u64);
            }
        }
        if (pending & spec_sig_bit(SIGSTOP)) != 0u64 {
            let bs = spec_sig_bit(SIGSTOP);
            assert((deliv & bs) != 0u64 && deliv != 0u64) by (bit_vector)
                requires
                    deliv == (pending & !eff_blocked),
                    (eff_blocked & bs) == 0u64,
                    (pending & bs) != 0u64;
            assert(res.is_some());
            if res.unwrap() > SIGSTOP {
                assert(1u32 <= SIGSTOP && SIGSTOP < res.unwrap());
                assert((deliv & spec_sig_bit(SIGSTOP)) == 0u64);
            }
        }
    }
    res
}

pub const fn next_deliverable_pair(own: u64, shared: u64, blocked: u64) -> (res: Option<(u32, bool)>)
    ensures
        res.is_some() ==> (
            spec_valid_sig(res.unwrap().0)
            && (res.unwrap().1 ==> (own & spec_sig_bit(res.unwrap().0)) != 0u64)
            && (!res.unwrap().1 ==> (spec_deliverable_mask(own, blocked) == 0u64 && (shared & spec_sig_bit(res.unwrap().0)) != 0u64))
            && (spec_sanitize_mask(blocked) & spec_sig_bit(res.unwrap().0)) == 0u64
        ),
        res.is_none() <==> (spec_deliverable_mask(own, blocked) == 0u64 && spec_deliverable_mask(shared, blocked) == 0u64),
        ((own | shared) & spec_sig_bit(SIGKILL)) != 0u64 ==> res.is_some(),
        ((own | shared) & spec_sig_bit(SIGSTOP)) != 0u64 ==> res.is_some(),
{
    proof {
        assert(((own | shared) & spec_sig_bit(SIGKILL)) != 0u64 ==> (
            (own & spec_sig_bit(SIGKILL)) != 0u64 || (shared & spec_sig_bit(SIGKILL)) != 0u64
        )) by (bit_vector);
        assert(((own | shared) & spec_sig_bit(SIGSTOP)) != 0u64 ==> (
            (own & spec_sig_bit(SIGSTOP)) != 0u64 || (shared & spec_sig_bit(SIGSTOP)) != 0u64
        )) by (bit_vector);
    }
    if let Some(s) = next_deliverable(own, blocked) {
        Some((s, true))
    } else if let Some(s) = next_deliverable(shared, blocked) {
        Some((s, false))
    } else {
        None
    }
}

pub const fn is_on_altstack(sp: u64, ss_sp: u64, ss_size: u64) -> (on: bool)
    ensures
        on <==> ((ss_sp as int) + (ss_size as int) <= (u64::MAX as int)
            && sp > ss_sp
            && (sp as int) <= (ss_sp as int) + (ss_size as int)),
{
    match ss_sp.checked_add(ss_size) {
        Some(end) => sp > ss_sp && sp <= end,
        None => false,
    }
}

pub const fn validate_sigaltstack(
    ss_sp: u64,
    ss_size: u64,
    ss_flags: i32,
    cur_on_alt: bool,
) -> (res: Result<(u64, u64, i32), i32>)
    ensures
        cur_on_alt ==> res == Err::<(u64, u64, i32), i32>(-1i32),
        !cur_on_alt && (ss_flags & !SS_AUTODISARM) != 0i32 && (ss_flags & !SS_AUTODISARM) != SS_ONSTACK
            && (ss_flags & !SS_AUTODISARM) != SS_DISABLE ==> res == Err::<(u64, u64, i32), i32>(-22i32),
        res.is_err() ==> (res.unwrap_err() == -1i32 || res.unwrap_err() == -22i32
            || res.unwrap_err() == -12i32 || res.unwrap_err() == -14i32),
        res.is_ok() ==> (res.unwrap().2 == 0i32 || res.unwrap().2 == SS_DISABLE),
        res.is_ok() && res.unwrap().2 == SS_DISABLE ==> (res.unwrap().0 == 0u64 && res.unwrap().1 == 0u64),
        res.is_ok() && res.unwrap().2 == 0i32 ==> (
            res.unwrap().1 >= MINSIGSTKSZ
            && (res.unwrap().0 as int) + (res.unwrap().1 as int) <= (u64::MAX as int)
        ),
{
    if cur_on_alt {
        return Err(-1);
    }
    // do_sigaltstack(): the mode, less SS_FLAG_BITS, is 0, SS_ONSTACK or SS_DISABLE.
    let mode = ss_flags & !SS_AUTODISARM;
    if mode != 0 && mode != SS_ONSTACK && mode != SS_DISABLE {
        return Err(-22);
    }
    if mode == SS_DISABLE {
        return Ok((0, 0, SS_DISABLE));
    }
    if ss_size < MINSIGSTKSZ {
        return Err(-12);
    }
    if ss_sp.checked_add(ss_size).is_none() {
        return Err(-14);
    }
    Ok((ss_sp, ss_size, 0))
}

pub const fn compute_rt_sigframe_layout(
    user_sp: u64,
    sa_flags: u64,
    ss_sp: u64,
    ss_size: u64,
    ss_flags: i32,
) -> (res: Option<(u64, u64, bool)>)
    ensures
        res.is_some() ==> ({
            let (frame_sp, record_sp, on_alt) = res.unwrap();
            (frame_sp & 15u64) == 0u64
                && (record_sp & 15u64) == 0u64
                && (frame_sp as int) + (FRAME_SIZE as int) <= (record_sp as int)
                && on_alt == ((ss_sp as int) + (ss_size as int) <= (u64::MAX as int)
                    && user_sp > ss_sp
                    && (user_sp as int) <= (ss_sp as int) + (ss_size as int))
        }),
{
    let on_alt = is_on_altstack(user_sp, ss_sp, ss_size);
    let chosen_sp = if (sa_flags & SA_ONSTACK) != 0 && (ss_flags & SS_DISABLE) == 0 && !on_alt && ss_size != 0 {
        match validate_sigaltstack(ss_sp, ss_size, ss_flags, on_alt) {
            Ok((vsp, vsize, vflags)) => {
                if vflags == 0 {
                    vsp + vsize
                } else {
                    user_sp
                }
            }
            Err(e) => {
                if e == -14 {
                    return None;
                }
                user_sp
            }
        }
    } else {
        user_sp
    };
    let rec_raw = match chosen_sp.checked_sub(16) {
        Some(v) => v,
        None => return None,
    };
    let record_sp = rec_raw & !15u64;
    let frame_raw = match record_sp.checked_sub(FRAME_SIZE) {
        Some(v) => v,
        None => return None,
    };
    let frame_sp = frame_raw & !15u64;
    proof {
        assert((record_sp & 15u64) == 0u64 && record_sp <= rec_raw) by (bit_vector)
            requires record_sp == (rec_raw & !15u64);
        assert((frame_sp & 15u64) == 0u64 && frame_sp <= frame_raw) by (bit_vector)
            requires frame_sp == (frame_raw & !15u64);
    }
    Some((frame_sp, record_sp, on_alt))
}

pub const fn validate_set_action(sig: u32, has_new: bool) -> (res: Result<(), i32>)
    ensures
        !spec_valid_sig(sig) ==> res == Err::<(), i32>(22i32),
        (has_new && (!spec_valid_sig(sig) || spec_is_unblockable(sig))) ==> res == Err::<(), i32>(22i32),
        res.is_ok() ==> spec_valid_sig(sig),
        (has_new && res.is_ok()) ==> (sig != SIGKILL && sig != SIGSTOP),
{
    if !valid_sig(sig) {
        Err(22)
    } else if has_new && !can_catch_or_ignore(sig) {
        Err(22)
    } else {
        Ok(())
    }
}

pub const fn timer_next_expiry_step(expiry: u64, interval: u64, now: u64) -> (out: (u64, u64))
    requires
        interval > 0u64,
        now >= expiry,
    ensures
        out.0 == ((now - expiry) as u64) / interval,
        out.1 >= expiry,
{
    let missed = (now - expiry) / interval;
    let steps = missed.saturating_add(1);
    let advance = steps.saturating_mul(interval);
    let next_expiry = expiry.saturating_add(advance);
    (missed, next_expiry)
}

const fn put_u32_le(a: &mut Info, o: usize, v: u32)
    requires o + 4 <= 128,
{
    a[o] = (v & 0xff) as u8;
    a[o + 1] = ((v >> 8) & 0xff) as u8;
    a[o + 2] = ((v >> 16) & 0xff) as u8;
    a[o + 3] = ((v >> 24) & 0xff) as u8;
}

const fn put_u64_le(a: &mut Info, o: usize, v: u64)
    requires o + 8 <= 128,
{
    put_u32_le(a, o, (v & 0xffff_ffffu64) as u32);
    put_u32_le(a, o + 4, ((v >> 32) & 0xffff_ffffu64) as u32);
}

pub const fn info(sig: u32, code: i32) -> (out: Info) {
    let mut i = [0u8; 128];
    put_u32_le(&mut i, 0, sig);
    put_u32_le(&mut i, 8, code as u32);
    i
}

pub const fn info_code(i: &Info) -> (code: i32) {
    ((i[8] as u32)
        | ((i[9] as u32) << 8)
        | ((i[10] as u32) << 16)
        | ((i[11] as u32) << 24)) as i32
}

pub const fn sigpoll_info(sig: u32, code: i32, band: i64, fd: i32) -> (out: Info) {
    let mut i = info(sig, code);
    put_u64_le(&mut i, 16, band as u64);
    put_u32_le(&mut i, 24, fd as u32);
    i
}

pub const fn chld_trapped_info(pid: u32, uid: u32, sig: u32, utime_ns: u64) -> (out: Info) {
    let mut i = info(SIGCHLD, 4); // CLD_TRAPPED
    put_u32_le(&mut i, 16, pid);
    put_u32_le(&mut i, 20, uid);
    put_u32_le(&mut i, 24, sig);
    put_u64_le(&mut i, 32, (utime_ns / 10_000_000) as i64 as u64);
    i
}

/// SIGCHLD for a child that exited or changed stop/continue state with `status`.
pub const fn chld_info(pid: u32, uid: u32, status: i32, utime_ns: u64) -> (out: Info) {
    let (code, st) = if status == 0xffff {
        (6, SIGCONT as i32) // CLD_CONTINUED
    } else if (status & 0xff) == 0x7f {
        (5, (status >> 8) & 0xff) // CLD_STOPPED
    } else if status & 0x7f == 0 {
        (1, (status >> 8) & 0xff) // CLD_EXITED
    } else if status & 0x80 != 0 {
        (3, status & 0x7f) // CLD_DUMPED
    } else {
        (2, status & 0x7f) // CLD_KILLED
    };
    let mut i = info(SIGCHLD, code);
    put_u32_le(&mut i, 16, pid);
    put_u32_le(&mut i, 20, uid);
    put_u32_le(&mut i, 24, st as u32);
    put_u64_le(&mut i, 32, (utime_ns / 10_000_000) as i64 as u64);
    i
}

pub fn restart(regs: &mut PtRegs) {
    regs.user_regs.regs[0] = regs.orig_x0;
    regs.user_regs.pc = regs.user_regs.pc.wrapping_sub(4);
}

pub const fn is_restart_errno(ret: i64) -> (yes: bool) {
    ret == -(ERESTARTSYS as i64)
        || ret == -(ERESTARTNOINTR as i64)
        || ret == -(ERESTARTNOHAND as i64)
        || ret == -(ERESTART_RESTARTBLOCK as i64)
}

/// Whether a clock's time is wall-clock time, counted from the Unix epoch:
/// CLOCK_REALTIME (0), CLOCK_REALTIME_ALARM (8) and CLOCK_TAI (11). TAI is
/// REALTIME plus the kernel's TAI offset, which is 0 here (adjtimex reports
/// `tai` 0). An absolute deadline on such a clock has to be converted to the
/// monotonic clock that kernel deadlines are kept in.
pub const fn clock_is_wall_time(clk: u32) -> (res: bool)
    ensures
        res <==> (clk == 0u32 || clk == 8u32 || clk == 11u32),
{
    clk == 0 || clk == 8 || clk == 11
}

/// Decode static (`2`, `3`) or dynamic (`clk < 0`) POSIX CPU clock IDs into
/// `Some((per_thread, dynamic_pid, pid))`.
pub const fn decode_cpu_clock_id(clk: i32) -> (out: Option<(bool, bool, u32)>) {
    if clk == 2 {
        Some((false, false, 0))
    } else if clk == 3 {
        Some((true, false, 0))
    } else if clk < 0 && clk != i32::MIN {
        let u = (!clk) as u32;
        let per_thread = (clk & 4) != 0;
        let pid = u >> 3;
        Some((per_thread, true, pid))
    } else {
        None
    }
}

#[allow(dead_code)]
fn vec_push_u32_le(buf: &mut Vec<u8>, v: u32)
    requires old(buf).len() + 4 <= usize::MAX,
    ensures final(buf).len() == old(buf).len() + 4,
{
    buf.push((v & 0xff) as u8);
    buf.push(((v >> 8) & 0xff) as u8);
    buf.push(((v >> 16) & 0xff) as u8);
    buf.push(((v >> 24) & 0xff) as u8);
}

#[allow(dead_code)]
fn vec_push_u64_le(buf: &mut Vec<u8>, v: u64)
    requires old(buf).len() + 8 <= usize::MAX,
    ensures final(buf).len() == old(buf).len() + 8,
{
    vec_push_u32_le(buf, (v & 0xffff_ffffu64) as u32);
    vec_push_u32_le(buf, ((v >> 32) & 0xffff_ffffu64) as u32);
}

#[allow(dead_code)]
fn vec_push_u128_le(buf: &mut Vec<u8>, v: u128)
    requires old(buf).len() + 16 <= usize::MAX,
    ensures final(buf).len() == old(buf).len() + 16,
{
    let mut k: usize = 0;
    while k < 16
        invariant
            0 <= k <= 16,
            buf.len() == old(buf).len() + k,
            old(buf).len() + 16 <= usize::MAX,
        decreases 16 - k,
    {
        #[verifier::truncate]
        let b = (v >> ((k as u32) * 8u32)) as u8;
        buf.push(b);
        k += 1;
    }
}

#[allow(dead_code)]
fn vec_push_zeros(buf: &mut Vec<u8>, count: usize)
    requires old(buf).len() + count <= usize::MAX,
    ensures final(buf).len() == old(buf).len() + count,
{
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            buf.len() == old(buf).len() + i,
            old(buf).len() + count <= usize::MAX,
        decreases count - i,
    {
        buf.push(0);
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn slice_get_u32_le(buf: &[u8], off: usize) -> u32
    requires off + 4 <= buf@.len(),
{
    vfs::vops::u32_from_le([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn slice_get_u64_le(buf: &[u8], off: usize) -> u64
    requires off + 8 <= buf@.len(),
{
    vfs::vops::u64_from_le([
        buf[off], buf[off + 1], buf[off + 2], buf[off + 3],
        buf[off + 4], buf[off + 5], buf[off + 6], buf[off + 7],
    ])
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn slice_get_u128_le(buf: &[u8], off: usize) -> u128
    requires off <= usize::MAX - 16 && off + 16 <= buf@.len(),
{
    let lo = slice_get_u64_le(buf, off) as u128;
    let hi = slice_get_u64_le(buf, off + 8) as u128;
    lo | (hi << 64u32)
}

#[allow(dead_code)]
fn vec_get_u32_le(buf: &Vec<u8>, off: usize) -> u32
    requires off + 4 <= buf.len(),
{
    slice_get_u32_le(buf.as_slice(), off)
}

#[allow(dead_code)]
fn vec_get_u64_le(buf: &Vec<u8>, off: usize) -> u64
    requires off + 8 <= buf.len(),
{
    slice_get_u64_le(buf.as_slice(), off)
}

#[allow(dead_code)]
fn vec_get_u128_le(buf: &Vec<u8>, off: usize) -> u128
    requires off + 16 <= buf.len(),
{
    slice_get_u128_le(buf.as_slice(), off)
}

pub fn encode_frame_record(fp_reg: u64, pc: u64) -> (out: [u8; 16]) {
    let mut out = [0u8; 16];
    let mut k: usize = 0;
    while k < 8
        invariant
            0 <= k <= 8,
        decreases 8 - k,
    {
        #[verifier::truncate]
        let b0 = (fp_reg >> ((k as u64) * 8u64)) as u8;
        #[verifier::truncate]
        let b1 = (pc >> ((k as u64) * 8u64)) as u8;
        out[k] = b0;
        out[k + 8] = b1;
        k += 1;
    }
    out
}

pub const COMPACT_FRAME_SIZE: usize = 1152;

/// Naturally aligned ARM64 `rt_sigframe` prefix (siginfo + ucontext + sigcontext + fpsimd + optional esr + end terminator).
/// Exact little-endian ABI layout (1152 bytes) allowing native 8/16-byte loads/stores under `+strict-align`.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct RtSigframeCompact {
    pub siginfo: [u8; 128],     // 0..128
    pub uc_pad0: [u64; 2],      // 128..144
    pub ss_sp: u64,             // 144..152
    pub uc_flags: u32,          // 152..156
    pub uc_pad1: u32,           // 156..160
    pub ss_size: u64,           // 160..168
    pub oldmask: u64,           // 168..176
    pub uc_pad2: [u64; 16],     // 176..304
    pub fault_addr: u64,        // 304..312
    pub regs: [u64; 31],        // 312..560
    pub sp: u64,                // 560..568
    pub pc: u64,                // 568..576
    pub pstate: u64,            // 576..584
    pub sc_pad: u64,            // 584..592
    pub fp_magic: u32,          // 592..596
    pub fp_size: u32,           // 596..600
    pub fpsr: u32,              // 600..604
    pub fpcr: u32,              // 604..608
    pub vregs: [u128; 32],      // 608..1120
    pub esr_magic: u32,         // 1120..1124
    pub esr_size: u32,          // 1124..1128
    pub esr_val: u64,           // 1128..1136
    pub end_magic: u32,         // 1136..1140
    pub end_size: u32,          // 1140..1144
    pub tail_pad: u64,          // 1144..1152
}

pub fn pack_rt_sigframe_into(
    s: &mut [u8],
    sig: u32,
    si: &Info,
    ss_sp: u64,
    ss_size: u64,
    ss_flags: i32,
    on_alt: bool,
    oldmask: u64,
    fault_addr: u64,
    fault_esr: u64,
    regs: &uapi::UserPtRegs,
    fp: &[u128; 33],
)
    requires
        old(s)@.len() >= COMPACT_FRAME_SIZE,
    ensures
        final(s)@.len() == old(s)@.len(),
{
    let _slen = s.len();
    #[cfg(not(verus_keep_ghost))]
    {
        s[0..4].copy_from_slice(&sig.to_le_bytes());
        s[4..128].copy_from_slice(&si[4..128]);
        s[144..152].copy_from_slice(&ss_sp.to_le_bytes());
        let uc_flags: u32 = if on_alt { 1u32 } else { ss_flags as u32 };
        s[152..156].copy_from_slice(&uc_flags.to_le_bytes());
        s[160..168].copy_from_slice(&ss_size.to_le_bytes());
        s[168..176].copy_from_slice(&oldmask.to_le_bytes());
        s[304..312].copy_from_slice(&fault_addr.to_le_bytes());
        let mut r_idx: usize = 0;
        while r_idx < 31 {
            let off = 312 + r_idx * 8;
            s[off..off + 8].copy_from_slice(&regs.regs[r_idx].to_le_bytes());
            r_idx += 1;
        }
        s[560..568].copy_from_slice(&regs.sp.to_le_bytes());
        s[568..576].copy_from_slice(&regs.pc.to_le_bytes());
        s[576..584].copy_from_slice(&regs.pstate.to_le_bytes());
        s[592..596].copy_from_slice(&FPSIMD_MAGIC.to_le_bytes());
        s[596..600].copy_from_slice(&FPSIMD_SIZE.to_le_bytes());
        let fp_meta = fp[32];
        s[600..604].copy_from_slice(&(fp_meta as u32).to_le_bytes());
        s[604..608].copy_from_slice(&((fp_meta >> 64u32) as u32).to_le_bytes());
        let mut f_idx: usize = 0;
        while f_idx < 32 {
            let off = 608 + f_idx * 16;
            s[off..off + 16].copy_from_slice(&fp[f_idx].to_le_bytes());
            f_idx += 1;
        }
        if is_sync_fault_sig(sig) && (fault_esr != 0 || fault_addr != 0) {
            s[1120..1124].copy_from_slice(&ESR_MAGIC.to_le_bytes());
            s[1124..1128].copy_from_slice(&ESR_SIZE.to_le_bytes());
            s[1128..1136].copy_from_slice(&fault_esr.to_le_bytes());
        }
        return;
    }
    #[cfg(verus_keep_ghost)]
    {
    // siginfo (0..128)
    vfs::vops::slice_copy(&mut s[0..4], &vfs::vops::u32_to_le(sig));
    vfs::vops::slice_copy(&mut s[4..128], &si[4..128]);
    // struct ucontext (128..304): 16 zero, ss_sp (144..152), uc_flags (152..156), 4 zero, ss_size (160..168), oldmask (168..176), 128 zero
    vfs::vops::slice_copy(&mut s[144..152], &vfs::vops::u64_to_le(ss_sp));
    #[verifier::truncate]
    let uc_flags: u32 = if on_alt { 1u32 } else { ss_flags as u32 };
    vfs::vops::slice_copy(&mut s[152..156], &vfs::vops::u32_to_le(uc_flags));
    vfs::vops::slice_copy(&mut s[160..168], &vfs::vops::u64_to_le(ss_size));
    vfs::vops::slice_copy(&mut s[168..176], &vfs::vops::u64_to_le(oldmask));
    // struct sigcontext (304..592): fault_addr (304..312), regs[0..31] (312..560), sp/pc/pstate (560..584), 8 zero
    vfs::vops::slice_copy(&mut s[304..312], &vfs::vops::u64_to_le(fault_addr));
    let mut r_idx: usize = 0;
    while r_idx < 31
        invariant
            0 <= r_idx <= 31,
            s@.len() == _slen,
            _slen >= COMPACT_FRAME_SIZE,
        decreases 31 - r_idx,
    {
        let off = 312 + r_idx * 8;
        vfs::vops::slice_copy(&mut s[off..off + 8], &vfs::vops::u64_to_le(regs.regs[r_idx]));
        r_idx += 1;
    }
    vfs::vops::slice_copy(&mut s[560..568], &vfs::vops::u64_to_le(regs.sp));
    vfs::vops::slice_copy(&mut s[568..576], &vfs::vops::u64_to_le(regs.pc));
    vfs::vops::slice_copy(&mut s[576..584], &vfs::vops::u64_to_le(regs.pstate));
    // fpsimd_context (592..1120): magic, size, fpsr, fpcr, v[0..32]
    vfs::vops::slice_copy(&mut s[592..596], &vfs::vops::u32_to_le(FPSIMD_MAGIC));
    vfs::vops::slice_copy(&mut s[596..600], &vfs::vops::u32_to_le(FPSIMD_SIZE));
    let fp_meta = fp[32];
    #[verifier::truncate]
    let fpsr = fp_meta as u32;
    #[verifier::truncate]
    let fpcr = (fp_meta >> 64u32) as u32;
    vfs::vops::slice_copy(&mut s[600..604], &vfs::vops::u32_to_le(fpsr));
    vfs::vops::slice_copy(&mut s[604..608], &vfs::vops::u32_to_le(fpcr));
    let mut f_idx: usize = 0;
    while f_idx < 32
        invariant
            0 <= f_idx <= 32,
            s@.len() == _slen,
            _slen >= COMPACT_FRAME_SIZE,
        decreases 32 - f_idx,
    {
        let off = 608 + f_idx * 16;
        let v = fp[f_idx];
        #[verifier::truncate]
        let lo = v as u64;
        #[verifier::truncate]
        let hi = (v >> 64u32) as u64;
        vfs::vops::slice_copy(&mut s[off..off + 8], &vfs::vops::u64_to_le(lo));
        vfs::vops::slice_copy(&mut s[off + 8..off + 16], &vfs::vops::u64_to_le(hi));
        f_idx += 1;
    }
    if is_sync_fault_sig(sig) && (fault_esr != 0 || fault_addr != 0) {
        vfs::vops::slice_copy(&mut s[1120..1124], &vfs::vops::u32_to_le(ESR_MAGIC));
        vfs::vops::slice_copy(&mut s[1124..1128], &vfs::vops::u32_to_le(ESR_SIZE));
        vfs::vops::slice_copy(&mut s[1128..1136], &vfs::vops::u64_to_le(fault_esr));
    }
    }
}

pub fn pack_rt_sigframe(
    sig: u32,
    si: &Info,
    ss_sp: u64,
    ss_size: u64,
    ss_flags: i32,
    on_alt: bool,
    oldmask: u64,
    fault_addr: u64,
    fault_esr: u64,
    regs: &uapi::UserPtRegs,
    fp: &[u128; 33],
) -> (frame: Vec<u8>)
    ensures
        frame.len() == FRAME_SIZE as usize,
{
    let mut f: Vec<u8> = vfs::vops::vec_zeroed(FRAME_SIZE as usize);
    pack_rt_sigframe_into(
        f.as_mut_slice(),
        sig,
        si,
        ss_sp,
        ss_size,
        ss_flags,
        on_alt,
        oldmask,
        fault_addr,
        fault_esr,
        regs,
        fp,
    );
    f
}

pub fn setup_sigframe_regs(
    regs: &mut PtRegs,
    sig: u32,
    frame_sp: u64,
    record_sp: u64,
    act: &uapi::Sigaction,
    vdso_base: u64,
    sigtramp: u64,
)
    ensures
        final(regs).user_regs.regs[0] == sig as u64,
        final(regs).user_regs.regs[1] == frame_sp,
        final(regs).user_regs.regs[2] == frame_sp.wrapping_add(SIGINFO_SIZE),
        final(regs).user_regs.regs[29] == record_sp,
        final(regs).user_regs.sp == frame_sp,
        final(regs).user_regs.pc == act.sa_handler as u64,
{
    regs.user_regs.regs[0] = sig as u64;
    regs.user_regs.regs[1] = frame_sp;
    regs.user_regs.regs[2] = frame_sp.wrapping_add(SIGINFO_SIZE);
    regs.user_regs.regs[29] = record_sp;
    regs.user_regs.regs[30] = if (act.sa_flags & SA_RESTORER) != 0 {
        act.sa_restorer as u64
    } else if vdso_base != 0 {
        vdso_base.wrapping_add(sigtramp)
    } else {
        0
    };
    regs.user_regs.sp = frame_sp;
    regs.user_regs.pc = act.sa_handler as u64;
}

pub const fn sigreturn_sp_aligned(sp: u64) -> (ok: bool)
    ensures ok <==> (sp & 15u64) == 0u64,
{
    (sp & 15) == 0
}

pub const fn rt_sigreturn_restore_mask(raw_mask: u64) -> (out: u64)
    ensures
        out == spec_sanitize_mask(raw_mask),
        !uapi::spec_sig_contains(out, SIGKILL),
        !uapi::spec_sig_contains(out, SIGSTOP),
{
    let set = sigset_from_u64(raw_mask);
    match sigprocmask_sigset(SIG_SETMASK, sigset_from_u64(0), set) {
        Ok(san) => san.sig[0],
        Err(_) => sanitize_sigmask(raw_mask),
    }
}

pub fn unpack_rt_sigframe_slice(buf: &[u8], regs: &mut PtRegs) -> (out: (u64, Option<[u128; 33]>, bool))
    requires
        buf@.len() >= COMPACT_FRAME_SIZE,
    ensures
        !uapi::spec_sig_contains(out.0, SIGKILL),
        !uapi::spec_sig_contains(out.0, SIGSTOP),
        (final(regs).user_regs.pstate & !0xf000_1000u64) == 0u64,
{
    let uc = SIGINFO_SIZE as usize;
    let mc = uc + (UC_MCONTEXT as usize);
    #[cfg(not(verus_keep_ghost))]
    {
        let raw_mask = u64::from_le_bytes(buf[uc + 40..uc + 48].try_into().unwrap());
        let restored_mask = rt_sigreturn_restore_mask(raw_mask);
        let mut i: usize = 0;
        while i < 31 {
            let o = mc + 8 + 8 * i;
            regs.user_regs.regs[i] = u64::from_le_bytes(buf[o..o + 8].try_into().unwrap());
            i += 1;
        }
        regs.user_regs.sp = u64::from_le_bytes(buf[mc + 256..mc + 264].try_into().unwrap());
        regs.user_regs.pc = u64::from_le_bytes(buf[mc + 264..mc + 272].try_into().unwrap());
        let raw_pstate = u64::from_le_bytes(buf[mc + 272..mc + 280].try_into().unwrap());
        regs.user_regs.pstate = raw_pstate & 0xf000_1000u64;
        let mut fp_out: Option<[u128; 33]> = None;
        let mut need_full = false;
        let mut off: usize = mc + (SC_RESERVED as usize);
        let frame_len: usize = buf.len();
        while frame_len - off >= 8 {
            let magic = u32::from_le_bytes(buf[off..off + 4].try_into().unwrap());
            let size = u32::from_le_bytes(buf[off + 4..off + 8].try_into().unwrap()) as usize;
            if magic == 0 || size < 8 {
                break;
            }
            if size > frame_len - off {
                if frame_len < FRAME_SIZE as usize {
                    need_full = true;
                }
                break;
            }
            if magic == FPSIMD_MAGIC && size >= FPSIMD_SIZE as usize {
                let mut fp = [0u128; 33];
                let fpsr = u32::from_le_bytes(buf[off + 8..off + 12].try_into().unwrap()) as u128;
                let fpcr = u32::from_le_bytes(buf[off + 12..off + 16].try_into().unwrap()) as u128;
                let mut fi: usize = 0;
                while fi < 32 {
                    let fo = off + 16 + 16 * fi;
                    fp[fi] = u128::from_le_bytes(buf[fo..fo + 16].try_into().unwrap());
                    fi += 1;
                }
                fp[32] = fpsr | (fpcr << 64u32);
                fp_out = Some(fp);
            }
            off += size;
        }
        if frame_len - off < 8 && frame_len < FRAME_SIZE as usize && fp_out.is_none() {
            need_full = true;
        }
        return (restored_mask, fp_out, need_full);
    }
    #[cfg(verus_keep_ghost)]
    {
    let raw_mask = slice_get_u64_le(buf, uc + 40);
    let restored_mask = rt_sigreturn_restore_mask(raw_mask);
    let mut i: usize = 0;
    while i < 31
        invariant
            0 <= i <= 31,
            mc == 304,
            buf@.len() >= COMPACT_FRAME_SIZE,
        decreases 31 - i,
    {
        regs.user_regs.regs[i] = slice_get_u64_le(buf, mc + 8 + 8 * i);
        i += 1;
    }
    regs.user_regs.sp = slice_get_u64_le(buf, mc + 256);
    regs.user_regs.pc = slice_get_u64_le(buf, mc + 264);
    let raw_pstate = slice_get_u64_le(buf, mc + 272);
    let clean_pstate = raw_pstate & 0xf000_1000u64;
    regs.user_regs.pstate = clean_pstate;
    proof {
        assert((clean_pstate & !0xf000_1000u64) == 0u64) by (bit_vector)
            requires clean_pstate == (raw_pstate & 0xf000_1000u64);
    }
    let mut fp_out: Option<[u128; 33]> = None;
    let mut need_full = false;
    let mut off: usize = mc + (SC_RESERVED as usize);
    let frame_len: usize = buf.len();
    while frame_len - off >= 8
        invariant
            off <= frame_len,
            frame_len == buf@.len(),
        decreases frame_len - off,
    {
        let magic = slice_get_u32_le(buf, off);
        let size = slice_get_u32_le(buf, off + 4) as usize;
        if magic == 0 || size < 8 {
            break;
        }
        if size > frame_len - off {
            if frame_len < FRAME_SIZE as usize {
                need_full = true;
            }
            break;
        }
        if magic == FPSIMD_MAGIC && size >= FPSIMD_SIZE as usize {
            let mut fp = [0u128; 33];
            let fpsr = slice_get_u32_le(buf, off + 8) as u128;
            let fpcr = slice_get_u32_le(buf, off + 12) as u128;
            let mut fi: usize = 0;
            while fi < 32
                invariant
                    0 <= fi <= 32,
                    off <= frame_len,
                    frame_len - off >= 528,
                    frame_len == buf@.len(),
                decreases 32 - fi,
            {
                proof {
                    assert(16 * (fi as int) + 32 <= 528);
                }
                fp[fi] = slice_get_u128_le(buf, off + 16 + 16 * fi);
                fi += 1;
            }
            fp[32] = fpsr | (fpcr << 64u32);
            fp_out = Some(fp);
        }
        off += size;
    }
    if frame_len - off < 8 && frame_len < FRAME_SIZE as usize && fp_out.is_none() {
        need_full = true;
    }
    (restored_mask, fp_out, need_full)
    }
}

pub fn unpack_rt_sigframe(buf: &Vec<u8>, regs: &mut PtRegs) -> (out: (u64, Option<[u128; 33]>))
    requires
        buf.len() == FRAME_SIZE as usize,
    ensures
        !uapi::spec_sig_contains(out.0, SIGKILL),
        !uapi::spec_sig_contains(out.0, SIGSTOP),
        (final(regs).user_regs.pstate & !0xf000_1000u64) == 0u64,
{
    let (m, fp, _) = unpack_rt_sigframe_slice(buf.as_slice(), regs);
    (m, fp)
}

pub const fn next_handler_sigmask(
    cur: u64,
    sa_mask: uapi::SigsetT,
    sa_flags: u64,
    sig: u32,
) -> (out: u64)
    ensures
        out == spec_sanitize_mask(cur | sa_mask.sig[0] | (if (sa_flags & SA_NODEFER) == 0u64 { spec_sig_bit(sig) } else { 0u64 })),
        !uapi::spec_sig_contains(out, SIGKILL),
        !uapi::spec_sig_contains(out, SIGSTOP),
{
    let san_sa = sigset_sanitize(sa_mask);
    let defer_bit = if (sa_flags & SA_NODEFER) == 0 { bit(sig) } else { 0 };
    let add = san_sa.sig[0] | defer_bit;
    let out = match apply_sigmask(SIG_BLOCK, cur, add) {
        Ok(m) => m,
        Err(_) => sanitize_sigmask(cur | add),
    };
    proof {
        let sa_w: u64 = sa_mask.sig[0];
        assert(spec_sanitize_mask(cur | (spec_sanitize_mask(sa_w) | defer_bit))
            == spec_sanitize_mask(cur | sa_w | defer_bit)) by (bit_vector);
    }
    out
}

pub const fn should_reset_handler(sa_flags: u64) -> (reset: bool)
    ensures reset <==> (sa_flags & SA_RESETHAND) != 0u64,
{
    (sa_flags & SA_RESETHAND) != 0
}

pub const fn prepare_sigaction(
    sig: u32,
    new: Option<uapi::Sigaction>,
) -> (res: Result<Option<(uapi::Sigaction, bool)>, i32>)
    ensures
        !spec_valid_sig(sig) ==> res == Err::<Option<(uapi::Sigaction, bool)>, i32>(22i32),
        (new.is_some() && (!spec_valid_sig(sig) || spec_is_unblockable(sig))) ==> res == Err::<Option<(uapi::Sigaction, bool)>, i32>(22i32),
        res.is_ok() ==> spec_valid_sig(sig),
        (res.is_ok() && res.unwrap().is_some()) ==> (
            sig != SIGKILL
            && sig != SIGSTOP
            && !uapi::spec_sig_contains(res.unwrap().unwrap().0.sa_mask.sig[0], SIGKILL)
            && !uapi::spec_sig_contains(res.unwrap().unwrap().0.sa_mask.sig[0], SIGSTOP)
        ),
{
    if let Err(e) = validate_set_action(sig, new.is_some()) {
        return Err(e);
    }
    match new {
        Some(n) => {
            let san = uapi::Sigaction {
                sa_handler: n.sa_handler,
                sa_flags: n.sa_flags,
                sa_restorer: n.sa_restorer,
                sa_mask: sigset_sanitize(n.sa_mask),
            };
            let clear_pending = san.sa_handler == SIG_IGN || (san.sa_handler == SIG_DFL && is_default_ignore(sig));
            Ok(Some((san, clear_pending)))
        }
        None => Ok(None),
    }
}

pub const fn timedwait_masks(cur: u64, req_set: u64) -> (out: (u64, u64))
    ensures
        out.0 == spec_sanitize_mask(req_set),
        out.1 == spec_sanitize_mask(cur & !spec_sanitize_mask(req_set)),
        !uapi::spec_sig_contains(out.0, SIGKILL),
        !uapi::spec_sig_contains(out.0, SIGSTOP),
        !uapi::spec_sig_contains(out.1, SIGKILL),
        !uapi::spec_sig_contains(out.1, SIGSTOP),
{
    let set = sanitize_sigmask(req_set);
    let temp = match apply_sigmask(SIG_UNBLOCK, cur, set) {
        Ok(m) => m,
        Err(_) => sanitize_sigmask(cur),
    };
    (set, temp)
}

pub const fn deliverable_nonzero(own: u64, shared: u64, blocked: u64) -> (yes: bool)
    ensures
        yes <==> (spec_deliverable_mask(own, blocked) != 0u64 || spec_deliverable_mask(shared, blocked) != 0u64),
        ((own | shared) & spec_sig_bit(SIGKILL)) != 0u64 ==> yes,
        ((own | shared) & spec_sig_bit(SIGSTOP)) != 0u64 ==> yes,
{
    let eff = sanitize_sigmask(blocked);
    let yes = ((own | shared) & !eff) != 0;
    proof {
        lemma_unblockable_invariants();
        let k = spec_sig_bit(SIGKILL);
        let s = spec_sig_bit(SIGSTOP);
        assert((((own | shared) & !eff) != 0u64) <==> ((own & !eff) != 0u64 || (shared & !eff) != 0u64)) by (bit_vector);
        assert(((own | shared) & k) != 0u64 ==> ((own | shared) & !eff) != 0u64) by (bit_vector)
            requires (eff & k) == 0u64;
        assert(((own | shared) & s) != 0u64 ==> ((own | shared) & !eff) != 0u64) by (bit_vector)
            requires (eff & s) == 0u64;
    }
    yes
}

/// The pending signals `blocked` does not hold back (SIGKILL and SIGSTOP never are).
pub const fn deliverable_bits(own: u64, shared: u64, blocked: u64) -> (m: u64)
    ensures
        m == (own | shared) & !spec_sanitize_mask(blocked),
        (m != 0u64) <==> (spec_deliverable_mask(own, blocked) != 0u64 || spec_deliverable_mask(shared, blocked) != 0u64),
{
    let eff = sanitize_sigmask(blocked);
    let m = (own | shared) & !eff;
    proof {
        assert((((own | shared) & !eff) != 0u64) <==> ((own & !eff) != 0u64 || (shared & !eff) != 0u64)) by (bit_vector);
    }
    m
}

/// Whether the default action of `sig` ends the process (Term or Core): every signal
/// that `default_action` does not class as Ignore, Stop or Cont.
pub const fn kills_by_default(sig: u32) -> (yes: bool)
    ensures
        yes <==> (spec_valid_sig(sig)
            && !(sig == SIGCHLD || sig == SIGURG || sig == SIGWINCH || sig == SIGCONT
                || sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU)),
{
    1 <= sig && sig <= 64
        && !(sig == SIGCHLD || sig == SIGURG || sig == SIGWINCH || sig == SIGCONT
            || sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU)
}

pub const fn has_exit_work(deliverable: bool, stopped: bool, ptrace_stopped: bool) -> (yes: bool)
    ensures yes <==> (deliverable || stopped || ptrace_stopped),
{
    deliverable || stopped || ptrace_stopped
}

pub const fn has_fatal_signal(own: u64, shared: u64, exiting: bool) -> (yes: bool)
    ensures yes <==> (((own | shared) & spec_sig_bit(SIGKILL)) != 0u64 || exiting),
{
    ((own | shared) & bit(SIGKILL)) != 0 || exiting
}

pub const fn has_pending_in(own: u64, shared: u64, set: u64) -> (yes: bool)
    ensures yes <==> (((own | shared) & set) != 0u64),
{
    ((own | shared) & set) != 0
}

pub const fn stop_signals_mask() -> (m: u64)
    ensures m == (spec_sig_bit(SIGSTOP) | spec_sig_bit(SIGTSTP) | spec_sig_bit(SIGTTIN) | spec_sig_bit(SIGTTOU)),
{
    bit(SIGSTOP) | bit(SIGTSTP) | bit(SIGTTIN) | bit(SIGTTOU)
}

pub const fn is_stop_signal(sig: u32) -> (yes: bool)
    ensures yes <==> (sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU),
{
    sig == SIGSTOP || sig == SIGTSTP || sig == SIGTTIN || sig == SIGTTOU
}

pub const fn should_continue_group_stop_wait(
    stopped: bool,
    own_pending: u64,
    shared_pending: u64,
    exiting: bool,
) -> (yes: bool)
    ensures
        yes <==> (stopped && ((own_pending | shared_pending) & spec_sig_bit(SIGKILL)) == 0u64 && !exiting),
        ((own_pending | shared_pending) & spec_sig_bit(SIGKILL)) != 0u64 ==> !yes,
        exiting ==> !yes,
{
    stopped && ((own_pending | shared_pending) & bit(SIGKILL)) == 0 && !exiting
}

pub const fn should_send_chld_sig(chld_handler: usize, chld_flags: u64) -> (yes: bool)
    ensures yes <==> (chld_handler != SIG_IGN && (chld_flags & SA_NOCLDSTOP) == 0u64),
{
    chld_handler != SIG_IGN && (chld_flags & SA_NOCLDSTOP) == 0
}

pub const fn should_notify_parent_chld(
    exit_signal: u32,
    chld_handler: usize,
    chld_flags: u64,
) -> (yes: bool)
    ensures yes <==> (exit_signal == SIGCHLD && chld_handler != SIG_IGN && (chld_flags & SA_NOCLDSTOP) == 0u64),
{
    exit_signal == SIGCHLD && should_send_chld_sig(chld_handler, chld_flags)
}

pub const fn group_stop_wait_status(sig: u32) -> (st: i32) {
    ((sig as i32) << 8) | 0x7f
}

pub const fn should_drop_thread_signal(
    sig: u32,
    pid: u32,
    sa_handler: usize,
    sigmask: u64,
    sigwait_mask: u64,
    traced: bool,
) -> (drop: bool)
    ensures
        !spec_valid_sig(sig) ==> drop,
        (pid != 1u32 && spec_valid_sig(sig)) ==> !drop,
{
    if !valid_sig(sig) {
        return true;
    }
    let blocked = (sigmask & bit(sig)) != 0;
    let waiting = (sigwait_mask & bit(sig)) != 0;
    let init_ign = pid == 1 && (sa_handler == SIG_DFL || sa_handler == SIG_IGN);
    !traced && !blocked && !waiting && init_ign
}

pub const fn should_drop_process_signal(
    sig: u32,
    pid: u32,
    sa_handler: usize,
    sigwait: bool,
    blocked_all: bool,
    traced: bool,
) -> (drop: bool)
    ensures
        !spec_valid_sig(sig) ==> drop,
        (sig == SIGKILL && pid != 1u32) ==> !drop,
{
    if !valid_sig(sig) {
        return true;
    }
    let init_ign = pid == 1 && (sa_handler == SIG_DFL || sa_handler == SIG_IGN);
    if !traced && !sigwait && !blocked_all && init_ign {
        return true;
    }
    let proc_ignored = sa_handler == SIG_IGN || (sa_handler == SIG_DFL && is_default_ignore(sig));
    !traced && !sigwait && sig != SIGKILL && proc_ignored && !blocked_all
}

pub const fn should_wake_thread_for_process_sig(sig: u32, sigmask: u64, sigwait_mask: u64) -> (wake: bool)
    ensures
        (sig == SIGKILL || sig == SIGSTOP) ==> wake,
{
    sig == SIGKILL || is_stop_signal(sig) || (sigmask & bit(sig)) == 0 || (sigwait_mask & bit(sig)) != 0
}

pub const fn info_with_sender(sig: u32, code: i32, pid: u32, uid: u32) -> (out: Info) {
    let mut i = info(sig, code);
    put_u32_le(&mut i, 16, pid);
    put_u32_le(&mut i, 20, uid);
    i
}

pub const fn info_with_fault_addr(sig: u32, addr: u64) -> (out: Info) {
    let mut i = info(sig, fault_si_code(sig));
    put_u64_le(&mut i, 16, addr);
    i
}

pub const fn timer_info(sig: u32, timer_id: i32, val: u64) -> (out: Info) {
    let mut i = info(sig, SI_TIMER);
    put_u32_le(&mut i, 16, timer_id as u32);
    put_u64_le(&mut i, 24, val);
    i
}

pub const fn patch_timer_si_overrun(si: Info, last_overrun: i32) -> (out: Info) {
    let mut out = si;
    put_u32_le(&mut out, 20, last_overrun as u32);
    out
}

pub const fn decode_si_timer_id(si: &Info) -> (id: i32) {
    ((si[16] as u32)
        | ((si[17] as u32) << 8)
        | ((si[18] as u32) << 16)
        | ((si[19] as u32) << 24)) as i32
}

pub fn enqueue_sigq_entry(q: &mut Vec<(u32, Info)>, was_pending: bool, sig: u32, si: Info)
    ensures
        (sig < 32u32 && was_pending) ==> final(q)@ == old(q)@,
        (!(sig < 32u32 && was_pending) && old(q).len() < 4096) ==> final(q).len() == old(q).len() + 1,
{
    if sig < 32 && was_pending {
        return;
    }
    if q.len() < 4096 {
        q.push((sig, si));
    }
}

pub fn dequeue_sigq_entry(q: &mut Vec<(u32, Info)>, sig: u32) -> (out: (Info, bool))
    ensures
        out.1 <==> exists|k: int| 0 <= k < final(q).len() && (#[trigger] final(q)[k]).0 == sig,
{
    let n = q.len();
    let mut idx: Option<usize> = None;
    let mut k: usize = 0;
    while k < n
        invariant_except_break
            idx.is_none(),
        invariant
            0 <= k <= n,
            n == q.len(),
        ensures
            idx.is_some() ==> idx.unwrap() < n,
        decreases n - k,
    {
        if q[k].0 == sig {
            idx = Some(k);
            break;
        }
        k += 1;
    }
    let taken = match idx {
        Some(pos) => q.remove(pos).1,
        None => info(sig, SI_KERNEL),
    };
    let rem_len = q.len();
    let mut j: usize = 0;
    while j < rem_len
        invariant
            0 <= j <= rem_len,
            rem_len == q.len(),
            forall|m: int| 0 <= m < j ==> (#[trigger] q[m]).0 != sig,
        decreases rem_len - j,
    {
        if q[j].0 == sig {
            return (taken, true);
        }
        j += 1;
    }
    (taken, false)
}

/// Drop every queued entry whose signal is in `mask`, as prepare_signal()'s
/// flush_sigqueue_mask() does when SIGCONT meets queued stop signals or a stop
/// signal meets a queued SIGCONT.
pub fn sigq_remove_mask(q: &mut Vec<(u32, Info)>, mask: u64)
    ensures
        final(q).len() <= old(q).len(),
        forall|k: int| 0 <= k < final(q).len() ==> (spec_sig_bit((#[trigger] final(q)[k]).0) & mask) == 0u64,
{
    let n = q.len();
    let mut out: Vec<(u32, Info)> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            n == q.len(),
            out.len() <= k,
            forall|m: int| 0 <= m < out.len() ==> (spec_sig_bit((#[trigger] out[m]).0) & mask) == 0u64,
        decreases n - k,
    {
        let s = q[k].0;
        if (bit(s) & mask) == 0 {
            let si = q[k].1;
            out.push((s, si));
        }
        k += 1;
    }
    *q = out;
}

/// A process as will_become_orphaned_pgrp() and has_stopped_jobs() see it.
#[derive(Clone, Copy)]
pub struct PgrpMember {
    pub pgid: u32,
    pub pid: u32,
    pub sid: u32,
    pub parent_pid: u32,
    pub parent_pgid: u32,
    pub parent_sid: u32,
    pub alive: bool,
    pub stopped: bool,
}

/// `m` ties group `pgid` to the rest of its session: a live member other than
/// `ignored` whose parent is not init and sits in another group of the same
/// session.
pub open spec fn spec_pgrp_link(m: PgrpMember, pgid: u32, ignored: u32) -> bool {
    m.pgid == pgid && m.alive && m.pid != ignored && m.parent_pid != 1u32
        && m.parent_pgid != pgid && m.parent_sid == m.sid
}

/// will_become_orphaned_pgrp(): no member but `ignored` ties group `pgid` to
/// another group of its session. The job-control stop signals do nothing in
/// such a group, and an exit that orphans one with a stopped member sends it
/// SIGHUP and SIGCONT.
pub fn pgrp_will_be_orphaned(ms: &Vec<PgrpMember>, pgid: u32, ignored: u32) -> (yes: bool)
    ensures
        yes <==> (forall|k: int| 0 <= k < ms@.len() ==> !spec_pgrp_link(#[trigger] ms@[k], pgid, ignored)),
{
    let n = ms.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == ms@.len(),
            forall|k: int| 0 <= k < i ==> !spec_pgrp_link(#[trigger] ms@[k], pgid, ignored),
        decreases n - i,
    {
        let m = ms[i];
        if m.pgid == pgid && m.alive && m.pid != ignored && m.parent_pid != 1u32
            && m.parent_pgid != pgid && m.parent_sid == m.sid
        {
            assert(spec_pgrp_link(ms@[i as int], pgid, ignored));
            return false;
        }
        i += 1;
    }
    true
}

/// has_stopped_jobs(): some member of group `pgid` is stopped.
pub fn pgrp_has_stopped(ms: &Vec<PgrpMember>, pgid: u32) -> (yes: bool)
    ensures
        yes <==> (exists|k: int| 0 <= k < ms@.len() && (#[trigger] ms@[k]).pgid == pgid && ms@[k].stopped),
{
    let n = ms.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == ms@.len(),
            forall|k: int| 0 <= k < i ==> !((#[trigger] ms@[k]).pgid == pgid && ms@[k].stopped),
        decreases n - i,
    {
        if ms[i].pgid == pgid && ms[i].stopped {
            assert(ms@[i as int].pgid == pgid && ms@[i as int].stopped);
            return true;
        }
        i += 1;
    }
    true && false
}

/// The code a group-stop trap reports (do_jobctl_trap()): the stop signal,
/// with PTRACE_EVENT_STOP above it for a seized tracee.
pub const fn group_stop_trap_code(sig: u32, seized: bool) -> (code: u32)
    requires sig <= 64,
    ensures code == if seized { sig | (128u32 << 8u32) } else { sig },
{
    if seized { sig | (128u32 << 8u32) } else { sig }
}

pub const fn prepare_force_sig(
    sig: u32,
    sa_handler: usize,
    cur_sigmask: u64,
    addr: u64,
) -> (res: Option<(bool, u64, Info)>)
    ensures
        !spec_valid_sig(sig) ==> res.is_none(),
        res.is_some() ==> (
            !uapi::spec_sig_contains(res.unwrap().1, SIGKILL)
            && !uapi::spec_sig_contains(res.unwrap().1, SIGSTOP)
            && (res.unwrap().1 & spec_sig_bit(sig)) == 0u64
        ),
{
    if !valid_sig(sig) {
        return None;
    }
    let sb = bit(sig);
    let reset_to_dfl = sa_handler == SIG_IGN || (cur_sigmask & sb) != 0;
    let new_mask = match apply_sigmask(SIG_UNBLOCK, cur_sigmask, sb) {
        Ok(m) => m,
        Err(_) => sanitize_sigmask(cur_sigmask & !sb),
    };
    proof {
        assert((new_mask & sb) == 0u64) by (bit_vector)
            requires new_mask == spec_sanitize_mask(cur_sigmask & !sb);
    }
    let si = info_with_fault_addr(sig, addr);
    Some((reset_to_dfl, new_mask, si))
}

pub enum DeliveryPlan {
    ContinueLoop,
    StopProcess { status: i32 },
    Terminate { status: i32, try_core: bool },
    RunHandler,
}

pub const fn plan_signal_delivery(pid: u32, sig: u32, sa_handler: usize) -> (plan: DeliveryPlan) {
    if pid == 1 && (sig == SIGKILL || sa_handler == SIG_DFL) && !is_sync_fault_sig(sig) {
        return DeliveryPlan::ContinueLoop;
    }
    if sig == SIGKILL || sa_handler == SIG_DFL {
        match default_action(sig) {
            Default::Ignore | Default::Cont => DeliveryPlan::ContinueLoop,
            Default::Stop => DeliveryPlan::StopProcess { status: group_stop_wait_status(sig) },
            Default::Term | Default::Core => {
                let try_core = is_default_core(sig);
                DeliveryPlan::Terminate { status: sig as i32, try_core }
            }
        }
    } else if sa_handler == SIG_IGN {
        DeliveryPlan::ContinueLoop
    } else {
        DeliveryPlan::RunHandler
    }
}

pub fn apply_pending_restart_no_signal(regs: &mut PtRegs, ret: i64) {
    if is_restart_errno(ret) {
        if ret == -(ERESTART_RESTARTBLOCK as i64) {
            regs.user_regs.regs[8] = NR_RESTART_SYSCALL;
            regs.user_regs.pc = regs.user_regs.pc.wrapping_sub(4);
        } else {
            restart(regs);
        }
    }
}

pub fn apply_handled_restart(regs: &mut PtRegs, ret: i64, sa_flags: u64) -> (clear_restart_block: bool) {
    if ret == -(ERESTARTSYS as i64) {
        if (sa_flags & SA_RESTART) != 0 {
            restart(regs);
        } else {
            regs.user_regs.regs[0] = (-EINTR) as u64;
        }
        false
    } else if ret == -(ERESTARTNOINTR as i64) {
        restart(regs);
        false
    } else if ret == -(ERESTARTNOHAND as i64) {
        regs.user_regs.regs[0] = (-EINTR) as u64;
        false
    } else if ret == -(ERESTART_RESTARTBLOCK as i64) {
        regs.user_regs.regs[0] = (-EINTR) as u64;
        true
    } else {
        false
    }
}

pub const fn resolve_handler_oldmask(saved: Option<u64>, cur: u64) -> (out: u64)
    ensures
        !uapi::spec_sig_contains(out, SIGKILL),
        !uapi::spec_sig_contains(out, SIGSTOP),
{
    let raw = match saved {
        Some(m) => m,
        None => cur,
    };
    sanitize_sigmask(raw)
}

pub const fn coredump_allowed_max_bytes(
    rlim_core: u64,
    dumpable: bool,
    pat_empty: bool,
    pat_pipe: bool,
) -> (max: Option<u64>) {
    if rlim_core == 0 || !dumpable || pat_empty || pat_pipe {
        None
    } else {
        let cap: u64 = 16u64 << 20u64;
        Some(if rlim_core < cap { rlim_core } else { cap })
    }
}

pub const fn restart_remaining_timespec(deadline_ns: u64, now_ns: u64) -> (ts: uapi::KernelTimespec)
    ensures
        ts.tv_sec >= 0i64,
        0i64 <= ts.tv_nsec && ts.tv_nsec < 1_000_000_000i64,
{
    let rem = deadline_ns.saturating_sub(now_ns);
    uapi::KernelTimespec {
        tv_sec: (rem / 1_000_000_000u64) as i64,
        tv_nsec: (rem % 1_000_000_000u64) as i64,
    }
}

pub const fn timer_arm_delay_ns(at: u64, cur: u64, is_cpu_clk: bool) -> (delay: u64)
    ensures
        at <= cur ==> delay == 0,
        at > cur ==> delay >= at - cur,
        at > cur && is_cpu_clk ==> delay >= 1_000_000,
{
    let raw = at.saturating_sub(cur);
    if raw == 0 {
        0
    } else if is_cpu_clk {
        if raw < 1_000_000u64 { 1_000_000u64 } else { raw }
    } else {
        raw.saturating_add(1_000u64)
    }
}

/// The wait before a process CPU clock short of `at` can reach it, with
/// `running` threads using time at once. At least 1 ms.
pub const fn process_cpu_timer_delay_ns(at: u64, cur: u64, running: u64) -> (delay: u64)
    ensures
        at <= cur ==> delay == 0,
        at > cur ==> delay >= 1_000_000,
        at > cur ==> delay <= 1_000_000 || delay <= at - cur,
{
    if at <= cur {
        0
    } else {
        let left = at - cur;
        let part = if running > 1 { left / running } else { left };
        if part < 1_000_000u64 { 1_000_000u64 } else { part }
    }
}

pub const fn timer_clamp_overrun_add(cur_overrun: i32, missed: u64, extra: u64) -> (next: i32)
    ensures
        next >= cur_overrun,
        missed == 0 && extra == 0 ==> next == cur_overrun,
{
    let sum = missed.saturating_add(extra);
    let max_i32 = i32::MAX as u64;
    let delta = if sum > max_i32 { i32::MAX } else { sum as i32 };
    if cur_overrun > i32::MAX - delta {
        i32::MAX
    } else {
        cur_overrun + delta
    }
}

pub const fn timer_min_rearm_at(expiry: u64, now: u64) -> (at: u64)
    ensures at >= expiry,
{
    let floor = now.saturating_add(50_000u64);
    if expiry < floor { floor } else { expiry }
}


} // verus!
