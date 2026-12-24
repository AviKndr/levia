use crate::{futex, ipc, mqueue, nsproxy, process, ptrace, signal};
use vfs::errno::{EACCES, EINVAL, ENAMETOOLONG, ENOSYS};

#[test]
fn call_mask_outlives_return_only_for_interruptions() {
    assert!(signal::call_mask_outlives_return(signal::EINTR));
    assert!(signal::call_mask_outlives_return(signal::ERESTARTSYS));
    assert!(signal::call_mask_outlives_return(signal::ERESTARTNOHAND));
    // EFAULT, EINVAL, ENOMEM, EBADF: the mask is restored before return.
    for e in [14, 22, 12, 9, 0] {
        assert!(!signal::call_mask_outlives_return(e));
    }
}

#[test]
fn clock_is_wall_time_names_realtime_realtime_alarm_and_tai() {
    // CLOCK_REALTIME, CLOCK_REALTIME_ALARM and CLOCK_TAI count from the epoch;
    // an absolute CLOCK_TAI sleep needs the same conversion as REALTIME.
    for c in [0u32, 8, 11] {
        assert!(signal::clock_is_wall_time(c), "clock {c}");
    }
    for c in [1u32, 2, 3, 4, 5, 6, 7, 9, 10, 12, u32::MAX] {
        assert!(!signal::clock_is_wall_time(c), "clock {c}");
    }
}

#[test]
fn nsproxy_pid_map_and_extents() {
    let ext = nsproxy::validate_extent(0, 1000, 65536).expect("valid extent");
    assert_eq!(ext.first, 0);
    assert_eq!(ext.lower, 1000);
    assert_eq!(ext.count, 65536);

    let mut m = nsproxy::PidMap::new();
    let (v1, n1) = m.register_id(100).expect("alloc host pid 100");
    let (v2, n2) = m.register_id(200).expect("alloc host pid 200");
    assert!(n1 && n2);
    assert_eq!(v1, 1);
    assert_eq!(v2, 2);
    assert_eq!(m.vpid_of(100), 1);
    assert_eq!(m.host_of(2), Some(200));
}

#[test]
fn signal_masks_and_defaults() {
    assert!(signal::valid_sig(9));
    assert!(!signal::valid_sig(0));
    assert!(!signal::can_catch_or_ignore(9));
    assert!(signal::can_catch_or_ignore(15));
    assert!(signal::is_default_ignore(signal::SIGCHLD));
    assert!(signal::is_default_core(signal::SIGQUIT));
    let sanitized = signal::sanitize_sigmask(signal::bit(9) | signal::bit(15));
    assert_eq!(sanitized, signal::bit(15));
    let si = signal::info_with_fault_addr(signal::SIGBUS, 0x1234_0000);
    assert_eq!(i32::from_le_bytes(si[8..12].try_into().unwrap()), signal::BUS_ADRERR);
    assert_eq!(u64::from_le_bytes(si[16..24].try_into().unwrap()), 0x1234_0000);
}

#[test]
fn ipc_id_roundtrip() {
    let id = ipc::encode_ipc_id(7, 42);
    assert_eq!(ipc::decode_ipc_id(id), Some((7, 42)));
    assert!(ipc::next_ipc_seq(0) > 0);
}

#[test]
fn process_wait_codec_and_rlimits() {
    let rl = process::default_rlimits();
    assert_eq!(rl[process::RLIMIT_NOFILE as usize][0], 1024);
    // The hard limit is within fs.nr_open's default, so setrlimit with the
    // limits a process starts with succeeds (not the 2^31 - 64 ceiling).
    assert_eq!(rl[process::RLIMIT_NOFILE as usize][1], 1_048_576);
    assert!(rl[process::RLIMIT_NOFILE as usize][1] <= process::NR_OPEN_DEFAULT as u64);
    let ex = process::encode_wait_exit(5);
    assert!(process::wifexited(ex));
    assert_eq!(process::wexitstatus(ex), 5);
    let sig = process::encode_wait_signal(11, true);
    assert!(process::wifsignaled(sig));
    assert_eq!(process::wtermsig(sig), 11);
    assert!(process::wcoredump(sig));
}

#[test]
fn ptrace_exit_report_goes_to_the_tracer_unless_it_is_the_parent() {
    // A thread is reported at once, whoever traces it.
    assert_eq!(ptrace::ptrace_exit_report(false, false), ptrace::PTRACE_EXIT_NOW);
    assert_eq!(ptrace::ptrace_exit_report(false, true), ptrace::PTRACE_EXIT_NOW);
    // A leader traced by a task other than its parent (seccomp_bpf's tracer
    // is the tracee's child) is reported when its process is a zombie.
    assert_eq!(ptrace::ptrace_exit_report(true, false), ptrace::PTRACE_EXIT_AT_ZOMBIE);
    // A leader traced by its parent is reaped as a child.
    assert_eq!(ptrace::ptrace_exit_report(true, true), ptrace::PTRACE_EXIT_NONE);
}

#[test]
fn ptrace_options_and_fsm() {
    assert_eq!(ptrace::regset_copy_len(512, 272), 272);
    assert!(ptrace::ptrace_validate_options(0).is_ok());
    let st = ptrace::TraceeState::unattached();
    let st = ptrace::step_tracee_state(
        st,
        ptrace::TraceeEvent::Attach { tracer_pid: 1, seize: false, addr: 0 },
    )
    .expect("attach");
    assert_eq!(st.tracer_pid, 1);
}

#[test]
fn mqueue_validators_and_futex_align() {
    assert!(mqueue::validate_mq_prio(0).is_ok());
    assert_eq!(mqueue::validate_mq_prio(32768), Err(EINVAL));
    assert!(mqueue::validate_mq_send_len(8, 16).is_ok());
    assert!(mqueue::validate_mq_send_len(17, 16).is_err());
    assert!(mqueue::validate_mq_attr_create(false, 10, 8192, 10, 8192).is_ok());
    let _ = (EACCES, ENAMETOOLONG);

    assert!(futex::is_uaddr_aligned(0x1000));
    assert!(!futex::is_uaddr_aligned(0x1002));
    assert!(futex::validate_wait_args(0x1000, 1).is_ok());
}

#[test]
fn close_range_linux_7_4_except_and_cloexec_only() {
    use process::*;
    let mut tab: FdTableBase<u32> = FdTableBase::new();
    // FDs 0..=4: 0(no-ce), 1(ce), 2(no-ce), 3(ce), 4(no-ce)
    for fd in 0..5u32 {
        let got = tab
            .alloc_with_limit(0, FdEntry { file: fd + 100, cloexec: fd % 2 == 1 }, 64, 64)
            .unwrap();
        assert_eq!(got as u32, fd);
    }
    // Conflicting CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY must fail with EINVAL.
    assert!(matches!(
        tab.close_range(0, 4, CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY),
        Err(EINVAL)
    ));

    // CLOSE_RANGE_CLOEXEC_ONLY on [0, 2]: closes only FD 1 (keeps 0, 2, 3, 4).
    let closed = tab.close_range(0, 2, CLOSE_RANGE_CLOEXEC_ONLY).unwrap();
    assert_eq!(closed.len(), 1);
    assert_eq!(closed[0].file, 101);
    assert!(tab.get(0).is_ok());
    assert!(tab.get(1).is_err());
    assert!(tab.get(2).is_ok());
    assert!(tab.get(3).is_ok());
    assert!(tab.get(4).is_ok());

    // CLOSE_RANGE_EXCEPT on [2, 3]: closes FDs outside [2, 3] => closes 0 and 4, keeps 2 and 3!
    let closed2 = tab.close_range(2, 3, CLOSE_RANGE_EXCEPT).unwrap();
    assert_eq!(closed2.len(), 2);
    assert!(tab.get(0).is_err());
    assert!(tab.get(2).is_ok());
    assert!(tab.get(3).is_ok());
    assert!(tab.get(4).is_err());
}

#[test]
fn futex_wake_op_codec_and_eval() {
    use futex::*;

    // Qt6 QSemaphore::release(int) emits encoded_op = 0x2100_0000:
    // op = FUTEX_OP_OR (2), oparg = 0, cmp = FUTEX_OP_CMP_NE (1), cmparg = 0.
    let qt = decode_wake_op(0x2100_0000).expect("qt6 wake_op");
    assert_eq!(qt.op, FUTEX_OP_OR);
    assert_eq!(qt.cmp, FUTEX_OP_CMP_NE);
    assert_eq!(qt.oparg, 0);
    assert_eq!(qt.cmparg, 0);
    assert_eq!(apply_wake_op(qt.op, 0, qt.oparg), 0);
    assert!(!eval_wake_op_cmp(qt.cmp, 0, qt.cmparg));
    assert_eq!(apply_wake_op(qt.op, 1, qt.oparg), 1);
    assert!(eval_wake_op_cmp(qt.cmp, 1, qt.cmparg));

    // All 5 operations.
    assert_eq!(apply_wake_op(FUTEX_OP_SET, 0x1234, 0x5678), 0x5678);
    assert_eq!(apply_wake_op(FUTEX_OP_ADD, 0xffff_fffe, 5), 3);
    assert_eq!(apply_wake_op(FUTEX_OP_OR, 0x0f00, 0x00f0), 0x0ff0);
    assert_eq!(apply_wake_op(FUTEX_OP_ANDN, 0x0ff0, 0x00ff), 0x0f00);
    assert_eq!(apply_wake_op(FUTEX_OP_XOR, 0x0ff0, 0x00ff), 0x0f0f);

    // Sign extension of 12-bit oparg and cmparg + OPARG_SHIFT.
    let neg = decode_wake_op((FUTEX_OP_ADD << 28) | (FUTEX_OP_CMP_LT << 24) | (0xfff << 12) | 0x800).unwrap();
    assert_eq!(neg.oparg as i32, -1);
    assert_eq!(neg.cmparg, -2048);
    assert!(eval_wake_op_cmp(FUTEX_OP_CMP_LT, (-2049i32) as u32, neg.cmparg));
    assert!(!eval_wake_op_cmp(FUTEX_OP_CMP_LT, (-2048i32) as u32, neg.cmparg));

    let sh = decode_wake_op((1u32 << 31) | (FUTEX_OP_OR << 28) | (FUTEX_OP_CMP_EQ << 24) | (5 << 12) | 32).unwrap();
    assert_eq!(sh.oparg, 1u32 << 5);
    assert_eq!(sh.cmparg, 32);

    // All 6 signed comparisons including negative oldval.
    let neg1 = (-1i32) as u32;
    assert!(eval_wake_op_cmp(FUTEX_OP_CMP_EQ, neg1, -1));
    assert!(eval_wake_op_cmp(FUTEX_OP_CMP_NE, neg1, 0));
    assert!(eval_wake_op_cmp(FUTEX_OP_CMP_LT, neg1, 0));
    assert!(eval_wake_op_cmp(FUTEX_OP_CMP_LE, neg1, -1));
    assert!(!eval_wake_op_cmp(FUTEX_OP_CMP_GT, neg1, 0));
    assert!(eval_wake_op_cmp(FUTEX_OP_CMP_GE, 0, -1));

    // Invalid op / cmp must return ENOSYS.
    assert_eq!(decode_wake_op(5 << 28), Err(ENOSYS));
    assert_eq!(decode_wake_op(6 << 24), Err(ENOSYS));

    // Argument validation.
    assert!(validate_wake_op_args(0x1000, 0x1004, 1, i32::MAX as u32).is_ok());
    assert_eq!(validate_wake_op_args(0x1002, 0x1004, 1, 1), Err(EINVAL));
    assert_eq!(validate_wake_op_args(0x1000, 0x1006, 1, 1), Err(EINVAL));
    assert_eq!(validate_wake_op_args(0x1000, 0x1004, u32::MAX, 1), Err(EINVAL));
}

#[test]
fn ptrace_validate_user_pstate_rejects_daif_and_el1() {
    use ptrace::*;

    assert_eq!(validate_user_pstate(0), Ok(()));
    assert_eq!(validate_user_pstate(0xf000_0000), Ok(())); // NZCV only
    assert_eq!(validate_user_pstate(1), Err(EINVAL)); // EL0 mode bit
    assert_eq!(validate_user_pstate(0x04), Err(EINVAL)); // EL1t
    assert_eq!(validate_user_pstate(0x40), Err(EINVAL)); // F bit
    assert_eq!(validate_user_pstate(0x80), Err(EINVAL)); // I bit
    assert_eq!(validate_user_pstate(0x100), Err(EINVAL)); // A bit
    assert_eq!(validate_user_pstate(0x200), Err(EINVAL)); // D bit
    assert_eq!(validate_user_pstate(0x3c0), Err(EINVAL)); // DAIF
    assert_eq!(validate_user_pstate(1u64 << 22), Err(EINVAL)); // PAN
    assert_eq!(validate_user_pstate(1u64 << 23), Err(EINVAL)); // UAO
    assert_eq!(validate_user_pstate(1u64 << 32), Err(EINVAL)); // upper reserved
}

#[test]
fn m3_rlimit_nproc_enforcement_and_priv_bypass() {
    use process::*;

    let rl = default_rlimits();
    assert_eq!(rl[RLIMIT_NPROC as usize], [7788, 7788]);
    assert!(check_rlimit_nproc(9, 10, false));
    assert!(!check_rlimit_nproc(10, 10, false));
    assert!(!check_rlimit_nproc(100, 10, false));
    assert!(check_rlimit_nproc(100, 10, true));
    assert!(check_rlimit_nproc(100, u64::MAX, false));
}

#[test]
fn ptrace_nt_arm_system_call_regset() {
    // ptrace_regset(): one 4-byte int; the length must be a multiple of 4.
    assert_eq!(ptrace::validate_regset_request(ptrace::NT_ARM_SYSTEM_CALL, 4), Ok(4));
    assert_eq!(ptrace::validate_regset_request(ptrace::NT_ARM_SYSTEM_CALL, 8), Ok(4));
    assert_eq!(ptrace::validate_regset_request(ptrace::NT_ARM_SYSTEM_CALL, 0), Ok(0));
    assert_eq!(ptrace::validate_regset_request(ptrace::NT_ARM_SYSTEM_CALL, 2), Err(EINVAL));
    assert_eq!(ptrace::validate_regset_request(0x405, 4), Err(EINVAL));
    assert_eq!(ptrace::PTRACE_EVENTMSG_SYSCALL_ENTRY, 1);
    assert_eq!(ptrace::PTRACE_EVENTMSG_SYSCALL_EXIT, 2);
}

#[test]
fn fd_limit_follows_a_raised_nr_open() {
    // fs.nr_open raised past its 1,048,576 default (gVisor
    // DupLimitedByNROpenSysctl: 2^22; unshare_EMFILE: default + 1024)
    assert_eq!(process::effective_fd_limit(1 << 22, 1 << 22), 1 << 22);
    assert_eq!(process::effective_fd_limit(1_048_576 + 1024, u64::MAX), 1_048_576 + 1024);
    assert_eq!(process::effective_fd_limit(1_048_576, 1 << 22), 1_048_576);
    assert_eq!(process::NR_OPEN_MAX, 2_147_483_584);
}

#[test]
fn signal_kills_by_default_and_deliverable_bits() {
    for sig in 1..=64u32 {
        let expect = matches!(signal::default_action(sig), signal::Default::Term | signal::Default::Core);
        assert_eq!(signal::kills_by_default(sig), expect, "sig {sig}");
    }
    assert!(!signal::kills_by_default(0));
    assert!(!signal::kills_by_default(65));
    let usr1 = signal::bit(signal::SIGUSR1);
    let kill = signal::bit(signal::SIGKILL);
    assert_eq!(signal::deliverable_bits(usr1, 0, usr1), 0);
    assert_eq!(signal::deliverable_bits(0, usr1, 0), usr1);
    // SIGKILL cannot be blocked.
    assert_eq!(signal::deliverable_bits(kill, 0, u64::MAX), kill);
}

#[test]
fn sigaltstack_validation_follows_linux_arm64() {
    use signal::{validate_sigaltstack, MINSIGSTKSZ, SS_AUTODISARM, SS_DISABLE, SS_ONSTACK};
    let sp = 0x1000_0000u64;
    // arm64's MINSIGSTKSZ is 5120: one byte less is ENOMEM.
    assert_eq!(MINSIGSTKSZ, 5120);
    assert_eq!(validate_sigaltstack(sp, 5119, 0, false), Err(-12));
    assert_eq!(validate_sigaltstack(sp, 5120, 0, false), Ok((sp, 5120, 0)));
    // SS_ONSTACK as a mode, and SS_AUTODISARM with either mode, are accepted.
    assert_eq!(validate_sigaltstack(sp, 8192, SS_ONSTACK, false), Ok((sp, 8192, 0)));
    assert_eq!(validate_sigaltstack(sp, 8192, SS_AUTODISARM, false), Ok((sp, 8192, 0)));
    assert_eq!(validate_sigaltstack(sp, 0, SS_DISABLE | SS_AUTODISARM, false), Ok((0, 0, SS_DISABLE)));
    // Any other mode is EINVAL (sigaltstack02 passes 0x7fff_ffff... and similar).
    for bad in [4i32, 3, 0x7fff_ffff, -1] {
        assert_eq!(validate_sigaltstack(sp, 8192, bad, false), Err(-22));
    }
    // Changing it while running on it is EPERM, before any other check.
    assert_eq!(validate_sigaltstack(sp, 8192, 0, true), Err(-1));
    assert_eq!(validate_sigaltstack(sp, 8192, 4, true), Err(-1));
}
