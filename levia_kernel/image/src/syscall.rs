// SPDX-License-Identifier: Apache-2.0
//! The syscall table: arm64's (asm-generic) numbers, x8 the number, x0-x5 the
//! arguments, x0 the result. Compare arch/arm64/kernel/syscall.c and the
//! handlers throughout fs/, kernel/ and mm/.
//!
//! Anything not implemented returns -ENOSYS and is counted by name; the
//! counts are printed at power-off (`AVOS_ENOSYS:`), so every such failure a
//! program sees is a *listed* not-yet-implemented syscall -- M6's exit.
extern crate alloc;
use crate::process::{self, current_process, current_thread, Fd, File, Kind, O_ACCMODE, O_APPEND, O_ASYNC, O_CLOEXEC, O_CREAT,
                     O_DIRECT, O_DIRECTORY, O_EXCL, O_NOFOLLOW, O_NONBLOCK, O_PATH, O_RDONLY, O_TRUNC, O_WRONLY};
use crate::sched;
use crate::signal::{self, ERESTARTSYS};
use crate::uaccess::{copy_from_user, copy_to_user, read_cstr, read_val, write_val};
#[allow(unused_imports)]
use crate::usermm::{self, Vma, PAGE, PROT_READ, PROT_WRITE};
use alloc::collections::BTreeSet;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use uapi::PtRegs;
use vfs::errno::*;
use vfs::{Loc, Vfs};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

#[cfg(verus_keep_ghost)]
use crate::perm::{spec_cred_cap_wf, spec_cred_has};
#[cfg(verus_keep_ghost)]
use crate::uaccess::spec_access_ok;
#[cfg(verus_keep_ghost)]
use crate::usermm::{spec_hugetlb_vma_wf, spec_ranges_overlap, spec_vma_wf};

pub(crate) type R = Result<i64, i32>;

use crate::syscall_fs::*;
use crate::syscall_mm::*;
pub(crate) use crate::syscall_fs::{do_read_with_nb, do_write_with_nb, read_file_all};


verus! {

// ---- Shared ABI & validation constants --------------------------------------------

pub const NR_SYSCALLS: usize = 512;
#[allow(dead_code)]
pub const MAX_ERRNO: i32 = 4095;
pub const SYS_RT_SIGRETURN: usize = 139;

pub const AT_FDCWD: i32 = -100;
pub const AT_SYMLINK_NOFOLLOW: u32 = 0x100;
pub const AT_REMOVEDIR: u32 = 0x200;
pub const AT_EMPTY_PATH: u32 = 0x1000;
pub const AT_NO_AUTOMOUNT: u32 = 0x800;
pub const AT_STATX_SYNC_TYPE: u32 = 0x6000;
pub const STATX_RESERVED: u32 = 0x8000_0000;
pub const PATH_MAX: usize = 4096;
pub const ENOTBLK: i32 = 15;
pub const EOVERFLOW_: i32 = 75;
pub const ERESTARTSYS_NOHAND: i32 = crate::signal::ERESTARTNOHAND;

// File & I/O ABI constants (compile-time asserted against `crate::process::O_*` below).
pub const ABI_O_ACCMODE: u32 = 3;
pub const ABI_O_RDONLY: u32 = 0;
pub const ABI_O_WRONLY: u32 = 1;
pub const ABI_O_RDWR: u32 = 2;
pub const ABI_O_CREAT: u32 = 0o100;
pub const ABI_O_NOCTTY: u32 = 0o400;
pub const ABI_O_EXCL: u32 = 0o200;
pub const ABI_O_TRUNC: u32 = 0o1000;
pub const ABI_O_APPEND: u32 = 0o2000;
pub const ABI_O_NONBLOCK: u32 = 0o4000;
pub const ABI_O_ASYNC: u32 = 0o20000;
pub const ABI_O_DIRECTORY: u32 = 0o40000;
pub const ABI_O_NOFOLLOW: u32 = 0o100000;
pub const ABI_O_DIRECT: u32 = 0o200000;
/// arm64's O_LARGEFILE, which 64-bit open() forces on (force_o_largefile()).
pub const ABI_O_LARGEFILE: u32 = 0o400000;
#[allow(dead_code)]
pub const ABI_O_NOATIME: u32 = 0o1000000;
pub const ABI_O_CLOEXEC: u32 = 0o2000000;
pub const ABI_O_PATH: u32 = 0o10000000;
pub const ABI_O_TMPFILE_BIT: u32 = 0o2000_0000;
pub const ABI_O_TMPFILE: u64 = 0o2004_0000;

pub const RESOLVE_BENEATH_FLAG: u64 = 0x08;
pub const RESOLVE_IN_ROOT_FLAG: u64 = 0x10;
pub const RESOLVE_VALID_MASK: u64 = 0x3f;
pub const OPEN_HOW_VER0_SIZE: usize = 24;
pub const OPEN_HOW_MAX_SIZE: usize = 4096;

pub const MAX_IO: usize = 1_048_576;
pub const MAX_RW_COUNT: usize = 0x7fff_f000;
pub const SSIZE_MAX: usize = isize::MAX as usize;
pub const UIO_MAXIOV: usize = 1024;

pub const RWF_HIPRI_BIT: u32 = 1;
pub const RWF_DSYNC_BIT: u32 = 2;
pub const RWF_SYNC_BIT: u32 = 4;
pub const RWF_NOWAIT_BIT: u32 = 8;
pub const RWF_APPEND_BIT: u32 = 0x10;
pub const RWF_NOAPPEND_BIT: u32 = 0x20;
pub const RWF_DONTCACHE_BIT: u32 = 0x80;
/// Linux 7.3 `<linux/fcntl.h>` sentinel for `fchroot(2)` / `fchdir(2)` into `failfs`.
pub const FD_FAILFS_ROOT: i32 = -10004;
pub const RWF_NOSIGNAL_BIT: u32 = 0x100;
pub const RWF_SUPPORTED_MASK: u32 = RWF_HIPRI_BIT
    | RWF_DSYNC_BIT
    | RWF_SYNC_BIT
    | RWF_NOWAIT_BIT
    | RWF_APPEND_BIT
    | RWF_NOAPPEND_BIT
    | RWF_DONTCACHE_BIT
    | RWF_NOSIGNAL_BIT;

pub const SEEK_SET: u32 = 0;
pub const SEEK_CUR: u32 = 1;
pub const SEEK_END: u32 = 2;
pub const SEEK_DATA: u32 = 3;
pub const SEEK_HOLE: u32 = 4;

// VM ABI constants
pub const MAP_SHARED_VALIDATE: u32 = 3;
pub const MAP_LOCKED_FLAG: u32 = 0x2000;
pub const MAP_HUGETLB_FLAG: u32 = 0x40000;
pub const VALID_MAP_FLAGS_MASK: u32 = 0x001f_f933;
pub const MAP_HUGE_SHIFT_OFF: u32 = 26;
pub const MAP_HUGE_MASK_VAL: u32 = 0x3f;
pub const MAP_HUGE_BITS_MASK: u32 = 0xfc00_0000;
pub const MREMAP_MAYMOVE_FLAG: u32 = 1;
pub const MREMAP_FIXED_FLAG: u32 = 2;
pub const MREMAP_DONTUNMAP_FLAG: u32 = 4;
pub const MS_ASYNC_FLAG: u32 = 1;
pub const MS_INVALIDATE_FLAG: u32 = 2;
pub const MS_SYNC_FLAG: u32 = 4;

// FD table & poll ABI constants
pub const FD_CLOEXEC: u32 = 1;
/// The highest RLIMIT_NOFILE that can take effect: sysctl_nr_open_max, as
/// process::NR_OPEN_MAX.
pub const NOFILE_MAX_CAP: usize = 2_147_483_584;
pub const POLL_MIN_NFDS_LIMIT: usize = 1024;
pub const FCNTL_SETFL_MASK: u32 = ABI_O_APPEND | ABI_O_NONBLOCK | ABI_O_ASYNC | ABI_O_DIRECT;
pub const CLOSE_RANGE_UNSHARE: u32 = 2;
pub const CLOSE_RANGE_CLOEXEC: u32 = 4;
pub const CLOSE_RANGE_EXCEPT: u32 = 8;
pub const CLOSE_RANGE_CLOEXEC_ONLY: u32 = 16;
pub const CLOSE_RANGE_FLAGS_MASK: u32 =
    CLOSE_RANGE_UNSHARE | CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_EXCEPT | CLOSE_RANGE_CLOEXEC_ONLY;

pub const POLLIN: u16 = 1;
pub const POLLPRI: u16 = 2;
pub const POLLOUT: u16 = 4;
pub const POLLERR: u16 = 8;
pub const POLLHUP: u16 = 16;
pub const POLLNVAL: u16 = 32;
pub const POLLRDNORM: u16 = 0x0040;
pub const POLLWRNORM: u16 = 0x0100;

// Wait, clone, rlimit, cred, misc ABI constants
pub const WNOHANG_FLAG: u32 = 1;
pub const WUNTRACED_FLAG: u32 = 2;
pub const WSTOPPED_FLAG: u32 = 2;
pub const WEXITED_FLAG: u32 = 4;
pub const WCONTINUED_FLAG: u32 = 8;
pub const WNOWAIT_FLAG: u32 = 0x0100_0000;
pub const WNOTHREAD_FLAG: u32 = 0x2000_0000;
pub const WALL_FLAG: u32 = 0x4000_0000;
pub const WCLONE_FLAG: u32 = 0x8000_0000;

pub const ABI_CLONE_CSIGNAL: u64 = 0xff;
pub const ABI_CLONE_NEWTIME: u64 = 0x80;
pub const ABI_CLONE_VM: u64 = 0x100;
pub const ABI_CLONE_FS: u64 = 0x200;
pub const ABI_CLONE_FILES: u64 = 0x400;
pub const ABI_CLONE_SIGHAND: u64 = 0x800;
pub const ABI_CLONE_PIDFD: u64 = 0x1000;
pub const ABI_CLONE_VFORK: u64 = 0x4000;
pub const ABI_CLONE_PARENT: u64 = 0x8000;
pub const ABI_CLONE_THREAD: u64 = 0x10000;
pub const ABI_CLONE_NEWNS: u64 = 0x0002_0000;
pub const ABI_CLONE_SYSVSEM: u64 = 0x0004_0000;
pub const ABI_CLONE_SETTLS: u64 = 0x80000;
pub const ABI_CLONE_PARENT_SETTID: u64 = 0x100000;
pub const ABI_CLONE_CHILD_CLEARTID: u64 = 0x200000;
pub const ABI_CLONE_DETACHED: u64 = 0x40_0000;
pub const ABI_CLONE_UNTRACED: u64 = 0x0080_0000;
pub const ABI_CLONE_CHILD_SETTID: u64 = 0x100_0000;
pub const ABI_CLONE_NEWCGROUP: u64 = 0x0200_0000;
pub const ABI_CLONE_NEWUTS: u64 = 0x0400_0000;
pub const ABI_CLONE_NEWIPC: u64 = 0x0800_0000;
pub const ABI_CLONE_NEWUSER: u64 = 0x1000_0000;
pub const ABI_CLONE_NEWPID: u64 = 0x2000_0000;
pub const ABI_CLONE_NEWNET: u64 = 0x4000_0000;
pub const ABI_CLONE_CLEAR_SIGHAND: u64 = 1u64 << 32;
pub const ABI_CLONE_INTO_CGROUP: u64 = 1u64 << 33;

pub const RLIMIT_CPU: u32 = 0;
#[allow(dead_code)]
pub const RLIMIT_FSIZE: u32 = 1;
pub const RLIMIT_STACK: u32 = 3;
pub const RLIMIT_NOFILE: u32 = 7;
pub const RLIM_NLIMITS: u32 = 16;

pub const NOCHANGE_ID: u32 = u32::MAX;

pub const UTIME_NOW: i64 = 0x3fff_ffff;
pub const UTIME_OMIT: i64 = 0x3fff_fffe;

pub const GRND_NONBLOCK: u32 = 1;
pub const GRND_RANDOM: u32 = 2;
pub const GRND_INSECURE: u32 = 4;

pub const PR_SET_PDEATHSIG: u32 = 1;
pub const PR_GET_PDEATHSIG: u32 = 2;
pub const PR_GET_DUMPABLE: u32 = 3;
pub const PR_SET_DUMPABLE: u32 = 4;
pub const PR_GET_KEEPCAPS: u32 = 7;
pub const PR_SET_KEEPCAPS: u32 = 8;
pub const PR_SET_NAME: u32 = 15;
pub const PR_GET_NAME: u32 = 16;
pub const PR_TIMER_CREATE_RESTORE_IDS: u32 = 77;
const PR_TIMER_CREATE_RESTORE_IDS_OFF: u64 = 0;
const PR_TIMER_CREATE_RESTORE_IDS_ON: u64 = 1;
const PR_TIMER_CREATE_RESTORE_IDS_GET: u64 = 2;
pub const PR_GET_SECCOMP: u32 = 21;
pub const PR_SET_SECCOMP: u32 = 22;
pub const PR_CAPBSET_READ: u32 = 23;
pub const PR_CAPBSET_DROP: u32 = 24;
pub const PR_GET_SECUREBITS: u32 = 27;
pub const PR_SET_SECUREBITS: u32 = 28;
pub const PR_SET_TIMERSLACK: u32 = 29;
pub const PR_GET_TIMERSLACK: u32 = 30;
pub const PR_SET_CHILD_SUBREAPER: u32 = 36;
pub const PR_GET_CHILD_SUBREAPER: u32 = 37;
pub const PR_SET_NO_NEW_PRIVS: u32 = 38;
pub const PR_GET_NO_NEW_PRIVS: u32 = 39;
pub const PR_CAP_AMBIENT: u32 = 47;
pub const PR_CAP_AMBIENT_IS_SET: u64 = 1;
pub const PR_CAP_AMBIENT_RAISE: u64 = 2;
pub const PR_CAP_AMBIENT_LOWER: u64 = 3;
pub const PR_CAP_AMBIENT_CLEAR_ALL: u64 = 4;

#[allow(dead_code)]
pub const SECBIT_NOROOT: u64 = 1u64 << 0u64;
#[allow(dead_code)]
pub const SECBIT_NOROOT_LOCKED: u64 = 1u64 << 1u64;
pub const SECBIT_NO_SETUID_FIXUP: u64 = 1u64 << 2u64;
#[allow(dead_code)]
pub const SECBIT_NO_SETUID_FIXUP_LOCKED: u64 = 1u64 << 3u64;
pub const SECBIT_KEEP_CAPS: u64 = 1u64 << 4u64;
pub const SECBIT_KEEP_CAPS_LOCKED: u64 = 1u64 << 5u64;
pub const SECBIT_NO_CAP_AMBIENT_RAISE: u64 = 1u64 << 6u64;
#[allow(dead_code)]
pub const SECBIT_NO_CAP_AMBIENT_RAISE_LOCKED: u64 = 1u64 << 7u64;
#[allow(dead_code)]
pub const SECBIT_EXEC_RESTRICT_FILE: u64 = 1u64 << 8u64;
#[allow(dead_code)]
pub const SECBIT_EXEC_RESTRICT_FILE_LOCKED: u64 = 1u64 << 9u64;
#[allow(dead_code)]
pub const SECBIT_EXEC_DENY_INTERACTIVE: u64 = 1u64 << 10u64;
#[allow(dead_code)]
pub const SECBIT_EXEC_DENY_INTERACTIVE_LOCKED: u64 = 1u64 << 11u64;
#[allow(dead_code)]
pub const SECURE_ALL_BITS: u64 = SECBIT_NOROOT
    | SECBIT_NO_SETUID_FIXUP
    | SECBIT_KEEP_CAPS
    | SECBIT_NO_CAP_AMBIENT_RAISE
    | SECBIT_EXEC_RESTRICT_FILE
    | SECBIT_EXEC_DENY_INTERACTIVE;
#[allow(dead_code)]
pub const SECURE_ALL_LOCKS: u64 = SECURE_ALL_BITS << 1u64;
#[allow(dead_code)]
pub const SECURE_ALL_UNPRIVILEGED: u64 = SECBIT_EXEC_RESTRICT_FILE | SECBIT_EXEC_DENY_INTERACTIVE;

pub const SYSINFO_STRUCT_SIZE: usize = 112;
pub const STATX_STRUCT_SIZE: usize = 256;

// ============================================================================
// 1. Syscall number & errno ABI encoding
// ============================================================================

pub open spec fn spec_valid_errno(e: i32) -> bool {
    1i32 <= e && e <= MAX_ERRNO
}

pub open spec fn spec_is_err_ret(v: i64) -> bool {
    -4095i64 <= v && v < 0i64
}

pub open spec fn spec_is_err_u64(x: u64) -> bool {
    x >= ((-4095i64) as u64)
}

pub open spec fn spec_syscall_nr_valid(nr: usize) -> bool {
    nr < NR_SYSCALLS
}

pub proof fn lemma_errno_constants_valid()
    ensures
        spec_valid_errno(EPERM),
        spec_valid_errno(ENOENT),
        spec_valid_errno(ESRCH),
        spec_valid_errno(EINTR),
        spec_valid_errno(EIO),
        spec_valid_errno(ENXIO),
        spec_valid_errno(E2BIG),
        spec_valid_errno(ENOEXEC),
        spec_valid_errno(EBADF),
        spec_valid_errno(ECHILD),
        spec_valid_errno(EAGAIN),
        spec_valid_errno(ENOMEM),
        spec_valid_errno(EACCES),
        spec_valid_errno(EFAULT),
        spec_valid_errno(ENOTBLK),
        spec_valid_errno(EBUSY),
        spec_valid_errno(EEXIST),
        spec_valid_errno(EXDEV),
        spec_valid_errno(ENODEV),
        spec_valid_errno(ENOTDIR),
        spec_valid_errno(EISDIR),
        spec_valid_errno(EINVAL),
        spec_valid_errno(EMFILE),
        spec_valid_errno(ENOTTY),
        spec_valid_errno(ETXTBSY),
        spec_valid_errno(EFBIG),
        spec_valid_errno(ENOSPC),
        spec_valid_errno(ESPIPE),
        spec_valid_errno(EROFS),
        spec_valid_errno(EPIPE),
        spec_valid_errno(ERANGE),
        spec_valid_errno(ENAMETOOLONG),
        spec_valid_errno(ENOSYS),
        spec_valid_errno(ELOOP),
        spec_valid_errno(ENODATA),
        spec_valid_errno(EOVERFLOW),
        spec_valid_errno(EOPNOTSUPP),
        spec_valid_errno(crate::signal::ERESTARTSYS),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_user_addr_not_err(addr: u64)
    requires
        addr < crate::usermm::TASK_SIZE,
    ensures
        (addr as i64) >= 0i64,
        !spec_is_err_u64(addr),
{
    assert(crate::usermm::TASK_SIZE == 0x0001_0000_0000_0000u64);
    assert((-4095i64) as u64 == 0xffff_ffff_ffff_f001u64) by (bit_vector);
    assert(addr < 0x0001_0000_0000_0000u64 ==> ((addr as i64) >= 0i64 && addr < 0xffff_ffff_ffff_f001u64))
        by (bit_vector);
}

#[allow(dead_code)]
pub const fn valid_errno(e: i32) -> (ok: bool)
    ensures
        ok <==> spec_valid_errno(e),
{
    e >= 1 && e <= MAX_ERRNO
}

#[verifier::spinoff_prover]
#[allow(dead_code)]
pub const fn errno_ret(e: i32) -> (neg: i64)
    requires
        spec_valid_errno(e),
    ensures
        neg == -(e as i64),
        -4095i64 <= neg && neg < 0i64,
        spec_is_err_ret(neg),
        spec_is_err_u64(neg as u64),
        ((neg as u64) as i64) == neg,
{
    let neg = -(e as i64);
    proof {
        assert((-4095i64 <= neg && neg < 0i64) ==> ((neg as u64) >= ((-4095i64) as u64) && ((neg as u64) as i64) == neg))
            by (bit_vector);
    }
    neg
}

pub open spec fn spec_encode_syscall_ret(r: Result<i64, i32>) -> u64 {
    if r.is_ok() { r.unwrap() as u64 } else { (-(r.unwrap_err() as i64)) as u64 }
}

#[verifier::spinoff_prover]
pub const fn encode_syscall_ret(r: Result<i64, i32>) -> (x0: u64)
    ensures
        x0 == spec_encode_syscall_ret(r),
        r.is_ok() ==> x0 == (r.unwrap() as u64),
        (r.is_ok() && r.unwrap() >= 0i64) ==> !spec_is_err_u64(x0),
        r.is_err() ==> ((x0 as i64) == -(r.unwrap_err() as i64)),
        (r.is_err() && spec_valid_errno(r.unwrap_err())) ==> (
            -4095i64 <= (x0 as i64)
            && (x0 as i64) < 0i64
            && spec_is_err_ret(x0 as i64)
            && spec_is_err_u64(x0)
        ),
{
    match r {
        Ok(v) => {
            proof {
                assert(v >= 0i64 ==> (v as u64) < ((-4095i64) as u64)) by (bit_vector);
            }
            v as u64
        }
        Err(e) => {
            let neg = -(e as i64);
            let x0 = neg as u64;
            proof {
                assert(((neg as u64) as i64) == neg) by (bit_vector);
                assert((-4095i64 <= neg && neg < 0i64) ==> ((neg as u64) >= ((-4095i64) as u64))) by (bit_vector);
            }
            x0
        }
    }
}

pub open spec fn spec_encode_errno_u64(e: i32) -> u64 {
    (-(e as i64)) as u64
}

pub open spec fn spec_decode_errno_u64(x0: u64) -> Option<i32> {
    if x0 >= ((-4095i64) as u64) {
        Some(((-(x0 as i64)) as i32))
    } else {
        None
    }
}

#[verifier::spinoff_prover]
#[allow(dead_code)]
pub const fn decode_errno_u64(x0: u64) -> (res: Option<i32>)
    ensures
        res == spec_decode_errno_u64(x0),
        res.is_some() <==> spec_is_err_u64(x0),
        res.is_some() ==> (
            spec_valid_errno(res.unwrap())
            && ((-(res.unwrap() as i64)) as u64) == x0
        ),
{
    #[verifier::truncate]
    let err_floor = (-MAX_ERRNO as i64) as u64;
    if x0 >= err_floor {
        proof {
            assert(x0 >= ((-4095i64) as u64) ==> (
                -4095i64 <= (x0 as i64)
                && (x0 as i64) < 0i64
                && 1i32 <= ((-(x0 as i64)) as i32)
                && ((-(x0 as i64)) as i32) <= 4095i32
                && ((-(((-(x0 as i64)) as i32) as i64)) as u64) == x0
            )) by (bit_vector);
        }
        #[verifier::truncate]
        let neg = x0 as i64;
        let e = (-neg) as i32;
        Some(e)
    } else {
        None
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_errno_roundtrip(e: i32)
    requires
        spec_valid_errno(e),
    ensures
        spec_decode_errno_u64(spec_encode_errno_u64(e)) == Some(e),
{
    let x0 = spec_encode_errno_u64(e);
    assert(
        1i32 <= e && e <= 4095i32 && x0 == ((-(e as i64)) as u64) ==> (
            x0 >= ((-4095i64) as u64)
                && ((-(x0 as i64)) as i32) == e
        )
    ) by (bit_vector);
}

pub const fn syscall_enosys_slot(nr: usize) -> (slot: Option<usize>)
    ensures
        slot.is_some() <==> spec_syscall_nr_valid(nr),
        slot.is_some() ==> (slot.unwrap() == nr && slot.unwrap() < NR_SYSCALLS),
{
    if nr < NR_SYSCALLS {
        Some(nr)
    } else {
        None
    }
}

pub open spec fn spec_is_rt_sigreturn_nr(nr: usize) -> bool {
    nr == SYS_RT_SIGRETURN
}

pub const fn is_rt_sigreturn_nr(nr: usize) -> (ok: bool)
    ensures
        ok <==> spec_is_rt_sigreturn_nr(nr),
        ok <==> nr == SYS_RT_SIGRETURN,
{
    nr == SYS_RT_SIGRETURN
}

// ============================================================================
// 2. File & I/O validation (openat/openat2, read/write/iovec, lseek)
// ============================================================================

pub open spec fn spec_open_masked_mode(mode: u32, umask: u32) -> u32 {
    mode & !umask & 0o7777u32
}

pub open spec fn spec_open_kept_flags(flags: u32, is_tmpfile: bool) -> u32 {
    if is_tmpfile {
        flags & !(ABI_O_CREAT | ABI_O_EXCL | ABI_O_TRUNC | ABI_O_CLOEXEC | ABI_O_DIRECTORY | ABI_O_TMPFILE_BIT)
    } else {
        flags & !(ABI_O_CREAT | ABI_O_EXCL | ABI_O_TRUNC | ABI_O_CLOEXEC)
    }
}

pub open spec fn spec_open_tmpfile_valid(flags: u32) -> bool {
    let acc = flags & ABI_O_ACCMODE;
    (flags & ABI_O_DIRECTORY) != 0u32
        && (flags & ABI_O_CREAT) == 0u32
        && (acc == ABI_O_WRONLY || acc == ABI_O_RDWR)
}

#[verifier::spinoff_prover]
pub const fn open_masked_mode(mode: u32, umask: u32) -> (m: u32)
    ensures
        m == spec_open_masked_mode(mode, umask),
        m <= 0o7777u32,
        (m & umask) == 0u32,
        (m & !0o7777u32) == 0u32,
{
    let m = mode & !umask & 0o7777;
    proof {
        assert(
            m <= 0o7777u32
                && (m & umask) == 0u32
                && (m & !0o7777u32) == 0u32
        ) by (bit_vector)
            requires m == ((mode & !umask) & 0o7777u32);
    }
    m
}

#[verifier::spinoff_prover]
pub const fn open_keep_flags(flags: u32, is_tmpfile: bool) -> (kept: u32)
    ensures
        kept == spec_open_kept_flags(flags, is_tmpfile),
        (kept & ABI_O_CLOEXEC) == 0u32,
        (kept & ABI_O_CREAT) == 0u32,
        (kept & ABI_O_EXCL) == 0u32,
        (kept & ABI_O_TRUNC) == 0u32,
        is_tmpfile ==> ((kept & ABI_O_DIRECTORY) == 0u32 && (kept & ABI_O_TMPFILE_BIT) == 0u32),
        ((kept & ABI_O_PATH) != 0u32) <==> ((flags & ABI_O_PATH) != 0u32),
        ((kept & ABI_O_NONBLOCK) != 0u32) <==> ((flags & ABI_O_NONBLOCK) != 0u32),
        ((kept & ABI_O_APPEND) != 0u32) <==> ((flags & ABI_O_APPEND) != 0u32),
        ((kept & ABI_O_DIRECT) != 0u32) <==> ((flags & ABI_O_DIRECT) != 0u32),
{
    let kept = if is_tmpfile {
        flags & !(ABI_O_CREAT | ABI_O_EXCL | ABI_O_TRUNC | ABI_O_CLOEXEC | ABI_O_DIRECTORY | ABI_O_TMPFILE_BIT)
    } else {
        flags & !(ABI_O_CREAT | ABI_O_EXCL | ABI_O_TRUNC | ABI_O_CLOEXEC)
    };
    proof {
        assert(
            (kept & 0o2000000u32) == 0u32
                && (kept & 0o100u32) == 0u32
                && (kept & 0o200u32) == 0u32
                && (kept & 0o1000u32) == 0u32
                && (!is_tmpfile || ((kept & 0o40000u32) == 0u32 && (kept & 0o2000_0000u32) == 0u32))
                && (((kept & 0o10000000u32) != 0u32) <==> ((flags & 0o10000000u32) != 0u32))
                && (((kept & 0o4000u32) != 0u32) <==> ((flags & 0o4000u32) != 0u32))
                && (((kept & 0o2000u32) != 0u32) <==> ((flags & 0o2000u32) != 0u32))
                && (((kept & 0o200000u32) != 0u32) <==> ((flags & 0o200000u32) != 0u32))
        ) by (bit_vector)
            requires kept == (
                if is_tmpfile {
                    flags & !(0o100u32 | 0o200u32 | 0o1000u32 | 0o2000000u32 | 0o40000u32 | 0o2000_0000u32)
                } else {
                    flags & !(0o100u32 | 0o200u32 | 0o1000u32 | 0o2000000u32)
                }
            );
    }
    kept
}

/// The status flags open() leaves in struct file (f_flags), which F_GETFL reports:
/// build_open_how() keeps only O_PATH_FLAGS with O_PATH (O_CLOEXEC is never stored),
/// do_dentry_open() drops O_NOCTTY, and 64-bit open() forces O_LARGEFILE otherwise.
pub const fn open_f_flags(kept: u32) -> (ff: u32)
    ensures
        (kept & ABI_O_PATH) != 0u32 ==> ff == (kept & (ABI_O_PATH | ABI_O_DIRECTORY | ABI_O_NOFOLLOW)),
        (kept & ABI_O_PATH) == 0u32 ==> ff == ((kept & !ABI_O_NOCTTY) | ABI_O_LARGEFILE),
{
    if (kept & ABI_O_PATH) != 0 {
        kept & (ABI_O_PATH | ABI_O_DIRECTORY | ABI_O_NOFOLLOW)
    } else {
        (kept & !ABI_O_NOCTTY) | ABI_O_LARGEFILE
    }
}

#[verifier::spinoff_prover]
#[allow(dead_code)]
pub const fn open_file_rw_caps(kept_flags: u32) -> (rw: (bool, bool))
    ensures
        (kept_flags & ABI_O_PATH) != 0u32 ==> (!rw.0 && !rw.1),
        (kept_flags & ABI_O_PATH) == 0u32 ==> (
            (rw.0 <==> (kept_flags & ABI_O_ACCMODE) != ABI_O_WRONLY)
            && (rw.1 <==> (kept_flags & ABI_O_ACCMODE) != ABI_O_RDONLY)
        ),
{
    let is_path = (kept_flags & ABI_O_PATH) != 0;
    let acc = kept_flags & ABI_O_ACCMODE;
    (!is_path && acc != ABI_O_WRONLY, !is_path && acc != ABI_O_RDONLY)
}

pub const fn validate_open_tmpfile_flags(flags: u32) -> (res: Result<(), i32>)
    ensures
        (flags & ABI_O_TMPFILE_BIT) != 0u32 ==> (res.is_ok() <==> spec_open_tmpfile_valid(flags)),
        (flags & ABI_O_TMPFILE_BIT) == 0u32 ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & ABI_O_TMPFILE_BIT) != 0 {
        let acc_mode = flags & ABI_O_ACCMODE;
        if (flags & ABI_O_DIRECTORY) == 0
            || (flags & ABI_O_CREAT) != 0
            || (acc_mode != ABI_O_WRONLY && acc_mode != ABI_O_RDWR)
        {
            return Err(EINVAL);
        }
    }
    Ok(())
}

#[verifier::spinoff_prover]
pub const fn open_perm_mask(flags: u32) -> (mask: u32)
    ensures
        ((flags & ABI_O_ACCMODE) == ABI_O_RDONLY && (flags & ABI_O_TRUNC) == 0u32) ==> mask == vfs::MAY_READ,
        ((flags & ABI_O_ACCMODE) == ABI_O_WRONLY) ==> ((mask & vfs::MAY_WRITE) != 0u32),
        ((flags & ABI_O_TRUNC) != 0u32) ==> ((mask & vfs::MAY_WRITE) != 0u32),
        (mask & !(vfs::MAY_READ | vfs::MAY_WRITE)) == 0u32,
{
    let acc = flags & ABI_O_ACCMODE;
    let base = if acc == ABI_O_RDONLY {
        vfs::MAY_READ
    } else if acc == ABI_O_WRONLY {
        vfs::MAY_WRITE
    } else {
        vfs::MAY_READ | vfs::MAY_WRITE
    };
    let mask = if (flags & ABI_O_TRUNC) != 0 {
        base | vfs::MAY_WRITE
    } else {
        base
    };
    proof {
        assert((mask & !(4u32 | 2u32)) == 0u32) by (bit_vector)
            requires
                base == 4u32 || base == 2u32 || base == (4u32 | 2u32),
                mask == (if (flags & ABI_O_TRUNC) != 0u32 { base | 2u32 } else { base });
        assert(((flags & ABI_O_TRUNC) != 0u32) ==> ((mask & 2u32) != 0u32)) by (bit_vector)
            requires
                base == 4u32 || base == 2u32 || base == (4u32 | 2u32),
                mask == (if (flags & ABI_O_TRUNC) != 0u32 { base | 2u32 } else { base });
        assert((base == 2u32 || base == (4u32 | 2u32)) ==> ((mask & 2u32) != 0u32)) by (bit_vector)
            requires
                base == 4u32 || base == 2u32 || base == (4u32 | 2u32),
                mask == (if (flags & ABI_O_TRUNC) != 0u32 { base | 2u32 } else { base });
    }
    mask
}

pub const fn validate_openat2_size(size: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (OPEN_HOW_VER0_SIZE <= size && size <= OPEN_HOW_MAX_SIZE),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if size < OPEN_HOW_VER0_SIZE || size > OPEN_HOW_MAX_SIZE {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const OPENAT2_VALID_FLAGS_MASK: u64 = 0o3777_7703u64;
pub const OPENAT2_OPATH_VALID_MASK: u64 =
    (ABI_O_PATH | ABI_O_DIRECTORY | ABI_O_NOFOLLOW | ABI_O_CLOEXEC) as u64;

pub const fn validate_openat2_how(flags: u64, mode: u64, resolve: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (resolve & !RESOLVE_VALID_MASK) == 0u64
            && !((resolve & RESOLVE_BENEATH_FLAG) != 0u64 && (resolve & RESOLVE_IN_ROOT_FLAG) != 0u64)
            && (flags & !OPENAT2_VALID_FLAGS_MASK) == 0u64
            && ((flags & (ABI_O_PATH as u64)) == 0u64 || (flags & !OPENAT2_OPATH_VALID_MASK) == 0u64)
            && (mode & !0o7777u64) == 0u64
            && (mode == 0u64 || (flags & ((ABI_O_CREAT as u64) | ABI_O_TMPFILE)) != 0u64)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (resolve & !RESOLVE_VALID_MASK) != 0 {
        return Err(EINVAL);
    }
    if (resolve & RESOLVE_BENEATH_FLAG) != 0 && (resolve & RESOLVE_IN_ROOT_FLAG) != 0 {
        return Err(EINVAL);
    }
    if (flags & !OPENAT2_VALID_FLAGS_MASK) != 0 {
        return Err(EINVAL);
    }
    if (flags & (ABI_O_PATH as u64)) != 0 && (flags & !OPENAT2_OPATH_VALID_MASK) != 0 {
        return Err(EINVAL);
    }
    if (mode & !0o7777u64) != 0
        || (mode != 0 && (flags & ((ABI_O_CREAT as u64) | ABI_O_TMPFILE)) == 0)
    {
        return Err(EINVAL);
    }
    Ok(())
}

pub const fn clamp_rw_count(count: usize) -> (clamped: usize)
    ensures
        clamped <= count,
        clamped <= MAX_RW_COUNT,
        clamped <= SSIZE_MAX,
        (clamped as u64) <= (i64::MAX as u64),
        count >= MAX_RW_COUNT ==> clamped == MAX_RW_COUNT,
        count < MAX_RW_COUNT ==> clamped == count,
{
    if count <= MAX_RW_COUNT { count } else { MAX_RW_COUNT }
}

pub const fn rw_chunk_len(total: usize, done: usize) -> (chunk: usize)
    requires
        done < total,
    ensures
        0usize < chunk,
        chunk <= MAX_IO,
        done + chunk <= total,
{
    let rem = total - done;
    if rem <= MAX_IO { rem } else { MAX_IO }
}

pub const fn validate_rw_offset(off: i64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> off >= 0i64,
        res.is_ok() ==> (res.unwrap() == (off as u64) && res.unwrap() <= (i64::MAX as u64)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if off < 0 {
        Err(EINVAL)
    } else {
        Ok(off as u64)
    }
}

pub const fn check_direct_io_align(off: u64, ubuf: u64, count: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            count == 0usize
                || ((off & 511u64) == 0u64 && (ubuf & 511u64) == 0u64 && (count & 511usize) == 0usize)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if count == 0 || ((off & 511) == 0 && (ubuf & 511) == 0 && (count & 511) == 0) {
        Ok(())
    } else {
        Err(EINVAL)
    }
}

pub const fn validate_rwv2_args(off: i64, flags: u32) -> (res: Result<Option<u64>, i32>)
    ensures
        (flags & !RWF_SUPPORTED_MASK) != 0u32 ==> res == Err::<Option<u64>, i32>(EOPNOTSUPP),
        ((flags & !RWF_SUPPORTED_MASK) == 0u32 && (flags & RWF_NOWAIT_BIT) != 0u32)
            ==> res == Err::<Option<u64>, i32>(EOPNOTSUPP),
        res.is_ok() ==> (
            (flags & !RWF_SUPPORTED_MASK) == 0u32
            && (flags & RWF_NOWAIT_BIT) == 0u32
            && !((flags & RWF_APPEND_BIT) != 0u32 && (flags & RWF_NOAPPEND_BIT) != 0u32)
            && off >= -1i64
            && (off == -1i64 <==> res.unwrap().is_none())
            && (off >= 0i64 ==> (res.unwrap() == Some(off as u64) && res.unwrap().unwrap() <= (i64::MAX as u64)))
        ),
{
    if (flags & !RWF_SUPPORTED_MASK) != 0 {
        return Err(EOPNOTSUPP);
    }
    if (flags & RWF_NOWAIT_BIT) != 0 {
        return Err(EOPNOTSUPP);
    }
    if (flags & RWF_APPEND_BIT) != 0 && (flags & RWF_NOAPPEND_BIT) != 0 {
        return Err(EINVAL);
    }
    if off < -1 {
        return Err(EINVAL);
    }
    if off == -1 {
        Ok(None)
    } else {
        Ok(Some(off as u64))
    }
}

pub const fn checked_rw_at_offset(at: Option<u64>, done: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> at.is_some(),
        (at.is_some() && (at.unwrap() as int) + (done as int) <= (u64::MAX as int))
            ==> (res.unwrap() as int) == (at.unwrap() as int) + (done as int),
        at.is_some() ==> res.unwrap() >= at.unwrap(),
{
    match at {
        Some(a) => Some(a.saturating_add(done as u64)),
        None => None,
    }
}

pub const fn validate_iovec_cnt(cnt: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> cnt <= UIO_MAXIOV,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if cnt > UIO_MAXIOV { Err(EINVAL) } else { Ok(()) }
}

pub const fn iovec_accumulate_len(total: usize, len: u64) -> (res: Result<(usize, usize), i32>)
    requires
        total <= SSIZE_MAX,
    ensures
        res.is_ok() <==> (len <= (SSIZE_MAX as u64) && (total as int) + (len as int) <= (SSIZE_MAX as int)),
        res.is_ok() ==> ({
            let (new_tot, seg_len) = res.unwrap();
            seg_len == (len as usize)
                && new_tot == total + seg_len
                && new_tot <= SSIZE_MAX
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if len > (SSIZE_MAX as u64) {
        return Err(EINVAL);
    }
    let seg = len as usize;
    match total.checked_add(seg) {
        Some(nt) if nt <= SSIZE_MAX => Ok((nt, seg)),
        _ => Err(EINVAL),
    }
}

pub open spec fn spec_iov_sum(lens: Seq<u64>) -> int
    decreases lens.len(),
{
    if lens.len() == 0 {
        0int
    } else {
        spec_iov_sum(lens.drop_last()) + (lens.last() as int)
    }
}

#[allow(dead_code)]
pub fn validate_iovec_lens(lens: &[u64]) -> (res: Result<usize, i32>)
    ensures
        lens@.len() > UIO_MAXIOV ==> res == Err::<usize, i32>(EINVAL),
        res.is_ok() ==> (
            (res.unwrap() as int) == spec_iov_sum(lens@)
            && res.unwrap() <= SSIZE_MAX
            && lens@.len() <= UIO_MAXIOV
        ),
{
    if lens.len() > UIO_MAXIOV {
        return Err(EINVAL);
    }
    let mut total: usize = 0;
    let mut i: usize = 0;
    while i < lens.len()
        invariant
            0 <= i <= lens@.len(),
            total <= SSIZE_MAX,
            (total as int) == spec_iov_sum(lens@.subrange(0, i as int)),
        decreases lens@.len() - i,
    {
        let (nt, _seg) = iovec_accumulate_len(total, lens[i])?;
        proof {
            let next_sub = lens@.subrange(0, (i + 1) as int);
            assert(next_sub.drop_last() =~= lens@.subrange(0, i as int));
            assert(next_sub.last() == lens@[i as int]);
        }
        total = nt;
        i += 1;
    }
    proof {
        assert(lens@.subrange(0, lens@.len() as int) =~= lens@);
    }
    Ok(total)
}

pub open spec fn spec_lseek_pos(base: u64, off: i64) -> int {
    (base as int) + (off as int)
}

pub const fn validate_lseek_data_off(off: i64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> off >= 0i64,
        res.is_ok() ==> res.unwrap() == (off as u64),
        res.is_err() ==> res.unwrap_err() == ENXIO,
{
    if off < 0 { Err(ENXIO) } else { Ok(off as u64) }
}

#[verifier::spinoff_prover]
pub const fn lseek_checked_add_pos(base: u64, off: i64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (0 <= spec_lseek_pos(base, off) && spec_lseek_pos(base, off) <= (i64::MAX as int)),
        res.is_ok() ==> (
            (res.unwrap() as int) == spec_lseek_pos(base, off)
            && res.unwrap() <= (i64::MAX as u64)
            && (res.unwrap() as i64) >= 0i64
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if off >= 0 {
        let uoff = off as u64;
        match base.checked_add(uoff) {
            Some(sum) if sum <= (i64::MAX as u64) => Ok(sum),
            _ => Err(EINVAL),
        }
    } else {
        let mag: u64 = if off == i64::MIN {
            0x8000_0000_0000_0000u64
        } else {
            (-off) as u64
        };
        proof {
            assert((mag as int) == -(off as int));
        }
        if base < mag {
            Err(EINVAL)
        } else {
            let diff = base - mag;
            if diff > (i64::MAX as u64) {
                Err(EINVAL)
            } else {
                Ok(diff)
            }
        }
    }
}

pub const fn lseek_compute(cur_pos: u64, file_size: u64, off: i64, whence: u32) -> (res: Result<u64, i32>)
    ensures
        whence == SEEK_SET ==> (res.is_ok() <==> off >= 0i64),
        whence == SEEK_CUR ==> (res.is_ok() <==> (0 <= spec_lseek_pos(cur_pos, off) && spec_lseek_pos(cur_pos, off) <= (i64::MAX as int))),
        whence == SEEK_END ==> (res.is_ok() <==> (0 <= spec_lseek_pos(file_size, off) && spec_lseek_pos(file_size, off) <= (i64::MAX as int))),
        (whence != SEEK_SET && whence != SEEK_CUR && whence != SEEK_END) ==> res == Err::<u64, i32>(EINVAL),
        res.is_ok() ==> (res.unwrap() <= (i64::MAX as u64) && (res.unwrap() as i64) >= 0i64),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if whence == SEEK_SET {
        lseek_checked_add_pos(0, off)
    } else if whence == SEEK_CUR {
        lseek_checked_add_pos(cur_pos, off)
    } else if whence == SEEK_END {
        lseek_checked_add_pos(file_size, off)
    } else {
        Err(EINVAL)
    }
}

// ============================================================================
// 3. Virtual memory syscall validation
// ============================================================================

#[verifier::spinoff_prover]
pub proof fn lemma_vm_task_size_alignment()
    ensures
        (crate::usermm::TASK_SIZE % PAGE) == 0u64,
        (crate::usermm::TASK_SIZE % crate::usermm::HUGE_PAGE_SIZE) == 0u64,
        MAP_HUGE_BITS_MASK == (MAP_HUGE_MASK_VAL << MAP_HUGE_SHIFT_OFF),
{
    assert(
        (0x0001_0000_0000_0000u64 % 4096u64) == 0u64
            && (0x0001_0000_0000_0000u64 % 0x20_0000u64) == 0u64
            && 0xfc00_0000u32 == (0x3fu32 << 26u32)
    ) by (bit_vector);
}

#[verifier::spinoff_prover]
pub fn page_up(x: u64) -> (r: u64)
    ensures
        (r % PAGE) == 0u64,
        x < crate::usermm::TASK_SIZE ==> (
            r <= crate::usermm::TASK_SIZE
            && r >= x
            && r - x < PAGE
        ),
{
    let sum = x.saturating_add(PAGE - 1);
    let r = sum & !(PAGE - 1);
    proof {
        assert((r % 4096u64) == 0u64 && r <= sum) by (bit_vector)
            requires r == (sum & !4095u64);
        if x < crate::usermm::TASK_SIZE {
            assert(sum == ((x + 4095u64) as u64));
            assert(r <= 0x0001_0000_0000_0000u64 && r >= x) by (bit_vector)
                requires
                    x < 0x0001_0000_0000_0000u64,
                    sum == ((x + 4095u64) as u64),
                    r == (sum & !4095u64);
        }
    }
    r
}

pub fn brk_addr_in_bounds(brk_start: u64, addr: u64) -> (ok: bool)
    ensures
        ok <==> (addr >= brk_start && addr < crate::usermm::TASK_SIZE),
{
    addr >= brk_start && addr < crate::usermm::TASK_SIZE
}

pub fn validate_mmap_pre_fd(flags: u32, off: u64) -> (res: Result<bool, i32>)
    ensures
        (off & ((PAGE - 1u64) as u64)) != 0u64 ==> res == Err::<bool, i32>(EINVAL),
        ((off & ((PAGE - 1u64) as u64)) == 0u64 && ((flags & 0x0fu32) == 0u32 || (flags & 0x0fu32) > 3u32))
            ==> res == Err::<bool, i32>(EINVAL),
        res.is_ok() ==> (
            (off % PAGE) == 0u64
            && ((flags & 0x0fu32) == 1u32 || (flags & 0x0fu32) == 2u32 || (flags & 0x0fu32) == 3u32)
            && (res.unwrap() <==> ((flags & 0x0fu32) == crate::usermm::MAP_SHARED || (flags & 0x0fu32) == MAP_SHARED_VALIDATE))
        ),
{
    if (off & (PAGE - 1)) != 0 {
        return Err(EINVAL);
    }
    proof {
        assert((off & 4095u64) == 0u64 ==> (off % 4096u64) == 0u64) by (bit_vector);
    }
    let map_type = flags & 0x0f;
    if map_type == 0 || map_type > 3 {
        return Err(EINVAL);
    }
    if map_type == MAP_SHARED_VALIDATE {
        let huge_mask = if (flags & MAP_HUGETLB_FLAG) != 0 { MAP_HUGE_BITS_MASK } else { 0u32 };
        let unknown = flags & !VALID_MAP_FLAGS_MASK & !huge_mask;
        if unknown != 0 {
            return Err(EOPNOTSUPP);
        }
    }
    Ok(map_type == crate::usermm::MAP_SHARED || map_type == MAP_SHARED_VALIDATE)
}

#[verifier::spinoff_prover]
pub fn validate_mmap_post_fd(
    len: u64,
    flags: u32,
    off: u64,
    file_is_hugetlb: bool,
) -> (res: Result<(u64, bool), i32>)
    requires
        (off % PAGE) == 0u64,
    ensures
        len == 0u64 ==> res.is_err(),
        res.is_ok() ==> ({
            let (aligned_len, is_hugetlb) = res.unwrap();
            aligned_len > 0u64
                && aligned_len >= len
                && aligned_len <= crate::usermm::TASK_SIZE
                && (aligned_len % PAGE) == 0u64
                && (off % PAGE) == 0u64
                && (is_hugetlb <==> ((flags & MAP_HUGETLB_FLAG) != 0u32 || file_is_hugetlb))
                && (is_hugetlb ==> (
                    (aligned_len % crate::usermm::HUGE_PAGE_SIZE) == 0u64
                    && (off % crate::usermm::HUGE_PAGE_SIZE) == 0u64
                ))
                && ((flags & MAP_HUGETLB_FLAG) != 0u32 ==> (
                    ((flags >> MAP_HUGE_SHIFT_OFF) & MAP_HUGE_MASK_VAL) == 0u32
                    || ((flags >> MAP_HUGE_SHIFT_OFF) & MAP_HUGE_MASK_VAL) == crate::usermm::HUGE_PAGE_SHIFT
                ))
        }),
{
    let is_hugetlb = (flags & MAP_HUGETLB_FLAG) != 0 || file_is_hugetlb;
    if is_hugetlb {
        if (flags & MAP_HUGETLB_FLAG) != 0 {
            let shift = (flags >> MAP_HUGE_SHIFT_OFF) & MAP_HUGE_MASK_VAL;
            if shift != 0 && shift != crate::usermm::HUGE_PAGE_SHIFT {
                return Err(EINVAL);
            }
        }
        if (off & (crate::usermm::HUGE_PAGE_SIZE - 1)) != 0 {
            return Err(EINVAL);
        }
        proof {
            assert((off & 0x1f_ffffu64) == 0u64 ==> (off % 0x20_0000u64) == 0u64) by (bit_vector);
        }
    }
    if len == 0 {
        return Err(EINVAL);
    }
    let aligned = if is_hugetlb {
        crate::usermm::checked_huge_page_up(len)?
    } else {
        crate::usermm::checked_page_up(len)?
    };
    if aligned == 0 || aligned > crate::usermm::TASK_SIZE {
        return Err(ENOMEM);
    }
    Ok((aligned, is_hugetlb))
}

#[verifier::spinoff_prover]
pub fn validate_mmap_fixed_bounds(addr: u64, aligned_len: u64, is_hugetlb: bool) -> (res: Result<u64, i32>)
    requires
        aligned_len > 0u64,
        (aligned_len % PAGE) == 0u64,
        is_hugetlb ==> (aligned_len % crate::usermm::HUGE_PAGE_SIZE) == 0u64,
    ensures
        res.is_ok() ==> ({
            let end = res.unwrap();
            end == addr + aligned_len
                && spec_vma_wf(addr, end)
                && (is_hugetlb ==> spec_hugetlb_vma_wf(addr, end))
                && !spec_is_err_u64(addr)
        }),
        res.is_err() ==> (res.unwrap_err() == EINVAL || res.unwrap_err() == ENOMEM),
{
    if is_hugetlb && (addr & (crate::usermm::HUGE_PAGE_SIZE - 1)) != 0 {
        return Err(EINVAL);
    }
    if (addr & (PAGE - 1)) != 0 {
        return Err(EINVAL);
    }
    let end = match addr.checked_add(aligned_len) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    if end > crate::usermm::TASK_SIZE {
        return Err(ENOMEM);
    }
    proof {
        assert((addr & 4095u64) == 0u64 ==> (addr % 4096u64) == 0u64) by (bit_vector);
        if is_hugetlb {
            assert((addr & 0x1f_ffffu64) == 0u64 ==> (addr % 0x20_0000u64) == 0u64) by (bit_vector);
        }
        assert(((addr % 4096u64) == 0u64 && (aligned_len % 4096u64) == 0u64 && end == addr + aligned_len)
            ==> (end % 4096u64) == 0u64) by (nonlinear_arith);
        if is_hugetlb {
            assert(((addr % 0x20_0000u64) == 0u64 && (aligned_len % 0x20_0000u64) == 0u64 && end == addr + aligned_len)
                ==> (end % 0x20_0000u64) == 0u64) by (nonlinear_arith);
        }
        lemma_user_addr_not_err(addr);
    }
    Ok(end)
}

#[verifier::spinoff_prover]
pub fn validate_munmap_bounds(addr: u64, len: u64) -> (res: Result<(u64, u64), i32>)
    ensures
        ((addr % PAGE) != 0u64 || len == 0u64) ==> res == Err::<(u64, u64), i32>(EINVAL),
        res.is_ok() ==> ({
            let (aligned_len, end) = res.unwrap();
            aligned_len >= len
                && end == addr + aligned_len
                && spec_vma_wf(addr, end)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    proof {
        assert(((addr & 4095u64) != 0u64) <==> ((addr % 4096u64) != 0u64)) by (bit_vector);
    }
    if (addr & (PAGE - 1)) != 0 || len == 0 {
        return Err(EINVAL);
    }
    let aligned_len = match crate::usermm::checked_page_up(len) {
        Ok(v) => v,
        Err(_) => return Err(EINVAL),
    };
    let end = match addr.checked_add(aligned_len) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if end > crate::usermm::TASK_SIZE {
        return Err(EINVAL);
    }
    proof {
        assert((addr & 4095u64) == 0u64 ==> (addr % 4096u64) == 0u64) by (bit_vector);
        assert(((addr % 4096u64) == 0u64 && (aligned_len % 4096u64) == 0u64 && end == addr + aligned_len)
            ==> (end % 4096u64) == 0u64) by (nonlinear_arith);
    }
    Ok((aligned_len, end))
}

#[verifier::spinoff_prover]
pub fn validate_munmap_hugetlb(addr: u64, aligned_len: u64, touches_hugetlb: bool) -> (res: Result<(), i32>)
    requires
        (addr as int) + (aligned_len as int) <= (u64::MAX as int),
        spec_vma_wf(addr, (addr + aligned_len) as u64),
    ensures
        (res.is_ok() && touches_hugetlb) ==> spec_hugetlb_vma_wf(addr, (addr + aligned_len) as u64),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if touches_hugetlb
        && ((addr & (crate::usermm::HUGE_PAGE_SIZE - 1)) != 0
            || (aligned_len & (crate::usermm::HUGE_PAGE_SIZE - 1)) != 0)
    {
        return Err(EINVAL);
    }
    proof {
        if touches_hugetlb {
            let end: u64 = (addr + aligned_len) as u64;
            assert((addr & 0x1f_ffffu64) == 0u64 ==> (addr % 0x20_0000u64) == 0u64) by (bit_vector);
            assert((aligned_len & 0x1f_ffffu64) == 0u64 ==> (aligned_len % 0x20_0000u64) == 0u64) by (bit_vector);
            assert(((addr % 0x20_0000u64) == 0u64 && (aligned_len % 0x20_0000u64) == 0u64 && (end as int) == (addr as int) + (aligned_len as int))
                ==> (end % 0x20_0000u64) == 0u64) by (nonlinear_arith);
        }
    }
    Ok(())
}

#[verifier::spinoff_prover]
pub fn validate_mprotect_bounds(addr: u64, len: u64) -> (res: Result<Option<u64>, i32>)
    ensures
        (addr % PAGE) != 0u64 ==> res == Err::<Option<u64>, i32>(EINVAL),
        ((addr % PAGE) == 0u64 && len == 0u64) ==> res == Ok::<Option<u64>, i32>(None),
        res.is_ok() && res.unwrap().is_some() ==> ({
            let end = res.unwrap().unwrap();
            spec_vma_wf(addr, end) && end >= addr + len
        }),
{
    if (addr & (PAGE - 1)) != 0 {
        proof {
            assert((addr & 4095u64) != 0u64 ==> (addr % 4096u64) != 0u64) by (bit_vector);
        }
        return Err(EINVAL);
    }
    proof {
        assert((addr & 4095u64) == 0u64 ==> (addr % 4096u64) == 0u64) by (bit_vector);
    }
    if len == 0 {
        return Ok(None);
    }
    let plen = crate::usermm::checked_page_up(len)?;
    let end = match addr.checked_add(plen) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    if end > crate::usermm::TASK_SIZE {
        return Err(ENOMEM);
    }
    proof {
        assert(((addr % 4096u64) == 0u64 && (plen % 4096u64) == 0u64 && end == addr + plen)
            ==> (end % 4096u64) == 0u64) by (nonlinear_arith);
    }
    Ok(Some(end))
}

pub fn validate_msync_args(addr: u64, len: u64, flags: u32) -> (res: Result<Option<u64>, i32>)
    ensures
        ((flags & !(MS_ASYNC_FLAG | MS_INVALIDATE_FLAG | MS_SYNC_FLAG)) != 0u32
            || (flags & (MS_ASYNC_FLAG | MS_SYNC_FLAG)) == (MS_ASYNC_FLAG | MS_SYNC_FLAG))
            ==> res == Err::<Option<u64>, i32>(EINVAL),
        res.is_ok() && res.unwrap().is_some() ==> ({
            let end = res.unwrap().unwrap();
            spec_vma_wf(addr, end) && end >= addr + len
        }),
{
    if (flags & !(MS_ASYNC_FLAG | MS_INVALIDATE_FLAG | MS_SYNC_FLAG)) != 0
        || (flags & (MS_ASYNC_FLAG | MS_SYNC_FLAG)) == (MS_ASYNC_FLAG | MS_SYNC_FLAG)
    {
        return Err(EINVAL);
    }
    validate_mprotect_bounds(addr, len)
}

pub open spec fn spec_valid_madvise_advice(advice: u32) -> bool {
    advice <= 4u32
        || (8u32 <= advice && advice <= 23u32)
        || (100u32 <= advice && advice <= 103u32)
}

pub const fn valid_madvise_advice(advice: u32) -> (ok: bool)
    ensures
        ok <==> spec_valid_madvise_advice(advice),
{
    advice <= 4
        || (advice >= 8 && advice <= 23)
        || (advice >= 100 && advice <= 103)
}

#[verifier::spinoff_prover]
pub fn validate_madvise_args(addr: u64, len: u64, advice: u32) -> (res: Result<Option<u64>, i32>)
    ensures
        ((addr & ((PAGE - 1u64) as u64)) != 0u64 || !spec_valid_madvise_advice(advice))
            ==> res == Err::<Option<u64>, i32>(EINVAL),
        res.is_ok() ==> spec_valid_madvise_advice(advice),
        (res.is_ok() && len > 0u64) ==> res.unwrap().is_some(),
        res.is_ok() && res.unwrap().is_some() ==> ({
            let end = res.unwrap().unwrap();
            spec_vma_wf(addr, end) && end <= crate::usermm::TASK_SIZE && end >= addr + len
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (addr & (PAGE - 1)) != 0 || !valid_madvise_advice(advice) {
        return Err(EINVAL);
    }
    if len == 0 {
        return Ok(None);
    }
    let plen = match crate::usermm::checked_page_up(len) {
        Ok(v) => v,
        Err(_) => return Err(EINVAL),
    };
    let end = match addr.checked_add(plen) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if end > crate::usermm::TASK_SIZE {
        return Err(EINVAL);
    }
    proof {
        assert((addr & 4095u64) == 0u64 ==> (addr % 4096u64) == 0u64) by (bit_vector);
        assert(((addr % 4096u64) == 0u64 && (plen % 4096u64) == 0u64 && end == addr + plen)
            ==> (end % 4096u64) == 0u64) by (nonlinear_arith);
    }
    Ok(Some(end))
}

pub fn validate_mremap_args(
    old: u64,
    old_len: u64,
    new_len: u64,
    flags: u32,
    new_addr: u64,
) -> (res: Result<(u64, u64, u64, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (ol, nl, old_end, dst_end) = res.unwrap();
            (flags & !(MREMAP_MAYMOVE_FLAG | MREMAP_FIXED_FLAG | MREMAP_DONTUNMAP_FLAG)) == 0u32
                && (((flags & (MREMAP_FIXED_FLAG | MREMAP_DONTUNMAP_FLAG)) != 0u32) ==> ((flags & MREMAP_MAYMOVE_FLAG) != 0u32))
                && (old % PAGE) == 0u64
                && (ol % PAGE) == 0u64
                && nl > 0u64
                && (nl % PAGE) == 0u64
                && old_end == old + ol
                && old_end <= crate::usermm::TASK_SIZE
                && ((flags & MREMAP_DONTUNMAP_FLAG) != 0u32 ==> ol == nl)
                && ((flags & MREMAP_FIXED_FLAG) != 0u32 ==> (
                    spec_vma_wf(new_addr, dst_end)
                        && dst_end == new_addr + nl
                        && !spec_ranges_overlap(old, old_end, new_addr, dst_end)
                ))
        }),
{
    if (flags & !(MREMAP_MAYMOVE_FLAG | MREMAP_FIXED_FLAG | MREMAP_DONTUNMAP_FLAG)) != 0 {
        return Err(EINVAL);
    }
    if (flags & (MREMAP_FIXED_FLAG | MREMAP_DONTUNMAP_FLAG)) != 0 && (flags & MREMAP_MAYMOVE_FLAG) == 0 {
        return Err(EINVAL);
    }
    crate::usermm::mremap_validate_bounds(
        old,
        old_len,
        new_len,
        (flags & MREMAP_FIXED_FLAG) != 0,
        new_addr,
        (flags & MREMAP_DONTUNMAP_FLAG) != 0,
    )
}

pub fn validate_mlock_args(addr: u64, len: u64, flags: u32) -> (res: Result<(u64, u64), i32>)
    ensures
        (flags & !1u32) != 0u32 ==> res == Err::<(u64, u64), i32>(EINVAL),
        res.is_ok() ==> ({
            let (s, e) = res.unwrap();
            s <= e
                && e <= crate::usermm::TASK_SIZE
                && (s % PAGE) == 0u64
                && (e % PAGE) == 0u64
                && (len == 0u64 ==> s == e)
                && (len > 0u64 ==> (s <= addr && addr + len <= e))
        }),
{
    if (flags & !1u32) != 0 {
        return Err(EINVAL);
    }
    crate::usermm::mlock_bounds(addr, len)
}

#[verifier::spinoff_prover]
pub fn validate_mincore_args(addr: u64, len: u64) -> (res: Result<(u64, u64), i32>)
    ensures
        (addr % PAGE) != 0u64 ==> res == Err::<(u64, u64), i32>(EINVAL),
        res.is_ok() ==> ({
            let (pages, end) = res.unwrap();
            (addr % PAGE) == 0u64
                && (end % PAGE) == 0u64
                && end <= crate::usermm::TASK_SIZE
                && end >= addr
                && (pages as int) * (PAGE as int) == (end - addr) as int
                && (pages == 0u64 <==> len == 0u64)
                && (len > 0u64 ==> (pages > 0u64 && spec_vma_wf(addr, end) && end >= addr + len))
        }),
{
    if (addr & (PAGE - 1)) != 0 {
        proof {
            assert(((addr & 4095u64) == 0u64) <==> ((addr % 4096u64) == 0u64)) by (bit_vector);
        }
        return Err(EINVAL);
    }
    proof {
        assert(((addr & 4095u64) == 0u64) <==> ((addr % 4096u64) == 0u64)) by (bit_vector);
    }
    let plen = crate::usermm::checked_page_up(len)?;
    let pages = plen / PAGE;
    let byte_len = match pages.checked_mul(PAGE) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let end = match addr.checked_add(byte_len) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    if end > crate::usermm::TASK_SIZE {
        return Err(ENOMEM);
    }
    proof {
        assert((plen % 4096u64) == 0u64 ==> (plen / 4096u64) * 4096u64 == plen) by (nonlinear_arith);
        assert(((addr % 4096u64) == 0u64 && (byte_len % 4096u64) == 0u64 && end == addr + byte_len)
            ==> (end % 4096u64) == 0u64) by (nonlinear_arith);
    }
    Ok((pages, end))
}

#[verifier::spinoff_prover]
pub fn validate_mseal_args(addr: u64, len: u64, flags: u64) -> (res: Result<Option<u64>, i32>)
    ensures
        (flags != 0u64 || (addr % PAGE) != 0u64) ==> res == Err::<Option<u64>, i32>(EINVAL),
        res.is_ok() && res.unwrap().is_some() ==> ({
            let end = res.unwrap().unwrap();
            spec_vma_wf(addr, end) && end >= addr + len
        }),
{
    if flags != 0 || (addr & (PAGE - 1)) != 0 {
        proof {
            assert(((addr & 4095u64) == 0u64) <==> ((addr % 4096u64) == 0u64)) by (bit_vector);
        }
        return Err(EINVAL);
    }
    proof {
        assert(((addr & 4095u64) == 0u64) <==> ((addr % 4096u64) == 0u64)) by (bit_vector);
    }
    let plen = match crate::usermm::checked_page_up(len) {
        Ok(v) => v,
        Err(_) => return Err(EINVAL),
    };
    let end = match addr.checked_add(plen) {
        Some(v) => v,
        None => return Err(EINVAL),
    };
    if end > crate::usermm::TASK_SIZE {
        return Err(ENOMEM);
    }
    if plen == 0 {
        return Ok(None);
    }
    proof {
        assert(((addr % 4096u64) == 0u64 && (plen % 4096u64) == 0u64 && end == addr + plen)
            ==> (end % 4096u64) == 0u64) by (nonlinear_arith);
    }
    Ok(Some(end))
}

// ============================================================================
// 4. FD table & polling bounds
// ============================================================================

pub const fn syscall_rlimit_nofile_cap(rlim_cur: u64) -> (lim: usize)
    ensures
        lim <= NOFILE_MAX_CAP,
        (lim as u64) <= rlim_cur,
        rlim_cur <= (NOFILE_MAX_CAP as u64) ==> (lim as u64) == rlim_cur,
        rlim_cur > (NOFILE_MAX_CAP as u64) ==> lim == NOFILE_MAX_CAP,
{
    if rlim_cur <= (NOFILE_MAX_CAP as u64) {
        rlim_cur as usize
    } else {
        NOFILE_MAX_CAP
    }
}

#[allow(dead_code)]
pub const fn effective_nofile_limit(rlim_cur: u64, nr_open: u32) -> (lim: usize)
    ensures
        lim <= NOFILE_MAX_CAP,
        (lim as u64) <= rlim_cur,
        lim <= (nr_open as usize),
{
    let cap_rlim = syscall_rlimit_nofile_cap(rlim_cur);
    let cap_nr = if (nr_open as usize) <= NOFILE_MAX_CAP {
        nr_open as usize
    } else {
        NOFILE_MAX_CAP
    };
    if cap_rlim <= cap_nr { cap_rlim } else { cap_nr }
}

#[allow(dead_code)]
pub const fn validate_dup2_args(old: i32, new: i32, lim: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (old >= 0i32 && new >= 0i32 && (new as usize) < lim),
        res.is_ok() ==> res.unwrap() == (new as usize),
        res.is_err() ==> res.unwrap_err() == EBADF,
{
    if old < 0 || new < 0 || (new as usize) >= lim {
        Err(EBADF)
    } else {
        Ok(new as usize)
    }
}

pub const fn validate_dup3_pre(old: i32, new: i32, flags: u32) -> (res: Result<bool, i32>)
    ensures
        res.is_ok() <==> ((flags & !ABI_O_CLOEXEC) == 0u32 && old != new),
        res.is_ok() ==> (res.unwrap() <==> ((flags & ABI_O_CLOEXEC) != 0u32)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & !ABI_O_CLOEXEC) != 0 || old == new {
        Err(EINVAL)
    } else {
        Ok((flags & ABI_O_CLOEXEC) != 0)
    }
}

pub const fn validate_dup3_newfd(new: i32, lim: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (new >= 0i32 && (new as usize) < lim),
        res.is_ok() ==> res.unwrap() == (new as usize),
        res.is_err() ==> res.unwrap_err() == EBADF,
{
    if new < 0 || (new as usize) >= lim {
        Err(EBADF)
    } else {
        Ok(new as usize)
    }
}

pub open spec fn spec_fcntl_fd_cloexec_flag(cloexec: bool) -> i64 {
    if cloexec { FD_CLOEXEC as i64 } else { 0i64 }
}

pub open spec fn spec_fcntl_decode_fd_cloexec(arg: u64) -> bool {
    (arg & (FD_CLOEXEC as u64)) != 0u64
}

pub const fn fcntl_fd_cloexec_flag(cloexec: bool) -> (val: i64)
    ensures
        val == spec_fcntl_fd_cloexec_flag(cloexec),
        cloexec ==> val == (FD_CLOEXEC as i64),
        !cloexec ==> val == 0i64,
{
    if cloexec { FD_CLOEXEC as i64 } else { 0 }
}

pub const fn fcntl_decode_fd_cloexec(arg: u64) -> (cloexec: bool)
    ensures
        cloexec == spec_fcntl_decode_fd_cloexec(arg),
        cloexec <==> ((arg & (FD_CLOEXEC as u64)) != 0u64),
{
    (arg & (FD_CLOEXEC as u64)) != 0
}

pub proof fn lemma_fd_cloexec_roundtrip(cloexec: bool)
    ensures
        spec_fcntl_decode_fd_cloexec(spec_fcntl_fd_cloexec_flag(cloexec) as u64) == cloexec,
{
    if cloexec {
        assert((1u64 & 1u64) != 0u64) by (bit_vector);
    } else {
        assert((0u64 & 1u64) == 0u64) by (bit_vector);
    }
}

#[verifier::spinoff_prover]
pub const fn fcntl_apply_setfl(cur_flags: u32, arg: u64) -> (next_flags: u32)
    ensures
        (next_flags & !FCNTL_SETFL_MASK) == (cur_flags & !FCNTL_SETFL_MASK),
        (next_flags & ABI_O_ACCMODE) == (cur_flags & ABI_O_ACCMODE),
        (next_flags & ABI_O_PATH) == (cur_flags & ABI_O_PATH),
        ((next_flags & ABI_O_NONBLOCK) != 0u32) <==> (((arg as u32) & ABI_O_NONBLOCK) != 0u32),
        ((next_flags & ABI_O_APPEND) != 0u32) <==> (((arg as u32) & ABI_O_APPEND) != 0u32),
        ((next_flags & ABI_O_ASYNC) != 0u32) <==> (((arg as u32) & ABI_O_ASYNC) != 0u32),
        ((next_flags & ABI_O_DIRECT) != 0u32) <==> (((arg as u32) & ABI_O_DIRECT) != 0u32),
{
    #[verifier::truncate]
    let arg32 = arg as u32;
    let new_bits = arg32 & FCNTL_SETFL_MASK;
    let keep = cur_flags & !FCNTL_SETFL_MASK;
    let next_flags = keep | new_bits;
    proof {
        assert(
            ((next_flags & !FCNTL_SETFL_MASK) == (cur_flags & !FCNTL_SETFL_MASK))
                && ((next_flags & 3u32) == (cur_flags & 3u32))
                && ((next_flags & 0o10000000u32) == (cur_flags & 0o10000000u32))
                && (((next_flags & 0o4000u32) != 0u32) <==> ((arg32 & 0o4000u32) != 0u32))
                && (((next_flags & 0o2000u32) != 0u32) <==> ((arg32 & 0o2000u32) != 0u32))
                && (((next_flags & 0o20000u32) != 0u32) <==> ((arg32 & 0o20000u32) != 0u32))
                && (((next_flags & 0o200000u32) != 0u32) <==> ((arg32 & 0o200000u32) != 0u32))
        ) by (bit_vector)
            requires
                FCNTL_SETFL_MASK == (0o2000u32 | 0o4000u32 | 0o20000u32 | 0o200000u32),
                next_flags == ((cur_flags & !FCNTL_SETFL_MASK) | (arg32 & FCNTL_SETFL_MASK));
    }
    next_flags
}

pub const fn fcntl_validate_setsig(arg: u64) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (0i32 <= (arg as i32) && (arg as i32) <= 64i32),
        res.is_ok() ==> res.unwrap() <= 64u32,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    #[verifier::truncate]
    let sig = arg as i32;
    if sig < 0 || sig > 64 {
        Err(EINVAL)
    } else {
        Ok(sig as u32)
    }
}

pub const fn fcntl_encode_setown(arg: u64) -> (out: Result<(u32, i32), i32>)
    ensures
        ((arg as i32) == i32::MIN) ==> out == Err::<(u32, i32), i32>(EINVAL),
        ((arg as i32) < 0i32 && (arg as i32) != i32::MIN) ==> out == Ok::<(u32, i32), i32>((2u32, (-(arg as i32)) as i32)),
        ((arg as i32) >= 0i32) ==> out == Ok::<(u32, i32), i32>((1u32, arg as i32)),
{
    #[verifier::truncate]
    let pid = arg as i32;
    if pid < 0 {
        // f_setown(): "avoid overflow below"
        if pid == i32::MIN {
            return Err(EINVAL);
        }
        Ok((2u32, -pid))
    } else {
        Ok((1u32, pid))
    }
}

pub const fn fcntl_validate_setown_ex(owner_type: i32, pid: i32) -> (res: Result<(u32, i32), i32>)
    ensures
        res.is_ok() <==> (0i32 <= owner_type && owner_type <= 2i32 && pid >= 0i32),
        res.is_ok() ==> res.unwrap() == (owner_type as u32, pid),
        !(0i32 <= owner_type && owner_type <= 2i32) ==> res == Err::<(u32, i32), i32>(EINVAL),
        (0i32 <= owner_type && owner_type <= 2i32 && pid < 0i32) ==> res == Err::<(u32, i32), i32>(ESRCH),
{
    if owner_type < 0 || owner_type > 2 {
        Err(EINVAL)
    } else if pid < 0 {
        // f_setown_ex(): find_vpid() finds nothing for a negative pid.
        Err(ESRCH)
    } else {
        Ok((owner_type as u32, pid))
    }
}

pub const fn validate_close_range_args(
    first: u32,
    last: u32,
    flags: u32,
    table_len: usize,
) -> (res: Result<Option<(usize, usize)>, i32>)
    ensures
        ((flags & !CLOSE_RANGE_FLAGS_MASK) != 0u32
            || ((flags & (CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY))
                == (CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY))
            || first > last)
            <==> res.is_err(),
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res.is_ok() && res.unwrap().is_none() ==> (
            table_len == 0usize
                || ((flags & CLOSE_RANGE_EXCEPT) == 0u32 && (first as usize) >= table_len)
        ),
        res.is_ok() && res.unwrap().is_some() ==> ({
            let (lo, hi) = res.unwrap().unwrap();
            lo <= hi
                && hi < table_len
                && ((flags & CLOSE_RANGE_EXCEPT) == 0u32 ==> (
                    lo == (first as usize)
                        && (hi == (last as usize) || hi == table_len - 1usize)
                ))
                && ((flags & CLOSE_RANGE_EXCEPT) != 0u32 ==> (
                    lo == 0usize && hi == table_len - 1usize
                ))
        }),
{
    let conflict = CLOSE_RANGE_CLOEXEC | CLOSE_RANGE_CLOEXEC_ONLY;
    if (flags & !CLOSE_RANGE_FLAGS_MASK) != 0 || (flags & conflict) == conflict || first > last {
        return Err(EINVAL);
    }
    if table_len == 0 {
        return Ok(None);
    }
    if (flags & CLOSE_RANGE_EXCEPT) != 0 {
        return Ok(Some((0, table_len - 1)));
    }
    let lo = first as usize;
    if lo >= table_len {
        return Ok(None);
    }
    let last_sz = last as usize;
    let max_idx = table_len - 1;
    let hi = if last_sz <= max_idx { last_sz } else { max_idx };
    Ok(Some((lo, hi)))
}

pub open spec fn spec_poll_nfds_limit(rlim_nofile: usize) -> usize {
    if rlim_nofile >= POLL_MIN_NFDS_LIMIT { rlim_nofile } else { POLL_MIN_NFDS_LIMIT }
}

pub const fn poll_nfds_limit(rlim_nofile: usize) -> (lim: usize)
    ensures
        lim == spec_poll_nfds_limit(rlim_nofile),
        lim >= POLL_MIN_NFDS_LIMIT,
        lim >= rlim_nofile,
        rlim_nofile <= NOFILE_MAX_CAP ==> lim <= NOFILE_MAX_CAP,
{
    if rlim_nofile >= POLL_MIN_NFDS_LIMIT { rlim_nofile } else { POLL_MIN_NFDS_LIMIT }
}

pub const fn validate_ppoll_nfds(nfds: usize, rlim_nofile: usize) -> (res: Result<usize, i32>)
    requires
        rlim_nofile <= NOFILE_MAX_CAP,
    ensures
        res.is_ok() <==> nfds <= spec_poll_nfds_limit(rlim_nofile),
        res.is_ok() ==> (
            nfds <= NOFILE_MAX_CAP
            && res.unwrap() == nfds * 8usize
            && res.unwrap() <= NOFILE_MAX_CAP * 8usize
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let lim = poll_nfds_limit(rlim_nofile);
    if nfds > lim {
        Err(EINVAL)
    } else {
        Ok(nfds * 8)
    }
}

pub open spec fn spec_pselect_fd_word(fd: usize) -> usize {
    fd / 64usize
}

pub open spec fn spec_pselect_fd_bit(fd: usize) -> usize {
    fd % 64usize
}

#[verifier::spinoff_prover]
pub const fn validate_pselect6_nfds(nfds: usize, rlim_nofile: usize) -> (res: Result<usize, i32>)
    requires
        rlim_nofile <= NOFILE_MAX_CAP,
    ensures
        res.is_ok() <==> nfds <= spec_poll_nfds_limit(rlim_nofile),
        res.is_ok() ==> ({
            let words = res.unwrap();
            (nfds == 0usize ==> words == 0usize)
                && (nfds > 0usize ==> words > 0usize)
                && (words as int) <= ((NOFILE_MAX_CAP as int) + 63int) / 64int
                && words * 64usize >= nfds
                && (forall|fd: usize| fd < nfds ==> ((#[trigger] spec_pselect_fd_word(fd)) < words && spec_pselect_fd_bit(fd) < 64usize))
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let lim = poll_nfds_limit(rlim_nofile);
    if nfds > lim {
        return Err(EINVAL);
    }
    let words = (nfds + 63) / 64;
    proof {
        assert forall|fd: usize| fd < nfds implies ((#[trigger] spec_pselect_fd_word(fd)) < words && spec_pselect_fd_bit(fd) < 64usize) by {
            assert((fd as int) < (nfds as int) && (words as int) == ((nfds as int) + 63int) / 64int ==> ((fd as int) / 64int) < (words as int)) by (nonlinear_arith);
            assert(((fd as int) % 64int) < 64int) by (nonlinear_arith);
        };
    }
    Ok(words)
}

#[verifier::spinoff_prover]
pub const fn poll_mask_revents(raw: u16, want: u16) -> (masked: u16)
    ensures
        (masked & !(want | POLLERR | POLLHUP | POLLNVAL)) == 0u16,
        ((raw & POLLERR) != 0u16) ==> ((masked & POLLERR) != 0u16),
        ((raw & POLLHUP) != 0u16) ==> ((masked & POLLHUP) != 0u16),
        ((raw & POLLNVAL) != 0u16) ==> ((masked & POLLNVAL) != 0u16),
        (want == 0u16 && (raw & (POLLERR | POLLHUP | POLLNVAL)) == 0u16) ==> masked == 0u16,
{
    let expanded: u16 = raw
        | (if (raw & POLLIN) != 0 { POLLRDNORM } else { 0u16 })
        | (if (raw & POLLOUT) != 0 { POLLWRNORM } else { 0u16 });
    let masked = expanded & (want | POLLERR | POLLHUP | POLLNVAL);
    proof {
        assert(
            ((masked & !(want | 8u16 | 16u16 | 32u16)) == 0u16)
                && (((raw & 8u16) != 0u16) ==> ((masked & 8u16) != 0u16))
                && (((raw & 16u16) != 0u16) ==> ((masked & 16u16) != 0u16))
                && (((raw & 32u16) != 0u16) ==> ((masked & 32u16) != 0u16))
                && ((want == 0u16 && (raw & (8u16 | 16u16 | 32u16)) == 0u16) ==> masked == 0u16)
        ) by (bit_vector)
            requires
                expanded == (
                    raw
                        | (if (raw & 1u16) != 0u16 { 0x0040u16 } else { 0u16 })
                        | (if (raw & 4u16) != 0u16 { 0x0100u16 } else { 0u16 })
                ),
                masked == (expanded & (want | 8u16 | 16u16 | 32u16));
    }
    masked
}

pub const fn validate_timespec_ns(sec: i64, nsec: i64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (sec >= 0i64 && 0i64 <= nsec && nsec < 1_000_000_000i64),
        res.is_ok() ==> (
            ((sec as int) * 1_000_000_000int + (nsec as int) <= (u64::MAX as int))
                ==> (res.unwrap() as int) == (sec as int) * 1_000_000_000int + (nsec as int)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sec < 0 || nsec < 0 || nsec >= 1_000_000_000 {
        return Err(EINVAL);
    }
    Ok((sec as u64).saturating_mul(1_000_000_000u64).saturating_add(nsec as u64))
}

pub const fn deadline_after(now: u64, timeout_ns: u64) -> (deadline: u64)
    ensures
        deadline >= now,
        deadline >= timeout_ns,
        (now as int) + (timeout_ns as int) <= (u64::MAX as int)
            ==> (deadline as int) == (now as int) + (timeout_ns as int),
{
    now.saturating_add(timeout_ns)
}

// ============================================================================
// 5. Process, credential & wait ABI
// ============================================================================

pub open spec fn spec_w_exitcode(ret: u32, sig: u32) -> i32 {
    (((ret & 0xffu32) << 8u32) | (sig & 0x7fu32)) as i32
}

pub open spec fn spec_w_stopcode(sig: u32) -> i32 {
    (((sig & 0xffu32) << 8u32) | 0x7fu32) as i32
}

pub open spec fn spec_w_continued() -> i32 {
    0xffffi32
}

pub open spec fn spec_wifexited(s: i32) -> bool {
    (s & 0x7fi32) == 0i32
}

pub open spec fn spec_wexitstatus(s: i32) -> i32 {
    (s >> 8i32) & 0xffi32
}

pub open spec fn spec_wifsignaled(s: i32) -> bool {
    (s & 0x7fi32) != 0i32 && (s & 0x7fi32) != 0x7fi32
}

pub open spec fn spec_wtermsig(s: i32) -> i32 {
    s & 0x7fi32
}

pub open spec fn spec_wcoredump(s: i32) -> bool {
    (s & 0x80i32) != 0i32
}

pub open spec fn spec_wifstopped(s: i32) -> bool {
    (s & 0xffi32) == 0x7fi32
}

pub open spec fn spec_wstopsig(s: i32) -> i32 {
    (s >> 8i32) & 0xffi32
}

pub open spec fn spec_wifcontinued(s: i32) -> bool {
    s == 0xffffi32
}

pub const fn w_exitcode(ret: u32, sig: u32) -> (st: i32)
    ensures
        st == spec_w_exitcode(ret, sig),
{
    (((ret & 0xff) << 8) | (sig & 0x7f)) as i32
}

#[allow(dead_code)]
pub const fn w_stopcode(sig: u32) -> (st: i32)
    ensures
        st == spec_w_stopcode(sig),
{
    (((sig & 0xff) << 8) | 0x7f) as i32
}

#[allow(dead_code)]
pub const fn w_continued() -> (st: i32)
    ensures
        st == spec_w_continued(),
{
    0xffff
}

#[allow(dead_code)]
pub const fn wifexited(s: i32) -> (ok: bool)
    ensures
        ok == spec_wifexited(s),
{
    (s & 0x7f) == 0
}

#[allow(dead_code)]
pub const fn wexitstatus(s: i32) -> (st: i32)
    ensures
        st == spec_wexitstatus(s),
{
    (s >> 8) & 0xff
}

#[allow(dead_code)]
pub const fn wifsignaled(s: i32) -> (ok: bool)
    ensures
        ok == spec_wifsignaled(s),
{
    (s & 0x7f) != 0 && (s & 0x7f) != 0x7f
}

#[allow(dead_code)]
pub const fn wtermsig(s: i32) -> (sig: i32)
    ensures
        sig == spec_wtermsig(s),
{
    s & 0x7f
}

#[allow(dead_code)]
pub const fn wcoredump(s: i32) -> (ok: bool)
    ensures
        ok == spec_wcoredump(s),
{
    (s & 0x80) != 0
}

#[allow(dead_code)]
pub const fn wifstopped(s: i32) -> (ok: bool)
    ensures
        ok == spec_wifstopped(s),
{
    (s & 0xff) == 0x7f
}

#[allow(dead_code)]
pub const fn wstopsig(s: i32) -> (sig: i32)
    ensures
        sig == spec_wstopsig(s),
{
    (s >> 8) & 0xff
}

#[allow(dead_code)]
pub const fn wifcontinued(s: i32) -> (ok: bool)
    ensures
        ok == spec_wifcontinued(s),
{
    s == 0xffff
}

#[verifier::spinoff_prover]
pub proof fn lemma_wstatus_encoding_invariants(ret: u32, sig: u32, dumped: bool)
    requires
        1u32 <= sig && sig <= 64u32,
    ensures
        spec_wifexited(spec_w_exitcode(ret, 0u32)),
        !spec_wifsignaled(spec_w_exitcode(ret, 0u32)),
        !spec_wifstopped(spec_w_exitcode(ret, 0u32)),
        !spec_wifcontinued(spec_w_exitcode(ret, 0u32)),
        (spec_wexitstatus(spec_w_exitcode(ret, 0u32)) as int) == ((ret & 0xffu32) as int),
        spec_wifstopped(spec_w_stopcode(sig)),
        !spec_wifexited(spec_w_stopcode(sig)),
        !spec_wifsignaled(spec_w_stopcode(sig)),
        !spec_wifcontinued(spec_w_stopcode(sig)),
        spec_wstopsig(spec_w_stopcode(sig)) == (sig as i32),
        spec_wifcontinued(spec_w_continued()),
        !spec_wifexited(spec_w_continued()),
        !spec_wifsignaled(spec_w_continued()),
        !spec_wifstopped(spec_w_continued()),
        ({
            let term_st = ((sig + (if dumped { 0x80u32 } else { 0u32 })) as i32);
            spec_wifsignaled(term_st)
                && !spec_wifexited(term_st)
                && !spec_wifstopped(term_st)
                && !spec_wifcontinued(term_st)
                && spec_wtermsig(term_st) == (sig as i32)
                && spec_wcoredump(term_st) == dumped
        }),
{
    let ex = spec_w_exitcode(ret, 0u32);
    let st = spec_w_stopcode(sig);
    let tm = (sig + (if dumped { 0x80u32 } else { 0u32 })) as i32;
    assert(
        (ex & 0x7fi32) == 0i32
            && (ex & 0xffi32) != 0x7fi32
            && ex != 0xffffi32
            && (((ex >> 8i32) & 0xffi32) as int) == ((ret & 0xffu32) as int)
    ) by (bit_vector)
        requires ex == ((((ret & 0xffu32) << 8u32) | (0u32 & 0x7fu32)) as i32);
    assert(
        (st & 0xffi32) == 0x7fi32
            && (st & 0x7fi32) == 0x7fi32
            && st != 0xffffi32
            && ((st >> 8i32) & 0xffi32) == (sig as i32)
    ) by (bit_vector)
        requires 1u32 <= sig && sig <= 64u32, st == ((((sig & 0xffu32) << 8u32) | 0x7fu32) as i32);
    assert(
        (0xffffi32 & 0x7fi32) == 0x7fi32
            && (0xffffi32 & 0xffi32) == 0xffi32
    ) by (bit_vector);
    assert(tm == (((sig & 0x7fu32) | (if dumped { 0x80u32 } else { 0u32 })) as i32)) by (bit_vector)
        requires 1u32 <= sig && sig <= 64u32, tm == (((sig + (if dumped { 0x80u32 } else { 0u32 })) as u32) as i32);
    assert(
        (tm & 0x7fi32) != 0i32
            && (tm & 0x7fi32) != 0x7fi32
            && (tm & 0xffi32) != 0x7fi32
            && tm != 0xffffi32
            && (tm & 0x7fi32) == (sig as i32)
            && (((tm & 0x80i32) != 0i32) == dumped)
    ) by (bit_vector)
        requires
            1u32 <= sig && sig <= 64u32,
            tm == (((sig & 0x7fu32) | (if dumped { 0x80u32 } else { 0u32 })) as i32);
}

pub const fn validate_wait4_args(pid: i64, options: u32) -> (res: Result<(), i32>)
    ensures
        (options & !(WNOHANG_FLAG | WUNTRACED_FLAG | WCONTINUED_FLAG | WNOTHREAD_FLAG | WALL_FLAG | WCLONE_FLAG)) != 0u32
            ==> res == Err::<(), i32>(EINVAL),
        ((options & !(WNOHANG_FLAG | WUNTRACED_FLAG | WCONTINUED_FLAG | WNOTHREAD_FLAG | WALL_FLAG | WCLONE_FLAG)) == 0u32
            && pid == (i32::MIN as i64))
            ==> res == Err::<(), i32>(ESRCH),
        res.is_ok() ==> (
            pid != (i32::MIN as i64)
            && ((pid < -1i64 && pid >= (i32::MIN as i64)) ==> (-pid <= (i32::MAX as i64)))
        ),
{
    if (options & !(WNOHANG_FLAG | WUNTRACED_FLAG | WCONTINUED_FLAG | WNOTHREAD_FLAG | WALL_FLAG | WCLONE_FLAG)) != 0 {
        return Err(EINVAL);
    }
    if pid == (i32::MIN as i64) {
        return Err(ESRCH);
    }
    Ok(())
}

pub const fn validate_waitid_args(idtype: u32, id: i32, options: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (options & !(WNOHANG_FLAG | WSTOPPED_FLAG | WEXITED_FLAG | WCONTINUED_FLAG | WNOWAIT_FLAG | WALL_FLAG | WCLONE_FLAG | WNOTHREAD_FLAG)) == 0u32
            && (options & (WEXITED_FLAG | WSTOPPED_FLAG | WCONTINUED_FLAG)) != 0u32
            && idtype <= 3u32
            && (idtype == 1u32 ==> id > 0i32)
            && (idtype == 2u32 ==> id >= 0i32)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (options & !(WNOHANG_FLAG | WSTOPPED_FLAG | WEXITED_FLAG | WCONTINUED_FLAG | WNOWAIT_FLAG | WALL_FLAG | WCLONE_FLAG | WNOTHREAD_FLAG)) != 0 {
        return Err(EINVAL);
    }
    if (options & (WEXITED_FLAG | WSTOPPED_FLAG | WCONTINUED_FLAG)) == 0 {
        return Err(EINVAL);
    }
    if idtype == 0 || idtype == 3 {
        Ok(())
    } else if idtype == 1 {
        if id <= 0 { Err(EINVAL) } else { Ok(()) }
    } else if idtype == 2 {
        if id < 0 { Err(EINVAL) } else { Ok(()) }
    } else {
        Err(EINVAL)
    }
}

pub open spec fn spec_clone_common_consistent(flags: u64) -> bool {
    ((flags & ABI_CLONE_THREAD) != 0u64 ==> (flags & ABI_CLONE_SIGHAND) != 0u64)
        && ((flags & ABI_CLONE_SIGHAND) != 0u64 ==> (flags & ABI_CLONE_VM) != 0u64)
        && !((flags & ABI_CLONE_NEWNS) != 0u64 && (flags & ABI_CLONE_FS) != 0u64)
        && !((flags & ABI_CLONE_NEWUSER) != 0u64 && (flags & ABI_CLONE_FS) != 0u64)
        && !((flags & ABI_CLONE_NEWUSER) != 0u64 && (flags & ABI_CLONE_THREAD) != 0u64)
        && !((flags & ABI_CLONE_NEWPID) != 0u64 && (flags & ABI_CLONE_THREAD) != 0u64)
        && (flags & ABI_CLONE_NEWTIME) == 0u64
}

pub open spec fn spec_clone_legacy_consistent(flags: u64) -> bool {
    spec_clone_common_consistent(flags)
        && !((flags & ABI_CLONE_PIDFD) != 0u64 && (flags & ABI_CLONE_PARENT_SETTID) != 0u64)
}

pub proof fn lemma_clone_thread_implies_vm(flags: u64)
    requires
        spec_clone_common_consistent(flags),
        (flags & ABI_CLONE_THREAD) != 0u64,
    ensures
        (flags & ABI_CLONE_SIGHAND) != 0u64,
        (flags & ABI_CLONE_VM) != 0u64,
        (flags & ABI_CLONE_NEWUSER) == 0u64,
        (flags & ABI_CLONE_NEWPID) == 0u64,
{
}

pub const fn validate_clone_common_flags(flags: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_clone_common_consistent(flags),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    proof {
        assert(
            ((flags & (ABI_CLONE_NEWNS | ABI_CLONE_FS)) == (ABI_CLONE_NEWNS | ABI_CLONE_FS))
                <==> ((flags & ABI_CLONE_NEWNS) != 0u64 && (flags & ABI_CLONE_FS) != 0u64)
        ) by (bit_vector);
        assert(
            ((flags & (ABI_CLONE_NEWUSER | ABI_CLONE_FS)) == (ABI_CLONE_NEWUSER | ABI_CLONE_FS))
                <==> ((flags & ABI_CLONE_NEWUSER) != 0u64 && (flags & ABI_CLONE_FS) != 0u64)
        ) by (bit_vector);
        assert(
            ((flags & (ABI_CLONE_NEWUSER | ABI_CLONE_NEWPID)) != 0u64)
                <==> ((flags & ABI_CLONE_NEWUSER) != 0u64 || (flags & ABI_CLONE_NEWPID) != 0u64)
        ) by (bit_vector);
    }
    if (flags & ABI_CLONE_THREAD) != 0 && (flags & ABI_CLONE_SIGHAND) == 0 {
        return Err(EINVAL);
    }
    if (flags & ABI_CLONE_SIGHAND) != 0 && (flags & ABI_CLONE_VM) == 0 {
        return Err(EINVAL);
    }
    if (flags & (ABI_CLONE_NEWNS | ABI_CLONE_FS)) == (ABI_CLONE_NEWNS | ABI_CLONE_FS) {
        return Err(EINVAL);
    }
    if (flags & (ABI_CLONE_NEWUSER | ABI_CLONE_FS)) == (ABI_CLONE_NEWUSER | ABI_CLONE_FS) {
        return Err(EINVAL);
    }
    if (flags & ABI_CLONE_THREAD) != 0 && (flags & (ABI_CLONE_NEWUSER | ABI_CLONE_NEWPID)) != 0 {
        return Err(EINVAL);
    }
    if (flags & ABI_CLONE_NEWTIME) != 0 {
        return Err(EINVAL);
    }
    Ok(())
}

pub const fn validate_clone_flags(flags: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_clone_legacy_consistent(flags),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & ABI_CLONE_PIDFD) != 0 && (flags & ABI_CLONE_PARENT_SETTID) != 0 {
        return Err(EINVAL);
    }
    validate_clone_common_flags(flags)
}

pub const fn validate_clone3_size(size: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (64usize <= size && size <= 4096usize),
        size > 4096usize ==> res == Err::<(), i32>(E2BIG),
        size < 64usize ==> res == Err::<(), i32>(EINVAL),
{
    if size > 4096 {
        Err(E2BIG)
    } else if size < 64 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

#[verifier::spinoff_prover]
pub fn validate_clone3_args(
    flags: u64,
    exit_signal: u64,
    stack: u64,
    stack_size: u64,
    set_tid: u64,
    set_tid_size: u64,
    size: usize,
) -> (res: Result<u64, i32>)
    requires
        64usize <= size && size <= 4096usize,
    ensures
        res.is_ok() ==> (
            spec_clone_common_consistent(flags & 0xffff_ff7fu64)
            && !((flags & ABI_CLONE_SIGHAND) != 0u64 && (flags & ABI_CLONE_CLEAR_SIGHAND) != 0u64)
            && ((flags & (ABI_CLONE_THREAD | ABI_CLONE_PARENT)) != 0u64 ==> exit_signal == 0u64)
            && exit_signal <= 64u64
            && ((flags & ABI_CLONE_INTO_CGROUP) != 0u64 ==> size >= 88usize)
            && (stack == 0u64 ==> (stack_size == 0u64 && res.unwrap() == 0u64))
            && (stack != 0u64 ==> (
                stack_size > 0u64
                && spec_access_ok(stack, stack_size as usize)
                && res.unwrap() == stack + stack_size
                && res.unwrap() <= crate::uaccess::USER_TOP
            ))
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (exit_signal & !ABI_CLONE_CSIGNAL) != 0 || exit_signal > 64 {
        return Err(EINVAL);
    }
    if (flags & !(0xffff_ffffu64 | ABI_CLONE_CLEAR_SIGHAND | ABI_CLONE_INTO_CGROUP)) != 0 {
        return Err(EINVAL);
    }
    if (flags & (ABI_CLONE_DETACHED | (ABI_CLONE_CSIGNAL & !ABI_CLONE_NEWTIME))) != 0 {
        return Err(EINVAL);
    }
    if (flags & ABI_CLONE_SIGHAND) != 0 && (flags & ABI_CLONE_CLEAR_SIGHAND) != 0 {
        return Err(EINVAL);
    }
    if (flags & (ABI_CLONE_THREAD | ABI_CLONE_PARENT)) != 0 && exit_signal != 0 {
        return Err(EINVAL);
    }
    if (stack == 0) != (stack_size == 0) {
        return Err(EINVAL);
    }
    if (set_tid != 0) != (set_tid_size != 0) || set_tid_size > 32 {
        return Err(EINVAL);
    }
    if (flags & ABI_CLONE_INTO_CGROUP) != 0 && size < 88 {
        return Err(EINVAL);
    }
    // clone3 takes CLONE_NEWTIME (0x80); only legacy clone() reads that bit as
    // part of CSIGNAL, which is what the shared check rejects it for.
    let low_flags = flags & 0xffff_ff7fu64;
    validate_clone_common_flags(low_flags)?;
    proof {
        assert((low_flags & ABI_CLONE_SIGHAND) == (flags & ABI_CLONE_SIGHAND)) by (bit_vector)
            requires low_flags == (flags & 0xffff_ff7fu64);
    }
    if stack != 0 {
        let ua_stack = crate::uaccess::untagged_user_va(stack);
        if ua_stack != stack || !crate::uaccess::access_ok(stack, stack_size as usize) {
            return Err(EINVAL);
        }
        Ok(stack + stack_size)
    } else {
        Ok(0)
    }
}

pub open spec fn spec_valid_rlimit_pair(cur: u64, max: u64) -> bool {
    cur <= max
}

pub const fn validate_rlimit_res(res: u32) -> (r: Result<usize, i32>)
    ensures
        r.is_ok() <==> res < RLIM_NLIMITS,
        r.is_ok() ==> (r.unwrap() == (res as usize) && r.unwrap() < 16usize),
        r.is_err() ==> r.unwrap_err() == EINVAL,
{
    if res >= RLIM_NLIMITS {
        Err(EINVAL)
    } else {
        Ok(res as usize)
    }
}

pub const fn validate_rlimit_update(
    res: u32,
    new_cur: u64,
    new_max: u64,
    cur_max: u64,
    nr_open: u64,
    has_cap_sys_resource: bool,
) -> (r: Result<(), i32>)
    requires
        res < RLIM_NLIMITS,
    ensures
        new_cur > new_max ==> r == Err::<(), i32>(EINVAL),
        r.is_ok() ==> (
            spec_valid_rlimit_pair(new_cur, new_max)
            && (new_max <= cur_max || has_cap_sys_resource)
            && (res == RLIMIT_NOFILE ==> (new_cur <= nr_open && new_max <= nr_open))
        ),
{
    if new_cur > new_max {
        return Err(EINVAL);
    }
    if new_max > cur_max && !has_cap_sys_resource {
        return Err(EPERM);
    }
    if res == RLIMIT_NOFILE && (new_cur > nr_open || new_max > nr_open) {
        return Err(EPERM);
    }
    Ok(())
}

// Credential transition invariants (setuid/setreuid/setresuid/setgid/setregid/setresgid/setgroups)

#[verifier::spinoff_prover]
fn cred_fix_caps(prev: &crate::perm::Cred, new: &mut crate::perm::Cred, secbits: u64) -> (clear_amb: bool)
    requires
        spec_cred_cap_wf(*prev),
        old(new).cap_eff == prev.cap_eff,
        old(new).cap_prm == prev.cap_prm,
        old(new).cap_inh == prev.cap_inh,
        old(new).cap_bnd == prev.cap_bnd,
    ensures
        spec_cred_cap_wf(*final(new)),
        final(new).uid == old(new).uid,
        final(new).euid == old(new).euid,
        final(new).suid == old(new).suid,
        final(new).fsuid == old(new).fsuid,
        final(new).gid == old(new).gid,
        final(new).egid == old(new).egid,
        final(new).sgid == old(new).sgid,
        final(new).fsgid == old(new).fsgid,
        final(new).ngroups == old(new).ngroups,
        final(new).groups == old(new).groups,
        final(new).cap_inh == old(new).cap_inh,
        final(new).cap_bnd == old(new).cap_bnd,
        (((secbits & SECBIT_NO_SETUID_FIXUP) == 0u64
            && (prev.uid == 0u32 || prev.euid == 0u32 || prev.suid == 0u32)
            && !(old(new).uid == 0u32 || old(new).euid == 0u32 || old(new).suid == 0u32))
            ==> (clear_amb && ((secbits & SECBIT_KEEP_CAPS) == 0u64 ==> (final(new).cap_prm == 0u64 && final(new).cap_eff == 0u64)))),
        (((secbits & SECBIT_NO_SETUID_FIXUP) == 0u64 && prev.euid == 0u32 && old(new).euid != 0u32 && old(new).fsuid != 0u32) ==> final(new).cap_eff == 0u64),
{
    if (secbits & SECBIT_NO_SETUID_FIXUP) != 0 {
        return false;
    }
    let keepcaps = (secbits & SECBIT_KEEP_CAPS) != 0;
    let was = prev.uid == 0 || prev.euid == 0 || prev.suid == 0;
    let is_root = new.uid == 0 || new.euid == 0 || new.suid == 0;
    let mut clear_amb = false;
    if was && !is_root {
        if !keepcaps {
            new.cap_prm = 0;
            new.cap_eff = 0;
        }
        clear_amb = true;
    }
    proof {
        let e = new.cap_eff;
        let p = new.cap_prm;
        let old_e = prev.cap_eff;
        let old_p = prev.cap_prm;
        assert((e & !p) == 0u64 && (p & !crate::perm::CAP_FULL) == 0u64) by (bit_vector)
            requires
                (old_e & !old_p) == 0u64,
                (old_p & !crate::perm::CAP_FULL) == 0u64,
                (e == 0u64 && p == 0u64) || (e == old_e && p == old_p);
    }
    if prev.euid == 0 && new.euid != 0 {
        new.cap_eff = 0;
        proof {
            let p = new.cap_prm;
            assert((0u64 & !p) == 0u64) by (bit_vector);
        }
    }
    if prev.euid != 0 && new.euid == 0 {
        let p = new.cap_prm;
        new.cap_eff = p;
        proof { assert((p & !p) == 0u64) by (bit_vector); }
    }
    if prev.fsuid == 0 && new.fsuid != 0 {
        let e = new.cap_eff;
        let _p = new.cap_prm;
        let m = crate::perm::CAP_FS_MASK;
        new.cap_eff = e & !m;
        proof {
            assert(((e & !m) & !_p) == 0u64) by (bit_vector)
                requires (e & !_p) == 0u64;
            assert((0u64 & !m) == 0u64) by (bit_vector);
        }
    }
    if prev.fsuid != 0 && new.fsuid == 0 {
        let e = new.cap_eff;
        let p = new.cap_prm;
        let m = crate::perm::CAP_FS_MASK;
        new.cap_eff = e | (p & m);
        proof {
            assert(((e | (p & m)) & !p) == 0u64) by (bit_vector)
                requires (e & !p) == 0u64;
            assert((0u64 | (0u64 & m)) == 0u64) by (bit_vector);
        }
    }
    clear_amb
}

#[verifier::spinoff_prover]
pub fn cred_setuid(prev: &crate::perm::Cred, u: u32, secbits: u64) -> (res: Result<(crate::perm::Cred, bool), i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        res.is_ok() ==> ({
            let (nc, clear_amb) = res.unwrap();
            spec_cred_cap_wf(nc)
                && u != NOCHANGE_ID
                && nc.euid == u
                && nc.fsuid == u
                && (spec_cred_has(*prev, crate::perm::CAP_SETUID) ==> (nc.uid == u && nc.suid == u))
                && (!spec_cred_has(*prev, crate::perm::CAP_SETUID) ==> (
                    (u == prev.uid || u == prev.suid)
                    && nc.uid == prev.uid
                    && nc.suid == prev.suid
                ))
                && (((secbits & SECBIT_NO_SETUID_FIXUP) == 0u64
                    && (prev.uid == 0u32 || prev.euid == 0u32 || prev.suid == 0u32)
                    && !(nc.uid == 0u32 || nc.euid == 0u32 || nc.suid == 0u32))
                    ==> (clear_amb && ((secbits & SECBIT_KEEP_CAPS) == 0u64 ==> (nc.cap_prm == 0u64 && nc.cap_eff == 0u64))))
                && (((secbits & SECBIT_NO_SETUID_FIXUP) == 0u64 && prev.euid == 0u32 && nc.euid != 0u32 && nc.fsuid != 0u32) ==> nc.cap_eff == 0u64)
        }),
        res.is_err() ==> (
            (u == NOCHANGE_ID && match res { Err(e) => e == EINVAL, Ok(_) => false })
            || (u != NOCHANGE_ID && !spec_cred_has(*prev, crate::perm::CAP_SETUID) && u != prev.uid && u != prev.suid && match res { Err(e) => e == EPERM, Ok(_) => false })
        ),
{
    if u == NOCHANGE_ID {
        return Err(EINVAL);
    }
    let mut c = *prev;
    if prev.has(crate::perm::CAP_SETUID) {
        c.uid = u;
        c.euid = u;
        c.suid = u;
    } else if u == prev.uid || u == prev.suid {
        c.euid = u;
    } else {
        return Err(EPERM);
    }
    c.fsuid = c.euid;
    let clear_amb = cred_fix_caps(prev, &mut c, secbits);
    Ok((c, clear_amb))
}

#[verifier::spinoff_prover]
pub fn cred_setreuid(
    prev: &crate::perm::Cred,
    r: u32,
    e: u32,
    secbits: u64,
) -> (res: Result<(crate::perm::Cred, bool), i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        res.is_ok() ==> ({
            let (nc, clear_amb) = res.unwrap();
            spec_cred_cap_wf(nc)
                && nc.fsuid == nc.euid
                && (r == NOCHANGE_ID ==> nc.uid == prev.uid)
                && (r != NOCHANGE_ID ==> nc.uid == r)
                && (e == NOCHANGE_ID ==> nc.euid == prev.euid)
                && (e != NOCHANGE_ID ==> nc.euid == e)
                && (((secbits & SECBIT_NO_SETUID_FIXUP) == 0u64
                    && (prev.uid == 0u32 || prev.euid == 0u32 || prev.suid == 0u32)
                    && !(nc.uid == 0u32 || nc.euid == 0u32 || nc.suid == 0u32))
                    ==> (clear_amb && ((secbits & SECBIT_KEEP_CAPS) == 0u64 ==> (nc.cap_prm == 0u64 && nc.cap_eff == 0u64))))
        }),
        res.is_err() ==> (!spec_cred_has(*prev, crate::perm::CAP_SETUID) && match res { Err(e) => e == EPERM, Ok(_) => false }),
{
    let root = prev.has(crate::perm::CAP_SETUID);
    let old_r = prev.uid;
    if r != NOCHANGE_ID && !root && r != prev.uid && r != prev.euid {
        return Err(EPERM);
    }
    if e != NOCHANGE_ID && !root && e != prev.uid && e != prev.euid && e != prev.suid {
        return Err(EPERM);
    }
    let mut c = *prev;
    if r != NOCHANGE_ID {
        c.uid = r;
    }
    if e != NOCHANGE_ID {
        c.euid = e;
    }
    if r != NOCHANGE_ID || (e != NOCHANGE_ID && e != old_r) {
        c.suid = c.euid;
    }
    c.fsuid = c.euid;
    let clear_amb = cred_fix_caps(prev, &mut c, secbits);
    Ok((c, clear_amb))
}

#[verifier::spinoff_prover]
pub fn cred_setresuid(
    prev: &crate::perm::Cred,
    r: u32,
    e: u32,
    s: u32,
    secbits: u64,
) -> (res: Result<(crate::perm::Cred, bool), i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        res.is_ok() ==> ({
            let (nc, clear_amb) = res.unwrap();
            spec_cred_cap_wf(nc)
                && (((r == NOCHANGE_ID || r == prev.uid)
                    && (e == NOCHANGE_ID || (e == prev.euid && e == prev.fsuid))
                    && (s == NOCHANGE_ID || s == prev.suid)) ==> (nc == *prev && !clear_amb))
                && (!((r == NOCHANGE_ID || r == prev.uid)
                    && (e == NOCHANGE_ID || (e == prev.euid && e == prev.fsuid))
                    && (s == NOCHANGE_ID || s == prev.suid)) ==> nc.fsuid == nc.euid)
                && (r == NOCHANGE_ID ==> nc.uid == prev.uid)
                && (r != NOCHANGE_ID ==> nc.uid == r)
                && (e == NOCHANGE_ID ==> nc.euid == prev.euid)
                && (e != NOCHANGE_ID ==> nc.euid == e)
                && (s == NOCHANGE_ID ==> nc.suid == prev.suid)
                && (s != NOCHANGE_ID ==> nc.suid == s)
                && (!spec_cred_has(*prev, crate::perm::CAP_SETUID) ==> (
                    (r == NOCHANGE_ID || r == prev.uid || r == prev.euid || r == prev.suid)
                    && (e == NOCHANGE_ID || e == prev.uid || e == prev.euid || e == prev.suid)
                    && (s == NOCHANGE_ID || s == prev.uid || s == prev.euid || s == prev.suid)
                ))
                && (((secbits & SECBIT_NO_SETUID_FIXUP) == 0u64
                    && (prev.uid == 0u32 || prev.euid == 0u32 || prev.suid == 0u32)
                    && !(nc.uid == 0u32 || nc.euid == 0u32 || nc.suid == 0u32))
                    ==> (clear_amb && ((secbits & SECBIT_KEEP_CAPS) == 0u64 ==> (nc.cap_prm == 0u64 && nc.cap_eff == 0u64))))
        }),
        res.is_err() ==> (!spec_cred_has(*prev, crate::perm::CAP_SETUID) && match res { Err(e) => e == EPERM, Ok(_) => false }),
{
    // kernel/sys.c: nothing to change (each given ID is already the old one,
    // and a given euid is also the old fsuid) returns 0 untouched.
    if (r == NOCHANGE_ID || r == prev.uid)
        && (e == NOCHANGE_ID || (e == prev.euid && e == prev.fsuid))
        && (s == NOCHANGE_ID || s == prev.suid)
    {
        return Ok((*prev, false));
    }
    if !prev.has(crate::perm::CAP_SETUID) {
        if r != NOCHANGE_ID && r != prev.uid && r != prev.euid && r != prev.suid {
            return Err(EPERM);
        }
        if e != NOCHANGE_ID && e != prev.uid && e != prev.euid && e != prev.suid {
            return Err(EPERM);
        }
        if s != NOCHANGE_ID && s != prev.uid && s != prev.euid && s != prev.suid {
            return Err(EPERM);
        }
    }
    let mut c = *prev;
    if r != NOCHANGE_ID {
        c.uid = r;
    }
    if e != NOCHANGE_ID {
        c.euid = e;
    }
    if s != NOCHANGE_ID {
        c.suid = s;
    }
    c.fsuid = c.euid;
    let clear_amb = cred_fix_caps(prev, &mut c, secbits);
    Ok((c, clear_amb))
}

pub fn cred_setgid(prev: &crate::perm::Cred, g: u32) -> (res: Result<crate::perm::Cred, i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        res.is_ok() ==> ({
            let nc = res.unwrap();
            spec_cred_cap_wf(nc)
                && g != NOCHANGE_ID
                && nc.egid == g
                && nc.fsgid == g
                && nc.cap_eff == prev.cap_eff
                && nc.cap_prm == prev.cap_prm
                && (spec_cred_has(*prev, crate::perm::CAP_SETGID) ==> (nc.gid == g && nc.sgid == g))
                && (!spec_cred_has(*prev, crate::perm::CAP_SETGID) ==> (
                    (g == prev.gid || g == prev.sgid)
                    && nc.gid == prev.gid
                    && nc.sgid == prev.sgid
                ))
        }),
        res.is_err() ==> (
            (g == NOCHANGE_ID && match res { Err(e) => e == EINVAL, Ok(_) => false })
            || (g != NOCHANGE_ID && !spec_cred_has(*prev, crate::perm::CAP_SETGID) && g != prev.gid && g != prev.sgid && match res { Err(e) => e == EPERM, Ok(_) => false })
        ),
{
    if g == NOCHANGE_ID {
        return Err(EINVAL);
    }
    let mut c = *prev;
    if prev.has(crate::perm::CAP_SETGID) {
        c.gid = g;
        c.egid = g;
        c.sgid = g;
    } else if g == prev.gid || g == prev.sgid {
        c.egid = g;
    } else {
        return Err(EPERM);
    }
    c.fsgid = c.egid;
    Ok(c)
}

pub fn cred_setregid(prev: &crate::perm::Cred, r: u32, e: u32) -> (res: Result<crate::perm::Cred, i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        res.is_ok() ==> ({
            let nc = res.unwrap();
            spec_cred_cap_wf(nc)
                && nc.fsgid == nc.egid
                && nc.cap_eff == prev.cap_eff
                && nc.cap_prm == prev.cap_prm
                && (r == NOCHANGE_ID ==> nc.gid == prev.gid)
                && (r != NOCHANGE_ID ==> nc.gid == r)
                && (e == NOCHANGE_ID ==> nc.egid == prev.egid)
                && (e != NOCHANGE_ID ==> nc.egid == e)
        }),
        res.is_err() ==> (!spec_cred_has(*prev, crate::perm::CAP_SETGID) && match res { Err(e) => e == EPERM, Ok(_) => false }),
{
    let root = prev.has(crate::perm::CAP_SETGID);
    let old_r = prev.gid;
    if r != NOCHANGE_ID && !root && r != prev.gid && r != prev.egid {
        return Err(EPERM);
    }
    if e != NOCHANGE_ID && !root && e != prev.gid && e != prev.egid && e != prev.sgid {
        return Err(EPERM);
    }
    let mut c = *prev;
    if r != NOCHANGE_ID {
        c.gid = r;
    }
    if e != NOCHANGE_ID {
        c.egid = e;
    }
    if r != NOCHANGE_ID || (e != NOCHANGE_ID && e != old_r) {
        c.sgid = c.egid;
    }
    c.fsgid = c.egid;
    Ok(c)
}

pub fn cred_setresgid(prev: &crate::perm::Cred, r: u32, e: u32, s: u32) -> (res: Result<crate::perm::Cred, i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        res.is_ok() ==> ({
            let nc = res.unwrap();
            spec_cred_cap_wf(nc)
                && (((r == NOCHANGE_ID || r == prev.gid)
                    && (e == NOCHANGE_ID || (e == prev.egid && e == prev.fsgid))
                    && (s == NOCHANGE_ID || s == prev.sgid)) ==> nc == *prev)
                && (!((r == NOCHANGE_ID || r == prev.gid)
                    && (e == NOCHANGE_ID || (e == prev.egid && e == prev.fsgid))
                    && (s == NOCHANGE_ID || s == prev.sgid)) ==> nc.fsgid == nc.egid)
                && nc.cap_eff == prev.cap_eff
                && nc.cap_prm == prev.cap_prm
                && (r == NOCHANGE_ID ==> nc.gid == prev.gid)
                && (r != NOCHANGE_ID ==> nc.gid == r)
                && (e == NOCHANGE_ID ==> nc.egid == prev.egid)
                && (e != NOCHANGE_ID ==> nc.egid == e)
                && (s == NOCHANGE_ID ==> nc.sgid == prev.sgid)
                && (s != NOCHANGE_ID ==> nc.sgid == s)
                && (!spec_cred_has(*prev, crate::perm::CAP_SETGID) ==> (
                    (r == NOCHANGE_ID || r == prev.gid || r == prev.egid || r == prev.sgid)
                    && (e == NOCHANGE_ID || e == prev.gid || e == prev.egid || e == prev.sgid)
                    && (s == NOCHANGE_ID || s == prev.gid || s == prev.egid || s == prev.sgid)
                ))
        }),
        res.is_err() ==> (!spec_cred_has(*prev, crate::perm::CAP_SETGID) && match res { Err(e) => e == EPERM, Ok(_) => false }),
{
    if (r == NOCHANGE_ID || r == prev.gid)
        && (e == NOCHANGE_ID || (e == prev.egid && e == prev.fsgid))
        && (s == NOCHANGE_ID || s == prev.sgid)
    {
        return Ok(*prev);
    }
    if !prev.has(crate::perm::CAP_SETGID) {
        if r != NOCHANGE_ID && r != prev.gid && r != prev.egid && r != prev.sgid {
            return Err(EPERM);
        }
        if e != NOCHANGE_ID && e != prev.gid && e != prev.egid && e != prev.sgid {
            return Err(EPERM);
        }
        if s != NOCHANGE_ID && s != prev.gid && s != prev.egid && s != prev.sgid {
            return Err(EPERM);
        }
    }
    let mut c = *prev;
    if r != NOCHANGE_ID {
        c.gid = r;
    }
    if e != NOCHANGE_ID {
        c.egid = e;
    }
    if s != NOCHANGE_ID {
        c.sgid = s;
    }
    c.fsgid = c.egid;
    Ok(c)
}

/// Linux's NGROUPS_MAX: setgroups() takes up to this many groups.
pub const LINUX_NGROUPS_MAX: u32 = 65536;

/// setgroups(2)'s checks before it reads the list, in Linux's order:
/// may_setgroups() (EPERM), then `(unsigned)gidsetsize > NGROUPS_MAX` (EINVAL).
pub const fn validate_setgroups_request(cnt: u32, allowed: bool, has_cap: bool) -> (res: Result<(), i32>)
    ensures
        (!allowed || !has_cap) ==> res == Err::<(), i32>(EPERM),
        (allowed && has_cap && cnt > LINUX_NGROUPS_MAX) ==> res == Err::<(), i32>(EINVAL),
        res.is_ok() <==> (allowed && has_cap && cnt <= LINUX_NGROUPS_MAX),
{
    if !allowed || !has_cap {
        Err(EPERM)
    } else if cnt > LINUX_NGROUPS_MAX {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub fn cred_setgroups(
    prev: &crate::perm::Cred,
    list: &[u32],
    setgroups_allowed: bool,
    has_cap_setgid: bool,
) -> (res: Result<crate::perm::Cred, i32>)
    requires
        spec_cred_cap_wf(*prev),
    ensures
        list@.len() > crate::perm::NGROUPS_MAX ==> res == Err::<crate::perm::Cred, i32>(EINVAL),
        (list@.len() <= crate::perm::NGROUPS_MAX && (!setgroups_allowed || !has_cap_setgid))
            ==> res == Err::<crate::perm::Cred, i32>(EPERM),
        res.is_ok() ==> ({
            let nc = res.unwrap();
            spec_cred_cap_wf(nc)
                && nc.ngroups == list@.len()
                && nc.ngroups <= crate::perm::NGROUPS_MAX
                && (forall|i: int| 0 <= i < list@.len() ==> nc.groups[i] == list@[i])
        }),
{
    if list.len() > crate::perm::NGROUPS_MAX {
        return Err(EINVAL);
    }
    if !setgroups_allowed || !has_cap_setgid {
        return Err(EPERM);
    }
    let mut c = *prev;
    c.ngroups = list.len();
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len() <= crate::perm::NGROUPS_MAX,
            c.ngroups == list@.len(),
            c.cap_eff == prev.cap_eff,
            c.cap_prm == prev.cap_prm,
            c.cap_inh == prev.cap_inh,
            c.cap_bnd == prev.cap_bnd,
            forall|k: int| 0 <= k < i ==> c.groups[k] == list@[k],
        decreases list@.len() - i,
    {
        c.groups[i] = list[i];
        i += 1;
    }
    Ok(c)
}

// Byte encoding helpers for statx & sysinfo

fn put_le16(buf: &mut [u8], off: usize, v: u16)
    requires
        off + 2 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
}

fn put_le32(buf: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    #[verifier::truncate]
    let b2 = (v >> 16) as u8;
    #[verifier::truncate]
    let b3 = (v >> 24) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
    buf[off + 2] = b2;
    buf[off + 3] = b3;
}

#[verifier::spinoff_prover]
fn put_le64(buf: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let _len = buf.len();
    let lo64 = v & 0xffff_ffffu64;
    let hi64 = v >> 32u64;
    proof {
        assert(lo64 <= 0xffff_ffffu64 && hi64 <= 0xffff_ffffu64) by (bit_vector)
            requires lo64 == (v & 0xffff_ffffu64), hi64 == (v >> 32u64);
    }
    let lo = lo64 as u32;
    let hi = hi64 as u32;
    put_le32(buf, off, lo);
    put_le32(buf, off + 4, hi);
}

// statx, utimensat, getrandom, prctl, sysinfo validation

pub const fn validate_statx_args(flags: u32, req_mask: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (
            (flags & !(AT_EMPTY_PATH | AT_NO_AUTOMOUNT | AT_SYMLINK_NOFOLLOW | AT_STATX_SYNC_TYPE)) == 0u32
            && (flags & AT_STATX_SYNC_TYPE) != AT_STATX_SYNC_TYPE
            && (req_mask & STATX_RESERVED) == 0u32
        ),
        res.is_ok() ==> res.unwrap() == (flags & (AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & !(AT_EMPTY_PATH | AT_NO_AUTOMOUNT | AT_SYMLINK_NOFOLLOW | AT_STATX_SYNC_TYPE)) != 0
        || (flags & AT_STATX_SYNC_TYPE) == AT_STATX_SYNC_TYPE
    {
        return Err(EINVAL);
    }
    if (req_mask & STATX_RESERVED) != 0 {
        return Err(EINVAL);
    }
    Ok(flags & (AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW))
}

#[verifier::spinoff_prover]
pub fn statx_encode_raw(
    a: &vfs::Attr,
    req_mask: u32,
    is_mount_root: bool,
    is_mem_fs: bool,
    ifl: u64,
    sdev: u32,
    mnt_id: u64,
) -> (b: [u8; STATX_STRUCT_SIZE])
    ensures
        b@.len() == STATX_STRUCT_SIZE,
{
    let mut b = [0u8; STATX_STRUCT_SIZE];
    let mut mask = 0x7ffu32;
    if (req_mask & 0x4000) != 0 {
        mask |= 0x4000;
    } else {
        mask |= 0x1000;
    }
    let supported: u64 = if is_mem_fs { 0x2070 } else { 0x0010_2074 };
    let mut attrs = ifl & (supported & !0x2000);
    if is_mount_root {
        attrs |= 0x2000;
    }
    #[verifier::truncate]
    let mode16 = a.mode as u16;
    put_le32(&mut b, 0, mask);
    put_le32(&mut b, 4, a.blksize);
    put_le64(&mut b, 8, attrs);
    put_le32(&mut b, 16, a.nlink);
    put_le32(&mut b, 20, a.uid);
    put_le32(&mut b, 24, a.gid);
    put_le16(&mut b, 28, mode16);
    put_le64(&mut b, 32, a.ino);
    put_le64(&mut b, 40, a.size);
    put_le64(&mut b, 48, a.blocks);
    put_le64(&mut b, 56, supported);
    put_le64(&mut b, 64, a.atime);
    put_le64(&mut b, 80, a.ctime);
    put_le64(&mut b, 96, a.ctime);
    put_le64(&mut b, 112, a.mtime);
    put_le32(&mut b, 128, vfs::dev_major(a.rdev));
    put_le32(&mut b, 132, vfs::dev_minor(a.rdev));
    put_le32(&mut b, 136, vfs::dev_major(sdev));
    put_le32(&mut b, 140, vfs::dev_minor(sdev));
    put_le64(&mut b, 144, mnt_id);
    b
}

pub const fn validate_utimensat_flags(flags: u32, is_fd_only: bool) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (flags & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH)) == 0u32
            && (!is_fd_only || flags == 0u32)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH)) != 0 {
        return Err(EINVAL);
    }
    if is_fd_only && flags != 0 {
        return Err(EINVAL);
    }
    Ok(())
}

pub open spec fn spec_utime_ns_valid(ns: i64) -> bool {
    ns == UTIME_NOW || ns == UTIME_OMIT || (0i64 <= ns && ns < 1_000_000_000i64)
}

pub const fn validate_utimensat_times(
    at_s: i64,
    at_ns: i64,
    mt_s: i64,
    mt_ns: i64,
    now: u64,
) -> (res: Result<(Option<u64>, Option<u64>, bool, bool), i32>)
    ensures
        res.is_ok() <==> (spec_utime_ns_valid(at_ns) && spec_utime_ns_valid(mt_ns)),
        res.is_ok() ==> ({
            let (at, mt, now_only, both_omit) = res.unwrap();
            (at.is_none() <==> at_ns == UTIME_OMIT)
                && (mt.is_none() <==> mt_ns == UTIME_OMIT)
                && (both_omit <==> (at_ns == UTIME_OMIT && mt_ns == UTIME_OMIT))
                && (both_omit ==> (at.is_none() && mt.is_none() && now_only))
                && (now_only <==> ((at_ns == UTIME_NOW || at_ns == UTIME_OMIT) && (mt_ns == UTIME_NOW || mt_ns == UTIME_OMIT)))
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if at_ns != UTIME_NOW && at_ns != UTIME_OMIT && (at_ns < 0 || at_ns >= 1_000_000_000) {
        return Err(EINVAL);
    }
    if mt_ns != UTIME_NOW && mt_ns != UTIME_OMIT && (mt_ns < 0 || mt_ns >= 1_000_000_000) {
        return Err(EINVAL);
    }
    let at = if at_ns == UTIME_OMIT {
        None
    } else if at_ns == UTIME_NOW {
        Some(now)
    } else {
        Some(at_s as u64)
    };
    let mt = if mt_ns == UTIME_OMIT {
        None
    } else if mt_ns == UTIME_NOW {
        Some(now)
    } else {
        Some(mt_s as u64)
    };
    let now_only = (at_ns == UTIME_NOW || at_ns == UTIME_OMIT)
        && (mt_ns == UTIME_NOW || mt_ns == UTIME_OMIT);
    let both_omit = at_ns == UTIME_OMIT && mt_ns == UTIME_OMIT;
    Ok((at, mt, now_only, both_omit))
}

pub const fn validate_getrandom_args(count: usize, flags: u32) -> (res: Result<usize, i32>)
    ensures
        (flags & !(GRND_NONBLOCK | GRND_RANDOM | GRND_INSECURE)) != 0u32
            <==> res.is_err(),
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res.is_ok() ==> (
            res.unwrap() <= count
            && res.unwrap() <= MAX_IO
            && res.unwrap() <= SSIZE_MAX
        ),
{
    if (flags & !(GRND_NONBLOCK | GRND_RANDOM | GRND_INSECURE)) != 0 {
        return Err(EINVAL);
    }
    let take = if count <= MAX_IO { count } else { MAX_IO };
    Ok(take)
}

pub const fn validate_prctl_pdeathsig(sig: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> sig <= 64u64,
        res.is_ok() ==> res.unwrap() == sig,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sig > 64 { Err(EINVAL) } else { Ok(sig) }
}

pub const fn validate_prctl_bool_flag(v: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> v <= 1u64,
        res.is_ok() ==> res.unwrap() == v,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if v > 1 { Err(EINVAL) } else { Ok(v) }
}

#[verifier::spinoff_prover]
pub const fn prctl_dumpable_encode(v: u64) -> (stored: u64)
    requires
        v <= 1u64,
    ensures
        stored <= 1u64,
        (stored ^ 1u64) == v,
{
    let stored = v ^ 1u64;
    proof {
        assert(v <= 1u64 ==> ((v ^ 1u64) <= 1u64 && ((v ^ 1u64) ^ 1u64) == v)) by (bit_vector);
    }
    stored
}

pub const fn prctl_dumpable_decode(stored: u64) -> (v: u64) {
    stored ^ 1u64
}

pub const fn validate_prctl_cap(cap: u64) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> cap <= (crate::perm::CAP_LAST_CAP as u64),
        res.is_ok() ==> (
            res.unwrap() == (cap as u32)
            && res.unwrap() <= crate::perm::CAP_LAST_CAP
            && (res.unwrap() as u64) < 64u64
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if cap > (crate::perm::CAP_LAST_CAP as u64) {
        Err(EINVAL)
    } else {
        Ok(cap as u32)
    }
}

pub const fn validate_prctl_no_new_privs(
    is_set: bool,
    arg2: u64,
    arg3: u64,
    arg4: u64,
    arg5: u64,
) -> (res: Result<(), i32>)
    ensures
        is_set ==> (res.is_ok() <==> (arg2 == 1u64 && arg3 == 0u64 && arg4 == 0u64 && arg5 == 0u64)),
        !is_set ==> (res.is_ok() <==> (arg2 == 0u64 && arg3 == 0u64 && arg4 == 0u64 && arg5 == 0u64)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let expected = if is_set { 1u64 } else { 0u64 };
    if arg2 != expected || arg3 != 0 || arg4 != 0 || arg5 != 0 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

#[verifier::spinoff_prover]
pub const fn prctl_set_keepcaps(cur_secbits: u64, arg: u64) -> (res: Result<u64, i32>)
    ensures
        arg > 1u64 ==> res == Err::<u64, i32>(EINVAL),
        (arg <= 1u64 && (cur_secbits & SECBIT_KEEP_CAPS_LOCKED) != 0u64) ==> res == Err::<u64, i32>(EPERM),
        res.is_ok() ==> (
            (arg == 0u64 ==> res.unwrap() == (cur_secbits & !SECBIT_KEEP_CAPS))
            && (arg != 0u64 ==> res.unwrap() == (cur_secbits | SECBIT_KEEP_CAPS))
        ),
{
    let v = match validate_prctl_bool_flag(arg) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if (cur_secbits & SECBIT_KEEP_CAPS_LOCKED) != 0u64 {
        return Err(EPERM);
    }
    if v != 0u64 {
        Ok(cur_secbits | SECBIT_KEEP_CAPS)
    } else {
        Ok(cur_secbits & !SECBIT_KEEP_CAPS)
    }
}

pub const fn prctl_get_keepcaps(cur_secbits: u64) -> (v: u64)
    ensures
        v == 0u64 || v == 1u64,
        v == 1u64 <==> (cur_secbits & SECBIT_KEEP_CAPS) != 0u64,
{
    if (cur_secbits & SECBIT_KEEP_CAPS) != 0u64 { 1u64 } else { 0u64 }
}

pub fn vdso_coarse_pair_to_ns(buf: &[u8; 16]) -> (ns: u64)
{
    let sec = (buf[0] as u64)
        | ((buf[1] as u64) << 8u64)
        | ((buf[2] as u64) << 16u64)
        | ((buf[3] as u64) << 24u64)
        | ((buf[4] as u64) << 32u64)
        | ((buf[5] as u64) << 40u64)
        | ((buf[6] as u64) << 48u64)
        | ((buf[7] as u64) << 56u64);
    let nsec = (buf[8] as u64)
        | ((buf[9] as u64) << 8u64)
        | ((buf[10] as u64) << 16u64)
        | ((buf[11] as u64) << 24u64)
        | ((buf[12] as u64) << 32u64)
        | ((buf[13] as u64) << 40u64)
        | ((buf[14] as u64) << 48u64)
        | ((buf[15] as u64) << 56u64);
    sec.saturating_mul(1_000_000_000u64).saturating_add(nsec)
}

#[verifier::spinoff_prover]
pub const fn validate_prctl_cap_ambient(
    subop: u64,
    cap: u64,
    arg4: u64,
    arg5: u64,
    cap_prm: u64,
    cap_inh: u64,
    cur_amb: u64,
    secbits: u64,
) -> (res: Result<(i64, Option<u64>), i32>)
    requires
        (cur_amb & !(cap_prm & cap_inh)) == 0u64,
    ensures
        (arg4 != 0u64 || arg5 != 0u64) ==> res == Err::<(i64, Option<u64>), i32>(EINVAL),
        res.is_ok() && res.unwrap().1.is_some() ==> (
            (res.unwrap().1.unwrap() & !(cap_prm & cap_inh)) == 0u64
        ),
{
    if arg4 != 0 || arg5 != 0 {
        return Err(EINVAL);
    }
    if subop == PR_CAP_AMBIENT_IS_SET {
        let c = match validate_prctl_cap(cap) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let bit = ((cur_amb >> c) & 1u64) as i64;
        return Ok((bit, None));
    }
    if subop == PR_CAP_AMBIENT_RAISE {
        let c = match validate_prctl_cap(cap) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        if (secbits & SECBIT_NO_CAP_AMBIENT_RAISE) != 0u64 {
            return Err(EPERM);
        }
        let mask = 1u64 << c;
        if ((cap_prm & cap_inh) & mask) == 0 {
            return Err(EPERM);
        }
        let next = cur_amb | mask;
        proof {
            assert(((cur_amb | mask) & !(cap_prm & cap_inh)) == 0u64) by (bit_vector)
                requires
                    (cur_amb & !(cap_prm & cap_inh)) == 0u64,
                    ((cap_prm & cap_inh) & mask) != 0u64,
                    mask == (1u64 << (c as u64)),
                    c <= 40u32;
        }
        return Ok((0, Some(next)));
    }
    if subop == PR_CAP_AMBIENT_LOWER {
        let c = match validate_prctl_cap(cap) {
            Ok(c) => c,
            Err(e) => return Err(e),
        };
        let mask = 1u64 << c;
        let next = cur_amb & !mask;
        proof {
            assert(((cur_amb & !mask) & !(cap_prm & cap_inh)) == 0u64) by (bit_vector)
                requires (cur_amb & !(cap_prm & cap_inh)) == 0u64;
        }
        return Ok((0, Some(next)));
    }
    if subop == PR_CAP_AMBIENT_CLEAR_ALL {
        if cap != 0 {
            return Err(EINVAL);
        }
        proof {
            assert((0u64 & !(cap_prm & cap_inh)) == 0u64) by (bit_vector);
        }
        return Ok((0, Some(0u64)));
    }
    Err(EINVAL)
}

pub fn sysinfo_encode_raw(
    uptime: u64,
    total_kb: usize,
    free_kb: usize,
    nr_procs: usize,
) -> (raw: [u8; SYSINFO_STRUCT_SIZE])
    ensures
        raw@.len() == SYSINFO_STRUCT_SIZE,
{
    let totalram = (total_kb as u64).saturating_mul(1024);
    let freeram = (free_kb as u64).saturating_mul(1024);
    let procs: u16 = if nr_procs <= (u16::MAX as usize) {
        nr_procs as u16
    } else {
        u16::MAX
    };
    let mut raw = [0u8; SYSINFO_STRUCT_SIZE];
    put_le64(&mut raw, 0, uptime);
    put_le64(&mut raw, 32, totalram);
    put_le64(&mut raw, 40, freeram);
    put_le16(&mut raw, 80, procs);
    put_le32(&mut raw, 104, 1u32);
    raw
}

// ---- Named Exit Theorem: user-boundary, capability-gate, and dispatch contracts ----

pub open spec fn spec_user_ptr_range_ok(addr: u64, len: usize) -> bool {
    let ua = crate::uaccess::spec_untagged_user_va(addr);
    ua < crate::uaccess::USER_TOP
        && (ua as int) + (len as int) <= (crate::uaccess::USER_TOP as int)
}

pub open spec fn spec_cap_gate(allowed: bool) -> Result<(), i32> {
    if allowed {
        Ok(())
    } else {
        Err(EPERM)
    }
}

pub open spec fn spec_abi_ret_bounded(ret: i64) -> bool {
    ret >= 0i64 || spec_is_err_ret(ret)
}

pub proof fn lemma_user_ptr_range_eq_uaccess(addr: u64, len: usize)
    ensures
        spec_user_ptr_range_ok(addr, len) <==> spec_access_ok(addr, len),
        spec_user_ptr_range_ok(addr, len) ==> (
            crate::uaccess::spec_untagged_user_va(addr) < crate::uaccess::USER_TOP
                && (crate::uaccess::spec_untagged_user_va(addr) as int) + (len as int) <= (crate::uaccess::USER_TOP as int)
        ),
{
}

pub fn require_user_range(addr: u64, len: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_user_ptr_range_ok(addr, len),
        res.is_ok() ==> spec_access_ok(addr, len),
        res.is_ok() ==> (
            crate::uaccess::spec_untagged_user_va(addr) < crate::uaccess::USER_TOP
                && ((crate::uaccess::spec_untagged_user_va(addr) as u64) + (len as u64) <= crate::uaccess::USER_TOP)
        ),
        res.is_err() ==> res.unwrap_err() == EFAULT,
{
    let ua = crate::uaccess::untagged_user_va(addr);
    if ua >= crate::uaccess::USER_TOP {
        return Err(EFAULT);
    }
    let end = match ua.checked_add(len as u64) {
        Some(e) => e,
        None => return Err(EFAULT),
    };
    if end > crate::uaccess::USER_TOP || !crate::uaccess::access_ok(addr, len) {
        return Err(EFAULT);
    }
    Ok(())
}

pub fn check_nonzero_user_range(addr: u64, len: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (addr != 0u64 && spec_user_ptr_range_ok(addr, len)),
        res.is_ok() ==> spec_access_ok(addr, len),
        res.is_ok() ==> (
            crate::uaccess::spec_untagged_user_va(addr) < crate::uaccess::USER_TOP
                && ((crate::uaccess::spec_untagged_user_va(addr) as u64) + (len as u64) <= crate::uaccess::USER_TOP)
        ),
        res.is_err() ==> res.unwrap_err() == EFAULT,
{
    if addr == 0 {
        return Err(EFAULT);
    }
    require_user_range(addr, len)
}

pub fn require_cap(allowed: bool) -> (res: Result<(), i32>)
    ensures
        res == spec_cap_gate(allowed),
        !allowed <==> res == Err::<(), i32>(EPERM),
        res.is_ok() <==> allowed,
{
    if allowed {
        Ok(())
    } else {
        Err(EPERM)
    }
}

pub open spec fn spec_sanitize_syscall_res(r: R) -> R {
    match r {
        Ok(v) => Ok(v),
        Err(e) => if 1i32 <= e && e <= MAX_ERRNO { Err(e) } else { Err(EINVAL) },
    }
}

#[verifier::spinoff_prover]
pub const fn sanitize_syscall_res(r: R) -> (norm: R)
    ensures
        norm == spec_sanitize_syscall_res(r),
        norm.is_ok() ==> norm == r,
        norm.is_err() ==> spec_valid_errno(norm.unwrap_err()),
        (r.is_err() && spec_valid_errno(r.unwrap_err())) ==> norm == r,
{
    match r {
        Ok(v) => Ok(v),
        Err(e) => {
            if e >= 1 && e <= MAX_ERRNO {
                Err(e)
            } else {
                Err(EINVAL)
            }
        }
    }
}

fn dispatch_enosys(nr: usize) -> (res: R)
    ensures
        res == Err::<i64, i32>(ENOSYS),
        spec_valid_errno(ENOSYS),
        spec_encode_syscall_ret(res) == spec_encode_errno_u64(ENOSYS),
        (spec_encode_syscall_ret(res) as i64) == -(ENOSYS as i64),
        spec_is_err_ret(spec_encode_syscall_ret(res) as i64),
{
    if let Some(slot) = syscall_enosys_slot(nr) {
        inc_enosys(slot);
    }
    proof {
        let ghost e: i32 = ENOSYS;
        let ghost x0 = spec_encode_errno_u64(e);
        assert((e >= 1 && e <= 4095) ==> (
            x0 >= ((-4095i64) as u64)
            && (x0 as i64) == -(e as i64)
        )) by (bit_vector)
            requires e == ENOSYS && x0 == ((-(e as i64)) as u64);
        lemma_err_u64_bounds(x0);
    }
    Err(ENOSYS)
}

/// AT_VECTOR_SIZE on arm64: the words of mm->saved_auxv.
const PRCTL_AUXV_WORDS: usize = 54;

/// validate_prctl_map_addr(): start_code, end_code, start_data, end_data,
/// start_brk, brk, start_stack, arg_start, arg_end, env_start and env_end each
/// in [mmap_min_addr, TASK_SIZE), and the pairs in order. RLIMIT_DATA is not
/// checked: nothing here limits the data size.
fn prctl_mm_map_ok(v: &[u64], min_addr: u64) -> (ok: bool)
    requires
        v@.len() == 11,
    ensures
        ok ==> (v@[0] < v@[1] && v@[2] <= v@[3] && v@[4] <= v@[5] && v@[7] <= v@[8] && v@[9] <= v@[10]),
        ok ==> forall|i: int| 0 <= i < 11 ==> (#[trigger] v@[i] < crate::usermm::TASK_SIZE && v@[i] >= min_addr),
{
    let mut i: usize = 0;
    while i < 11
        invariant
            i <= 11,
            v@.len() == 11,
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j] < crate::usermm::TASK_SIZE && v@[j] >= min_addr),
        decreases 11 - i,
    {
        if v[i] >= crate::usermm::TASK_SIZE || v[i] < min_addr {
            return false;
        }
        i += 1;
    }
    v[0] < v[1] && v[2] <= v[3] && v[4] <= v[5] && v[7] <= v[8] && v[9] <= v[10]
}

/// The vector PR_SET_MM_AUXV and PR_SET_MM_MAP install: `len` bytes from the
/// caller, the rest zero, the last pair AT_NULL.
fn prctl_read_auxv(ptr: u64, len: usize) -> (r: Result<Vec<u64>, i32>)
    requires
        len <= PRCTL_AUXV_WORDS * 8,
    ensures
        r.is_ok() ==> (r.unwrap()@.len() == PRCTL_AUXV_WORDS
            && r.unwrap()@[PRCTL_AUXV_WORDS - 2] == 0 && r.unwrap()@[PRCTL_AUXV_WORDS - 1] == 0),
        r.is_err() ==> r.unwrap_err() == EFAULT,
{
    let mut got = vfs::vops::vec_zeroed(len);
    if len > 0 && copy_from_user(got.as_mut_slice(), ptr).is_err() {
        return Err(EFAULT);
    }
    let mut raw: Vec<u8> = Vec::with_capacity(PRCTL_AUXV_WORDS * 8);
    let mut bi: usize = 0;
    while bi < PRCTL_AUXV_WORDS * 8
        invariant
            bi <= PRCTL_AUXV_WORDS * 8,
            raw@.len() == bi,
        decreases PRCTL_AUXV_WORDS * 8 - bi,
    {
        raw.push(if bi < got.len() { got[bi] } else { 0u8 });
        bi += 1;
    }
    let mut out: Vec<u64> = Vec::with_capacity(PRCTL_AUXV_WORDS);
    let mut i: usize = 0;
    while i < PRCTL_AUXV_WORDS - 2
        invariant
            i <= PRCTL_AUXV_WORDS - 2,
            out@.len() == i,
            raw@.len() == PRCTL_AUXV_WORDS * 8,
        decreases PRCTL_AUXV_WORDS - 2 - i,
    {
        out.push(read_u64_le_at(&raw, i * 8));
        i += 1;
    }
    out.push(0);
    out.push(0);
    Ok(out)
}

fn read_u64_le_at(b: &[u8], off: usize) -> (v: u64)
    requires off + 8 <= b@.len(),
{
    vfs::vops::u64_from_le([
        b[off], b[off + 1], b[off + 2], b[off + 3],
        b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

fn read_i64_le_at(b: &[u8], off: usize) -> (v: i64)
    requires off + 8 <= b@.len(),
{
    vfs::vops::i64_from_le([
        b[off], b[off + 1], b[off + 2], b[off + 3],
        b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

fn read_u32_le_at(b: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= b@.len(),
{
    vfs::vops::u32_from_le([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn read_i32_le_at(b: &[u8], off: usize) -> (v: i32)
    requires off + 4 <= b@.len(),
{
    vfs::vops::i32_from_le([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn read_u16_le_at(b: &[u8], off: usize) -> (v: u16)
    requires off + 2 <= b@.len(),
{
    vfs::vops::u16_from_le([b[off], b[off + 1]])
}

fn div_rem_euclid_1e9(x: i128) -> (r: (i64, i64))
    ensures
        0 <= r.1 < 1_000_000_000,
        i64::MIN <= x <= i64::MAX ==> x == r.0 * 1_000_000_000 + r.1,
{
    let mut q = x / 1_000_000_000i128;
    let mut r = x % 1_000_000_000i128;
    if r < 0 {
        q -= 1;
        r += 1_000_000_000i128;
    }
    (q as i64, r as i64)
}

fn bytes_to_lossy_string(b: &[u8]) -> String {
    match vfs::vops::bytes_slice_to_utf8_string(b) {
        Ok(s) => s,
        Err(_) => {
            let mut out = String::new();
            let mut i: usize = 0;
            while i < b.len()
                decreases b.len() - i,
            {
                let c = b[i];
                if c < 0x80u8 {
                    out.push(c as char);
                } else {
                    out.push('?');
                }
                i += 1;
            }
            out
        }
    }
}

fn kcmp_ord(a: u64, b: u64) -> (r: i64)
    ensures
        (r == 0) <==> (a == b),
        (r == 1) <==> (a < b),
        (r == 2) <==> (a > b),
{
    if a == b { 0 } else if a < b { 1 } else { 2 }
}

fn clamp_u64(v: u64, lo: u64, hi: u64) -> (r: u64)
    ensures
        lo <= hi ==> lo <= r && r <= hi,
        lo <= v && v <= hi ==> r == v,
{
    if v < lo { lo } else if v > hi { hi } else { v }
}

fn clamp_i32(v: i32, lo: i32, hi: i32) -> (r: i32)
    requires lo <= hi,
    ensures lo <= r <= hi,
{
    if v < lo { lo } else if v > hi { hi } else { v }
}

#[verifier::spinoff_prover]
fn sanitize_cred_caps(prev: &crate::perm::Cred) -> (out: crate::perm::Cred)
    ensures
        spec_cred_cap_wf(out),
        out.uid == prev.uid && out.euid == prev.euid && out.suid == prev.suid && out.fsuid == prev.fsuid,
        out.gid == prev.gid && out.egid == prev.egid && out.sgid == prev.sgid && out.fsgid == prev.fsgid,
        out.userns == prev.userns,
        out.ngroups == prev.ngroups,
        out.groups == prev.groups,
{
    let mut c = *prev;
    c.cap_bnd &= crate::perm::CAP_FULL;
    c.cap_inh &= crate::perm::CAP_FULL;
    c.cap_prm &= crate::perm::CAP_FULL;
    c.cap_eff &= c.cap_prm;
    proof {
        let pb = prev.cap_bnd;
        let pi = prev.cap_inh;
        let pp = prev.cap_prm;
        let pe = prev.cap_eff;
        let cb = c.cap_bnd;
        let ci = c.cap_inh;
        let cp = c.cap_prm;
        let ce = c.cap_eff;
        let cf = crate::perm::CAP_FULL;
        assert(
            (ce & !cp) == 0u64
                && (cp & !cf) == 0u64
                && (ci & !cf) == 0u64
                && (cb & !cf) == 0u64
        ) by (bit_vector)
            requires
                cb == (pb & cf),
                ci == (pi & cf),
                cp == (pp & cf),
                ce == (pe & cp);
    }
    c
}

pub(crate) const O_DSYNC: u32 = 0o10000;
pub(crate) const O_SYNC: u32 = 0o4010000;

const fn enosys_8() -> [AtomicU32Cell; 8] {
    [
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
        AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0), AtomicU32Cell::new(0),
    ]
}

const fn enosys_64() -> [[AtomicU32Cell; 8]; 8] {
    [
        enosys_8(), enosys_8(), enosys_8(), enosys_8(),
        enosys_8(), enosys_8(), enosys_8(), enosys_8(),
    ]
}

const fn enosys_512() -> [[[AtomicU32Cell; 8]; 8]; 8] {
    [
        enosys_64(), enosys_64(), enosys_64(), enosys_64(),
        enosys_64(), enosys_64(), enosys_64(), enosys_64(),
    ]
}

exec static ENOSYS_COUNT: [[[AtomicU32Cell; 8]; 8]; 8] = enosys_512();

fn inc_enosys(idx: usize)
    requires idx < NR_SYSCALLS,
{
    ENOSYS_COUNT[idx / 64][(idx % 64) / 8][idx % 8].fetch_add(1);
}

fn load_enosys(idx: usize) -> u32
    requires idx < NR_SYSCALLS,
{
    ENOSYS_COUNT[idx / 64][(idx % 64) / 8][idx % 8].load()
}

exec static PPOLL_BUF_CLASS: LockClass = LockClass::new("ppoll_buf");
pub(crate) exec static TMPFILE_EXCL_CLASS: LockClass = LockClass::new("tmpfile_excl");
pub(crate) exec static TMPFILE_EXCL: SpinLock<BTreeSet<(usize, u64)>> = SpinLock::new(&TMPFILE_EXCL_CLASS, BTreeSet::new());
pub(crate) exec static TMPFILE_EXCL_ACTIVE: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);

pub(crate) fn is_tmpfile_excl(key: (usize, u64)) -> bool {
    if !TMPFILE_EXCL_ACTIVE.load_relaxed() { return false; }
    let g = TMPFILE_EXCL.lock_irqsave();
    if g.is_empty() { return false; }
    g.contains(&key)
}

pub(crate) fn rlimit_nofile() -> (r: usize)
    ensures r <= NOFILE_MAX_CAP,
{
    let v = syscall_rlimit_nofile_cap(sched::current_rlimit_nofile_fast());
    if v <= NOFILE_MAX_CAP { v } else { NOFILE_MAX_CAP }
}

pub(crate) fn ns() -> Arc<Vfs> { crate::storage::ns() }
pub(crate) fn efault<T>(_: T) -> i32 { EFAULT }
pub fn read_cstr_pub(p: u64) -> Result<String, i32> { read_cstr(p, PATH_MAX) }

pub fn files() -> Result<Shared<process::FilesTable>, i32> {
    if let Some(f) = sched::current_files_fast() {
        return Ok(f);
    }
    if let Some(th) = current_thread() {
        return Ok(process::thread_files(&th));
    }
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EBADF),
    };
    let f = p.files.lock().clone();
    Ok(f)
}
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn file(fd: i32) -> Result<Shared<File>, i32> {
    if let Some(res) = sched::current_file_fast(fd) {
        return res;
    }
    files()?.get_fd(fd)
}

pub(crate) fn install_with_proc(p: &process::Process, f: Shared<File>, cloexec: bool) -> R {
    let t = p.files.lock().clone();
    match t.alloc_for_proc(p, 0, Fd { file: f, cloexec }) {
        Ok(x) => Ok(x as i64),
        Err(e) => Err(e),
    }
}

pub(crate) fn install(f: Shared<File>, cloexec: bool) -> R {
    if let Some(th) = current_thread() {
        let t = process::thread_files(&th);
        return match t.alloc_for_proc(&th.process, 0, Fd { file: f, cloexec }) {
            Ok(x) => Ok(x as i64),
            Err(e) => Err(e),
        };
    }
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EBADF),
    };
    install_with_proc(&p, f, cloexec)
}

pub(crate) fn install_fast(f: Shared<File>, cloexec: bool) -> R {
    if let Some(t) = sched::current_files_fast() {
        return match t.alloc(0, Fd { file: f, cloexec }) {
            Ok(x) => Ok(x as i64),
            Err(e) => Err(e),
        };
    }
    install(f, cloexec)
}

/// The directory a *at() call's relative path starts from.
pub(crate) fn base(dirfd: i32) -> Result<Loc, i32> {
    if dirfd == AT_FDCWD {
        let p = match current_process() {
            Some(x) => x,
            None => return Err(EBADF),
        };
        let fs = p.fs.lock_irqsave();
        if fs.failfs_cwd {
            return Err(EOPNOTSUPP);
        }
        return Ok(fs.cwd);
    }
    let f = file(dirfd)?;
    match f.loc() {
        Some((_, l)) => Ok(l),
        None => Err(ENOTDIR),
    }
}

pub(crate) fn base_for(dirfd: i32, path: &str) -> Result<Loc, i32> {
    if vfs::vops::str_starts_with(path, "/") {
        let p = match current_process() {
            Some(x) => x,
            None => return Err(EBADF),
        };
        let fs = p.fs.lock_irqsave();
        if fs.failfs_root {
            return Err(EOPNOTSUPP);
        }
        return Ok(fs.root);
    }
    base(dirfd)
}

pub(crate) fn path_arg(p: u64) -> (res: Result<String, i32>)
    ensures
        (crate::uaccess::spec_untagged_user_va(p) == 0u64
            || crate::uaccess::spec_untagged_user_va(p) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    let s = read_cstr(p, PATH_MAX)?;
    if s.is_empty() { return Err(ENOENT); }
    Ok(s)
}

/// clone3(2): struct clone_args onto clone().
fn sys_clone3(regs: &mut PtRegs, args: u64, size: usize) -> R {
    const KSIZE: usize = 88;
    validate_clone3_size(size)?;
    require_user_range(args, size)?;
    let mut raw = [0u8; 88];
    let take = if size < KSIZE { size } else { KSIZE };
    match copy_from_user(&mut raw[..take], args) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    if size > KSIZE {
        let mut tail = vfs::vops::vec_zeroed(size - KSIZE);
        match copy_from_user(&mut tail, args + KSIZE as u64) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        let mut ti: usize = 0;
        while ti < tail.len()
            decreases tail.len() - ti,
        {
            if tail[ti] != 0 { return Err(E2BIG); }
            ti += 1;
        }
    }
    let flags = read_u64_le_at(&raw, 0);
    let pidfd = read_u64_le_at(&raw, 8);
    let child_tid = read_u64_le_at(&raw, 16);
    let parent_tid = read_u64_le_at(&raw, 24);
    let exit_signal = read_u64_le_at(&raw, 32);
    let stack = read_u64_le_at(&raw, 40);
    let stack_size = read_u64_le_at(&raw, 48);
    let tls = read_u64_le_at(&raw, 56);
    let set_tid = read_u64_le_at(&raw, 64);
    let set_tid_size = read_u64_le_at(&raw, 72);
    let cg_raw = read_u64_le_at(&raw, 80);
    let sp = validate_clone3_args(flags, exit_signal, stack, stack_size, set_tid, set_tid_size, size)?;
    // copy_clone_args_from_user() reads every set_tid entry; alloc_pid() takes
    // none below 1 (the upper bound is checked per namespace).
    let mut req_tids: Vec<u32> = Vec::new();
    if set_tid_size > 0 {
        let old = crate::nsproxy::current();
        let cap_cr = crate::nsproxy::ns_capable(&old.user, crate::perm::CAP_CHECKPOINT_RESTORE);
        let cap_admin = crate::nsproxy::ns_capable(&old.user, crate::perm::CAP_SYS_ADMIN);
        let mut si: u64 = 0;
        while si < set_tid_size && si < 32
            decreases 32u64 - si,
        {
            let addr = match set_tid.checked_add(si * 4) { Some(a) => a, None => return Err(EFAULT) };
            let t: i32 = match read_val(addr) {
                Ok(v) => v,
                Err(e) => return Err(efault(e)),
            };
            if t <= 0 {
                return Err(EINVAL);
            }
            req_tids.push(t as u32);
            si += 1;
        }
        require_cap(cap_cr || cap_admin)?;
    }
    let target_cg = if flags & ABI_CLONE_INTO_CGROUP != 0 {
        let cg_fd = cg_raw as i32;
        let f = file(cg_fd)?;
        let (v, l) = match f.loc() {
            Some(x) => x,
            None => return Err(EBADF),
        };
        if !vfs::vops::str_eq(v.fs(l).name(), "cgroup2") { return Err(EBADF); }
        match crate::cgroup::cgroup_of_ino(l.ino) {
            Some(c) => {
                crate::cgroup::check_cgroup_clone_perm(c)?;
                Some(c)
            }
            None => return Err(EBADF),
        }
    } else {
        None
    };
    if flags & ABI_CLONE_PIDFD != 0 {
        let _v: i32 = match read_val(pidfd) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
    }
    let tid = process::clone_into_tid(regs, (flags & !(ABI_CLONE_CLEAR_SIGHAND | ABI_CLONE_INTO_CGROUP | ABI_CLONE_PIDFD | ABI_CLONE_NEWTIME)) | exit_signal, sp, parent_tid, tls, child_tid, target_cg, req_tids, flags & ABI_CLONE_CLEAR_SIGHAND != 0, flags & ABI_CLONE_NEWTIME != 0)?;
    if flags & ABI_CLONE_PIDFD != 0 {
        let pfd = crate::anon::alloc_pidfd_for(tid)?;
        match write_val(pidfd, &pfd) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    if (flags & ABI_CLONE_UNTRACED) == 0 {
        let cvpid = crate::nsproxy::vpid_for_current(tid) as u64;
        if flags & ABI_CLONE_VFORK != 0 {
            crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_VFORK_DONE, cvpid, Some(regs));
        } else if flags & ABI_CLONE_THREAD != 0 || exit_signal != 17 {
            crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_CLONE, cvpid, Some(regs));
        } else {
            crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_FORK, cvpid, Some(regs));
        }
    }
    Ok(tid as i64)
}

// ---- adjtimex (kernel/time/ntp.c) ---------------------------------------------------------

fn sys_adjtimex(clock: u32, tx: u64) -> R {
    if clock != 0 { return Err(if clock <= 11 { EOPNOTSUPP } else { EINVAL }); }
    require_user_range(tx, 208)?;
    let mut t = [0u8; 208];
    match copy_from_user(&mut t, tx) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    let modes = read_u32_le_at(&t, 0);
    let a1 = read_i64_le_at(&t, 8);
    let a2 = read_i64_le_at(&t, 16);
    let a3 = read_i64_le_at(&t, 24);
    let a4 = read_i64_le_at(&t, 32);
    let a5 = read_i32_le_at(&t, 40);
    let a6 = read_i64_le_at(&t, 48);
    let a7 = read_i64_le_at(&t, 88);
    let a8 = read_i64_le_at(&t, 48) as i32;
    let a9 = read_i64_le_at(&t, 72);
    let a10 = read_i64_le_at(&t, 80);
    let (v, state, now) = crate::time::adjtimex_apply(
        modes, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
    )?;
    put_le64(&mut t, 8, v[0] as u64);
    put_le64(&mut t, 16, v[1] as u64);
    put_le64(&mut t, 24, v[2] as u64);
    put_le64(&mut t, 32, v[3] as u64);
    put_le32(&mut t, 40, v[4] as i32 as u32);
    put_le64(&mut t, 48, v[5] as u64);
    put_le64(&mut t, 56, 1u64);
    put_le64(&mut t, 64, 32_768_000u64);
    let sub = if v[4] & 0x2000 != 0 { (now % 1_000_000_000) as i64 } else { ((now % 1_000_000_000) / 1000) as i64 };
    put_le64(&mut t, 72, ((now / 1_000_000_000) as i64) as u64);
    put_le64(&mut t, 80, sub as u64);
    put_le64(&mut t, 88, v[6] as u64);
    put_le32(&mut t, 160, v[7] as i32 as u32);
    match copy_to_user(tx, &t) {
        Ok(_) => Ok(state as i64),
        Err(e) => Err(efault(e)),
    }
}

fn sys_kcmp(pid1: u32, pid2: u32, ty: u32, idx1: u64, idx2: u64) -> R {
    if ty > 6 { return Err(EINVAL); }
    let pns = crate::nsproxy::current().pid;
    let p1 = match pns.host_of(pid1) {
        Some(hp) => match process::find_process(hp) {
            Some(p) => p,
            None => return Err(ESRCH),
        },
        None => return Err(ESRCH),
    };
    let p2 = match pns.host_of(pid2) {
        Some(hp) => match process::find_process(hp) {
            Some(p) => p,
            None => return Err(ESRCH),
        },
        None => return Err(ESRCH),
    };
    let c = crate::perm::current();
    if !c.has(crate::perm::CAP_SYS_PTRACE) {
        let ps = [&p1, &p2];
        let mut pi: usize = 0;
        while pi < 2
            decreases 2usize - pi,
        {
            let tc = ps[pi].cred();
            if c.euid != tc.uid && c.euid != tc.euid && c.euid != tc.suid { return Err(EPERM); }
            pi += 1;
        }
    }
    match ty {
        0 => { // KCMP_FILE
            let t1 = p1.files.lock_irqsave().clone();
            let f1 = t1.get_fd(idx1 as i32)?;
            let t2 = p2.files.lock_irqsave().clone();
            let f2 = t2.get_fd(idx2 as i32)?;
            Ok(kcmp_ord(Shared::id(&f1), Shared::id(&f2)))
        }
        1 => { // KCMP_VM
            let m1 = p1.mm.lock_irqsave().clone();
            let m2 = p2.mm.lock_irqsave().clone();
            let id1 = m1.lock().id;
            let id2 = m2.lock().id;
            Ok(kcmp_ord(id1, id2))
        }
        2 => { // KCMP_FILES
            let f1 = p1.files.lock_irqsave().clone();
            let f2 = p2.files.lock_irqsave().clone();
            Ok(kcmp_ord(Shared::id(&f1), Shared::id(&f2)))
        }
        3 => Ok(kcmp_ord(p1.fs_id.load(), p2.fs_id.load())),
        4 => { // KCMP_SIGHAND
            let s1 = p1.sighand.lock_irqsave().clone();
            let s2 = p2.sighand.lock_irqsave().clone();
            Ok(kcmp_ord(Shared::id(&s1), Shared::id(&s2)))
        }
        5 => Ok(kcmp_ord(p1.io_id.load(), p2.io_id.load())),
        6 => Ok(kcmp_ord(p1.sysvsem_id.load(), p2.sysvsem_id.load())),
        _ => Err(EINVAL),
    }
}

// ---- processes ---------------------------------------------------------------------

fn read_str_array(p: u64, budget: &mut usize) -> Result<Vec<String>, i32> {
    let mut v: Vec<String> = Vec::new();
    if p == 0 { return Ok(v); }
    let mut i: u64 = 0;
    while i < 65536u64
        invariant 0 <= i <= 65536u64,
        decreases 65536u64 - i,
    {
        let addr = match p.checked_add(8 * i) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        let s: u64 = match read_val(addr) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        if s == 0 { return Ok(v); }
        let st = match read_cstr(s, 128 * 1024) {
            Ok(x) => x,
            Err(e) => return Err(if e == ENAMETOOLONG { vfs::errno::E2BIG } else { e }),
        };
        let cost = st.as_str().len().saturating_add(1).saturating_add(8);
        if cost > *budget {
            return Err(vfs::errno::E2BIG);
        }
        *budget -= cost;
        v.push(st);
        i += 1;
    }
    Err(vfs::errno::E2BIG)
}

fn dev_fd_path(dirfd: i32) -> String {
    let mut s = String::from("/dev/fd/");
    vfs::vops::push_dec_i64(&mut s, dirfd as i64);
    s
}

fn sys_execve(regs: &mut PtRegs, dirfd: i32, path: u64, argv: u64, envp: u64, flags: u32) -> R {
    if flags & !(AT_EMPTY_PATH | AT_SYMLINK_NOFOLLOW) != 0 { return Err(EINVAL); }
    if dirfd == AT_FDCWD
        && crate::sched::current_can_walk_same_fs()
        && !crate::landlock::is_active()
        && !crate::selinux::is_enforcing()
    {
        let mut pbuf = [0u8; 256];
        if let Some(p_str) = crate::uaccess::read_cstr_buf(path, &mut pbuf, PATH_MAX)? {
            if !p_str.is_empty() && vfs::vops::str_starts_with(p_str, "/") {
                if let Some(v_init) = crate::sched::init_vfs_ref() {
                    if let Some(Err(e)) = v_init.walk_same_fs_try(None, p_str, false, flags & AT_SYMLINK_NOFOLLOW == 0) {
                        return Err(e);
                    }
                }
            }
        }
    }
    let p = read_cstr(path, PATH_MAX)?;
    let v = ns();
    // do_execveat_common(): bprm->filename is the name as passed for
    // AT_FDCWD or an absolute name, else /dev/fd/N/name, or /dev/fd/N for
    // AT_EMPTY_PATH (comm then comes from the file).
    let comm_from_dentry = p.is_empty() && dirfd != AT_FDCWD;
    let filename = if dirfd == AT_FDCWD || vfs::vops::str_starts_with(&p, "/") {
        p.clone()
    } else if p.is_empty() {
        dev_fd_path(dirfd)
    } else {
        let mut s = dev_fd_path(dirfd);
        s.push('/');
        s.push_str(&p);
        s
    };
    let (l, hint) = if p.is_empty() {
        if flags & AT_EMPTY_PATH == 0 { return Err(ENOENT); }
        if dirfd == AT_FDCWD {
            (base(dirfd)?, dev_fd_path(dirfd))
        } else {
            let ff = file(dirfd)?;
            // do_open_execat(): what is not a regular file (a pidfd, pipe,
            // socket or other anon inode) is EACCES.
            let l = match ff.loc() {
                Some((_, loc)) => loc,
                None => return Err(EACCES),
            };
            let h = match ff.path.clone() {
                Some(hp) => hp,
                None => dev_fd_path(dirfd),
            };
            (l, h)
        }
    } else {
        let b = base_for(dirfd, &p)?;
        let (l, resolved_path) = v.resolve_with_path(b, &p, flags & AT_SYMLINK_NOFOLLOW == 0)?;
        let hint = if let Some(rp) = resolved_path {
            rp
        } else if vfs::vops::str_starts_with(&p, "/") {
            p
        } else {
            let bp = match v.path_of(b) {
                Ok(s) => s,
                Err(_) => String::new(),
            };
            let mut s = bp.clone();
            if !vfs::vops::str_eq(&bp, "/") {
                s.push('/');
            }
            s.push_str(&p);
            s
        };
        (l, hint)
    };
    let rlim_stack = match current_process() {
        Some(pr) => pr.rlimit_stack.load(),
        None => usermm::STACK_MAX,
    };
    let mut arg_budget: usize = clamp_u64(rlim_stack / 4, 128 * 1024, 2 * 1024 * 1024) as usize;
    let a = read_str_array(argv, &mut arg_budget)?;
    let e = read_str_array(envp, &mut arg_budget)?;
    crate::elf::exec_loc(regs, l, &hint, &filename, comm_from_dentry, &a, &e)?;
    Ok(0)
}

/// struct rusage for a reported child (getrusage(p, RUSAGE_BOTH) in wait_task_zombie()):
/// `ut` is its whole CPU time, `stime` the system part.
/// struct rusage as 18 words.
pub type RusageWords = [u64; 18];

fn child_rusage_words(ut: u64, stime: u64, cru: &process::ChildRusage) -> (ru: RusageWords)
    ensures
        ru[2] == stime / 1_000_000_000u64,
        ru[3] == (stime % 1_000_000_000u64) / 1000u64,
{
    let mut ru = [0u64; 18];
    let ut_only = ut.saturating_sub(stime);
    ru[0] = ut_only / 1_000_000_000;
    ru[1] = (ut_only % 1_000_000_000) / 1000;
    ru[2] = stime / 1_000_000_000;
    ru[3] = (stime % 1_000_000_000) / 1000;
    ru[4] = cru.maxrss_kb;
    ru[8] = cru.minflt;
    ru[9] = cru.majflt;
    ru[11] = cru.inblock;
    ru[12] = cru.oublock;
    ru[16] = cru.nvcsw;
    ru[17] = cru.nivcsw;
    ru
}

fn sys_wait4(pid: i64, status: u64, options: u32, rusage: u64) -> R {
    validate_wait4_args(pid, options)?;
    let qpid = if pid > 0 {
        match crate::nsproxy::host_pid_for_current(pid as u32) {
            Some(hp) => hp as i64,
            None => return Err(ECHILD),
        }
    } else if pid < -1 {
        if pid == i64::MIN { return Err(ECHILD); }
        #[verifier::truncate]
        let neg_pid = (-pid) as u32;
        let hp = match crate::nsproxy::host_pid_for_current(neg_pid) {
            Some(x) => x,
            None => return Err(ECHILD),
        };
        -(hp as i64)
    } else {
        pid
    };
    let (vpid, st, ut, stime, cru) = process::wait(qpid, options)?;
    if vpid != 0 {
        if status != 0 {
            require_user_range(status, 4)?;
            match write_val(status, &st) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
        }
        if rusage != 0 {
            require_user_range(rusage, 144)?;
            let ru = child_rusage_words(ut, stime, &cru);
            match write_val(rusage, &ru) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
        }
    }
    Ok(vpid as i64)
}

/// waitid(2): which children, which events; the answer in a siginfo.
fn sys_waitid(idtype: u32, id: i32, infop: u64, options: u32, ru: u64) -> R {
    const WNOHANG: u32 = 1;
    const WSTOPPED: u32 = 2;
    const WEXITED: u32 = 4;
    const WCONTINUED: u32 = 8;
    const WNOWAIT: u32 = 0x0100_0000;
    validate_waitid_args(idtype, id, options)?;
    let mut pidfd_nb = false;
    let pid: i64 = match idtype {
        0 => -1,
        1 => {
            if id <= 0 { return Err(EINVAL); }
            match crate::nsproxy::host_pid_for_current(id as u32) {
                Some(hp) => hp as i64,
                None => return Err(ECHILD),
            }
        }
        2 => {
            if id < 0 { return Err(EINVAL); }
            if id == 0 {
                0
            } else {
                let hp = match crate::nsproxy::host_pid_for_current(id as u32) {
                    Some(x) => x,
                    None => return Err(ECHILD),
                };
                -(hp as i64)
            }
        }
        3 => {
            let f = file(id)?;
            pidfd_nb = f.nonblock();
            let a = match &f.kind {
                Kind::Anon(x) => x,
                _ => return Err(EINVAL),
            };
            match a.as_pidfd() {
                Some(pf) => pf.pid as i64,
                None => return Err(EINVAL),
            }
        }
        _ => return Err(EINVAL),
    };
    let wait_flags = (options & (WNOHANG | WSTOPPED | WEXITED | WCONTINUED)) | if pidfd_nb { WNOHANG } else { 0 };
    let (vpid, st, ut, stime, uid, cru) = process::wait_opts(pid, wait_flags, options & WNOWAIT != 0)?;
    if vpid == 0 && pidfd_nb && options & WNOHANG == 0 {
        return Err(EAGAIN);
    }
    // SYSCALL_DEFINE5(waitid): the rusage of a reported child goes to the fifth argument.
    if vpid != 0 && ru != 0 {
        let words = child_rusage_words(ut, stime, &cru);
        if write_val(ru, &words).is_err() {
            return Err(EFAULT);
        }
    }
    if infop != 0 {
        require_user_range(infop, 128)?;
        let info = if vpid == 0 { [0u8; 128] } else { signal::chld_info(vpid, uid, st, ut) };
        match copy_to_user(infop, &info) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

fn sys_uname(buf: u64) -> R {
    check_nonzero_user_range(buf, 65 * 6)?;
    let mut u = [0u8; 390];
    let uts = crate::nsproxy::current().uts;
    let host = uts.hostname.lock_irqsave().clone();
    let domain = uts.domainname.lock_irqsave().clone();
    let uname26 = match current_process() {
        Some(p) => p.personality.load() & 0x0020_0000 != 0,
        None => false,
    };
    let release = if uname26 { crate::UTS_RELEASE_26 } else { crate::UTS_RELEASE };
    let fields = ["Linux", host.as_str(), release, "#1 SMP PREEMPT avos", "aarch64", domain.as_str()];
    let mut i: usize = 0;
    while i < 6
        decreases 6usize - i,
    {
        let sb = fields[i].as_bytes();
        let take = if sb.len() < 64 { sb.len() } else { 64usize };
        let base_off = 65usize * i;
        vfs::vops::slice_copy_from_slice(&mut u[base_off..base_off + take], &sb[..take]);
        i += 1;
    }
    match copy_to_user(buf, &u) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

/// sethostname / setdomainname: CAP_SYS_ADMIN over the UTS namespace's owner.
fn sys_sethostname(name: u64, len: usize, domain: bool) -> R {
    let uts = crate::nsproxy::current().uts;
    require_cap(crate::nsproxy::ns_capable(&uts.owner, crate::perm::CAP_SYS_ADMIN))?;
    if len > 64 { return Err(EINVAL); }
    let mut b = vfs::vops::vec_zeroed(len);
    if len > 0 {
        require_user_range(name, len)?;
    }
    match copy_from_user(&mut b, name) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    let v = bytes_to_lossy_string(&b);
    if domain {
        *uts.domainname.lock_irqsave() = v;
    } else {
        *uts.hostname.lock_irqsave() = v;
        crate::procfs::bump_host_gen();
    }
    Ok(0)
}

fn sys_sysinfo(buf: u64) -> R {
    check_nonzero_user_range(buf, SYSINFO_STRUCT_SIZE)?;
    let (free, _) = crate::memory::meminfo();
    let now_i = crate::time::now_ns() as i128;
    let off_i = crate::nsproxy::timens_offset_ns(7);
    let boot_ns: i128 = if off_i > 0 && now_i > i128::MAX - off_i {
        i128::MAX
    } else if off_i < 0 && now_i < i128::MIN - off_i {
        i128::MIN
    } else {
        now_i + off_i
    };
    let (sec, rem) = div_rem_euclid_1e9(boot_ns);
    let uptime_i = if rem > 0 && sec < i64::MAX { sec + 1 } else { sec };
    #[verifier::truncate]
    let uptime = uptime_i as u64;
    let nr_procs = process::PROCS.lock_irqsave().len();
    let raw = sysinfo_encode_raw(uptime, crate::memory::total_kb(), free, nr_procs);
    match copy_to_user(buf, &raw) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

fn sys_prlimit64(pid: u32, res: u32, new: u64, old: u64) -> R {
    let res_idx = validate_rlimit_res(res)?;
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let p = if pid == 0 {
        me.clone()
    } else {
        let hp = match crate::nsproxy::host_pid_for_current(pid) {
            Some(x) => x,
            None => return Err(ESRCH),
        };
        match process::find_process(hp) {
            Some(x) => x,
            None => return Err(ESRCH),
        }
    };
    let uns = p.ns.lock_irqsave().user.clone();
    if p.pid != me.pid && !crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SYS_RESOURCE) {
        let mc = crate::perm::current();
        let tc = p.cred();
        let same = (mc.uid == tc.uid || mc.euid == tc.uid)
            && (mc.uid == tc.suid || mc.euid == tc.suid)
            && (mc.gid == tc.gid || mc.egid == tc.gid);
        if !same { return Err(EPERM); }
    }
    let cur = p.rlimits.lock_irqsave()[res_idx];
    if new != 0 {
        require_user_range(new, 16)?;
        let n: [u64; 2] = match read_val(new) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        let nr_open = crate::storage::NR_OPEN.load() as u64;
        let has_cap = crate::perm::has(crate::perm::CAP_SYS_RESOURCE);
        validate_rlimit_update(res, n[0], n[1], cur[1], nr_open, has_cap)?;
        p.rlimits.lock_irqsave()[res_idx] = n;
        if res == RLIMIT_CPU {
            if p.rlimit_cpu_soft.load() == u64::MAX && p.rlimit_cpu_hard.load() == u64::MAX {
                // Not counted until now: start from what the process has used.
                p.rlimit_cpu_run_ns.store(p.cpu_ns());
            }
            if n[0] != u64::MAX || n[1] != u64::MAX {
                sched::RLIMIT_CPU_USED.store(true);
            }
            p.rlimit_cpu_soft.store(n[0]);
            p.rlimit_cpu_hard.store(n[1]);
            p.rlimit_cpu_sent.store(0);
        }
        if res == RLIMIT_STACK { p.rlimit_stack.store(n[0]); }
        if res == RLIMIT_NOFILE { p.rlimit_nofile.store(n[0]); }
        if res == 1 { p.rlimit_fsize.store(n[0]); }
        if res == 9 { p.rlimit_as.store(n[0]); }
    }
    if old != 0 {
        require_user_range(old, 16)?;
        match write_val(old, &cur) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

fn sys_setpgid(pid: i32, pgid: i32) -> R {
    if pid < 0 || pgid < 0 { return Err(EINVAL); }
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let p = if pid == 0 {
        me.clone()
    } else {
        let hpid = match crate::nsproxy::host_pid_for_current(pid as u32) {
            Some(x) => x,
            None => return Err(ESRCH),
        };
        let t = match process::find_process(hpid) {
            Some(x) => x,
            None => return Err(ESRCH),
        };
        if t.pid != me.pid {
            let is_child = match t.parent_proc() {
                Some(pp) => pp.pid == me.pid,
                None => false,
            };
            if !is_child { return Err(ESRCH); }
            if t.did_exec.load() { return Err(EACCES); }
            if t.sid.load() != me.sid.load() { return Err(EPERM); }
        }
        t
    };
    if p.pid == p.sid.load() { return Err(EPERM); }
    let hpgid = if pgid == 0 {
        p.pid
    } else {
        let hg = match crate::nsproxy::host_pid_for_current(pgid as u32) {
            Some(x) => x,
            None => return Err(EPERM),
        };
        if hg != p.pid {
            let sid = p.sid.load();
            let mut same_sess = false;
            let all = process::PROCS.lock_irqsave();
            let apids = vfs::vops::btree_keys(&*all);
            let mut api: usize = 0;
            while api < apids.len()
                decreases apids.len() - api,
            {
                if let Some(x) = all.get(&apids[api]) {
                    if x.pgid.load() == hg && x.sid.load() == sid {
                        same_sess = true;
                        break;
                    }
                }
                api += 1;
            }
            if !same_sess { return Err(EPERM); }
        }
        hg
    };
    p.pgid.store(hpgid);
    Ok(0)
}

fn sys_kill(pid: i32, sig: u32) -> R {
    if sig > 64 { return Err(EINVAL); }
    let sflags = sched::current_syscall_fast_flags();
    let cur_pid = (sflags >> 32) as u32;
    if pid > 0 && (sflags & sched::SFLAG_NON_INIT_PID) == 0 && cur_pid != 0 && (pid as u32) == cur_pid {
        signal::send_self_user_signal(sig, cur_pid)?;
        return Ok(0);
    }
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let pns = crate::nsproxy::current().pid;
    let h_pos = if pid > 0 {
        let hp = if pns.id == 0 {
            pid as u32
        } else {
            match crate::nsproxy::host_pid_for_current(pid as u32) {
                Some(x) => x,
                None => return Err(ESRCH),
            }
        };
        if hp == me.pid {
            if sig != 0 {
                let vpid = if pns.id == 0 { cur_pid } else { crate::nsproxy::vpid_for_current(me.pid) };
                signal::send_process_info(&me, sig, signal::info_from_process_fast(sig, signal::SI_USER, vpid, crate::sched::current_cred_uid_fast()));
            }
            return Ok(0);
        }
        Some(hp)
    } else {
        None
    };
    let h_neg = if pid < -1 {
        if pid == i32::MIN { return Err(ESRCH); }
        match crate::nsproxy::host_pid_for_current((-pid) as u32) {
            Some(x) => Some(x),
            None => return Err(ESRCH),
        }
    } else {
        None
    };
    let ns_victims = if pid == -1 && pns.id != 0 {
        let av = pns.all_vpids();
        let mut hps: Vec<u32> = Vec::new();
        let mut ai: usize = 0;
        while ai < av.len()
            invariant 0 <= ai <= av@.len(),
            decreases av.len() - ai,
        {
            if av[ai].0 > 1 {
                hps.push(av[ai].1);
            }
            ai += 1;
        }
        Some(hps)
    } else {
        None
    };
    let mut raw_targets: Vec<Arc<process::Process>> = Vec::new();
    {
        let all = process::PROCS.lock_irqsave();
        if pid > 0 {
            if let Some(hp) = h_pos {
                if let Some(tp) = all.get(&hp) {
                    raw_targets.push(tp.clone());
                }
            }
        } else if pid == 0 {
            let my_pgid = me.pgid.load();
            let apids = vfs::vops::btree_keys(&*all);
            let mut api: usize = 0;
            while api < apids.len()
                decreases apids.len() - api,
            {
                if let Some(x) = all.get(&apids[api]) {
                    if x.pgid.load() == my_pgid {
                        raw_targets.push(x.clone());
                    }
                }
                api += 1;
            }
        } else if pid == -1 {
            if let Some(vs) = ns_victims {
                let mut vi: usize = 0;
                while vi < vs.len()
                    decreases vs.len() - vi,
                {
                    if let Some(x) = all.get(&vs[vi]) {
                        if x.pid != me.pid {
                            raw_targets.push(x.clone());
                        }
                    }
                    vi += 1;
                }
            } else {
                let apids = vfs::vops::btree_keys(&*all);
                let mut api: usize = 0;
                while api < apids.len()
                    decreases apids.len() - api,
                {
                    if let Some(x) = all.get(&apids[api]) {
                        if x.pid != 1 && x.pid != me.pid {
                            raw_targets.push(x.clone());
                        }
                    }
                    api += 1;
                }
            }
        } else {
            let apids = vfs::vops::btree_keys(&*all);
            let mut api: usize = 0;
            while api < apids.len()
                decreases apids.len() - api,
            {
                if let Some(x) = all.get(&apids[api]) {
                    if Some(x.pgid.load()) == h_neg {
                        raw_targets.push(x.clone());
                    }
                }
                api += 1;
            }
        }
    }
    // kill_pid_info(): the id of any thread names its thread group, so
    // kill(gettid(), sig) from a non-leader thread signals the process.
    if pid > 0 && raw_targets.is_empty() {
        if let Some(hp) = h_pos {
            let th_opt = match process::TIDS.lock_irqsave().get(&hp) {
                Some(x) => Some(x.clone()),
                None => None,
            };
            if let Some(th) = th_opt {
                raw_targets.push(th.process.clone());
            }
        }
    }
    let mut targets: Vec<Arc<process::Process>> = Vec::new();
    let mut ti: usize = 0;
    while ti < raw_targets.len()
        decreases raw_targets.len() - ti,
    {
        let p = &raw_targets[ti];
        if !p.zombie.load() || pid > 0 {
            targets.push(p.clone());
        }
        ti += 1;
    }
    if targets.is_empty() { return Err(ESRCH); }
    let mut allowed: Vec<Arc<process::Process>> = Vec::new();
    let mut i: usize = 0;
    while i < targets.len()
        decreases targets.len() - i,
    {
        let p = &targets[i];
        // check_kill_permission(): SIGCONT may also go to any task in the
        // caller's session, whatever its credentials.
        let cont_same_session = sig == signal::SIGCONT && p.sid.load() == me.sid.load();
        if (cont_same_session || crate::perm::may_signal(&p.cred())) && crate::landlock::check_scope_signal(p).is_ok() {
            allowed.push(p.clone());
        }
        i += 1;
    }
    if allowed.is_empty() { return Err(EPERM); }
    let mut ai: usize = 0;
    while ai < allowed.len()
        decreases allowed.len() - ai,
    {
        signal::send_process_info(&allowed[ai], sig, signal::info_from_current(sig, signal::SI_USER));
        ai += 1;
    }
    Ok(0)
}

fn sys_tgkill(tgid: Option<i32>, tid: i32, sig: u32) -> R {
    if sig > 64 { return Err(EINVAL); }
    if tid <= 0 { return Err(EINVAL); }
    let htgid = match tgid {
        Some(tg) => {
            if tg <= 0 { return Err(EINVAL); }
            match crate::nsproxy::host_pid_for_current(tg as u32) {
                Some(x) => Some(x),
                None => return Err(ESRCH),
            }
        }
        None => None,
    };
    let htid = match crate::nsproxy::host_pid_for_current(tid as u32) {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let t = match process::TIDS.lock_irqsave().get(&htid) {
        Some(x) => x.clone(),
        None => return Err(ESRCH),
    };
    if let Some(tg) = htgid {
        if t.process.pid != tg { return Err(ESRCH); }
    }
    let cont_same_session = sig == signal::SIGCONT
        && match current_process() {
            Some(me) => me.sid.load() == t.process.sid.load(),
            None => false,
        };
    if !cont_same_session && !crate::perm::may_signal(&t.process.cred()) { return Err(EPERM); }
    crate::landlock::check_scope_signal(&t.process)?;
    if sig == 0 { return Ok(0); }
    if sig >= 32 {
        let lim = t.process.rlimits.lock_irqsave()[11][0];
        let p_cnt = t.process.sigq.lock_irqsave().len() as u64;
        let ths = t.process.threads.lock_irqsave().clone();
        let mut t_cnt = 0u64;
        let mut i: usize = 0;
        while i < ths.len()
            invariant 0 <= i <= ths@.len(),
            decreases ths.len() - i,
        {
            t_cnt = t_cnt.saturating_add(ths[i].sigq.lock_irqsave().len() as u64);
            i += 1;
        }
        if p_cnt.saturating_add(t_cnt) >= lim { return Err(EAGAIN); }
    }
    signal::send_thread_info(&t, sig, signal::info_from_current(sig, signal::SI_TKILL));
    Ok(0)
}

fn sys_rt_sigtimedwait(set: u64, uinfo: u64, tmo: u64, size: usize) -> R {
    if size != 8 { return Err(EINVAL); }
    let s: u64 = match read_val(set) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let deadline = if tmo != 0 { Some(deadline_after(crate::time::now_ns(), get_ts(tmo)?)) } else { None };
    let (sig, info) = signal::timedwait(s, deadline)?;
    if uinfo != 0 {
        match copy_to_user(uinfo, &info) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(sig as i64)
}

/// rt_sigqueueinfo / rt_tgsigqueueinfo: a caller may not pretend to be the
/// kernel or kill(2) (si_code >= 0, or SI_TKILL) towards anyone else.
fn sys_sigqueueinfo(tgid: i32, tid: Option<i32>, sig: u32, uinfo: u64) -> R {
    if sig > 64 { return Err(EINVAL); }
    let mut info: signal::Info = match read_val(uinfo) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let code = signal::info_code(&info);
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    if tgid <= 0 { return Err(ESRCH); }
    let htgid = match crate::nsproxy::host_pid_for_current(tgid as u32) {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let p = match process::find_process(htgid) {
        Some(x) => x,
        None => match process::TIDS.lock_irqsave().get(&htgid) {
            Some(th) => th.process.clone(),
            None => return Err(ESRCH),
        },
    };
    if (code >= 0 || code == signal::SI_TKILL) && p.pid != me.pid { return Err(EPERM); }
    put_le32(&mut info, 0, sig);
    let cont_same_session = sig == signal::SIGCONT && p.sid.load() == me.sid.load();
    if !cont_same_session && !crate::perm::may_signal(&p.cred()) { return Err(EPERM); }
    crate::landlock::check_scope_signal(&p)?;
    if sig == 0 { return Ok(0); }
    if sig >= 32 {
        let lim = p.rlimits.lock_irqsave()[11][0];
        let p_cnt = p.sigq.lock_irqsave().len() as u64;
        let ths = p.threads.lock_irqsave().clone();
        let mut t_cnt = 0u64;
        let mut i: usize = 0;
        while i < ths.len()
            invariant 0 <= i <= ths@.len(),
            decreases ths.len() - i,
        {
            t_cnt = t_cnt.saturating_add(ths[i].sigq.lock_irqsave().len() as u64);
            i += 1;
        }
        if p_cnt.saturating_add(t_cnt) >= lim { return Err(EAGAIN); }
    }
    match tid {
        Some(t) => {
            if t <= 0 { return Err(ESRCH); }
            let htid = match crate::nsproxy::host_pid_for_current(t as u32) {
                Some(x) => x,
                None => return Err(ESRCH),
            };
            let th = match process::TIDS.lock_irqsave().get(&htid) {
                Some(x) => x.clone(),
                None => return Err(ESRCH),
            };
            if th.process.pid != p.pid { return Err(ESRCH); }
            signal::send_thread_info(&th, sig, info);
        }
        None => signal::send_process_info(&p, sig, info),
    }
    Ok(0)
}

fn sys_timer_create(clock: u32, sev: u64, out: u64) -> R {
    if (clock as i32) < 0 {
        let _ = clock_ns_signed(clock)?;
    } else {
        if clock > 11 || clock == 10 { return Err(EINVAL); }
        if clock == 4 || clock == 5 || clock == 6 { return Err(ENOTSUP_); } // raw/coarse clocks cannot drive timers
    }
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let creator_tid = match current_thread() {
        Some(t) => t.tid,
        None => 0,
    };
    let (mut signo, mut notify, mut tid, mut value) = (signal::SIGALRM, 0i32, 0u32, 0u64);
    if sev != 0 {
        let e: [u8; 20] = match read_val(sev) {
            Ok(x) => x,
            Err(err) => return Err(efault(err)),
        };
        value = read_u64_le_at(&e, 0);
        signo = read_i32_le_at(&e, 8) as u32;
        notify = read_i32_le_at(&e, 12);
        tid = read_i32_le_at(&e, 16) as u32;
        match notify {
            0 | 2 => { if signo == 0 || signo > 64 { return Err(EINVAL); } }
            1 => {}
            4 => {
                if signo == 0 || signo > 64 { return Err(EINVAL); }
                let ths = p.threads.lock_irqsave();
                let th_vec = &*ths;
                let tn = th_vec.len();
                let mut found = false;
                let mut i: usize = 0;
                while i < tn
                    invariant
                        0 <= i <= tn,
                        tn == th_vec@.len(),
                    decreases tn - i,
                {
                    if th_vec[i].tid == tid {
                        found = true;
                        break;
                    }
                    i += 1;
                }
                if !found { return Err(EINVAL); }
            }
            _ => return Err(EINVAL),
        }
    }
    // do_timer_create(): in PR_TIMER_CREATE_RESTORE_IDS mode the caller names the ID.
    let req_id: Option<i32> = if p.timer_restore_ids.load() {
        let r: i32 = match read_val(out) {
            Ok(x) => x,
            Err(err) => return Err(efault(err)),
        };
        if r < 0 { return Err(EINVAL); }
        Some(r)
    } else {
        None
    };
    let mut ts = p.timers.lock_irqsave();
    // Levia keeps its bound of 1024 live timers per process (Linux has none).
    if ts.len() >= 1024 { return Err(EAGAIN); }
    let id: i32 = match req_id {
        Some(r) => {
            if ts.contains_key(&r) { return Err(EBUSY); }
            // posix_timer_add(): move the counter past the requested ID.
            p.timer_next_id.store((r as u32).wrapping_add(1));
            r
        }
        None => {
            // posix_timer_add(): the next counter value, masked to 0..INT_MAX, that is free.
            // Fewer than 1024 IDs are in use, so 1025 tries find one.
            let mut found: Option<i32> = None;
            let mut tries: u32 = 0;
            while tries < 1025 && found.is_none()
                invariant 0 <= tries <= 1025,
                decreases 1025 - tries,
            {
                let n = p.timer_next_id.load();
                p.timer_next_id.store(n.wrapping_add(1));
                let cand = (n & 0x7fff_ffff) as i32;
                if !ts.contains_key(&cand) {
                    found = Some(cand);
                }
                tries += 1;
            }
            match found {
                Some(c) => c,
                None => return Err(EAGAIN),
            }
        }
    };
    ts.insert(id, signal::PTimer {
        clock,
        signo,
        notify,
        tid,
        creator_tid,
        value: if sev == 0 { id as u64 } else { value },
        expiry: 0,
        interval: 0,
        gen: 0,
        overrun: 0,
        last_overrun: 0,
        queued: false,
        seq: p.timer_seq.fetch_add(1),
    });
    vfs::vops::drop_val(ts);
    match write_val(out, &id) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}
const ENOTSUP_: i32 = 95;

fn timer_get(p: &process::Process, id: i32) -> Result<[i64; 4], i32> {
    let (clock, ctid) = match p.timers.lock_irqsave().get(&id) {
        Some(t) => (t.clock, t.creator_tid),
        None => return Err(EINVAL),
    };
    let now = signal::clock_now_for(p, clock, ctid);
    let ts = p.timers.lock_irqsave();
    let t = match ts.get(&id) {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let rem = t.expiry.saturating_sub(now);
    let left = if t.expiry == 0 { 0 } else if rem == 0 { 1 } else { rem };
    Ok([(t.interval / 1_000_000_000) as i64, (t.interval % 1_000_000_000) as i64, (left / 1_000_000_000) as i64, (left % 1_000_000_000) as i64])
}

exec static TIMER_GEN: AtomicU64Cell = AtomicU64Cell::new(1);

fn sys_timer_settime(id: i32, flags: u32, new: u64, old: u64) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    if new == 0 { return Err(EINVAL); }
    require_user_range(new, 32)?;
    let v: [i64; 4] = match read_val(new) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    if v[1] < 0 || v[1] >= 1_000_000_000 || v[3] < 0 || v[3] >= 1_000_000_000 { return Err(EINVAL); }
    if v[0] < 0 || v[2] < 0 { return Err(EINVAL); }
    let prev = timer_get(&p, id)?;
    if old != 0 {
        require_user_range(old, 32)?;
        match write_val(old, &prev) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    let iv_sec = (v[0] as u64).saturating_mul(1_000_000_000);
    let val_sec = (v[2] as u64).saturating_mul(1_000_000_000);
    let (interval, value) = (iv_sec.saturating_add(v[1] as u64), val_sec.saturating_add(v[3] as u64));
    let (clock, ctid) = match p.timers.lock_irqsave().get(&id) {
        Some(t) => (t.clock, t.creator_tid),
        None => return Err(EINVAL),
    };
    let now = signal::clock_now_for(&p, clock, ctid);
    let (at, gen, clock, signo) = {
        let mut ts = p.timers.lock_irqsave();
        let t = match ts.get_mut(&id) {
            Some(x) => x,
            None => return Err(EINVAL),
        };
        t.gen = TIMER_GEN.fetch_add(1);
        t.interval = interval;
        t.overrun = 0;
        t.queued = false;
        t.expiry = if value == 0 { 0 } else if flags & 1 != 0 { if value == 0 { 1 } else { value } } else { now.saturating_add(value) };
        (t.expiry, t.gen, t.clock, t.signo)
    };
    // __posixtimer_deliver_signal(): a signal queued before the re-arm is dropped.
    purge_timer_sigq(&p.sigq, &p.pending, signo, id);
    let ths = p.threads.lock_irqsave().clone();
    let mut thi: usize = 0;
    while thi < ths.len()
        decreases ths.len() - thi,
    {
        purge_timer_sigq(&ths[thi].sigq, &ths[thi].pending, signo, id);
        thi += 1;
    }
    if at != 0 { signal::timer_arm(&p, id, at, gen, clock); }
    Ok(0)
}

fn sys_rt_sigaction(sig: u32, act: u64, old: u64, size: usize) -> R {
    if size != 8 { return Err(EINVAL); }
    let new = if act != 0 {
        let s = match read_val::<uapi::Sigaction>(act) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        Some(s)
    } else {
        None
    };
    let o = signal::set_action(sig, new)?;
    if let Some(n) = new {
        let now_ignored = n.sa_handler == signal::SIG_IGN
            || (n.sa_handler == signal::SIG_DFL && signal::is_default_ignore(sig));
        if o.sa_handler == signal::SIG_IGN && !now_ignored {
            // do_sigaction() -> posixtimer_sig_unignore(): a process-directed timer
            // whose signal was ignored while waiting to be delivered queues it again.
            if let Some(p) = current_process() {
                let mut requeue: Vec<(i32, u64)> = Vec::new();
                {
                    let ts = p.timers.lock_irqsave();
                    let ids = vfs::vops::btree_keys(&*ts);
                    let mut k: usize = 0;
                    while k < ids.len()
                        decreases ids.len() - k,
                    {
                        if let Some(tm) = ts.get(&ids[k]) {
                            if tm.signo == sig && tm.queued && tm.notify == 0 {
                                requeue.push((ids[k], tm.value));
                            }
                        }
                        k += 1;
                    }
                }
                let mut r: usize = 0;
                while r < requeue.len()
                    decreases requeue.len() - r,
                {
                    let (tmr, val) = requeue[r];
                    purge_timer_sigq(&p.sigq, &p.pending, sig, tmr);
                    signal::send_process_info(&p, sig, signal::timer_info(sig, tmr, val));
                    r += 1;
                }
            }
        }
    }
    if old != 0 {
        match write_val(old, &o) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

fn sys_rt_sigprocmask(how: u32, set: u64, old: u64, size: usize) -> R {
    if size != 8 { return Err(EINVAL); }
    let t = match current_thread() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let cur = t.sigmask.load();
    if set != 0 {
        let s: u64 = match read_val(set) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        let n = match how { 0 => cur | s, 1 => cur & !s, 2 => s, _ => return Err(EINVAL) };
        t.sigmask.store(n & !((1 << 8) | (1 << 18)));
    }
    if old != 0 {
        match write_val(old, &cur) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

#[verifier::exec_allows_no_decreases_clause]
fn sys_rt_sigsuspend(set: u64) -> R {
    let t = match current_thread() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let s: u64 = match read_val(set) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    *t.saved_mask.lock_irqsave() = Some(t.sigmask.load());
    t.has_saved_mask.store(true);
    t.sigmask.store(s & !((1 << 8) | (1 << 18)));
    let wq = sched::WaitQueue::new();
    while !signal::pending_for_current() {
        wq.wait_until_interruptible(|| signal::pending_for_current());
    }
    Err(EINTR_)
}
const EINTR_: i32 = signal::EINTR;

/// sigaltstack(2): the new stack is read first (EFAULT), validated by
/// `validate_sigaltstack()` (EPERM while running on the current one, EINVAL
/// for a bad mode, ENOMEM under MINSIGSTKSZ), and the old one is written only
/// if that succeeded, as Linux does.
fn sys_sigaltstack(ss: u64, old: u64, user_sp: u64) -> R {
    let t = match current_thread() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let mut req: Option<(u64, i32, u64)> = None;
    if ss != 0 {
        let mut b = [0u8; 24];
        match copy_from_user(&mut b, ss) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        #[verifier::truncate]
        let fl = read_u32_le_at(&b, 8) as i32;
        req = Some((read_u64_le_at(&b, 0), fl, read_u64_le_at(&b, 16)));
    }
    let cur = *t.altstack.lock_irqsave();
    let on_alt = cur.1 != 0 && cur.2 != 2 && crate::signal::is_on_altstack(user_sp, cur.0, cur.1);
    if let Some((sp, flags, size)) = req {
        match crate::signal::validate_sigaltstack(sp, size, flags, on_alt) {
            Ok((vsp, vsize, vflags)) => {
                *t.altstack.lock_irqsave() = (vsp, vsize, if vflags == 0 { 0u32 } else { 2u32 });
                t.has_altstack.store(vflags == 0);
            }
            Err(e) => return Err(-e),
        }
    }
    if old != 0 {
        // sas_ss_flags(): SS_DISABLE with no stack, SS_ONSTACK while on it.
        let oflags: u32 = if cur.1 == 0 || cur.2 == 2 { 2 } else if on_alt { 1 } else { 0 };
        let mut b = [0u8; 24];
        put_le64(&mut b, 0, cur.0);
        put_le32(&mut b, 8, oflags);
        put_le64(&mut b, 16, cur.1);
        match copy_to_user(old, &b) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

// ---- time ---------------------------------------------------------------------------

fn i128_sat_add(a: i128, b: i128) -> i128 {
    if b > 0 && a > i128::MAX - b {
        i128::MAX
    } else if b < 0 && a < i128::MIN - b {
        i128::MIN
    } else {
        a + b
    }
}

fn i128_sat_sub(a: i128, b: i128) -> i128 {
    if b < 0 && a > i128::MAX + b {
        i128::MAX
    } else if b > 0 && a < i128::MIN + b {
        i128::MIN
    } else {
        a - b
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn clock_ns_signed(id: u32) -> Result<i128, i32> {
    let c = id as i32;
    if c < 0 {
        if (c & 3) == 3 { return Err(EINVAL); }
        proof {
            assert(c < 0i32 ==> (!(c >> 3i32)) >= 0i32) by (bit_vector);
        }
        let target_id = (!(c >> 3)) as u32;
        let per_thread = (c & 4) != 0;
        let hid = if target_id == 0 {
            if per_thread {
                match current_thread() {
                    Some(t) => t.tid,
                    None => return Err(EINVAL),
                }
            } else {
                match current_process() {
                    Some(p) => p.pid,
                    None => return Err(EINVAL),
                }
            }
        } else {
            match crate::nsproxy::host_pid_for_current(target_id) {
                Some(h) => h,
                None => return Err(EINVAL),
            }
        };
        if per_thread {
            let th = match process::TIDS.lock_irqsave().get(&hid) {
                Some(x) => x.clone(),
                None => return Err(EINVAL),
            };
            let r = match th.task_get() {
                Some(tk) => tk.runtime(),
                None => 0,
            };
            return Ok(r as i128);
        } else {
            let p = match process::find_process(hid) {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            return Ok(p.cpu_ns() as i128);
        }
    }
    let off = if id == 1 || id == 4 || id == 6 || id == 7 || id == 9 {
        crate::nsproxy::timens_offset_ns(id)
    } else {
        0
    };
    if signal::clock_is_wall_time(id) {
        return Ok(crate::time::realtime_ns() as i128); // REALTIME, _ALARM, TAI (offset 0)
    }
    match id {
        1 | 4 | 7 | 9 => Ok(i128_sat_add(crate::time::now_ns() as i128, off)), // MONOTONIC, _RAW, BOOTTIME, _ALARM
        // the coarse clocks: read the published vDSO seqlock snapshot so syscall
        // and vDSO coarse readers never skew across an in-flight tick update.
        5 | 6 => {
            let base = if let Some(v) = crate::vdso::get() {
                if let Some(f) = v.data.first() {
                    let b_off = crate::vdso::basetime_field_offset(crate::vdso::CS_HRES_COARSE, id as usize);
                    let val: u64;
                    loop {
                        let s1 = f.load_u32_acquire(crate::vdso::OFF_SEQ);
                        if s1 & 1 != 0 {
                            crate::sysreg::cpu_op(crate::sysreg::CpuOp::SpinLoop, 0);
                            continue;
                        }
                        let mut buf = [0u8; 16];
                        f.read_bytes(b_off, &mut buf);
                        crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
                        if f.load_u32_acquire(crate::vdso::OFF_SEQ) == s1 {
                            val = vdso_coarse_pair_to_ns(&buf);
                            break;
                        }
                    }
                    val
                } else if id == 5 {
                    crate::time::realtime_base().wrapping_add(crate::vdso::coarse_mono_ns())
                } else {
                    crate::vdso::coarse_mono_ns()
                }
            } else if id == 5 {
                crate::time::realtime_base().wrapping_add(crate::vdso::coarse_mono_ns())
            } else {
                crate::vdso::coarse_mono_ns()
            };
            Ok(i128_sat_add(base as i128, off))
        }
        2 => {
            let r = match current_process() {
                Some(p) => p.cpu_ns(),
                None => 0,
            };
            Ok(r as i128)
        }
        3 => Ok(sched::current_arc().runtime() as i128),
        _ => Err(EINVAL),
    }
}

fn clock_ns(id: u32) -> Result<u64, i32> {
    let v = clock_ns_signed(id)?;
    Ok(if v > 0 { v as u64 } else { 0 })
}

fn put_ts(addr: u64, ns: u64) -> Result<(), i32> {
    require_user_range(addr, 16)?;
    let pair = [(ns / 1_000_000_000) as i64, (ns % 1_000_000_000) as i64];
    match write_val(addr, &pair) {
        Ok(_) => Ok(()),
        Err(e) => Err(efault(e)),
    }
}

fn put_ts_signed(addr: u64, ns: i128) -> Result<(), i32> {
    require_user_range(addr, 16)?;
    let (sec, rem) = div_rem_euclid_1e9(ns);
    let pair = [sec, rem];
    match write_val(addr, &pair) {
        Ok(_) => Ok(()),
        Err(e) => Err(efault(e)),
    }
}

pub(crate) fn get_ts(addr: u64) -> Result<u64, i32> {
    require_user_range(addr, 16)?;
    let t: [i64; 2] = match read_val(addr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    validate_timespec_ns(t[0], t[1])
}

fn sys_clock_nanosleep(id: u32, flags: u32, req: u64, rem: u64) -> R {
    let _ = clock_ns_signed(id)?;
    if id == 3 || id == 4 || id == 5 || id == 6 { return Err(crate::net::EOPNOTSUPP_); }
    let d = get_ts(req)?;
    let deadline_mono = if flags & 1 != 0 {
        let off = if id == 1 || id == 7 || id == 9 { crate::nsproxy::timens_offset_ns(id) } else { 0 };
        let diff = i128_sat_sub(d as i128, off);
        let host_d = if diff > 0 { if diff > u64::MAX as i128 { u64::MAX } else { diff as u64 } } else { 0 };
        if signal::clock_is_wall_time(id) {
            deadline_after(crate::time::now_ns(), host_d.saturating_sub(crate::time::realtime_ns()))
        } else {
            host_d
        }
    } else {
        deadline_after(crate::time::now_ns(), d)
    };
    if crate::time::sleep_until_interruptible(deadline_mono) { return Ok(0); }
    if flags & 1 != 0 { return Err(signal::ERESTARTNOHAND); }
    if rem != 0 { put_ts(rem, deadline_mono.saturating_sub(crate::time::now_ns()))?; }
    signal::set_restart_block(deadline_mono, id, rem);
    Err(signal::ERESTART_RESTARTBLOCK)
}

// ---- interval timers (kernel/time/itimer.c) --------------------------------------------

#[verifier::exec_allows_no_decreases_clause]
fn itimer_cb(pid: u32, pidfd_id: u64, k: usize, gen: u64) {
    if k >= 3 { return; }
    let p = match process::find_process(pid) {
        Some(x) => x,
        None => return,
    };
    if p.pidfd_id != pidfd_id { return; }
    let now = itimer_now(&p, k);
    let mut early: u64 = 0;
    let rearm = {
        let mut t_lock = p.itimers.lock_irqsave();
        let t = &mut *t_lock;
        if t[k].2 != gen || t[k].0 == 0 { return; }
        if k != 0 && now < t[k].0 {
            // The process has not used the time yet.
            early = t[k].0;
            None
        } else if t[k].1 > 0 {
            if now >= t[k].0 {
                let missed = (now - t[k].0) / t[k].1;
                t[k].0 = t[k].0.saturating_add(missed.saturating_add(1).saturating_mul(t[k].1));
            } else {
                t[k].0 = t[k].0.saturating_add(t[k].1);
            }
            let min_next = now.saturating_add(50_000);
            Some(if t[k].0 > min_next { t[k].0 } else { min_next })
        } else {
            t[k].0 = 0;
            None
        }
    };
    if early != 0 {
        itimer_arm(&p, k, early, gen);
        return;
    }
    let sig = if k == 0 { signal::SIGALRM } else if k == 1 { 26u32 } else { 27u32 };
    // it_real_fn() signals the leader; the CPU timers' tick signals the
    // thread it interrupted.
    let to = signal::SigTarget { tid: 0, current: k != 0, running: k != 0 };
    signal::send_process_info_to(&p, sig, signal::info(sig, signal::SI_KERNEL), to);
    if let Some(at) = rearm { itimer_arm(&p, k, at, gen); }
}

/// The clock of kind `k`: wall time, the process's user time (it_virtual), or
/// its user and system time (it_prof), as set_cpu_itimer() has them.
fn itimer_now(p: &process::Process, k: usize) -> u64 {
    if k == 0 { return crate::time::now_ns(); }
    let total = p.cpu_ns();
    if k == 1 { total.saturating_sub(p.stime_ns.load()) } else { total }
}

/// Arm kind `k` of `p` to fire at `at` on its clock.
#[verifier::exec_allows_no_decreases_clause]
fn itimer_arm(p: &alloc::sync::Arc<process::Process>, k: usize, at: u64, gen: u64) {
    let pid = p.pid;
    let pidfd_id = p.pidfd_id;
    let now = itimer_now(p, k);
    let delay = if k == 0 { at.saturating_sub(now) } else { p.cpu_timer_delay(at, now) };
    crate::time::start_timer(delay, crate::time::Action::call(move || {
        itimer_cb(pid, pidfd_id, k, gen);
    }));
}

fn tv_ns(v: [i64; 2]) -> Result<u64, i32> {
    if v[0] < 0 || v[1] < 0 || v[1] >= 1_000_000 { return Err(EINVAL); }
    Ok((v[0] as u64).saturating_mul(1_000_000_000).saturating_add((v[1] as u64) * 1000))
}

fn itimer_get(p: &process::Process, k: usize) -> [i64; 4]
    requires k < 3,
{
    let now = itimer_now(p, k);
    let t_lock = p.itimers.lock_irqsave();
    let t = (&*t_lock)[k];
    let sub = t.0.saturating_sub(now);
    let left = if t.0 == 0 { 0 } else if sub > 1000 { sub } else { 1000 };
    let i0 = (t.1 / 1_000_000_000) as i64;
    let i1 = ((t.1 % 1_000_000_000) / 1000) as i64;
    let l0 = (left / 1_000_000_000) as i64;
    let l1 = ((left % 1_000_000_000) / 1000) as i64;
    [i0, i1, l0, l1]
}

fn sys_getitimer(which: u32, out: u64) -> R {
    if which > 2 { return Err(EINVAL); }
    require_user_range(out, 32)?;
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let cur = itimer_get(&p, which as usize);
    match write_val(out, &cur) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

fn sys_setitimer(which: u32, new: u64, old: u64) -> R {
    if which > 2 { return Err(EINVAL); }
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let k = which as usize;
    let v: [i64; 4] = if new != 0 {
        require_user_range(new, 32)?;
        match read_val(new) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        }
    } else {
        [0; 4]
    };
    let interval = tv_ns([v[0], v[1]])?;
    let value = tv_ns([v[2], v[3]])?;
    if old != 0 {
        require_user_range(old, 32)?;
        let prev = itimer_get(&p, k);
        match write_val(old, &prev) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    let now = itimer_now(&p, k);
    let (at, gen) = {
        let mut t_lock = p.itimers.lock_irqsave();
        let t = &mut *t_lock;
        t[k].2 = t[k].2.wrapping_add(1);
        t[k].1 = interval;
        t[k].0 = if value == 0 { 0 } else { now.saturating_add(value) };
        (t[k].0, t[k].2)
    };
    if at != 0 { itimer_arm(&p, k, at, gen); }
    Ok(0)
}

/// gettimeofday(2): the time, and sys_tz where asked.
fn sys_gettimeofday(tv: u64, tz: u64) -> R {
    if tv != 0 {
        require_user_range(tv, 16)?;
        let n = crate::time::realtime_ns();
        let pair = [(n / 1_000_000_000) as i64, ((n % 1_000_000_000) / 1000) as i64];
        match write_val(tv, &pair) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    if tz != 0 {
        require_user_range(tz, 8)?;
        let z = crate::vdso::sys_tz();
        match write_val(tz, &z) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

/// settimeofday(2) (do_sys_settimeofday64()): both arguments read first,
/// then validated, then CAP_SYS_TIME; the zone kept as sys_tz.
fn sys_settimeofday(tv: u64, tz: u64) -> R {
    let t: Option<[i64; 2]> = if tv != 0 {
        require_user_range(tv, 16)?;
        match read_val(tv) {
            Ok(x) => Some(x),
            Err(e) => return Err(efault(e)),
        }
    } else {
        None
    };
    let z: Option<[i32; 2]> = if tz != 0 {
        require_user_range(tz, 8)?;
        match read_val(tz) {
            Ok(x) => Some(x),
            Err(e) => return Err(efault(e)),
        }
    } else {
        None
    };
    if let Some([s, us]) = t {
        if s < 0 || us < 0 || us >= 1_000_000 || s > (i64::MAX / 1_000_000_000) - 30 * 365 * 86400 { return Err(EINVAL); }
    }
    if let Some([mw, _]) = z { if mw < -15 * 60 || mw > 15 * 60 { return Err(EINVAL); } }
    require_cap(crate::perm::has(crate::perm::CAP_SYS_TIME))?;
    if let Some(z) = z { crate::vdso::set_sys_tz(z); }
    if let Some([s, us]) = t { crate::time::set_realtime_ns(s as u64 * 1_000_000_000 + us as u64 * 1000); }
    Ok(0)
}

fn sys_getrusage(who: i32, buf: u64) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    require_user_range(buf, 144)?;
    let (ut, st, maxrss, minflt, majflt, inblk, oublk, nvcsw, nivcsw) = match who {
        0 => {
            let total = p.cpu_ns();
            let raw_s = p.stime_ns.load();
            let s = if raw_s < total { raw_s } else { total };
            (
                total.saturating_sub(s),
                s,
                p.refresh_maxrss(),
                p.minflt.load_relaxed(),
                p.majflt.load_relaxed(),
                p.inblock.load_relaxed(),
                p.oublock.load_relaxed(),
                p.nvcsw.load_relaxed(),
                p.nivcsw.load_relaxed(),
            )
        }
        -1 => {
            let total = p.cutime_ns.load();
            let raw_s = p.cstime_ns.load();
            let s = if raw_s < total { raw_s } else { total };
            (
                total.saturating_sub(s),
                s,
                p.cmaxrss_kb.load(),
                p.cminflt.load_relaxed(),
                p.cmajflt.load_relaxed(),
                p.cinblock.load_relaxed(),
                p.coublock.load_relaxed(),
                p.cnvcsw.load_relaxed(),
                p.cnivcsw.load_relaxed(),
            )
        }
        1 => {
            let cur = sched::current_arc();
            (
                cur.runtime(),
                0,
                p.refresh_maxrss(),
                p.minflt.load_relaxed(),
                p.majflt.load_relaxed(),
                p.inblock.load_relaxed(),
                p.oublock.load_relaxed(),
                cur.nvcsw.load_relaxed(),
                cur.nivcsw.load_relaxed(),
            )
        }
        _ => return Err(EINVAL),
    };
    let mut r = [0i64; 18];
    r[0] = (ut / 1_000_000_000) as i64;
    r[1] = ((ut % 1_000_000_000) / 1000) as i64;
    r[2] = (st / 1_000_000_000) as i64;
    r[3] = ((st % 1_000_000_000) / 1000) as i64;
    r[4] = maxrss as i64;
    r[8] = minflt as i64;
    r[9] = majflt as i64;
    r[11] = inblk as i64;
    r[12] = oublk as i64;
    r[16] = nvcsw as i64;
    r[17] = nivcsw as i64;
    match write_val(buf, &r) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

fn sys_times(buf: u64) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let total = p.cpu_ns();
    let raw_st = p.stime_ns.load();
    let st = if raw_st < total { raw_st } else { total };
    let ut = total.saturating_sub(st);
    let ctotal = p.cutime_ns.load();
    let raw_cst = p.cstime_ns.load();
    let cst = if raw_cst < ctotal { raw_cst } else { ctotal };
    let cut = ctotal.saturating_sub(cst);
    let t = [ut / 10_000_000, st / 10_000_000, cut / 10_000_000, cst / 10_000_000];
    if buf != 0 {
        require_user_range(buf, 32)?;
        match write_val(buf, &t) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok((crate::time::now_ns() / 10_000_000) as i64)
}

// ---- polling ------------------------------------------------------------------------

pub(crate) fn poll_one(fd: i32, want: u16) -> u16 {
    let f = match file(fd) {
        Ok(x) => x,
        Err(_) => return POLLNVAL,
    };
    poll_file(&f, want)
}

/// A file's readiness now, as its f_op->poll would report it.
pub fn poll_file(f: &File, want: u16) -> u16 {
    poll_file_ex(f, want, false)
}

pub fn poll_file_ex(f: &File, want: u16, consume: bool) -> u16 {
    if let Kind::Anon(a) = &f.kind {
        if let Some(ep) = a.as_epoll() {
            return poll_mask_revents(crate::anon::AnonFile::poll(ep), want);
        }
    }
    poll_file_non_epoll(f, want, consume)
}

pub fn poll_file_non_epoll(f: &File, want: u16, consume: bool) -> u16 {
    let mut r = 0;
    match &f.kind {
        Kind::PipeRead(p) => {
            if p.buf_len.load_relaxed() != 0 { r |= POLLIN; }
            if p.writers.load_relaxed() == 0 { r |= POLLHUP; }
        }
        Kind::PipeWrite(p) => {
            if p.capacity().saturating_sub(p.buf_len.load_relaxed()) >= 4096 { r |= POLLOUT; }
            if p.readers.load_relaxed() == 0 { r |= POLLERR; }
        }
        Kind::PipeRW(p) => {
            let n = p.buf_len.load_relaxed();
            if n > 0 { r |= POLLIN; }
            if p.capacity().saturating_sub(n) >= 4096 { r |= POLLOUT; }
        }
        Kind::Chr { dev, .. } => r |= dev.poll(),
        Kind::Inode { ns: fns, fs, loc } => {
            if let Some(ref psi_st) = f.psi {
                r |= POLLIN | POLLOUT | psi_st.poll_pri(consume);
            } else if let Some(ev) = crate::procfs::proc_event_of(fs.name(), loc.ino) {
                r |= POLLIN;
                let cur = crate::procfs::proc_event_gen(fns, ev);
                if f.poll_gen.load() != cur {
                    if consume { f.poll_gen.store(cur); }
                    r |= POLLERR | POLLPRI;
                }
            } else if let Some(cur) = crate::cgroup::cgroup_event_gen(fs.name(), loc.ino) {
                r |= POLLIN;
                if f.poll_gen.load() != cur {
                    if consume { f.poll_gen.store(cur); }
                    r |= POLLERR | POLLPRI;
                }
            } else {
                r |= POLLIN | POLLOUT;
            }
        }
        Kind::Socket(sk) => r |= sk.0.poll() & 0x7fff,
        Kind::Anon(a) => r |= a.poll_non_epoll(),
    }
    poll_mask_revents(r, want)
}

/// poll_select_set_timeout() for pselect6()/ppoll(): the deadline of a
/// nonzero timeout at `tmo`, so the time left can be written back, and whether
/// the caller's personality has STICKY_TIMEOUTS.
fn poll_select_deadline(tmo: u64) -> (res: (Option<u64>, bool))
    ensures
        (tmo == 0 || res.1) ==> res.0.is_none(),
{
    let sticky = match current_process() {
        Some(p) => p.personality.load() & 0x0400_0000 != 0,
        None => false,
    };
    let end: Option<u64> = if tmo != 0 && !sticky {
        match get_ts(tmo) {
            Ok(t) => if t != 0 { Some(crate::time::now_ns().saturating_add(t)) } else { None },
            Err(_) => None,
        }
    } else {
        None
    };
    (end, sticky)
}

/// poll_select_finish(): with a timeout pointer, the time left (0 once past)
/// is written back whatever the result, except for a zero timeout or under
/// STICKY_TIMEOUTS. A restart that cannot carry the time left (sticky, or the
/// write faulted) becomes EINTR.
fn poll_select_finish(tmo: u64, end: Option<u64>, sticky: bool, r: R) -> (res: R)
    ensures
        (tmo == 0 || r.is_ok() || r.unwrap_err() != signal::ERESTARTNOHAND) ==> res == r,
        res.is_err() ==> (res == r || res.unwrap_err() == EINTR),
{
    if tmo == 0 {
        return r;
    }
    let restart_eintr = match r {
        Err(code) => code == signal::ERESTARTNOHAND,
        Ok(_) => false,
    };
    if sticky {
        return if restart_eintr { Err(EINTR) } else { r };
    }
    match end {
        None => r,
        Some(e) => {
            let rem = e.saturating_sub(crate::time::now_ns());
            let ts: [i64; 2] = [(rem / 1_000_000_000) as i64, (rem % 1_000_000_000) as i64];
            if write_val(tmo, &ts).is_err() && restart_eintr { Err(EINTR) } else { r }
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn sys_ppoll(fds: u64, nfds: usize, tmo: u64, sigmask: u64) -> R {
    let buf_len = validate_ppoll_nfds(nfds, rlimit_nofile())?;
    require_user_range(fds, buf_len)?;
    let timeout = if tmo != 0 { Some(get_ts(tmo)?) } else { None };
    let old = swap_mask(sigmask)?;
    // Zero-alloc single-table-lock fast path for nfds <= 64 when all fds are
    // pure lock-free pipes (or immediate ready/timeout=0).
    if nfds > 0 && nfds <= 64 && buf_len == nfds * 8 {
        let mut sbuf = [0u8; 512];
        if copy_from_user(&mut sbuf[..buf_len], fds).is_err() {
            let err_r: R = Err(EFAULT);
            restore_mask(old, &err_r);
            return Err(EFAULT);
        }
        if let Ok(ft) = files() {
            let mut fast_ok = true;
            let mut ready_n: usize = 0;
            {
                let mut i: usize = 0;
                while i < nfds
                    invariant
                        0 <= i <= nfds,
                        nfds <= 64,
                        buf_len == nfds * 8,
                    decreases nfds - i,
                {
                    let base_off = 8 * i;
                    let fd = read_i32_le_at(&sbuf[..buf_len], base_off);
                    let ev = read_u16_le_at(&sbuf[..buf_len], base_off + 4);
                    let re: u16 = if fd < 0 {
                        0
                    } else {
                        match ft.poll_pipe_fast(fd as usize) {
                            Some(Some(raw)) => poll_mask_revents(raw, ev),
                            Some(None) => POLLNVAL,
                            None => {
                                fast_ok = false;
                                break;
                            }
                        }
                    };
                    put_le16(&mut sbuf[..buf_len], base_off + 6, re);
                    if re != 0 {
                        ready_n = ready_n.saturating_add(1);
                    }
                    i += 1;
                }
            }
            if fast_ok && (ready_n > 0 || timeout == Some(0)) {
                let r_i64 = if ready_n <= (i64::MAX as usize) { ready_n as i64 } else { i64::MAX };
                let res: R = Ok(r_i64);
                restore_mask(old, &res);
                if copy_to_user(fds, &sbuf[..buf_len]).is_err() {
                    return Err(EFAULT);
                }
                return res;
            }
        }
    }
    let mut buf = match vfs::vops::try_vec_zeroed(buf_len) {
        Some(b) => b,
        None => {
            let err_r: R = Err(ENOMEM);
            restore_mask(old, &err_r);
            return Err(ENOMEM);
        }
    };
    match copy_from_user(&mut buf, fds) {
        Ok(_) => {}
        Err(e) => {
            // The mask set for the call is undone on this error too.
            let err_r: R = Err(efault(e));
            restore_mask(old, &err_r);
            return err_r;
        }
    }
    let single_sock = if nfds == 1 && buf.len() >= 6 {
        let fd = read_i32_le_at(&buf, 0);
        if fd >= 0 {
            match file(fd) {
                Ok(f) => match &f.kind {
                    Kind::Socket(sk) => Some((fd, read_u16_le_at(&buf, 4), sk.0.clone())),
                    _ => None,
                },
                Err(_) => None,
            }
        } else {
            None
        }
    } else {
        None
    };
    let (r, buf) = if let Some((fd, ev, sk)) = single_sock {
        let deadline = match timeout {
            Some(t) => Some(deadline_after(crate::time::now_ns(), t)),
            None => None,
        };
        let c = sk.common();
        let loop_res: R;
        loop {
            let seen = c.edge_gen.load();
            let re = poll_one(fd, ev);
            if re != 0 {
                if buf.len() >= 8 {
                    put_le16(&mut buf, 6, re);
                }
                loop_res = Ok(1);
                break;
            }
            if let Some(d) = deadline {
                if crate::time::now_ns() >= d {
                    loop_res = Ok(0);
                    break;
                }
            }
            if signal::pending_for_current() {
                loop_res = Err(ERESTARTSYS_NOHAND);
                break;
            }
            let step = match deadline {
                Some(d) => {
                    let cap = crate::time::now_ns().saturating_add(20_000_000);
                    Some(if d < cap { d } else { cap })
                }
                None => None,
            };
            c.wq.wait_until_deadline(|| c.edge_gen.load() != seen, step, true);
        }
        (loop_res, buf)
    } else {
        let in_buf = buf;
        let ft_opt = files().ok();
        let mut resolved: Vec<Option<Shared<File>>> = match vfs::vops::try_vec_with_capacity(nfds) {
            Some(v) => v,
            None => {
                let err_r: R = Err(ENOMEM);
                restore_mask(old, &err_r);
                return Err(ENOMEM);
            }
        };
        let mut watch_files: Vec<Shared<File>> = match vfs::vops::try_vec_with_capacity(nfds) {
            Some(v) => v,
            None => {
                let err_r: R = Err(ENOMEM);
                restore_mask(old, &err_r);
                return Err(ENOMEM);
            }
        };
        let mut ri: usize = 0;
        let max_slots = in_buf.len() / 8;
        while ri < nfds && ri < max_slots
            invariant
                0 <= ri <= nfds,
                0 <= ri <= max_slots,
                max_slots == in_buf@.len() / 8,
                8 * (max_slots as int) <= in_buf@.len(),
                in_buf@.len() <= usize::MAX as int,
            decreases nfds - ri,
        {
            proof {
                assert(8 * (ri as int) + 4 <= in_buf@.len());
            }
            let fd = read_i32_le_at(&in_buf, 8 * ri);
            let f_opt = if fd >= 0 {
                if let Some(ref ft) = ft_opt {
                    match ft.get_fd(fd) {
                        Ok(f) => {
                            watch_files.push(f.clone());
                            Some(f)
                        }
                        Err(_) => None,
                    }
                } else {
                    None
                }
            } else {
                None
            };
            resolved.push(f_opt);
            ri += 1;
        }
        let out_lock = SpinLock::new(&PPOLL_BUF_CLASS, in_buf.clone());
        let res = crate::anon::poll_wait_event_driven_files(&watch_files, false, || {
            let mut local = in_buf.clone();
            let blen = local.len();
            let max_slots = blen / 8;
            let mut n = 0usize;
            let mut i: usize = 0;
            while i < nfds && i < max_slots && i < resolved.len()
                invariant
                    0 <= i <= nfds,
                    0 <= i <= max_slots,
                    0 <= i <= resolved@.len(),
                    max_slots == blen / 8,
                    blen == local@.len(),
                    n <= i,
                decreases nfds - i,
            {
                let base_off = 8 * i;
                let fd = read_i32_le_at(&local, base_off);
                let ev = read_u16_le_at(&local, base_off + 4);
                let re = if fd < 0 {
                    0
                } else {
                    match &resolved[i] {
                        Some(f) => poll_file(f, ev),
                        None => POLLNVAL,
                    }
                };
                put_le16(&mut local, base_off + 6, re);
                if re != 0 { n += 1; }
                i += 1;
            }
            *out_lock.lock_irqsave() = local;
            Ok(n)
        }, timeout, 0);
        let out_buf = out_lock.lock_irqsave().clone();
        (res, out_buf)
    };
    restore_mask(old, &r);
    let n = r?;
    if n > 0 {
        let blen = buf.len();
        let max_slots = blen / 8;
        let mut i: usize = 0;
        while i < nfds && i < max_slots
            invariant
                0 <= i <= nfds,
                0 <= i <= max_slots,
                max_slots == blen / 8,
                blen == buf@.len(),
            decreases nfds - i,
        {
            let base_off = 8 * i;
            let re = read_u16_le_at(&buf, base_off + 6);
            if re & (POLLERR | POLLPRI) != 0 {
                let fd = read_i32_le_at(&buf, base_off);
                let ev = read_u16_le_at(&buf, base_off + 4);
                if let Ok(f) = file(fd) { let _ = poll_file_ex(&f, ev, true); }
            }
            i += 1;
        }
    }
    match copy_to_user(fds, &buf) {
        Ok(_) => Ok(n),
        Err(e) => Err(efault(e)),
    }
}

/// epoll_pwait's wait: `check` until it counts something, the timeout, or
/// a signal, with the given mask in force meanwhile.
#[allow(dead_code)]
pub fn poll_wait(check: impl Fn() -> Result<usize, i32>, timeout_ns: Option<u64>, sigmask: u64) -> (res: Result<usize, i32>)
    requires
        check.requires(()),
{
    let old = swap_mask(sigmask)?;
    let r = crate::anon::poll_wait_event_driven(check, timeout_ns, 0);
    restore_mask(old, &r);
    match r {
        Ok(n) => Ok(n as usize),
        Err(e) => Err(e),
    }
}

fn swap_mask(sigmask: u64) -> Result<Option<u64>, i32> {
    if sigmask == 0 { return Ok(None); }
    require_user_range(sigmask, 8)?;
    let t = match current_thread() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    let m: u64 = match read_val(sigmask) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    Ok(Some(t.sigmask.swap(m & !((1 << 8) | (1 << 18)))))
}

fn restore_mask(old: Option<u64>, r: &R) {
    let old = match old {
        Some(x) => x,
        None => return,
    };
    let t = match current_thread() {
        Some(x) => x,
        None => return,
    };
    let interrupted = match r {
        Err(e) => signal::call_mask_outlives_return(*e),
        Ok(_) => false,
    };
    if interrupted {
        *t.saved_mask.lock_irqsave() = Some(old);
        t.has_saved_mask.store(true);
    } else {
        t.sigmask.store(old);
    }
}

fn vec_u64_zeroed(n: usize) -> (v: Vec<u64>)
    ensures v@.len() == n,
{
    let mut v: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant v@.len() == i, 0 <= i <= n,
        decreases n - i,
    {
        v.push(0u64);
        i += 1;
    }
    v
}

fn pselect_load_mask(p: u64, words: usize) -> (res: Result<Vec<u64>, i32>)
    ensures res.is_ok() ==> res.unwrap()@.len() == words,
{
    let mut v = Vec::new();
    if p != 0 {
        let mut i: usize = 0;
        while i < words
            invariant
                0 <= i <= words,
                v@.len() == i,
            decreases words - i,
        {
            let addr = match p.checked_add((i as u64).saturating_mul(8)) {
                Some(a) => a,
                None => return Err(EFAULT),
            };
            let w: u64 = match read_val(addr) {
                Ok(x) => x,
                Err(e) => return Err(efault(e)),
            };
            v.push(w);
            i += 1;
        }
    } else {
        v = vec_u64_zeroed(words);
    }
    Ok(v)
}

fn pselect_store_mask(p: u64, v: &Vec<u64>, words: usize) -> Result<(), i32> {
    if p == 0 { return Ok(()); }
    let mut i: usize = 0;
    while i < words && i < v.len()
        invariant
            0 <= i <= words,
            0 <= i <= v@.len(),
        decreases words - i,
    {
        let addr = match p.checked_add((i as u64).saturating_mul(8)) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        match write_val(addr, &v[i]) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        i += 1;
    }
    Ok(())
}

fn sys_pselect6(nfds: usize, rd: u64, wr: u64, ex: u64, tmo: u64, sig: u64) -> R {
    let _ = validate_pselect6_nfds(nfds, rlimit_nofile())?;
    if nfds > usize::MAX / 2 { return Err(EINVAL); }
    // core_sys_select(): n is cut to the fd table's size, max_fds, and bits
    // past it are neither read nor written back. Linux's table holds 64 fds,
    // then 128 << k (alloc_fdtable()); the masks stay proportional to it.
    // Up to 64 the cut never applies, so the table is not locked for it.
    let nfds = if nfds <= 64 { nfds } else {
        let tlen = match files() {
            Ok(ft) => ft.fds_len(),
            Err(_) => 0,
        };
        let mut max_fds: usize = 64;
        while max_fds < tlen && max_fds < nfds
            invariant
                64 <= max_fds,
                nfds <= usize::MAX / 2,
            decreases usize::MAX - max_fds,
        {
            max_fds = if max_fds == 64 { 128 } else { max_fds * 2 };
        }
        if nfds > max_fds { max_fds } else { nfds }
    };
    let words = validate_pselect6_nfds(nfds, rlimit_nofile())?;
    // Fast scalar path for nfds <= 64 and no sigmask swap (zero 640B array init,
    // grouped per-stripe FD lock).
    if words == 1 && sig == 0 {
        let mut ri0: u64 = 0;
        let mut wi0: u64 = 0;
        let mut xi0: u64 = 0;
        if rd != 0 {
            ri0 = match read_val::<u64>(rd) { Ok(x) => x, Err(e) => return Err(efault(e)) };
        }
        if wr != 0 {
            wi0 = match read_val::<u64>(wr) { Ok(x) => x, Err(e) => return Err(efault(e)) };
        }
        if ex != 0 {
            xi0 = match read_val::<u64>(ex) { Ok(x) => x, Err(e) => return Err(efault(e)) };
        }
        let timeout = if tmo != 0 { Some(get_ts(tmo)?) } else { None };
        if let Ok(ft) = files() {
            if let Some(res) = ft.poll_pipes_word(ri0, wi0, xi0, nfds) {
                let (ro0, wo0, ready_n) = res?;
                if ready_n > 0 || timeout == Some(0) {
                    if rd != 0 {
                        if let Err(e) = write_val(rd, &ro0) { return Err(efault(e)); }
                    }
                    if wr != 0 {
                        if let Err(e) = write_val(wr, &wo0) { return Err(efault(e)); }
                    }
                    if ex != 0 {
                        let z: u64 = 0;
                        if let Err(e) = write_val(ex, &z) { return Err(efault(e)); }
                    }
                    let r_i64 = if ready_n <= (i64::MAX as usize) { ready_n as i64 } else { i64::MAX };
                    return Ok(r_i64);
                }
            }
        }
    }
    // Zero-alloc single-table-lock fast path for nfds <= 1024 and no sigmask swap.
    if words <= 16 && sig == 0 {
        let mut ri = [0u64; 16];
        let mut wi = [0u64; 16];
        let mut xi = [0u64; 16];
        let mut wi_idx: usize = 0;
        while wi_idx < words
            invariant 0 <= wi_idx <= words, words <= 16,
            decreases words - wi_idx,
        {
            let byte_off = (wi_idx as u64).saturating_mul(8);
            if rd != 0 {
                let addr = match rd.checked_add(byte_off) { Some(a) => a, None => return Err(EFAULT) };
                ri[wi_idx] = match read_val::<u64>(addr) { Ok(x) => x, Err(e) => return Err(efault(e)) };
            }
            if wr != 0 {
                let addr = match wr.checked_add(byte_off) { Some(a) => a, None => return Err(EFAULT) };
                wi[wi_idx] = match read_val::<u64>(addr) { Ok(x) => x, Err(e) => return Err(efault(e)) };
            }
            if ex != 0 {
                let addr = match ex.checked_add(byte_off) { Some(a) => a, None => return Err(EFAULT) };
                xi[wi_idx] = match read_val::<u64>(addr) { Ok(x) => x, Err(e) => return Err(efault(e)) };
            }
            wi_idx += 1;
        }
        let timeout = if tmo != 0 { Some(get_ts(tmo)?) } else { None };
        if let Ok(ft) = files() {
            let mut ro = [0u64; 16];
            let mut wo = [0u64; 16];
            let mut ready_n: usize = 0;
            let mut fast_ok = true;
            let mut bad_fd = false;
            {
                let mut w: usize = 0;
                while w < words
                    invariant 0 <= w <= words, words <= 16,
                    decreases words - w,
                {
                    let mut bits = ri[w] | wi[w] | xi[w];
                    let base_fd = w * 64;
                    if base_fd >= nfds {
                        break;
                    }
                    let rem = nfds - base_fd;
                    if rem < 64 {
                        let sh_rem = rem as u64;
                        proof {
                            assert(sh_rem < 64u64 ==> ((1u64 << sh_rem) >= 1u64)) by (bit_vector);
                        }
                        bits &= (1u64 << sh_rem) - 1u64;
                    }
                    while bits != 0
                        invariant w < words, words <= 16, base_fd == w * 64,
                        decreases bits,
                    {
                        let bit_idx = bits.trailing_zeros() as usize;
                        if bit_idx >= 64 {
                            break;
                        }
                        let b = 1u64 << (bit_idx as u64);
                        proof {
                            assert(bits > 0u64 ==> (bits & sub(bits, 1u64)) < bits) by (bit_vector);
                        }
                        bits = bits & (bits - 1u64);
                        let fd = base_fd + bit_idx;
                        let got: u16 = match ft.poll_pipe_fast(fd) {
                            Some(Some(raw)) => {
                                let want = (if (ri[w] & b) != 0 { POLLIN } else { 0 })
                                    | (if (wi[w] & b) != 0 { POLLOUT } else { 0 });
                                poll_mask_revents(raw, want)
                            }
                            Some(None) => {
                                bad_fd = true;
                                break;
                            }
                            None => {
                                fast_ok = false;
                                break;
                            }
                        };
                        if (ri[w] & b) != 0 && (got & (POLLIN | POLLHUP | POLLERR)) != 0 {
                            ro[w] |= b;
                            ready_n = ready_n.saturating_add(1);
                        }
                        if (wi[w] & b) != 0 && (got & (POLLOUT | POLLERR)) != 0 {
                            wo[w] |= b;
                            ready_n = ready_n.saturating_add(1);
                        }
                    }
                    if bad_fd || !fast_ok {
                        break;
                    }
                    w += 1;
                }
            }
            if bad_fd {
                return Err(EBADF);
            }
            if fast_ok && (ready_n > 0 || timeout == Some(0)) {
                let mut si: usize = 0;
                while si < words
                    invariant 0 <= si <= words, words <= 16,
                    decreases words - si,
                {
                    let byte_off = (si as u64).saturating_mul(8);
                    if rd != 0 {
                        let addr = match rd.checked_add(byte_off) { Some(a) => a, None => return Err(EFAULT) };
                        if let Err(e) = write_val(addr, &ro[si]) { return Err(efault(e)); }
                    }
                    if wr != 0 {
                        let addr = match wr.checked_add(byte_off) { Some(a) => a, None => return Err(EFAULT) };
                        if let Err(e) = write_val(addr, &wo[si]) { return Err(efault(e)); }
                    }
                    if ex != 0 {
                        let addr = match ex.checked_add(byte_off) { Some(a) => a, None => return Err(EFAULT) };
                        let z: u64 = 0;
                        if let Err(e) = write_val(addr, &z) { return Err(efault(e)); }
                    }
                    si += 1;
                }
                let r_i64 = if ready_n <= (i64::MAX as usize) { ready_n as i64 } else { i64::MAX };
                return Ok(r_i64);
            }
        }
    }
    let ri = pselect_load_mask(rd, words)?;
    let wi = pselect_load_mask(wr, words)?;
    let xi = pselect_load_mask(ex, words)?;
    let timeout = if tmo != 0 { Some(get_ts(tmo)?) } else { None };
    let mask = if sig != 0 {
        require_user_range(sig, 8)?;
        match read_val::<u64>(sig) {
            Ok(s) => s,
            Err(e) => return Err(efault(e)),
        }
    } else {
        0
    };
    let old = swap_mask(mask)?;
    let ft = match files() {
        Ok(ft) => ft,
        Err(e) => {
            let err_r: R = Err(e);
            restore_mask(old, &err_r);
            return Err(e);
        }
    };
    let mut watch_entries: Vec<(usize, u64, u16, bool, bool, Shared<File>)> = Vec::new();
    let mut watch_files: Vec<Shared<File>> = Vec::new();
    {
        let mut w: usize = 0;
        while w < words
            invariant
                0 <= w <= words,
                words == ri@.len(),
                words == wi@.len(),
                words == xi@.len(),
                nfds <= usize::MAX / 2,
            decreases words - w,
        {
            let base_fd = w.saturating_mul(64);
            if base_fd >= nfds {
                break;
            }
            let mut bits = ri[w] | wi[w] | xi[w];
            let rem = nfds - base_fd;
            if rem < 64 {
                let sh_rem = rem as u64;
                proof {
                    assert(sh_rem < 64u64 ==> ((1u64 << sh_rem) >= 1u64)) by (bit_vector);
                }
                bits &= (1u64 << sh_rem) - 1u64;
            }
            while bits != 0
                invariant
                    w < words,
                    words == ri@.len(),
                    words == wi@.len(),
                    words == xi@.len(),
                    base_fd < nfds,
                    nfds <= usize::MAX / 2,
                decreases bits,
            {
                let bit_idx = bits.trailing_zeros() as usize;
                if bit_idx >= 64 {
                    break;
                }
                let b = 1u64 << (bit_idx as u64);
                proof {
                    assert(bits > 0u64 ==> (bits & sub(bits, 1u64)) < bits) by (bit_vector);
                }
                bits = bits & (bits - 1u64);
                let fd = base_fd + bit_idx;
                if fd > (i32::MAX as usize) {
                    let err_r: R = Err(EBADF);
                    restore_mask(old, &err_r);
                    return Err(EBADF);
                }
                let want_r = (ri[w] & b) != 0;
                let want_w = (wi[w] & b) != 0;
                let want = (if want_r { POLLIN } else { 0 }) | (if want_w { POLLOUT } else { 0 });
                let f = match ft.get_fd(fd as i32) {
                    Ok(f) => f,
                    Err(_) => {
                        let err_r: R = Err(EBADF);
                        restore_mask(old, &err_r);
                        return Err(EBADF);
                    }
                };
                watch_files.push(f.clone());
                watch_entries.push((w, b, want, want_r, want_w, f));
            }
            w += 1;
        }
    }
    let out_lock = SpinLock::new(&PPOLL_BUF_CLASS, (vec_u64_zeroed(words), vec_u64_zeroed(words)));
    let xo = vec_u64_zeroed(words);
    let r = crate::anon::poll_wait_event_driven_files(&watch_files, false, || {
        let mut ro_l = vec_u64_zeroed(words);
        let mut wo_l = vec_u64_zeroed(words);
        let mut n = 0usize;
        let mut ei: usize = 0;
        let nent = watch_entries.len();
        while ei < nent
            invariant
                0 <= ei <= nent,
                nent == watch_entries@.len(),
                ro_l@.len() == words,
                wo_l@.len() == words,
            decreases nent - ei,
        {
            let (w, b, want, want_r, want_w, ref f) = watch_entries[ei];
            if w < ro_l.len() && w < wo_l.len() {
                let got = poll_file(f, want);
                if want_r && got & (POLLIN | POLLHUP | POLLERR) != 0 {
                    let next_r = ro_l[w] | b;
                    vfs::vops::vec_set(&mut ro_l, w, next_r);
                    n = n.saturating_add(1);
                }
                if want_w && got & (POLLOUT | POLLERR) != 0 {
                    let next_w = wo_l[w] | b;
                    vfs::vops::vec_set(&mut wo_l, w, next_w);
                    n = n.saturating_add(1);
                }
            }
            ei += 1;
        }
        if n > 0 {
            let mut og = out_lock.lock_irqsave();
            og.0 = ro_l;
            og.1 = wo_l;
        }
        Ok(n)
    }, timeout, 0);
    restore_mask(old, &r);
    let n = r?;
    let (ro, wo) = {
        let og = out_lock.lock_irqsave();
        (og.0.clone(), og.1.clone())
    };
    pselect_store_mask(rd, &ro, words)?;
    pselect_store_mask(wr, &wo, words)?;
    pselect_store_mask(ex, &xo, words)?;
    Ok(n)
}

// ---- dispatch ---------------------------------------------------------------------

fn ids_out(v: &[(u64, u32)]) -> R {
    let mut i: usize = 0;
    while i < v.len()
        decreases v.len() - i,
    {
        let (a, x) = v[i];
        if a != 0 {
            require_user_range(a, 4)?;
            match write_val(a, &x) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
        }
        i += 1;
    }
    Ok(0)
}

/// capget(2): the full set for an effective uid of 0, none otherwise.
fn sys_capget(hdr: u64, data: u64) -> R {
    const V3: u32 = 0x2008_0522;
    const V1: u32 = 0x1998_0330;
    require_user_range(hdr, 8)?;
    let h: [u32; 2] = match read_val(hdr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let words: usize = match h[0] {
        V3 | 0x2007_1026 => 2,
        V1 => 1,
        _ => {
            match write_val(hdr, &V3) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
            return if data == 0 { Ok(0) } else { Err(EINVAL) };
        }
    };
    let pid = h[1] as i32;
    if pid < 0 { return Err(EINVAL); }
    let p_opt = if pid == 0 { current_process() } else { process::find_process(pid as u32) };
    let p = match p_opt {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    if data == 0 { return Ok(0); }
    require_user_range(data, 12 * words)?;
    // cap_get_target_pid(): pid 0 is the calling thread's own credentials.
    let c = if pid == 0 { crate::perm::current() } else { p.cred() };
    let sets = [c.cap_eff, c.cap_prm, c.cap_inh];
    let mut w: usize = 0;
    while w < words
        invariant
            0 <= w <= words,
            words <= 2usize,
        decreases words - w,
    {
        let sh = (32usize * w) as u64;
        let v: [u32; 3] = [(sets[0] >> sh) as u32, (sets[1] >> sh) as u32, (sets[2] >> sh) as u32];
        match write_val(data.saturating_add(12 * (w as u64)), &v) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
        w += 1;
    }
    Ok(0)
}

/// capset(2): only the calling process, by cap_capset()'s rules.
fn sys_capset(hdr: u64, data: u64) -> R {
    const V1: u32 = 0x1998_0330;
    require_user_range(hdr, 8)?;
    let h: [u32; 2] = match read_val(hdr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let words: usize = match h[0] {
        0x2008_0522 | 0x2007_1026 => 2,
        V1 => 1,
        _ => {
            match write_val(hdr, &0x2008_0522u32) {
                Ok(_) => {}
                Err(e) => return Err(efault(e)),
            }
            return Err(EINVAL);
        }
    };
    let me = match current_process() {
        Some(x) => x,
        None => return Err(EPERM),
    };
    if h[1] as i32 != 0 && h[1] != me.pid { return Err(EPERM); }
    require_user_range(data, 12 * words)?;
    let mut sets = [0u64; 3];
    let mut w: usize = 0;
    while w < words
        invariant
            0 <= w <= words,
            words <= 2usize,
        decreases words - w,
    {
        let d: [u32; 3] = match read_val(data.saturating_add(12 * (w as u64))) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        let sh = (32usize * w) as u64;
        sets[0] = sets[0] | ((d[0] as u64) << sh);
        sets[1] = sets[1] | ((d[1] as u64) << sh);
        sets[2] = sets[2] | ((d[2] as u64) << sh);
        w += 1;
    }
    if words == 1 {
        let c = crate::perm::current();
        sets[0] = sets[0] | (c.cap_eff & !0xffff_ffff);
        sets[1] = sets[1] | (c.cap_prm & !0xffff_ffff);
        sets[2] = sets[2] | (c.cap_inh & !0xffff_ffff);
    }
    crate::perm::capset(sets[0] & crate::perm::CAP_FULL, sets[1] & crate::perm::CAP_FULL, sets[2] & crate::perm::CAP_FULL)?;
    Ok(0)
}

fn sys_reboot(magic1: u32, magic2: u32, cmd: u32) -> R {
    require_cap(crate::perm::has(22))?; // CAP_SYS_BOOT
    if magic1 != 0xfee1dead || (magic2 != 672274793 && magic2 != 85072278 && magic2 != 369367448 && magic2 != 537993216) {
        return Err(EINVAL);
    }
    match cmd {
        0x4321fedc | 0xcdef0123 => {
            crate::procfs::flush_kmsg_console_sync();
            let _ = ns().unmount_all();
            report_enosys();
            let mut l = crate::console::KLine::new();
            l.push_str("reboot: Power down");
            l.print_line();
            crate::psci::system_off(true)
        }
        0x01234567 | 0xa1b2c3d4 => {
            crate::procfs::flush_kmsg_console_sync();
            let _ = ns().unmount_all();
            report_enosys();
            let mut l = crate::console::KLine::new();
            l.push_str("reboot: Restarting system");
            l.print_line();
            crate::psci::system_reset()
        }
        0 | 0x89abcdef => Ok(0), // CAD off/on
        0x45584543 => {
            crate::procfs::flush_kmsg_console_sync();
            report_enosys();
            crate::kexec_pm::sys_kexec_reboot()
        }
        _ => Err(EINVAL),
    }
}

fn sched_target(pid: i32) -> Result<(Option<Arc<process::Thread>>, Arc<process::Process>), i32> {
    if pid < 0 { return Err(EINVAL); }
    if pid == 0 {
        let th = match current_thread() {
            Some(x) => x,
            None => return Err(ESRCH),
        };
        let p = th.process.clone();
        return Ok((Some(th), p));
    }
    let hpid = match crate::nsproxy::host_pid_for_current(pid as u32) {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    if let Some(th) = process::TIDS.lock_irqsave().get(&hpid).cloned() {
        let p = th.process.clone();
        return Ok((Some(th), p));
    }
    match process::find_process(hpid) {
        Some(p) => Ok((None, p)),
        None => Err(ESRCH),
    }
}

fn check_sched_perm(tp: &process::Process, pol: u32, prio: i32) -> Result<(), i32> {
    if (pol == 1 || pol == 2 || pol == 6) && !crate::perm::has(crate::perm::CAP_SYS_NICE) {
        let rtlim = tp.rlimits.lock_irqsave()[14][0];
        let c = crate::perm::current();
        let tc = tp.cred();
        let same = c.euid == tc.euid || c.euid == tc.uid;
        if !same || pol == 6 || (prio as u64) > rtlim || rtlim == 0 {
            return Err(EPERM);
        }
    }
    let c = crate::perm::current();
    let tc = tp.cred();
    let uns = tp.ns.lock_irqsave().user.clone();
    if !crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SYS_NICE) && c.euid != tc.euid && c.euid != tc.uid {
        return Err(EPERM);
    }
    Ok(())
}

fn sys_sched_setparam(pid: i32, param_ptr: u64) -> R {
    let (th, tp) = sched_target(pid)?;
    if param_ptr == 0 { return Err(EINVAL); }
    require_user_range(param_ptr, 4)?;
    let prio: i32 = match read_val(param_ptr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    let cur_pol = match &tk {
        Some(k) => k.policy.load(),
        None => tp.sched_policy.load(),
    };
    let pol = cur_pol & !0x4000_0000;
    match pol {
        0 | 3 | 5 => if prio != 0 { return Err(EINVAL); }
        1 | 2 => if prio < 1 || prio > 99 { return Err(EINVAL); }
        _ => return Err(EINVAL),
    }
    check_sched_perm(&tp, pol, prio)?;
    let stored_pol = cur_pol | (tp.sched_policy.load() & 0x4000_0000);
    let dl = *tp.sched_dl.lock_irqsave();
    let is_leader = match &th {
        Some(t) => t.tid == tp.pid,
        None => true,
    };
    if is_leader {
        tp.sched_prio.store(prio);
    }
    if let Some(k) = tk {
        sched::set_task_scheduler(&k, stored_pol, prio, dl);
    } else {
        let ths = tp.threads.lock_irqsave().clone();
        let mut i: usize = 0;
        while i < ths.len()
            decreases ths.len() - i,
        {
            if let Some(k) = ths[i].task_get() {
                sched::set_task_scheduler(&k, stored_pol, prio, dl);
            }
            i += 1;
        }
    }
    Ok(0)
}

fn sys_sched_setscheduler(pid: i32, policy: u32, param_ptr: u64) -> R {
    let (th, tp) = sched_target(pid)?;
    if param_ptr == 0 { return Err(EINVAL); }
    require_user_range(param_ptr, 4)?;
    let prio: i32 = match read_val(param_ptr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    let pol = policy & !0x4000_0000;
    match pol {
        0 | 3 | 5 => if prio != 0 { return Err(EINVAL); }
        1 | 2 => if prio < 1 || prio > 99 { return Err(EINVAL); }
        _ => return Err(EINVAL),
    }
    check_sched_perm(&tp, pol, prio)?;
    let is_leader = match &th {
        Some(t) => t.tid == tp.pid,
        None => true,
    };
    if is_leader {
        tp.sched_policy.store(policy);
        tp.sched_prio.store(prio);
    }
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    if let Some(k) = tk {
        sched::set_task_scheduler(&k, policy, prio, [0; 3]);
    } else {
        let ths = tp.threads.lock_irqsave().clone();
        let mut i: usize = 0;
        while i < ths.len()
            decreases ths.len() - i,
        {
            if let Some(k) = ths[i].task_get() {
                sched::set_task_scheduler(&k, policy, prio, [0; 3]);
            }
            i += 1;
        }
    }
    Ok(0)
}

fn sys_sched_getscheduler(pid: i32) -> R {
    let (th, tp) = sched_target(pid)?;
    let tp_pol = tp.sched_policy.load();
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    let is_leader = match &th {
        Some(t) => t.tid == tp.pid,
        None => true,
    };
    let pol = match tk {
        Some(k) => {
            let base = k.policy.load();
            let reset = if is_leader { tp_pol & 0x4000_0000 } else { 0 };
            base | reset
        }
        None => tp_pol,
    };
    Ok(pol as i64)
}

fn sys_sched_getparam(pid: i32, param_ptr: u64) -> R {
    let (th, tp) = sched_target(pid)?;
    if param_ptr == 0 { return Err(EINVAL); }
    require_user_range(param_ptr, 4)?;
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    let prio = match tk {
        Some(k) => k.rt_prio.load(),
        None => tp.sched_prio.load(),
    };
    match write_val(param_ptr, &prio) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

fn sys_sched_setaffinity(pid: i32, sz: usize, mask_ptr: u64) -> R {
    let (th, tp) = sched_target(pid)?;
    let c = crate::perm::current();
    let tc = tp.cred();
    let uns = tp.ns.lock_irqsave().user.clone();
    if !crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SYS_NICE) && c.euid != tc.euid && c.euid != tc.uid {
        return Err(EPERM);
    }
    if sz == 0 || sz > 4096 { return Err(EINVAL); }
    let n = if sz < 8 { sz } else { 8 };
    require_user_range(mask_ptr, n)?;
    let mut b = [0u8; 8];
    match copy_from_user(&mut b[..n], mask_ptr) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    let req = read_u64_le_at(&b, 0) & crate::smp::online_mask();
    if req == 0 { return Err(EINVAL); }
    let eff = crate::cgroup::effective_cpu_mask(tp.pid, req) & crate::smp::online_mask();
    if eff == 0 { return Err(EINVAL); }
    let is_leader = match &th {
        Some(t) => t.tid == tp.pid,
        None => true,
    };
    if is_leader {
        tp.cpu_affinity.store(eff);
    }
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    if let Some(k) = tk {
        sched::set_task_affinity(&k, eff);
    } else {
        let ths = tp.threads.lock_irqsave().clone();
        let mut i: usize = 0;
        while i < ths.len()
            decreases ths.len() - i,
        {
            if let Some(k) = ths[i].task_get() {
                sched::set_task_affinity(&k, eff);
            }
            i += 1;
        }
    }
    Ok(0)
}

fn sys_sched_getaffinity(pid: i32, sz: usize, mask_ptr: u64) -> R {
    let (th, tp) = sched_target(pid)?;
    if sz == 0 || sz & 7 != 0 { return Err(EINVAL); }
    require_user_range(mask_ptr, 8)?;
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    let allowed = match tk {
        Some(k) => k.allowed.load(),
        None => tp.cpu_affinity.load(),
    };
    let cg_online = crate::cgroup::effective_cpu_mask(tp.pid, crate::smp::online_mask()) & crate::smp::online_mask();
    let m = if (allowed & cg_online) != 0 { allowed & cg_online } else { cg_online };
    let mb = vfs::vops::u64_to_le(m);
    match copy_to_user(mask_ptr, &mb) {
        Ok(_) => Ok(8),
        Err(e) => Err(efault(e)),
    }
}

fn sys_sched_rr_get_interval(pid: i32, tp_ptr: u64) -> R {
    let (th, tp) = sched_target(pid)?;
    if tp_ptr == 0 { return Err(EFAULT); }
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    let pol = match tk {
        Some(k) => k.policy.load(),
        None => tp.sched_policy.load(),
    } & !0x4000_0000;
    let ns = sched::sched_rr_interval_ns(pol);
    put_ts(tp_ptr, ns)?;
    Ok(0)
}

fn sys_sched_setattr(pid: i32, uattr: u64, flags: u32) -> R {
    if flags != 0 || uattr == 0 { return Err(EINVAL); }
    require_user_range(uattr, 48)?;
    let sz: u32 = match read_val(uattr) {
        Ok(x) => x,
        Err(e) => return Err(efault(e)),
    };
    if sz != 0 && sz < 48 { return Err(EINVAL); }
    if sz > 4096 { return Err(E2BIG); }
    let copy_len = if sz >= 56 { 56usize } else { 48usize };
    if copy_len > 48 {
        require_user_range(uattr, 56)?;
    }
    let mut b = [0u8; 56];
    match copy_from_user(&mut b[..copy_len], uattr) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    let pol_raw = read_u32_le_at(&b, 4);
    let sflags = read_u64_le_at(&b, 8);
    let nice = read_i32_le_at(&b, 16);
    let prio = read_u32_le_at(&b, 20) as i32;
    let runtime = read_u64_le_at(&b, 24);
    let deadline = read_u64_le_at(&b, 32);
    let period = read_u64_le_at(&b, 40);
    let req_umin = if copy_len >= 56 { read_u32_le_at(&b, 48) } else { 0 };
    let req_umax = if copy_len >= 56 { read_u32_le_at(&b, 52) } else { sched::UCLAMP_MAX_VAL };
    if sflags & !sched::SCHED_FLAG_ALL_SUPPORTED != 0 { return Err(EINVAL); }
    let has_uclamp = (sflags & sched::SCHED_FLAG_UTIL_CLAMP) != 0;
    if has_uclamp && copy_len < 56 { return Err(EINVAL); }
    let (th, tp) = sched_target(pid)?;
    let keep_policy = (sflags & sched::SCHED_FLAG_KEEP_POLICY) != 0;
    let keep_params = (sflags & sched::SCHED_FLAG_KEEP_PARAMS) != 0;
    let cur_pol_raw = tp.sched_policy.load();
    let eff_pol_raw = if keep_policy { cur_pol_raw } else { pol_raw };
    let pol = eff_pol_raw & !0x4000_0000;
    let eff_nice = if keep_params {
        match &th { Some(t) => t.nice.load(), None => tp.nice.load() }
    } else {
        nice
    };
    let eff_prio = if keep_params { tp.sched_prio.load() } else { prio };
    let cur_dl = *tp.sched_dl.lock_irqsave();
    let eff_rt_in = if keep_params { cur_dl[0] } else { runtime };
    let eff_dl_in = if keep_params { cur_dl[1] } else { deadline };
    let eff_pr_in = if keep_params { cur_dl[2] } else { period };

    if !keep_policy || !keep_params {
        match pol {
            0 | 3 | 5 => {
                if (!keep_params && eff_prio != 0) || eff_nice < -20 || eff_nice > 19 { return Err(EINVAL); }
            }
            1 | 2 => {
                if eff_prio < 1 || eff_prio > 99 { return Err(EINVAL); }
            }
            6 => {
                if eff_prio != 0 || eff_rt_in == 0 || eff_rt_in > eff_dl_in || (eff_pr_in != 0 && eff_dl_in > eff_pr_in) {
                    return Err(EINVAL);
                }
            }
            _ => return Err(EINVAL),
        }
        check_sched_perm(&tp, pol, eff_prio)?;
    }

    let cur_umin = match &th { Some(t) => t.uclamp_min.load(), None => tp.uclamp_min.load() };
    let cur_umax = match &th { Some(t) => t.uclamp_max.load(), None => tp.uclamp_max.load() };
    let new_umin = if (sflags & sched::SCHED_FLAG_UTIL_CLAMP_MIN) != 0 { req_umin } else { cur_umin };
    let new_umax = if (sflags & sched::SCHED_FLAG_UTIL_CLAMP_MAX) != 0 { req_umax } else { cur_umax };
    if has_uclamp {
        sched::validate_uclamp_pair(new_umin, new_umax)?;
    }

    let stored_pol = pol | if (eff_pol_raw & 0x4000_0000 != 0) || (sflags & sched::SCHED_FLAG_RESET_ON_FORK != 0) {
        0x4000_0000
    } else {
        0
    };
    let eff_period = if eff_pr_in == 0 { eff_dl_in } else { eff_pr_in };
    let dl_arr = if pol == 6 { [eff_rt_in, eff_dl_in, eff_period] } else { [0; 3] };
    let is_normal = pol == 0 || pol == 3 || pol == 5;
    let is_leader = match &th {
        Some(t) => t.tid == tp.pid,
        None => true,
    };
    if is_leader {
        if !keep_policy || !keep_params || (sflags & sched::SCHED_FLAG_RESET_ON_FORK != 0) {
            tp.sched_policy.store(stored_pol);
            if !keep_params {
                tp.sched_prio.store(eff_prio);
                *tp.sched_dl.lock_irqsave() = dl_arr;
                if is_normal { tp.nice.store(eff_nice); }
            }
        }
        if has_uclamp {
            tp.uclamp_min.store(new_umin);
            tp.uclamp_max.store(new_umax);
        }
    }
    let cg_id = crate::cgroup::current_v2_id();
    if let Some(ref t) = th {
        if !keep_params && is_normal { t.nice.store(eff_nice); }
        if has_uclamp {
            t.uclamp_min.store(new_umin);
            t.uclamp_max.store(new_umax);
        }
        if let Some(k) = t.task_get() {
            if !keep_params && is_normal { k.set_nice(eff_nice); }
            if has_uclamp {
                sched::set_task_uclamp(&k, new_umin, new_umax, cg_id);
            }
            if !keep_policy || !keep_params {
                sched::set_task_scheduler(&k, stored_pol, eff_prio, dl_arr);
            }
        }
    } else {
        let ths = tp.threads.lock_irqsave().clone();
        let mut i: usize = 0;
        while i < ths.len()
            decreases ths.len() - i,
        {
            let t = &ths[i];
            if !keep_params && is_normal { t.nice.store(eff_nice); }
            if has_uclamp {
                t.uclamp_min.store(new_umin);
                t.uclamp_max.store(new_umax);
            }
            if let Some(k) = t.task_get() {
                if !keep_params && is_normal { k.set_nice(eff_nice); }
                if has_uclamp {
                    sched::set_task_uclamp(&k, new_umin, new_umax, cg_id);
                }
                if !keep_policy || !keep_params {
                    sched::set_task_scheduler(&k, stored_pol, eff_prio, dl_arr);
                }
            }
            i += 1;
        }
    }
    if has_uclamp && crate::percpu::is_asymmetric_cpu() {
        if let Some(cur_p) = crate::process::current_process() {
            if cur_p.pid == tp.pid {
                sched::cond_resched();
            }
        }
    }
    Ok(0)
}

fn sys_sched_getattr(pid: i32, uattr: u64, size: u32, flags: u32) -> R {
    if flags != 0 || uattr == 0 || size < 48 || size > 4096 { return Err(EINVAL); }
    let out_sz: usize = if size >= 56 { 56 } else { 48 };
    require_user_range(uattr, out_sz)?;
    let (th, tp) = sched_target(pid)?;
    let mut b = [0u8; 56];
    let tp_pol = tp.sched_policy.load();
    let tk = match &th {
        Some(t) => t.task_get(),
        None => None,
    };
    let is_leader = match &th {
        Some(t) => t.tid == tp.pid,
        None => true,
    };
    let pol_raw = match &tk {
        Some(k) => {
            let base = k.policy.load();
            let reset = if is_leader { tp_pol & 0x4000_0000 } else { 0 };
            base | reset
        }
        None => tp_pol,
    };
    let prio = match &tk {
        Some(k) => k.rt_prio.load(),
        None => tp.sched_prio.load(),
    };
    let nice = match &tk {
        Some(k) => k.nice.load(),
        None => match &th {
            Some(t) => t.nice.load(),
            None => tp.nice.load(),
        },
    };
    let umin = match &tk {
        Some(k) => k.uclamp_min.load(),
        None => match &th {
            Some(t) => t.uclamp_min.load(),
            None => tp.uclamp_min.load(),
        },
    };
    let umax = match &tk {
        Some(k) => k.uclamp_max.load(),
        None => match &th {
            Some(t) => t.uclamp_max.load(),
            None => tp.uclamp_max.load(),
        },
    };
    let dl = match &tk {
        Some(k) => {
            if (pol_raw & !0x4000_0000) == sched::SCHED_DEADLINE {
                [k.dl_runtime.load(), k.dl_deadline.load(), k.dl_period.load()]
            } else {
                [0; 3]
            }
        }
        None => *tp.sched_dl.lock_irqsave(),
    };
    put_le32(&mut b, 0, out_sz as u32);
    put_le32(&mut b, 4, pol_raw & !0x4000_0000);
    let mut out_flags = if pol_raw & 0x4000_0000 != 0 { 1u64 } else { 0u64 };
    if out_sz >= 56 {
        if umin > 0 { out_flags |= sched::SCHED_FLAG_UTIL_CLAMP_MIN; }
        if umax < sched::UCLAMP_MAX_VAL { out_flags |= sched::SCHED_FLAG_UTIL_CLAMP_MAX; }
    }
    put_le64(&mut b, 8, out_flags);
    put_le32(&mut b, 16, nice as u32);
    put_le32(&mut b, 20, prio as u32);
    put_le64(&mut b, 24, dl[0]);
    put_le64(&mut b, 32, dl[1]);
    put_le64(&mut b, 40, dl[2]);
    put_le32(&mut b, 48, umin);
    put_le32(&mut b, 52, umax);
    match copy_to_user(uattr, &b[..out_sz]) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

fn priority_targets(which: i32, who: u32) -> Result<Vec<alloc::sync::Arc<process::Process>>, i32> {
    let cur = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let mut list: Vec<alloc::sync::Arc<process::Process>> = Vec::new();
    match which {
        0 => {
            let p = if who == 0 {
                cur
            } else {
                match process::find_process(who) {
                    Some(x) => x,
                    None => return Err(ESRCH),
                }
            };
            list.push(p);
        }
        1 => {
            let pg = if who == 0 { cur.pgid.load() } else { who };
            let procs = process::all_processes();
            let mut i: usize = 0;
            while i < procs.len()
                decreases procs.len() - i,
            {
                if procs[i].pgid.load() == pg {
                    list.push(procs[i].clone());
                }
                i += 1;
            }
        }
        2 => {
            let uid = if who == 0 { crate::perm::current().uid } else { who };
            let procs = process::all_processes();
            let mut i: usize = 0;
            while i < procs.len()
                decreases procs.len() - i,
            {
                if procs[i].cred().uid == uid {
                    list.push(procs[i].clone());
                }
                i += 1;
            }
        }
        _ => return Err(EINVAL),
    }
    if list.is_empty() { return Err(ESRCH); }
    Ok(list)
}

fn sys_getpriority(which: i32, who: u32) -> R {
    if which == 0 {
        let th = if who == 0 {
            match current_thread() {
                Some(x) => x,
                None => return Err(ESRCH),
            }
        } else {
            let hpid = match crate::nsproxy::host_pid_for_current(who) {
                Some(x) => x,
                None => return Err(ESRCH),
            };
            let found = process::TIDS.lock_irqsave().get(&hpid).cloned();
            if let Some(t) = found {
                t
            } else {
                let p = match process::find_process(hpid) {
                    Some(x) => x,
                    None => return Err(ESRCH),
                };
                let t = p.threads.lock_irqsave().first().cloned();
                match t {
                    Some(x) => x,
                    None => return Err(ESRCH),
                }
            }
        };
        let best = clamp_i32(th.nice.load(), -20, 19);
        return Ok((20 - best) as i64);
    }
    let targets = priority_targets(which, who)?;
    let mut best = 19i32;
    let mut i: usize = 0;
    while i < targets.len()
        invariant
            0 <= i <= targets@.len(),
            -20 <= best <= 19,
        decreases targets.len() - i,
    {
        let n = clamp_i32(targets[i].nice.load(), -20, 19);
        if n < best { best = n; }
        i += 1;
    }
    Ok((20 - best) as i64)
}

fn sys_setpriority(which: i32, who: u32, prio: i32) -> R {
    let n = clamp_i32(prio, -20, 19);
    let nice_rlim = (20i32 - n) as u64;
    let c = crate::perm::current();
    let can_nice = c.has(crate::perm::CAP_SYS_NICE);
    if which == 0 {
        let th = if who == 0 {
            match current_thread() {
                Some(x) => x,
                None => return Err(ESRCH),
            }
        } else {
            let hpid = match crate::nsproxy::host_pid_for_current(who) {
                Some(x) => x,
                None => return Err(ESRCH),
            };
            let found = process::TIDS.lock_irqsave().get(&hpid).cloned();
            if let Some(t) = found {
                t
            } else {
                let p = match process::find_process(hpid) {
                    Some(x) => x,
                    None => return Err(ESRCH),
                };
                let t = p.threads.lock_irqsave().first().cloned();
                match t {
                    Some(x) => x,
                    None => return Err(ESRCH),
                }
            }
        };
        let tc = th.process.cred();
        if c.euid != 0 && c.euid != tc.uid && c.euid != tc.euid && !can_nice {
            return Err(EPERM);
        }
        let rlim_nice = th.process.rlimits.lock_irqsave()[13][0];
        if n < th.nice.load() && !can_nice && nice_rlim > rlim_nice {
            return Err(EACCES);
        }
        th.nice.store(n);
        if th.tid == th.process.pid {
            th.process.nice.store(n);
        }
        if let Some(tk) = th.task_get() {
            tk.set_nice(n);
        }
        return Ok(0);
    }
    let targets = priority_targets(which, who)?;
    let mut pi: usize = 0;
    while pi < targets.len()
        decreases targets.len() - pi,
    {
        let tp = &targets[pi];
        let tc = tp.cred();
        if c.euid != 0 && c.euid != tc.uid && c.euid != tc.euid && !can_nice {
            return Err(EPERM);
        }
        let rlim_nice = tp.rlimits.lock_irqsave()[13][0];
        if n < tp.nice.load() && !can_nice && nice_rlim > rlim_nice {
            return Err(EACCES);
        }
        tp.nice.store(n);
        let ths = tp.threads.lock_irqsave().clone();
        let mut ti: usize = 0;
        while ti < ths.len()
            decreases ths.len() - ti,
        {
            let th = &ths[ti];
            th.nice.store(n);
            if let Some(tk) = th.task_get() {
                tk.set_nice(n);
            }
            ti += 1;
        }
        pi += 1;
    }
    Ok(0)
}

/// `AVOS_ENOSYS:` -- every unimplemented syscall a program made, by count.
pub fn report_enosys() {
    let mut s = String::new();
    let mut i: usize = 0;
    while i < NR_SYSCALLS
        decreases NR_SYSCALLS - i,
    {
        let n = load_enosys(i);
        if n > 0 {
            s.push(' ');
            s.push_str(&name(i));
            s.push('x');
            vfs::vops::push_dec_u64(&mut s, n as u64);
        }
        i += 1;
    }
    let mut l = crate::console::KLine::new();
    l.push_str("AVOS_ENOSYS:");
    l.push_str(if s.is_empty() { " none" } else { &s });
    l.print_line();
}

fn name(nr: usize) -> String {
    let n = match nr {
        19 => "eventfd2", 20 => "epoll_create1", 21 => "epoll_ctl", 22 => "epoll_pwait", 26 => "inotify_init1",
        27 => "inotify_add_watch", 30 => "ioprio_set", 31 => "ioprio_get", 32 => "flock", 41 => "pivot_root",
        47 => "fallocate", 51 => "chroot", 58 => "vhangup", 74 => "signalfd4",
        84 => "sync_file_range", 85 => "timerfd_create", 86 => "timerfd_settime", 87 => "timerfd_gettime",
        89 => "acct", 90 => "capget", 91 => "capset", 92 => "personality", 95 => "waitid",
        100 => "get_robust_list", 102 => "getitimer", 103 => "setitimer", 104 => "kexec_load", 105 => "init_module",
        106 => "delete_module", 107 => "timer_create", 108 => "timer_gettime", 109 => "timer_getoverrun",
        110 => "timer_settime", 111 => "timer_delete", 112 => "clock_settime", 116 => "syslog", 117 => "ptrace",
        118 => "sched_setparam", 119 => "sched_setscheduler", 120 => "sched_getscheduler", 121 => "sched_getparam",
        125 => "sched_get_priority_max", 126 => "sched_get_priority_min", 127 => "sched_rr_get_interval",
        136 => "rt_sigpending", 137 => "rt_sigtimedwait", 138 => "rt_sigqueueinfo", 140 => "setpriority", 141 => "getpriority",
        168 => "getcpu", 180..=185 => "mq_*",
        213 => "readahead", 217 => "add_key", 218 => "request_key", 219 => "keyctl", 223 => "fadvise64",
        224 => "swapon", 225 => "swapoff", 227 => "msync", 228 => "mlock", 229 => "munlock", 230 => "mlockall",
        231 => "munlockall", 232 => "mincore", 234 => "remap_file_pages", 235 => "mbind", 236 => "get_mempolicy",
        237 => "set_mempolicy", 238 => "migrate_pages", 239 => "move_pages", 240 => "rt_tgsigqueueinfo",
        241 => "perf_event_open", 242 => "accept4", 243 => "recvmmsg", 262 => "fanotify_init", 263 => "fanotify_mark",
        264 => "name_to_handle_at", 265 => "open_by_handle_at", 266 => "clock_adjtime", 267 => "syncfs", 268 => "setns",
        269 => "sendmmsg", 270 => "process_vm_readv", 271 => "process_vm_writev", 272 => "kcmp", 273 => "finit_module",
        274 => "sched_setattr", 275 => "sched_getattr", 276 => "renameat2", 277 => "seccomp", 279 => "memfd_create",
        280 => "bpf", 282 => "userfaultfd", 283 => "membarrier", 284 => "mlock2", 285 => "copy_file_range",
        286 => "preadv2", 287 => "pwritev2", 288 => "pkey_mprotect", 289 => "pkey_alloc", 290 => "pkey_free",
        292 => "io_pgetevents", 293 => "rseq", 294 => "kexec_file_load", 424 => "pidfd_send_signal",
        425..=427 => "io_uring_*", 428..=433 => "open_tree/fsmount family", 434 => "pidfd_open", 435 => "clone3",
        436 => "close_range", 437 => "openat2", 438 => "pidfd_getfd", 440 => "process_madvise", 441 => "epoll_pwait2",
        442 => "mount_setattr", 443 => "quotactl_fd", 444..=446 => "landlock_*", 447 => "memfd_secret",
        448 => "process_mrelease", 449 => "futex_waitv", 450 => "set_mempolicy_home_node", 451 => "cachestat",
        452 => "fchmodat2", 457 => "statmount", 458 => "listmount",
        459 => "lsm_get_self_attr", 460 => "lsm_set_self_attr", 461 => "lsm_list_modules",
        462 => "mseal", 468 => "file_getattr", 469 => "file_setattr", 472 => "fchroot",
        0..=4 => "io_setup family", 5..=16 => "xattr family",
        _ => {
            let mut s = String::from("syscall");
            vfs::vops::push_dec_u64(&mut s, nr as u64);
            return s;
        }
    };
    String::from(n)
}

enum UidCredOp {
    SetReuid(u32, u32),
    SetUid(u32),
    SetResuid(u32, u32, u32),
}

enum GidCredOp<'a> {
    SetRegid(u32, u32),
    SetGid(u32),
    SetResgid(u32, u32, u32),
    SetGroups(&'a [u32], bool, bool),
}

fn eval_uid_cred(prev: &crate::perm::Cred, secbits: u64, op: &UidCredOp) -> Result<(crate::perm::Cred, bool), i32> {
    let wf_prev = sanitize_cred_caps(prev);
    match op {
        UidCredOp::SetReuid(r, e) => cred_setreuid(&wf_prev, *r, *e, secbits),
        UidCredOp::SetUid(u) => cred_setuid(&wf_prev, *u, secbits),
        UidCredOp::SetResuid(r, e, s) => cred_setresuid(&wf_prev, *r, *e, *s, secbits),
    }
}

fn eval_gid_cred(prev: &crate::perm::Cred, op: &GidCredOp<'_>) -> Result<crate::perm::Cred, i32> {
    let wf_prev = sanitize_cred_caps(prev);
    match op {
        GidCredOp::SetRegid(r, e) => cred_setregid(&wf_prev, *r, *e),
        GidCredOp::SetGid(g) => cred_setgid(&wf_prev, *g),
        GidCredOp::SetResgid(r, e, s) => cred_setresgid(&wf_prev, *r, *e, *s),
        GidCredOp::SetGroups(list, allowed, has_cap) => cred_setgroups(&wf_prev, list, *allowed, *has_cap),
    }
}

fn apply_uid_cred(op: UidCredOp) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EPERM),
    };
    let uns = crate::nsproxy::current().user;
    let me = current_thread();
    let ths = p.threads.lock_irqsave().clone();
    let (drop_amb, cred_before, cred_after) = {
        let mut g = p.cred.lock_irqsave();
        let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
        let cred_before = crate::perm::pick_cred(own, *g);
        let secbits = cred_before.securebits as u64;
        if uns.id == 0 {
            let (nc, drop_amb) = eval_uid_cred(&cred_before, secbits, &op)?;
            let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
            (drop_amb, cred_before, nc)
        } else {
            let prev = cred_before;
            let mut ns_prev = prev;
            ns_prev.userns = 0;
            ns_prev.uid = uns.from_host(prev.uid, false);
            ns_prev.euid = uns.from_host(prev.euid, false);
            ns_prev.suid = uns.from_host(prev.suid, false);
            ns_prev.fsuid = uns.from_host(prev.fsuid, false);
            ns_prev.gid = uns.from_host(prev.gid, true);
            ns_prev.egid = uns.from_host(prev.egid, true);
            ns_prev.sgid = uns.from_host(prev.sgid, true);
            ns_prev.fsgid = uns.from_host(prev.fsgid, true);
            let (mut nc, drop_amb) = eval_uid_cred(&ns_prev, secbits, &op)?;
            nc.uid = if nc.uid != ns_prev.uid {
                match uns.to_host(nc.uid, false) { Some(v) => v, None => return Err(EINVAL) }
            } else { prev.uid };
            nc.euid = if nc.euid != ns_prev.euid {
                match uns.to_host(nc.euid, false) { Some(v) => v, None => return Err(EINVAL) }
            } else { prev.euid };
            nc.suid = if nc.suid != ns_prev.suid {
                match uns.to_host(nc.suid, false) { Some(v) => v, None => return Err(EINVAL) }
            } else { prev.suid };
            nc.fsuid = if nc.fsuid != ns_prev.fsuid {
                match uns.to_host(nc.fsuid, false) { Some(v) => v, None => return Err(EINVAL) }
            } else { prev.fsuid };
            nc.gid = prev.gid;
            nc.egid = prev.egid;
            nc.sgid = prev.sgid;
            nc.fsgid = prev.fsgid;
            nc.userns = prev.userns;
            let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
            (drop_amb, cred_before, nc)
        }
    };
    crate::perm::reset_dumpable_on_cred_change(&p, &cred_before, &cred_after);
    if drop_amb {
        p.prctl.lock_irqsave().insert(PR_CAP_AMBIENT, 0);
    }
    Ok(0)
}

fn apply_gid_cred(op: GidCredOp<'_>) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EPERM),
    };
    let uns = crate::nsproxy::current().user;
    let me = current_thread();
    let ths = p.threads.lock_irqsave().clone();
    let mut g = p.cred.lock_irqsave();
    let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
    let cred_before = crate::perm::pick_cred(own, *g);
    if uns.id == 0 {
        let nc = eval_gid_cred(&cred_before, &op)?;
        let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
    } else {
        let prev = cred_before;
        let mut ns_prev = prev;
        ns_prev.userns = 0;
        ns_prev.uid = uns.from_host(prev.uid, false);
        ns_prev.euid = uns.from_host(prev.euid, false);
        ns_prev.suid = uns.from_host(prev.suid, false);
        ns_prev.fsuid = uns.from_host(prev.fsuid, false);
        ns_prev.gid = uns.from_host(prev.gid, true);
        ns_prev.egid = uns.from_host(prev.egid, true);
        ns_prev.sgid = uns.from_host(prev.sgid, true);
        ns_prev.fsgid = uns.from_host(prev.fsgid, true);
        let mut nc = eval_gid_cred(&ns_prev, &op)?;
        nc.uid = prev.uid;
        nc.euid = prev.euid;
        nc.suid = prev.suid;
        nc.fsuid = prev.fsuid;
        nc.gid = if nc.gid != ns_prev.gid {
            match uns.to_host(nc.gid, true) { Some(v) => v, None => return Err(EINVAL) }
        } else { prev.gid };
        nc.egid = if nc.egid != ns_prev.egid {
            match uns.to_host(nc.egid, true) { Some(v) => v, None => return Err(EINVAL) }
        } else { prev.egid };
        nc.sgid = if nc.sgid != ns_prev.sgid {
            match uns.to_host(nc.sgid, true) { Some(v) => v, None => return Err(EINVAL) }
        } else { prev.sgid };
        nc.fsgid = if nc.fsgid != ns_prev.fsgid {
            match uns.to_host(nc.fsgid, true) { Some(v) => v, None => return Err(EINVAL) }
        } else { prev.fsgid };
        nc.userns = prev.userns;
        let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
    }
    let own_after = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
    let cred_after = crate::perm::pick_cred(own_after, *g);
    vfs::vops::drop_val(g);
    crate::perm::reset_dumpable_on_cred_change(&p, &cred_before, &cred_after);
    Ok(0)
}

pub(crate) fn purge_timer_sigq(
    q: &sync::spin::SpinLock<Vec<(u32, signal::Info)>>,
    pend: &AtomicU64Cell,
    signo: u32,
    tid: i32,
) {
    let mut g = q.lock_irqsave();
    let mut kept: Vec<(u32, signal::Info)> = Vec::new();
    let mut any_signo = false;
    {
        let g_vec = &*g;
        let gn = g_vec.len();
        let mut i: usize = 0;
        while i < gn
            invariant
                0 <= i <= gn,
                gn == g_vec@.len(),
            decreases gn - i,
        {
            let (s, inf) = g_vec[i];
            let inf_tid = read_i32_le_at(&inf, 16);
            let drop_it = s == signo && signal::info_code(&inf) == signal::SI_TIMER && inf_tid == tid;
            if !drop_it {
                if s == signo {
                    any_signo = true;
                }
                kept.push((s, inf));
            }
            i += 1;
        }
    }
    *g = kept;
    if !any_signo && signo > 0 && signo <= 64 {
        let _ = pend.fetch_and(!(1u64 << (signo - 1)));
    }
}

pub fn dispatch(regs: &mut PtRegs) {
    let nr = regs.user_regs.regs[8] as usize;
    crate::memory::LAST_NR.this().store_relaxed(nr as u32);
    regs.syscallno = nr as i32;
    crate::trace::sample_stack();
    crate::trace::on_func("do_syscall");
    let sflags = sched::current_syscall_fast_flags();
    if nr == 172
        && (sflags & (sched::SFLAG_PTRACED | sched::SFLAG_SECCOMP | sched::SFLAG_NON_INIT_PID)) == 0
        && !crate::obs::syscall_hist_enabled()
    {
        let pid = (sflags >> 32) as u32;
        if pid != 0 {
            regs.user_regs.regs[0] = pid as u64;
            regs.syscallno = -1;
            return;
        }
    }
    if (nr == 64 || nr == 63)
        && regs.user_regs.regs[2] == 1u64
        && (sflags & (sched::SFLAG_PTRACED | sched::SFLAG_SECCOMP)) == 0
        && !crate::obs::syscall_hist_enabled()
    {
        let fd = regs.user_regs.regs[0] as i32;
        let ubuf = regs.user_regs.regs[1];
        if nr == 64 {
            if let Ok(ch) = read_val::<u8>(ubuf) {
                if let Some(Ok(1usize)) = sched::current_pipe_write_1byte(fd, ch) {
                    crate::trace::on_func("vfs_write");
                    crate::cgroup::account_io_char_current(true, 1);
                    regs.user_regs.regs[0] = 1;
                    regs.syscallno = -1;
                    return;
                }
            }
        } else if crate::uaccess::access_ok(ubuf, 1usize) {
            let (done_opt, _) = sched::current_pipe_read_1byte(fd, ubuf);
            if let Some(Ok(1usize)) = done_opt {
                crate::trace::on_func("vfs_read");
                crate::cgroup::account_io_char_current(false, 1);
                regs.user_regs.regs[0] = 1;
                regs.syscallno = -1;
                return;
            }
        }
    }
    if nr == 67
        && (sflags & (sched::SFLAG_PTRACED | sched::SFLAG_SECCOMP)) == 0
        && !crate::obs::syscall_hist_enabled()
    {
        let off_raw = regs.user_regs.regs[3] as i64;
        if off_raw >= 0 {
            // It can wait for the disk: /proc/<pid>/syscall shows it meanwhile.
            sched::current_syscall_enter(
                nr as u64,
                regs.user_regs.regs[0],
                regs.user_regs.regs[1],
                regs.user_regs.sp,
                regs.user_regs.pc,
            );
            let res = sys_read(
                regs.user_regs.regs[0] as i32,
                regs.user_regs.regs[1],
                regs.user_regs.regs[2] as usize,
                Some(off_raw as u64),
            );
            sched::current_syscall_exit();
            match res {
                Ok(n) => {
                    regs.user_regs.regs[0] = n as u64;
                    regs.syscallno = -1;
                }
                Err(e) => {
                    // Never re-run a failed call through the table.
                    regs.user_regs.regs[0] = encode_syscall_ret(Err(e));
                }
            }
            return;
        }
    }
    if nr == 68
        && (sflags & (sched::SFLAG_PTRACED | sched::SFLAG_SECCOMP)) == 0
        && !crate::obs::syscall_hist_enabled()
    {
        let off_raw = regs.user_regs.regs[3] as i64;
        if off_raw >= 0 {
            // It can wait for the disk: /proc/<pid>/syscall shows it meanwhile.
            sched::current_syscall_enter(
                nr as u64,
                regs.user_regs.regs[0],
                regs.user_regs.regs[1],
                regs.user_regs.sp,
                regs.user_regs.pc,
            );
            let res = sys_write(
                regs.user_regs.regs[0] as i32,
                regs.user_regs.regs[1],
                regs.user_regs.regs[2] as usize,
                Some(off_raw as u64),
            );
            sched::current_syscall_exit();
            match res {
                Ok(n) => {
                    regs.user_regs.regs[0] = n as u64;
                    regs.syscallno = -1;
                }
                Err(e) => {
                    // Never re-run a failed call through the table.
                    regs.user_regs.regs[0] = encode_syscall_ret(Err(e));
                }
            }
            return;
        }
    }
    if nr == 98
        && (sflags & (sched::SFLAG_PTRACED | sched::SFLAG_SECCOMP)) == 0
        && !crate::obs::syscall_hist_enabled()
    {
        let op = regs.user_regs.regs[1] as u32;
        let cmd = op & 0x7fu32;
        if cmd == 1u32 || cmd == 10u32 {
            let bitset = if cmd == 10u32 { regs.user_regs.regs[5] as u32 } else { u32::MAX };
            if let Ok(n) = crate::futex::wake(
                regs.user_regs.regs[0],
                regs.user_regs.regs[2] as u32,
                (op & 128u32) != 0,
                bitset,
            ) {
                regs.user_regs.regs[0] = n as u64;
                regs.syscallno = -1;
                return;
            }
        }
    }
    if nr == 22
        && regs.user_regs.regs[3] == 0u64
        && regs.user_regs.regs[4] == 0u64
        && (sflags & (sched::SFLAG_PTRACED | sched::SFLAG_SECCOMP)) == 0
        && !crate::obs::syscall_hist_enabled()
    {
        if let Ok(n) = crate::anon::sys_epoll_pwait(
            regs.user_regs.regs[0] as i32,
            regs.user_regs.regs[1],
            regs.user_regs.regs[2] as i32,
            0i32,
            0u64,
        ) {
            regs.user_regs.regs[0] = n as u64;
            regs.syscallno = -1;
            return;
        }
    }
    let mut traced_skip = false;
    let nr = if (sflags & sched::SFLAG_PTRACED) != 0 {
        // As arm64 el0_svc_common(): a user-issued syscall(-1) returns -ENOSYS even
        // if the tracer skips it without setting x0.
        if regs.syscallno == -1 {
            regs.user_regs.regs[0] = (-(ENOSYS as i64)) as u64;
        }
        let sc_before = regs.syscallno;
        crate::ptrace::ptrace_syscall_enter(regs);
        // syscall_trace_enter() returns regs->syscallno: a tracer changes the syscall
        // with NT_ARM_SYSTEM_CALL, not x8. -1 skips it with x0 as the result, after
        // secure_computing() has seen it; another number runs as invoke_syscall()'s
        // unsigned scno (ENOSYS when out of range).
        if regs.syscallno == -1 {
            traced_skip = true;
            0xffff_ffffusize
        } else if regs.syscallno != sc_before { regs.syscallno as u32 as usize } else { nr }
    } else {
        nr
    };
    let sc_before_seccomp = regs.syscallno;
    if (sflags & sched::SFLAG_SECCOMP) != 0
        && !sched::current_seccomp_fast_allow(nr)
        && !crate::seccomp::check_syscall(regs, nr, false)
    {
        if (sched::current_syscall_fast_flags() & sched::SFLAG_PTRACED) != 0 {
            crate::ptrace::ptrace_syscall_exit(regs);
        }
        return;
    }
    if traced_skip {
        crate::ptrace::ptrace_syscall_exit(regs);
        return;
    }
    // A SECCOMP_RET_TRACE tracer may have changed the syscall; check_syscall() skipped
    // a negative one and re-ran the filters on the new one, as __seccomp_filter() does.
    let nr = if regs.syscallno != sc_before_seccomp && regs.syscallno >= 0 {
        regs.syscallno as usize
    } else {
        nr
    };
    if is_rt_sigreturn_nr(nr) {
        // rt_sigreturn: the frame it restores is the result
        signal::sigreturn(regs);
        regs.syscallno = -1;
        if (sched::current_syscall_fast_flags() & sched::SFLAG_PTRACED) != 0 {
            crate::ptrace::ptrace_syscall_exit(regs);
        }
        return;
    }
    sched::current_syscall_enter(
        nr as u64,
        regs.user_regs.regs[0],
        regs.user_regs.regs[1],
        regs.user_regs.sp,
        regs.user_regs.pc,
    );
    let sys_t0 = if crate::obs::syscall_hist_enabled() { crate::time::now_ns() } else { 0 };
    let x0 = dispatch_inner(regs, nr);
    if sys_t0 != 0 {
        let lat = crate::time::now_ns().saturating_sub(sys_t0);
        crate::obs::record_syscall_lat(nr, lat, (x0 as i64) < 0 && (x0 as i64) >= -4095);
    }
    sched::current_syscall_exit();
    if (nr == 221 || nr == 281) && x0 == 0 {
        if let Some(th) = process::current_thread() {
            let tpid = th.ptracer_pid.load();
            if tpid != 0 {
                let vpid = match process::find_process(tpid) {
                    Some(tr) => tr.ns.lock_irqsave().pid.vpid_of(th.tid),
                    None => th.tid,
                };
                crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_EXEC, vpid as u64, Some(regs));
            }
        }
    }
    if (sflags & sched::SFLAG_PTRACED) != 0 || (nr == 117 && (sched::current_syscall_fast_flags() & sched::SFLAG_PTRACED) != 0) {
        crate::ptrace::ptrace_syscall_exit(regs);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_err_u64_bounds(x0: u64)
    requires
        spec_is_err_u64(x0),
    ensures
        -4095i64 <= (x0 as i64)
            && (x0 as i64) < 0i64
            && spec_is_err_ret(x0 as i64),
{
    assert(x0 >= ((-4095i64) as u64) ==> (
        -4095i64 <= (x0 as i64)
            && (x0 as i64) < 0i64
    )) by (bit_vector);
}

#[verifier::spinoff_prover]
pub fn dispatch_inner(regs: &mut PtRegs, nr: usize) -> (x0: u64)
    requires
        !spec_is_rt_sigreturn_nr(nr),
    ensures
        final(regs).user_regs.regs[0] == x0,
        spec_is_err_u64(x0) ==> (
            -4095i64 <= (x0 as i64)
                && (x0 as i64) < 0i64
                && spec_is_err_ret(x0 as i64)
                && spec_decode_errno_u64(x0).is_some()
                && spec_valid_errno(spec_decode_errno_u64(x0).unwrap())
        ),
{
    let a = regs.user_regs.regs;
    let r = call(regs, nr, a[0], a[1], a[2], a[3], a[4], a[5]);
    let x0 = encode_syscall_ret(r);
    proof {
        if spec_is_err_u64(x0) {
            lemma_err_u64_bounds(x0);
            let ghost e = spec_decode_errno_u64(x0).unwrap();
            assert(x0 >= ((-4095i64) as u64) ==> (
                1i32 <= ((-(x0 as i64)) as i32)
                && ((-(x0 as i64)) as i32) <= 4095i32
            )) by (bit_vector);
        }
    }
    regs.user_regs.regs[0] = x0;
    x0
}

#[verifier::spinoff_prover]
pub proof fn theorem_syscall_dispatch_safety(addr: u64, len: usize, cap_allowed: bool, res: R)
    ensures
        spec_user_ptr_range_ok(addr, len) <==> (
            crate::uaccess::spec_untagged_user_va(addr) < crate::uaccess::USER_TOP
                && (crate::uaccess::spec_untagged_user_va(addr) as int) + (len as int) <= (crate::uaccess::USER_TOP as int)
        ),
        spec_user_ptr_range_ok(addr, len) <==> spec_access_ok(addr, len),
        !cap_allowed ==> spec_cap_gate(cap_allowed) == Err::<(), i32>(EPERM),
        spec_cap_gate(cap_allowed).is_err() ==> (
            spec_valid_errno(EPERM)
                && spec_is_err_ret(spec_encode_syscall_ret(Err::<i64, i32>(EPERM)) as i64)
        ),
        ({
            let norm = spec_sanitize_syscall_res(res);
            let x0 = spec_encode_syscall_ret(norm);
            (norm.is_ok() ==> x0 == (norm.unwrap() as u64))
                && (norm.is_err() ==> (
                    spec_valid_errno(norm.unwrap_err())
                        && -4095i64 <= (x0 as i64)
                        && (x0 as i64) < 0i64
                        && spec_is_err_ret(x0 as i64)
                        && spec_is_err_u64(x0)
                ))
        }),
        spec_valid_errno(ENOSYS),
        spec_decode_errno_u64(spec_encode_errno_u64(ENOSYS)) == Some(ENOSYS),
        -4095i64 <= (spec_encode_syscall_ret(Err::<i64, i32>(ENOSYS)) as i64)
            && (spec_encode_syscall_ret(Err::<i64, i32>(ENOSYS)) as i64) < 0i64,
{
    lemma_errno_constants_valid();
    lemma_errno_roundtrip(EPERM);
    lemma_errno_roundtrip(ENOSYS);
    lemma_err_u64_bounds(spec_encode_syscall_ret(Err::<i64, i32>(EPERM)));
    lemma_err_u64_bounds(spec_encode_syscall_ret(Err::<i64, i32>(ENOSYS)));
    let norm = spec_sanitize_syscall_res(res);
    if norm.is_err() {
        lemma_errno_roundtrip(norm.unwrap_err());
        lemma_err_u64_bounds(spec_encode_syscall_ret(norm));
    }
    assert(spec_is_err_ret((-(EPERM as int)) as i64));
}

#[allow(clippy::too_many_arguments)]
fn call(regs: &mut PtRegs, nr: usize, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64) -> (res: R)
    ensures
        res.is_err() ==> (
            spec_valid_errno(res.unwrap_err())
                && 1i32 <= res.unwrap_err()
                && res.unwrap_err() <= MAX_ERRNO
        ),
{
    let raw_res = call_table(regs, nr, a0, a1, a2, a3, a4, a5);
    sanitize_syscall_res(raw_res)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn write_fast_stat_uapi(
    ubuf: u64,
    st_dev: u64,
    a: &vfs::Attr,
    atime_ns: u32,
    mtime_ns: u32,
    ctime_ns: u32,
) -> R {
    let st = uapi::Stat {
        st_dev,
        st_ino: a.ino,
        st_mode: a.mode,
        st_nlink: a.nlink,
        st_uid: a.uid,
        st_gid: a.gid,
        st_rdev: a.rdev as u64,
        __pad1: 0,
        st_size: a.size as i64,
        st_blksize: a.blksize as i32,
        __pad2: 0,
        st_blocks: a.blocks as i64,
        st_atime: a.atime as i64,
        st_atime_nsec: atime_ns as u64,
        st_mtime: a.mtime as i64,
        st_mtime_nsec: mtime_ns as u64,
        st_ctime: a.ctime as i64,
        st_ctime_nsec: ctime_ns as u64,
        __unused4: 0,
        __unused5: 0,
    };
    match write_val(ubuf, &st) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

#[allow(clippy::too_many_arguments)]
fn call_table(regs: &mut PtRegs, nr: usize, a0: u64, a1: u64, a2: u64, a3: u64, a4: u64, a5: u64) -> R {
    match nr {
        0 => crate::aio::sys_io_setup(a0 as u32, a1),
        1 => crate::aio::sys_io_destroy(a0),
        2 => crate::aio::sys_io_submit(a0, a1 as i64, a2),
        3 => crate::aio::sys_io_cancel(a0, a1, a2),
        4 => crate::aio::sys_io_getevents(a0, a1 as i64, a2 as i64, a3, a4),
        292 => crate::aio::sys_io_pgetevents(a0, a1 as i64, a2 as i64, a3, a4, a5),
        17 => sys_getcwd(a0, a1 as usize),
        23 => { let f = file(a0 as i32)?; install(f, false) }
        24 => sys_dup3(a0 as i32, a1 as i32, a2 as u32),
        25 => sys_fcntl(a0 as i32, a1 as u32, a2),
        29 => sys_ioctl(a0 as i32, a1 as u32, a2),
        30 => sys_ioprio_set(a0 as i32, a1 as i32, a2 as i32),
        31 => sys_ioprio_get(a0 as i32, a1 as i32),
        32 => crate::locks::sys_flock(a0 as i32, a1 as u32),
        33 => sys_mknodat(a0 as i32, a1, a2 as u32, a3 as u32),
        34 => sys_mkdirat(a0 as i32, a1, a2 as u32),
        35 => sys_unlinkat(a0 as i32, a1, a2 as u32),
        36 => sys_symlinkat(a0, a1 as i32, a2),
        37 => sys_linkat(a0 as i32, a1, a2 as i32, a3, a4 as u32),
        38 => sys_renameat2(a0 as i32, a1, a2 as i32, a3, 0),
        39 => sys_umount(a0, a1 as u32),
        40 => sys_mount(a0, a1, a2, a3, a4),
        41 => sys_pivot_root(a0, a1),
        43 => {
            let (l, _) = lookup_at(AT_FDCWD, a0, 0)?;
            let v = ns();
            let fs = v.fs(l);
            if crate::procfs::is_ns_inode(fs.name(), l.ino) {
                let sf = vfs::StatFs {
                    fs_type: crate::procfs::NSFS_MAGIC,
                    bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255,
                };
                statfs_out(sf, 0, [0, 0], a1)
            } else {
                statfs_out(fs.statfs(), v.mount_flags(l), crate::fanotify::fsid_for_fs(v.fs_id(l)), a1)
            }
        }
        44 => {
            let f = file(a0 as i32)?;
            let (sf, mf, fsid) = match &f.kind {
                Kind::Inode { ns, fs, loc } => {
                    if crate::procfs::is_ns_inode(fs.name(), loc.ino) {
                        (vfs::StatFs {
                            fs_type: crate::procfs::NSFS_MAGIC,
                            bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255,
                        }, 0, [0, 0])
                    } else {
                        (fs.statfs(), ns.mount_flags(*loc), crate::fanotify::fsid_for_fs(fs.sb_id()))
                    }
                }
                Kind::Chr { ns, loc, .. } => {
                    (ns.fs(*loc).statfs(), ns.mount_flags(*loc), crate::fanotify::fsid_for_fs(ns.fs_id(*loc)))
                }
                Kind::Anon(a) => (vfs::StatFs {
                    fs_type: if a.as_pidfd().is_some() { 0x5049_4446 } else { 0x0904_1934 },
                    bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255,
                }, 0, [0, 0]),
                Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_) => (vfs::StatFs {
                    fs_type: 0x5049_5045, bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255,
                }, 0, [0, 0]),
                Kind::Socket(_) => (vfs::StatFs {
                    fs_type: 0x534f_434b, bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255,
                }, 0, [0, 0]),
            };
            statfs_out(sf, mf, fsid, a1)
        }
        45 => sys_truncate(a0, a1 as i64),
        51 => sys_chroot(a0),
        171 => sys_adjtimex(0, a0),
        266 => sys_adjtimex(a0 as u32, a1),
        285 => sys_copy_file_range(a0 as i32, a1, a2 as i32, a3, a4 as usize, a5 as u32),
        435 => {
            let t = sys_clone3(regs, a0, a1 as usize)?;
            Ok(crate::nsproxy::vpid_for_current(t as u32) as i64)
        }
        436 => sys_close_range(a0 as u32, a1 as u32, a2 as u32),
        437 => sys_openat2(a0 as i32, a1, a2, a3 as usize),
        428 => sys_open_tree(a0 as i32, a1, a2 as u32),
        429 => sys_move_mount(a0 as i32, a1, a2 as i32, a3, a4 as u32),
        430 => sys_fsopen(a0, a1 as u32),
        431 => sys_fsconfig(a0 as i32, a1 as u32, a2, a3, a4 as i32),
        432 => sys_fsmount(a0 as i32, a1 as u32, a2 as u32),
        442 => sys_mount_setattr(a0 as i32, a1, a2 as u32, a3, a4 as usize),
        443 => crate::pstore_quota::sys_quotactl_fd(a0 as i32, a1 as u32, a2 as u32, a3),
        467 => sys_open_tree_attr(a0 as i32, a1, a2 as u32, a3, a4 as usize),
        46 => sys_ftruncate(a0 as i32, a1 as i64),
        47 => sys_fallocate(a0 as i32, a1 as u32, a2 as i64, a3 as i64),
        48 => sys_faccessat(a0 as i32, a1, a2 as u32, 0),
        439 => sys_faccessat(a0 as i32, a1, a2 as u32, a3 as u32),
        49 => { let p = path_arg(a0)?; let l = ns().resolve(base(AT_FDCWD)?, &p, true)?; sys_chdir(l) }
        50 => {
            if a0 as i32 == FD_FAILFS_ROOT {
                sys_fchdir_failfs()
            } else {
                let f = file(a0 as i32)?;
                let l = match f.loc() {
                    Some((_, l)) => l,
                    None => return Err(ENOTDIR),
                };
                sys_chdir(l)
            }
        }
        52 => {
            let f = file(a0 as i32)?;
            if f.is_path() { return Err(EBADF); }
            // pidfs_setattr(): a pidfd's inode takes no chmod.
            if let Kind::Anon(a) = &f.kind {
                if a.as_pidfd().is_some() { return Err(EOPNOTSUPP); }
            }
            let (v, l) = match f.loc() {
                Some(x) => x,
                None => return Err(EBADF),
            };
            do_chmod_loc(&v, l, None, a1 as u32)?;
            notify_file_event(&f, 0x4);
            Ok(0)
        }
        53 => { let (l, _, par) = lookup_at_with_parent(a0 as i32, a1, 0)?; do_chmod_loc(&ns(), l, par, a2 as u32) }
        54 => {
            if (a4 as u32) & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
            if (a4 as u32) & AT_EMPTY_PATH != 0 && (a0 as i32) != AT_FDCWD {
                if read_cstr(a1, 4096)?.is_empty() {
                    let f = file(a0 as i32)?;
                    let is_special = match &f.kind {
                        Kind::Socket(_) | Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::Anon(_) => true,
                        _ => false,
                    };
                    if is_special {
                        let c = crate::perm::current();
                        let (uid, gid) = (a2 as u32, a3 as u32);
                        if !c.has(crate::perm::CAP_CHOWN) {
                            if uid != u32::MAX && uid != c.fsuid { return Err(EPERM); }
                            if gid != u32::MAX && gid != c.fsgid && !c.in_group(gid) { return Err(EPERM); }
                        }
                        if matches!(f.kind, Kind::Socket(_)) {
                            let ft = files()?;
                            let cur_res = ft.get_fd(a0 as i32);
                            let still_open = match cur_res {
                                Ok(cur) => Shared::ptr_eq(&cur, &f) && Shared::strong_count(&f) > 1,
                                Err(_) => false,
                            };
                            if !still_open { return Err(ENOENT); }
                        }
                        return Ok(0);
                    }
                }
            }
            let (l, _, par) = lookup_at_with_parent(a0 as i32, a1, a4 as u32)?;
            do_chown_loc(&ns(), l, par, a2 as u32, a3 as u32)
        }
        55 => {
            let f = file(a0 as i32)?;
            if f.is_path() { return Err(EBADF); }
            // pidfs_setattr(): a pidfd's inode takes no chown.
            if let Kind::Anon(a) = &f.kind {
                if a.as_pidfd().is_some() { return Err(EOPNOTSUPP); }
            }
            let anon_pipe = match crate::syscall_fs::pipe_of(&f) {
                Some(pp) => if pp.fifo_key.is_none() { Some(pp) } else { None },
                None => None,
            };
            if let Some(pp) = anon_pipe {
                // chown_common() on the pipefs inode (pipe(2) only, not a named FIFO).
                let a = vfs::Attr { mode: vfs::S_IFIFO | 0o600, nlink: 1, uid: pp.owner_uid.load(), gid: pp.owner_gid.load(), ..Default::default() };
                let c = crate::perm::current();
                let uns = crate::nsproxy::current().user;
                let (ru, rg) = (a1 as u32, a2 as u32);
                let uid_opt = if ru != u32::MAX {
                    Some(if uns.id != 0 { uns.to_host(ru, false).ok_or(EINVAL)? } else { ru })
                } else { None };
                let gid_opt = if rg != u32::MAX {
                    Some(if uns.id != 0 { uns.to_host(rg, true).ok_or(EINVAL)? } else { rg })
                } else { None };
                if !crate::perm::capable_wrt_inode(&a, crate::perm::CAP_CHOWN) {
                    if let Some(u) = uid_opt {
                        if u != a.uid || c.fsuid != a.uid { return Err(EPERM); }
                    }
                    if let Some(g) = gid_opt {
                        if c.fsuid != a.uid || (g != a.gid && !c.in_group(g)) { return Err(EPERM); }
                    }
                }
                if let Some(u) = uid_opt { pp.owner_uid.store(u); }
                if let Some(g) = gid_opt { pp.owner_gid.store(g); }
                return Ok(0);
            }
            let (v, l) = match f.loc() {
                Some(x) => x,
                None => return Err(EBADF),
            };
            do_chown_loc(&v, l, None, a1 as u32, a2 as u32)?;
            notify_file_event(&f, 0x4);
            Ok(0)
        }
        56 => sys_openat(a0 as i32, a1, a2 as u32, a3 as u32),
        57 => {
            let proc_ = match current_process() {
                Some(x) => x,
                None => return Err(EBADF),
            };
            let t = files()?;
            let fd_file = t.close(a0 as i32)?;
            if proc_.posix_lock_bloom.load_relaxed() != 0 && crate::locks::has_any_locks() {
                if let Some(key) = crate::locks::inode_key(&fd_file) {
                    crate::locks::release_posix_locks_for_proc(&proc_, key);
                }
            }
            vfs::vops::drop_val(fd_file);
            Ok(0)
        }
        58 => {
            crate::tty::vhangup_current()?;
            Ok(0)
        }
        59 => sys_pipe2(a0, a1 as u32),
        60 => crate::pstore_quota::sys_quotactl(a0 as u32, a1, a2 as u32, a3),
        61 => sys_getdents64(a0 as i32, a1, a2 as u32 as usize),
        62 => sys_lseek(a0 as i32, a1 as i64, a2 as u32),
        63 => sys_read(a0 as i32, a1, a2 as usize, None),
        64 => sys_write(a0 as i32, a1, a2 as usize, None),
        75 => sys_vmsplice(a0 as i32, a1, a2 as usize, a3 as u32),
        76 => sys_splice(a0 as i32, a1, a2 as i32, a3, a4 as usize, a5 as u32),
        77 => sys_tee(a0 as i32, a1 as i32, a2 as usize, a3 as u32),
        65 => sys_readv(a0 as i32, a1, a2 as usize, None),
        66 => sys_writev(a0 as i32, a1, a2 as usize, None),
        67 => sys_read(a0 as i32, a1, a2 as usize, Some(validate_rw_offset(a3 as i64)?)),
        68 => sys_write(a0 as i32, a1, a2 as usize, Some(validate_rw_offset(a3 as i64)?)),
        69 => sys_readv(a0 as i32, a1, a2 as usize, Some(validate_rw_offset(a3 as i64)?)),
        70 => sys_writev(a0 as i32, a1, a2 as usize, Some(validate_rw_offset(a3 as i64)?)),
        286 => sys_preadv2(a0 as i32, a1, a2 as usize, a3 as i64, a5 as u32),
        287 => sys_pwritev2(a0 as i32, a1, a2 as usize, a3 as i64, a5 as u32),
        288 => crate::numa_mm::sys_pkey_mprotect(a0, a1, a2 as u32, a3 as i32),
        289 => crate::numa_mm::sys_pkey_alloc(a0 as u32, a1 as u32),
        290 => crate::numa_mm::sys_pkey_free(a0 as i32),
        294 => crate::kexec_pm::sys_kexec_file_load(a0 as i32, a1 as i32, a2, a3, a4),
        71 => sys_sendfile(a0 as i32, a1 as i32, a2, a3 as usize),
        72 => {
            let sm = if a5 != 0 {
                require_user_range(a5, 8)?;
                match read_val::<u64>(a5) {
                    Ok(v) => v,
                    Err(e) => return Err(efault(e)),
                }
            } else {
                0
            };
            let (end, sticky) = poll_select_deadline(a4);
            let r = sys_pselect6(a0 as usize, a1, a2, a3, a4, sm);
            poll_select_finish(a4, end, sticky, r)
        }
        73 => {
            let (end, sticky) = poll_select_deadline(a2);
            let r = sys_ppoll(a0, a1 as usize, a2, a3);
            poll_select_finish(a2, end, sticky, r)
        }
        78 => sys_readlinkat(a0 as i32, a1, a2, a3 as usize),
        79 => {
            const AT_NO_AUTOMOUNT: u32 = 0x800;
            let fl = a3 as u32;
            if fl & !(AT_SYMLINK_NOFOLLOW | AT_NO_AUTOMOUNT | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
            if crate::sched::current_can_walk_same_fs()
                && crate::sched::current_cred_userns_fast() == 0u32
                && !vfs::HAS_ANY_IDMAP.load_relaxed()
            {
                let mut pbuf = [0u8; 256];
                if let Some(p_str) = crate::uaccess::read_cstr_buf(a1, &mut pbuf, PATH_MAX)? {
                    if !p_str.is_empty() {
                        let dfd = a0 as i32;
                        let is_abs = vfs::vops::str_starts_with(p_str, "/");
                        let follow_final = (fl & AT_SYMLINK_NOFOLLOW) == 0;
                        let pbytes = p_str.as_bytes();
                        let cache_eligible = is_abs && pbytes.len() <= 64usize && (fl & AT_EMPTY_PATH) == 0;
                        if let Some(v) = crate::sched::init_vfs_ref() {
                            let mgen = if cache_eligible { vfs::top_mount_gen() } else { 0 };
                            let rgen = if cache_eligible { vfs::ramfs_mut_gen() } else { 1 };
                            let egen = if cache_eligible { vfs::ext4_stat_gen() } else { 1 };
                            if cache_eligible && (rgen & 1u64) == 0u64 && (egen & 1u64) == 0u64 {
                                if let Some((st_dev, a, at_ns, mt_ns, ct_ns)) = crate::syscall_fs::ram_stat_try_get(
                                    v.ns_id_val(), mgen, rgen, egen, follow_final, pbytes,
                                ) {
                                    crate::trace::on_func("vfs_statx");
                                    return write_fast_stat_uapi(a2, st_dev, &a, at_ns, mt_ns, ct_ns);
                                }
                            }
                            let start_loc_opt: Option<Option<Loc>> = if is_abs {
                                Some(None)
                            } else if dfd == AT_FDCWD {
                                match crate::sched::current_cwd_fast() {
                                    Some(cwd) => Some(Some(cwd)),
                                    None => None,
                                }
                            } else if dfd >= 0 {
                                match crate::sched::current_file_fast(dfd) {
                                    Some(Ok(f)) => match &f.kind {
                                        Kind::Inode { loc, .. } => Some(Some(*loc)),
                                        _ => None,
                                    },
                                    _ => None,
                                }
                            } else {
                                None
                            };
                            if let Some(start_loc) = start_loc_opt {
                                match v.walk_same_fs_try(start_loc, p_str, false, follow_final) {
                                    Some(Err(e)) => {
                                        crate::trace::on_func("vfs_statx");
                                        return Err(e);
                                    }
                                    Some(Ok((l, hit, fs, fs_id, _ro, st_dev))) => {
                                        crate::trace::on_func("vfs_statx");
                                        if cache_eligible && (rgen & 1u64) == 0u64 && (egen & 1u64) == 0u64 {
                                            let fs_nm = fs.name();
                                            let is_mem = vfs::vops::str_eq(fs_nm, "tmpfs") || vfs::vops::str_eq(fs_nm, "ramfs");
                                            let is_e4 = !is_mem && vfs::vops::str_eq(fs_nm, "ext4");
                                            if ((is_mem && !usermm::is_memfs_inode_cached(fs_id, l.ino))
                                                || (is_e4 && !usermm::is_ext4_inode_cached(fs_id, l.ino)))
                                                && vfs::top_mount_gen() == mgen
                                                && vfs::ramfs_mut_gen() == rgen
                                                && vfs::ext4_stat_gen() == egen
                                            {
                                                crate::syscall_fs::ram_stat_put(
                                                    v.ns_id_val(), mgen, rgen, egen, follow_final, pbytes,
                                                    st_dev, hit.attr, hit.atime_ns, hit.mtime_ns, hit.ctime_ns,
                                                );
                                            }
                                        }
                                        return write_fast_stat_uapi(a2, st_dev, &hit.attr, hit.atime_ns, hit.mtime_ns, hit.ctime_ns);
                                    }
                                    None => {}
                                }
                            }
                        }
                    }
                }
            }
            let (l, a) = lookup_at(a0 as i32, a1, fl & !AT_NO_AUTOMOUNT)?;
            let st = to_stat(&ns(), l, &a);
            match write_val(a2, &st) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        80 => {
            let f = match crate::sched::current_file_fast(a0 as i32) {
                Some(r) => r?,
                None => file(a0 as i32)?,
            };
            if let Kind::Inode { ns: f_ns, fs, loc } = &f.kind {
                if crate::sched::current_cred_userns_fast() == 0u32 && !vfs::HAS_ANY_IDMAP.load_relaxed() {
                    if let Ok(vfs::FsOpReply::Attr(ae)) = fs.fs_ctl(loc.ino, vfs::FsOp::GetAttrExt) {
                        let st_dev = if crate::procfs::is_ns_inode(fs.name(), loc.ino) {
                            crate::procfs::NSFS_DEV
                        } else {
                            f_ns.mount_dev(*loc)
                        };
                        return write_fast_stat_uapi(a1, st_dev, &ae.attr, ae.atime_ns, ae.mtime_ns, ae.ctime_ns);
                    }
                }
            }
            let (l, a) = stat_of_file(&f)?;
            let st = to_stat(&ns(), l, &a);
            match write_val(a1, &st) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        81 => { usermm::page_cache_sync_all(); ns().sync_all()?; Ok(0) }
        82 | 83 => {
            let f = file(a0 as i32)?;
            if f.is_path() { return Err(EBADF); }
            match &f.kind {
                Kind::Inode { ns, fs, loc } => {
                    let is_ext4 = vfs::vops::str_eq(fs.name(), "ext4");
                    if !is_ext4 {
                        let a = ns.stat(*loc)?;
                        let fmt = a.mode & vfs::S_IFMT;
                        if fmt == vfs::S_IFIFO || fmt == vfs::S_IFSOCK { return Err(EINVAL); }
                    }
                    if usermm::PAGE_CACHE_TOTAL_SPACES.load_relaxed() > 0
                        && (!is_ext4 || usermm::is_ext4_inode_cached(fs.sb_id(), loc.ino))
                    {
                        usermm::page_cache_fsync(fs, loc.ino)?;
                    }
                    fs.fs_ctl(loc.ino, vfs::FsOp::FsyncFile(nr == 83))?;
                    Ok(0)
                }
                Kind::Chr { ns, loc, .. } => if ns.stat(*loc)?.mode & vfs::S_IFMT == vfs::S_IFBLK { Ok(0) } else { Err(EINVAL) },
                Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_) | Kind::Socket(_) | Kind::Anon(_) => Err(EINVAL),
            }
        }
        267 => {
            let f = file(a0 as i32)?;
            if f.is_path() { return Err(EBADF); }
            usermm::page_cache_sync_all();
            if let Kind::Inode { fs, .. } = &f.kind {
                fs.sync()?;
            }
            Ok(0)
        }
        84 => sys_sync_file_range(a0 as i32, a1 as i64, a2 as i64, a3 as u32),
        88 => sys_utimensat(a0 as i32, a1, a2, a3 as u32),
        89 => crate::acct::sys_acct(a0),
        93 => process::exit_thread(w_exitcode(a0 as u32, 0), false),
        94 => process::exit_thread(w_exitcode(a0 as u32, 0), true),
        96 => {
            let t = match current_thread() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            t.clear_child_tid.store(a0);
            Ok(t.tid as i64)
        }
        98 => sys_futex(a0, a1 as u32, a2 as u32, a3, a4, a5 as u32),
        99 => sys_set_robust_list(a0, a1 as usize),
        100 => sys_get_robust_list(a0 as i32, a1, a2),
        101 => sys_clock_nanosleep(1, 0, a0, a1),
        102 => sys_getitimer(a0 as u32, a1),
        103 => sys_setitimer(a0 as u32, a1, a2),
        104 => crate::kexec_pm::sys_kexec_load(a0, a1, a2, a3),
        105 => crate::module::sys_init_module(a0, a1 as usize, a2),
        106 => crate::module::sys_delete_module(a0, a1 as u32),
        112 => {
            // clock_settime: CLOCK_REALTIME only, and CAP_SYS_TIME
            let t = get_ts(a1)?;
            match a0 as u32 {
                0 => {
                    require_cap(crate::perm::has(crate::perm::CAP_SYS_TIME))?;
                    crate::time::set_realtime_ns(t);
                    Ok(0)
                }
                1 | 4 | 7 | 2 | 3 => Err(EINVAL),
                _ => Err(EINVAL),
            }
        }
        113 => { put_ts_signed(a1, clock_ns_signed(a0 as u32)?)?; Ok(0) }
        114 => {
            let id = a0 as u32;
            clock_ns(id)?;
            if a1 != 0 {
                put_ts(a1, if id == 5 || id == 6 { 1_000_000_000 / crate::time::HZ } else { 1 })?;
            }
            Ok(0)
        }
        115 => sys_clock_nanosleep(a0 as u32, a1 as u32, a2, a3),
        117 => crate::ptrace::sys_ptrace(a0 as i64, a1 as i32 as i64, a2, a3),
        92 => sys_personality(a0 as u32),
        118 => sys_sched_setparam(a0 as i32, a1),
        119 => sys_sched_setscheduler(a0 as i32, a1 as u32, a2),
        120 => sys_sched_getscheduler(a0 as i32),
        121 => sys_sched_getparam(a0 as i32, a1),
        122 => sys_sched_setaffinity(a0 as i32, a1 as usize, a2),
        123 => sys_sched_getaffinity(a0 as i32, a1 as usize, a2),
        124 => { sched::yield_current(); Ok(0) }
        125 => match a0 as u32 { 0 | 3 | 5 | 6 => Ok(0), 1 | 2 => Ok(99), _ => Err(EINVAL) },
        126 => match a0 as u32 { 0 | 3 | 5 | 6 => Ok(0), 1 | 2 => Ok(1), _ => Err(EINVAL) },
        127 => sys_sched_rr_get_interval(a0 as i32, a1),
        128 => Ok(signal::sys_restart_syscall()),
        274 => sys_sched_setattr(a0 as i32, a1, a2 as u32),
        275 => sys_sched_getattr(a0 as i32, a1, a2 as u32, a3 as u32),
        129 => sys_kill(a0 as i32, a1 as u32),
        130 => sys_tgkill(None, a0 as i32, a1 as u32),
        131 => sys_tgkill(Some(a0 as i32), a1 as i32, a2 as u32),
        132 => sys_sigaltstack(a0, a1, regs.user_regs.sp),
        133 => sys_rt_sigsuspend(a0),
        134 => sys_rt_sigaction(a0 as u32, a1, a2, a3 as usize),
        135 => sys_rt_sigprocmask(a0 as u32, a1, a2, a3 as usize),
        137 => sys_rt_sigtimedwait(a0, a1, a2, a3 as usize),
        138 => sys_sigqueueinfo(a0 as i32, None, a1 as u32, a2),
        240 => sys_sigqueueinfo(a0 as i32, Some(a1 as i32), a2 as u32, a3),
        107 => sys_timer_create(a0 as u32, a1, a2),
        108 => {
            let p = match current_process() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let tg = timer_get(&p, a0 as i32)?;
            match write_val(a1, &tg) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        109 => {
            let p = match current_process() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let ts = p.timers.lock_irqsave();
            match ts.get(&(a0 as i32)) {
                Some(t) => Ok(t.last_overrun as i64),
                None => Err(EINVAL),
            }
        }
        110 => sys_timer_settime(a0 as i32, a1 as u32, a2, a3),
        111 => {
            let p = match current_process() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let tid = a0 as i32;
            let tm = match p.timers.lock_irqsave().remove(&tid) {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let signo = tm.signo;
            purge_timer_sigq(&p.sigq, &p.pending, signo, tid);
            let ths = p.threads.lock_irqsave().clone();
            let mut i: usize = 0;
            while i < ths.len()
                decreases ths.len() - i,
            {
                purge_timer_sigq(&ths[i].sigq, &ths[i].pending, signo, tid);
                i += 1;
            }
            Ok(0)
        }
        95 => sys_waitid(a0 as u32, a1 as i32, a2, a3 as u32, a4),
        74 => crate::anon::sys_signalfd4(a0 as i32, a1, a2 as usize, a3 as u32),
        136 => {
            let t = match current_thread() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let p = (t.pending.load() | t.process.pending.load()) & t.sigmask.load();
            match write_val(a0, &p) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        116 => sys_syslog(a0 as u32, a1, a2 as i32),
        140 => sys_setpriority(a0 as i32, a1 as u32, a2 as i32),
        141 => sys_getpriority(a0 as i32, a1 as u32),
        142 => sys_reboot(a0 as u32, a1 as u32, a2 as u32),
        143 => apply_gid_cred(GidCredOp::SetRegid(a0 as u32, a1 as u32)),
        144 => apply_gid_cred(GidCredOp::SetGid(a0 as u32)),
        145 => apply_uid_cred(UidCredOp::SetReuid(a0 as u32, a1 as u32)),
        146 => apply_uid_cred(UidCredOp::SetUid(a0 as u32)),
        147 => apply_uid_cred(UidCredOp::SetResuid(a0 as u32, a1 as u32, a2 as u32)),
        148 => {
            let c = crate::perm::current();
            ids_out(&[
                (a0, crate::nsproxy::uid_to_ns(c.uid)),
                (a1, crate::nsproxy::uid_to_ns(c.euid)),
                (a2, crate::nsproxy::uid_to_ns(c.suid)),
            ])
        }
        149 => apply_gid_cred(GidCredOp::SetResgid(a0 as u32, a1 as u32, a2 as u32)),
        150 => {
            let c = crate::perm::current();
            ids_out(&[
                (a0, crate::nsproxy::gid_to_ns(c.gid)),
                (a1, crate::nsproxy::gid_to_ns(c.egid)),
                (a2, crate::nsproxy::gid_to_ns(c.sgid)),
            ])
        }
        151 => Ok(crate::perm::setfsuid(a0 as u32) as i64),
        152 => Ok(crate::perm::setfsgid(a0 as u32) as i64),
        159 => {
            // gidsetsize is an int: Linux compares it as unsigned.
            #[verifier::truncate]
            let cnt32 = a0 as u32;
            let user = crate::nsproxy::current().user;
            let allowed = user.setgroups_allowed.load();
            let has_cap = crate::nsproxy::ns_capable(&user, crate::perm::CAP_SETGID);
            validate_setgroups_request(cnt32, allowed, has_cap)?;
            let cnt = cnt32 as usize;
            if cnt > 0 {
                require_user_range(a1, cnt * 4)?;
            }
            let mut list: Vec<u32> = Vec::new();
            let mut k: usize = 0;
            while k < cnt
                invariant
                    0 <= k <= cnt,
                    cnt <= LINUX_NGROUPS_MAX as usize,
                decreases cnt - k,
            {
                let addr = match a1.checked_add(4 * k as u64) {
                    Some(a) => a,
                    None => return Err(EFAULT),
                };
                let raw: u32 = match read_val(addr) {
                    Ok(x) => x,
                    Err(e) => return Err(efault(e)),
                };
                let hg = match crate::nsproxy::gid_from_ns(raw) {
                    Some(x) => x,
                    None => return Err(EINVAL),
                };
                list.push(hg);
                k += 1;
            }
            // A credential holds at most 64 groups (README known gaps).
            if cnt > crate::perm::NGROUPS_MAX {
                return Err(ENOMEM);
            }
            apply_gid_cred(GidCredOp::SetGroups(&list, allowed, has_cap))
        }
        90 => sys_capget(a0, a1),
        91 => sys_capset(a0, a1),
        153 => sys_times(a0),
        154 => sys_setpgid(a0 as i32, a1 as i32),
        155 => {
            let p_opt = if a0 == 0 {
                current_process()
            } else {
                match crate::nsproxy::host_pid_for_current(a0 as u32) {
                    Some(hp) => process::find_process(hp),
                    None => None,
                }
            };
            let p = match p_opt {
                Some(x) => x,
                None => return Err(ESRCH),
            };
            Ok(crate::nsproxy::vpid_for_current(p.pgid.load()) as i64)
        }
        156 => {
            let p_opt = if a0 == 0 {
                current_process()
            } else {
                match crate::nsproxy::host_pid_for_current(a0 as u32) {
                    Some(hp) => process::find_process(hp),
                    None => None,
                }
            };
            let p = match p_opt {
                Some(x) => x,
                None => return Err(ESRCH),
            };
            Ok(crate::nsproxy::vpid_for_current(p.sid.load()) as i64)
        }
        157 => {
            let p = match current_process() {
                Some(x) => x,
                None => return Err(EPERM),
            };
            if p.pgid.load() == p.pid { return Err(EPERM); }
            p.sid.store(p.pid);
            p.pgid.store(p.pid);
            p.ctty.store(0);
            sched::autogroup_on_setsid(&p);
            Ok(crate::nsproxy::vpid_for_current(p.pid) as i64)
        }
        158 => {
            let sz = a0 as i32;
            if sz < 0 { return Err(EINVAL); }
            let c = crate::perm::current();
            let n = c.ngroups;
            if sz == 0 { return Ok(n as i64); }
            if (sz as usize) < n { return Err(EINVAL); }
            if n > 0 {
                let bytes = match n.checked_mul(4) {
                    Some(b) => b,
                    None => return Err(EINVAL),
                };
                require_user_range(a1, bytes)?;
            }
            let mut k: usize = 0;
            while k < n && k < c.groups.len()
                invariant
                    0 <= k <= n,
                decreases n - k,
            {
                let g = crate::nsproxy::gid_to_ns(c.groups[k]);
                let addr = match a1.checked_add((k as u64).saturating_mul(4)) {
                    Some(a) => a,
                    None => return Err(EFAULT),
                };
                match write_val(addr, &g) {
                    Ok(_) => {}
                    Err(e) => return Err(efault(e)),
                }
                k += 1;
            }
            Ok(n as i64)
        }
        160 => sys_uname(a0),
        161 => sys_sethostname(a0, a1 as usize, false),
        162 => sys_sethostname(a0, a1 as usize, true),
        97 => crate::nsproxy::sys_unshare(a0),
        268 => crate::nsproxy::sys_setns(a0 as i32, a1),
        163 => sys_prlimit64(0, a0 as u32, 0, a1),
        164 => sys_prlimit64(0, a0 as u32, a1, 0),
        165 => sys_getrusage(a0 as i32, a1),
        166 => {
            let p = match current_process() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let mut f = p.fs.lock_irqsave();
            let o = f.umask;
            let nu = (a0 as u32) & 0o777;
            f.umask = nu;
            p.umask.store_relaxed(nu);
            Ok(o as i64)
        }
        167 => sys_prctl(a0 as u32, a1, a2, a3, a4),
        168 => sys_getcpu(a0, a1, a2),
        169 => sys_gettimeofday(a0, a1),
        170 => sys_settimeofday(a0, a1),
        172 => {
            let sflags = sched::current_syscall_fast_flags();
            let pid = (sflags >> 32) as u32;
            if pid != 0 {
                if (sflags & sched::SFLAG_NON_INIT_PID) == 0 {
                    Ok(pid as i64)
                } else {
                    Ok(crate::nsproxy::vpid_for_current(pid) as i64)
                }
            } else {
                let p = match current_process() {
                    Some(x) => x,
                    None => return Err(EINVAL),
                };
                Ok(crate::nsproxy::vpid_for_current(p.pid) as i64)
            }
        }
        173 => {
            let p = match current_process() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let ppid = match p.parent_proc() {
                Some(pp) => crate::nsproxy::vpid_for_current(pp.pid),
                None => 0,
            };
            Ok(ppid as i64)
        }
        174 => Ok(crate::nsproxy::uid_to_ns(crate::perm::current().uid) as i64),
        175 => Ok(crate::nsproxy::uid_to_ns(crate::perm::current().euid) as i64),
        176 => Ok(crate::nsproxy::gid_to_ns(crate::perm::current().gid) as i64),
        177 => Ok(crate::nsproxy::gid_to_ns(crate::perm::current().egid) as i64),
        178 => {
            let t = match current_thread() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            Ok(crate::nsproxy::vpid_for_current(t.tid) as i64)
        }
        179 => sys_sysinfo(a0),
        180 => crate::mqueue::sys_mq_open(a0, a1 as u32, a2 as u32, a3),
        181 => crate::mqueue::sys_mq_unlink(a0),
        182 => crate::mqueue::sys_mq_timedsend(a0 as i32, a1, a2 as usize, a3 as u32, a4),
        183 => crate::mqueue::sys_mq_timedreceive(a0 as i32, a1, a2 as usize, a3, a4),
        184 => crate::mqueue::sys_mq_notify(a0 as i32, a1),
        185 => crate::mqueue::sys_mq_getsetattr(a0 as i32, a1, a2),
        234 => sys_remap_file_pages(a0, a1, a2, a3),
        235 => crate::numa_mm::sys_mbind(a0, a1, a2, a3, a4, a5 as u32),
        236 => crate::numa_mm::sys_get_mempolicy(a0, a1, a2, a3, a4),
        237 => crate::numa_mm::sys_set_mempolicy(a0 as i32, a1, a2),
        238 => crate::numa_mm::sys_migrate_pages(a0 as i32, a1, a2, a3),
        239 => crate::numa_mm::sys_move_pages(a0 as i32, a1, a2, a3, a4, a5 as i32),
        186 => crate::ipc::sys_msgget(a0 as i32, a1 as u32),
        187 => crate::ipc::sys_msgctl(a0 as i32, a1 as i32, a2),
        188 => crate::ipc::sys_msgrcv(a0 as i32, a1, a2, a3 as i64, a4 as u32),
        189 => crate::ipc::sys_msgsnd(a0 as i32, a1, a2, a3 as u32),
        190 => crate::ipc::sys_semget(a0 as i32, a1 as i32, a2 as u32),
        191 => crate::ipc::sys_semctl(a0 as i32, a1 as i32, a2 as i32, a3),
        192 => crate::ipc::sys_semtimedop(a0 as i32, a1, a2 as u32, a3),
        193 => crate::ipc::sys_semop(a0 as i32, a1, a2 as u32),
        194 => crate::ipc::sys_shmget(a0 as i32, a1, a2 as u32),
        195 => crate::ipc::sys_shmctl(a0 as i32, a1 as i32, a2),
        196 => crate::ipc::sys_shmat(a0 as i32, a1, a2 as u32),
        197 => crate::ipc::sys_shmdt(a0),
        198 => crate::net::sys_socket(a0 as u32, a1 as u32, a2 as u32),
        199 => crate::net::sys_socketpair(a0 as u32, a1 as u32, a2 as u32, a3),
        200 => crate::net::sys_bind(a0 as i32, a1, a2 as u32),
        201 => crate::net::sys_listen(a0 as i32, a1 as i32),
        202 => crate::net::sys_accept(a0 as i32, a1, a2, 0),
        203 => crate::net::sys_connect(a0 as i32, a1, a2 as u32),
        204 => crate::net::sys_getname(a0 as i32, a1, a2, false),
        205 => crate::net::sys_getname(a0 as i32, a1, a2, true),
        206 => crate::net::sys_sendto(a0 as i32, a1, a2 as usize, a3 as u32, a4, a5 as u32),
        207 => crate::net::sys_recvfrom(a0 as i32, a1, a2 as usize, a3 as u32, a4, a5),
        208 => crate::net::sys_setsockopt(a0 as i32, a1 as u32, a2 as u32, a3, a4 as u32),
        209 => crate::net::sys_getsockopt(a0 as i32, a1 as u32, a2 as u32, a3, a4),
        210 => crate::net::sys_shutdown(a0 as i32, a1 as u32),
        211 => crate::net::sys_sendmsg(a0 as i32, a1, a2 as u32),
        212 => crate::net::sys_recvmsg(a0 as i32, a1, a2 as u32),
        213 => sys_readahead(a0 as i32, a1 as i64, a2 as usize),
        241 => crate::anon::sys_perf_event_open(a0, a1 as i32, a2 as i32, a3 as i32, a4),
        242 => crate::net::sys_accept(a0 as i32, a1, a2, a3 as u32),
        243 => crate::net::sys_recvmmsg(a0 as i32, a1, a2 as u32, a3 as u32, a4),
        19 => crate::anon::sys_eventfd2(a0 as u32, a1 as u32),
        20 => crate::anon::sys_epoll_create1(a0 as u32),
        21 => crate::anon::sys_epoll_ctl(a0 as i32, a1 as u32, a2 as i32, a3),
        22 => crate::anon::sys_epoll_pwait(a0 as i32, a1, a2 as i32, a3 as i32, a4),
        441 => {
            let ms = if a3 == 0 {
                -1
            } else {
                let ns = get_ts(a3)?;
                let q = ns / 1_000_000;
                if q > i32::MAX as u64 { i32::MAX } else { q as i32 }
            };
            crate::anon::sys_epoll_pwait(a0 as i32, a1, a2 as i32, ms, a4)
        }
        85 => crate::anon::sys_timerfd_create(a0 as u32, a1 as u32),
        86 => crate::anon::sys_timerfd_settime(a0 as i32, a1 as u32, a2, a3),
        87 => crate::anon::sys_timerfd_gettime(a0 as i32, a1),
        269 => crate::net::sys_sendmmsg(a0 as i32, a1, a2 as u32, a3 as u32),
        214 => sys_brk(a0),
        215 => sys_munmap(a0, a1),
        216 => sys_mremap(a0, a1, a2, a3 as u32, a4),
        217 => crate::keys::sys_add_key(a0, a1, a2, a3 as usize, a4 as i32),
        218 => crate::keys::sys_request_key(a0, a1, a2, a3 as i32),
        219 => crate::keys::sys_keyctl(a0 as u32, a1, a2, a3, a4),
        220 => {
            validate_clone_flags(a0)?;
            let tid = if a0 & ABI_CLONE_PIDFD != 0 {
                let _v: i32 = match read_val(a2) {
                    Ok(x) => x,
                    Err(e) => return Err(efault(e)),
                };
                let tid = process::clone(regs, a0 & !ABI_CLONE_PIDFD, a1, 0, a3, a4)?;
                let pfd = crate::anon::alloc_pidfd_for(tid)?;
                match write_val(a2, &pfd) {
                    Ok(_) => {}
                    Err(e) => return Err(efault(e)),
                }
                tid
            } else {
                process::clone(regs, a0, a1, a2, a3, a4)?
            };
            let cvpid = crate::nsproxy::vpid_for_current(tid) as u64;
            if (a0 & ABI_CLONE_UNTRACED) == 0 {
                let exit_sig = a0 & ABI_CLONE_CSIGNAL;
                if a0 & ABI_CLONE_VFORK != 0 {
                    crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_VFORK_DONE, cvpid, Some(regs));
                } else if a0 & ABI_CLONE_THREAD != 0 || exit_sig != 17 {
                    crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_CLONE, cvpid, Some(regs));
                } else {
                    crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_EVENT_FORK, cvpid, Some(regs));
                }
            }
            Ok(cvpid as i64)
        }
        221 => sys_execve(regs, AT_FDCWD, a0, a1, a2, 0),
        222 => sys_mmap(a0, a1, a2 as u32, a3 as u32, a4 as i32, a5),
        223 => sys_fadvise64(a0 as i32, a1 as i64, a2 as i64, a3 as u32),
        224 => crate::zram::sys_swapon(a0, a1 as u32),
        225 => crate::zram::sys_swapoff(a0),
        226 => sys_mprotect(a0, a1, a2 as u32),
        227 => {
            let flags = a2 as u32;
            let end = match validate_msync_args(a0, a1, flags)? {
                Some(x) => x,
                None => return Ok(0),
            };
            let mm = match process::current_mm() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let mut g = mm.lock();
            if !g.is_mapped(a0, end) { return Err(ENOMEM); }
            if flags & 2 != 0 {
                let mut has_locked = false;
                let mut vkeys: Vec<u64> = Vec::new();
                g.collect_overlapping_vma_keys(a0, end, &mut vkeys);
                let mut vki: usize = 0;
                while vki < vkeys.len()
                    invariant
                        0 <= vki <= vkeys@.len(),
                    decreases vkeys@.len() - vki,
                {
                    let vk = vkeys[vki];
                    vki += 1;
                    if let Some(v) = g.vmas.get(&vk) {
                        if v.start < end && v.end > a0 && v.locked {
                            has_locked = true;
                            break;
                        }
                    }
                }
                if has_locked { return Err(EBUSY); }
            }
            usermm::sync_range(&mut g, a0, end, false);
            Ok(0)
        }
        228 => sys_mlock(a0, a1, 0),
        229 => sys_munlock(a0, a1),
        230 => sys_mlockall(a0 as u32),
        231 => {
            let mm = match process::current_mm() {
                Some(x) => x,
                None => return Err(ENOMEM),
            };
            mm.lock().munlockall();
            Ok(0)
        }
        232 => sys_mincore(a0, a1, a2),
        284 => sys_mlock(a0, a1, a2 as u32),
        233 => sys_madvise(a0, a1, a2 as u32),
        260 => sys_wait4(a0 as i32 as i64, a1, a2 as u32, a3),
        261 => sys_prlimit64(a0 as u32, a1 as u32, a2, a3),
        276 => sys_renameat2(a0 as i32, a1, a2 as i32, a3, a4 as u32),
        277 => crate::seccomp::sys_seccomp(a0 as u32, a1 as u32, a2),
        278 => {
            let take = validate_getrandom_args(a1 as usize, a2 as u32)?;
            if take == 0 {
                return Ok(0);
            }
            require_user_range(a0, take)?;
            if take <= 64 {
                let mut sb = [0u8; 64];
                crate::random::fill(&mut sb[..take]);
                return match copy_to_user(a0, &sb[..take]) {
                    Ok(_) => Ok(take as i64),
                    Err(e) => Err(efault(e)),
                };
            }
            if take <= 256 {
                let mut sb = [0u8; 256];
                crate::random::fill(&mut sb[..take]);
                return match copy_to_user(a0, &sb[..take]) {
                    Ok(_) => Ok(take as i64),
                    Err(e) => Err(efault(e)),
                };
            }
            let mut k = vfs::vops::vec_zeroed(take);
            crate::random::fill(&mut k);
            match copy_to_user(a0, &k) {
                Ok(_) => Ok(take as i64),
                Err(e) => Err(efault(e)),
            }
        }
        281 => sys_execve(regs, a0 as i32, a1, a2, a3, a4 as u32),
        5 => sys_setxattr(Some((a0, true)), a1, a2, a3 as usize, a4 as u32),
        6 => sys_setxattr(Some((a0, false)), a1, a2, a3 as usize, a4 as u32),
        7 => sys_fsetxattr(a0 as i32, a1, a2, a3 as usize, a4 as u32),
        8 => sys_getxattr(Some((a0, true)), a1, a2, a3 as usize),
        9 => sys_getxattr(Some((a0, false)), a1, a2, a3 as usize),
        10 => sys_fgetxattr(a0 as i32, a1, a2, a3 as usize),
        11 => sys_listxattr(Some((a0, true)), a1, a2 as usize),
        12 => sys_listxattr(Some((a0, false)), a1, a2 as usize),
        13 => sys_flistxattr(a0 as i32, a1, a2 as usize),
        14 => sys_removexattr(Some((a0, true)), a1),
        15 => sys_removexattr(Some((a0, false)), a1),
        16 => sys_fremovexattr(a0 as i32, a1),
        26 => crate::anon::sys_inotify_init1(a0 as u32),
        27 => crate::anon::sys_inotify_add_watch(a0 as i32, a1, a2 as u32),
        28 => crate::anon::sys_inotify_rm_watch(a0 as i32, a1 as i32),
        262 => crate::fanotify::sys_fanotify_init(a0 as u32, a1 as u32),
        263 => crate::fanotify::sys_fanotify_mark(a0 as i32, a1 as u32, a2, a3 as i32, a4),
        264 => sys_name_to_handle_at(a0 as i32, a1, a2, a3, a4 as u32),
        265 => sys_open_by_handle_at(a0 as i32, a1, a2 as i32),
        270 => sys_process_vm_rw(a0 as i32, a1, a2 as usize, a3, a4 as usize, a5, false),
        271 => sys_process_vm_rw(a0 as i32, a1, a2 as usize, a3, a4 as usize, a5, true),
        272 => sys_kcmp(a0 as u32, a1 as u32, a2 as u32, a3, a4),
        273 => crate::module::sys_finit_module(a0 as i32, a1, a2 as u32),
        279 => sys_memfd_create(a0, a1 as u32),
        280 => crate::bpf::sys_bpf(a0 as u32, a1, a2 as u32),
        282 => crate::uffd::sys_userfaultfd(a0 as u32),
        283 => sys_membarrier(a0 as i32, a1 as u32, a2 as i32),
        424 => crate::anon::sys_pidfd_send_signal(a0 as i32, a1 as u32, a2, a3 as u32),
        425 => crate::io_uring::sys_io_uring_setup(a0 as u32, a1),
        426 => crate::io_uring::sys_io_uring_enter(a0 as i32, a1 as u32, a2 as u32, a3 as u32, a4, a5 as usize),
        427 => crate::io_uring::sys_io_uring_register(a0 as i32, a1 as u32, a2, a3 as u32),
        433 => sys_fspick(a0 as i32, a1, a2 as u32),
        434 => crate::anon::sys_pidfd_open(a0 as i32, a1 as u32),
        438 => crate::anon::sys_pidfd_getfd(a0 as i32, a1 as i32, a2 as u32),
        440 => crate::syscall_mm::sys_process_madvise(a0 as i32, a1, a2 as usize, a3 as u32, a4 as u32),
        444 => crate::landlock::sys_landlock_create_ruleset(a0, a1 as usize, a2 as u32),
        445 => crate::landlock::sys_landlock_add_rule(a0 as i32, a1 as u32, a2, a3 as u32),
        446 => crate::landlock::sys_landlock_restrict_self(a0 as i32, a1 as u32),
        449 => crate::futex::waitv(a0, a1 as u32, a2 as u32, a3, a4 as u32),
        450 => crate::numa_mm::sys_set_mempolicy_home_node(a0, a1, a2, a3),
        451 => sys_cachestat(a0 as i32, a1, a2, a3 as u32),
        457 => sys_statmount(a0, a1, a2 as usize, a3 as u32),
        458 => sys_listmount(a0, a1, a2 as usize, a3 as u32),
        452 => {
            if (a3 as u32) & !(AT_SYMLINK_NOFOLLOW | AT_EMPTY_PATH) != 0 { return Err(EINVAL); }
            let (l, _, par) = lookup_at_with_parent(a0 as i32, a1, a3 as u32)?;
            do_chmod_loc(&ns(), l, par, a2 as u32)
        }
        459 => crate::landlock::sys_lsm_get_self_attr(a0 as u32, a1, a2, a3 as u32),
        460 => crate::landlock::sys_lsm_set_self_attr(a0 as u32, a1, a2 as u32, a3 as u32),
        461 => crate::landlock::sys_lsm_list_modules(a0, a1, a2 as u32),
        462 => sys_mseal(a0, a1, a2),
        468 => sys_file_getattr(a0 as i32, a1, a2, a3 as usize, a4 as u32),
        469 => sys_file_setattr(a0 as i32, a1, a2, a3 as usize, a4 as u32),
        472 => sys_fchroot(a0 as i32, a1 as u32),
        291 => {
            let flags = a2 as u32;
            let req_mask = a3 as u32;
            let lookup_flags = validate_statx_args(flags, req_mask)?;
            if (req_mask & 0x4800) == 0
                && crate::sched::current_can_walk_same_fs()
            {
                let mut pbuf = [0u8; 256];
                if let Some(p_str) = crate::uaccess::read_cstr_buf(a1, &mut pbuf, PATH_MAX)? {
                    if !p_str.is_empty() {
                        let dfd = a0 as i32;
                        let start_loc_opt: Option<Option<Loc>> = if vfs::vops::str_starts_with(p_str, "/") {
                            Some(None)
                        } else if dfd == AT_FDCWD {
                            match crate::sched::current_cwd_fast() {
                                Some(cwd) => Some(Some(cwd)),
                                None => None,
                            }
                        } else if dfd >= 0 {
                            match crate::sched::current_file_fast(dfd) {
                                Some(Ok(f)) => match &f.kind {
                                    Kind::Inode { loc, .. } => Some(Some(*loc)),
                                    _ => None,
                                },
                                _ => None,
                            }
                        } else {
                            None
                        };
                        if let Some(start_loc) = start_loc_opt {
                            if let Some(v) = crate::sched::init_vfs_ref() {
                                let follow_final = (lookup_flags & AT_SYMLINK_NOFOLLOW) == 0;
                                match v.walk_same_fs_try(start_loc, p_str, false, follow_final) {
                                    Some(Err(e)) => return Err(e),
                                    Some(Ok((l, hit, fs, _fs_id, _ro, st_dev))) => {
                                        let fs_name = fs.name();
                                        let is_nsfs = crate::procfs::is_ns_inode(fs_name, l.ino);
                                        let is_mem_fs = vfs::vops::str_eq(fs_name, "tmpfs")
                                            || vfs::vops::str_eq(fs_name, "ramfs")
                                            || vfs::vops::str_eq(fs_name, "hugetlbfs");
                                        // d_mountpoint root of this mount (a bind mount's root
                                        // is the bound inode, not the filesystem root).
                                        let is_mount_root = match v.mount_root(l.mnt) {
                                            Some(ino) => ino == l.ino,
                                            None => false,
                                        };
                                        let mut mapped_a = hit.attr;
                                        mapped_a.uid = crate::nsproxy::uid_to_ns(hit.attr.uid);
                                        mapped_a.gid = crate::nsproxy::gid_to_ns(hit.attr.gid);
                                        #[verifier::truncate]
                                        let sdev = if is_nsfs { crate::procfs::NSFS_DEV as u32 } else { st_dev as u32 };
                                        let mnt_id = (l.mnt as u64).saturating_add(1);
                                        let mut b = statx_encode_raw(&mapped_a, req_mask, is_mount_root, is_mem_fs, hit.iflags as u64, sdev, mnt_id);
                                        put_le32(&mut b, 72, hit.atime_ns);
                                        put_le32(&mut b, 104, hit.ctime_ns);
                                        put_le32(&mut b, 120, hit.mtime_ns);
                                        if (req_mask & 0x2000) != 0
                                            && (hit.attr.mode & vfs::S_IFMT) == vfs::S_IFREG
                                            && vfs::vops::str_eq(fs_name, "ext4")
                                        {
                                            let cur_mask = vfs::vops::u32_from_le([b[0], b[1], b[2], b[3]]) | 0x2000;
                                            put_le32(&mut b, 0, cur_mask);
                                            put_le32(&mut b, 152, 512u32);
                                            put_le32(&mut b, 156, 512u32);
                                        }
                                        return match copy_to_user(a4, &b) {
                                            Ok(_) => Ok(0),
                                            Err(e) => Err(efault(e)),
                                        };
                                    }
                                    None => {}
                                }
                            }
                        }
                    }
                }
            }
            let (l, a) = lookup_at(a0 as i32, a1, lookup_flags)?;
            let stx = statx_buf(&ns(), l, &a, req_mask);
            match copy_to_user(a4, &stx) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        _ => dispatch_enosys(nr),
    }
}

/// syslog(2) / klogctl: dmesg reads the kernel log here.
#[verifier::exec_allows_no_decreases_clause]
fn sys_syslog(ty: u32, buf: u64, len: i32) -> (res: R)
    ensures
        ((ty == 2u32 || ty == 3u32 || ty == 4u32)
            && len > 0i32
            && (buf == 0u64 || !crate::uaccess::spec_access_ok(buf, len as usize)))
            ==> res.is_err(),
{
    const CAP_SYS_ADMIN: u32 = 21;
    const CAP_SYSLOG: u32 = 34;
    if ty != 3 && ty != 10 {
        require_cap(crate::perm::has(CAP_SYSLOG) || crate::perm::has(CAP_SYS_ADMIN))?;
    }
    match ty {
        0 | 1 => Ok(0),
        6 => { crate::procfs::CONSOLE_LOGLEVEL.store(1); Ok(0) }
        7 => { crate::procfs::CONSOLE_LOGLEVEL.store(7); Ok(0) }
        8 => if len >= 1 && len <= 8 {
            crate::procfs::CONSOLE_LOGLEVEL.store(len as u32);
            Ok(0)
        } else {
            Err(EINVAL)
        }
        2 | 3 | 4 => {
            if buf == 0 || len < 0 { return Err(EINVAL); }
            if len == 0 { return Ok(0); }
            require_user_range(buf, len as usize)?;
            if ty == 2 {
                let wq = sched::WaitQueue::new();
                while crate::console::log_unread() == 0 {
                    if signal::pending_for_current() { return Err(ERESTARTSYS); }
                    let d = crate::time::now_ns().saturating_add(100_000_000);
                    crate::time::sleep_until_interruptible(d);
                    let _ = &wq;
                }
            }
            let mut v = Vec::new();
            crate::console::log_read(ty != 2, ty == 2, ty == 4, &mut v, len as usize);
            match copy_to_user(buf, &v) {
                Ok(_) => Ok(v.len() as i64),
                Err(e) => Err(efault(e)),
            }
        }
        5 => {
            let mut v = Vec::new();
            crate::console::log_read(true, false, true, &mut v, 0);
            crate::devices::kmsg_clear();
            Ok(0)
        }
        9 => Ok(crate::console::log_unread() as i64),
        10 => Ok(crate::console::LOG_BYTES as i64),
        _ => Err(EINVAL),
    }
}

fn prctl_get(p: &process::Process, k: u32) -> u64 {
    match p.prctl.lock_irqsave().get(&k) {
        Some(v) => *v,
        None => 0,
    }
}

fn prctl_set(p: &process::Process, k: u32, v: u64) {
    p.prctl.lock_irqsave().insert(k, v);
}

#[verifier::spinoff_prover]
fn sys_prctl(opt: u32, arg: u64, arg3: u64, arg4: u64, arg5: u64) -> R {
    let p = match current_process() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    match opt {
        PR_TIMER_CREATE_RESTORE_IDS => {
            // posixtimer_create_prctl(), for CRIU.
            if arg3 != 0 || arg4 != 0 || arg5 != 0 {
                return Err(EINVAL);
            }
            if arg == PR_TIMER_CREATE_RESTORE_IDS_OFF {
                p.timer_restore_ids.store(false);
                Ok(0)
            } else if arg == PR_TIMER_CREATE_RESTORE_IDS_ON {
                p.timer_restore_ids.store(true);
                Ok(0)
            } else if arg == PR_TIMER_CREATE_RESTORE_IDS_GET {
                Ok(if p.timer_restore_ids.load() { 1 } else { 0 })
            } else {
                Err(EINVAL)
            }
        }
        PR_SET_NAME => {
            let t = match current_thread() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let s = match read_cstr(arg, 16) {
                Ok(v) => v,
                Err(e) => {
                    if e == ENAMETOOLONG {
                        let mut b = [0u8; 15];
                        match copy_from_user(&mut b, arg) {
                            Ok(_) => {}
                            Err(ce) => return Err(efault(ce)),
                        }
                        bytes_to_lossy_string(&b)
                    } else {
                        return Err(e);
                    }
                }
            };
            let sb = s.as_str().as_bytes();
            let lim = if sb.len() < 15 { sb.len() } else { 15usize };
            let mut take: usize = 0;
            while take < lim && sb[take] != 0u8
                invariant 0 <= take <= lim <= sb@.len(),
                decreases lim - take,
            {
                take += 1;
            }
            let name = bytes_to_lossy_string(&sb[..take]);
            *t.comm.lock_irqsave() = name.clone();
            if t.tid == p.pid { *p.comm.lock_irqsave() = name; }
            Ok(0)
        }
        PR_GET_NAME => {
            let t = match current_thread() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            require_user_range(arg, 16)?;
            let mut b = [0u8; 16];
            let c = t.comm.lock_irqsave().clone();
            let cb = c.as_str().as_bytes();
            let take = if cb.len() < 15 { cb.len() } else { 15usize };
            vfs::vops::slice_copy_from_slice(&mut b[..take], &cb[..take]);
            match copy_to_user(arg, &b) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        PR_SET_PDEATHSIG => { let sig = validate_prctl_pdeathsig(arg)?; prctl_set(&p, opt, sig); Ok(0) }
        PR_GET_PDEATHSIG => {
            require_user_range(arg, 4)?;
            let v = prctl_get(&p, PR_SET_PDEATHSIG) as i32;
            match write_val(arg, &v) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        PR_SET_DUMPABLE => { let v = validate_prctl_bool_flag(arg)?; prctl_set(&p, PR_GET_DUMPABLE, prctl_dumpable_encode(v)); Ok(0) }
        PR_GET_DUMPABLE => Ok(prctl_dumpable_decode(prctl_get(&p, PR_GET_DUMPABLE)) as i64),
        PR_SET_KEEPCAPS => {
            let me = current_thread();
            let ths = p.threads.lock_irqsave().clone();
            let mut g = p.cred.lock_irqsave();
            let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
            let mut nc = crate::perm::pick_cred(own, *g);
            let _ = prctl_set_keepcaps(nc.securebits as u64, arg)?;
            nc.securebits = if arg != 0 {
                nc.securebits | crate::perm::SECBIT_KEEP_CAPS
            } else {
                nc.securebits & !crate::perm::SECBIT_KEEP_CAPS
            };
            let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
            Ok(0)
        }
        PR_GET_KEEPCAPS => Ok(prctl_get_keepcaps(crate::perm::current().securebits as u64) as i64),
        PR_GET_SECCOMP => Ok((match crate::process::current_thread() { Some(ct) => ct.seccomp_mode.load(), None => 0u32 }) as i64),
        PR_SET_SECCOMP => match arg {
            1 => crate::seccomp::set_mode_strict(),
            2 => crate::seccomp::set_mode_filter(0, arg3),
            _ => Err(EINVAL),
        },
        PR_CAPBSET_READ => { let cap = validate_prctl_cap(arg)?; Ok(((crate::perm::current().cap_bnd >> cap) & 1) as i64) }
        PR_CAPBSET_DROP => {
            let cap = validate_prctl_cap(arg)?;
            let uns = p.ns.lock_irqsave().user.clone();
            require_cap(crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SETPCAP))?;
            let me = current_thread();
            let ths = p.threads.lock_irqsave().clone();
            let mut g = p.cred.lock_irqsave();
            let own = match me { Some(ref t) => *t.own_cred.lock_irqsave(), None => None };
            let mut nc = crate::perm::pick_cred(own, *g);
            nc.cap_bnd &= !(1u64 << cap);
            let _ = p.commit_cred_locked(&mut *g, &me, &ths, nc, false);
            Ok(0)
        }
        PR_GET_SECUREBITS => Ok(crate::perm::current().securebits as i64),
        PR_SET_SECUREBITS => {
            if arg > u32::MAX as u64 { return Err(EPERM); }
            crate::perm::set_securebits_current(arg as u32)?;
            Ok(0)
        }
        PR_SET_TIMERSLACK => {
            let def = if p.prctl.lock_irqsave().contains_key(&0x10029) { prctl_get(&p, 0x10029) } else { 50_000 };
            let val = if arg == 0 { def } else { arg };
            prctl_set(&p, opt, val);
            p.timerslack_ns.store(val);
            Ok(0)
        }
        // PR_GET_TID_ADDRESS (CONFIG_CHECKPOINT_RESTORE): the calling thread's
        // clear_child_tid, which CRIU's parasite saves for each thread.
        40 => {
            let t = match current_thread() {
                Some(x) => x,
                None => return Err(EINVAL),
            };
            let v: u64 = t.clear_child_tid.load();
            match write_val(arg, &v) {
                Ok(_) => Ok(0),
                Err(_) => Err(EFAULT),
            }
        }
        // PR_SET_THP_DISABLE: MMF_DISABLE_THP_COMPLETELY, or with
        // PR_THP_DISABLE_EXCEPT_ADVISED (2) MMF_DISABLE_THP_EXCEPT_ADVISED; flags
        // only when disabling. Kept in the prctl map, which fork copies and
        // execve keeps (MMF_INIT_MASK); Linux keeps it per mm, so a CLONE_VM
        // child that changes it does not change its parent here.
        41 => {
            if arg4 != 0 || arg5 != 0 { return Err(EINVAL); }
            if (arg == 0 && arg3 != 0) || (arg3 & !2u64) != 0 { return Err(EINVAL); }
            let v: u64 = if arg == 0 { 0 } else if arg3 != 0 { 3 } else { 1 };
            prctl_set(&p, 41, v);
            Ok(0)
        }
        // PR_GET_THP_DISABLE: 0, 1, or 1 | PR_THP_DISABLE_EXCEPT_ADVISED.
        42 => {
            if arg != 0 || arg3 != 0 || arg4 != 0 || arg5 != 0 { return Err(EINVAL); }
            let v = prctl_get(&p, 41);
            Ok(if v == 1 { 1 } else if v == 3 { 3 } else { 0 })
        }
        // PR_PAC_GET_ENABLED_KEYS: Levia keeps all four address keys enabled.
        61 => {
            if arg != 0 || arg3 != 0 || arg4 != 0 || arg5 != 0 { return Err(EINVAL); }
            if crate::sched::arch_sched_op(crate::sched::ArchSchedOp::KernelPacStatus) == 0 { return Err(EINVAL); }
            Ok(0xf)
        }
        PR_GET_TIMERSLACK => Ok(if p.prctl.lock_irqsave().contains_key(&PR_SET_TIMERSLACK) { prctl_get(&p, PR_SET_TIMERSLACK) } else { 50_000 } as i64),
        PR_SET_CHILD_SUBREAPER => { prctl_set(&p, opt, if arg != 0 { 1 } else { 0 }); Ok(0) }
        PR_GET_CHILD_SUBREAPER => {
            require_user_range(arg, 4)?;
            let v = prctl_get(&p, PR_SET_CHILD_SUBREAPER) as i32;
            match write_val(arg, &v) {
                Ok(_) => Ok(0),
                Err(e) => Err(efault(e)),
            }
        }
        PR_SET_NO_NEW_PRIVS => { validate_prctl_no_new_privs(true, arg, arg3, arg4, arg5)?; prctl_set(&p, opt, 1); Ok(0) }
        PR_GET_NO_NEW_PRIVS => { validate_prctl_no_new_privs(false, arg, arg3, arg4, arg5)?; Ok(prctl_get(&p, PR_SET_NO_NEW_PRIVS) as i64) }
        PR_CAP_AMBIENT => {
            let c = crate::perm::current();
            let secbits = c.securebits as u64;
            let raw_amb = prctl_get(&p, PR_CAP_AMBIENT);
            let cp = c.cap_prm;
            let ci = c.cap_inh;
            let cur_amb = raw_amb & (cp & ci);
            proof {
                assert((cur_amb & !(cp & ci)) == 0u64) by (bit_vector)
                    requires cur_amb == (raw_amb & (cp & ci));
            }
            let (ret, next) = validate_prctl_cap_ambient(arg, arg3, arg4, arg5, cp, ci, cur_amb, secbits)?;
            if let Some(v) = next { prctl_set(&p, PR_CAP_AMBIENT, v); }
            Ok(ret)
        }
        31 | 32 => {
            let cmd = if opt == 31 { 0x2401u32 } else { 0x2400u32 };
            let ft = p.files.lock_irqsave().clone();
            let files_list = ft.snapshot_files();
            let mut fi: usize = 0;
            while fi < files_list.len()
                invariant
                    0 <= fi <= files_list@.len(),
                decreases files_list.len() - fi,
            {
                let f = &files_list[fi];
                if let Kind::Anon(ref a) = f.kind {
                    if a.as_perf_event().is_some() {
                        let _ = a.ioctl(cmd, 0);
                    }
                }
                fi += 1;
            }
            Ok(0)
        }
        35 => { // PR_SET_MM
            const PR_SET_MM_START_CODE: u64 = 1;
            const PR_SET_MM_ENV_END: u64 = 11;
            const PR_SET_MM_START_STACK: u64 = 5;
            const PR_SET_MM_ARG_START: u64 = 8;
            const PR_SET_MM_AUXV: u64 = 12;
            const PR_SET_MM_EXE_FILE: u64 = 13;
            const PR_SET_MM_MAP: u64 = 14;
            const PR_SET_MM_MAP_SIZE: u64 = 15;
            if arg5 != 0 || (arg4 != 0 && arg != PR_SET_MM_AUXV && arg != PR_SET_MM_MAP && arg != PR_SET_MM_MAP_SIZE) {
                return Err(EINVAL);
            }
            if arg == PR_SET_MM_MAP_SIZE {
                let sz = 104u32;
                return match write_val(arg3, &sz) {
                    Ok(_) => Ok(0),
                    Err(e) => Err(efault(e)),
                };
            }
            let min_addr = crate::storage::MMAP_MIN_ADDR.load() as u64;
            let mm = p.mm.lock_irqsave().clone();
            if arg == PR_SET_MM_MAP {
                // prctl_set_mm_map(): no capability, but for a new exe_fd
                if arg4 != 104 { return Err(EINVAL); }
                let mut raw = [0u8; 104];
                if copy_from_user(&mut raw, arg3).is_err() { return Err(EFAULT); }
                let mut v = [0u64; 11];
                let mut vi: usize = 0;
                while vi < 11
                    decreases 11 - vi,
                {
                    v[vi] = read_u64_le_at(&raw, vi * 8);
                    vi += 1;
                }
                if !prctl_mm_map_ok(&v, min_addr) {
                    return Err(EINVAL);
                }
                let auxv_ptr = read_u64_le_at(&raw, 88);
                let auxv_size = vfs::vops::u32_from_le([raw[96], raw[97], raw[98], raw[99]]);
                let exe_fd = vfs::vops::u32_from_le([raw[100], raw[101], raw[102], raw[103]]);
                let new_auxv = if auxv_size != 0 {
                    if auxv_ptr == 0 || auxv_size as usize > PRCTL_AUXV_WORDS * 8 {
                        return Err(EINVAL);
                    }
                    Some(prctl_read_auxv(auxv_ptr, auxv_size as usize)?)
                } else {
                    None
                };
                if exe_fd != u32::MAX {
                    // checkpoint_restore_ns_capable(); the exe link itself is
                    // not replaced (PR_SET_MM_EXE_FILE is a listed gap)
                    let uns = p.ns.lock_irqsave().user.clone();
                    require_cap(crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SYS_ADMIN)
                        || crate::nsproxy::ns_capable(&uns, crate::perm::CAP_CHECKPOINT_RESTORE))?;
                }
                {
                    let mut g = mm.lock();
                    g.start_code = v[0];
                    g.end_code = v[1];
                    g.start_data = v[2];
                    g.end_data = v[3];
                    g.brk_start = v[4];
                    g.brk = v[5];
                    g.start_stack = v[6];
                    if let Some(a) = new_auxv {
                        g.saved_auxv = a;
                    }
                }
                p.arg_start.store(v[7]);
                p.arg_end.store(v[8]);
                p.env_start.store(v[9]);
                p.env_end.store(v[10]);
                return Ok(0);
            }
            // the single fields: capable(CAP_SYS_RESOURCE)
            require_cap(crate::perm::has(crate::perm::CAP_SYS_RESOURCE))?;
            if arg == PR_SET_MM_EXE_FILE {
                return Ok(0);
            }
            if arg == PR_SET_MM_AUXV {
                // prctl_set_auxv(): the whole vector, zero-filled, its last
                // pair AT_NULL
                if arg4 > (PRCTL_AUXV_WORDS * 8) as u64 {
                    return Err(EINVAL);
                }
                let a = prctl_read_auxv(arg3, arg4 as usize)?;
                mm.lock().saved_auxv = a;
                return Ok(0);
            }
            if arg3 >= crate::usermm::TASK_SIZE || arg3 < min_addr {
                return Err(EINVAL);
            }
            if arg < PR_SET_MM_START_CODE || arg > PR_SET_MM_ENV_END {
                return Err(EINVAL);
            }
            // prctl_set_mm(): the current fields with this one changed must
            // pass validate_prctl_map_addr(); the stack, argument and
            // environment fields need a mapping at or above the address
            let mut g = mm.lock();
            let mut v: [u64; 11] = [
                g.start_code, g.end_code, g.start_data, g.end_data, g.brk_start, g.brk, g.start_stack,
                p.arg_start.load(), p.arg_end.load(), p.env_start.load(), p.env_end.load(),
            ];
            // the options' numbers are not the fields' order: 5 is
            // start_stack, 6 start_brk, 7 brk
            let slot: usize = if arg == PR_SET_MM_START_STACK { 6 } else if arg == 6 { 4 } else if arg == 7 { 5 } else { (arg - 1) as usize };
            v[slot] = arg3;
            if !prctl_mm_map_ok(&v, min_addr) {
                return Err(EINVAL);
            }
            if arg == PR_SET_MM_START_STACK || arg >= PR_SET_MM_ARG_START {
                let mapped = g.find(arg3).is_some() || vfs::vops::btree_next_key_u64(&g.vmas, arg3).is_some();
                if !mapped {
                    return Err(EFAULT);
                }
            }
            g.start_code = v[0];
            g.end_code = v[1];
            g.start_data = v[2];
            g.end_data = v[3];
            g.brk_start = v[4];
            g.brk = v[5];
            g.start_stack = v[6];
            p.arg_start.store(v[7]);
            p.arg_end.store(v[8]);
            p.env_start.store(v[9]);
            p.env_end.store(v[10]);
            Ok(0)
        }
        55 => crate::numa_mm::prctl_tagged_addr(true, arg),
        56 => crate::numa_mm::prctl_tagged_addr(false, 0),
        0x5356_4d41 => { // PR_SET_VMA
            const PR_SET_VMA_ANON_NAME: u64 = 0;
            if arg != PR_SET_VMA_ANON_NAME {
                return Err(EINVAL);
            }
            let start = crate::uaccess::untagged_user_va(arg3);
            let len = arg4;
            let name_ptr = arg5;
            if (start & (crate::usermm::PAGE - 1)) != 0 || start >= crate::usermm::TASK_SIZE {
                return Err(EINVAL);
            }
            let name_opt = if name_ptr == 0 {
                None
            } else {
                let s = match read_cstr(name_ptr, crate::usermm::ANON_VMA_NAME_MAX_LEN) {
                    Ok(v) => v,
                    Err(e) => return Err(if e == ENAMETOOLONG { EINVAL } else { e }),
                };
                if s.is_empty() {
                    None
                } else {
                    crate::usermm::validate_vma_anon_name(s.as_str().as_bytes())?;
                    Some(Arc::new(s))
                }
            };
            if len == 0 {
                return Ok(0);
            }
            let aligned_len = match len.checked_add(crate::usermm::PAGE - 1) {
                Some(v) => v & !(crate::usermm::PAGE - 1),
                None => return Err(EINVAL),
            };
            let end = match start.checked_add(aligned_len) {
                Some(e) if e > start && e <= crate::usermm::TASK_SIZE => e,
                _ => return Err(EINVAL),
            };
            let mm = p.mm.lock_irqsave().clone();
            let mut g = mm.lock();
            g.set_vma_anon_name(start, end, name_opt)?;
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

fn sys_futex(uaddr: u64, op: u32, val: u32, tmo: u64, uaddr2: u64, val3: u32) -> R {
    let uaddr = crate::uaccess::untagged_user_va(uaddr);
    let uaddr2 = crate::uaccess::untagged_user_va(uaddr2);
    const FUTEX_WAIT: u32 = 0;
    const FUTEX_WAKE: u32 = 1;
    const FUTEX_REQUEUE: u32 = 3;
    const FUTEX_CMP_REQUEUE: u32 = 4;
    const FUTEX_WAKE_OP: u32 = 5;
    const FUTEX_LOCK_PI: u32 = 6;
    const FUTEX_UNLOCK_PI: u32 = 7;
    const FUTEX_TRYLOCK_PI: u32 = 8;
    const FUTEX_WAIT_BITSET: u32 = 9;
    const FUTEX_WAKE_BITSET: u32 = 10;
    const FUTEX_WAIT_REQUEUE_PI: u32 = 11;
    const FUTEX_CMP_REQUEUE_PI: u32 = 12;
    const FUTEX_LOCK_PI2: u32 = 13;
    let cmd = op & 0x7f;
    let private = op & 128 != 0;
    if cmd == FUTEX_WAIT && op & 256 != 0 {
        return Err(ENOSYS);
    }
    match cmd {
        FUTEX_WAIT | FUTEX_WAIT_BITSET => {
            let t = if tmo != 0 {
                let ns = get_ts(tmo)?;
                Some(if cmd == FUTEX_WAIT_BITSET {
                    let now = if op & 256 != 0 { crate::time::realtime_ns() } else { crate::time::now_ns() };
                    ns.saturating_sub(now)
                } else { ns })
            } else { None };
            let bitset = if cmd == FUTEX_WAIT_BITSET { val3 } else { u32::MAX };
            crate::futex::wait(uaddr, val, t, private, bitset)?;
            Ok(0)
        }
        FUTEX_WAKE | FUTEX_WAKE_BITSET => {
            let bitset = if cmd == FUTEX_WAKE_BITSET { val3 } else { u32::MAX };
            let n = crate::futex::wake(uaddr, val, private, bitset)?;
            Ok(n as i64)
        }
        FUTEX_REQUEUE => {
            let n = crate::futex::requeue(uaddr, uaddr2, val, tmo as u32, None, private)?;
            Ok(n as i64)
        }
        FUTEX_CMP_REQUEUE => {
            let n = crate::futex::requeue(uaddr, uaddr2, val, tmo as u32, Some(val3), private)?;
            Ok(n as i64)
        }
        FUTEX_WAKE_OP => {
            let n = crate::futex::wake_op(uaddr, uaddr2, val, tmo as u32, val3, private)?;
            Ok(n as i64)
        }
        FUTEX_LOCK_PI | FUTEX_LOCK_PI2 => {
            let t = if tmo != 0 {
                let ns = get_ts(tmo)?;
                let now = if cmd == FUTEX_LOCK_PI || (op & 256 != 0) {
                    crate::time::realtime_ns()
                } else {
                    crate::time::now_ns()
                };
                Some(ns.saturating_sub(now))
            } else { None };
            crate::futex::lock_pi(uaddr, t, private, false)?;
            Ok(0)
        }
        FUTEX_UNLOCK_PI => {
            crate::futex::unlock_pi(uaddr, private)?;
            Ok(0)
        }
        FUTEX_TRYLOCK_PI => {
            crate::futex::lock_pi(uaddr, None, private, true)?;
            Ok(0)
        }
        FUTEX_WAIT_REQUEUE_PI => {
            let t = if tmo != 0 {
                let ns = get_ts(tmo)?;
                let now = if op & 256 != 0 { crate::time::realtime_ns() } else { crate::time::now_ns() };
                Some(ns.saturating_sub(now))
            } else { None };
            crate::futex::wait_requeue_pi(uaddr, val, t, uaddr2, private)?;
            Ok(0)
        }
        FUTEX_CMP_REQUEUE_PI => {
            let n = crate::futex::cmp_requeue_pi(uaddr, uaddr2, val, tmo as u32, val3, private)?;
            Ok(n as i64)
        }
        _ => {
            inc_enosys(98);
            Err(ENOSYS)
        }
    }
}

fn ioprio_thread(who: i32) -> Result<Arc<process::Thread>, i32> {
    if who < 0 { return Err(ESRCH); }
    if who == 0 {
        return match current_thread() {
            Some(x) => Ok(x),
            None => Err(ESRCH),
        };
    }
    let hpid = match crate::nsproxy::host_pid_for_current(who as u32) {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let found = process::TIDS.lock_irqsave().get(&hpid).cloned();
    if let Some(t) = found {
        Ok(t)
    } else {
        let p = match process::find_process(hpid) {
            Some(x) => x,
            None => return Err(ESRCH),
        };
        let first = p.threads.lock_irqsave().first().cloned();
        match first {
            Some(t) => Ok(t),
            None => Err(ESRCH),
        }
    }
}

fn ioprio_can_set(c: &crate::perm::Cred, tc: &crate::perm::Cred, can_nice: bool) -> bool {
    c.euid == 0 || c.euid == tc.uid || c.euid == tc.euid || can_nice
}

fn sys_ioprio_set(which: i32, who: i32, ioprio: i32) -> R {
    if (ioprio as u32) & !0xffff != 0 { return Err(EINVAL); }
    let class = ((ioprio as u32) >> 13) & 0x7;
    let data = (ioprio as u32) & 0x1fff;
    match class {
        0 => { if data != 0 { return Err(EINVAL); } }
        1 => {
            if data >= 8 { return Err(EINVAL); }
            require_cap(crate::perm::has(crate::perm::CAP_SYS_ADMIN) || crate::perm::has(crate::perm::CAP_SYS_NICE))?;
        }
        2 | 3 => { if data >= 8 { return Err(EINVAL); } }
        _ => return Err(EINVAL),
    }
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let c = crate::perm::current();
    let can_nice = c.has(crate::perm::CAP_SYS_NICE);
    match which {
        1 => {
            let th = ioprio_thread(who)?;
            if !ioprio_can_set(&c, &th.process.cred(), can_nice) { return Err(EPERM); }
            th.ioprio.store(ioprio as u16);
            if th.tid == th.process.pid {
                th.process.ioprio.store(ioprio as u16);
            }
            Ok(0)
        }
        2 | 3 => {
            if who < 0 { return Err(ESRCH); }
            let all_procs = process::all_processes();
            let mut procs: Vec<Arc<process::Process>> = Vec::new();
            if which == 2 {
                let pgid = if who == 0 {
                    me.pgid.load()
                } else {
                    match crate::nsproxy::host_pid_for_current(who as u32) {
                        Some(x) => x,
                        None => return Err(ESRCH),
                    }
                };
                let mut i: usize = 0;
                while i < all_procs.len()
                    decreases all_procs.len() - i,
                {
                    if all_procs[i].pgid.load() == pgid {
                        procs.push(all_procs[i].clone());
                    }
                    i += 1;
                }
            } else {
                let uid = if who == 0 { c.uid } else { who as u32 };
                let mut i: usize = 0;
                while i < all_procs.len()
                    decreases all_procs.len() - i,
                {
                    if all_procs[i].cred().uid == uid {
                        procs.push(all_procs[i].clone());
                    }
                    i += 1;
                }
            }
            if procs.is_empty() { return Err(ESRCH); }
            let mut i: usize = 0;
            while i < procs.len()
                decreases procs.len() - i,
            {
                if !ioprio_can_set(&c, &procs[i].cred(), can_nice) { return Err(EPERM); }
                i += 1;
            }
            let mut pi: usize = 0;
            while pi < procs.len()
                decreases procs.len() - pi,
            {
                let p = &procs[pi];
                p.ioprio.store(ioprio as u16);
                let ths = p.threads.lock_irqsave().clone();
                let mut ti: usize = 0;
                while ti < ths.len()
                    decreases ths.len() - ti,
                {
                    ths[ti].ioprio.store(ioprio as u16);
                    ti += 1;
                }
                pi += 1;
            }
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

fn sys_ioprio_get(which: i32, who: i32) -> R {
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    match which {
        1 => {
            let th = ioprio_thread(who)?;
            Ok(th.ioprio.load() as i64)
        }
        2 | 3 => {
            if who < 0 { return Err(ESRCH); }
            let all_procs = process::all_processes();
            let mut procs: Vec<Arc<process::Process>> = Vec::new();
            if which == 2 {
                let pgid = if who == 0 {
                    me.pgid.load()
                } else {
                    match crate::nsproxy::host_pid_for_current(who as u32) {
                        Some(x) => x,
                        None => return Err(ESRCH),
                    }
                };
                let mut i: usize = 0;
                while i < all_procs.len()
                    invariant 0 <= i <= all_procs@.len(),
                    decreases all_procs.len() - i,
                {
                    if all_procs[i].pgid.load() == pgid {
                        procs.push(all_procs[i].clone());
                    }
                    i += 1;
                }
            } else {
                let uid = if who == 0 { crate::perm::current().uid } else { who as u32 };
                let mut i: usize = 0;
                while i < all_procs.len()
                    invariant 0 <= i <= all_procs@.len(),
                    decreases all_procs.len() - i,
                {
                    if all_procs[i].cred().uid == uid {
                        procs.push(all_procs[i].clone());
                    }
                    i += 1;
                }
            }
            if procs.is_empty() { return Err(ESRCH); }
            let mut best: Option<u16> = None;
            let mut pi: usize = 0;
            while pi < procs.len()
                invariant 0 <= pi <= procs@.len(),
                decreases procs.len() - pi,
            {
                let ths = procs[pi].threads.lock_irqsave().clone();
                let mut ti: usize = 0;
                while ti < ths.len()
                    invariant 0 <= ti <= ths@.len(),
                    decreases ths.len() - ti,
                {
                    let raw = ths[ti].ioprio.load();
                    let eff = if (raw >> 13) == 0 {
                        let nice = clamp_i32(ths[ti].nice.load(), -20, 19);
                        (2u16 << 13) | (((nice + 20) / 5) as u16)
                    } else {
                        raw
                    };
                    best = match best {
                        Some(b) => Some(if b < eff { b } else { eff }),
                        None => Some(eff),
                    };
                    ti += 1;
                }
                pi += 1;
            }
            match best {
                Some(v) => Ok(v as i64),
                None => Err(ESRCH),
            }
        }
        _ => Err(EINVAL),
    }
}

fn sys_set_robust_list(head: u64, len: usize) -> R {
    crate::futex::set_robust_list(head, len)?;
    Ok(0)
}

fn sys_get_robust_list(pid: i32, head_ptr: u64, len_ptr: u64) -> R {
    if pid < 0 { return Err(ESRCH); }
    let th = if pid == 0 {
        match current_thread() {
            Some(x) => x,
            None => return Err(ESRCH),
        }
    } else {
        ioprio_thread(pid)?
    };
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    crate::ptrace::ptrace_may_access(&me, &th.process)?;
    let (head, len) = crate::futex::get_robust_list(&th);
    require_user_range(head_ptr, 8)?;
    require_user_range(len_ptr, 8)?;
    match write_val(head_ptr, &head) {
        Ok(_) => {}
        Err(e) => return Err(efault(e)),
    }
    match write_val(len_ptr, &len) {
        Ok(_) => Ok(0),
        Err(e) => Err(efault(e)),
    }
}

fn sys_getcpu(cpu_ptr: u64, node_ptr: u64, _tcache: u64) -> R {
    let cpu = crate::percpu::this_cpu() as u32;
    if cpu_ptr != 0 {
        require_user_range(cpu_ptr, 4)?;
        match write_val(cpu_ptr, &cpu) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    if node_ptr != 0 {
        require_user_range(node_ptr, 4)?;
        match write_val(node_ptr, &0u32) {
            Ok(_) => {}
            Err(e) => return Err(efault(e)),
        }
    }
    Ok(0)
}

pub(crate) fn read_iovecs(ptr: u64, cnt: usize) -> Result<(Vec<[u64; 2]>, usize), i32> {
    validate_iovec_cnt(cnt)?;
    if cnt > 0 {
        require_user_range(ptr, cnt * 16)?;
    }
    let mut out = Vec::with_capacity(cnt);
    let mut tot = 0usize;
    let mut i: usize = 0;
    while i < cnt
        invariant
            tot <= SSIZE_MAX,
            0 <= i <= cnt,
            cnt <= UIO_MAXIOV,
        decreases cnt - i,
    {
        let addr = match ptr.checked_add((i as u64).saturating_mul(16)) {
            Some(a) => a,
            None => return Err(EFAULT),
        };
        let v: [u64; 2] = match read_val(addr) {
            Ok(x) => x,
            Err(e) => return Err(efault(e)),
        };
        let (nt, _) = iovec_accumulate_len(tot, v[1])?;
        tot = nt;
        out.push(v);
        i += 1;
    }
    Ok((out, tot))
}

fn sys_process_vm_rw(pid: i32, lvec: u64, liovcnt: usize, rvec: u64, riovcnt: usize, flags: u64, write: bool) -> R {
    if flags != 0 { return Err(EINVAL); }
    validate_iovec_cnt(liovcnt)?;
    validate_iovec_cnt(riovcnt)?;
    let (lvecs, ltot) = read_iovecs(lvec, liovcnt)?;
    let (rvecs, rtot) = read_iovecs(rvec, riovcnt)?;
    if pid <= 0 { return Err(ESRCH); }
    let hpid = match crate::nsproxy::host_pid_for_current(pid as u32) {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let target = match process::find_process(hpid) {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    let me = match current_process() {
        Some(x) => x,
        None => return Err(ESRCH),
    };
    crate::ptrace::ptrace_may_access(&me, &target)?;
    if ltot == 0 || rtot == 0 { return Ok(0); }

    let target_mm = target.mm.lock_irqsave().clone();
    let cap0 = if ltot < rtot { ltot } else { rtot };
    let buf_cap = if cap0 < 65536 { cap0 } else { 65536usize };
    let mut buf = vfs::vops::vec_zeroed(buf_cap);
    let mut li = 0usize;
    let mut loff = 0u64;
    let mut ri = 0usize;
    let mut roff = 0u64;
    let mut total = 0usize;

    loop
        invariant
            0 <= li <= lvecs@.len(),
            0 <= ri <= rvecs@.len(),
            0 <= total <= SSIZE_MAX,
        decreases SSIZE_MAX - total,
    {
        if buf.is_empty() || total >= SSIZE_MAX { break; }
        while li < lvecs.len() && loff >= lvecs[li][1]
            invariant 0 <= li <= lvecs@.len(),
            decreases lvecs@.len() - li,
        { li += 1; loff = 0; }
        while ri < rvecs.len() && roff >= rvecs[ri][1]
            invariant 0 <= ri <= rvecs@.len(),
            decreases rvecs@.len() - ri,
        { ri += 1; roff = 0; }
        if li >= lvecs.len() || ri >= rvecs.len() { break; }

        let lbase = match lvecs[li][0].checked_add(loff) {
            Some(a) => a,
            None => if total > 0 { break; } else { return Err(EFAULT); },
        };
        let rbase = match rvecs[ri][0].checked_add(roff) {
            Some(a) => a,
            None => if total > 0 { break; } else { return Err(EFAULT); },
        };
        let lrem = lvecs[li][1] - loff;
        let rrem = rvecs[ri][1] - roff;
        let rem_u64 = if lrem < rrem { lrem } else { rrem };
        let n0 = if rem_u64 < buf.len() as u64 { rem_u64 as usize } else { buf.len() };
        let n = n0.min(SSIZE_MAX - total);
        if n == 0 { break; }
        if write {
            if copy_from_user(&mut buf[..n], lbase).is_err() {
                if total > 0 { break; } else { return Err(EFAULT); }
            }
            let copy_len = n.min(buf.len());
            let wrote_raw = {
                let mut g = target_mm.lock();
                match g.write_bytes_user(rbase, &buf[..copy_len]) {
                    Ok(k) => k,
                    Err(e) => if total > 0 { break; } else { return Err(e); },
                }
            };
            let wrote = wrote_raw.min(n);
            loff = loff.saturating_add(wrote as u64);
            roff = roff.saturating_add(wrote as u64);
            total += wrote;
            if wrote < n { break; }
        } else {
            let got_raw = {
                let mut g = target_mm.lock();
                match g.read_bytes_user(rbase, &mut buf[..n]) {
                    Ok(k) => k,
                    Err(e) => if total > 0 { break; } else { return Err(e); },
                }
            };
            let got = got_raw.min(n);
            let copy_len = got.min(buf.len());
            if copy_to_user(lbase, &buf[..copy_len]).is_err() {
                if total > 0 { break; } else { return Err(EFAULT); }
            }
            loff = loff.saturating_add(got as u64);
            roff = roff.saturating_add(got as u64);
            total += got;
            if got < n { break; }
        }
    }
    Ok(total as i64)
}

fn sys_membarrier(cmd: i32, flags: u32, _cpu_id: i32) -> R {
    const CMD_QUERY: i32 = 0;
    const CMD_GLOBAL: i32 = 1;
    const CMD_GLOBAL_EXPEDITED: i32 = 2;
    const CMD_REGISTER_GLOBAL_EXPEDITED: i32 = 4;
    const CMD_PRIVATE_EXPEDITED: i32 = 8;
    const CMD_REGISTER_PRIVATE_EXPEDITED: i32 = 16;
    const CMD_PRIVATE_EXPEDITED_SYNC_CORE: i32 = 32;
    const CMD_REGISTER_PRIVATE_EXPEDITED_SYNC_CORE: i32 = 64;
    const CMD_GET_REGISTRATIONS: i32 = 512;
    const MASK: i64 = (CMD_GLOBAL | CMD_GLOBAL_EXPEDITED | CMD_REGISTER_GLOBAL_EXPEDITED
        | CMD_PRIVATE_EXPEDITED | CMD_REGISTER_PRIVATE_EXPEDITED
        | CMD_PRIVATE_EXPEDITED_SYNC_CORE | CMD_REGISTER_PRIVATE_EXPEDITED_SYNC_CORE
        | CMD_GET_REGISTRATIONS) as i64;
    if flags != 0 { return Err(EINVAL); }
    let mm = match process::current_mm() {
        Some(x) => x,
        None => return Err(EINVAL),
    };
    match cmd {
        CMD_QUERY => Ok(MASK),
        CMD_GLOBAL | CMD_GLOBAL_EXPEDITED => {
            crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            crate::smp::membarrier_ipi(!0u64);
            Ok(0)
        }
        CMD_REGISTER_GLOBAL_EXPEDITED => {
            mm.lock().membarrier_state |= CMD_GLOBAL_EXPEDITED as u32;
            Ok(0)
        }
        CMD_REGISTER_PRIVATE_EXPEDITED => {
            mm.lock().membarrier_state |= CMD_PRIVATE_EXPEDITED as u32;
            Ok(0)
        }
        CMD_PRIVATE_EXPEDITED => {
            let (ok, my_pa) = {
                let g = mm.lock();
                ((g.membarrier_state & (CMD_PRIVATE_EXPEDITED as u32)) != 0, g.pt.root_pa())
            };
            if !ok {
                return Err(EPERM);
            }
            crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if my_pa != 0 {
                let me = crate::percpu::this_cpu();
                let mut mask: u64 = 0;
                let mut c: usize = 0;
                while c < crate::percpu::MAX_CPUS
                    invariant 0 <= c <= crate::percpu::MAX_CPUS,
                    decreases crate::percpu::MAX_CPUS - c,
                {
                    if c != me && crate::usermm::cpu_active_pa(c) == my_pa {
                        mask |= 1u64 << c;
                    }
                    c += 1;
                }
                if mask != 0 {
                    crate::smp::membarrier_ipi(mask);
                }
            }
            Ok(0)
        }
        CMD_REGISTER_PRIVATE_EXPEDITED_SYNC_CORE => {
            mm.lock().membarrier_state |= CMD_PRIVATE_EXPEDITED_SYNC_CORE as u32;
            Ok(0)
        }
        CMD_PRIVATE_EXPEDITED_SYNC_CORE => {
            let (ok, my_pa) = {
                let g = mm.lock();
                ((g.membarrier_state & (CMD_PRIVATE_EXPEDITED_SYNC_CORE as u32)) != 0, g.pt.root_pa())
            };
            if !ok {
                return Err(EPERM);
            }
            crate::sysreg::cpu_op(crate::sysreg::CpuOp::FenceSeqCst, 0);
            if my_pa != 0 {
                let me = crate::percpu::this_cpu();
                let mut mask: u64 = 0;
                let mut c: usize = 0;
                while c < crate::percpu::MAX_CPUS
                    invariant 0 <= c <= crate::percpu::MAX_CPUS,
                    decreases crate::percpu::MAX_CPUS - c,
                {
                    if c != me && crate::usermm::cpu_active_pa(c) == my_pa {
                        mask |= 1u64 << c;
                    }
                    c += 1;
                }
                if mask != 0 {
                    crate::smp::membarrier_ipi(mask);
                }
            }
            Ok(0)
        }
        CMD_GET_REGISTRATIONS => Ok(mm.lock().membarrier_state as i64),
        _ => Err(EINVAL),
    }
}

/// On every way back to EL0: preempt, then deliver signals (`exit_to_user_mode_loop()`).
/// Returns with IRQs masked, as ret_to_user needs.
#[cfg_attr(not(verus_keep_ghost), no_mangle)]
#[verifier::exec_allows_no_decreases_clause]
pub extern "C" fn exit_to_user_mode(regs: &mut PtRegs) {
    let ret = if regs.syscallno >= 0 { Some(regs.user_regs.regs[0] as i64) } else { None };
    regs.syscallno = -1;
    let restart_ret = match ret {
        Some(v) => signal::is_restart_errno(v),
        None => false,
    };
    if !restart_ret {
        crate::sysreg::disable_irqs();
        let sflags = sched::current_syscall_fast_flags();
        if !sched::CPUS.this().need_resched.load_relaxed()
            && (sflags & (sched::SFLAG_EXIT_WORK | sched::SFLAG_PTRACED | sched::SFLAG_FROZEN)) == 0
            && !crate::cgroup::cpu_or_mem_throttle_pending()
            && crate::ptrace::SS_CPU_MASK.val.load_relaxed() == 0
        {
            return;
        }
    }
    let mut first = true;
    loop {
        crate::sysreg::enable_irqs();
        crate::cgroup::maybe_throttle_current_cpu();
        crate::usermm::handle_cgroup_mem_high();
        if crate::cgroup::is_current_frozen() && !signal::fatal_pending_for_current() {
            crate::cgroup::park_if_frozen();
        }
        if sched::CPUS.this().need_resched.load_relaxed() { sched::schedule(); }
        if signal::exit_work_pending() || (first && restart_ret) {
            signal::do_signal(regs, if first { ret } else { None });
        }
        first = false;
        crate::sysreg::disable_irqs();
        if !sched::CPUS.this().need_resched.load_relaxed()
            && !signal::exit_work_pending()
            && (!crate::cgroup::is_current_frozen() || signal::fatal_pending_for_current())
        {
            if (sched::current_syscall_fast_flags() & sched::SFLAG_PTRACED) != 0
                || crate::ptrace::SS_CPU_MASK.val.load_relaxed() != 0
            {
                crate::ptrace::ptrace_notify_event(crate::ptrace::PTRACE_NOTIFY_PREPARE_ERET, 0, Some(regs));
            }
            break;
        }
    }
}

} // verus!

// Compile-time ABI parity checks ensuring mirrored constants inside `verus!`
// stay identical to `crate::process` and `crate::nsproxy`.
const _: () = assert!(
    ABI_O_ACCMODE == O_ACCMODE
        && ABI_O_RDONLY == O_RDONLY
        && ABI_O_WRONLY == O_WRONLY
        && ABI_O_RDWR == process::O_RDWR
        && ABI_O_CREAT == O_CREAT
        && ABI_O_EXCL == O_EXCL
        && ABI_O_TRUNC == O_TRUNC
        && ABI_O_APPEND == O_APPEND
        && ABI_O_NONBLOCK == O_NONBLOCK
        && ABI_O_ASYNC == O_ASYNC
        && ABI_O_DIRECTORY == O_DIRECTORY
        && ABI_O_NOFOLLOW == O_NOFOLLOW
        && ABI_O_DIRECT == O_DIRECT
        && ABI_O_CLOEXEC == O_CLOEXEC
        && ABI_O_PATH == O_PATH
        && ABI_O_TMPFILE == ((ABI_O_TMPFILE_BIT | ABI_O_DIRECTORY) as u64)
        && MAX_IO == (1usize << 20)
        && UTIME_NOW == ((1i64 << 30) - 1)
        && UTIME_OMIT == ((1i64 << 30) - 2)
);
const _: () = assert!(
    ABI_CLONE_VM == process::CLONE_VM
        && ABI_CLONE_FS == process::CLONE_FS
        && ABI_CLONE_FILES == process::CLONE_FILES
        && ABI_CLONE_SIGHAND == process::CLONE_SIGHAND
        && ABI_CLONE_VFORK == process::CLONE_VFORK
        && ABI_CLONE_PARENT == process::CLONE_PARENT
        && ABI_CLONE_THREAD == process::CLONE_THREAD
        && ABI_CLONE_SETTLS == process::CLONE_SETTLS
        && ABI_CLONE_PARENT_SETTID == process::CLONE_PARENT_SETTID
        && ABI_CLONE_CHILD_CLEARTID == process::CLONE_CHILD_CLEARTID
        && ABI_CLONE_UNTRACED == process::CLONE_UNTRACED
        && ABI_CLONE_CHILD_SETTID == process::CLONE_CHILD_SETTID
        && ABI_CLONE_NEWNS == crate::nsproxy::CLONE_NEWNS
        && ABI_CLONE_SYSVSEM == crate::nsproxy::CLONE_SYSVSEM
        && ABI_CLONE_NEWCGROUP == crate::nsproxy::CLONE_NEWCGROUP
        && ABI_CLONE_NEWUTS == crate::nsproxy::CLONE_NEWUTS
        && ABI_CLONE_NEWIPC == crate::nsproxy::CLONE_NEWIPC
        && ABI_CLONE_NEWUSER == crate::nsproxy::CLONE_NEWUSER
        && ABI_CLONE_NEWPID == crate::nsproxy::CLONE_NEWPID
        && ABI_CLONE_NEWNET == crate::nsproxy::CLONE_NEWNET
        && ABI_CLONE_NEWTIME == crate::nsproxy::CLONE_NEWTIME
);
