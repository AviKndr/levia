// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `#[repr(C)]` mirrors of what userspace can see, and of what crosses the
//! C<->Rust boundary during Lane A.
//!
//! Every type here is layout-asserted against the C compiler's view of the
//! same struct by `rust_kernel/crates/layout_check`, which is compiled only
//! for the kernel target. This crate itself has no generated input, so it
//! also builds and tests on the host.
//!
//! Field names keep the C spelling so a grep finds both sides.
#![cfg_attr(not(test), no_std)]
#![allow(non_camel_case_types)]

use core::ffi::c_void;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

global size_of Stat == 128;
global size_of UserPtRegs == 272;
global size_of FrameRecord == 16;
global size_of FrameRecordMeta == 24;
global size_of PtRegs == 320;
global size_of SigsetT == 8;
global size_of Sigaction == 32;
global size_of KernelTimespec == 16;
global size_of StatFs == 120;

/// `struct stat`, asm-generic, as arm64 uses it. 128 bytes.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stat {
    pub st_dev: u64,
    pub st_ino: u64,
    pub st_mode: u32,
    pub st_nlink: u32,
    pub st_uid: u32,
    pub st_gid: u32,
    pub st_rdev: u64,
    pub __pad1: u64,
    pub st_size: i64,
    pub st_blksize: i32,
    pub __pad2: i32,
    pub st_blocks: i64,
    pub st_atime: i64,
    pub st_atime_nsec: u64,
    pub st_mtime: i64,
    pub st_mtime_nsec: u64,
    pub st_ctime: i64,
    pub st_ctime_nsec: u64,
    pub __unused4: u32,
    pub __unused5: u32,
}

/// `struct user_pt_regs`: the register file as ptrace and the signal frame
/// present it. This is ABI in perpetuity.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct UserPtRegs {
    pub regs: [u64; 31],
    pub sp: u64,
    pub pc: u64,
    pub pstate: u64,
}

/// `struct frame_record`: the two words at a frame pointer.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameRecord {
    pub fp: u64,
    pub lr: u64,
}

/// `struct frame_record_meta`.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FrameRecordMeta {
    pub record: FrameRecord,
    pub r#type: u64,
}

/// `struct pt_regs`: what exception entry saves on the kernel stack. The
/// user-visible prefix is `UserPtRegs`; the rest is kernel-internal and
/// crosses the boundary during Lane A only.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PtRegs {
    pub user_regs: UserPtRegs,
    pub orig_x0: u64,
    pub syscallno: i32,
    pub pmr: u32,
    pub sdei_ttbr1: u64,
    pub stackframe: FrameRecordMeta,
}

/// `sigset_t`: `_NSIG` = 64 signals in one 64-bit word on arm64.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SigsetT {
    pub sig: [u64; 1],
}

/// The kernel-side `struct sigaction`. arm64 defines `SA_RESTORER`, so the
/// restorer field is present.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sigaction {
    pub sa_handler: usize,
    pub sa_flags: u64,
    pub sa_restorer: usize,
    pub sa_mask: SigsetT,
}

/// `struct __kernel_timespec`: 64-bit seconds and nanoseconds.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KernelTimespec {
    pub tv_sec: i64,
    pub tv_nsec: i64,
}

/// `struct statfs`: asm-generic 64-bit ABI, 120 bytes on arm64.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct StatFs {
    pub f_type: i64,
    pub f_bsize: i64,
    pub f_blocks: i64,
    pub f_bfree: i64,
    pub f_bavail: i64,
    pub f_files: i64,
    pub f_ffree: i64,
    pub f_fsid: [i32; 2],
    pub f_namelen: i64,
    pub f_frsize: i64,
    pub f_flags: i64,
    pub f_spare: [i64; 4],
}

pub open spec fn spec_valid_sig(sig: u32) -> bool {
    1u32 <= sig && sig <= 64u32
}

pub open spec fn spec_sig_bit(sig: u32) -> u64 {
    1u64 << ((sig - 1u32) as u64)
}

pub open spec fn spec_sig_contains(word: u64, sig: u32) -> bool {
    spec_valid_sig(sig) && (word & spec_sig_bit(sig)) != 0
}

/// Bitmask for POSIX signal `sig` in `1..=64`; `None` for out-of-range signal numbers.
pub const fn sigset_bit(sig: u32) -> (res: Option<u64>)
    ensures
        res.is_some() == spec_valid_sig(sig),
        res.is_some() ==> res.unwrap() == spec_sig_bit(sig),
{
    if sig >= 1 && sig <= 64 {
        Some(1u64 << (sig - 1))
    } else {
        None
    }
}

impl SigsetT {
    pub const fn empty() -> (s: Self)
        ensures
            s.sig[0] == 0u64,
    {
        SigsetT { sig: [0] }
    }

    pub const fn contains(&self, sig: u32) -> (ok: bool)
        ensures
            ok == spec_sig_contains(self.sig[0], sig),
    {
        if let Some(bit) = sigset_bit(sig) {
            (self.sig[0] & bit) != 0
        } else {
            false
        }
    }

    pub fn add(&mut self, sig: u32) -> (ok: bool)
        ensures
            ok == spec_valid_sig(sig),
            !ok ==> final(self).sig[0] == old(self).sig[0],
            ok ==> final(self).sig[0] == (old(self).sig[0] | spec_sig_bit(sig)),
            ok ==> spec_sig_contains(final(self).sig[0], sig),
    {
        if let Some(bit) = sigset_bit(sig) {
            self.sig[0] |= bit;
            proof {
                let s0 = old(self).sig[0];
                let s1 = final(self).sig[0];
                assert(((s0 | bit) & bit) != 0) by (bit_vector)
                    requires
                        1u32 <= sig && sig <= 64u32,
                        bit == (1u64 << ((sig - 1u32) as u64));
                assert(s1 == (s0 | bit));
            }
            true
        } else {
            false
        }
    }

    pub fn del(&mut self, sig: u32) -> (ok: bool)
        ensures
            ok == spec_valid_sig(sig),
            !ok ==> final(self).sig[0] == old(self).sig[0],
            ok ==> final(self).sig[0] == (old(self).sig[0] & !spec_sig_bit(sig)),
            ok ==> !spec_sig_contains(final(self).sig[0], sig),
    {
        if let Some(bit) = sigset_bit(sig) {
            self.sig[0] &= !bit;
            proof {
                let s0 = old(self).sig[0];
                let s1 = final(self).sig[0];
                assert(((s0 & !bit) & bit) == 0) by (bit_vector)
                    requires
                        1u32 <= sig && sig <= 64u32,
                        bit == (1u64 << ((sig - 1u32) as u64));
                assert(s1 == (s0 & !bit));
            }
            true
        } else {
            false
        }
    }
}

/// A number both sides can compute from `sizeof` alone. Used by the boot-time
/// self-test to confirm the Rust archive was linked and runs, on top of the
/// compile-time layout assertions which are the real check.
pub const fn layout_checksum() -> u32 {
    #[cfg(verus_keep_ghost)]
    {
        (128 + 3 * 320 + 32 + 16 + 16 + 272) as u32
    }
    #[cfg(not(verus_keep_ghost))]
    {
        use core::mem::size_of;
        (size_of::<Stat>()
            + 3 * size_of::<PtRegs>()
            + size_of::<Sigaction>()
            + size_of::<Iovec>()
            + size_of::<KernelTimespec>()
            + size_of::<UserPtRegs>()) as u32
    }
}

} // verus!

/// `struct iovec`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Iovec {
    pub iov_base: *mut c_void,
    pub iov_len: usize,
}

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<Stat>() == 128);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<UserPtRegs>() == 272);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<FrameRecord>() == 16);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<FrameRecordMeta>() == 24);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<PtRegs>() == 320);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SigsetT>() == 8);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<Sigaction>() == 32);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<KernelTimespec>() == 16);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<StatFs>() == 120);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<Iovec>() == 16);

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
