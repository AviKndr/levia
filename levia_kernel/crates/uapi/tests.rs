// SPDX-License-Identifier: Apache-2.0 OR MIT
use super::*;
use core::mem::{offset_of, size_of};

// These are the sizes the arm64 ABI has had since the port; the oracle
// in layout_check asserts them against the live headers, this asserts
// the crate never regresses them on the host either.
#[test]
fn stat_is_128_bytes_with_time_fields_where_glibc_expects() {
    assert_eq!(size_of::<Stat>(), 128);
    assert_eq!(offset_of!(Stat, st_size), 48);
    assert_eq!(offset_of!(Stat, st_atime), 72);
}

#[test]
fn user_pt_regs_is_34_words() {
    assert_eq!(size_of::<UserPtRegs>(), 34 * 8);
    assert_eq!(offset_of!(UserPtRegs, pc), 32 * 8);
}

#[test]
fn pt_regs_is_16_byte_aligned_as_entry_asm_requires() {
    assert_eq!(size_of::<PtRegs>() % 16, 0);
}

#[test]
fn checksum_is_stable() {
    assert_eq!(layout_checksum(), layout_checksum());
    assert!(layout_checksum() > 0);
}

#[test]
fn statfs_is_120_bytes_with_arm64_field_offsets() {
    assert_eq!(size_of::<StatFs>(), 120);
    assert_eq!(offset_of!(StatFs, f_fsid), 56);
    assert_eq!(offset_of!(StatFs, f_namelen), 64);
    assert_eq!(offset_of!(StatFs, f_flags), 80);
    assert_eq!(offset_of!(StatFs, f_spare), 88);
}
