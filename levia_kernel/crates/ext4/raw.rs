// SPDX-License-Identifier: Apache-2.0
//! On-disk constants, endian helpers, public types, traits, and verified slice utilities.

use alloc::string::String;
use alloc::vec::Vec;
use crate::jbd2;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    Io,
    Corrupt(&'static str),
    NoEntry,
    Exists,
    NotDir,
    IsDir,
    NotEmpty,
    NoSpace,
    NameTooLong,
    Unsupported(&'static str),
    Invalid,
    FileTooBig,
    NoMem,
}
pub type Result<T> = core::result::Result<T, Error>;

// ---- little-endian field access ------------------------------------------------

pub open spec fn spec_le16(b: Seq<u8>, o: int) -> u16 {
    (b[o] as u16) | ((b[o + 1] as u16) << 8u16)
}

pub open spec fn spec_le32(b: Seq<u8>, o: int) -> u32 {
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

pub open spec fn spec_le64(b: Seq<u8>, o: int) -> u64 {
    (spec_le32(b, o) as u64) | ((spec_le32(b, o + 4) as u64) << 32u64)
}

pub proof fn lemma_le16_roundtrip(b: Seq<u8>, o: int, v: u16)
    requires
        0 <= o && o + 2 <= b.len(),
        b[o] == (v & 0xffu16) as u8,
        b[o + 1] == ((v >> 8u16) & 0xffu16) as u8,
    ensures
        spec_le16(b, o) == v,
{
    let b0 = b[o];
    let b1 = b[o + 1];
    assert(((b0 as u16) | ((b1 as u16) << 8u16)) == v) by (bit_vector)
        requires
            b0 == (v & 0xffu16) as u8,
            b1 == ((v >> 8u16) & 0xffu16) as u8;
}

pub proof fn lemma_le32_roundtrip(b: Seq<u8>, o: int, v: u32)
    requires
        0 <= o && o + 4 <= b.len(),
        b[o] == (v & 0xffu32) as u8,
        b[o + 1] == ((v >> 8u32) & 0xffu32) as u8,
        b[o + 2] == ((v >> 16u32) & 0xffu32) as u8,
        b[o + 3] == ((v >> 24u32) & 0xffu32) as u8,
    ensures
        spec_le32(b, o) == v,
{
    let b0 = b[o];
    let b1 = b[o + 1];
    let b2 = b[o + 2];
    let b3 = b[o + 3];
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == v)
        by (bit_vector)
        requires
            b0 == (v & 0xffu32) as u8,
            b1 == ((v >> 8u32) & 0xffu32) as u8,
            b2 == ((v >> 16u32) & 0xffu32) as u8,
            b3 == ((v >> 24u32) & 0xffu32) as u8;
}

pub proof fn lemma_le64_roundtrip(b: Seq<u8>, o: int, v: u64)
    requires
        0 <= o && o + 8 <= b.len(),
        b[o] == (v & 0xffu64) as u8,
        b[o + 1] == ((v >> 8u64) & 0xffu64) as u8,
        b[o + 2] == ((v >> 16u64) & 0xffu64) as u8,
        b[o + 3] == ((v >> 24u64) & 0xffu64) as u8,
        b[o + 4] == ((v >> 32u64) & 0xffu64) as u8,
        b[o + 5] == ((v >> 40u64) & 0xffu64) as u8,
        b[o + 6] == ((v >> 48u64) & 0xffu64) as u8,
        b[o + 7] == ((v >> 56u64) & 0xffu64) as u8,
    ensures
        spec_le64(b, o) == v,
{
    let lo = (v & 0xffff_ffffu64) as u32;
    let hi = ((v >> 32u64) & 0xffff_ffffu64) as u32;
    assert(
        ((v & 0xffu64) as u8 == (lo & 0xffu32) as u8)
            && (((v >> 8u64) & 0xffu64) as u8 == ((lo >> 8u32) & 0xffu32) as u8)
            && (((v >> 16u64) & 0xffu64) as u8 == ((lo >> 16u32) & 0xffu32) as u8)
            && (((v >> 24u64) & 0xffu64) as u8 == ((lo >> 24u32) & 0xffu32) as u8)
            && (((v >> 32u64) & 0xffu64) as u8 == (hi & 0xffu32) as u8)
            && (((v >> 40u64) & 0xffu64) as u8 == ((hi >> 8u32) & 0xffu32) as u8)
            && (((v >> 48u64) & 0xffu64) as u8 == ((hi >> 16u32) & 0xffu32) as u8)
            && (((v >> 56u64) & 0xffu64) as u8 == ((hi >> 24u32) & 0xffu32) as u8)
    ) by (bit_vector)
        requires
            lo == (v & 0xffff_ffffu64) as u32,
            hi == ((v >> 32u64) & 0xffff_ffffu64) as u32;
    lemma_le32_roundtrip(b, o, lo);
    lemma_le32_roundtrip(b, o + 4, hi);
    assert(((lo as u64) | ((hi as u64) << 32u64)) == v) by (bit_vector)
        requires
            lo == (v & 0xffff_ffffu64) as u32,
            hi == ((v >> 32u64) & 0xffff_ffffu64) as u32;
}

pub proof fn lemma_le16_decode_bytes(b: Seq<u8>, o: int)
    requires
        0 <= o && o + 2 <= b.len(),
    ensures
        ((spec_le16(b, o) & 0xffu16) as u8) == b[o],
        (((spec_le16(b, o) >> 8u16) & 0xffu16) as u8) == b[o + 1],
{
    let b0 = b[o];
    let b1 = b[o + 1];
    let v = spec_le16(b, o);
    assert(((v & 0xffu16) as u8) == b0 && (((v >> 8u16) & 0xffu16) as u8) == b1) by (bit_vector)
        requires v == ((b0 as u16) | ((b1 as u16) << 8u16));
}

pub proof fn lemma_le32_decode_bytes(b: Seq<u8>, o: int)
    requires
        0 <= o && o + 4 <= b.len(),
    ensures
        ((spec_le32(b, o) & 0xffu32) as u8) == b[o],
        (((spec_le32(b, o) >> 8u32) & 0xffu32) as u8) == b[o + 1],
        (((spec_le32(b, o) >> 16u32) & 0xffu32) as u8) == b[o + 2],
        (((spec_le32(b, o) >> 24u32) & 0xffu32) as u8) == b[o + 3],
{
    let b0 = b[o];
    let b1 = b[o + 1];
    let b2 = b[o + 2];
    let b3 = b[o + 3];
    let v = spec_le32(b, o);
    assert(
        ((v & 0xffu32) as u8) == b0
            && (((v >> 8u32) & 0xffu32) as u8) == b1
            && (((v >> 16u32) & 0xffu32) as u8) == b2
            && (((v >> 24u32) & 0xffu32) as u8) == b3
    ) by (bit_vector)
        requires v == ((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32));
}

pub fn le16(b: &[u8], o: usize) -> (v: u16)
    requires
        o + 2 <= b@.len(),
    ensures
        v == spec_le16(b@, o as int),
{
    (b[o] as u16) | ((b[o + 1] as u16) << 8u16)
}

pub fn le32(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4 <= b@.len(),
    ensures
        v == spec_le32(b@, o as int),
{
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

pub fn le64(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8 <= b@.len(),
    ensures
        v == spec_le64(b@, o as int),
{
    let _len = b.len();
    let lo = le32(b, o) as u64;
    let hi = le32(b, o + 4) as u64;
    lo | (hi << 32u64)
}

pub fn checked_le16(b: &[u8], o: usize) -> (res: Option<u16>)
    ensures
        res.is_some() <==> (o + 2 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_le16(b@, o as int),
{
    if o > b.len() || b.len() - o < 2 {
        None
    } else {
        Some(le16(b, o))
    }
}

pub fn checked_le32(b: &[u8], o: usize) -> (res: Option<u32>)
    ensures
        res.is_some() <==> (o + 4 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_le32(b@, o as int),
{
    if o > b.len() || b.len() - o < 4 {
        None
    } else {
        Some(le32(b, o))
    }
}

pub fn checked_le64(b: &[u8], o: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (o + 8 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_le64(b@, o as int),
{
    if o > b.len() || b.len() - o < 8 {
        None
    } else {
        Some(le64(b, o))
    }
}

pub fn put_le16(b: &mut [u8], o: usize, v: u16)
    requires
        o + 2 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 2) ==> #[trigger] final(b)@[i] == old(b)@[i],
        final(b)@[o as int] == (v & 0xffu16) as u8,
        final(b)@[o as int + 1] == ((v >> 8u16) & 0xffu16) as u8,
        spec_le16(final(b)@, o as int) == v,
{
    proof {
        assert((v & 0xffu16) <= 0xffu16 && ((v >> 8u16) & 0xffu16) <= 0xffu16) by (bit_vector);
    }
    b[o] = (v & 0xffu16) as u8;
    b[o + 1] = ((v >> 8u16) & 0xffu16) as u8;
    proof {
        lemma_le16_roundtrip(b@, o as int, v);
    }
}

pub fn put_le32(b: &mut [u8], o: usize, v: u32)
    requires
        o + 4 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 4) ==> #[trigger] final(b)@[i] == old(b)@[i],
        final(b)@[o as int] == (v & 0xffu32) as u8,
        final(b)@[o as int + 1] == ((v >> 8u32) & 0xffu32) as u8,
        final(b)@[o as int + 2] == ((v >> 16u32) & 0xffu32) as u8,
        final(b)@[o as int + 3] == ((v >> 24u32) & 0xffu32) as u8,
        spec_le32(final(b)@, o as int) == v,
{
    proof {
        assert(
            (v & 0xffu32) <= 0xffu32
                && ((v >> 8u32) & 0xffu32) <= 0xffu32
                && ((v >> 16u32) & 0xffu32) <= 0xffu32
                && ((v >> 24u32) & 0xffu32) <= 0xffu32
        ) by (bit_vector);
    }
    b[o] = (v & 0xffu32) as u8;
    b[o + 1] = ((v >> 8u32) & 0xffu32) as u8;
    b[o + 2] = ((v >> 16u32) & 0xffu32) as u8;
    b[o + 3] = ((v >> 24u32) & 0xffu32) as u8;
    proof {
        lemma_le32_roundtrip(b@, o as int, v);
    }
}

pub fn put_le64(b: &mut [u8], o: usize, v: u64)
    requires
        o + 8 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 8) ==> #[trigger] final(b)@[i] == old(b)@[i],
        spec_le64(final(b)@, o as int) == v,
{
    proof {
        assert(
            (v & 0xffu64) <= 0xffu64
                && ((v >> 8u64) & 0xffu64) <= 0xffu64
                && ((v >> 16u64) & 0xffu64) <= 0xffu64
                && ((v >> 24u64) & 0xffu64) <= 0xffu64
                && ((v >> 32u64) & 0xffu64) <= 0xffu64
                && ((v >> 40u64) & 0xffu64) <= 0xffu64
                && ((v >> 48u64) & 0xffu64) <= 0xffu64
                && ((v >> 56u64) & 0xffu64) <= 0xffu64
        ) by (bit_vector);
    }
    b[o] = (v & 0xffu64) as u8;
    b[o + 1] = ((v >> 8u64) & 0xffu64) as u8;
    b[o + 2] = ((v >> 16u64) & 0xffu64) as u8;
    b[o + 3] = ((v >> 24u64) & 0xffu64) as u8;
    b[o + 4] = ((v >> 32u64) & 0xffu64) as u8;
    b[o + 5] = ((v >> 40u64) & 0xffu64) as u8;
    b[o + 6] = ((v >> 48u64) & 0xffu64) as u8;
    b[o + 7] = ((v >> 56u64) & 0xffu64) as u8;
    proof {
        lemma_le64_roundtrip(b@, o as int, v);
    }
}

pub(crate) fn set16(b: &mut [u8], o: usize, v: u16)
    requires
        o + 2 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 2) ==> #[trigger] final(b)@[i] == old(b)@[i],
        spec_le16(final(b)@, o as int) == v,
{
    put_le16(b, o, v);
}

pub(crate) fn set32(b: &mut [u8], o: usize, v: u32)
    requires
        o + 4 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 4) ==> #[trigger] final(b)@[i] == old(b)@[i],
        spec_le32(final(b)@, o as int) == v,
{
    put_le32(b, o, v);
}

// superblock offsets
pub(crate) const SB_INODES_COUNT: usize = 0x00;
pub(crate) const SB_BLOCKS_LO: usize = 0x04;
pub(crate) const SB_FREE_BLOCKS_LO: usize = 0x0c;
pub(crate) const SB_FREE_INODES: usize = 0x10;
pub(crate) const SB_FIRST_DATA_BLOCK: usize = 0x14;
pub(crate) const SB_LOG_BLOCK_SIZE: usize = 0x18;
pub(crate) const SB_BLOCKS_PER_GROUP: usize = 0x20;
pub(crate) const SB_INODES_PER_GROUP: usize = 0x28;
pub(crate) const SB_WTIME: usize = 0x30;
pub const SB_MAGIC: usize = 0x38;
pub(crate) const SB_STATE: usize = 0x3a;
pub(crate) const SB_ERRORS: usize = 0x3c;
pub(crate) const SB_REV_LEVEL: usize = 0x4c;
pub(crate) const SB_FIRST_INO: usize = 0x54;
pub(crate) const SB_INODE_SIZE: usize = 0x58;
pub(crate) const SB_FEATURE_COMPAT: usize = 0x5c;
pub(crate) const SB_FEATURE_INCOMPAT: usize = 0x60;
pub(crate) const SB_FEATURE_RO_COMPAT: usize = 0x64;
pub(crate) const SB_UUID: usize = 0x68;
pub(crate) const SB_DESC_SIZE: usize = 0xfe;
pub(crate) const SB_RESERVED_GDT_BLOCKS: usize = 0xce;
pub(crate) const SB_HASH_SEED: usize = 0xec;
pub(crate) const SB_DEF_HASH_VERSION: usize = 0xfc;
pub(crate) const SB_FIRST_META_BG: usize = 0x104;
pub(crate) const SB_BLOCKS_HI: usize = 0x150;
pub(crate) const SB_FREE_BLOCKS_HI: usize = 0x158;
pub(crate) const SB_FLAGS: usize = 0x160;
pub(crate) const SB_BACKUP_BGS: usize = 0x24c;
pub(crate) const SB_CHECKSUM_SEED: usize = 0x270;
pub(crate) const SB_LAST_ORPHAN: usize = 0xe8;
pub(crate) const SB_ORPHAN_FILE_INUM: usize = 0x280;
pub const SB_CHECKSUM: usize = 0x3fc;

pub const EXT4_VALID_FS: u16 = 0x1;
pub const EXT4_ERROR_FS: u16 = 0x2;
pub const EXT4_ERRORS_CONTINUE: u16 = 1;
pub const EXT4_ERRORS_RO: u16 = 2;
pub const EXT4_ERRORS_PANIC: u16 = 3;
pub const EXT4_LINK_MAX: u16 = 65000;

pub const FALLOC_FL_KEEP_SIZE: u32 = 0x01;
pub const FALLOC_FL_PUNCH_HOLE: u32 = 0x02;
pub const FALLOC_FL_ZERO_RANGE: u32 = 0x10;

pub const FS_SECRM_FL: u32 = 0x0000_0001;
pub const FS_UNRM_FL: u32 = 0x0000_0002;
pub const FS_SYNC_FL: u32 = 0x0000_0008;
pub const FS_IMMUTABLE_FL: u32 = 0x0000_0010;
pub const FS_APPEND_FL: u32 = 0x0000_0020;
pub const FS_NODUMP_FL: u32 = 0x0000_0040;
pub const FS_NOATIME_FL: u32 = 0x0000_0080;
pub const FS_DIRSYNC_FL: u32 = 0x0001_0000;
pub const FS_TOPDIR_FL: u32 = 0x0002_0000;
pub const FS_PROJINHERIT_FL: u32 = 0x2000_0000;

pub const COMPAT_HAS_JOURNAL: u32 = 0x4;
pub const COMPAT_EXT_ATTR: u32 = 0x8;
pub const COMPAT_DIR_INDEX: u32 = 0x20;
pub(crate) const COMPAT_SPARSE_SUPER2: u32 = 0x200;
pub(crate) const COMPAT_ORPHAN_FILE: u32 = 0x1000;
pub(crate) const EXT4_ORPHAN_BLOCK_MAGIC: u32 = 0x0b10ca04;
pub const INCOMPAT_FILETYPE: u32 = 0x2;
pub const INCOMPAT_RECOVER: u32 = 0x4;
pub const INCOMPAT_META_BG: u32 = 0x10;
pub const INCOMPAT_EXTENTS: u32 = 0x40;
pub const INCOMPAT_64BIT: u32 = 0x80;
pub const INCOMPAT_FLEX_BG: u32 = 0x200;
pub const INCOMPAT_CSUM_SEED: u32 = 0x2000;
pub const INCOMPAT_LARGEDIR: u32 = 0x4000;
pub const INCOMPAT_CASEFOLD: u32 = 0x20000;
// Audited against Linux 7.2.3 fs/ext4/ext4.h EXT4_FEATURE_INCOMPAT_SUPP:
// refuses COMPRESSION(0x1), JOURNAL_DEV(0x8), MMP(0x100), EA_INODE(0x400),
// DIRDATA(0x1000), INLINE_DATA(0x8000), ENCRYPT(0x10000); accepts CASEFOLD(0x20000).
pub const SUPPORTED_INCOMPAT: u32 = INCOMPAT_FILETYPE
    | INCOMPAT_RECOVER
    | INCOMPAT_META_BG
    | INCOMPAT_EXTENTS
    | INCOMPAT_64BIT
    | INCOMPAT_FLEX_BG
    | INCOMPAT_CSUM_SEED
    | INCOMPAT_LARGEDIR
    | INCOMPAT_CASEFOLD;
pub const RO_COMPAT_SPARSE_SUPER: u32 = 0x1;
pub const RO_COMPAT_LARGE_FILE: u32 = 0x2;
pub const RO_COMPAT_HUGE_FILE: u32 = 0x8;
pub const RO_COMPAT_DIR_NLINK: u32 = 0x20;
pub const RO_COMPAT_EXTRA_ISIZE: u32 = 0x40;
pub const RO_COMPAT_QUOTA: u32 = 0x100;
pub const RO_COMPAT_BIGALLOC: u32 = 0x200;
pub const RO_COMPAT_METADATA_CSUM: u32 = 0x400;
pub const RO_COMPAT_READONLY: u32 = 0x1000;
pub const RO_COMPAT_PROJECT: u32 = 0x2000;
pub const RO_COMPAT_VERITY: u32 = 0x8000;
pub const RO_COMPAT_ORPHAN_PRESENT: u32 = 0x10000;
// Unsupported ro_compat flags (QUOTA, BIGALLOC, READONLY, PROJECT) force read-only mount.
pub const SUPPORTED_RO_COMPAT: u32 = RO_COMPAT_SPARSE_SUPER
    | RO_COMPAT_LARGE_FILE
    | RO_COMPAT_HUGE_FILE
    | RO_COMPAT_DIR_NLINK
    | RO_COMPAT_EXTRA_ISIZE
    | RO_COMPAT_METADATA_CSUM
    | RO_COMPAT_VERITY
    | RO_COMPAT_ORPHAN_PRESENT;

// group descriptor offsets
pub(crate) const GD_BLOCK_BITMAP_LO: usize = 0x00;
pub(crate) const GD_INODE_BITMAP_LO: usize = 0x04;
pub(crate) const GD_INODE_TABLE_LO: usize = 0x08;
pub(crate) const GD_FREE_BLOCKS_LO: usize = 0x0c;
pub(crate) const GD_FREE_INODES_LO: usize = 0x0e;
pub(crate) const GD_USED_DIRS_LO: usize = 0x10;
pub(crate) const GD_FLAGS: usize = 0x12;
pub(crate) const GD_BLOCK_BITMAP_CSUM_LO: usize = 0x18;
pub(crate) const GD_INODE_BITMAP_CSUM_LO: usize = 0x1a;
pub(crate) const GD_ITABLE_UNUSED_LO: usize = 0x1c;
pub(crate) const GD_CHECKSUM: usize = 0x1e;
pub(crate) const GD_BLOCK_BITMAP_HI: usize = 0x20;
pub(crate) const GD_INODE_BITMAP_HI: usize = 0x24;
pub(crate) const GD_INODE_TABLE_HI: usize = 0x28;
pub(crate) const GD_FREE_BLOCKS_HI: usize = 0x2c;
pub(crate) const GD_FREE_INODES_HI: usize = 0x2e;
pub(crate) const GD_USED_DIRS_HI: usize = 0x30;
pub(crate) const GD_ITABLE_UNUSED_HI: usize = 0x32;
pub(crate) const GD_BLOCK_BITMAP_CSUM_HI: usize = 0x38;
pub(crate) const GD_INODE_BITMAP_CSUM_HI: usize = 0x3a;
pub(crate) const BG_INODE_UNINIT: u16 = 0x1;
pub(crate) const BG_BLOCK_UNINIT: u16 = 0x2;
pub(crate) const BG_INODE_ZEROED: u16 = 0x4;

// inode offsets
pub(crate) const I_MODE: usize = 0x00;
pub(crate) const I_UID: usize = 0x02;
pub(crate) const I_SIZE_LO: usize = 0x04;
pub(crate) const I_ATIME: usize = 0x08;
pub(crate) const I_CTIME: usize = 0x0c;
pub(crate) const I_MTIME: usize = 0x10;
pub(crate) const I_DTIME: usize = 0x14;
pub(crate) const I_GID: usize = 0x18;
pub(crate) const I_LINKS: usize = 0x1a;
pub(crate) const I_BLOCKS_LO: usize = 0x1c;
pub(crate) const I_FLAGS: usize = 0x20;
pub(crate) const I_BLOCK: usize = 0x28;
pub(crate) const I_GENERATION: usize = 0x64;
pub(crate) const I_FILE_ACL_LO: usize = 0x68;
pub(crate) const I_SIZE_HI: usize = 0x6c;
pub(crate) const I_BLOCKS_HI: usize = 0x74;
pub(crate) const I_FILE_ACL_HI: usize = 0x76;
pub(crate) const I_UID_HI: usize = 0x78;
pub(crate) const I_GID_HI: usize = 0x7a;
pub(crate) const I_CHECKSUM_LO: usize = 0x7c;
pub(crate) const I_EXTRA_ISIZE: usize = 0x80;
pub(crate) const I_CHECKSUM_HI: usize = 0x82;
pub(crate) const I_CTIME_EXTRA: usize = 0x84;
pub(crate) const I_MTIME_EXTRA: usize = 0x88;
pub(crate) const I_ATIME_EXTRA: usize = 0x8c;
pub(crate) const I_CRTIME: usize = 0x90;
pub(crate) const I_CRTIME_EXTRA: usize = 0x94;
pub(crate) const GOOD_OLD_INODE_SIZE: usize = 128;

pub(crate) const IFLAG_HUGE_FILE: u32 = 0x40000;
pub(crate) const IFLAG_EXTENTS: u32 = 0x80000;
pub(crate) const IFLAG_INDEX: u32 = 0x1000;
pub(crate) const IFLAG_CASEFOLD: u32 = 0x4000_0000;

pub const S_IFMT: u16 = 0o170000;
pub const S_IFREG: u16 = 0o100000;
pub const S_IFDIR: u16 = 0o040000;
pub const S_IFLNK: u16 = 0o120000;
pub const S_IFCHR: u16 = 0o020000;
pub const S_IFBLK: u16 = 0o060000;
pub const S_IFIFO: u16 = 0o010000;
pub const S_IFSOCK: u16 = 0o140000;

pub const ROOT_INO: u32 = 2;
pub const EXT4_EH_MAGIC: u16 = 0xf30a;
pub(crate) const EXT_MAGIC: u16 = EXT4_EH_MAGIC;
pub const EXT4_MAX_EXTENT_DEPTH: u16 = 5;

pub(crate) const CACHE_BLOCKS: usize = 8192;
pub(crate) const CACHE_BLOCKS_MIN: usize = 256;
pub(crate) const DIRTY_DATA_MAX: usize = 32768;
pub(crate) const INODE_CACHE_MAX: usize = 32768;

/// `ext4_dir_entry_2.file_type`.
pub fn ftype_of_mode(mode: u16) -> (ft: u8)
    ensures
        ft <= 7,
        (mode & S_IFMT) == S_IFREG ==> ft == 1,
        (mode & S_IFMT) == S_IFDIR ==> ft == 2,
        (mode & S_IFMT) == S_IFCHR ==> ft == 3,
        (mode & S_IFMT) == S_IFBLK ==> ft == 4,
        (mode & S_IFMT) == S_IFIFO ==> ft == 5,
        (mode & S_IFMT) == S_IFSOCK ==> ft == 6,
        (mode & S_IFMT) == S_IFLNK ==> ft == 7,
{
    match mode & S_IFMT {
        S_IFREG => 1,
        S_IFDIR => 2,
        S_IFCHR => 3,
        S_IFBLK => 4,
        S_IFIFO => 5,
        S_IFSOCK => 6,
        S_IFLNK => 7,
        _ => 0,
    }
}

/// What `stat` reports about an inode.
#[derive(Debug, Clone, Copy)]
pub struct Stat {
    pub ino: u32,
    pub mode: u16,
    pub uid: u32,
    pub gid: u32,
    pub rdev: u32,
    pub size: u64,
    pub links: u16,
    pub blocks512: u64,
    pub atime: u32,
    pub mtime: u32,
    pub ctime: u32,
}

/// Extended inode metadata including nanosecond/64-bit timestamps, birthtime, and `i_flags`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StatExt {
    pub ino: u32,
    pub mode: u16,
    pub uid: u32,
    pub gid: u32,
    pub rdev: u32,
    pub size: u64,
    pub links: u16,
    pub blocks512: u64,
    pub atime_sec: i64,
    pub atime_nsec: u32,
    pub mtime_sec: i64,
    pub mtime_nsec: u32,
    pub ctime_sec: i64,
    pub ctime_nsec: u32,
    pub btime_sec: i64,
    pub btime_nsec: u32,
    pub flags: u32,
    pub generation: u32,
    pub has_xattrs: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum JournalDataMode {
    Ordered,
    Journal,
    Writeback,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ErrorsBehavior {
    Continue,
    RemountRo,
    Panic,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Ext4MountOpts {
    pub data_mode: JournalDataMode,
    pub errors: Option<ErrorsBehavior>,
    pub journal_checksum: bool,
    pub journal_async_commit: bool,
    pub barrier: bool,
    pub commit_secs: u32,
    pub read_only: bool,
    pub discard: bool,
    pub defer_commit: bool,
    /// Linux 7.4 `buffered_iomap` buffered I/O path (incompatible with `data=journal`).
    pub buffered_iomap: bool,
}

pub fn default_mount_opts() -> (opts: Ext4MountOpts) {
    Ext4MountOpts {
        data_mode: JournalDataMode::Ordered,
        errors: None,
        journal_checksum: true,
        journal_async_commit: false,
        barrier: true,
        commit_secs: 5,
        read_only: false,
        discard: true,
        defer_commit: false,
        buffered_iomap: false,
    }
}

pub fn errors_from_sb(sb: &[u8]) -> (b: ErrorsBehavior)
    requires
        sb@.len() >= 1024,
{
    let v = le16(sb, SB_ERRORS);
    if v == EXT4_ERRORS_CONTINUE {
        ErrorsBehavior::Continue
    } else if v == EXT4_ERRORS_PANIC {
        ErrorsBehavior::Panic
    } else {
        ErrorsBehavior::RemountRo
    }
}


pub fn block_chunk_bounds(off: u64, done: usize, total: usize, bs: usize) -> (res: Option<(u32, usize, usize)>)
    requires
        done < total,
        1024 <= bs && bs <= 65536,
    ensures
        res.is_some() ==> ({
            let (_lblk, in_blk, take) = res.unwrap();
            in_blk < bs && take > 0 && in_blk + take <= bs && done + take <= total
        }),
{
    let pos = match off.checked_add(done as u64) {
        Some(p) => p,
        None => return None,
    };
    let lblk64 = pos / (bs as u64);
    if lblk64 > (u32::MAX as u64) {
        return None;
    }
    let in_blk = (pos % (bs as u64)) as usize;
    let rem_blk = bs - in_blk;
    let rem_buf = total - done;
    let take = if rem_blk < rem_buf { rem_blk } else { rem_buf };
    Some((lblk64 as u32, in_blk, take))
}

pub fn ext4_max_bytes(bs: usize) -> (max: u64)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        max == (u32::MAX as u64) * (bs as u64),
{
    proof {
        assert(((u32::MAX as int) * (bs as int)) <= (u64::MAX as int)) by (nonlinear_arith)
            requires 1024 <= bs && bs <= 65536;
    }
    (u32::MAX as u64) * (bs as u64)
}


/// Byte-addressed storage. Offsets and lengths are multiples of 512.
pub trait Disk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> (res: Result<()>)
        ensures
            final(buf)@.len() == old(buf)@.len();
    fn write_at(&self, off: u64, buf: &[u8]) -> Result<()>;
    fn flush(&self) -> Result<()>;
    fn discard(&self, _off: u64, _len: u64) -> Result<()> { Ok(()) }
    fn size_bytes(&self) -> u64 { u64::MAX }
}

pub fn try_vec_with_capacity<T>(cap: usize) -> (res: Result<Vec<T>>)
    ensures
        res matches Ok(v) ==> v@.len() == 0usize,
{
    let mut v: Vec<T> = Vec::new();
    if cap > 0 && v.try_reserve_exact(cap).is_err() {
        return Err(Error::NoMem);
    }
    Ok(v)
}

pub fn try_vec_zeroed(n: usize) -> (res: Result<Vec<u8>>)
    ensures
        res matches Ok(v) ==> (v@.len() == n && forall|i: int| 0 <= i < n ==> v@[i] == 0u8),
{
    let mut v: Vec<u8> = Vec::new();
    if n > 0 && v.try_reserve_exact(n).is_err() {
        return Err(Error::NoMem);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            v@.len() == i,
            forall|k: int| 0 <= k < i ==> v@[k] == 0u8,
        decreases n - i,
    {
        v.push(0u8);
        i += 1;
    }
    Ok(v)
}

pub fn try_slice_to_vec(b: &[u8]) -> (res: Result<Vec<u8>>)
    ensures
        res matches Ok(v) ==> v@ =~= b@,
{
    let n = b.len();
    let mut v: Vec<u8> = Vec::new();
    if n > 0 && v.try_reserve_exact(n).is_err() {
        return Err(Error::NoMem);
    }
    let mut i: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
            v@.len() == i,
            forall|k: int| 0 <= k < i ==> v@[k] == b@[k],
        decreases n - i,
    {
        v.push(b[i]);
        i += 1;
    }
    Ok(v)
}

/// Environment hooks for wall-clock timestamps, `errors=panic`, and lossy UTF-8 decoding.
pub trait Ext4Env: Send + Sync {
    fn now_ns(&self) -> (i64, u32);
    fn on_fs_panic(&self);
    fn decode_utf8_lossy(&self, bytes: &[u8]) -> String;
}

#[derive(Debug, Clone)]
pub struct DirEntry {
    pub ino: u32,
    pub ftype: u8,
    pub name: String,
}

impl core::default::Default for Ext4MountOpts {
    fn default() -> Self {
        default_mount_opts()
    }
}

pub(crate) fn slice_eq_bytes(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

#[inline]
pub(crate) fn copy_bytes(dst: &mut [u8], src: &[u8])
    requires
        old(dst)@.len() == src@.len(),
    ensures
        final(dst)@ == src@,
{
    dst.copy_from_slice(src);
}

#[inline]
pub(crate) fn copy_bytes_at(dst: &mut [u8], dst_off: usize, src: &[u8])
    requires
        dst_off + src@.len() <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| 0 <= k < src@.len() ==> #[trigger] final(dst)@[dst_off + k] == src@[k],
{
    let _dlen = dst.len();
    let end = dst_off + src.len();
    dst[dst_off..end].copy_from_slice(src);
}

#[inline]
pub(crate) fn fill_bytes_at(dst: &mut [u8], dst_off: usize, len: usize, val: u8)
    requires
        dst_off + len <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
        forall|k: int| 0 <= k < len ==> #[trigger] final(dst)@[dst_off + k] == val,
{
    let _dlen = dst.len();
    if len >= 16 {
        let pat = [val; 64];
        let mut i: usize = 0;
        while len - i >= 64
            invariant
                0 <= i <= len,
                dst_off + len <= dst@.len(),
                dst@.len() == old(dst)@.len(),
                dst@.len() == _dlen,
                forall|j: int| 0 <= j < 64 ==> pat[j] == val,
                forall|k: int| 0 <= k < i ==> #[trigger] dst@[dst_off + k] == val,
            decreases len - i,
        {
            let p = dst_off + i;
            let pe = p + 64;
            dst[p..pe].copy_from_slice(&pat);
            i += 64;
        }
        while i < len
            invariant
                0 <= i <= len,
                dst_off + len <= dst@.len(),
                dst@.len() == old(dst)@.len(),
                dst@.len() == _dlen,
                forall|k: int| 0 <= k < i ==> #[trigger] dst@[dst_off + k] == val,
            decreases len - i,
        {
            dst[dst_off + i] = val;
            i += 1;
        }
    } else {
        let mut i: usize = 0;
        while i < len
            invariant
                0 <= i <= len,
                dst_off + len <= dst@.len(),
                dst@.len() == old(dst)@.len(),
                dst@.len() == _dlen,
                forall|k: int| 0 <= k < i ==> #[trigger] dst@[dst_off + k] == val,
            decreases len - i,
        {
            dst[dst_off + i] = val;
            i += 1;
        }
    }
}

#[inline]
pub(crate) fn slice_to_vec(src: &[u8]) -> (v: Vec<u8>)
    ensures
        v@ == src@,
{
    let mut v = Vec::with_capacity(src.len());
    v.extend_from_slice(src);
    proof {
        assert(v@ == Seq::<u8>::empty() + src@);
        assert(v@ =~= src@);
    }
    v
}

pub(crate) fn copy_within_bytes(buf: &mut [u8], dst_start: usize, src_start: usize, len: usize)
    requires
        dst_start + len <= old(buf)@.len(),
        src_start + len <= old(buf)@.len(),
        dst_start <= src_start,
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let _blen = buf.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            dst_start <= src_start,
            dst_start + len <= buf@.len(),
            src_start + len <= buf@.len(),
            buf@.len() == old(buf)@.len(),
            buf@.len() == _blen,
            buf@.len() <= usize::MAX,
        decreases len - i,
    {
        let byte = buf[src_start + i];
        buf[dst_start + i] = byte;
        i += 1;
    }
}

pub(crate) fn vmap_retain_not_in(
    m: &mut jbd2::VMap<u64, Vec<u8>>,
    akeys: &[u64],
    bkeys: &[u64],
)
    requires
        old(m).wf(),
    ensures
        final(m).wf(),
        forall|k: u64| #[trigger] final(m)@.contains_key(k) ==>
            old(m)@.contains_key(k) && final(m)@[k]@ == old(m)@[k]@,
{
    if m.is_empty() {
        return;
    }
    let mut i: usize = 0;
    while i < akeys.len()
        invariant
            0 <= i <= akeys@.len(),
            m.wf(),
            forall|k: u64| #[trigger] m@.contains_key(k) ==>
                old(m)@.contains_key(k) && m@[k]@ == old(m)@[k]@,
        decreases akeys@.len() - i,
    {
        let k = akeys[i];
        m.remove(&k);
        i += 1;
    }
    let mut j: usize = 0;
    while j < bkeys.len()
        invariant
            0 <= j <= bkeys@.len(),
            m.wf(),
            forall|k: u64| #[trigger] m@.contains_key(k) ==>
                old(m)@.contains_key(k) && m@[k]@ == old(m)@[k]@,
        decreases bkeys@.len() - j,
    {
        let k = bkeys[j];
        m.remove(&k);
        j += 1;
    }
}

pub(crate) open spec fn spec_pair_in(x: (u64, usize), s: Seq<(u64, usize)>) -> bool {
    exists|j: int| 0 <= j < s.len() && s[j] == x
}

pub(crate) fn sort_pairs_by_u64(v: &mut Vec<(u64, usize)>)
    ensures
        final(v)@.len() == old(v)@.len(),
        forall|i: int| 0 <= i < final(v)@.len() ==> spec_pair_in(#[trigger] final(v)@[i], old(v)@),
{
    proof {
        assert forall|i: int| 0 <= i < v@.len() implies spec_pair_in(#[trigger] v@[i], old(v)@) by {
            assert(0 <= i < old(v)@.len() && old(v)@[i] == v@[i]);
        };
    }
    if v.len() <= 1 {
        return;
    }
    let mut i: usize = 1;
    while i < v.len()
        invariant
            1 <= i <= v@.len(),
            v@.len() == old(v)@.len(),
            forall|p: int| 0 <= p < v@.len() ==> spec_pair_in(#[trigger] v@[p], old(v)@),
        decreases v@.len() - i,
    {
        let key = v[i];
        let mut j: usize = i;
        while j > 0 && v[j - 1].0 > key.0
            invariant
                0 <= j <= i < v@.len(),
                v@.len() == old(v)@.len(),
                forall|p: int| 0 <= p < v@.len() && p != j as int ==> spec_pair_in(#[trigger] v@[p], old(v)@),
                spec_pair_in(key, old(v)@),
            decreases j,
        {
            v[j] = v[j - 1];
            j -= 1;
        }
        v[j] = key;
        i += 1;
    }
}

pub(crate) fn vec_append_pair_u64(dst: &mut Vec<(u64, u64)>, src: &[(u64, u64)]) {
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src@.len(),
        decreases src@.len() - i,
    {
        dst.push(src[i]);
        i += 1;
    }
}

pub(crate) fn decode_ascii_lossy(bytes: &[u8]) -> String {
    let mut s = String::new();
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes@.len(),
        decreases bytes@.len() - i,
    {
        let b = bytes[i];
        if b < 128u8 {
            s.push(b as char);
        } else {
            s.push('\u{FFFD}');
        }
        i += 1;
    }
    s
}


} // verus!
