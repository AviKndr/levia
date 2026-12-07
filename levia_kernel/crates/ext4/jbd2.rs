// SPDX-License-Identifier: Apache-2.0
//! Journal recovery and write journaling: fs/jbd2's write-ahead log --
//! descriptor/data/revoke/commit block encoding, circular ring accounting,
//! and recovery's three passes (SCAN, REVOKE, REPLAY).
//!
//! The log is big-endian. Commit blocks, descriptor/revoke tails, journal
//! superblock, and data-block tags use CRC32C when the journal has checksums
//! (v2 or v3): a torn transaction ends the log, as jbd2 treats it.

use crate::*;
use alloc::collections::VecDeque;
use alloc::sync::Arc;
#[cfg(verus_keep_ghost)]
use crate::crc32c::{lemma_crc32c_append, spec_crc32c, spec_zeros};
use crate::crc32c::{crc32c, crc32c_u32_be, crc32c_zeros};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::iset::ISet;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub(crate) const JBD2_MAGIC: u32 = 0xc03b_3998;
pub(crate) const DESCRIPTOR: u32 = 1;
pub(crate) const COMMIT: u32 = 2;
pub(crate) const SB_V1: u32 = 3;
pub(crate) const SB_V2: u32 = 4;
pub(crate) const REVOKE: u32 = 5;

pub(crate) const FEAT_REVOKE: u32 = 0x1;
pub(crate) const FEAT_64BIT: u32 = 0x2;
pub(crate) const FEAT_ASYNC_COMMIT: u32 = 0x4;
pub(crate) const FEAT_CSUM_V2: u32 = 0x8;
pub(crate) const FEAT_CSUM_V3: u32 = 0x10;
pub(crate) const JBD2_CRC32C_CHKSUM: u8 = 4;

pub(crate) const TAG_ESCAPE: u32 = 1;
pub(crate) const TAG_SAME_UUID: u32 = 2;
pub(crate) const TAG_LAST: u32 = 8;

pub(crate) const SB_JOURNAL_INUM: usize = 0xe0;

pub open spec fn spec_be16(b: Seq<u8>, o: int) -> u16 {
    (((b[o] as u16) << 8u16) | (b[o + 1] as u16))
}

pub open spec fn spec_be32(b: Seq<u8>, o: int) -> u32 {
    (((b[o] as u32) << 24u32)
        | ((b[o + 1] as u32) << 16u32)
        | ((b[o + 2] as u32) << 8u32)
        | (b[o + 3] as u32))
}

pub open spec fn spec_be64(b: Seq<u8>, o: int) -> u64 {
    ((spec_be32(b, o) as u64) << 32u64) | (spec_be32(b, o + 4) as u64)
}

pub proof fn lemma_be16_roundtrip(b: Seq<u8>, o: int, v: u16)
    requires
        0 <= o && o + 2 <= b.len(),
        b[o] == ((v >> 8u16) & 0xffu16) as u8,
        b[o + 1] == (v & 0xffu16) as u8,
    ensures
        spec_be16(b, o) == v,
{
    let b0 = b[o];
    let b1 = b[o + 1];
    assert((((b0 as u16) << 8u16) | (b1 as u16)) == v) by (bit_vector)
        requires
            b0 == ((v >> 8u16) & 0xffu16) as u8,
            b1 == (v & 0xffu16) as u8;
}

pub proof fn lemma_be32_roundtrip(b: Seq<u8>, o: int, v: u32)
    requires
        0 <= o && o + 4 <= b.len(),
        b[o] == ((v >> 24u32) & 0xffu32) as u8,
        b[o + 1] == ((v >> 16u32) & 0xffu32) as u8,
        b[o + 2] == ((v >> 8u32) & 0xffu32) as u8,
        b[o + 3] == (v & 0xffu32) as u8,
    ensures
        spec_be32(b, o) == v,
{
    let b0 = b[o];
    let b1 = b[o + 1];
    let b2 = b[o + 2];
    let b3 = b[o + 3];
    assert((((b0 as u32) << 24u32) | ((b1 as u32) << 16u32) | ((b2 as u32) << 8u32) | (b3 as u32)) == v)
        by (bit_vector)
        requires
            b0 == ((v >> 24u32) & 0xffu32) as u8,
            b1 == ((v >> 16u32) & 0xffu32) as u8,
            b2 == ((v >> 8u32) & 0xffu32) as u8,
            b3 == (v & 0xffu32) as u8;
}

pub proof fn lemma_be64_roundtrip(b: Seq<u8>, o: int, v: u64)
    requires
        0 <= o && o + 8 <= b.len(),
        b[o] == ((v >> 56u64) & 0xffu64) as u8,
        b[o + 1] == ((v >> 48u64) & 0xffu64) as u8,
        b[o + 2] == ((v >> 40u64) & 0xffu64) as u8,
        b[o + 3] == ((v >> 32u64) & 0xffu64) as u8,
        b[o + 4] == ((v >> 24u64) & 0xffu64) as u8,
        b[o + 5] == ((v >> 16u64) & 0xffu64) as u8,
        b[o + 6] == ((v >> 8u64) & 0xffu64) as u8,
        b[o + 7] == (v & 0xffu64) as u8,
    ensures
        spec_be64(b, o) == v,
{
    let hi = ((v >> 32u64) & 0xffff_ffffu64) as u32;
    let lo = (v & 0xffff_ffffu64) as u32;
    assert(
        (((v >> 56u64) & 0xffu64) as u8 == ((hi >> 24u32) & 0xffu32) as u8)
            && (((v >> 48u64) & 0xffu64) as u8 == ((hi >> 16u32) & 0xffu32) as u8)
            && (((v >> 40u64) & 0xffu64) as u8 == ((hi >> 8u32) & 0xffu32) as u8)
            && (((v >> 32u64) & 0xffu64) as u8 == (hi & 0xffu32) as u8)
            && (((v >> 24u64) & 0xffu64) as u8 == ((lo >> 24u32) & 0xffu32) as u8)
            && (((v >> 16u64) & 0xffu64) as u8 == ((lo >> 16u32) & 0xffu32) as u8)
            && (((v >> 8u64) & 0xffu64) as u8 == ((lo >> 8u32) & 0xffu32) as u8)
            && ((v & 0xffu64) as u8 == (lo & 0xffu32) as u8)
    ) by (bit_vector)
        requires
            hi == ((v >> 32u64) & 0xffff_ffffu64) as u32,
            lo == (v & 0xffff_ffffu64) as u32;
    lemma_be32_roundtrip(b, o, hi);
    lemma_be32_roundtrip(b, o + 4, lo);
    assert((((hi as u64) << 32u64) | (lo as u64)) == v) by (bit_vector)
        requires
            hi == ((v >> 32u64) & 0xffff_ffffu64) as u32,
            lo == (v & 0xffff_ffffu64) as u32;
}

pub fn be16(b: &[u8], o: usize) -> (v: u16)
    requires
        o + 2 <= b@.len(),
    ensures
        v == spec_be16(b@, o as int),
{
    ((b[o] as u16) << 8u16) | (b[o + 1] as u16)
}

pub fn be32(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4 <= b@.len(),
    ensures
        v == spec_be32(b@, o as int),
{
    ((b[o] as u32) << 24u32)
        | ((b[o + 1] as u32) << 16u32)
        | ((b[o + 2] as u32) << 8u32)
        | (b[o + 3] as u32)
}

pub fn be64(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8 <= b@.len(),
    ensures
        v == spec_be64(b@, o as int),
{
    let _len = b.len();
    let hi = be32(b, o) as u64;
    let lo = be32(b, o + 4) as u64;
    (hi << 32u64) | lo
}

#[allow(dead_code)]
pub(crate) fn checked_be16(b: &[u8], o: usize) -> (res: Option<u16>)
    ensures
        res.is_some() <==> (o + 2 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_be16(b@, o as int),
{
    if o > b.len() || b.len() - o < 2 {
        None
    } else {
        Some(be16(b, o))
    }
}

#[allow(dead_code)]
pub(crate) fn checked_be32(b: &[u8], o: usize) -> (res: Option<u32>)
    ensures
        res.is_some() <==> (o + 4 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_be32(b@, o as int),
{
    if o > b.len() || b.len() - o < 4 {
        None
    } else {
        Some(be32(b, o))
    }
}

#[allow(dead_code)]
pub(crate) fn checked_be64(b: &[u8], o: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (o + 8 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_be64(b@, o as int),
{
    if o > b.len() || b.len() - o < 8 {
        None
    } else {
        Some(be64(b, o))
    }
}

pub fn put_be16(b: &mut [u8], o: usize, v: u16)
    requires
        o + 2 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 2) ==> #[trigger] final(b)@[i] == old(b)@[i],
        spec_be16(final(b)@, o as int) == v,
{
    proof {
        assert(((v >> 8u16) & 0xffu16) <= 0xffu16 && (v & 0xffu16) <= 0xffu16) by (bit_vector);
    }
    b[o] = ((v >> 8u16) & 0xffu16) as u8;
    b[o + 1] = (v & 0xffu16) as u8;
    proof {
        lemma_be16_roundtrip(b@, o as int, v);
    }
}

pub fn put_be32(b: &mut [u8], o: usize, v: u32)
    requires
        o + 4 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 4) ==> #[trigger] final(b)@[i] == old(b)@[i],
        final(b)@[o as int] == ((v >> 24u32) & 0xffu32) as u8,
        final(b)@[o as int + 1] == ((v >> 16u32) & 0xffu32) as u8,
        final(b)@[o as int + 2] == ((v >> 8u32) & 0xffu32) as u8,
        final(b)@[o as int + 3] == (v & 0xffu32) as u8,
        spec_be32(final(b)@, o as int) == v,
{
    proof {
        assert(
            ((v >> 24u32) & 0xffu32) <= 0xffu32
                && ((v >> 16u32) & 0xffu32) <= 0xffu32
                && ((v >> 8u32) & 0xffu32) <= 0xffu32
                && (v & 0xffu32) <= 0xffu32
        ) by (bit_vector);
    }
    b[o] = ((v >> 24u32) & 0xffu32) as u8;
    b[o + 1] = ((v >> 16u32) & 0xffu32) as u8;
    b[o + 2] = ((v >> 8u32) & 0xffu32) as u8;
    b[o + 3] = (v & 0xffu32) as u8;
    proof {
        lemma_be32_roundtrip(b@, o as int, v);
    }
}

pub fn put_be64(b: &mut [u8], o: usize, v: u64)
    requires
        o + 8 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < old(b)@.len() && (i < o || i >= o + 8) ==> #[trigger] final(b)@[i] == old(b)@[i],
        spec_be64(final(b)@, o as int) == v,
{
    proof {
        assert(
            ((v >> 56u64) & 0xffu64) <= 0xffu64
                && ((v >> 48u64) & 0xffu64) <= 0xffu64
                && ((v >> 40u64) & 0xffu64) <= 0xffu64
                && ((v >> 32u64) & 0xffu64) <= 0xffu64
                && ((v >> 24u64) & 0xffu64) <= 0xffu64
                && ((v >> 16u64) & 0xffu64) <= 0xffu64
                && ((v >> 8u64) & 0xffu64) <= 0xffu64
                && (v & 0xffu64) <= 0xffu64
        ) by (bit_vector);
    }
    b[o] = ((v >> 56u64) & 0xffu64) as u8;
    b[o + 1] = ((v >> 48u64) & 0xffu64) as u8;
    b[o + 2] = ((v >> 40u64) & 0xffu64) as u8;
    b[o + 3] = ((v >> 32u64) & 0xffu64) as u8;
    b[o + 4] = ((v >> 24u64) & 0xffu64) as u8;
    b[o + 5] = ((v >> 16u64) & 0xffu64) as u8;
    b[o + 6] = ((v >> 8u64) & 0xffu64) as u8;
    b[o + 7] = (v & 0xffu64) as u8;
    proof {
        lemma_be64_roundtrip(b@, o as int, v);
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct Tag {
    pub(crate) block: u64,
    pub(crate) flags: u32,
    pub(crate) csum: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct JournalHeader {
    pub(crate) blocktype: u32,
    pub(crate) sequence: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct JournalSuperblock {
    pub(crate) blocktype: u32,
    pub(crate) blocksize: u32,
    pub(crate) maxlen: u32,
    pub(crate) first: u32,
    pub(crate) seq0: u32,
    pub(crate) start: u32,
    pub(crate) incompat: u32,
    pub(crate) seed: u32,
    pub(crate) uuid: [u8; 16],
}

pub(crate) fn wrap_jblock(b: u32, first: u32, maxlen: u32) -> (next: u32)
    ensures
        first < maxlen ==> next < maxlen,
        first < maxlen && b >= first ==> next >= first,
        (maxlen > 0 && b < maxlen - 1) ==> next == b + 1,
        (maxlen == 0 || b >= maxlen - 1) ==> next == first,
{
    if maxlen == 0 || b >= maxlen - 1 {
        first
    } else {
        b + 1
    }
}

pub(crate) fn jbd2_has_csum(incompat: u32) -> (ok: bool)
    ensures
        ok <==> ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0),
{
    (incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0
}

pub(crate) fn jbd2_tag_size(incompat: u32) -> (sz: usize)
    ensures
        sz == 8 || sz == 12 || sz == 16,
        sz == (if (incompat & FEAT_CSUM_V3) != 0 {
            16usize
        } else {
            if (incompat & FEAT_64BIT) != 0 { 12usize } else { 8usize }
        }),
{
    let v3 = (incompat & FEAT_CSUM_V3) != 0;
    let b64 = (incompat & FEAT_64BIT) != 0;
    if v3 {
        16
    } else {
        if b64 { 12 } else { 8 }
    }
}

pub(crate) fn journal_nblocks(inode_size: u64, bs: usize) -> (res: Result<u32>)
    requires
        1024 <= bs && bs <= 65536,
{
    let bs64 = bs as u64;
    let q = inode_size / bs64;
    let r = inode_size % bs64;
    proof {
        assert(q <= u64::MAX / 1024u64) by (nonlinear_arith)
            requires
                bs64 >= 1024,
                q == inode_size / bs64;
    }
    let n64 = if r == 0 { q } else { q + 1u64 };
    if n64 > (u32::MAX as u64) {
        Err(Error::Corrupt("journal inode too large"))
    } else {
        Ok(n64 as u32)
    }
}

pub(crate) fn journal_scan_limit(maxlen: u32) -> (lim: u64)
    ensures
        lim == (maxlen as u64) * 2,
{
    (maxlen as u64) * 2u64
}

pub(crate) fn parse_journal_header(blk: &[u8]) -> (res: Option<JournalHeader>)
    ensures
        res.is_some() ==> (
            blk@.len() >= 12
                && spec_be32(blk@, 0) == JBD2_MAGIC
                && res.unwrap().blocktype == spec_be32(blk@, 4)
                && res.unwrap().sequence == spec_be32(blk@, 8)
        ),
{
    if blk.len() < 12 {
        return None;
    }
    if be32(blk, 0) != JBD2_MAGIC {
        return None;
    }
    Some(JournalHeader {
        blocktype: be32(blk, 4),
        sequence: be32(blk, 8),
    })
}

pub(crate) fn encode_journal_header(blk: &mut [u8], blocktype: u32, sequence: u32)
    requires
        old(blk)@.len() >= 12,
    ensures
        final(blk)@.len() == old(blk)@.len(),
        spec_be32(final(blk)@, 0) == JBD2_MAGIC,
        spec_be32(final(blk)@, 4) == blocktype,
        spec_be32(final(blk)@, 8) == sequence,
{
    put_be32(blk, 0, JBD2_MAGIC);
    put_be32(blk, 4, blocktype);
    put_be32(blk, 8, sequence);
}

pub(crate) open spec fn spec_zeroed_sb(jsb: Seq<u8>) -> Seq<u8>
    recommends
        jsb.len() >= 1024,
{
    jsb.subrange(0, 0xfc) + spec_zeros(4nat) + jsb.subrange(0x100, 1024)
}

pub(crate) fn journal_sb_csum_ok(jsb: &[u8], incompat: u32, ty: u32) -> (ok: bool)
    ensures
        (!((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0 && ty == SB_V2)) ==> ok,
{
    if !jbd2_has_csum(incompat) || ty != SB_V2 {
        return true;
    }
    if jsb.len() < 1024 {
        return false;
    }
    let stored = be32(jsb, 0xfc);
    let mut c = crc32c(!0u32, &jsb[..0xfc]);
    c = crc32c_zeros(c, 4);
    c = crc32c(c, &jsb[0x100..1024]);
    proof {
        let s0 = jsb@.subrange(0, 0xfc);
        let z4 = spec_zeros(4nat);
        let s2 = jsb@.subrange(0x100, 1024);
        lemma_crc32c_append(!0u32, s0, z4);
        lemma_crc32c_append(!0u32, s0 + z4, s2);
        assert((s0 + z4) + s2 =~= spec_zeroed_sb(jsb@));
    }
    c == stored
}

pub(crate) fn parse_journal_superblock(jsb: &[u8], expected_bs: usize, nblocks: u32) -> (res: Result<JournalSuperblock>)
    requires
        1024 <= expected_bs && expected_bs <= 65536,
    ensures
        res.is_ok() ==> ({
            let s = res.unwrap();
            jsb@.len() >= 1024
                && jsb@.len() >= expected_bs
                && spec_be32(jsb@, 0) == JBD2_MAGIC
                && (s.blocktype == SB_V1 || s.blocktype == SB_V2)
                && (s.blocksize as usize) == expected_bs
                && s.maxlen <= nblocks
                && (s.start != 0 ==> (s.maxlen > 0 && s.first < s.maxlen && s.start < s.maxlen))
                && s.seed == spec_crc32c(!0u32, jsb@.subrange(48, 64))
        }),
{
    if jsb.len() < 1024 || jsb.len() < expected_bs {
        return Err(Error::Corrupt("journal superblock"));
    }
    if be32(jsb, 0) != JBD2_MAGIC {
        return Err(Error::Corrupt("journal superblock"));
    }
    let ty = be32(jsb, 4);
    if ty != SB_V1 && ty != SB_V2 {
        return Err(Error::Corrupt("journal superblock"));
    }
    let blocksize = be32(jsb, 12);
    if (blocksize as usize) != expected_bs {
        return Err(Error::Unsupported("journal block size differs"));
    }
    let raw_maxlen = be32(jsb, 16);
    let maxlen = if raw_maxlen < nblocks { raw_maxlen } else { nblocks };
    let first = be32(jsb, 20);
    let seq0 = be32(jsb, 24);
    let start = be32(jsb, 28);
    if start != 0 && (maxlen == 0 || first >= maxlen || start >= maxlen) {
        return Err(Error::Corrupt("journal superblock"));
    }
    let incompat = if ty == SB_V2 { be32(jsb, 40) } else { 0u32 };
    if !journal_sb_csum_ok(jsb, incompat, ty) {
        return Err(Error::Corrupt("journal superblock checksum"));
    }
    let seed = crc32c(!0u32, &jsb[48..64]);
    let mut uuid = [0u8; 16];
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            jsb@.len() >= 1024,
        decreases 16 - i,
    {
        uuid[i] = jsb[48 + i];
        i += 1;
    }
    Ok(JournalSuperblock {
        blocktype: ty,
        blocksize,
        maxlen,
        first,
        seq0,
        start,
        incompat,
        seed,
        uuid,
    })
}

pub(crate) open spec fn spec_scan_rem(end: usize, width: usize, o: usize) -> int {
    if end >= width && o <= end - width { (end - width - o) + 1 } else { 0int }
}

pub(crate) fn parse_journal_tags(blk: &[u8], incompat: u32) -> (out: Vec<Tag>)
    ensures
        out@.len() <= blk@.len(),
{
    let v3 = (incompat & FEAT_CSUM_V3) != 0;
    let b64 = (incompat & FEAT_64BIT) != 0;
    let size = jbd2_tag_size(incompat);
    let csum_bytes: usize = if jbd2_has_csum(incompat) { 4 } else { 0 };
    if blk.len() < 12 + csum_bytes {
        return Vec::new();
    }
    let _len = blk.len();
    let end = blk.len() - csum_bytes;
    let mut o: usize = 12;
    let mut out = Vec::new();
    while end >= size && o <= end - size
        invariant
            size == 8 || size == 12 || size == 16,
            end <= blk@.len(),
            blk@.len() <= usize::MAX,
            o >= 12,
            out@.len() <= o - 12,
            o <= blk@.len(),
            v3 == ((incompat & FEAT_CSUM_V3) != 0),
            b64 == ((incompat & FEAT_64BIT) != 0),
            size == (if v3 { 16usize } else { if b64 { 12usize } else { 8usize } }),
        decreases spec_scan_rem(end, size, o),
    {
        let lo = be32(blk, o) as u64;
        let flags: u32;
        let hi: u64;
        let csum: u32;
        if v3 {
            flags = be32(blk, o + 4);
            hi = if b64 { be32(blk, o + 8) as u64 } else { 0u64 };
            csum = be32(blk, o + 12);
        } else {
            flags = be16(blk, o + 6) as u32;
            hi = if b64 { be32(blk, o + 8) as u64 } else { 0u64 };
            csum = be16(blk, o + 4) as u32;
        }
        out.push(Tag { block: lo | (hi << 32u64), flags, csum });
        o += size;
        if (flags & TAG_SAME_UUID) == 0 {
            if o <= end && end - o >= 16 {
                o = o + 16;
            } else {
                break;
            }
        }
        if (flags & TAG_LAST) != 0 {
            break;
        }
    }
    out
}

pub(crate) open spec fn spec_zeroed_commit(blk: Seq<u8>) -> Seq<u8>
    recommends
        blk.len() >= 20,
{
    blk.subrange(0, 16) + spec_zeros(4nat) + blk.subrange(20, blk.len() as int)
}

pub(crate) fn commit_csum_ok(blk: &[u8], incompat: u32, seed: u32) -> (ok: bool)
    ensures
        ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) == 0) ==> ok,
        ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0) ==> (
            ok <==> (blk@.len() >= 20 && spec_crc32c(seed, spec_zeroed_commit(blk@)) == spec_be32(blk@, 16))
        ),
{
    if !jbd2_has_csum(incompat) {
        return true;
    }
    if blk.len() < 20 {
        return false;
    }
    let stored = be32(blk, 16);
    let mut c = crc32c(seed, &blk[..16]);
    c = crc32c_zeros(c, 4);
    c = crc32c(c, &blk[20..]);
    proof {
        let s0 = blk@.subrange(0, 16);
        let z4 = spec_zeros(4nat);
        let s2 = blk@.subrange(20, blk@.len() as int);
        lemma_crc32c_append(seed, s0, z4);
        lemma_crc32c_append(seed, s0 + z4, s2);
        assert((s0 + z4) + s2 =~= spec_zeroed_commit(blk@));
    }
    c == stored
}

pub(crate) open spec fn spec_zeroed_tail4(blk: Seq<u8>) -> Seq<u8>
    recommends
        blk.len() >= 4,
{
    blk.subrange(0, blk.len() as int - 4) + spec_zeros(4nat)
}

pub(crate) fn descriptor_csum_ok(blk: &[u8], incompat: u32, seed: u32) -> (ok: bool)
    ensures
        ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) == 0) ==> ok,
        ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0) ==> (
            ok <==> (blk@.len() >= 4 && spec_crc32c(seed, spec_zeroed_tail4(blk@)) == spec_be32(blk@, blk@.len() as int - 4))
        ),
{
    if !jbd2_has_csum(incompat) {
        return true;
    }
    if blk.len() < 4 {
        return false;
    }
    let off = blk.len() - 4;
    let stored = be32(blk, off);
    let mut c = crc32c(seed, &blk[..off]);
    c = crc32c_zeros(c, 4);
    proof {
        let s0 = blk@.subrange(0, off as int);
        let z4 = spec_zeros(4nat);
        lemma_crc32c_append(seed, s0, z4);
        assert(s0 + z4 =~= spec_zeroed_tail4(blk@));
    }
    c == stored
}

pub(crate) fn data_csum_ok(incompat: u32, seed: u32, tag_csum: u32, seq: u32, data: &[u8]) -> (ok: bool) {
    if !jbd2_has_csum(incompat) {
        return true;
    }
    let c0 = crc32c_u32_be(seed, seq);
    let c = crc32c(c0, data);
    if (incompat & FEAT_CSUM_V3) != 0 {
        c == tag_csum
    } else {
        (c & 0xffffu32) == tag_csum
    }
}

pub(crate) fn compute_data_tag_csum(incompat: u32, seed: u32, seq: u32, escaped_data: &[u8]) -> (csum: u32) {
    if !jbd2_has_csum(incompat) {
        return 0;
    }
    let c0 = crc32c_u32_be(seed, seq);
    let c = crc32c(c0, escaped_data);
    if (incompat & FEAT_CSUM_V3) != 0 {
        c
    } else {
        c & 0xffffu32
    }
}

pub(crate) fn needs_escape(data: &[u8]) -> (esc: bool)
    ensures
        esc <==> (data@.len() >= 4 && spec_be32(data@, 0) == JBD2_MAGIC),
{
    data.len() >= 4 && be32(data, 0) == JBD2_MAGIC
}

pub(crate) fn escape_for_journal(data: &[u8]) -> (out: (Vec<u8>, bool))
    ensures
        out.0@.len() == data@.len(),
        out.1 <==> (data@.len() >= 4 && spec_be32(data@, 0) == JBD2_MAGIC),
{
    let mut copy = Vec::with_capacity(data.len());
    copy.extend_from_slice(data);
    proof {
        assert(copy@ == Seq::<u8>::empty() + data@);
        assert(copy@ =~= data@);
    }
    let esc = needs_escape(data);
    if esc {
        put_be32(copy.as_mut_slice(), 0, 0);
    }
    (copy, esc)
}

pub(crate) fn descriptor_tag_cap(bs: usize, incompat: u32) -> (cap: usize)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        cap >= 1,
{
    let csum_bytes: usize = if jbd2_has_csum(incompat) { 4 } else { 0 };
    let tsz = jbd2_tag_size(incompat);
    let usable = bs - 12 - csum_bytes;
    let rem = usable - (tsz + 16);
    1 + rem / tsz
}

pub(crate) fn revoke_entry_cap(bs: usize, incompat: u32) -> (cap: usize)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        cap >= 1,
{
    let csum_bytes: usize = if jbd2_has_csum(incompat) { 4 } else { 0 };
    let w: usize = if (incompat & FEAT_64BIT) != 0 { 8 } else { 4 };
    let usable = bs - 16 - csum_bytes;
    usable / w
}

pub(crate) fn encode_descriptor_block(
    blk: &mut [u8],
    bs: usize,
    incompat: u32,
    seed: u32,
    seq: u32,
    uuid: &[u8; 16],
    tags: &[Tag],
    start_idx: usize,
) -> (written_tags: usize)
    requires
        1024 <= bs && bs <= 65536,
        old(blk)@.len() == bs,
        start_idx < tags@.len(),
    ensures
        final(blk)@.len() == bs,
        written_tags >= 1,
        start_idx + written_tags <= tags@.len(),
        spec_be32(final(blk)@, 0) == JBD2_MAGIC,
        spec_be32(final(blk)@, 4) == DESCRIPTOR,
        spec_be32(final(blk)@, 8) == seq,
        ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0) ==>
            spec_crc32c(seed, spec_zeroed_tail4(final(blk)@)) == spec_be32(final(blk)@, bs as int - 4),
{
    let mut z: usize = 0;
    while z < bs
        invariant
            0 <= z <= bs,
            blk@.len() == bs,
        decreases bs - z,
    {
        blk[z] = 0;
        z += 1;
    }
    encode_journal_header(blk, DESCRIPTOR, seq);
    let v3 = (incompat & FEAT_CSUM_V3) != 0;
    let b64 = (incompat & FEAT_64BIT) != 0;
    let has_csum = jbd2_has_csum(incompat);
    let csum_bytes: usize = if has_csum { 4 } else { 0 };
    let tsz = jbd2_tag_size(incompat);
    let end = bs - csum_bytes;

    let mut o: usize = 12;
    let mut idx = start_idx;
    let mut count: usize = 0;
    let mut last_tag_off: usize = 12;
    let mut last_flags: u32 = 0;
    let mut done = false;

    while idx < tags.len() && !done
        invariant
            1024 <= bs && bs <= 65536,
            blk@.len() == bs,
            spec_be32(blk@, 0) == JBD2_MAGIC,
            spec_be32(blk@, 4) == DESCRIPTOR,
            spec_be32(blk@, 8) == seq,
            tsz == 8 || tsz == 12 || tsz == 16,
            v3 == ((incompat & FEAT_CSUM_V3) != 0),
            b64 == ((incompat & FEAT_64BIT) != 0),
            tsz == (if v3 { 16usize } else { if b64 { 12usize } else { 8usize } }),
            end == bs - (if has_csum { 4usize } else { 0usize }),
            end <= bs,
            o >= 12 && o <= end,
            start_idx <= idx <= tags@.len(),
            start_idx < tags@.len(),
            count == idx - start_idx,
            count > 0 ==> last_tag_off >= 12 && last_tag_off + tsz <= end,
            count == 0 ==> (idx == start_idx && o == 12 && end >= 1020),
            done ==> count >= 1,
        decreases (tags@.len() - idx) + (if done { 0usize } else { 1usize }),
    {
        let need = if count == 0 { tsz + 16 } else { tsz };
        if count > 0 && end - o < need {
            done = true;
        } else {
            proof {
                assert(end - o >= need);
            }
            let t = &tags[idx];
            let mut flags = t.flags & !TAG_LAST;
            if count == 0 {
                flags = flags & !TAG_SAME_UUID;
            } else {
                flags = flags | TAG_SAME_UUID;
            }
            let is_last_total = idx + 1 == tags.len();
            let fits_another = (end - (o + need)) >= tsz;
            if is_last_total || !fits_another {
                flags = flags | TAG_LAST;
            }

            let tblk = t.block;
            proof {
                assert((tblk & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((tblk >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
            }
            let lo = (tblk & 0xffff_ffffu64) as u32;
            let hi = ((tblk >> 32u64) & 0xffff_ffffu64) as u32;
            put_be32(blk, o, lo);
            if v3 {
                put_be32(blk, o + 4, flags);
                if b64 {
                    put_be32(blk, o + 8, hi);
                }
                put_be32(blk, o + 12, t.csum);
            } else {
                let tc = t.csum;
                proof {
                    assert((tc & 0xffffu32) <= 0xffffu32 && (flags & 0xffffu32) <= 0xffffu32) by (bit_vector);
                }
                put_be16(blk, o + 4, (tc & 0xffffu32) as u16);
                put_be16(blk, o + 6, (flags & 0xffffu32) as u16);
                if b64 {
                    put_be32(blk, o + 8, hi);
                }
            }
            last_tag_off = o;
            last_flags = flags;
            o += tsz;
            if count == 0 {
                let mut u: usize = 0;
                while u < 16
                    invariant
                        0 <= u <= 16,
                        o >= 12 + tsz && o + 16 <= end && end <= bs && blk@.len() == bs,
                        last_tag_off >= 12 && last_tag_off + tsz <= end,
                        spec_be32(blk@, 0) == JBD2_MAGIC,
                        spec_be32(blk@, 4) == DESCRIPTOR,
                        spec_be32(blk@, 8) == seq,
                    decreases 16 - u,
                {
                    blk[o + u] = uuid[u];
                    u += 1;
                }
                o += 16;
            }
            count += 1;
            idx += 1;
            if (flags & TAG_LAST) != 0 {
                done = true;
            }
        }
    }

    if count > 0 && (last_flags & TAG_LAST) == 0 {
        let final_flags = last_flags | TAG_LAST;
        if v3 {
            put_be32(blk, last_tag_off + 4, final_flags);
        } else {
            proof {
                assert((final_flags & 0xffffu32) <= 0xffffu32) by (bit_vector);
            }
            put_be16(blk, last_tag_off + 6, (final_flags & 0xffffu32) as u16);
        }
    }

    if has_csum {
        let tail_off = bs - 4;
        blk[tail_off] = 0u8;
        blk[tail_off + 1] = 0u8;
        blk[tail_off + 2] = 0u8;
        blk[tail_off + 3] = 0u8;
        let ghost zeroed = blk@;
        let c = crc32c(seed, blk);
        put_be32(blk, tail_off, c);
        proof {
            assert(zeroed.subrange(0, tail_off as int) =~= blk@.subrange(0, tail_off as int));
            assert(zeroed.subrange(tail_off as int, bs as int) =~= spec_zeros(4nat));
            assert(zeroed =~= spec_zeroed_tail4(blk@));
        }
    }
    count
}

pub(crate) fn encode_revoke_block(
    blk: &mut [u8],
    bs: usize,
    incompat: u32,
    seed: u32,
    seq: u32,
    blocks: &[u64],
    start_idx: usize,
) -> (written: usize)
    requires
        1024 <= bs && bs <= 65536,
        old(blk)@.len() == bs,
        start_idx < blocks@.len(),
    ensures
        final(blk)@.len() == bs,
        written >= 1,
        start_idx + written <= blocks@.len(),
{
    let mut z: usize = 0;
    while z < bs
        invariant
            0 <= z <= bs,
            blk@.len() == bs,
        decreases bs - z,
    {
        blk[z] = 0;
        z += 1;
    }
    encode_journal_header(blk, REVOKE, seq);
    let has_csum = jbd2_has_csum(incompat);
    let csum_bytes: usize = if has_csum { 4 } else { 0 };
    let b64 = (incompat & FEAT_64BIT) != 0;
    let w: usize = if b64 { 8 } else { 4 };
    let end = bs - csum_bytes;
    let mut o: usize = 16;
    let mut idx = start_idx;
    while idx < blocks.len() && end - o >= w
        invariant
            1024 <= bs && bs <= 65536,
            blk@.len() == bs,
            w == (if b64 { 8usize } else { 4usize }),
            b64 == ((incompat & FEAT_64BIT) != 0),
            end == bs - (if has_csum { 4usize } else { 0usize }),
            end <= bs,
            16 <= o && o <= end,
            start_idx <= idx <= blocks@.len(),
            idx == start_idx ==> o == 16,
            idx > start_idx || end - 16 >= w,
        decreases blocks@.len() - idx,
    {
        let bno = blocks[idx];
        if b64 {
            put_be64(blk, o, bno);
        } else {
            proof {
                assert((bno & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
            }
            put_be32(blk, o, (bno & 0xffff_ffffu64) as u32);
        }
        o += w;
        idx += 1;
    }
    put_be32(blk, 12, o as u32);
    if has_csum {
        let tail_off = bs - 4;
        put_be32(blk, tail_off, 0);
        let c = crc32c(seed, &blk[..bs]);
        put_be32(blk, tail_off, c);
    }
    idx - start_idx
}

pub(crate) fn encode_commit_block(
    blk: &mut [u8],
    bs: usize,
    incompat: u32,
    seed: u32,
    seq: u32,
    sec: u64,
    nsec: u32,
)
    requires
        1024 <= bs && bs <= 65536,
        old(blk)@.len() == bs,
    ensures
        final(blk)@.len() == bs,
        spec_be32(final(blk)@, 0) == JBD2_MAGIC,
        spec_be32(final(blk)@, 4) == COMMIT,
        spec_be32(final(blk)@, 8) == seq,
        ((incompat & (FEAT_CSUM_V2 | FEAT_CSUM_V3)) != 0) ==>
            spec_crc32c(seed, spec_zeroed_commit(final(blk)@)) == spec_be32(final(blk)@, 16),
{
    let mut z: usize = 0;
    while z < bs
        invariant
            0 <= z <= bs,
            blk@.len() == bs,
            forall|k: int| 0 <= k < z ==> blk@[k] == 0u8,
        decreases bs - z,
    {
        blk[z] = 0;
        z += 1;
    }
    encode_journal_header(blk, COMMIT, seq);
    put_be64(blk, 48, sec);
    put_be32(blk, 56, nsec);
    if jbd2_has_csum(incompat) {
        blk[16] = 0u8;
        blk[17] = 0u8;
        blk[18] = 0u8;
        blk[19] = 0u8;
        let ghost zeroed = blk@;
        let c = crc32c(seed, blk);
        put_be32(blk, 16, c);
        proof {
            assert(zeroed.subrange(0, 16) =~= blk@.subrange(0, 16));
            assert(zeroed.subrange(16, 20) =~= spec_zeros(4nat));
            assert(zeroed.subrange(20, bs as int) =~= blk@.subrange(20, bs as int));
            assert(zeroed =~= spec_zeroed_commit(blk@));
        }
    }
}

pub(crate) fn encode_journal_sb(
    jsb: &mut [u8],
    seq: u32,
    start: u32,
    head: u32,
    incompat: u32,
    ty: u32,
)
    requires
        old(jsb)@.len() >= 1024,
    ensures
        final(jsb)@.len() == old(jsb)@.len(),
        spec_be32(final(jsb)@, 24) == seq,
        spec_be32(final(jsb)@, 28) == start,
{
    put_be32(jsb, 24, seq);
    put_be32(jsb, 28, start);
    if ty == SB_V2 {
        put_be32(jsb, 40, incompat);
        jsb[0x50] = if jbd2_has_csum(incompat) { JBD2_CRC32C_CHKSUM } else { 0u8 };
        put_be32(jsb, 0x58, head);
        if jbd2_has_csum(incompat) {
            put_be32(jsb, 0xfc, 0);
            let c = crc32c(!0u32, &jsb[..1024]);
            put_be32(jsb, 0xfc, c);
        } else {
            put_be32(jsb, 0xfc, 0);
        }
    }
}

pub(crate) fn journal_ring_cap(first: u32, maxlen: u32) -> (cap: u32)
    ensures
        first < maxlen ==> cap == maxlen - first,
        first >= maxlen ==> cap == 0,
{
    if maxlen > first { maxlen - first } else { 0 }
}

pub(crate) fn journal_ring_free(first: u32, maxlen: u32, used: u32) -> (free: u32)
    ensures
        free <= (if maxlen > first { maxlen - first } else { 0int }),
        first < maxlen && used <= maxlen - first ==> free == (maxlen - first) - used,
{
    let cap = journal_ring_cap(first, maxlen);
    if cap >= used { cap - used } else { 0 }
}

pub(crate) fn journal_txn_blocks(n_meta: usize, n_revoke: usize, bs: usize, incompat: u32) -> (res: usize)
    requires
        1024 <= bs && bs <= 65536,
{
    let tcap = descriptor_tag_cap(bs, incompat);
    let rcap = revoke_entry_cap(bs, incompat);
    let rev_blks = if n_revoke == 0 { 0usize } else { (n_revoke - 1usize) / rcap + 1usize };
    let desc_blks = if n_meta == 0 { 0usize } else { (n_meta - 1usize) / tcap + 1usize };
    rev_blks.saturating_add(desc_blks).saturating_add(n_meta).saturating_add(1usize)
}

pub(crate) fn parse_revoke_entries(blk: &[u8], bs: usize, incompat: u32) -> (blocks: Vec<u64>)
    requires
        1024 <= bs && bs <= 65536,
{
    let mut out = Vec::new();
    if blk.len() < bs {
        return out;
    }
    let _len = blk.len();
    let raw_count = be32(blk, 12) as usize;
    let count = if raw_count < bs { raw_count } else { bs };
    let w: usize = if (incompat & FEAT_64BIT) != 0 { 8 } else { 4 };
    let mut o: usize = 16;
    while count >= w && o <= count - w
        invariant
            w == 4 || w == 8,
            count <= bs && bs <= 65536,
            bs <= blk@.len(),
            blk@.len() <= usize::MAX,
            o >= 16,
        decreases spec_scan_rem(count, w, o),
    {
        let blkno = if w == 8 { be64(blk, o) } else { be32(blk, o) as u64 };
        out.push(blkno);
        o += w;
    }
    out
}

pub(crate) fn tag_escape_patch(data: &mut [u8], flags: u32)
    ensures
        final(data)@.len() == old(data)@.len(),
{
    if (flags & TAG_ESCAPE) != 0 && data.len() >= 4 {
        put_be32(data, 0, JBD2_MAGIC);
    }
}

pub(crate) fn clear_journal_sb(jsb: &mut [u8], end_seq: u32, incompat: u32, ty: u32)
    requires
        old(jsb)@.len() >= 1024,
    ensures
        final(jsb)@.len() == old(jsb)@.len(),
        spec_be32(final(jsb)@, 24) == end_seq,
        spec_be32(final(jsb)@, 28) == 0u32,
{
    put_be32(jsb, 24, end_seq);
    put_be32(jsb, 28, 0);
    if jbd2_has_csum(incompat) && ty == SB_V2 {
        put_be32(jsb, 0xfc, 0);
        let c = crc32c(!0u32, &jsb[..1024]);
        put_be32(jsb, 0xfc, c);
    }
}

pub(crate) fn seq_newer(a: u32, b: u32) -> (newer: bool) {
    (a.wrapping_sub(b) as i32) > 0
}

pub(crate) fn seq_ge(a: u32, b: u32) -> (ge: bool) {
    (a.wrapping_sub(b) as i32) >= 0
}


#[allow(unused_imports)]
pub(crate) use crate::jbd2_map::*;

pub(crate) struct CommittedTxn {
    pub(crate) seq: u32,
    pub(crate) start_jblk: u32,
    pub(crate) n_jblks: u32,
    pub(crate) home_blocks: VMap<u64, Vec<u8>>,
    pub(crate) discard_ranges: Vec<(u64, u64)>,
}

pub(crate) struct PendingTxn {
    pub(crate) meta_blocks: VMap<u64, Arc<Vec<u8>>>,
    pub(crate) revokes: VSet<u64>,
    pub(crate) alloced_blocks: VBlockSet,
    pub(crate) freed_blocks: VSet<u64>,
    pub(crate) discard_ranges: Vec<(u64, u64)>,
    pub(crate) ordered_data_dirty: bool,
    pub(crate) started_sec: i64,
}

impl PendingTxn {
    pub(crate) fn empty() -> (r: Self)
        ensures
            r.meta_blocks.wf(),
            r.revokes.wf(),
            r.alloced_blocks.wf(),
            r.freed_blocks.wf(),
            r.meta_blocks@ == Map::<u64, Arc<Vec<u8>>>::empty(),
            r.revokes@ == Set::<u64>::empty(),
            r.alloced_blocks@ == ISet::<u64>::empty(),
            r.freed_blocks@ == Set::<u64>::empty(),
            !r.ordered_data_dirty,
            r.started_sec == 0,
            r.discard_ranges@.len() == 0,
    {
        PendingTxn {
            meta_blocks: VMap::new(),
            revokes: VSet::new(),
            alloced_blocks: VBlockSet::new(),
            freed_blocks: VSet::new(),
            discard_ranges: Vec::new(),
            ordered_data_dirty: false,
            started_sec: 0,
        }
    }
}

pub(crate) struct ActiveTxn {
    pub(crate) meta_blocks: VMap<u64, Vec<u8>>,
    pub(crate) revokes: VSet<u64>,
    pub(crate) alloced_blocks: VBlockSet,
    pub(crate) freed_blocks: VSet<u64>,
    pub(crate) discard_ranges: Vec<(u64, u64)>,
    pub(crate) ordered_data_dirty: bool,
    pub(crate) sb_snap: Vec<u8>,
    pub(crate) gdt_snap: Vec<u8>,
    pub(crate) sb_dirty_snap: bool,
    pub(crate) gd_dirty_snap: bool,
    pub(crate) next_gen_snap: u32,
}

pub(crate) struct JournalWriter {
    pub(crate) first: u32,
    pub(crate) maxlen: u32,
    pub(crate) incompat: u32,
    pub(crate) blocktype: u32,
    pub(crate) uuid: [u8; 16],
    pub(crate) seed: u32,
    pub(crate) map: Vec<u64>,
    pub(crate) jsb: Vec<u8>,
    pub(crate) head: u32,
    pub(crate) tail: u32,
    pub(crate) tail_seq: u32,
    pub(crate) next_seq: u32,
    pub(crate) used_blks: u32,
    pub(crate) barrier: bool,
    pub(crate) committed: VecDeque<CommittedTxn>,
    pub(crate) pending: PendingTxn,
}

} // verus!
