// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Extent tree node validation, binary search, leaf/index insertion, and block mapping.

use alloc::vec;
use alloc::vec::Vec;
use crate::crc32c::crc32c;
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- Extent tree validation, search & manipulation ----------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ExtentHeader {
    pub entries: u16,
    pub max: u16,
    pub depth: u16,
    pub generation: u32,
}

pub open spec fn spec_extent_header_valid(buf: Seq<u8>, h: ExtentHeader) -> bool {
    buf.len() >= 12
        && spec_le16(buf, 0) == EXT4_EH_MAGIC
        && h.entries == spec_le16(buf, 2)
        && h.max == spec_le16(buf, 4)
        && h.depth == spec_le16(buf, 6)
        && h.generation == spec_le32(buf, 8)
        && h.entries <= h.max
        && h.depth <= EXT4_MAX_EXTENT_DEPTH
        && 12 + (h.max as int) * 12 <= buf.len()
}

pub open spec fn spec_leaf_start(node: Seq<u8>, i: int) -> u32 {
    spec_le32(node, 12 + i * 12)
}

pub open spec fn spec_leaf_raw_len(node: Seq<u8>, i: int) -> u16 {
    spec_le16(node, 12 + i * 12 + 4)
}

pub open spec fn spec_leaf_len(node: Seq<u8>, i: int) -> u32 {
    let raw = spec_leaf_raw_len(node, i) as u32;
    if raw > 32768u32 { (raw - 32768u32) as u32 } else { raw }
}

pub open spec fn spec_leaf_uninit(node: Seq<u8>, i: int) -> bool {
    (spec_leaf_raw_len(node, i) as u32) > 32768u32
}

pub open spec fn spec_leaf_pblk(node: Seq<u8>, i: int) -> u64 {
    ((spec_le16(node, 12 + i * 12 + 6) as u64) << 32u64)
        | (spec_le32(node, 12 + i * 12 + 8) as u64)
}

pub open spec fn spec_leaf_sorted(node: Seq<u8>, n: int) -> bool {
    forall|i: int, j: int|
        0 <= i && i < j && j < n ==> #[trigger] spec_leaf_start(node, i) < #[trigger] spec_leaf_start(node, j)
}

pub open spec fn spec_leaf_non_overlapping(node: Seq<u8>, n: int) -> bool {
    forall|i: int, j: int|
        0 <= i && i < j && j < n
            ==> (spec_leaf_start(node, i) as int) + (spec_leaf_len(node, i) as int)
                <= (#[trigger] spec_leaf_start(node, j) as int)
                && #[trigger] spec_leaf_start(node, i) < spec_leaf_start(node, j)
}

pub open spec fn spec_leaf_covers(node: Seq<u8>, i: int, lblk: u32) -> bool {
    let start = spec_leaf_start(node, i) as int;
    let len = spec_leaf_len(node, i) as int;
    start <= (lblk as int) && (lblk as int) < start + len
}

pub open spec fn spec_idx_start(node: Seq<u8>, i: int) -> u32 {
    spec_le32(node, 12 + i * 12)
}

pub open spec fn spec_idx_leaf(node: Seq<u8>, i: int) -> u64 {
    ((spec_le16(node, 12 + i * 12 + 8) as u64) << 32u64)
        | (spec_le32(node, 12 + i * 12 + 4) as u64)
}

pub open spec fn spec_idx_sorted(node: Seq<u8>, n: int) -> bool {
    forall|i: int, j: int|
        0 <= i && i < j && j < n ==> #[trigger] spec_idx_start(node, i) <= #[trigger] spec_idx_start(node, j)
}

impl ExtentHeader {
    pub fn parse(node: &[u8]) -> (res: Result<ExtentHeader>)
        ensures
            res.is_ok() ==> spec_extent_header_valid(node@, res.unwrap()),
    {
        if node.len() < 12 {
            return Err(Error::Corrupt("short extent header"));
        }
        let magic = le16(node, 0);
        if magic != EXT4_EH_MAGIC {
            return Err(Error::Corrupt("extent header magic"));
        }
        let entries = le16(node, 2);
        let max = le16(node, 4);
        let depth = le16(node, 6);
        let generation = le32(node, 8);
        if entries > max {
            return Err(Error::Corrupt("extent entries > max"));
        }
        if depth > EXT4_MAX_EXTENT_DEPTH {
            return Err(Error::Corrupt("extent depth > max"));
        }
        let need = 12usize + (max as usize) * 12usize;
        if need > node.len() {
            return Err(Error::Corrupt("extent max exceeds node length"));
        }
        Ok(ExtentHeader { entries, max, depth, generation })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExtentLookup {
    Hole,
    Mapped(u64, u32),
    Unwritten(u64, u32),
}

pub fn extent_leaf_lookup(node: &[u8], hdr: &ExtentHeader, lblk: u32) -> (res: ExtentLookup)
    requires
        spec_extent_header_valid(node@, *hdr),
        hdr.depth == 0,
    ensures
        match res {
            ExtentLookup::Mapped(pblk, rem) => rem > 0 && exists|idx: int|
                0 <= idx && idx < (hdr.entries as int)
                    && #[trigger] spec_leaf_covers(node@, idx, lblk)
                    && !spec_leaf_uninit(node@, idx)
                    && pblk == spec_leaf_pblk(node@, idx) + ((lblk - spec_leaf_start(node@, idx)) as u64)
                    && rem == spec_leaf_len(node@, idx) - (lblk - spec_leaf_start(node@, idx)),
            ExtentLookup::Unwritten(pblk, rem) => rem > 0 && exists|idx: int|
                0 <= idx && idx < (hdr.entries as int)
                    && #[trigger] spec_leaf_covers(node@, idx, lblk)
                    && spec_leaf_uninit(node@, idx)
                    && pblk == spec_leaf_pblk(node@, idx) + ((lblk - spec_leaf_start(node@, idx)) as u64)
                    && rem == spec_leaf_len(node@, idx) - (lblk - spec_leaf_start(node@, idx)),
            ExtentLookup::Hole => spec_leaf_non_overlapping(node@, hdr.entries as int) ==>
                (forall|k: int| 0 <= k < (hdr.entries as int)
                    ==> !#[trigger] spec_leaf_covers(node@, k, lblk)),
        },
        spec_leaf_non_overlapping(node@, hdr.entries as int) ==> (
            (forall|k: int| 0 <= k < (hdr.entries as int) && #[trigger] spec_leaf_covers(node@, k, lblk)
                ==> (matches!(res, ExtentLookup::Unwritten(_, _)) <==> spec_leaf_uninit(node@, k)))
            && (!matches!(res, ExtentLookup::Mapped(_, _)) ==> forall|k: int| 0 <= k < (hdr.entries as int)
                ==> !#[trigger] spec_leaf_covers(node@, k, lblk) || spec_leaf_uninit(node@, k))
        ),
{
    let n = hdr.entries as usize;
    if n == 0 {
        return ExtentLookup::Hole;
    }
    let mut lo: usize = 0;
    let mut hi: usize = n;
    while lo < hi
        invariant
            0 <= lo <= hi <= n,
            n == hdr.entries as usize,
            12 + n * 12 <= node@.len(),
            lo > 0 ==> spec_leaf_start(node@, (lo - 1) as int) <= lblk,
            spec_leaf_non_overlapping(node@, n as int) ==>
                (forall|k: int| hi <= k < n ==> lblk < #[trigger] spec_leaf_start(node@, k)),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let start = le32(node, 12 + mid * 12);
        if start <= lblk {
            lo = mid + 1;
        } else {
            proof {
                if spec_leaf_non_overlapping(node@, n as int) {
                    assert forall|k: int| mid <= k < n implies lblk < #[trigger] spec_leaf_start(node@, k) by {
                        if k == mid {
                        } else {
                            assert(spec_leaf_start(node@, mid as int) < spec_leaf_start(node@, k));
                        }
                    }
                }
            }
            hi = mid;
        }
    }
    if lo == 0 {
        proof {
            if spec_leaf_non_overlapping(node@, n as int) {
                assert forall|k: int| 0 <= k < n implies !#[trigger] spec_leaf_covers(node@, k, lblk) by {
                    assert(lblk < spec_leaf_start(node@, k));
                }
            }
        }
        return ExtentLookup::Hole;
    }
    let idx = lo - 1;
    let e = 12 + idx * 12;
    let start = le32(node, e);
    let raw_len = le16(node, e + 4) as u32;
    let uninit = raw_len > 32768u32;
    let len: u32 = if uninit { raw_len - 32768u32 } else { raw_len };
    let start64 = start as u64;
    let lblk64 = lblk as u64;
    let end64 = start64 + (len as u64);
    if lblk64 >= start64 && lblk64 < end64 {
        let p_hi = le16(node, e + 6) as u64;
        let p_lo = le32(node, e + 8) as u64;
        let p = (p_hi << 32u64) | p_lo;
        let off = lblk - start;
        let rem = len - off;
        proof {
            assert(p <= 0xffff_ffff_ffffu64) by (bit_vector)
                requires
                    p == ((p_hi << 32u64) | p_lo),
                    p_hi <= 0xffffu64,
                    p_lo <= 0xffff_ffffu64;
            assert(spec_leaf_covers(node@, idx as int, lblk));
            if spec_leaf_non_overlapping(node@, n as int) {
                assert forall|k: int| 0 <= k < n && k != (idx as int)
                    implies !#[trigger] spec_leaf_covers(node@, k, lblk) by {
                    if k < (idx as int) {
                        assert((spec_leaf_start(node@, k) as int) + (spec_leaf_len(node@, k) as int)
                            <= (spec_leaf_start(node@, idx as int) as int));
                    } else {
                        assert(lblk < spec_leaf_start(node@, k));
                    }
                }
            }
        }
        if uninit {
            ExtentLookup::Unwritten(p + (off as u64), rem)
        } else {
            ExtentLookup::Mapped(p + (off as u64), rem)
        }
    } else {
        proof {
            if spec_leaf_non_overlapping(node@, n as int) {
                assert forall|k: int| 0 <= k < n implies !#[trigger] spec_leaf_covers(node@, k, lblk) by {
                    if k < (idx as int) {
                        assert((spec_leaf_start(node@, k) as int) + (spec_leaf_len(node@, k) as int)
                            <= (spec_leaf_start(node@, idx as int) as int));
                    } else if k == (idx as int) {
                    } else {
                        assert(lblk < spec_leaf_start(node@, k));
                    }
                }
            }
        }
        ExtentLookup::Hole
    }
}

pub fn extent_leaf_bsearch(node: &[u8], hdr: &ExtentHeader, lblk: u32) -> (res: Option<(u64, u32)>)
    requires
        spec_extent_header_valid(node@, *hdr),
        hdr.depth == 0,
    ensures
        res.is_some() ==> ({
            let (pblk, rem) = res.unwrap();
            rem > 0 && exists|idx: int|
                0 <= idx && idx < (hdr.entries as int)
                    && #[trigger] spec_leaf_covers(node@, idx, lblk)
                    && !spec_leaf_uninit(node@, idx)
                    && pblk == spec_leaf_pblk(node@, idx) + ((lblk - spec_leaf_start(node@, idx)) as u64)
                    && rem == spec_leaf_len(node@, idx) - (lblk - spec_leaf_start(node@, idx))
        }),
        spec_leaf_non_overlapping(node@, hdr.entries as int) ==> (
            (forall|k: int| 0 <= k < (hdr.entries as int) && #[trigger] spec_leaf_covers(node@, k, lblk)
                ==> (res.is_none() <==> spec_leaf_uninit(node@, k)))
            && (res.is_none() ==> forall|k: int| 0 <= k < (hdr.entries as int)
                ==> !#[trigger] spec_leaf_covers(node@, k, lblk) || spec_leaf_uninit(node@, k))
        ),
{
    match extent_leaf_lookup(node, hdr, lblk) {
        ExtentLookup::Mapped(p, rem) => Some((p, rem)),
        ExtentLookup::Unwritten(_, _) | ExtentLookup::Hole => None,
    }
}

pub fn extent_index_bsearch(node: &[u8], hdr: &ExtentHeader, lblk: u32) -> (res: Option<u64>)
    requires
        spec_extent_header_valid(node@, *hdr),
        hdr.depth > 0,
    ensures
        res.is_some() ==> exists|idx: int|
            0 <= idx && idx < (hdr.entries as int)
                && #[trigger] spec_idx_start(node@, idx) <= lblk
                && res.unwrap() == spec_idx_leaf(node@, idx),
{
    let n = hdr.entries as usize;
    if n == 0 {
        return None;
    }
    let mut lo: usize = 0;
    let mut hi: usize = n;
    while lo < hi
        invariant
            0 <= lo <= hi <= n,
            n == hdr.entries as usize,
            12 + n * 12 <= node@.len(),
            lo > 0 ==> spec_idx_start(node@, (lo - 1) as int) <= lblk,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let k = le32(node, 12 + mid * 12);
        if k <= lblk {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 {
        None
    } else {
        let idx = lo - 1;
        let e = 12 + idx * 12;
        let p = ((le16(node, e + 8) as u64) << 32u64) | (le32(node, e + 4) as u64);
        Some(p)
    }
}

pub fn extent_index_slot(node: &[u8], hdr: &ExtentHeader, lblk: u32) -> (slot: usize)
    requires
        spec_extent_header_valid(node@, *hdr),
        hdr.entries > 0,
    ensures
        slot < (hdr.entries as usize),
{
    let n = hdr.entries as usize;
    let mut lo: usize = 0;
    let mut hi: usize = n;
    while lo < hi
        invariant
            0 <= lo <= hi <= n,
            n == hdr.entries as usize,
            12 + n * 12 <= node@.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if le32(node, 12 + mid * 12) <= lblk {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == 0 { 0 } else { lo - 1 }
}

pub fn extent_node_cap(bs: usize) -> (cap: u16)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        12 + (cap as usize) * 12 <= bs,
        12 + (cap as usize) * 12 + 4 <= bs,
{
    let cap = ((bs - 16usize) / 12usize) as u16;
    proof {
        assert((cap as int) * 12 <= bs - 16) by (nonlinear_arith)
            requires
                1024 <= bs && bs <= 65536,
                cap == (((bs - 16usize) as usize) / 12usize) as u16;
    }
    cap
}

pub use crate::extent_leaf_ins::extent_leaf_insert;

pub fn extent_index_insert(node: &mut [u8], k: u32, b: u64)
    requires
        old(node)@.len() >= 12,
        spec_le16(old(node)@, 2) < spec_le16(old(node)@, 4),
        12 + (spec_le16(old(node)@, 4) as int) * 12 <= old(node)@.len(),
    ensures
        final(node)@.len() == old(node)@.len(),
        spec_le16(final(node)@, 4) == spec_le16(old(node)@, 4),
        spec_le16(final(node)@, 2) == spec_le16(old(node)@, 2) + 1,
{
    let n = le16(node, 2) as usize;
    let max = le16(node, 4) as usize;
    let _max = max;
    let _len = node.len();
    let mut pos: usize = 0;
    while pos < n
        invariant
            0 <= pos <= n,
            n < max && max <= 0xffffusize,
            12 + max * 12 <= node@.len(),
            node@.len() == old(node)@.len(),
            node@.len() <= usize::MAX,
            node@ == old(node)@,
        decreases n - pos,
    {
        if le32(node, 12 + pos * 12) > k {
            break;
        }
        pos += 1;
    }
    let mut j: usize = n;
    while j > pos
        invariant
            pos <= j <= n,
            n < max && max <= 0xffffusize,
            12 + max * 12 <= node@.len(),
            node@.len() == old(node)@.len(),
            node@.len() <= usize::MAX,
            forall|h: int| 0 <= h < 12 ==> #[trigger] node@[h] == old(node)@[h],
        decreases j - pos,
    {
        let dst = 12 + j * 12;
        let src = 12 + (j - 1) * 12;
        let mut c: usize = 0;
        while c < 12
            invariant
                0 <= c <= 12,
                pos < j <= n,
                n < max && max <= 0xffffusize,
                12 + max * 12 <= node@.len(),
                dst == 12 + j * 12,
                src == 12 + (j - 1) * 12,
                node@.len() == old(node)@.len(),
                node@.len() <= usize::MAX,
                forall|h: int| 0 <= h < 12 ==> #[trigger] node@[h] == old(node)@[h],
            decreases 12 - c,
        {
            node[dst + c] = node[src + c];
            c += 1;
        }
        j -= 1;
    }
    let e = 12 + pos * 12;
    proof {
        assert((b & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((b >> 32u64) & 0xffffu64) <= 0xffffu64)
            by (bit_vector);
    }
    put_le32(node, e, k);
    put_le32(node, e + 4, (b & 0xffff_ffffu64) as u32);
    put_le16(node, e + 8, ((b >> 32u64) & 0xffffu64) as u16);
    put_le16(node, e + 10, 0);
    put_le16(node, 2, (n + 1) as u16);
}

pub fn extent_split_node(node: &mut [u8], bs: usize) -> (new_node: Vec<u8>)
    requires
        1024 <= bs && bs <= 65536,
        old(node)@.len() == bs,
        spec_le16(old(node)@, 2) <= spec_le16(old(node)@, 4),
        12 + (spec_le16(old(node)@, 4) as int) * 12 <= bs,
    ensures
        final(node)@.len() == bs,
        new_node@.len() == bs,
        spec_le16(final(node)@, 4) == spec_le16(old(node)@, 4),
        spec_le16(new_node@, 4) == spec_le16(old(node)@, 4),
        spec_le16(final(node)@, 2) == spec_le16(old(node)@, 2) / 2u16,
        spec_le16(new_node@, 2) == spec_le16(old(node)@, 2) - (spec_le16(old(node)@, 2) / 2u16),
        (spec_le16(final(node)@, 2) as int) + (spec_le16(new_node@, 2) as int) == (spec_le16(old(node)@, 2) as int),
{
    let n = le16(node, 2) as usize;
    let half = n / 2;
    let right = n - half;
    let mut new = vec![0u8; bs];
    let mut i: usize = 0;
    while i < 12
        invariant
            0 <= i <= 12,
            new@.len() == bs,
            node@.len() == bs,
            bs >= 1024,
            forall|h: int| 0 <= h < i ==> #[trigger] new@[h] == node@[h],
        decreases 12 - i,
    {
        new[i] = node[i];
        i += 1;
    }
    put_le16(new.as_mut_slice(), 2, right as u16);
    let copy_len = right * 12;
    let src_off = 12 + half * 12;
    let mut k: usize = 0;
    while k < copy_len
        invariant
            0 <= k <= copy_len,
            copy_len == right * 12,
            src_off == 12 + half * 12,
            src_off + copy_len <= bs,
            12 + copy_len <= bs,
            new@.len() == bs,
            node@.len() == bs,
            spec_le16(new@, 2) == right as u16,
            spec_le16(new@, 4) == spec_le16(node@, 4),
        decreases copy_len - k,
    {
        new[12 + k] = node[src_off + k];
        k += 1;
    }
    put_le16(node, 2, half as u16);
    new
}

pub fn extent_tail_csum(inode_seed: u32, has_csum: bool, blk: &mut [u8]) -> (ok: bool)
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    if !has_csum {
        return true;
    }
    if blk.len() < 12 {
        return false;
    }
    let max = le16(blk, 4) as usize;
    let off = 12 + 12 * max;
    if off > blk.len() || blk.len() - off < 4 {
        return false;
    }
    let c = crc32c(inode_seed, &blk[..off]);
    put_le32(blk, off, c);
    true
}

pub fn extent_grow_root_buf(root: &[u8], bs: usize, cap: u16) -> (blk: Vec<u8>)
    requires
        root@.len() == 60,
        1024 <= bs && bs <= 65536,
    ensures
        blk@.len() == bs,
{
    let mut blk = vec![0u8; bs];
    let mut i: usize = 0;
    while i < 60
        invariant
            0 <= i <= 60,
            blk@.len() == bs,
            bs >= 1024,
            root@.len() == 60,
        decreases 60 - i,
    {
        blk[i] = root[i];
        i += 1;
    }
    put_le16(blk.as_mut_slice(), 4, cap);
    blk
}

pub fn extent_reset_root_for_grow(r: &mut [u8], depth: u16, nb: u64)
    requires
        old(r)@.len() == 60,
        depth < EXT4_MAX_EXTENT_DEPTH,
    ensures
        final(r)@.len() == 60,
        spec_le16(final(r)@, 0) == EXT4_EH_MAGIC,
        spec_le16(final(r)@, 2) == 1,
        spec_le16(final(r)@, 4) == 4,
        spec_le16(final(r)@, 6) == depth + 1,
{
    let mut i: usize = 0;
    while i < 60
        invariant
            0 <= i <= 60,
            r@.len() == 60,
        decreases 60 - i,
    {
        r[i] = 0;
        i += 1;
    }
    proof {
        assert((nb & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((nb >> 32u64) & 0xffffu64) <= 0xffffu64)
            by (bit_vector);
    }
    put_le16(r, 0, EXT_MAGIC);
    put_le16(r, 2, 1);
    put_le16(r, 4, 4);
    put_le16(r, 6, depth + 1);
    put_le32(r, 12, 0);
    put_le32(r, 16, (nb & 0xffff_ffffu64) as u32);
    put_le16(r, 20, ((nb >> 32u64) & 0xffffu64) as u16);
}



impl<D: Disk> Ext4<D> {
    // ---- extents ------------------------------------------------------------------------

    /// Physical block for logical block `lblk`, distinguishing holes vs. unwritten extents.
    pub(crate) fn map_extent(&mut self, ind: &Inode, lblk: u32) -> (res: Result<ExtentLookup>)
        requires
            old(self).wf(),
            ind.valid(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if !ind.uses_extents() {
            return Err(Error::Unsupported("indirect-block file"));
        }
        let r0 = ind.root();
        let hdr0 = match ExtentHeader::parse(r0) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if hdr0.depth == 0 {
            return Ok(extent_leaf_lookup(r0, &hdr0, lblk));
        }
        let first_child = match extent_index_bsearch(r0, &hdr0, lblk) {
            Some(b) => b,
            None => return Ok(ExtentLookup::Hole),
        };
        let mut expected_depth: u16 = hdr0.depth - 1;
        let mut node = match self.read_block(first_child) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        loop
            invariant
                self.wf(),
                self.spec_same_layout(old(self)),
                node@.len() == self.bs,
                expected_depth <= EXT4_MAX_EXTENT_DEPTH,
            decreases expected_depth,
        {
            let hdr = match ExtentHeader::parse(node.as_slice()) {
                Ok(h) => h,
                Err(e) => return Err(e),
            };
            if hdr.depth != expected_depth {
                return Err(Error::Corrupt("extent tree depth mismatch"));
            }
            if hdr.depth == 0 {
                return Ok(extent_leaf_lookup(node.as_slice(), &hdr, lblk));
            }
            let b = match extent_index_bsearch(node.as_slice(), &hdr, lblk) {
                Some(x) => x,
                None => return Ok(ExtentLookup::Hole),
            };
            expected_depth = hdr.depth - 1;
            node = match self.read_block(b) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
        }
    }

    /// Physical block for logical block `lblk`, and how many more follow it
    /// contiguously in the same extent. None for a hole or unwritten extent.
    pub(crate) fn map(&mut self, ind: &Inode, lblk: u32) -> (res: Result<Option<(u64, u32)>>)
        requires
            old(self).wf(),
            ind.valid(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        match self.map_extent(ind, lblk) {
            Ok(ExtentLookup::Mapped(p, rem)) => Ok(Some((p, rem))),
            Ok(ExtentLookup::Unwritten(_, _)) | Ok(ExtentLookup::Hole) => Ok(None),
            Err(e) => Err(e),
        }
    }


    pub(crate) fn ext_next_extent_after_depth(&mut self, node: &[u8], min_lblk: u32, max_depth: u16) -> (res: Result<Option<u32>>)
        requires
            old(self).wf(),
            max_depth <= EXT4_MAX_EXTENT_DEPTH,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
        decreases max_depth,
    {
        let hdr = match ExtentHeader::parse(node) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if hdr.depth > max_depth {
            return Err(Error::Corrupt("extent tree depth mismatch"));
        }
        if hdr.entries == 0 {
            return Ok(None);
        }
        if hdr.depth == 0 {
            let n = hdr.entries as usize;
            let mut found_leaf: Option<u32> = None;
            let mut i: usize = 0;
            while i < n
                invariant
                    0 <= i <= n,
                    n == hdr.entries as usize,
                    12 + n * 12 <= node@.len(),
                decreases n - i,
            {
                let start = le32(node, 12 + i * 12);
                if start >= min_lblk {
                    found_leaf = Some(start);
                    break;
                }
                i += 1;
            }
            return Ok(found_leaf);
        }
        let slot = extent_index_slot(node, &hdr, min_lblk);
        let n = hdr.entries as usize;
        let mut s = slot;
        while s < n
            invariant
                slot <= s <= n,
                n == hdr.entries as usize,
                12 + n * 12 <= node@.len(),
                max_depth <= EXT4_MAX_EXTENT_DEPTH,
                hdr.depth > 0 && hdr.depth <= max_depth,
                self.wf(),
                self.spec_same_layout(old(self)),
            decreases n - s,
        {
            let e = 12 + s * 12;
            let child = ((le16(node, e + 8) as u64) << 32u64) | (le32(node, e + 4) as u64);
            let child_buf = match self.read_block(child) {
                Ok(v) => v,
                Err(er) => return Err(er),
            };
            proof {
                assert(hdr.depth - 1u16 <= EXT4_MAX_EXTENT_DEPTH);
            }
            match self.ext_next_extent_after_depth(child_buf.as_slice(), min_lblk, hdr.depth - 1u16) {
                Ok(Some(found)) => return Ok(Some(found)),
                Ok(None) => {}
                Err(er) => return Err(er),
            }
            s += 1;
        }
        Ok(None)
    }

    /// Find the smallest logical block `start >= min_lblk` present in `node`'s subtree.
    pub(crate) fn ext_next_extent_after(&mut self, node: &[u8], min_lblk: u32) -> (res: Result<Option<u32>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        self.ext_next_extent_after_depth(node, min_lblk, EXT4_MAX_EXTENT_DEPTH)
    }

}

} // verus!
