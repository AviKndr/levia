// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure verified LeafExtent vector transforms (split, punch, zero, coalesce, insert).

use alloc::vec::Vec;
use crate::extent::ExtentHeader;
use crate::raw::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LeafExtent {
    pub start: u32,
    pub len: u32,
    pub pblk: u64,
    pub unwritten: bool,
}

pub open spec fn spec_valid_leaf_extent(e: LeafExtent) -> bool {
    e.len >= 1u32
        && (e.unwritten ==> e.len <= 32767u32)
        && (!e.unwritten ==> e.len <= 32768u32)
}

pub open spec fn spec_ext_vec_non_overlapping(s: Seq<LeafExtent>) -> bool {
    forall|i: int, j: int|
        0 <= i && i < j && j < s.len()
            ==> ((#[trigger] s[i]).start as int) + (s[i].len as int) <= ((#[trigger] s[j]).start as int)
                && s[i].start < s[j].start
}

pub open spec fn spec_ext_vec_all_valid(s: Seq<LeafExtent>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> spec_valid_leaf_extent(#[trigger] s[i])
}

pub open spec fn spec_ext_vec_covers(s: Seq<LeafExtent>, lblk: u32) -> bool {
    exists|i: int| 0 <= i < s.len()
        && (#[trigger] s[i]).start <= lblk
        && (lblk as int) < (s[i].start as int) + (s[i].len as int)
}

pub open spec fn spec_ext_disjoint_from_vec(v: Seq<LeafExtent>, item: LeafExtent) -> bool {
    forall|k: int| 0 <= k < v.len() ==>
        (item.start as int) + (item.len as int) <= ((#[trigger] v[k]).start as int)
        || ((v[k].start as int) + (v[k].len as int) <= (item.start as int))
}

pub fn extent_split_unwritten(ext: LeafExtent, write_start: u32, write_len: u32) -> (parts: Vec<LeafExtent>)
{
    if !ext.unwritten || ext.len == 0 || write_len == 0 {
        let mut out = Vec::new();
        out.push(ext);
        return out;
    }
    let e_start = ext.start as u64;
    let e_end = e_start + (ext.len as u64);
    let w_start = write_start as u64;
    let w_end = w_start + (write_len as u64);
    if w_end <= e_start || w_start >= e_end {
        let mut out = Vec::new();
        out.push(ext);
        return out;
    }
    let ov_start = if w_start > e_start { w_start } else { e_start };
    let ov_end = if w_end < e_end { w_end } else { e_end };
    let mut out = Vec::new();
    if ov_start > e_start {
        out.push(LeafExtent {
            start: ext.start,
            len: (ov_start - e_start) as u32,
            pblk: ext.pblk,
            unwritten: true,
        });
    }
    out.push(LeafExtent {
        start: ov_start as u32,
        len: (ov_end - ov_start) as u32,
        pblk: ext.pblk.saturating_add(ov_start - e_start),
        unwritten: false,
    });
    if ov_end < e_end {
        out.push(LeafExtent {
            start: ov_end as u32,
            len: (e_end - ov_end) as u32,
            pblk: ext.pblk.saturating_add(ov_end - e_start),
            unwritten: true,
        });
    }
    out
}

pub fn extent_punch_range(ext: LeafExtent, punch_start: u32, punch_len: u32) -> (res: (Vec<LeafExtent>, u64, u32))
{
    if ext.len == 0 || punch_len == 0 {
        let mut out = Vec::new();
        out.push(ext);
        return (out, 0u64, 0u32);
    }
    let e_start = ext.start as u64;
    let e_end = e_start + (ext.len as u64);
    let p_start = punch_start as u64;
    let p_end = p_start + (punch_len as u64);
    if p_end <= e_start || p_start >= e_end {
        let mut out = Vec::new();
        out.push(ext);
        return (out, 0u64, 0u32);
    }
    let ov_start = if p_start > e_start { p_start } else { e_start };
    let ov_end = if p_end < e_end { p_end } else { e_end };
    let mut keep = Vec::new();
    if ov_start > e_start {
        keep.push(LeafExtent {
            start: ext.start,
            len: (ov_start - e_start) as u32,
            pblk: ext.pblk,
            unwritten: ext.unwritten,
        });
    }
    if ov_end < e_end {
        keep.push(LeafExtent {
            start: ov_end as u32,
            len: (e_end - ov_end) as u32,
            pblk: ext.pblk.saturating_add(ov_end - e_start),
            unwritten: ext.unwritten,
        });
    }
    (keep, ext.pblk.saturating_add(ov_start - e_start), (ov_end - ov_start) as u32)
}

pub fn extent_zero_written_range(ext: LeafExtent, z_start: u32, z_len: u32) -> (parts: Vec<LeafExtent>)
{
    if ext.unwritten || ext.len == 0 || z_len == 0 || ext.len > 32768u32 {
        let mut out = Vec::new();
        out.push(ext);
        return out;
    }
    let e_start = ext.start as u64;
    let e_end = e_start + (ext.len as u64);
    let p_start = z_start as u64;
    let p_end = p_start + (z_len as u64);
    if p_end <= e_start || p_start >= e_end {
        let mut out = Vec::new();
        out.push(ext);
        return out;
    }
    let ov_start = if p_start > e_start { p_start } else { e_start };
    let ov_end = if p_end < e_end { p_end } else { e_end };
    let mut out = Vec::new();
    if ov_start > e_start {
        out.push(LeafExtent {
            start: ext.start,
            len: (ov_start - e_start) as u32,
            pblk: ext.pblk,
            unwritten: false,
        });
    }
    // Split middle if it ever exceeds 32767
    let mut cur = ov_start;
    while cur < ov_end
        invariant
            e_start <= ov_start <= cur <= ov_end <= e_end,
            e_end - e_start == ext.len as u64,
            ext.len <= 32768u32,
        decreases ov_end - cur,
    {
        let rem = ov_end - cur;
        let chunk = if rem > 32767u64 { 32767u64 } else { rem };
        out.push(LeafExtent {
            start: cur as u32,
            len: chunk as u32,
            pblk: ext.pblk.saturating_add(cur - e_start),
            unwritten: true,
        });
        cur += chunk;
    }
    if ov_end < e_end {
        out.push(LeafExtent {
            start: ov_end as u32,
            len: (e_end - ov_end) as u32,
            pblk: ext.pblk.saturating_add(ov_end - e_start),
            unwritten: false,
        });
    }
    out
}

pub fn extent_vec_coalesce(v: &[LeafExtent]) -> (out: Vec<LeafExtent>)
    ensures
        (spec_ext_vec_all_valid(v@) && spec_ext_vec_non_overlapping(v@)) ==> (
            spec_ext_vec_all_valid(out@)
            && spec_ext_vec_non_overlapping(out@)
            && (forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@, lblk) ==> spec_ext_vec_covers(out@, lblk))
        ),
{
    let ghost pre_ok = spec_ext_vec_all_valid(v@) && spec_ext_vec_non_overlapping(v@);
    let mut out: Vec<LeafExtent> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            pre_ok == (spec_ext_vec_all_valid(v@) && spec_ext_vec_non_overlapping(v@)),
            i == 0 ==> out@.len() == 0,
            pre_ok ==> (
                spec_ext_vec_all_valid(out@)
                && spec_ext_vec_non_overlapping(out@)
                && (i > 0 ==> out@.len() > 0)
                && (i > 0 && out@.len() > 0 ==>
                    (out@[out@.len() - 1].start as int) + (out@[out@.len() - 1].len as int)
                        == (v@[i - 1].start as int) + (v@[i - 1].len as int))
                && (forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@.subrange(0, i as int), lblk)
                    ==> spec_ext_vec_covers(out@, lblk))
            ),
        decreases v@.len() - i,
    {
        let e = v[i];
        let ghost old_out = out@;
        proof {
            if pre_ok {
                assert(spec_valid_leaf_extent(v@[i as int]));
                if i > 0 {
                    assert((v@[i - 1].start as int) + (v@[i - 1].len as int) <= (v@[i as int].start as int)
                        && v@[i - 1].start < v@[i as int].start);
                }
            }
        }
        if e.len > 0 {
            let n = out.len();
            if n > 0 {
                let prev = out[n - 1usize];
                let max_len: u32 = if prev.unwritten { 32767u32 } else { 32768u32 };
                if prev.unwritten == e.unwritten
                    && (prev.start as u64) + (prev.len as u64) == (e.start as u64)
                    && prev.pblk.checked_add(prev.len as u64) == Some(e.pblk)
                    && (prev.len as u64) + (e.len as u64) <= (max_len as u64)
                {
                    out[n - 1usize] = LeafExtent {
                        start: prev.start,
                        len: prev.len + e.len,
                        pblk: prev.pblk,
                        unwritten: prev.unwritten,
                    };
                } else {
                    out.push(e);
                }
            } else {
                out.push(e);
            }
        }
        proof {
            if pre_ok {
                if old_out.len() > 0 {
                    assert(i > 0);
                    assert((v@[i - 1].start as int) + (v@[i - 1].len as int) <= (e.start as int));
                    assert((old_out[old_out.len() - 1].start as int) + (old_out[old_out.len() - 1].len as int) <= (e.start as int));
                }
                assert forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@.subrange(0, (i as int) + 1), lblk)
                    implies spec_ext_vec_covers(out@, lblk)
                by {
                    let sub1 = v@.subrange(0, (i as int) + 1);
                    let k = choose|k: int| 0 <= k < sub1.len() && (#[trigger] sub1[k]).start <= lblk && (lblk as int) < (sub1[k].start as int) + (sub1[k].len as int);
                    if k < (i as int) {
                        assert(v@.subrange(0, i as int)[k] == sub1[k]);
                        assert(spec_ext_vec_covers(v@.subrange(0, i as int), lblk));
                        let p = choose|p: int| 0 <= p < old_out.len() && (#[trigger] old_out[p]).start <= lblk && (lblk as int) < (old_out[p].start as int) + (old_out[p].len as int);
                        assert(out@[p].start <= lblk && (lblk as int) < (out@[p].start as int) + (out@[p].len as int));
                    } else {
                        assert(sub1[k] == e);
                        let last_idx = (out@.len() - 1) as int;
                        assert(out@[last_idx].start <= lblk && (lblk as int) < (out@[last_idx].start as int) + (out@[last_idx].len as int));
                    }
                };
            }
        }
        i += 1;
    }
    proof {
        if pre_ok {
            assert(v@.subrange(0, v@.len() as int) =~= v@);
        }
    }
    out
}

#[verifier::rlimit(25)]
pub fn extent_vec_insert(v: &[LeafExtent], item: LeafExtent) -> (out: Vec<LeafExtent>)
    ensures
        (spec_ext_vec_all_valid(v@)
            && spec_ext_vec_non_overlapping(v@)
            && spec_valid_leaf_extent(item)
            && spec_ext_disjoint_from_vec(v@, item))
            ==> (
                spec_ext_vec_all_valid(out@)
                && spec_ext_vec_non_overlapping(out@)
                && spec_ext_vec_covers(out@, item.start)
                && (forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@, lblk) ==> spec_ext_vec_covers(out@, lblk))
            ),
{
    let ghost pre_ok =
        spec_ext_vec_all_valid(v@)
        && spec_ext_vec_non_overlapping(v@)
        && spec_valid_leaf_extent(item)
        && spec_ext_disjoint_from_vec(v@, item);
    let mut tmp: Vec<LeafExtent> = Vec::new();
    let mut inserted = false;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            pre_ok == (spec_ext_vec_all_valid(v@) && spec_ext_vec_non_overlapping(v@)
                && spec_valid_leaf_extent(item) && spec_ext_disjoint_from_vec(v@, item)),
            i == 0 ==> tmp@.len() == 0,
            pre_ok ==> spec_ext_vec_all_valid(tmp@),
            pre_ok ==> spec_ext_vec_non_overlapping(tmp@),
            pre_ok && i > 0 ==> (tmp@.len() > 0 && tmp@[tmp@.len() - 1] == v@[i - 1]),
            pre_ok && !inserted ==> tmp@.len() == i,
            pre_ok && !inserted ==> (forall|p: int| 0 <= p < (i as int) ==> (#[trigger] tmp@[p]) == v@[p] && v@[p].start <= item.start),
            pre_ok && inserted ==> spec_ext_vec_covers(tmp@, item.start),
            pre_ok && inserted ==> (forall|k: int| (i as int) <= k < v@.len() ==> item.start < (#[trigger] v@[k]).start),
            pre_ok ==> (forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@.subrange(0, i as int), lblk)
                ==> spec_ext_vec_covers(tmp@, lblk)),
        decreases v@.len() - i,
    {
        let ghost old_tmp = tmp@;
        proof {
            if pre_ok {
                assert(spec_valid_leaf_extent(v@[i as int]));
                assert((item.start as int) + (item.len as int) <= (v@[i as int].start as int)
                    || (v@[i as int].start as int) + (v@[i as int].len as int) <= (item.start as int));
                if i > 0 {
                    assert((v@[i - 1].start as int) + (v@[i - 1].len as int) <= (v@[i as int].start as int));
                    assert((item.start as int) + (item.len as int) <= (v@[i - 1].start as int)
                        || (v@[i - 1].start as int) + (v@[i - 1].len as int) <= (item.start as int));
                }
            }
        }
        if !inserted && v[i].start > item.start {
            proof {
                if pre_ok {
                    assert(item.start < v@[i as int].start);
                    if i > 0 {
                        assert(v@[i - 1].start <= item.start);
                        assert((v@[i - 1].start as int) + (v@[i - 1].len as int) <= (item.start as int));
                        assert forall|a: int| 0 <= a < (old_tmp.len() as int) - 1 implies
                            ((#[trigger] old_tmp[a]).start as int) + (old_tmp[a].len as int) <= (old_tmp[old_tmp.len() - 1].start as int)
                        by {
                            assert(old_tmp[a].start < old_tmp[old_tmp.len() - 1].start);
                        };
                    }
                    assert forall|k: int| (i as int) <= k && k < v@.len() implies item.start < (#[trigger] v@[k]).start by {
                        if k > (i as int) {
                            assert(v@[i as int].start < v@[k].start);
                        }
                    };
                }
            }
            tmp.push(item);
            inserted = true;
            proof {
                if pre_ok {
                    assert(tmp@[tmp@.len() - 1].start == item.start);
                    assert(spec_ext_vec_covers(tmp@, item.start));
                }
            }
        }
        let ghost mid_tmp = tmp@;
        proof {
            if pre_ok {
                if mid_tmp.len() > 0 {
                    let last = mid_tmp[mid_tmp.len() - 1];
                    assert(spec_valid_leaf_extent(last));
                    assert((last.start as int) + (last.len as int) <= (v@[i as int].start as int)) by {
                        if mid_tmp.len() == old_tmp.len() + 1 {
                            assert(last == item);
                            assert(item.start < v@[i as int].start);
                        } else {
                            assert(i > 0);
                            assert(last == v@[i - 1]);
                        }
                    };
                    assert forall|a: int| 0 <= a < (mid_tmp.len() as int) implies
                        ((#[trigger] mid_tmp[a]).start as int) + (mid_tmp[a].len as int) <= (v@[i as int].start as int)
                        && mid_tmp[a].start < v@[i as int].start
                    by {
                        if a < (mid_tmp.len() as int) - 1 {
                            assert((mid_tmp[a].start as int) + (mid_tmp[a].len as int) <= (last.start as int));
                        }
                    };
                }
            }
        }
        tmp.push(v[i]);
        proof {
            if pre_ok {
                if inserted {
                    let p = choose|p: int| 0 <= p < mid_tmp.len()
                        && (#[trigger] mid_tmp[p]).start <= item.start
                        && (item.start as int) < (mid_tmp[p].start as int) + (mid_tmp[p].len as int);
                    assert(tmp@[p] == mid_tmp[p]);
                    assert(spec_ext_vec_covers(tmp@, item.start));
                }
                assert forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@.subrange(0, (i as int) + 1), lblk)
                    implies spec_ext_vec_covers(tmp@, lblk)
                by {
                    let sub1 = v@.subrange(0, (i as int) + 1);
                    let k = choose|k: int| 0 <= k < sub1.len() && (#[trigger] sub1[k]).start <= lblk && (lblk as int) < (sub1[k].start as int) + (sub1[k].len as int);
                    if k < (i as int) {
                        assert(v@.subrange(0, i as int)[k] == sub1[k]);
                        assert(spec_ext_vec_covers(v@.subrange(0, i as int), lblk));
                        let p = choose|p: int| 0 <= p < old_tmp.len() && (#[trigger] old_tmp[p]).start <= lblk && (lblk as int) < (old_tmp[p].start as int) + (old_tmp[p].len as int);
                        assert(tmp@[p] == old_tmp[p]);
                    } else {
                        let last = (tmp@.len() - 1) as int;
                        assert(tmp@[last] == v@[i as int]);
                    }
                };
            }
        }
        i += 1;
    }
    if !inserted {
        let ghost pre_push = tmp@;
        proof {
            if pre_ok && v@.len() > 0 {
                let last_v = v@[v@.len() - 1];
                assert(last_v.start <= item.start);
                assert((item.start as int) + (item.len as int) <= (last_v.start as int)
                    || (last_v.start as int) + (last_v.len as int) <= (item.start as int));
                assert((last_v.start as int) + (last_v.len as int) <= (item.start as int));
            }
        }
        tmp.push(item);
        proof {
            if pre_ok {
                assert(tmp@[tmp@.len() - 1] == item);
                assert(spec_ext_vec_covers(tmp@, item.start));
                assert forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@, lblk)
                    implies spec_ext_vec_covers(tmp@, lblk)
                by {
                    assert(v@.subrange(0, v@.len() as int) =~= v@);
                    let p = choose|p: int| 0 <= p < pre_push.len() && (#[trigger] pre_push[p]).start <= lblk && (lblk as int) < (pre_push[p].start as int) + (pre_push[p].len as int);
                    assert(tmp@[p] == pre_push[p]);
                };
            }
        }
    } else {
        proof {
            if pre_ok {
                assert(v@.subrange(0, v@.len() as int) =~= v@);
            }
        }
    }
    let out = extent_vec_coalesce(&tmp);
    proof {
        if pre_ok {
            assert(spec_ext_vec_covers(tmp@, item.start));
            assert(spec_ext_vec_covers(out@, item.start));
            assert forall|lblk: u32| #[trigger] spec_ext_vec_covers(v@, lblk)
                implies spec_ext_vec_covers(out@, lblk)
            by {
                assert(spec_ext_vec_covers(tmp@, lblk));
            };
        }
    }
    out
}

pub fn extent_vec_apply_written(v: &[LeafExtent], w_start: u32, w_len: u32) -> (out: Vec<LeafExtent>)
{
    let mut tmp: Vec<LeafExtent> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        let parts = extent_split_unwritten(v[i], w_start, w_len);
        let mut j: usize = 0;
        while j < parts.len()
            invariant
                0 <= j <= parts@.len(),
            decreases parts@.len() - j,
        {
            tmp.push(parts[j]);
            j += 1;
        }
        i += 1;
    }
    extent_vec_coalesce(&tmp)
}

pub fn extent_vec_apply_punch(
    v: &[LeafExtent],
    p_start: u32,
    p_len: u32,
) -> (res: (Vec<LeafExtent>, Vec<(u64, u32)>))
{
    let mut tmp: Vec<LeafExtent> = Vec::new();
    let mut freed: Vec<(u64, u32)> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        let (keep, fp, flen) = extent_punch_range(v[i], p_start, p_len);
        if flen > 0 {
            freed.push((fp, flen));
        }
        let mut j: usize = 0;
        while j < keep.len()
            invariant
                0 <= j <= keep@.len(),
            decreases keep@.len() - j,
        {
            tmp.push(keep[j]);
            j += 1;
        }
        i += 1;
    }
    (extent_vec_coalesce(&tmp), freed)
}

pub fn extent_vec_apply_zero(v: &[LeafExtent], z_start: u32, z_len: u32) -> (out: Vec<LeafExtent>)
{
    let mut tmp: Vec<LeafExtent> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        let parts = extent_zero_written_range(v[i], z_start, z_len);
        let mut j: usize = 0;
        while j < parts.len()
            invariant
                0 <= j <= parts@.len(),
            decreases parts@.len() - j,
        {
            tmp.push(parts[j]);
            j += 1;
        }
        i += 1;
    }
    extent_vec_coalesce(&tmp)
}

pub fn extent_leaf_parse_all(node: &[u8]) -> (res: Result<Vec<LeafExtent>>)
{
    let hdr = match ExtentHeader::parse(node) {
        Ok(h) => h,
        Err(e) => return Err(e),
    };
    if hdr.depth != 0 {
        return Err(Error::Corrupt("expected leaf extent node"));
    }
    let n = hdr.entries as usize;
    let mut out: Vec<LeafExtent> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == hdr.entries as usize,
            12 + n * 12 <= node@.len(),
        decreases n - i,
    {
        let e = 12 + i * 12;
        let start = le32(node, e);
        let raw = le16(node, e + 4) as u32;
        if raw == 0 {
            return Err(Error::Corrupt("zero-length extent"));
        }
        let unwritten = raw > 32768u32;
        let len = if unwritten { raw - 32768u32 } else { raw };
        let p_hi = le16(node, e + 6) as u64;
        let p_lo = le32(node, e + 8) as u64;
        let pblk = (p_hi << 32u64) | p_lo;
        out.push(LeafExtent {
            start,
            len,
            pblk,
            unwritten,
        });
        i += 1;
    }
    Ok(out)
}

pub fn extent_leaf_write_all(node: &mut [u8], exts: &[LeafExtent]) -> (ok: bool)
    requires
        old(node)@.len() >= 12,
        spec_le16(old(node)@, 4) <= 0xffffu16,
        12 + (spec_le16(old(node)@, 4) as int) * 12 <= old(node)@.len(),
    ensures
        final(node)@.len() == old(node)@.len(),
        spec_le16(final(node)@, 4) == spec_le16(old(node)@, 4),
{
    let max = le16(node, 4) as usize;
    if exts.len() > max {
        return false;
    }
    let mut i: usize = 0;
    while i < exts.len()
        invariant
            0 <= i <= exts@.len() <= max,
            max <= 65535usize,
            12 + max * 12 <= node@.len(),
            node@.len() == old(node)@.len(),
            node@[4] == old(node)@[4],
            node@[5] == old(node)@[5],
        decreases exts@.len() - i,
    {
        let ext = exts[i];
        if ext.len == 0 || (ext.unwritten && ext.len > 32767u32) || (!ext.unwritten && ext.len > 32768u32) {
            return false;
        }
        let raw_len: u32 = if ext.unwritten { 32768u32 + ext.len } else { ext.len };
        let e = 12 + i * 12;
        let pb = ext.pblk;
        proof {
            assert((pb & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((pb >> 32u64) & 0xffffu64) <= 0xffffu64)
                by (bit_vector);
        }
        put_le32(node, e, ext.start);
        put_le16(node, e + 4, raw_len as u16);
        put_le16(node, e + 6, ((pb >> 32u64) & 0xffffu64) as u16);
        put_le32(node, e + 8, (pb & 0xffff_ffffu64) as u32);
        i += 1;
    }
    let mut z = 12 + exts.len() * 12;
    let z_end = 12 + max * 12;
    while z < z_end
        invariant
            12 + exts@.len() * 12 <= z <= z_end <= node@.len(),
            node@.len() == old(node)@.len(),
            node@[4] == old(node)@[4],
            node@[5] == old(node)@[5],
        decreases z_end - z,
    {
        node[z] = 0;
        z += 1;
    }
    put_le16(node, 2, exts.len() as u16);
    true
}


pub(crate) enum LeafTransformOp {
    Insert(LeafExtent),
    ApplyWritten { start: u32, len: u32 },
    ApplyPunch { start: u32, len: u32 },
    ApplyZero { start: u32, len: u32 },
}

pub(crate) fn apply_leaf_transform_op(old_exts: &[LeafExtent], op: LeafTransformOp) -> (Vec<LeafExtent>, Vec<(u64, u32)>) {
    match op {
        LeafTransformOp::Insert(ext) => (extent_vec_insert(old_exts, ext), Vec::new()),
        LeafTransformOp::ApplyWritten { start, len } => (extent_vec_apply_written(old_exts, start, len), Vec::new()),
        LeafTransformOp::ApplyPunch { start, len } => extent_vec_apply_punch(old_exts, start, len),
        LeafTransformOp::ApplyZero { start, len } => (extent_vec_apply_zero(old_exts, start, len), Vec::new()),
    }
}


pub(crate) fn leaf_extents_eq(a: &[LeafExtent], b: &[LeafExtent]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    {
        if a[i].start != b[i].start || a[i].len != b[i].len || a[i].pblk != b[i].pblk || a[i].unwritten != b[i].unwritten {
            return false;
        }
        i += 1;
    }
    true
}


} // verus!
