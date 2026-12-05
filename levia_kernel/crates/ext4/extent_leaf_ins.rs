// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Leaf extent insertion into an extent tree leaf node.

#[cfg(verus_keep_ghost)]
use crate::extent::{
    spec_leaf_covers, spec_leaf_len, spec_leaf_non_overlapping, spec_leaf_pblk,
    spec_leaf_raw_len, spec_leaf_sorted, spec_leaf_start, spec_leaf_uninit,
};
use crate::raw::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub fn extent_leaf_insert(node: &mut [u8], lblk: u32, pblk: u64) -> (ok: bool)
    requires
        old(node)@.len() >= 12,
        spec_le16(old(node)@, 2) <= spec_le16(old(node)@, 4),
        12 + (spec_le16(old(node)@, 4) as int) * 12 <= old(node)@.len(),
    ensures
        final(node)@.len() == old(node)@.len(),
        spec_le16(final(node)@, 4) == spec_le16(old(node)@, 4),
        spec_le16(final(node)@, 2) <= spec_le16(final(node)@, 4),
        ok ==> (spec_le16(final(node)@, 2) == spec_le16(old(node)@, 2) || spec_le16(final(node)@, 2) == spec_le16(old(node)@, 2) + 1),
        (ok
            && spec_leaf_non_overlapping(old(node)@, spec_le16(old(node)@, 2) as int)
            && (forall|idx: int| 0 <= idx < (spec_le16(old(node)@, 2) as int) ==> #[trigger] spec_leaf_len(old(node)@, idx) >= 1u32)
            && (forall|idx: int| 0 <= idx < (spec_le16(old(node)@, 2) as int) ==> !#[trigger] spec_leaf_covers(old(node)@, idx, lblk)))
            ==> (
                spec_leaf_non_overlapping(final(node)@, spec_le16(final(node)@, 2) as int)
                && (forall|idx: int| 0 <= idx < (spec_le16(final(node)@, 2) as int) ==> #[trigger] spec_leaf_len(final(node)@, idx) >= 1u32)
                && (exists|idx: int| 0 <= idx < (spec_le16(final(node)@, 2) as int) && #[trigger] spec_leaf_covers(final(node)@, idx, lblk))
            ),
{
    let n = le16(node, 2) as usize;
    let max = le16(node, 4) as usize;
    let _max = max;
    let _len = node.len();
    let ghost pre_valid =
        spec_leaf_non_overlapping(old(node)@, n as int)
        && (forall|idx: int| 0 <= idx < (n as int) ==> #[trigger] spec_leaf_len(old(node)@, idx) >= 1u32)
        && (forall|idx: int| 0 <= idx < (n as int) ==> !#[trigger] spec_leaf_covers(old(node)@, idx, lblk));
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n <= max && max <= 0xffffusize,
            12 + max * 12 <= node@.len(),
            node@.len() == old(node)@.len(),
            node@.len() <= usize::MAX,
            node@ == old(node)@,
            spec_le16(node@, 2) == (n as u16),
            spec_le16(node@, 4) == (max as u16),
            pre_valid == (
                spec_leaf_non_overlapping(old(node)@, n as int)
                && (forall|idx: int| 0 <= idx < (n as int) ==> #[trigger] spec_leaf_len(old(node)@, idx) >= 1u32)
                && (forall|idx: int| 0 <= idx < (n as int) ==> !#[trigger] spec_leaf_covers(old(node)@, idx, lblk))
            ),
        decreases n - i,
    {
        let e = 12 + i * 12;
        let start = le32(node, e);
        let len = le16(node, e + 4) as u32;
        let p_hi = le16(node, e + 6) as u64;
        let p_lo = le32(node, e + 8) as u64;
        let p = (p_hi << 32u64) | p_lo;
        proof {
            assert(p <= 0xffff_ffff_ffffu64) by (bit_vector)
                requires
                    p == ((p_hi << 32u64) | p_lo),
                    p_hi <= 0xffffu64,
                    p_lo <= 0xffff_ffffu64;
        }
        if len < 32768u32 && (start as u64) + (len as u64) == (lblk as u64) && p + (len as u64) == pblk {
            let next_starts_here = i + 1 < n && le32(node, e + 12) == lblk;
            if !next_starts_here {
                put_le16(node, e + 4, (len + 1u32) as u16);
                proof {
                    if pre_valid {
                        assert(spec_leaf_start(node@, i as int) == start);
                        assert(spec_leaf_raw_len(node@, i as int) == (len + 1u32) as u16);
                        assert(spec_leaf_len(node@, i as int) == (len + 1u32));
                        assert(spec_leaf_covers(node@, i as int, lblk));
                        assert forall|idx: int| 0 <= idx < (n as int) && idx != (i as int) implies
                            spec_leaf_start(node@, idx) == spec_leaf_start(old(node)@, idx)
                            && spec_leaf_len(node@, idx) == spec_leaf_len(old(node)@, idx)
                        by {
                            let off = 12 + idx * 12;
                            assert(node@[off] == old(node)@[off] && node@[off + 1] == old(node)@[off + 1]
                                && node@[off + 2] == old(node)@[off + 2] && node@[off + 3] == old(node)@[off + 3]
                                && node@[off + 4] == old(node)@[off + 4] && node@[off + 5] == old(node)@[off + 5]);
                        };
                        if i + 1 < n {
                            assert(spec_leaf_start(old(node)@, (i + 1) as int) != lblk);
                            assert(spec_leaf_start(old(node)@, i as int) + spec_leaf_len(old(node)@, i as int)
                                <= spec_leaf_start(old(node)@, (i + 1) as int));
                            assert(spec_leaf_len(old(node)@, i as int) == len);
                        }
                        assert forall|a: int, b: int| 0 <= a && a < b && b < (n as int) implies
                            (spec_leaf_start(node@, a) as int) + (spec_leaf_len(node@, a) as int)
                                <= (#[trigger] spec_leaf_start(node@, b) as int)
                            && (#[trigger] spec_leaf_start(node@, a)) < spec_leaf_start(node@, b)
                        by {
                            if a == (i as int) && b > (i as int) + 1 {
                                assert((spec_leaf_start(node@, (i + 1) as int) as int) + (spec_leaf_len(node@, (i + 1) as int) as int)
                                    <= (spec_leaf_start(node@, b) as int));
                                assert(spec_leaf_len(node@, (i + 1) as int) >= 1u32);
                            }
                        };
                    }
                }
                return true;
            }
        }
        i += 1;
    }
    if n >= max {
        return false;
    }
    extent_leaf_insert_at(node, lblk, pblk, n, max);
    true
}

fn extent_leaf_insert_at(node: &mut [u8], lblk: u32, pblk: u64, n: usize, max: usize)
    requires
        old(node)@.len() >= 12,
        n == spec_le16(old(node)@, 2) as usize,
        max == spec_le16(old(node)@, 4) as usize,
        n < max && max <= 0xffffusize,
        12 + max * 12 <= old(node)@.len(),
    ensures
        final(node)@.len() == old(node)@.len(),
        spec_le16(final(node)@, 4) == spec_le16(old(node)@, 4),
        spec_le16(final(node)@, 2) == spec_le16(old(node)@, 2) + 1,
        (spec_leaf_non_overlapping(old(node)@, n as int)
            && (forall|idx: int| 0 <= idx < (n as int) ==> #[trigger] spec_leaf_len(old(node)@, idx) >= 1u32)
            && (forall|idx: int| 0 <= idx < (n as int) ==> !#[trigger] spec_leaf_covers(old(node)@, idx, lblk)))
            ==> (
                spec_leaf_non_overlapping(final(node)@, (n + 1) as int)
                && (forall|idx: int| 0 <= idx < ((n + 1) as int) ==> #[trigger] spec_leaf_len(final(node)@, idx) >= 1u32)
                && (exists|idx: int| 0 <= idx < ((n + 1) as int) && #[trigger] spec_leaf_covers(final(node)@, idx, lblk))
            ),
{
    let _len = node.len();
    let _ = max;
    let ghost pre_valid =
        spec_leaf_non_overlapping(old(node)@, n as int)
        && (forall|idx: int| 0 <= idx < (n as int) ==> #[trigger] spec_leaf_len(old(node)@, idx) >= 1u32)
        && (forall|idx: int| 0 <= idx < (n as int) ==> !#[trigger] spec_leaf_covers(old(node)@, idx, lblk));
    let mut pos: usize = 0;
    while pos < n
        invariant
            0 <= pos <= n,
            n < max && max <= 0xffffusize,
            12 + max * 12 <= node@.len(),
            node@.len() == old(node)@.len(),
            node@.len() <= usize::MAX,
            node@ == old(node)@,
            forall|p: int| 0 <= p < (pos as int) ==> (#[trigger] spec_leaf_start(old(node)@, p)) <= lblk,
        ensures
            0 <= pos <= n,
            pos < n ==> spec_leaf_start(old(node)@, pos as int) > lblk,
            forall|p: int| 0 <= p < (pos as int) ==> (#[trigger] spec_leaf_start(old(node)@, p)) <= lblk,
        decreases n - pos,
    {
        if le32(node, 12 + pos * 12) > lblk {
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
            forall|q: int| 12 <= q && q < 12 + (j as int) * 12 ==> #[trigger] node@[q] == old(node)@[q],
            forall|q: int| 12 + ((j as int) + 1) * 12 <= q && q < 12 + ((n as int) + 1) * 12 ==> #[trigger] node@[q] == old(node)@[q - 12],
        decreases j - pos,
    {
        let dst = 12 + j * 12;
        let src = 12 + (j - 1) * 12;
        let mut k: usize = 0;
        let ghost pre_k = node@;
        while k < 12
            invariant
                0 <= k <= 12,
                pos < j <= n,
                n < max && max <= 0xffffusize,
                12 + max * 12 <= node@.len(),
                dst == 12 + j * 12,
                src == 12 + (j - 1) * 12,
                node@.len() == old(node)@.len(),
                pre_k.len() == old(node)@.len(),
                node@.len() <= usize::MAX,
                forall|h: int| 0 <= h < 12 ==> #[trigger] node@[h] == old(node)@[h],
                forall|q: int| 12 <= q && q < 12 + (j as int) * 12 ==> #[trigger] node@[q] == old(node)@[q],
                forall|q: int| 12 + ((j as int) + 1) * 12 <= q && q < 12 + ((n as int) + 1) * 12 ==> #[trigger] node@[q] == old(node)@[q - 12],
                forall|m: int| 0 <= m < (k as int) ==> #[trigger] node@[dst + m] == old(node)@[src + m],
            decreases 12 - k,
        {
            node[dst + k] = node[src + k];
            k += 1;
        }
        proof {
            assert forall|q: int| 12 + (j as int) * 12 <= q && q < 12 + ((n as int) + 1) * 12 implies
                #[trigger] node@[q] == old(node)@[q - 12]
            by {
                if q < 12 + ((j as int) + 1) * 12 {
                    let m = q - (dst as int);
                    assert(0 <= m < 12);
                    assert(node@[dst + m] == old(node)@[src + m]);
                }
            };
        }
        j -= 1;
    }
    let ghost post_shift = node@;
    let e = 12 + pos * 12;
    proof {
        assert((pblk & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((pblk >> 32u64) & 0xffffu64) <= 0xffffu64)
            by (bit_vector);
    }
    put_le32(node, e, lblk);
    let ghost s0 = node@;
    put_le16(node, e + 4, 1);
    let ghost s1 = node@;
    put_le16(node, e + 6, ((pblk >> 32u64) & 0xffffu64) as u16);
    put_le32(node, e + 8, (pblk & 0xffff_ffffu64) as u32);
    let ghost s2 = node@;
    put_le16(node, 2, (n + 1) as u16);
    proof {
        if pre_valid {
            assert forall|q: int| 12 <= q && q < 12 + (pos as int) * 12 implies #[trigger] node@[q] == old(node)@[q] by {
                assert(post_shift[q] == old(node)@[q]);
            };
            assert forall|q: int| 12 + ((pos as int) + 1) * 12 <= q && q < 12 + ((n as int) + 1) * 12 implies
                #[trigger] node@[q] == old(node)@[q - 12]
            by {
                assert(post_shift[q] == old(node)@[q - 12]);
            };
            assert(node@[e as int] == s0[e as int] && node@[e + 1] == s0[e + 1]
                && node@[e + 2] == s0[e + 2] && node@[e + 3] == s0[e + 3]);
            assert(spec_leaf_start(node@, pos as int) == lblk);
            assert(node@[e + 4] == s1[e + 4] && node@[e + 5] == s1[e + 5]);
            assert(spec_leaf_raw_len(node@, pos as int) == 1u16);
            assert(spec_leaf_len(node@, pos as int) == 1u32);
            assert(spec_leaf_covers(node@, pos as int, lblk));
            assert forall|idx: int| 0 <= idx && idx < (pos as int) implies
                spec_leaf_start(node@, idx) == spec_leaf_start(old(node)@, idx)
                && spec_leaf_len(node@, idx) == spec_leaf_len(old(node)@, idx)
            by {
                let off = 12 + idx * 12;
                assert(node@[off] == old(node)@[off] && node@[off + 1] == old(node)@[off + 1]
                    && node@[off + 2] == old(node)@[off + 2] && node@[off + 3] == old(node)@[off + 3]
                    && node@[off + 4] == old(node)@[off + 4] && node@[off + 5] == old(node)@[off + 5]);
            };
            assert forall|idx: int| (pos as int) < idx && idx <= (n as int) implies
                spec_leaf_start(node@, idx) == spec_leaf_start(old(node)@, idx - 1)
                && spec_leaf_len(node@, idx) == spec_leaf_len(old(node)@, idx - 1)
            by {
                let off = 12 + idx * 12;
                assert(node@[off] == old(node)@[off - 12] && node@[off + 1] == old(node)@[off - 11]
                    && node@[off + 2] == old(node)@[off - 10] && node@[off + 3] == old(node)@[off - 9]
                    && node@[off + 4] == old(node)@[off - 8] && node@[off + 5] == old(node)@[off - 7]);
            };
            assert forall|idx: int| 0 <= idx && idx < ((n + 1) as int) implies #[trigger] spec_leaf_len(node@, idx) >= 1u32 by {};
            assert forall|a: int, b: int| 0 <= a && a < b && b < ((n + 1) as int) implies
                (spec_leaf_start(node@, a) as int) + (spec_leaf_len(node@, a) as int)
                    <= (#[trigger] spec_leaf_start(node@, b) as int)
                && (#[trigger] spec_leaf_start(node@, a)) < spec_leaf_start(node@, b)
            by {
                if b < (pos as int) {
                } else if b == (pos as int) {
                    assert(spec_leaf_start(old(node)@, a) <= lblk);
                    assert(!spec_leaf_covers(old(node)@, a, lblk));
                    assert(spec_leaf_len(old(node)@, a) >= 1u32);
                } else if a < (pos as int) && b > (pos as int) {
                    assert(a < b - 1);
                } else if a == (pos as int) {
                    assert(spec_leaf_start(old(node)@, pos as int) > lblk);
                    if b - 1 > (pos as int) {
                        assert((spec_leaf_start(old(node)@, pos as int) as int) < (spec_leaf_start(old(node)@, b - 1) as int));
                    }
                } else {
                    assert((pos as int) <= a - 1 && a - 1 < b - 1);
                }
            };
        }
    }
}

} // verus!
