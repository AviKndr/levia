// SPDX-License-Identifier: Apache-2.0
//! Verified allocation bitmap scanning, setting, clearing, and block-group masking helpers.

use crate::raw::{Error, Result};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub open spec fn spec_bitmap_bit(bm: Seq<u8>, bit: int) -> bool {
    bit >= 0 && (bit / 8) < bm.len() && (((bm[bit / 8] >> ((bit % 8) as u8)) & 1u8) != 0u8)
}

fn bitmap_bit_is_free(bm: &[u8], bit: usize) -> (free: bool)
    requires
        bit / 8usize < bm@.len(),
    ensures
        free <==> !spec_bitmap_bit(bm@, bit as int),
{
    let byte = bm[bit / 8usize];
    let shift = (bit % 8usize) as u8;
    ((byte >> shift) & 1u8) == 0u8
}

fn scan_bitmap_window(
    bm: &[u8],
    win_start: usize,
    win_end: usize,
    run_limit: usize,
    want: usize,
) -> (res: Option<(usize, usize)>)
    requires
        win_start <= win_end <= run_limit,
        run_limit <= bm@.len() * 8usize,
        want >= 1,
    ensures
        res.is_some() ==> ({
            let (p, len) = res.unwrap();
            len >= 1 && len <= want && p >= win_start && p < win_end && p + len <= run_limit
                && (forall|j: int| 0 <= j < len ==> !#[trigger] spec_bitmap_bit(bm@, p + j))
        }),
{
    let mut best_pos: usize = 0;
    let mut best_len: usize = 0;
    let mut i = win_start;
    while i < win_end
        invariant
            win_start <= i <= win_end <= run_limit,
            run_limit <= bm@.len() * 8usize,
            want >= 1,
            best_len > 0 ==> (
                best_len < want
                && best_pos >= win_start
                && best_pos < win_end
                && best_pos + best_len <= run_limit
                && (forall|j: int| 0 <= j < best_len ==> !#[trigger] spec_bitmap_bit(bm@, best_pos + j))
            ),
        decreases win_end - i,
    {
        if bitmap_bit_is_free(bm, i) {
            let max_here = if want < run_limit - i { want } else { run_limit - i };
            let mut run: usize = 1;
            while run < max_here && bitmap_bit_is_free(bm, i + run)
                invariant
                    win_start <= i < win_end <= run_limit,
                    run_limit <= bm@.len() * 8usize,
                    1 <= run <= max_here,
                    max_here <= want && i + max_here <= run_limit,
                    forall|j: int| 0 <= j < run ==> !#[trigger] spec_bitmap_bit(bm@, i + j),
                decreases max_here - run,
            {
                let cur_bit = i + run;
                if (cur_bit & 7usize) == 0usize && max_here - run >= 8usize {
                    let byte_idx = cur_bit >> 3usize;
                    proof {
                        assert((cur_bit & 7usize) == 0usize ==> (cur_bit % 8usize == 0usize && (cur_bit >> 3usize) == cur_bit / 8usize)) by (bit_vector);
                    }
                    if bm[byte_idx] == 0u8 {
                        proof {
                            assert forall|b: int| 0 <= b < 8 implies !#[trigger] spec_bitmap_bit(bm@, cur_bit + b) by {
                                let s = (b % 8) as u8;
                                assert((cur_bit + b) / 8 == (cur_bit / 8) && (cur_bit + b) % 8 == b) by (nonlinear_arith)
                                    requires (cur_bit as int) % 8 == 0, 0 <= b < 8;
                                assert(((0u8 >> s) & 1u8) == 0u8) by (bit_vector)
                                    requires s < 8u8;
                            };
                            assert forall|j: int| 0 <= j < run + 8 implies !#[trigger] spec_bitmap_bit(bm@, i + j) by {
                                if j >= run as int {
                                    let b = j - (run as int);
                                    assert(0 <= b < 8);
                                    assert(cur_bit + b == i + j);
                                }
                            };
                        }
                        run += 8usize;
                        continue;
                    }
                }
                run += 1;
            }
            if run >= want {
                return Some((i, want));
            }
            if run > best_len {
                best_pos = i;
                best_len = run;
            }
            if run < win_end - i {
                i += run;
            } else {
                i = win_end;
            }
        } else {
            let byte_idx = i >> 3usize;
            if (i & 7usize) == 0usize && byte_idx < bm.len() && bm[byte_idx] == 0xffu8 {
                let rem = win_end - i;
                i += if rem >= 8usize { 8usize } else { rem };
            } else {
                i += 1usize;
            }
        }
    }
    if best_len > 0 {
        Some((best_pos, best_len))
    } else {
        None
    }
}

pub fn bitmap_find_contig_run(bm: &[u8], start: usize, limit: usize, want: usize) -> (res: Option<(usize, usize)>)
    requires
        limit <= bm@.len() * 8usize,
        start <= limit,
        want >= 1,
    ensures
        res.is_some() ==> ({
            let (p, len) = res.unwrap();
            len >= 1 && len <= want && p < limit && p + len <= limit
                && (forall|j: int| 0 <= j < len ==> !#[trigger] spec_bitmap_bit(bm@, p + j))
        }),
{
    let mut best_pos: usize = 0;
    let mut best_len: usize = 0;
    if let Some((p, l)) = scan_bitmap_window(bm, start, limit, limit, want) {
        if l >= want {
            return Some((p, want));
        }
        best_pos = p;
        best_len = l;
    }
    if start > 0 {
        if let Some((p2, l2)) = scan_bitmap_window(bm, 0, start, limit, want) {
            if l2 >= want || l2 > best_len {
                return Some((p2, if l2 >= want { want } else { l2 }));
            }
        }
    }
    if best_len > 0 {
        Some((best_pos, best_len))
    } else {
        None
    }
}

pub fn bitmap_set_range(bm: &mut [u8], bit: usize, count: usize)
    requires
        old(bm)@.len() <= 0x1000_0000usize,
        bit + count <= old(bm)@.len() * 8usize,
    ensures
        final(bm)@.len() == old(bm)@.len(),
{
    let mut k: usize = 0;
    while k < count
        invariant
            0 <= k <= count,
            bm@.len() <= 0x1000_0000usize,
            bit + count <= bm@.len() * 8usize,
            bm@.len() == old(bm)@.len(),
        decreases count - k,
    {
        let idx = bit + k;
        if (idx & 7usize) == 0usize && count - k >= 8usize {
            let byte_idx = idx >> 3usize;
            proof {
                assert((idx >> 3usize) == idx / 8usize) by (bit_vector);
            }
            bm[byte_idx] = 0xffu8;
            k += 8usize;
            continue;
        }
        let byte_idx = idx / 8usize;
        let mask = 1u8 << ((idx % 8usize) as u8);
        bm[byte_idx] = bm[byte_idx] | mask;
        k += 1;
    }
}

pub fn bitmap_clear_range(bm: &mut [u8], bit: usize, count: usize) -> (res: Result<()>)
    requires
        old(bm)@.len() <= 0x1000_0000usize,
        bit + count <= old(bm)@.len() * 8usize,
    ensures
        final(bm)@.len() == old(bm)@.len(),
{
    let mut c: usize = 0;
    while c < count
        invariant
            0 <= c <= count,
            bm@.len() <= 0x1000_0000usize,
            bit + count <= bm@.len() * 8usize,
            bm@.len() == old(bm)@.len(),
        decreases count - c,
    {
        if bitmap_bit_is_free(bm, bit + c) {
            return Err(Error::Corrupt("freeing a free block"));
        }
        c += 1;
    }
    let mut k: usize = 0;
    while k < count
        invariant
            0 <= k <= count,
            bm@.len() <= 0x1000_0000usize,
            bit + count <= bm@.len() * 8usize,
            bm@.len() == old(bm)@.len(),
        decreases count - k,
    {
        let idx = bit + k;
        let byte_idx = idx / 8usize;
        let mask = !(1u8 << ((idx % 8usize) as u8));
        bm[byte_idx] = bm[byte_idx] & mask;
        k += 1;
    }
    Ok(())
}


pub(crate) fn mark_blk_if_in_bg(bm: &mut [u8], base: u64, limit: usize, blk: u64)
    requires
        limit <= old(bm)@.len() * 8usize,
        old(bm)@.len() <= 65536usize,
        base + (limit as u64) <= u64::MAX,
    ensures
        final(bm)@.len() == old(bm)@.len(),
        forall|b: int| 0 <= b < limit && spec_bitmap_bit(old(bm)@, b) ==> #[trigger] spec_bitmap_bit(final(bm)@, b),
        base <= blk && blk < base + (limit as u64) ==> spec_bitmap_bit(final(bm)@, (blk - base) as int),
{
    if blk >= base && blk < base + (limit as u64) {
        let bit = (blk - base) as usize;
        let idx = bit / 8usize;
        let sh = (bit % 8usize) as u8;
        let mask = 1u8 << sh;
        let old_b = bm[idx];
        bm[idx] = old_b | mask;
        proof {
            let new_b = bm@[idx as int];
            assert((((old_b | (1u8 << sh)) >> sh) & 1u8) != 0u8) by (bit_vector)
                requires sh < 8u8, new_b == (old_b | (1u8 << sh));
            assert forall|b: int| 0 <= b < limit && spec_bitmap_bit(old(bm)@, b) implies #[trigger] spec_bitmap_bit(bm@, b) by {
                if b / 8 == idx as int {
                    let s2 = (b % 8) as u8;
                    assert((((old_b >> s2) & 1u8) != 0u8) ==> ((((old_b | (1u8 << sh)) >> s2) & 1u8) != 0u8))
                        by (bit_vector)
                        requires s2 < 8u8, sh < 8u8;
                }
            };
        }
    }
}


} // verus!
