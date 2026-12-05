// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified directory block entry insertion and removal.

use crate::dirblock::{dirblock_csum_write_ex, parse_dir_entry, rec_len_for, slices_eq};
#[cfg(verus_keep_ghost)]
use crate::dirblock::{
    lemma_dirblock_reaches_step, lemma_dirblock_splice, lemma_dirblock_subrange_eq,
    lemma_dirblock_tail_extends, lemma_dirblock_tail_subrange_eq, lemma_rec_len_aligned_le,
    spec_dirblock_csum_tail, spec_dirblock_lookup_from, spec_dirblock_reaches,
    spec_dirblock_usable, spec_dirblock_valid_from, spec_rec_len_for, spec_valid_dir_entry,
};
use crate::raw::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub fn dirblock_try_insert(
    blk: &mut [u8],
    bs: usize,
    seed: u32,
    has_csum: bool,
    name: &[u8],
    ino: u32,
    ftype: u8,
) -> (inserted: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk)@.len(),
        name@.len() <= 255,
    ensures
        final(blk)@.len() == old(blk)@.len(),
        (inserted
            && ino != 0u32
            && 1 <= name@.len()
            && spec_dirblock_valid_from(old(blk)@, 0, spec_dirblock_usable(bs as int, has_csum))
            && (has_csum ==> spec_dirblock_csum_tail(old(blk)@, bs as int))
            && spec_dirblock_lookup_from(old(blk)@, 0, spec_dirblock_usable(bs as int, has_csum), name@).is_none())
            ==> (
                spec_dirblock_valid_from(final(blk)@, 0, bs as int)
                && (has_csum ==> spec_dirblock_csum_tail(final(blk)@, bs as int))
                && spec_dirblock_lookup_from(final(blk)@, 0, bs as int, name@) == Some(ino)
            ),
{
    dirblock_try_insert_ex(blk, bs, seed, has_csum, true, name, ino, ftype)
}

pub fn dirblock_try_insert_ex(
    blk: &mut [u8],
    bs: usize,
    seed: u32,
    has_csum: bool,
    write_csum: bool,
    name: &[u8],
    ino: u32,
    ftype: u8,
) -> (inserted: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk)@.len(),
        name@.len() <= 255,
    ensures
        final(blk)@.len() == old(blk)@.len(),
        (inserted
            && ino != 0u32
            && 1 <= name@.len()
            && spec_dirblock_valid_from(old(blk)@, 0, spec_dirblock_usable(bs as int, has_csum))
            && (has_csum ==> spec_dirblock_csum_tail(old(blk)@, bs as int))
            && spec_dirblock_lookup_from(old(blk)@, 0, spec_dirblock_usable(bs as int, has_csum), name@).is_none())
            ==> (
                spec_dirblock_valid_from(final(blk)@, 0, bs as int)
                && (has_csum ==> spec_dirblock_csum_tail(final(blk)@, bs as int))
                && spec_dirblock_lookup_from(final(blk)@, 0, bs as int, name@) == Some(ino)
            ),
{
    let ghost usable: int = spec_dirblock_usable(bs as int, has_csum);
    let ghost orig = blk@;
    let ghost pre_ok =
        ino != 0u32
        && 1 <= name@.len()
        && spec_dirblock_valid_from(orig, 0, usable)
        && (has_csum ==> spec_dirblock_csum_tail(orig, bs as int))
        && spec_dirblock_lookup_from(orig, 0, usable, name@).is_none();
    let need = rec_len_for(name.len());
    let mut o: usize = 0;
    let mut found: Option<(usize, u32, usize, usize, usize)> = None;
    while o <= bs && bs - o >= 8
        invariant_except_break
            found.is_none(),
        invariant
            1024 <= bs && bs <= 65536,
            bs <= blk@.len(),
            blk@.len() == old(blk)@.len(),
            blk@ == orig,
            usable == spec_dirblock_usable(bs as int, has_csum),
            o <= bs,
            name@.len() <= 255,
            need == spec_rec_len_for(name@.len() as int),
            need >= 8 + name@.len(),
            (need % 4) == 0,
            pre_ok ==> (
                ino != 0u32
                && 1 <= name@.len()
                && spec_dirblock_valid_from(orig, 0, usable)
                && (has_csum ==> spec_dirblock_csum_tail(orig, bs as int))
                && spec_dirblock_lookup_from(orig, 0, usable, name@).is_none()
                && ((has_csum && o == bs) || (
                    o <= usable
                    && spec_dirblock_valid_from(orig, o as int, usable)
                    && spec_dirblock_reaches(orig, 0, o as int)
                    && spec_dirblock_lookup_from(orig, o as int, usable, name@).is_none()
                ))
            ),
        ensures
            found.is_some() ==> ({
                let (fo, f_ino, f_rl, f_nl, f_used) = found.unwrap();
                fo + 8 <= bs
                && f_rl >= 8 && f_rl <= bs - fo && f_rl <= 65535
                && (f_rl % 4) == 0
                && (f_ino == 0u32 ==> f_used == 0usize)
                && (f_ino != 0u32 ==> (8 + f_nl <= f_used && f_used <= f_rl && (f_used % 4) == 0))
                && f_rl - f_used >= need
                && (pre_ok ==> (
                    fo < usable
                    && f_ino == spec_le32(orig, fo as int)
                    && f_rl == spec_le16(orig, fo + 4) as int
                    && f_nl == orig[fo + 6] as int
                    && spec_dirblock_valid_from(orig, fo as int, usable)
                    && spec_dirblock_reaches(orig, 0, fo as int)
                    && spec_dirblock_lookup_from(orig, fo as int, usable, name@).is_none()
                ))
            }),
        decreases bs - o,
    {
        let Some(e) = parse_dir_entry(blk, o, bs) else { break; };
        if e.ino == 0 && e.file_type == 0xde && e.name_len == 0 && e.rec_len == 12 {
            proof {
                if pre_ok && o < usable {
                    lemma_dirblock_reaches_step(orig, 0, o as int, e.rec_len as int, usable);
                }
            }
            o += e.rec_len;
            continue;
        }
        let used = if e.ino == 0 {
            0usize
        } else {
            proof {
                lemma_rec_len_aligned_le(e.name_len, e.rec_len);
            }
            rec_len_for(e.name_len)
        };
        if e.rec_len - used >= need {
            proof {
                if pre_ok {
                    assert(o < usable) by {
                        if o == usable && has_csum {
                            assert(e.ino == 0 && e.file_type == 0xde && e.name_len == 0 && e.rec_len == 12);
                            assert(false);
                        }
                    };
                }
            }
            found = Some((o, e.ino, e.rec_len, e.name_len, used));
            break;
        }
        proof {
            if pre_ok && o < usable {
                lemma_dirblock_reaches_step(orig, 0, o as int, e.rec_len as int, usable);
            }
        }
        o += e.rec_len;
    }
    match found {
        None => false,
        Some((fo, f_ino, f_rl, f_nl, f_used)) => {
            dirblock_write_entry_at(blk, bs, seed, has_csum, write_csum, fo, f_ino, f_rl, f_nl, f_used, name, ino, ftype);
            true
        }
    }
}

fn dirblock_write_entry_at(
    blk: &mut [u8],
    bs: usize,
    seed: u32,
    has_csum: bool,
    write_csum: bool,
    o: usize,
    e_ino: u32,
    e_rl: usize,
    e_nl: usize,
    used: usize,
    name: &[u8],
    ino: u32,
    ftype: u8,
)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk)@.len(),
        name@.len() <= 255,
        o + 8 <= bs,
        e_rl >= 8 && e_rl <= bs - o && e_rl <= 65535,
        (e_rl % 4) == 0,
        e_ino == 0u32 ==> used == 0usize,
        e_ino != 0u32 ==> (8 + e_nl <= used && used <= e_rl && (used % 4) == 0),
        e_rl - used >= spec_rec_len_for(name@.len() as int),
        spec_rec_len_for(name@.len() as int) >= 8 + name@.len(),
        (spec_rec_len_for(name@.len() as int) % 4) == 0,
    ensures
        final(blk)@.len() == old(blk)@.len(),
        (ino != 0u32
            && 1 <= name@.len()
            && o < spec_dirblock_usable(bs as int, has_csum)
            && e_ino == spec_le32(old(blk)@, o as int)
            && e_rl == spec_le16(old(blk)@, o + 4) as int
            && e_nl == old(blk)@[o + 6] as int
            && spec_dirblock_valid_from(old(blk)@, 0, spec_dirblock_usable(bs as int, has_csum))
            && spec_dirblock_valid_from(old(blk)@, o as int, spec_dirblock_usable(bs as int, has_csum))
            && spec_dirblock_reaches(old(blk)@, 0, o as int)
            && spec_dirblock_lookup_from(old(blk)@, 0, spec_dirblock_usable(bs as int, has_csum), name@).is_none()
            && spec_dirblock_lookup_from(old(blk)@, o as int, spec_dirblock_usable(bs as int, has_csum), name@).is_none()
            && (has_csum ==> spec_dirblock_csum_tail(old(blk)@, bs as int)))
            ==> (
                spec_dirblock_valid_from(final(blk)@, 0, bs as int)
                && (has_csum ==> spec_dirblock_csum_tail(final(blk)@, bs as int))
                && spec_dirblock_lookup_from(final(blk)@, 0, bs as int, name@) == Some(ino)
            ),
{
    let ghost usable: int = spec_dirblock_usable(bs as int, has_csum);
    let ghost orig = blk@;
    let ghost pre_ok =
        ino != 0u32
        && 1 <= name@.len()
        && o < usable
        && e_ino == spec_le32(orig, o as int)
        && e_rl == spec_le16(orig, o + 4) as int
        && e_nl == orig[o + 6] as int
        && spec_dirblock_valid_from(orig, 0, usable)
        && spec_dirblock_valid_from(orig, o as int, usable)
        && spec_dirblock_reaches(orig, 0, o as int)
        && spec_dirblock_lookup_from(orig, 0, usable, name@).is_none()
        && spec_dirblock_lookup_from(orig, o as int, usable, name@).is_none()
        && (has_csum ==> spec_dirblock_csum_tail(orig, bs as int));
    let _ = e_nl;
    let at = if e_ino == 0 {
        o
    } else {
        put_le16(blk, o + 4, used as u16);
        o + used
    };
    let ghost after_split = blk@;
    let len = if e_ino == 0 { e_rl } else { e_rl - used };
    put_le32(blk, at, ino);
    let ghost after_ino = blk@;
    put_le16(blk, at + 4, len as u16);
    let ghost after_len = blk@;
    blk[at + 6] = name.len() as u8;
    blk[at + 7] = ftype;
    let ghost pre_name_copy = blk@;
    let mut k: usize = 0;
    while k < name.len()
        invariant
            0 <= k <= name@.len(),
            at + 8 + name@.len() <= bs,
            bs <= blk@.len(),
            blk@.len() == old(blk)@.len(),
            pre_name_copy.len() == old(blk)@.len(),
            forall|q: int| 0 <= q < blk@.len() && (q < at + 8 || q >= at + 8 + name@.len()) ==> #[trigger] blk@[q] == pre_name_copy[q],
            forall|q: int| 0 <= q < k ==> blk@[at + 8 + q] == #[trigger] name@[q],
        decreases name@.len() - k,
    {
        blk[at + 8 + k] = name[k];
        k += 1;
    }
    let ghost post_insert = blk@;
    dirblock_csum_write_ex(seed, bs, has_csum, write_csum, blk);
    proof {
        if pre_ok {
            assert(len <= e_rl <= 65535);
            assert(at + len == o + e_rl);
            assert(o + e_rl <= usable);
            assert(at + 8 + name@.len() <= o + e_rl <= usable);
            assert(post_insert.subrange(0, o as int) =~= orig.subrange(0, o as int));
            assert(post_insert.subrange(o + e_rl, usable) =~= orig.subrange(o + e_rl, usable));
            lemma_dirblock_tail_subrange_eq(orig, post_insert, o + e_rl, usable, name@);
            assert(spec_dirblock_valid_from(post_insert, at + len, usable));
            assert(spec_dirblock_lookup_from(post_insert, at + len, usable, name@).is_none());
            assert(post_insert[at as int] == after_ino[at as int]
                && post_insert[at + 1] == after_ino[at + 1]
                && post_insert[at + 2] == after_ino[at + 2]
                && post_insert[at + 3] == after_ino[at + 3]);
            assert(spec_le32(post_insert, at as int) == ino);
            assert(post_insert[at + 4] == after_len[at + 4]
                && post_insert[at + 5] == after_len[at + 5]);
            assert(spec_le16(post_insert, at + 4) == len as u16);
            assert(post_insert[at + 6] == name@.len() as u8);
            assert forall|q: int| 0 <= q < (name@.len() as int) implies
                post_insert.subrange(at + 8, at + 8 + (name@.len() as int))[q] == #[trigger] name@[q]
            by {
                assert(post_insert[at + 8 + q] == name@[q]);
            };
            assert(post_insert.subrange(at + 8, at + 8 + (name@.len() as int)) =~= name@);
            assert((len % 4) == 0 && len >= 8 + name@.len());
            assert(spec_dirblock_valid_from(post_insert, at as int, usable));
            assert(spec_dirblock_lookup_from(post_insert, at as int, usable, name@) == Some(ino));
            if e_ino != 0u32 {
                assert(used >= 8 + e_nl && (used % 4) == 0);
                assert(post_insert[o as int] == orig[o as int]
                    && post_insert[o + 1] == orig[o + 1]
                    && post_insert[o + 2] == orig[o + 2]
                    && post_insert[o + 3] == orig[o + 3]);
                assert(spec_le32(post_insert, o as int) == e_ino);
                assert(post_insert[o + 4] == after_split[o + 4]
                    && post_insert[o + 5] == after_split[o + 5]);
                assert(spec_le16(post_insert, o + 4) == used as u16);
                assert(post_insert[o + 6] == orig[o + 6] && post_insert[o + 6] == e_nl);
                assert(post_insert.subrange(o + 8, o + 8 + e_nl) =~= orig.subrange(o + 8, o + 8 + e_nl));
                assert(!(e_nl == name@.len() && orig.subrange(o + 8, o + 8 + e_nl) == name@));
                assert(spec_dirblock_valid_from(post_insert, o as int, usable));
                assert(spec_dirblock_lookup_from(post_insert, o as int, usable, name@) == Some(ino));
            }
            lemma_dirblock_splice(orig, post_insert, 0, o as int, usable, name@, ino);
            lemma_dirblock_subrange_eq(post_insert, blk@, 0, usable, name@);
            if has_csum {
                lemma_dirblock_tail_extends(blk@, 0, bs as int, name@);
            }
        }
    }
}

pub fn dirblock_try_remove(
    blk: &mut [u8],
    bs: usize,
    seed: u32,
    has_csum: bool,
    name: &[u8],
) -> (removed: Option<u32>)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    dirblock_try_remove_ex(blk, bs, seed, has_csum, true, name)
}

pub fn dirblock_try_remove_ex(
    blk: &mut [u8],
    bs: usize,
    seed: u32,
    has_csum: bool,
    write_csum: bool,
    name: &[u8],
) -> (removed: Option<u32>)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    let mut o: usize = 0;
    let mut prev: Option<(usize, usize)> = None;
    while o <= bs && bs - o >= 8
        invariant
            1024 <= bs && bs <= 65536,
            bs <= blk@.len(),
            blk@.len() == old(blk)@.len(),
            o <= bs,
            prev.is_some() ==> (prev.unwrap().0 + 8 <= bs && prev.unwrap().0 + prev.unwrap().1 <= o),
        decreases bs - o,
    {
        let Some(e) = parse_dir_entry(blk, o, bs) else { break; };
        if e.ino != 0 && e.name_len == name.len() && slices_eq(blk, o + 8, name) {
            match prev {
                None => {
                    put_le32(blk, o, 0);
                }
                Some((po, prl)) => {
                    if prl + e.rec_len <= (u16::MAX as usize) {
                        put_le16(blk, po + 4, (prl + e.rec_len) as u16);
                    } else {
                        put_le32(blk, o, 0);
                    }
                }
            }
            dirblock_csum_write_ex(seed, bs, has_csum, write_csum, blk);
            return Some(e.ino);
        }
        prev = Some((o, e.rec_len));
        o += e.rec_len;
    }
    None
}

} // verus!
