// SPDX-License-Identifier: Apache-2.0
//! Verified directory block parsing, lookup, entry insertion/removal, initialization, and link helpers.

use alloc::vec;
use alloc::vec::Vec;
use crate::crc32c::crc32c;
use crate::raw::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- Directory entries & block operations -------------------------------------

pub open spec fn spec_rec_len_for(name_len: int) -> int {
    (((8 + name_len + 3) / 4) * 4)
}

pub fn rec_len_for(name_len: usize) -> (rl: usize)
    requires
        name_len <= 255,
    ensures
        rl >= 8,
        rl >= 8 + name_len,
        rl < 8 + name_len + 4,
        rl % 4 == 0,
        rl <= 264,
        rl == spec_rec_len_for(name_len as int),
{
    let n64 = name_len as u64;
    let r64 = (8u64 + n64 + 3u64) & !3u64;
    proof {
        assert(
            r64 >= 8u64
                && r64 >= ((8u64 + n64) as u64)
                && r64 < ((8u64 + n64 + 4u64) as u64)
                && (r64 % 4u64) == 0u64
                && r64 <= 264u64
        ) by (bit_vector)
            requires
                n64 <= 255u64,
                r64 == ((((8u64 + n64 + 3u64) as u64)) & !3u64);
        assert((r64 as int) == (((8 + (n64 as int) + 3) / 4) * 4)) by (nonlinear_arith)
            requires
                r64 >= 8 + n64 && r64 < 8 + n64 + 4 && (r64 % 4) == 0;
    }
    r64 as usize
}

pub proof fn lemma_rec_len_aligned_le(name_len: usize, rl: usize)
    requires
        name_len <= 255,
        (rl % 4) == 0,
        8 + name_len <= rl,
    ensures
        spec_rec_len_for(name_len as int) <= rl,
{
    let n = name_len as int;
    let r = spec_rec_len_for(n);
    assert(r >= 8 + n && r < 8 + n + 4 && (r % 4) == 0) by (nonlinear_arith)
        requires
            0 <= n && n <= 255,
            r == ((8 + n + 3) / 4) * 4;
    assert(r <= rl) by (nonlinear_arith)
        requires
            r < 8 + n + 4,
            8 + n <= rl,
            (r % 4) == 0,
            (rl % 4) == 0;
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RawDirEntry {
    pub offset: usize,
    pub ino: u32,
    pub rec_len: usize,
    pub name_len: usize,
    pub file_type: u8,
}

pub open spec fn spec_valid_dir_entry(e: RawDirEntry, bs: int) -> bool {
    e.offset + 8 <= bs
        && e.rec_len >= 8
        && e.rec_len <= u16::MAX as usize
        && (e.rec_len % 4) == 0
        && e.offset + e.rec_len <= bs
        && e.name_len <= 255
        && (e.ino != 0 ==> (8 + e.name_len <= e.rec_len && e.offset + 8 + e.name_len <= bs))
}

pub fn parse_dir_entry(blk: &[u8], off: usize, bs: usize) -> (res: Option<RawDirEntry>)
    requires
        bs <= blk@.len(),
        off <= bs,
    ensures
        res.is_some() ==> ({
            let e = res.unwrap();
            e.offset == off
                && spec_valid_dir_entry(e, bs as int)
                && e.ino == spec_le32(blk@, off as int)
                && e.rec_len == spec_le16(blk@, off + 4) as usize
                && e.name_len == blk@[off + 6] as usize
                && e.file_type == blk@[off + 7]
        }),
        res.is_none() ==> (
            bs - off < 8
                || (spec_le16(blk@, off + 4) as int) < 8
                || ((spec_le16(blk@, off + 4) as int) % 4) != 0
                || (spec_le16(blk@, off + 4) as int) > bs - off
                || (spec_le32(blk@, off as int) != 0u32 && 8 + (blk@[off + 6] as int) > (spec_le16(blk@, off + 4) as int))
        ),
{
    if bs - off < 8 {
        return None;
    }
    let _len = blk.len();
    let ino = le32(blk, off);
    let rl = le16(blk, off + 4) as usize;
    if rl < 8 || (rl % 4) != 0 || rl > bs - off {
        return None;
    }
    let nl = blk[off + 6] as usize;
    let ft = blk[off + 7];
    if ino != 0 && 8 + nl > rl {
        return None;
    }
    Some(RawDirEntry { offset: off, ino, rec_len: rl, name_len: nl, file_type: ft })
}

pub fn dirblock_entries(blk: &[u8], bs: usize) -> (out: Vec<RawDirEntry>)
    requires
        bs <= blk@.len(),
    ensures
        forall|i: int| 0 <= i < out@.len() ==> spec_valid_dir_entry(#[trigger] out@[i], bs as int),
{
    let mut out = Vec::new();
    let mut o: usize = 0;
    while o <= bs && bs - o >= 8
        invariant
            bs <= blk@.len(),
            o <= bs,
            forall|i: int| 0 <= i < out@.len() ==> spec_valid_dir_entry(#[trigger] out@[i], bs as int),
        decreases bs - o,
    {
        match parse_dir_entry(blk, o, bs) {
            Some(e) => {
                out.push(e);
                o += e.rec_len;
            }
            None => break,
        }
    }
    out
}

pub fn slices_eq(a: &[u8], a_off: usize, b: &[u8]) -> (eq: bool)
    requires
        a_off + b@.len() <= a@.len(),
    ensures
        eq <==> (forall|i: int| 0 <= i < b@.len() ==> a@[a_off + i] == #[trigger] b@[i]),
{
    let _alen = a.len();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            a_off + b@.len() <= a@.len(),
            a@.len() <= usize::MAX,
            forall|k: int| 0 <= k < i ==> a@[a_off + k] == #[trigger] b@[k],
        decreases b@.len() - i,
    {
        if a[a_off + i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub open spec fn spec_dirblock_usable(bs: int, has_csum: bool) -> int {
    if has_csum { bs - 12 } else { bs }
}

pub open spec fn spec_dirblock_csum_tail(s: Seq<u8>, bs: int) -> bool {
    bs >= 1024 && s.len() >= bs
        && spec_le32(s, bs - 12) == 0u32
        && spec_le16(s, bs - 12 + 4) == 12u16
        && s[bs - 12 + 6] == 0u8
        && s[bs - 12 + 7] == 0xdeu8
}

pub open spec fn spec_dirblock_valid_from(s: Seq<u8>, o: int, end: int) -> bool
    decreases (if end >= o { end - o } else { 0 }),
{
    if o == end {
        true
    } else if o < 0 || o + 8 > end || end > s.len() {
        false
    } else {
        let ino = spec_le32(s, o);
        let rl = spec_le16(s, o + 4) as int;
        let nl = s[o + 6] as int;
        rl >= 8 && (rl % 4) == 0 && o + rl <= end
            && (ino != 0u32 ==> 8 + nl <= rl)
            && spec_dirblock_valid_from(s, o + rl, end)
    }
}

pub open spec fn spec_dirblock_reaches(s: Seq<u8>, pos: int, target: int) -> bool
    decreases (if target >= pos { target - pos } else { 0 }),
{
    if pos == target {
        true
    } else if pos < 0 || pos + 8 > target || target > s.len() {
        false
    } else {
        let ino = spec_le32(s, pos);
        let rl = spec_le16(s, pos + 4) as int;
        let nl = s[pos + 6] as int;
        rl >= 8 && (rl % 4) == 0 && pos + rl <= target
            && (ino != 0u32 ==> 8 + nl <= rl)
            && spec_dirblock_reaches(s, pos + rl, target)
    }
}

pub open spec fn spec_dirblock_lookup_from(s: Seq<u8>, o: int, end: int, name: Seq<u8>) -> Option<u32>
    decreases (if end >= o { end - o } else { 0 }),
{
    if o < 0 || o + 8 > end || end > s.len() {
        None
    } else {
        let ino = spec_le32(s, o);
        let rl = spec_le16(s, o + 4) as int;
        let nl = s[o + 6] as int;
        if rl < 8 || (rl % 4) != 0 || o + rl > end || (ino != 0u32 && 8 + nl > rl) {
            None
        } else if ino != 0u32 && nl == name.len() && s.subrange(o + 8, o + 8 + nl) == name {
            Some(ino)
        } else {
            spec_dirblock_lookup_from(s, o + rl, end, name)
        }
    }
}

pub(crate) proof fn lemma_dirblock_subrange_eq(s1: Seq<u8>, s2: Seq<u8>, o: int, end: int, name: Seq<u8>)
    requires
        0 <= o <= end <= s1.len(),
        end <= s2.len(),
        s2.subrange(0, end) == s1.subrange(0, end),
    ensures
        spec_dirblock_valid_from(s2, o, end) == spec_dirblock_valid_from(s1, o, end),
        spec_dirblock_lookup_from(s2, o, end, name) == spec_dirblock_lookup_from(s1, o, end, name),
    decreases (if end >= o { end - o } else { 0 }),
{
    if o < end && o + 8 <= end {
        assert forall|k: int| o <= k && k < end implies s2[k] == s1[k] by {
            assert(s2[k] == s2.subrange(0, end)[k]);
            assert(s1[k] == s1.subrange(0, end)[k]);
            assert(s2.subrange(0, end)[k] == s1.subrange(0, end)[k]);
        };
        let ino = spec_le32(s1, o);
        let rl = spec_le16(s1, o + 4) as int;
        let nl = s1[o + 6] as int;
        if rl >= 8 && (rl % 4) == 0 && o + rl <= end && (ino == 0u32 || 8 + nl <= rl) {
            if ino != 0u32 && nl == name.len() {
                assert(s2.subrange(o + 8, o + 8 + nl) =~= s1.subrange(o + 8, o + 8 + nl));
            }
            lemma_dirblock_subrange_eq(s1, s2, o + rl, end, name);
        }
    }
}

pub(crate) proof fn lemma_dirblock_tail_subrange_eq(s1: Seq<u8>, s2: Seq<u8>, o: int, end: int, name: Seq<u8>)
    requires
        0 <= o <= end <= s1.len(),
        end <= s2.len(),
        s2.subrange(o, end) == s1.subrange(o, end),
    ensures
        spec_dirblock_valid_from(s2, o, end) == spec_dirblock_valid_from(s1, o, end),
        spec_dirblock_lookup_from(s2, o, end, name) == spec_dirblock_lookup_from(s1, o, end, name),
    decreases (if end >= o { end - o } else { 0 }),
{
    if o < end && o + 8 <= end {
        assert forall|k: int| o <= k && k < end implies s2[k] == s1[k] by {
            assert(s2[k] == s2.subrange(o, end)[k - o]);
            assert(s1[k] == s1.subrange(o, end)[k - o]);
            assert(s2.subrange(o, end)[k - o] == s1.subrange(o, end)[k - o]);
        };
        let ino = spec_le32(s1, o);
        let rl = spec_le16(s1, o + 4) as int;
        let nl = s1[o + 6] as int;
        if rl >= 8 && (rl % 4) == 0 && o + rl <= end && (ino == 0u32 || 8 + nl <= rl) {
            if ino != 0u32 && nl == name.len() {
                assert(s2.subrange(o + 8, o + 8 + nl) =~= s1.subrange(o + 8, o + 8 + nl));
            }
            assert(s2.subrange(o + rl, end) =~= s1.subrange(o + rl, end));
            lemma_dirblock_tail_subrange_eq(s1, s2, o + rl, end, name);
        }
    }
}

pub(crate) proof fn lemma_dirblock_tail_extends(s: Seq<u8>, o: int, bs: int, name: Seq<u8>)
    requires
        bs >= 1024,
        0 <= o <= bs - 12,
        spec_dirblock_valid_from(s, o, bs - 12),
        spec_dirblock_csum_tail(s, bs),
    ensures
        spec_dirblock_valid_from(s, o, bs),
        spec_dirblock_lookup_from(s, o, bs, name) == spec_dirblock_lookup_from(s, o, bs - 12, name),
    decreases (if (bs - 12) >= o { (bs - 12) - o } else { 0 }),
{
    if o == bs - 12 {
        assert(spec_dirblock_valid_from(s, bs, bs));
        assert(spec_dirblock_lookup_from(s, bs, bs, name) is None);
    } else {
        let rl = spec_le16(s, o + 4) as int;
        lemma_dirblock_tail_extends(s, o + rl, bs, name);
    }
}

pub(crate) proof fn lemma_dirblock_reaches_step(s: Seq<u8>, pos: int, o: int, rl: int, end: int)
    requires
        0 <= pos <= o <= end <= s.len(),
        spec_dirblock_reaches(s, pos, o),
        spec_dirblock_valid_from(s, o, end),
        o + 8 <= end,
        rl == spec_le16(s, o + 4) as int,
        o + rl <= end,
        rl >= 8,
        (rl % 4) == 0,
        spec_le32(s, o) != 0u32 ==> 8 + (s[o + 6] as int) <= rl,
    ensures
        spec_dirblock_reaches(s, pos, o + rl),
    decreases (if o >= pos { o - pos } else { 0 }),
{
    if pos == o {
        assert(spec_dirblock_reaches(s, o + rl, o + rl));
    } else {
        let rl_p = spec_le16(s, pos + 4) as int;
        lemma_dirblock_reaches_step(s, pos + rl_p, o, rl, end);
    }
}

pub(crate) proof fn lemma_dirblock_splice(
    s1: Seq<u8>,
    s2: Seq<u8>,
    pos: int,
    o: int,
    end: int,
    name: Seq<u8>,
    ino: u32,
)
    requires
        0 <= pos <= o <= end <= s1.len(),
        end <= s2.len(),
        s2.subrange(0, o) == s1.subrange(0, o),
        spec_dirblock_reaches(s1, pos, o),
        spec_dirblock_valid_from(s1, pos, end),
        spec_dirblock_lookup_from(s1, pos, end, name).is_none(),
        spec_dirblock_valid_from(s2, o, end),
        spec_dirblock_lookup_from(s2, o, end, name) == Some(ino),
    ensures
        spec_dirblock_valid_from(s2, pos, end),
        spec_dirblock_lookup_from(s2, pos, end, name) == Some(ino),
    decreases (if o >= pos { o - pos } else { 0 }),
{
    if pos < o {
        let rl = spec_le16(s1, pos + 4) as int;
        let e_ino = spec_le32(s1, pos);
        let nl = s1[pos + 6] as int;
        assert forall|k: int| pos <= k && k < pos + rl implies s2[k] == s1[k] by {
            assert(s2[k] == s2.subrange(0, o)[k]);
            assert(s1[k] == s1.subrange(0, o)[k]);
            assert(s2.subrange(0, o)[k] == s1.subrange(0, o)[k]);
        };
        if e_ino != 0u32 && nl == name.len() {
            assert(s2.subrange(pos + 8, pos + 8 + nl) =~= s1.subrange(pos + 8, pos + 8 + nl));
        }
        lemma_dirblock_splice(s1, s2, pos + rl, o, end, name, ino);
    }
}

pub fn dirblock_lookup(blk: &[u8], bs: usize, name: &[u8]) -> (res: Option<u32>)
    requires
        bs <= blk@.len(),
    ensures
        res.is_some() ==> res.unwrap() != 0,
        res == spec_dirblock_lookup_from(blk@, 0, bs as int, name@),
{
    let mut o: usize = 0;
    while o <= bs && bs - o >= 8
        invariant
            bs <= blk@.len(),
            o <= bs,
            spec_dirblock_lookup_from(blk@, 0, bs as int, name@) == spec_dirblock_lookup_from(blk@, o as int, bs as int, name@),
        decreases bs - o,
    {
        let Some(e) = parse_dir_entry(blk, o, bs) else {
            proof {
                assert(spec_dirblock_lookup_from(blk@, 0, bs as int, name@).is_none());
            }
            return None;
        };
        if e.ino != 0 && e.name_len == name.len() && slices_eq(blk, o + 8, name) {
            proof {
                assert(blk@.subrange(o + 8, o + 8 + e.name_len) =~= name@);
            }
            return Some(e.ino);
        }
        proof {
            if e.ino != 0 && e.name_len == name.len() {
                assert(!(blk@.subrange(o + 8, o + 8 + e.name_len) =~= name@));
            }
        }
        o += e.rec_len;
    }
    None
}

pub fn dirblock_lookup_casefold(blk: &[u8], bs: usize, name: &[u8]) -> (res: Option<u32>)
    requires
        bs <= blk@.len(),
    ensures
        res.is_some() ==> res.unwrap() != 0,
{
    let mut o: usize = 0;
    while o <= bs && bs - o >= 8
        invariant
            bs <= blk@.len(),
            o <= bs,
        decreases bs - o,
    {
        let Some(e) = parse_dir_entry(blk, o, bs) else {
            return None;
        };
        if e.ino != 0 && e.name_len == name.len() {
            let mut k: usize = 0;
            let mut eq = true;
            while k < e.name_len
                invariant
                    0usize <= k <= e.name_len == name@.len(),
                    o + 8 + e.name_len <= bs <= blk@.len(),
                decreases e.name_len - k,
            {
                let a = blk[o + 8 + k];
                let b = name[k];
                let al = if a >= b'A' && a <= b'Z' { a + 32 } else { a };
                let bl = if b >= b'A' && b <= b'Z' { b + 32 } else { b };
                if al != bl {
                    eq = false;
                    break;
                }
                k += 1;
            }
            if eq {
                return Some(e.ino);
            }
        }
        o += e.rec_len;
    }
    None
}

pub fn dirblock_find_child(blk: &[u8], bs: usize, child: u32) -> (res: Option<(usize, usize)>)
    requires
        bs <= blk@.len(),
        child != 0,
    ensures
        res.is_some() ==> ({
            let (s, e) = res.unwrap();
            s < e && e <= bs && e <= blk@.len()
        }),
{
    let mut o: usize = 0;
    while o <= bs && bs - o >= 8
        invariant
            bs <= blk@.len(),
            o <= bs,
            child != 0,
        decreases bs - o,
    {
        let Some(e) = parse_dir_entry(blk, o, bs) else { break; };
        if e.ino == child && e.name_len > 0 {
            let ns = o + 8;
            let ne = ns + e.name_len;
            let is_dot = e.name_len == 1 && blk[ns] == b'.';
            let is_dotdot = e.name_len == 2 && blk[ns] == b'.' && blk[ns + 1] == b'.';
            if !is_dot && !is_dotdot {
                return Some((ns, ne));
            }
        }
        o += e.rec_len;
    }
    None
}

pub fn dirblock_is_empty(blk: &[u8], bs: usize) -> (empty: bool)
    requires
        bs <= blk@.len(),
{
    let mut o: usize = 0;
    while o <= bs && bs - o >= 8
        invariant
            bs <= blk@.len(),
            o <= bs,
        decreases bs - o,
    {
        let Some(e) = parse_dir_entry(blk, o, bs) else { break; };
        if e.ino != 0 {
            let ns = o + 8;
            let is_dot = e.name_len == 1 && blk[ns] == b'.';
            let is_dotdot = e.name_len == 2 && blk[ns] == b'.' && blk[ns + 1] == b'.';
            if !is_dot && !is_dotdot {
                return false;
            }
        }
        o += e.rec_len;
    }
    true
}

pub fn dirblock_usable(bs: usize, has_csum: bool) -> (u: usize)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        u >= 1012 && u <= bs,
        u <= 65536,
        u == spec_dirblock_usable(bs as int, has_csum),
{
    if has_csum { bs - 12usize } else { bs }
}

pub fn dirblock_csum_write_ex(seed: u32, bs: usize, has_csum: bool, write_csum: bool, blk: &mut [u8])
    requires
        1024 <= bs && bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
        final(blk)@.subrange(0, spec_dirblock_usable(bs as int, has_csum))
            == old(blk)@.subrange(0, spec_dirblock_usable(bs as int, has_csum)),
        has_csum ==> spec_dirblock_csum_tail(final(blk)@, bs as int),
{
    if !has_csum {
        proof {
            assert(final(blk)@.subrange(0, bs as int) =~= old(blk)@.subrange(0, bs as int));
        }
        return;
    }
    let t = bs - 12usize;
    put_le32(blk, t, 0);
    put_le16(blk, t + 4, 12);
    blk[t + 6] = 0;
    blk[t + 7] = 0xde;
    if write_csum {
        let c = crc32c(seed, &blk[..t]);
        put_le32(blk, t + 8, c);
    }
    proof {
        assert(final(blk)@.subrange(0, t as int) =~= old(blk)@.subrange(0, t as int));
    }
}

pub fn dirblock_csum_write(seed: u32, bs: usize, has_csum: bool, blk: &mut [u8])
    requires
        1024 <= bs && bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
        final(blk)@.subrange(0, spec_dirblock_usable(bs as int, has_csum))
            == old(blk)@.subrange(0, spec_dirblock_usable(bs as int, has_csum)),
        has_csum ==> spec_dirblock_csum_tail(final(blk)@, bs as int),
{
    dirblock_csum_write_ex(seed, bs, has_csum, true, blk);
}

pub use crate::dirblock_edit::{
    dirblock_try_insert, dirblock_try_insert_ex, dirblock_try_remove, dirblock_try_remove_ex,
};

pub fn dirblock_init_single(
    seed: u32,
    bs: usize,
    has_csum: bool,
    ino: u32,
    ftype: u8,
    name: &[u8],
) -> (blk: Vec<u8>)
    requires
        1024 <= bs && bs <= 65536,
        name@.len() <= 255,
    ensures
        blk@.len() == bs,
        ((bs % 4) == 0 && spec_dirblock_usable(bs as int, has_csum) <= (u16::MAX as int)) ==> (
            spec_dirblock_valid_from(blk@, 0, bs as int)
            && (has_csum ==> spec_dirblock_csum_tail(blk@, bs as int))
            && (ino != 0u32 ==> spec_dirblock_lookup_from(blk@, 0, bs as int, name@) == Some(ino))
        ),
{
    let mut blk = vec![0u8; bs];
    let usable = dirblock_usable(bs, has_csum);
    let sl = blk.as_mut_slice();
    put_le32(sl, 0, ino);
    let ghost after_ino = sl@;
    put_le16(sl, 4, if usable <= (u16::MAX as usize) { usable as u16 } else { 0u16 });
    let ghost after_len = sl@;
    sl[6] = name.len() as u8;
    sl[7] = ftype;
    let ghost hdr = blk@;
    let mut i: usize = 0;
    while i < name.len()
        invariant
            0 <= i <= name@.len(),
            name@.len() <= 255,
            blk@.len() == bs,
            hdr.len() == bs,
            bs >= 1024,
            forall|q: int| 0 <= q < 8 ==> #[trigger] blk@[q] == hdr[q],
            forall|q: int| 0 <= q < i ==> blk@[8 + q] == #[trigger] name@[q],
        decreases name@.len() - i,
    {
        blk[8 + i] = name[i];
        i += 1;
    }
    let ghost pre_csum = blk@;
    dirblock_csum_write(seed, bs, has_csum, blk.as_mut_slice());
    proof {
        if (bs % 4) == 0 && spec_dirblock_usable(bs as int, has_csum) <= (u16::MAX as int) {
            let ghost u = spec_dirblock_usable(bs as int, has_csum);
            assert(u == usable as int && usable >= 1012 && (usable % 4) == 0);
            assert(pre_csum[0] == after_ino[0] && pre_csum[1] == after_ino[1]
                && pre_csum[2] == after_ino[2] && pre_csum[3] == after_ino[3]);
            assert(spec_le32(pre_csum, 0) == ino);
            assert(pre_csum[4] == after_len[4] && pre_csum[5] == after_len[5]);
            assert(spec_le16(pre_csum, 4) == usable as u16);
            assert(pre_csum[6] == name@.len() as u8);
            assert forall|q: int| 0 <= q < (name@.len() as int) implies
                pre_csum.subrange(8, 8 + (name@.len() as int))[q] == #[trigger] name@[q]
            by {
                assert(pre_csum[8 + q] == name@[q]);
            };
            assert(pre_csum.subrange(8, 8 + (name@.len() as int)) =~= name@);
            assert(spec_dirblock_valid_from(pre_csum, u, u));
            assert(spec_dirblock_valid_from(pre_csum, 0, u));
            if ino != 0u32 {
                assert(spec_dirblock_lookup_from(pre_csum, 0, u, name@) == Some(ino));
            }
            lemma_dirblock_subrange_eq(pre_csum, blk@, 0, u, name@);
            if has_csum {
                lemma_dirblock_tail_extends(blk@, 0, bs as int, name@);
            }
        }
    }
    blk
}

pub fn dirblock_init_new_dir(
    seed: u32,
    bs: usize,
    has_csum: bool,
    self_ino: u32,
    parent_ino: u32,
) -> (blk: Vec<u8>)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        blk@.len() == bs,
        ((bs % 4) == 0 && spec_dirblock_usable(bs as int, has_csum) <= (u16::MAX as int)) ==> (
            spec_dirblock_valid_from(blk@, 0, bs as int)
            && (has_csum ==> spec_dirblock_csum_tail(blk@, bs as int))
            && (self_ino != 0u32 ==> spec_dirblock_lookup_from(blk@, 0, bs as int, Seq::empty().push(b'.')) == Some(self_ino))
            && (parent_ino != 0u32 ==> spec_dirblock_lookup_from(blk@, 0, bs as int, Seq::empty().push(b'.').push(b'.')) == Some(parent_ino))
        ),
{
    let mut blk = vec![0u8; bs];
    let usable = dirblock_usable(bs, has_csum);
    let sl = blk.as_mut_slice();
    put_le32(sl, 0, self_ino);
    let ghost s0 = sl@;
    put_le16(sl, 4, 12);
    let ghost s1 = sl@;
    sl[6] = 1;
    sl[7] = 2;
    sl[8] = b'.';
    put_le32(sl, 12, parent_ino);
    let ghost s2 = sl@;
    let rest = usable - 12usize;
    put_le16(sl, 16, if rest <= (u16::MAX as usize) { rest as u16 } else { 0u16 });
    let ghost s3 = sl@;
    sl[18] = 2;
    sl[19] = 2;
    sl[20] = b'.';
    sl[21] = b'.';
    let ghost pre_csum = blk@;
    dirblock_csum_write(seed, bs, has_csum, blk.as_mut_slice());
    proof {
        if (bs % 4) == 0 && spec_dirblock_usable(bs as int, has_csum) <= (u16::MAX as int) {
            let ghost u = spec_dirblock_usable(bs as int, has_csum);
            let ghost dot1 = Seq::empty().push(b'.');
            let ghost dot2 = Seq::empty().push(b'.').push(b'.');
            assert(u == usable as int && rest as int == u - 12 && (rest % 4) == 0 && rest >= 1000);
            assert(pre_csum[0] == s0[0] && pre_csum[1] == s0[1] && pre_csum[2] == s0[2] && pre_csum[3] == s0[3]);
            assert(spec_le32(pre_csum, 0) == self_ino);
            assert(pre_csum[4] == s1[4] && pre_csum[5] == s1[5]);
            assert(spec_le16(pre_csum, 4) == 12u16);
            assert(pre_csum[6] == 1u8 && pre_csum.subrange(8, 9) =~= dot1);
            assert(pre_csum[12] == s2[12] && pre_csum[13] == s2[13] && pre_csum[14] == s2[14] && pre_csum[15] == s2[15]);
            assert(spec_le32(pre_csum, 12) == parent_ino);
            assert(pre_csum[16] == s3[16] && pre_csum[17] == s3[17]);
            assert(spec_le16(pre_csum, 16) == rest as u16);
            assert(pre_csum[18] == 2u8 && pre_csum.subrange(20, 22) =~= dot2);
            assert(spec_dirblock_valid_from(pre_csum, u, u));
            assert(spec_dirblock_valid_from(pre_csum, 12, u));
            assert(spec_dirblock_valid_from(pre_csum, 0, u));
            if self_ino != 0u32 {
                assert(spec_dirblock_lookup_from(pre_csum, 0, u, dot1) == Some(self_ino));
            }
            if parent_ino != 0u32 {
                assert(dot1.len() != dot2.len());
                assert(spec_dirblock_lookup_from(pre_csum, 12, u, dot2) == Some(parent_ino));
                assert(spec_dirblock_lookup_from(pre_csum, 0, u, dot2) == Some(parent_ino));
            }
            lemma_dirblock_subrange_eq(pre_csum, blk@, 0, u, dot1);
            lemma_dirblock_subrange_eq(pre_csum, blk@, 0, u, dot2);
            if has_csum {
                lemma_dirblock_tail_extends(blk@, 0, bs as int, dot1);
                lemma_dirblock_tail_extends(blk@, 0, bs as int, dot2);
            }
        }
    }
    blk
}


// ---- Verified dir nlink, mballoc bitmap, GDT/SB, and extent range helpers ----

pub fn dir_inc_links_val(cur: u16, ro_compat: u32) -> (res: Result<u16>) {
    let has_dir_nlink = (ro_compat & RO_COMPAT_DIR_NLINK) != 0;
    if cur == 1 && has_dir_nlink {
        return Ok(1);
    }
    if cur >= EXT4_LINK_MAX {
        if has_dir_nlink {
            Ok(1)
        } else {
            Err(Error::Invalid)
        }
    } else {
        Ok(cur + 1)
    }
}

/// Directory link count after losing a subdirectory: saturates at 0, and with
/// DIR_NLINK a count of 1 ("too many to count") stays 1.
pub fn dir_dec_links_val(cur: u16, ro_compat: u32) -> (next: u16)
    ensures
        cur > 1u16 ==> next == cur - 1,
        cur == 0u16 ==> next == 0u16,
        cur == 1u16 ==> (next == 1u16 <==> (ro_compat & RO_COMPAT_DIR_NLINK) != 0u32),
        next <= cur,
{
    if cur == 1 && (ro_compat & RO_COMPAT_DIR_NLINK) != 0 {
        1
    } else if cur > 0 {
        cur - 1
    } else {
        0
    }
}

/// Non-directory link count after link(): EXT4_LINK_MAX is the ceiling.
pub fn nondir_inc_links_val(cur: u16) -> (res: Result<u16>)
    ensures
        match res {
            Ok(v) => cur < EXT4_LINK_MAX && v == cur + 1,
            Err(_) => cur >= EXT4_LINK_MAX,
        },
{
    if cur >= EXT4_LINK_MAX {
        Err(Error::Invalid)
    } else {
        Ok(cur + 1)
    }
}


} // verus!
