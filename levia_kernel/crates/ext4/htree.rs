// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Hash-tree (HTree) indexed directories: DX_HASH_HALF_MD4, DX_HASH_TEA,
//! legacy hashes (signed & unsigned), O(log N) binary search, leaf splitting,
//! 1/2/3-level internal dx_node splitting with dx_tail CRC32C checksums,
//! and linear-to-htree root promotion.

use crate::*;
use crate::crc32c::{crc32c, crc32c_zeros};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const DX_HASH_LEGACY: u8 = 0;
pub const DX_HASH_HALF_MD4: u8 = 1;
pub const DX_HASH_TEA: u8 = 2;
pub const DX_HASH_LEGACY_UNSIGNED: u8 = 3;
pub const DX_HASH_HALF_MD4_UNSIGNED: u8 = 4;
pub const DX_HASH_TEA_UNSIGNED: u8 = 5;

pub const EXT2_FLAGS_SIGNED_HASH: u32 = 0x0001;
pub const EXT2_FLAGS_UNSIGNED_HASH: u32 = 0x0002;
pub const EXT4_HTREE_EOF_32BIT: u32 = 0x7fff_ffff;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DxRootInfo {
    pub hash_version: u8,
    pub info_length: u8,
    pub indirect_levels: u8,
    pub unused_flags: u8,
}

#[derive(Debug, Clone, Copy)]
struct DxMapEntry {
    hash: u32,
    offs: usize,
    size: usize,
}

fn rol32(x: u32, s: u32) -> (res: u32)
    requires
        0 < s && s < 32,
{
    (x << s) | (x >> (32u32 - s))
}

fn str2hashbuf(msg: &[u8], off: usize, num: usize, signed: bool) -> (out: [u32; 8])
    requires
        off <= msg@.len(),
        num == 4 || num == 8,
{
    let mut out = [0u32; 8];
    let _mlen = msg.len();
    let rem = msg.len() - off;
    let mut len = if rem > num * 4 { num * 4 } else { rem };
    let rem32 = (rem & 0xffff_ffffusize) as u32;
    let pad0 = (rem32 & 0xffu32) | ((rem32 & 0xffu32) << 8u32);
    let pad = pad0 | (pad0 << 16u32);

    let mut p = off;
    let mut idx: usize = 0;
    let mut left_num = num;
    while len >= 4 && left_num > 0
        invariant
            off <= p && p + len <= msg@.len() && msg@.len() <= usize::MAX,
            idx <= num && num <= 8,
            idx + left_num == num,
            len <= msg@.len() - p,
        decreases len,
    {
        let b0 = msg[p];
        let b1 = msg[p + 1];
        let b2 = msg[p + 2];
        let b3 = msg[p + 3];
        let val = if signed {
            let w0 = (((b0 as i8) as i32) as u32) << 24u32;
            let w1 = (((b1 as i8) as i32) as u32) << 16u32;
            let w2 = (((b2 as i8) as i32) as u32) << 8u32;
            let w3 = ((b3 as i8) as i32) as u32;
            w0.wrapping_add(w1).wrapping_add(w2).wrapping_add(w3)
        } else {
            ((b0 as u32) << 24u32)
                | ((b1 as u32) << 16u32)
                | ((b2 as u32) << 8u32)
                | (b3 as u32)
        };
        out[idx] = val;
        idx += 1;
        p += 4;
        len -= 4;
        left_num -= 1;
    }

    if left_num > 0 {
        let mut val = pad;
        let mut i: usize = 0;
        while i < len
            invariant
                0 <= i <= len,
                p + len <= msg@.len() && msg@.len() <= usize::MAX,
            decreases len - i,
        {
            let b = msg[p + i];
            let bv = if signed { ((b as i8) as i32) as u32 } else { b as u32 };
            val = bv.wrapping_add(val << 8u32);
            i += 1;
        }
        out[idx] = val;
        idx += 1;
        left_num -= 1;
    }

    while left_num > 0
        invariant
            idx + left_num == num && num <= 8,
        decreases left_num,
    {
        out[idx] = pad;
        idx += 1;
        left_num -= 1;
    }
    out
}

fn md4_f(x: u32, y: u32, z: u32) -> u32 { z ^ (x & (y ^ z)) }
fn md4_g(x: u32, y: u32, z: u32) -> u32 { (x & y).wrapping_add((x ^ y) & z) }
fn md4_h(x: u32, y: u32, z: u32) -> u32 { x ^ y ^ z }

fn half_md4_transform(buf: &mut [u32; 4], inp: &[u32; 8]) {
    let mut a = buf[0];
    let mut b = buf[1];
    let mut c = buf[2];
    let mut d = buf[3];
    let k2: u32 = 0x5a82_7999;
    let k3: u32 = 0x6ed9_eba1;

    // Round 1
    a = rol32(a.wrapping_add(md4_f(b, c, d)).wrapping_add(inp[0]), 3);
    d = rol32(d.wrapping_add(md4_f(a, b, c)).wrapping_add(inp[1]), 7);
    c = rol32(c.wrapping_add(md4_f(d, a, b)).wrapping_add(inp[2]), 11);
    b = rol32(b.wrapping_add(md4_f(c, d, a)).wrapping_add(inp[3]), 19);
    a = rol32(a.wrapping_add(md4_f(b, c, d)).wrapping_add(inp[4]), 3);
    d = rol32(d.wrapping_add(md4_f(a, b, c)).wrapping_add(inp[5]), 7);
    c = rol32(c.wrapping_add(md4_f(d, a, b)).wrapping_add(inp[6]), 11);
    b = rol32(b.wrapping_add(md4_f(c, d, a)).wrapping_add(inp[7]), 19);

    // Round 2
    a = rol32(a.wrapping_add(md4_g(b, c, d)).wrapping_add(inp[1].wrapping_add(k2)), 3);
    d = rol32(d.wrapping_add(md4_g(a, b, c)).wrapping_add(inp[3].wrapping_add(k2)), 5);
    c = rol32(c.wrapping_add(md4_g(d, a, b)).wrapping_add(inp[5].wrapping_add(k2)), 9);
    b = rol32(b.wrapping_add(md4_g(c, d, a)).wrapping_add(inp[7].wrapping_add(k2)), 13);
    a = rol32(a.wrapping_add(md4_g(b, c, d)).wrapping_add(inp[0].wrapping_add(k2)), 3);
    d = rol32(d.wrapping_add(md4_g(a, b, c)).wrapping_add(inp[2].wrapping_add(k2)), 5);
    c = rol32(c.wrapping_add(md4_g(d, a, b)).wrapping_add(inp[4].wrapping_add(k2)), 9);
    b = rol32(b.wrapping_add(md4_g(c, d, a)).wrapping_add(inp[6].wrapping_add(k2)), 13);

    // Round 3
    a = rol32(a.wrapping_add(md4_h(b, c, d)).wrapping_add(inp[3].wrapping_add(k3)), 3);
    d = rol32(d.wrapping_add(md4_h(a, b, c)).wrapping_add(inp[7].wrapping_add(k3)), 9);
    c = rol32(c.wrapping_add(md4_h(d, a, b)).wrapping_add(inp[2].wrapping_add(k3)), 11);
    b = rol32(b.wrapping_add(md4_h(c, d, a)).wrapping_add(inp[6].wrapping_add(k3)), 15);
    a = rol32(a.wrapping_add(md4_h(b, c, d)).wrapping_add(inp[1].wrapping_add(k3)), 3);
    d = rol32(d.wrapping_add(md4_h(a, b, c)).wrapping_add(inp[5].wrapping_add(k3)), 9);
    c = rol32(c.wrapping_add(md4_h(d, a, b)).wrapping_add(inp[0].wrapping_add(k3)), 11);
    b = rol32(b.wrapping_add(md4_h(c, d, a)).wrapping_add(inp[4].wrapping_add(k3)), 15);

    buf[0] = buf[0].wrapping_add(a);
    buf[1] = buf[1].wrapping_add(b);
    buf[2] = buf[2].wrapping_add(c);
    buf[3] = buf[3].wrapping_add(d);
}

fn tea_transform(buf: &mut [u32; 4], inp: &[u32; 8]) {
    let delta: u32 = 0x9e37_79b9;
    let mut sum: u32 = 0;
    let mut b0 = buf[0];
    let mut b1 = buf[1];
    let a = inp[0];
    let b = inp[1];
    let c = inp[2];
    let d = inp[3];
    let mut n: usize = 16;
    while n > 0
        decreases n,
    {
        sum = sum.wrapping_add(delta);
        b0 = b0.wrapping_add(
            ((b1 << 4u32).wrapping_add(a)) ^ (b1.wrapping_add(sum)) ^ ((b1 >> 5u32).wrapping_add(b)),
        );
        b1 = b1.wrapping_add(
            ((b0 << 4u32).wrapping_add(c)) ^ (b0.wrapping_add(sum)) ^ ((b0 >> 5u32).wrapping_add(d)),
        );
        n -= 1;
    }
    buf[0] = buf[0].wrapping_add(b0);
    buf[1] = buf[1].wrapping_add(b1);
}

fn dx_hack_hash(name: &[u8], unsigned: bool) -> u32 {
    let mut hash0: u32 = 0x12a3_fe2d;
    let mut hash1: u32 = 0x37ab_e8f9;
    let mut i: usize = 0;
    while i < name.len()
        invariant
            0 <= i <= name@.len(),
        decreases name@.len() - i,
    {
        let ch: i32 = if unsigned { name[i] as i32 } else { (name[i] as i8) as i32 };
        let term = (ch.wrapping_mul(7152373i32)) as u32;
        let mut h = hash1.wrapping_add(hash0 ^ term);
        if (h & 0x8000_0000u32) != 0 {
            h = h.wrapping_sub(0x7fff_ffffu32);
        }
        hash1 = hash0;
        hash0 = h;
        i += 1;
    }
    hash0 << 1u32
}

pub(crate) fn dirhash(
    hash_version: u8,
    hash_unsigned: bool,
    seed: &[u32; 4],
    name: &[u8],
) -> (res: Option<(u32, u32)>) {
    let ver = if hash_unsigned && hash_version <= DX_HASH_TEA {
        hash_version + 3
    } else {
        hash_version
    };
    let mut buf = [0x6745_2301u32, 0xefcd_ab89u32, 0x98ba_dcfeu32, 0x1032_5476u32];
    if seed[0] != 0 || seed[1] != 0 || seed[2] != 0 || seed[3] != 0 {
        buf = *seed;
    }

    let hash: u32;
    let mut minor_hash: u32 = 0;
    if ver == DX_HASH_LEGACY || ver == DX_HASH_LEGACY_UNSIGNED {
        hash = dx_hack_hash(name, ver == DX_HASH_LEGACY_UNSIGNED);
    } else if ver == DX_HASH_HALF_MD4 || ver == DX_HASH_HALF_MD4_UNSIGNED {
        let signed = ver == DX_HASH_HALF_MD4;
        let mut p: usize = 0;
        while p < name.len()
            invariant
                0 <= p <= name@.len(),
            decreases name@.len() - p,
        {
            let inp = str2hashbuf(name, p, 8, signed);
            half_md4_transform(&mut buf, &inp);
            p = if name.len() - p > 32 { p + 32 } else { name.len() };
        }
        hash = buf[1];
        minor_hash = buf[2];
    } else if ver == DX_HASH_TEA || ver == DX_HASH_TEA_UNSIGNED {
        let signed = ver == DX_HASH_TEA;
        let mut p: usize = 0;
        while p < name.len()
            invariant
                0 <= p <= name@.len(),
            decreases name@.len() - p,
        {
            let inp = str2hashbuf(name, p, 4, signed);
            tea_transform(&mut buf, &inp);
            p = if name.len() - p > 16 { p + 16 } else { name.len() };
        }
        hash = buf[0];
        minor_hash = buf[1];
    } else {
        return None;
    }

    let mut h = hash & !1u32;
    if h == (EXT4_HTREE_EOF_32BIT << 1u32) {
        h = (EXT4_HTREE_EOF_32BIT - 1u32) << 1u32;
    }
    Some((h, minor_hash))
}

pub(crate) fn dx_root_limit(bs: usize, has_csum: bool) -> (lim: usize)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        32 + lim * 8 + (if has_csum { 8usize } else { 0usize }) <= bs,
        lim >= 1,
{
    let space = bs - 32usize - (if has_csum { 8usize } else { 0usize });
    let lim = space / 8usize;
    proof {
        assert(lim >= 1 && lim * 8 <= space) by (nonlinear_arith)
            requires
                space >= 984 && space <= 65504,
                lim == space / 8usize;
    }
    lim
}

pub(crate) fn dx_node_limit(bs: usize, has_csum: bool) -> (lim: usize)
    requires
        1024 <= bs && bs <= 65536,
    ensures
        8 + lim * 8 + (if has_csum { 8usize } else { 0usize }) <= bs,
        lim >= 1,
{
    let space = bs - 8usize - (if has_csum { 8usize } else { 0usize });
    let lim = space / 8usize;
    proof {
        assert(lim >= 1 && lim * 8 <= space) by (nonlinear_arith)
            requires
                space >= 1008 && space <= 65528,
                lim == space / 8usize;
    }
    lim
}

pub(crate) fn dx_csum_calc(dir_seed: u32, blk: &[u8], count_offset: usize, count: usize, tail_off: usize) -> (c: u32)
    requires
        count_offset + count * 8 <= blk@.len(),
        tail_off + 8 <= blk@.len(),
        blk@.len() <= 0x1_0000_0000usize,
{
    let mut c = crc32c(dir_seed, &blk[..count_offset + count * 8]);
    c = crc32c(c, &blk[tail_off..tail_off + 4]);
    crc32c_zeros(c, 4)
}

pub(crate) fn dx_csum_verify(dir_seed: u32, bs: usize, has_csum: bool, blk: &[u8], is_root: bool) -> (ok: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= blk@.len(),
{
    let count_off: usize = if is_root { 32 } else { 8 };
    let limit = le16(blk, count_off) as usize;
    let count = le16(blk, count_off + 2) as usize;
    let expected_limit = if is_root { dx_root_limit(bs, has_csum) } else { dx_node_limit(bs, has_csum) };
    if limit != expected_limit || count == 0 || count > limit {
        return false;
    }
    if !has_csum {
        return true;
    }
    let tail_off = count_off + limit * 8;
    let calc = dx_csum_calc(dir_seed, &blk[..bs], count_off, count, tail_off);
    calc == le32(blk, tail_off + 4)
}

pub(crate) fn dx_csum_set(dir_seed: u32, bs: usize, has_csum: bool, blk: &mut [u8], is_root: bool) -> (ok: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    if !has_csum {
        return true;
    }
    let count_off: usize = if is_root { 32 } else { 8 };
    let limit = le16(blk, count_off) as usize;
    let count = le16(blk, count_off + 2) as usize;
    let expected_limit = if is_root { dx_root_limit(bs, has_csum) } else { dx_node_limit(bs, has_csum) };
    if limit != expected_limit || count > limit {
        return false;
    }
    let tail_off = count_off + limit * 8;
    put_le32(blk, tail_off, 0);
    let c = dx_csum_calc(dir_seed, &blk[..bs], count_off, count, tail_off);
    put_le32(blk, tail_off + 4, c);
    true
}

pub(crate) fn parse_dx_root_info(blk: &[u8], bs: usize) -> (res: Option<DxRootInfo>)
    requires
        1024 <= bs && bs <= 65536,
        bs <= blk@.len(),
{
    let rlen0 = le16(blk, 4) as usize;
    let rlen1 = le16(blk, 16) as usize;
    if rlen0 != 12 || rlen1 != bs - 12 || blk[6] != 1 || blk[8] != b'.' || blk[18] != 2 || blk[20] != b'.' || blk[21] != b'.' {
        return None;
    }
    if le32(blk, 24) != 0 || blk[29] != 8 || (blk[31] & 1) != 0 {
        return None;
    }
    Some(DxRootInfo {
        hash_version: blk[28],
        info_length: blk[29],
        indirect_levels: blk[30],
        unused_flags: blk[31],
    })
}

pub(crate) fn parse_dx_node_check(blk: &[u8], bs: usize) -> (ok: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= blk@.len(),
{
    let ino = le32(blk, 0);
    let rlen = le16(blk, 4) as usize;
    ino == 0 && (rlen == bs || rlen == 0)
}

pub(crate) fn dx_count_limit(blk: &[u8], count_off: usize) -> (res: (usize, usize))
    requires
        count_off + 4 <= blk@.len(),
        blk@.len() <= usize::MAX,
    ensures
        res.0 <= 65535 && res.1 <= 65535,
        res.0 == spec_le16(blk@, count_off as int) as usize,
        res.1 == spec_le16(blk@, (count_off + 2) as int) as usize,
{
    (le16(blk, count_off) as usize, le16(blk, count_off + 2) as usize)
}

pub(crate) fn dx_entry_hash(blk: &[u8], count_off: usize, idx: usize) -> (h: u32)
    requires
        count_off + idx * 8 + 8 <= blk@.len(),
        blk@.len() <= usize::MAX,
{
    le32(blk, count_off + idx * 8)
}

pub(crate) fn dx_entry_block(blk: &[u8], count_off: usize, idx: usize) -> (b: u32)
    requires
        count_off + idx * 8 + 8 <= blk@.len(),
        blk@.len() <= usize::MAX,
{
    le32(blk, count_off + idx * 8 + 4) & 0x0fff_ffffu32
}

pub(crate) fn dx_bsearch(blk: &[u8], count_off: usize, count: usize, hash: u32) -> (res: (usize, u32, u32))
    requires
        count >= 1,
        count_off + count * 8 <= blk@.len(),
        blk@.len() <= usize::MAX,
    ensures
        res.0 < count,
{
    let mut lo: usize = 1;
    let mut hi: usize = count;
    while lo < hi
        invariant
            1 <= lo <= hi <= count,
            count_off + count * 8 <= blk@.len(),
            blk@.len() <= usize::MAX,
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if le32(blk, count_off + mid * 8) > hash {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    let at = lo - 1;
    (at, dx_entry_hash(blk, count_off, at), dx_entry_block(blk, count_off, at))
}

pub(crate) fn dx_insert_at(blk: &mut [u8], count_off: usize, at: usize, hash: u32, lblk: u32) -> (ok: bool)
    requires
        count_off + 4 <= old(blk)@.len(),
        old(blk)@.len() <= usize::MAX,
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    let limit = le16(blk, count_off) as usize;
    let count = le16(blk, count_off + 2) as usize;
    if count >= limit || at >= count || limit > (blk.len() - count_off) / 8 {
        return false;
    }
    let ins = at + 1;
    let mut j = count;
    while j > ins
        invariant
            ins <= j <= count,
            count < limit,
            limit <= (blk@.len() - count_off) / 8,
            count_off + limit * 8 <= blk@.len(),
            blk@.len() == old(blk)@.len(),
            blk@.len() <= usize::MAX,
        decreases j - ins,
    {
        let dst = count_off + j * 8;
        let src = count_off + (j - 1) * 8;
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= k <= 8,
                ins < j <= count && count < limit,
                count_off + limit * 8 <= blk@.len(),
                dst == count_off + j * 8,
                src == count_off + (j - 1) * 8,
                blk@.len() == old(blk)@.len(),
                blk@.len() <= usize::MAX,
            decreases 8 - k,
        {
            blk[dst + k] = blk[src + k];
            k += 1;
        }
        j -= 1;
    }
    let e = count_off + ins * 8;
    put_le32(blk, e, hash);
    put_le32(blk, e + 4, lblk & 0x0fff_ffffu32);
    put_le16(blk, count_off + 2, (count + 1) as u16);
    true
}

pub(crate) fn dx_split_node_buf(
    node: &mut [u8],
    new_node: &mut [u8],
    bs: usize,
    has_csum: bool,
    dir_seed: u32,
) -> (res: Option<(u32, usize)>)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(node)@.len(),
        bs == old(new_node)@.len(),
        old(node)@.len() <= usize::MAX,
    ensures
        final(node)@.len() == old(node)@.len(),
        final(new_node)@.len() == bs,
{
    let count = le16(node, 10) as usize;
    let limit = le16(node, 8) as usize;
    let nlim = dx_node_limit(bs, has_csum);
    if count < 2 || count > limit || count > nlim || 8 + count * 8 > bs {
        return None;
    }
    let icount1 = count / 2;
    let icount2 = count - icount1;
    let hash2 = dx_entry_hash(node, 8, icount1);

    let mut z: usize = 0;
    while z < bs
        invariant
            0 <= z <= bs,
            new_node@.len() == bs,
        decreases bs - z,
    {
        new_node[z] = 0;
        z += 1;
    }
    let mut i: usize = 0;
    while i < icount2
        invariant
            0 <= i <= icount2,
            icount1 + icount2 == count,
            8 + count * 8 <= bs,
            bs <= node@.len(),
            8 + nlim * 8 <= bs,
            icount2 <= nlim,
            new_node@.len() == bs,
        decreases icount2 - i,
    {
        let src = 8 + (icount1 + i) * 8;
        let dst = 8 + i * 8;
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= k <= 8,
                src + 8 <= bs && bs <= node@.len(),
                dst + 8 <= bs && new_node@.len() == bs,
            decreases 8 - k,
        {
            new_node[dst + k] = node[src + k];
            k += 1;
        }
        i += 1;
    }
    put_le32(new_node, 0, 0);
    put_le16(new_node, 4, if bs <= 65535 { bs as u16 } else { 0u16 });
    put_le16(new_node, 8, nlim as u16);
    put_le16(new_node, 10, icount2 as u16);

    let mut wipe = 8 + icount1 * 8;
    let wipe_end = 8 + count * 8;
    while wipe < wipe_end
        invariant
            8 + icount1 * 8 <= wipe <= wipe_end,
            wipe_end <= bs && bs <= node@.len(),
            node@.len() == old(node)@.len(),
        decreases wipe_end - wipe,
    {
        node[wipe] = 0;
        wipe += 1;
    }
    put_le16(node, 10, icount1 as u16);
    let _ = dx_csum_set(dir_seed, bs, has_csum, node, false);
    let _ = dx_csum_set(dir_seed, bs, has_csum, new_node, false);
    Some((hash2, icount1))
}

pub(crate) fn dx_grow_root_buf(
    root: &mut [u8],
    new_node: &mut [u8],
    bs: usize,
    has_csum: bool,
    dir_seed: u32,
    new_node_lblk: u32,
) -> (ok: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(root)@.len(),
        bs == old(new_node)@.len(),
    ensures
        final(root)@.len() == old(root)@.len(),
        final(new_node)@.len() == bs,
{
    let count = le16(root, 34) as usize;
    let limit = le16(root, 32) as usize;
    let nlim = dx_node_limit(bs, has_csum);
    if count == 0 || count > limit || count > nlim || 32 + count * 8 > bs {
        return false;
    }
    let mut z: usize = 0;
    while z < bs
        invariant
            0 <= z <= bs,
            new_node@.len() == bs,
        decreases bs - z,
    {
        new_node[z] = 0;
        z += 1;
    }
    let mut i: usize = 0;
    while i < count
        invariant
            0 <= i <= count,
            32 + count * 8 <= bs && bs <= root@.len(),
            8 + nlim * 8 <= bs && count <= nlim && new_node@.len() == bs,
        decreases count - i,
    {
        let src = 32 + i * 8;
        let dst = 8 + i * 8;
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= k <= 8,
                src + 8 <= bs && bs <= root@.len(),
                dst + 8 <= bs && new_node@.len() == bs,
            decreases 8 - k,
        {
            new_node[dst + k] = root[src + k];
            k += 1;
        }
        i += 1;
    }
    put_le32(new_node, 0, 0);
    put_le16(new_node, 4, if bs <= 65535 { bs as u16 } else { 0u16 });
    put_le16(new_node, 8, nlim as u16);
    put_le16(new_node, 10, count as u16);

    let mut wipe: usize = 40;
    let wipe_end = 32 + count * 8;
    while wipe < wipe_end
        invariant
            40 <= wipe <= wipe_end,
            wipe_end <= bs && bs <= root@.len(),
            root@.len() == old(root)@.len(),
        decreases wipe_end - wipe,
    {
        root[wipe] = 0;
        wipe += 1;
    }
    put_le16(root, 34, 1);
    put_le32(root, 32, 0); // Wait: restore limit first!
    put_le16(root, 32, limit as u16);
    put_le16(root, 34, 1);
    put_le32(root, 36, new_node_lblk & 0x0fff_ffffu32);
    root[30] = root[30].wrapping_add(1);

    let _ = dx_csum_set(dir_seed, bs, has_csum, root, true);
    let _ = dx_csum_set(dir_seed, bs, has_csum, new_node, false);
    true
}

pub(crate) fn dx_promote_root_to_leaf(
    blk0: &mut [u8],
    leaf: &mut [u8],
    bs: usize,
    dir_seed: u32,
    has_csum: bool,
    hash_version: u8,
) -> (ok: bool)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(blk0)@.len(),
        bs == old(leaf)@.len(),
    ensures
        final(blk0)@.len() == old(blk0)@.len(),
        final(leaf)@.len() == bs,
{
    let usable = dirblock_usable(bs, has_csum);
    let Some(e0) = parse_dir_entry(blk0, 0, usable) else { return false; };
    if e0.ino == 0 || e0.name_len != 1 || blk0[8] != b'.' {
        return false;
    }
    let off1 = e0.rec_len;
    if off1 >= usable {
        return false;
    }
    let Some(e1) = parse_dir_entry(blk0, off1, usable) else { return false; };
    if e1.ino == 0 || e1.name_len != 2 || blk0[off1 + 8] != b'.' || blk0[off1 + 9] != b'.' {
        return false;
    }
    let dot_ino = e0.ino;
    let dotdot_ino = e1.ino;

    let mut z: usize = 0;
    while z < bs
        invariant
            0 <= z <= bs,
            leaf@.len() == bs,
        decreases bs - z,
    {
        leaf[z] = 0;
        z += 1;
    }

    let mut o = off1 + e1.rec_len;
    let mut dst: usize = 0;
    let mut last_dst: Option<usize> = None;
    while o <= usable && usable - o >= 8
        invariant
            1024 <= bs && bs <= 65536,
            usable <= bs && bs <= blk0@.len(),
            leaf@.len() == bs,
            o <= usable,
            dst <= usable,
            last_dst.is_some() ==> (last_dst.unwrap() + 8 <= dst),
        decreases usable - o,
    {
        let Some(e) = parse_dir_entry(blk0, o, usable) else { break; };
        if e.ino != 0 && e.name_len > 0 {
            let need = rec_len_for(e.name_len);
            if usable - dst < need {
                return false;
            }
            put_le32(leaf, dst, e.ino);
            put_le16(leaf, dst + 4, need as u16);
            leaf[dst + 6] = e.name_len as u8;
            leaf[dst + 7] = e.file_type;
            let mut k: usize = 0;
            while k < e.name_len
                invariant
                    0 <= k <= e.name_len && e.name_len <= 255,
                    e.offset + 8 + e.name_len <= usable && usable <= blk0@.len(),
                    dst + 8 + e.name_len <= usable && usable <= bs && leaf@.len() == bs,
                decreases e.name_len - k,
            {
                leaf[dst + 8 + k] = blk0[e.offset + 8 + k];
                k += 1;
            }
            last_dst = Some(dst);
            dst += need;
        }
        o += e.rec_len;
    }

    match last_dst {
        Some(ld) => {
            let tail_len = usable - ld;
            put_le16(leaf, ld + 4, if tail_len <= 65535 { tail_len as u16 } else { 0u16 });
        }
        None => {
            put_le32(leaf, 0, 0);
            put_le16(leaf, 4, if usable <= 65535 { usable as u16 } else { 0u16 });
        }
    }
    dirblock_csum_write(dir_seed, bs, has_csum, leaf);

    // Format blk0 as dx_root
    let mut z0: usize = 0;
    while z0 < bs
        invariant
            0 <= z0 <= bs,
            bs <= blk0@.len(),
            blk0@.len() == old(blk0)@.len(),
        decreases bs - z0,
    {
        blk0[z0] = 0;
        z0 += 1;
    }
    put_le32(blk0, 0, dot_ino);
    put_le16(blk0, 4, 12);
    blk0[6] = 1;
    blk0[7] = 2;
    blk0[8] = b'.';
    put_le32(blk0, 12, dotdot_ino);
    let rest = bs - 12usize;
    put_le16(blk0, 16, if rest <= 65535 { rest as u16 } else { 0u16 });
    blk0[18] = 2;
    blk0[19] = 2;
    blk0[20] = b'.';
    blk0[21] = b'.';
    put_le32(blk0, 24, 0);
    blk0[28] = hash_version;
    blk0[29] = 8;
    blk0[30] = 0;
    blk0[31] = 0;
    let rlim = dx_root_limit(bs, has_csum);
    put_le16(blk0, 32, rlim as u16);
    put_le16(blk0, 34, 1);
    put_le32(blk0, 36, 1);
    dx_csum_set(dir_seed, bs, has_csum, blk0, true)
}

fn copy_packed_dirents(src: &[u8], dst: &mut [u8], map: &[DxMapEntry], start: usize, end: usize, usable: usize) -> (ok: bool)
    requires
        start < end && end <= map@.len(),
        usable <= src@.len(),
        usable <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let mut pos: usize = 0;
    let mut last_pos: usize = 0;
    let mut i = start;
    while i < end
        invariant
            start <= i <= end && end <= map@.len(),
            usable <= src@.len(),
            usable <= dst@.len() && dst@.len() == old(dst)@.len(),
            pos <= usable,
            i > start ==> last_pos + 8 <= pos,
        decreases end - i,
    {
        let me = map[i];
        if me.offs > usable || usable - me.offs < 8 || me.size < 8 || me.size > usable - pos {
            return false;
        }
        let Some(de) = parse_dir_entry(src, me.offs, usable) else { return false; };
        if de.ino == 0 || de.name_len > 255 || de.offset + 8 + de.name_len > usable {
            return false;
        }
        let rl = rec_len_for(de.name_len);
        if usable - pos < rl {
            return false;
        }
        put_le32(dst, pos, de.ino);
        put_le16(dst, pos + 4, rl as u16);
        dst[pos + 6] = de.name_len as u8;
        dst[pos + 7] = de.file_type;
        let mut k: usize = 0;
        while k < de.name_len
            invariant
                0 <= k <= de.name_len && de.name_len <= 255,
                de.offset + 8 + de.name_len <= usable && usable <= src@.len(),
                pos + 8 + de.name_len <= usable && usable <= dst@.len(),
                dst@.len() == old(dst)@.len(),
            decreases de.name_len - k,
        {
            dst[pos + 8 + k] = src[de.offset + 8 + k];
            k += 1;
        }
        last_pos = pos;
        pos += rl;
        i += 1;
    }
    let tail_rl = usable - last_pos;
    put_le16(dst, last_pos + 4, if tail_rl <= 65535 { tail_rl as u16 } else { 0u16 });
    true
}

pub(crate) fn dx_split_leaf_buf(
    leaf1: &mut [u8],
    leaf2: &mut [u8],
    bs: usize,
    dir_seed: u32,
    has_csum: bool,
    hash_version: u8,
    hash_unsigned: bool,
    hash_seed: &[u32; 4],
) -> (res: Result<u32>)
    requires
        1024 <= bs && bs <= 65536,
        bs <= old(leaf1)@.len(),
        bs == old(leaf2)@.len(),
    ensures
        final(leaf1)@.len() == old(leaf1)@.len(),
        final(leaf2)@.len() == bs,
{
    let usable = dirblock_usable(bs, has_csum);
    let mut map: Vec<DxMapEntry> = Vec::new();
    let mut o: usize = 0;
    while o <= usable && usable - o >= 8
        invariant
            1024 <= bs && bs <= 65536,
            usable <= bs && bs <= leaf1@.len(),
            leaf1@.len() == old(leaf1)@.len(),
            leaf2@.len() == bs,
            o <= usable,
        decreases usable - o,
    {
        let Some(e) = parse_dir_entry(leaf1, o, usable) else { break; };
        if e.ino != 0 && e.name_len > 0 {
            let name_slice = &leaf1[e.offset + 8..e.offset + 8 + e.name_len];
            let Some((h, _)) = dirhash(hash_version, hash_unsigned, hash_seed, name_slice) else {
                return Err(Error::Unsupported("unsupported dir hash version"));
            };
            let rl = rec_len_for(e.name_len);
            map.push(DxMapEntry { hash: h, offs: e.offset, size: rl });
        }
        o += e.rec_len;
    }

    let count = map.len();
    if count < 2 {
        return Err(Error::Corrupt("htree leaf too few entries to split"));
    }

    // Insertion sort by (hash, offs)
    let mut i: usize = 1;
    while i < count
        invariant
            1 <= i <= count,
            map@.len() == count,
            leaf1@.len() == old(leaf1)@.len(),
            leaf2@.len() == bs,
        decreases count - i,
    {
        let key = map[i];
        let mut j = i;
        while j > 0 && (map[j - 1].hash > key.hash || (map[j - 1].hash == key.hash && map[j - 1].offs > key.offs))
            invariant
                0 <= j <= i && i < count,
                map@.len() == count,
                leaf1@.len() == old(leaf1)@.len(),
                leaf2@.len() == bs,
            decreases j,
        {
            map[j] = map[j - 1];
            j -= 1;
        }
        map[j] = key;
        i += 1;
    }

    let mut size: usize = 0;
    let mut move_cnt: usize = 0;
    let mut idx = count;
    let half_blk = bs / 2;
    while idx > 0
        invariant
            0 <= idx <= count,
            idx + move_cnt == count,
            move_cnt <= count,
            map@.len() == count,
            leaf2@.len() == bs,
        decreases idx,
    {
        let sz = map[idx - 1].size;
        if size.saturating_add(sz / 2) > half_blk {
            break;
        }
        size = size.saturating_add(sz);
        move_cnt += 1;
        idx -= 1;
    }
    let mut split = if idx > 0 { count - move_cnt } else { count / 2 };
    if split == 0 {
        split = 1;
    }
    if split >= count {
        split = count - 1;
    }

    let hash2 = map[split].hash;
    let continued: u32 = if hash2 == map[split - 1].hash { 1u32 } else { 0u32 };

    let mut tmp1 = vec![0u8; bs];
    if !copy_packed_dirents(leaf1, tmp1.as_mut_slice(), map.as_slice(), 0, split, usable) {
        return Err(Error::Corrupt("htree split pack left"));
    }
    let mut z2: usize = 0;
    while z2 < bs
        invariant
            0 <= z2 <= bs,
            leaf2@.len() == bs,
        decreases bs - z2,
    {
        leaf2[z2] = 0;
        z2 += 1;
    }
    if !copy_packed_dirents(leaf1, leaf2, map.as_slice(), split, count, usable) {
        return Err(Error::Corrupt("htree split pack right"));
    }

    let mut cp: usize = 0;
    while cp < bs
        invariant
            0 <= cp <= bs,
            bs <= leaf1@.len(),
            tmp1@.len() == bs,
            leaf1@.len() == old(leaf1)@.len(),
        decreases bs - cp,
    {
        leaf1[cp] = tmp1[cp];
        cp += 1;
    }

    dirblock_csum_write(dir_seed, bs, has_csum, leaf1);
    dirblock_csum_write(dir_seed, bs, has_csum, leaf2);
    Ok(hash2 | continued)
}

} // verus!
