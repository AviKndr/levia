// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Merkle-tree primitives for `fs-verity`, `dm-verity`, and `composefs`.
extern crate alloc;

use alloc::vec::Vec;
use vfs::errno::*;
use vfs::vops::{slice_copy, u64_to_le, vec_set, vec_zeroed};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const FS_VERITY_HASH_ALG_SHA256: u8 = 1;
pub const FS_VERITY_DESCRIPTOR_SIZE: usize = 256;
pub const VERITY_SHA256_SIZE: usize = 32;
pub const VERITY_SHA256_BLOCK_SIZE: usize = 64;

fn copy_to_vec(dst: &mut Vec<u8>, d_off: usize, src: &[u8], s_off: usize, len: usize)
    requires
        d_off + len <= old(dst)@.len(),
        s_off + len <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dmax = dst.len();
    let _smax = src.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            dst@.len() == old(dst)@.len() == _dmax,
            src@.len() == _smax,
            d_off + len <= _dmax,
            s_off + len <= _smax,
        decreases len - i,
    {
        vec_set(dst, d_off + i, src[s_off + i]);
        i += 1;
    }
}

fn fill_vec_zero(dst: &mut Vec<u8>, from: usize, to: usize)
    requires
        from <= to <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let mut i = from;
    while i < to
        invariant
            from <= i <= to <= dst@.len(),
            dst@.len() == old(dst)@.len(),
        decreases to - i,
    {
        vec_set(dst, i, 0u8);
        i += 1;
    }
}

pub fn fsverity_log2_block_size(block_size: usize) -> (res: Option<u8>)
    ensures
        res.is_some() ==> (block_size >= 1024 && block_size <= 65536 && block_size % 32 == 0),
{
    match block_size {
        1024 => Some(10),
        2048 => Some(11),
        4096 => Some(12),
        8192 => Some(13),
        16384 => Some(14),
        32768 => Some(15),
        65536 => Some(16),
        _ => None,
    }
}

/// Linux `fs/verity/hash_algs.c`: if salt is non-empty, hash
/// `salt_padded_to_sha256_block_64B || padded_data_block`; otherwise hash `padded_data_block`.
pub fn fsverity_hash_block_sha256(salt: &[u8], padded_block: &[u8]) -> [u8; 32] {
    if salt.is_empty() {
        return crate::module::sha256_digest(padded_block);
    }
    let slen = if salt.len() <= VERITY_SHA256_BLOCK_SIZE {
        salt.len()
    } else {
        VERITY_SHA256_BLOCK_SIZE
    };
    let plen = padded_block.len();
    let tot = VERITY_SHA256_BLOCK_SIZE.saturating_add(plen);
    let mut buf = vec_zeroed(tot);
    if slen <= buf.len() && slen <= salt.len() {
        copy_to_vec(&mut buf, 0, salt, 0, slen);
    }
    if plen > 0 && VERITY_SHA256_BLOCK_SIZE <= tot && tot - VERITY_SHA256_BLOCK_SIZE == plen {
        copy_to_vec(&mut buf, VERITY_SHA256_BLOCK_SIZE, padded_block, 0, plen);
    }
    crate::module::sha256_digest(buf.as_slice())
}

pub fn fsverity_verify_block(
    block_data: &[u8],
    expected_hash: &[u8; 32],
    block_size: usize,
    salt: &[u8],
) -> bool {
    if block_size == 0 || block_size > 65536 {
        return false;
    }
    let mut blk = vec_zeroed(block_size);
    let take = if block_data.len() < block_size { block_data.len() } else { block_size };
    if take > 0 {
        copy_to_vec(&mut blk, 0, block_data, 0, take);
    }
    let got = fsverity_hash_block_sha256(salt, blk.as_slice());
    bytes_eq_32(&got, expected_hash)
}

pub fn bytes_eq_32(a: &[u8; 32], b: &[u8; 32]) -> (same: bool)
    ensures
        same <==> (forall|k: int| 0 <= k < 32 ==> a@[k] == b@[k]),
{
    let mut i: usize = 0;
    while i < 32
        invariant
            0 <= i <= 32,
            forall|k: int| 0 <= k < i as int ==> a@[k] == b@[k],
        decreases 32 - i,
    {
        if a[i] != b[i] {
            assert(a@[i as int] != b@[i as int]);
            return false;
        }
        i += 1;
    }
    true
}

/// Computes `(root_hash, leaf_hashes)` matching Linux `fs/verity` SHA-256 Merkle tree layout.
pub fn fsverity_compute_merkle_sha256(
    data: &[u8],
    block_size: usize,
    salt: &[u8],
) -> Result<([u8; 32], Vec<[u8; 32]>), i32> {
    if fsverity_log2_block_size(block_size).is_none() || salt.len() > 32 {
        return Err(EINVAL);
    }
    if data.is_empty() {
        return Ok(([0u8; 32], Vec::new()));
    }
    let n = data.len();
    let mut leaves: Vec<[u8; 32]> = Vec::new();
    let mut blk = vec_zeroed(block_size);
    let mut off: usize = 0;
    while off < n
        invariant
            0 <= off <= n,
            n == data@.len(),
            blk@.len() == block_size,
            block_size >= 1024,
        decreases n - off,
    {
        let rem = n - off;
        let take = if rem < block_size { rem } else { block_size };
        copy_to_vec(&mut blk, 0, data, off, take);
        if take < block_size {
            fill_vec_zero(&mut blk, take, block_size);
        }
        leaves.push(fsverity_hash_block_sha256(salt, blk.as_slice()));
        off += take;
    }
    let leaf_hashes = leaves.clone();
    if leaves.len() == 1 {
        return Ok((leaves[0], leaf_hashes));
    }
    let hashes_per_blk = block_size / VERITY_SHA256_SIZE;
    let mut cur = leaves;
    let mut depth: usize = 0;
    while cur.len() > 1 && depth < 16
        invariant
            hashes_per_blk >= 32,
            block_size <= 65536,
            blk@.len() == block_size,
            block_size >= hashes_per_blk * 32,
            0 <= depth <= 16,
        decreases 16 - depth,
    {
        let mut next_lvl: Vec<[u8; 32]> = Vec::new();
        let mut idx: usize = 0;
        let clen = cur.len();
        while idx < clen
            invariant
                0 <= idx <= clen,
                clen == cur@.len(),
                hashes_per_blk >= 32,
                block_size <= 65536,
                blk@.len() == block_size,
                block_size >= hashes_per_blk * 32,
            decreases clen - idx,
        {
            fill_vec_zero(&mut blk, 0, block_size);
            let ghost old_idx = idx;
            let mut k: usize = 0;
            while k < hashes_per_blk && idx < clen
                invariant
                    0 <= k <= hashes_per_blk,
                    old_idx < clen,
                    idx == old_idx + k,
                    old_idx <= idx <= clen,
                    clen == cur@.len(),
                    hashes_per_blk >= 32,
                    block_size <= 65536,
                    blk@.len() == block_size,
                    block_size >= hashes_per_blk * 32,
                decreases hashes_per_blk - k,
            {
                let dst_off = k * VERITY_SHA256_SIZE;
                copy_to_vec(&mut blk, dst_off, &cur[idx], 0, VERITY_SHA256_SIZE);
                k += 1;
                idx += 1;
            }
            assert(idx > old_idx);
            next_lvl.push(fsverity_hash_block_sha256(salt, blk.as_slice()));
        }
        cur = next_lvl;
        depth += 1;
    }
    if cur.len() != 1 {
        return Err(EINVAL);
    }
    Ok((cur[0], leaf_hashes))
}

/// Builds the 256-byte `struct fsverity_descriptor` and returns `(descriptor, sha256(descriptor))`.
pub fn fsverity_build_descriptor_and_digest(
    data_size: u64,
    log_blocksize: u8,
    root_hash: [u8; 32],
    salt: &[u8],
) -> ([u8; 256], [u8; 32]) {
    let mut desc = [0u8; 256];
    desc[0] = 1; // version
    desc[1] = FS_VERITY_HASH_ALG_SHA256;
    desc[2] = log_blocksize;
    let slen = if salt.len() <= 32 { salt.len() } else { 32 };
    #[verifier::truncate]
    let slen8 = slen as u8;
    desc[3] = slen8;
    let sz_le = u64_to_le(data_size);
    slice_copy(&mut desc[8..16], &sz_le);
    slice_copy(&mut desc[16..48], &root_hash);
    if slen > 0 {
        slice_copy(&mut desc[80..80 + slen], &salt[..slen]);
    }
    let digest = crate::module::sha256_digest(&desc);
    (desc, digest)
}

/// `dm-verity` SHA-256 block hash:
/// - version 1: `SHA256(salt || block)`
/// - version 0: `SHA256(block || salt)`
pub fn dm_verity_hash_block(version: u32, salt: &[u8], block: &[u8]) -> [u8; 32] {
    let slen = salt.len();
    let blen = block.len();
    let mut buf = Vec::with_capacity(slen.saturating_add(blen));
    if version == 0 {
        vfs::vops::vec_extend_from_slice(&mut buf, block);
        vfs::vops::vec_extend_from_slice(&mut buf, salt);
    } else {
        vfs::vops::vec_extend_from_slice(&mut buf, salt);
        vfs::vops::vec_extend_from_slice(&mut buf, block);
    }
    crate::module::sha256_digest(buf.as_slice())
}

pub fn dm_verity_verify_block(
    version: u32,
    salt: &[u8],
    block: &[u8],
    expected: &[u8; 32],
) -> bool {
    let got = dm_verity_hash_block(version, salt, block);
    bytes_eq_32(&got, expected)
}

/// Computes `dm-verity` Merkle level layout as `Vec<(level_hash_start_block, blocks_in_level)>`,
/// ordered `[level_0 (leaf hashes at highest disk offset), ..., level_{L-1} (at hash_start_block)]`.
pub fn dm_verity_level_offsets(
    num_data_blocks: u64,
    hash_start_block: u64,
    hash_block_size: usize,
) -> Result<Vec<(u64, u64)>, i32> {
    if hash_block_size < VERITY_SHA256_SIZE || (hash_block_size & (hash_block_size - 1)) != 0 {
        return Err(EINVAL);
    }
    let hpb = (hash_block_size / VERITY_SHA256_SIZE) as u64;
    if hpb < 2 || num_data_blocks == 0 {
        return Err(EINVAL);
    }
    if num_data_blocks == 1 {
        return Ok(Vec::new());
    }
    let mut counts: Vec<u64> = Vec::new();
    let mut rem = num_data_blocks;
    let mut guard: usize = 0;
    while rem > 1 && guard < 16
        invariant
            hpb >= 2,
            0 <= guard <= 16,
            counts@.len() == guard,
        decreases 16 - guard,
    {
        let blks = rem.saturating_add(hpb - 1) / hpb;
        counts.push(blks);
        rem = blks;
        guard += 1;
    }
    if rem != 1 {
        return Err(EINVAL);
    }
    let levels = counts.len();
    let mut out: Vec<(u64, u64)> = Vec::with_capacity(levels);
    let mut z: usize = 0;
    while z < levels
        invariant
            0 <= z <= levels,
            levels == counts@.len(),
            out@.len() == z,
        decreases levels - z,
    {
        out.push((0, counts[z]));
        z += 1;
    }
    let mut pos = hash_start_block;
    let mut rev: usize = levels;
    while rev > 0
        invariant
            0 <= rev <= levels,
            levels == counts@.len(),
            out@.len() == levels,
        decreases rev,
    {
        rev -= 1;
        let cnt = counts[rev];
        out[rev] = (pos, cnt);
        pos = pos.saturating_add(cnt);
    }
    Ok(out)
}

fn hex_nibble(c: u8) -> Option<u8> {
    if c >= b'0' && c <= b'9' {
        Some(c - b'0')
    } else if c >= b'a' && c <= b'f' {
        Some(c - b'a' + 10)
    } else if c >= b'A' && c <= b'F' {
        Some(c - b'A' + 10)
    } else {
        None
    }
}

pub fn parse_hex_bytes(hex: &[u8]) -> Option<Vec<u8>> {
    let trimmed = vfs::vops::bytes_trim(hex);
    if trimmed.is_empty() || (trimmed.len() == 1 && trimmed[0] == b'-') {
        return Some(Vec::new());
    }
    if trimmed.len() % 2 != 0 {
        return None;
    }
    let n = trimmed.len() / 2;
    let mut out = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            2 * n == trimmed@.len(),
        decreases n - i,
    {
        let hi = hex_nibble(trimmed[2 * i])?;
        let lo = hex_nibble(trimmed[2 * i + 1])?;
        out.push((hi << 4) | lo);
        i += 1;
    }
    Some(out)
}

} // verus!
