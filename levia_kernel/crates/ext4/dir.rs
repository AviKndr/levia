// SPDX-License-Identifier: Apache-2.0
//! Directory traversal, lookup, linear entry insertion/removal, and path resolution.

use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use crate::dirblock::*;
use crate::htree::{
    dirhash, dx_count_limit, dx_entry_block, dx_promote_root_to_leaf, parse_dx_node_check,
    parse_dx_root_info, DX_HASH_HALF_MD4, EXT2_FLAGS_UNSIGNED_HASH,
};
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

fn htree_sorted_leaf_entries(
    blk: &[u8],
    bs: usize,
    hash_ver: u8,
    hash_unsigned: bool,
    hash_seed: &[u32; 4],
    dots_first: bool,
) -> (res: Result<Vec<(usize, u32, usize, u8)>>)
    requires
        bs == blk@.len(),
        1024 <= bs && bs <= 65536,
    ensures
        res matches Ok(v) ==> forall|k: int| 0 <= k < v@.len() ==> ({
            let ent = #[trigger] v@[k];
            ent.1 != 0u32 && ent.2 > 0usize && ent.2 <= 255usize && ent.0 + 8 + ent.2 <= bs
        }),
{
    let mut dot_ent: Option<(u32, u32, usize, u32, usize, u8)> = None;
    let mut dotdot_ent: Option<(u32, u32, usize, u32, usize, u8)> = None;
    let mut ents: Vec<(u32, u32, usize, u32, usize, u8)> = Vec::new();
    let mut o: usize = 0;
    while o + 8 <= bs
        invariant
            0 <= o <= bs,
            bs == blk@.len(),
            1024 <= bs && bs <= 65536,
            dot_ent matches Some(ent) ==> (ent.3 != 0u32 && ent.4 > 0usize && ent.4 <= 255usize && ent.2 + 8 + ent.4 <= bs),
            dotdot_ent matches Some(ent) ==> (ent.3 != 0u32 && ent.4 > 0usize && ent.4 <= 255usize && ent.2 + 8 + ent.4 <= bs),
            forall|k: int| 0 <= k < ents@.len() ==> ({
                let ent = #[trigger] ents@[k];
                ent.3 != 0u32 && ent.4 > 0usize && ent.4 <= 255usize && ent.2 + 8 + ent.4 <= bs
            }),
        decreases bs - o,
    {
        let ino = le32(blk, o);
        let rl = le16(blk, o + 4) as usize;
        let nl = blk[o + 6] as usize;
        let ft = blk[o + 7];
        if rl < 8 || (rl % 4) != 0 || o + rl > bs {
            break;
        }
        if ino != 0 && nl > 0 && 8 + nl <= rl {
            if dots_first && nl == 1usize && blk[o + 8usize] == b'.' && dot_ent.is_none() {
                dot_ent = Some((0u32, 0u32, o, ino, nl, ft));
            } else if dots_first && nl == 2usize && blk[o + 8usize] == b'.' && blk[o + 9usize] == b'.' && dotdot_ent.is_none() {
                dotdot_ent = Some((0u32, 0u32, o, ino, nl, ft));
            } else {
                let (h1, h2) = match dirhash(hash_ver, hash_unsigned, hash_seed, &blk[o + 8..o + 8 + nl]) {
                    Some(p) => p,
                    None => (0u32, 0u32),
                };
                ents.push((h1, h2, o, ino, nl, ft));
            }
        }
        o += rl;
    }
    let n = ents.len();
    if n > 1usize {
        let mut i: usize = 1usize;
        while i < n
            invariant
                1 <= i <= n,
                n == ents@.len(),
                forall|k: int| 0 <= k < ents@.len() ==> ({
                    let ent = #[trigger] ents@[k];
                    ent.3 != 0u32 && ent.4 > 0usize && ent.4 <= 255usize && ent.2 + 8 + ent.4 <= bs
                }),
            decreases n - i,
        {
            let mut j = i;
            while j > 0usize
                invariant
                    0 <= j <= i < n == ents@.len(),
                    forall|k: int| 0 <= k < ents@.len() ==> ({
                        let ent = #[trigger] ents@[k];
                        ent.3 != 0u32 && ent.4 > 0usize && ent.4 <= 255usize && ent.2 + 8 + ent.4 <= bs
                    }),
                decreases j,
            {
                let a = ents[j - 1usize];
                let b = ents[j];
                if a.0 > b.0 || (a.0 == b.0 && a.1 > b.1) {
                    ents[j - 1usize] = b;
                    ents[j] = a;
                    j -= 1usize;
                } else {
                    break;
                }
            }
            i += 1usize;
        }
    }
    let total = if dots_first {
        n.saturating_add(if dot_ent.is_some() { 1usize } else { 0usize })
            .saturating_add(if dotdot_ent.is_some() { 1usize } else { 0usize })
    } else {
        n
    };
    let mut out: Vec<(usize, u32, usize, u8)> = try_vec_with_capacity(total)?;
    if dots_first {
        if let Some((_, _, o, ino, nl, ft)) = dot_ent {
            out.push((o, ino, nl, ft));
        }
        if let Some((_, _, o, ino, nl, ft)) = dotdot_ent {
            out.push((o, ino, nl, ft));
        }
    }
    let mut ei: usize = 0usize;
    while ei < n
        invariant
            0 <= ei <= n == ents@.len(),
            forall|k: int| 0 <= k < ents@.len() ==> ({
                let ent = #[trigger] ents@[k];
                ent.3 != 0u32 && ent.4 > 0usize && ent.4 <= 255usize && ent.2 + 8 + ent.4 <= bs
            }),
            forall|k: int| 0 <= k < out@.len() ==> ({
                let ent = #[trigger] out@[k];
                ent.1 != 0u32 && ent.2 > 0usize && ent.2 <= 255usize && ent.0 + 8 + ent.2 <= bs
            }),
        decreases n - ei,
    {
        let (_, _, o, ino, nl, ft) = ents[ei];
        out.push((o, ino, nl, ft));
        ei += 1usize;
    }
    Ok(out)
}

impl<D: Disk> Ext4<D> {
    // ---- directories --------------------------------------------------------------

    pub(crate) fn dir_blocks(&mut self, dir: &Inode) -> (res: Result<Vec<(u32, u64)>>)
        requires
            old(self).wf(),
            dir.valid(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        let nblocks64 = dir.size() / (self.bs as u64);
        if nblocks64 > (u32::MAX as u64) {
            return Err(Error::Corrupt("directory too large"));
        }
        let nblocks = nblocks64 as u32;
        let mut v: Vec<(u32, u64)> = Vec::new();
        let mut l: u32 = 0;
        while l < nblocks
            invariant
                0 <= l <= nblocks,
                self.wf(),
                self.spec_same_layout(old(self)),
                dir.valid(),
            decreases nblocks - l,
        {
            match self.map(dir, l) {
                Ok(Some((p, _))) => v.push((l, p)),
                Ok(None) => {}
                Err(e) => return Err(e),
            }
            l += 1;
        }
        Ok(v)
    }

    pub(crate) fn dir_blocks_htree(
        &mut self,
        dir: &Inode,
    ) -> (res: Result<Option<(Vec<(u32, u64)>, u8, bool, [u32; 4])>>)
        requires
            old(self).wf(),
            dir.valid(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).spec_same_layout(old(self)),
    {
        let bs = self.bs;
        if (dir.flags() & IFLAG_INDEX) == 0u32 {
            let has_dir_index = (le32(self.sb.as_slice(), SB_FEATURE_COMPAT) & COMPAT_DIR_INDEX) != 0u32;
            if has_dir_index && dir.size() == (bs as u64) {
                let p0 = match self.map(dir, 0u32) {
                    Ok(Some((p, _))) => p,
                    Ok(None) => return Ok(None),
                    Err(e) => return Err(e),
                };
                let mut out: Vec<(u32, u64)> = Vec::new();
                out.push((0u32, p0));
                let raw_ver = self.sb[SB_DEF_HASH_VERSION];
                let hver = if raw_ver <= 5u8 { raw_ver } else { DX_HASH_HALF_MD4 };
                let hash_unsigned = (le32(self.sb.as_slice(), SB_FLAGS) & EXT2_FLAGS_UNSIGNED_HASH) != 0u32;
                let hash_seed = [
                    le32(self.sb.as_slice(), SB_HASH_SEED),
                    le32(self.sb.as_slice(), SB_HASH_SEED + 4),
                    le32(self.sb.as_slice(), SB_HASH_SEED + 8),
                    le32(self.sb.as_slice(), SB_HASH_SEED + 12),
                ];
                return Ok(Some((out, hver, hash_unsigned, hash_seed)));
            }
            return Ok(None);
        }
        if dir.size() < 2u64 * (bs as u64) {
            return Ok(None);
        }
        let p0 = match self.map(dir, 0u32) {
            Ok(Some((p, _))) => p,
            Ok(None) => return Ok(None),
            Err(e) => return Err(e),
        };
        let root_blk = match self.read_block(p0) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let Some(info) = parse_dx_root_info(root_blk.as_slice(), bs) else {
            return Ok(None);
        };
        if info.indirect_levels > 1u8 {
            return Ok(None);
        }
        let (limit, count) = dx_count_limit(root_blk.as_slice(), 32usize);
        if count == 0usize || count > limit || 32usize + limit * 8usize > bs {
            return Ok(None);
        }
        let mut out: Vec<(u32, u64)> = Vec::new();
        out.push((0u32, p0));
        if info.indirect_levels == 0u8 {
            let mut i: usize = 0;
            while i < count
                invariant
                    0 <= i <= count <= limit,
                    32usize + limit * 8usize <= bs == self.bs == root_blk@.len(),
                    1024 <= bs && bs <= 65536,
                    self.wf(),
                    self.spec_same_layout(old(self)),
                    dir.valid(),
                decreases count - i,
            {
                proof {
                    assert(32usize + i * 8usize + 8usize <= bs) by (nonlinear_arith)
                        requires 0 <= i < count <= limit, 32usize + limit * 8usize <= bs;
                }
                let lblk = dx_entry_block(root_blk.as_slice(), 32usize, i);
                match self.map(dir, lblk) {
                    Ok(Some((p, _))) => out.push((lblk, p)),
                    Ok(None) => return Ok(None),
                    Err(e) => return Err(e),
                }
                i += 1usize;
            }
        } else {
            let mut i: usize = 0;
            while i < count
                invariant
                    0 <= i <= count <= limit,
                    32usize + limit * 8usize <= bs == self.bs == root_blk@.len(),
                    1024 <= bs && bs <= 65536,
                    self.wf(),
                    self.spec_same_layout(old(self)),
                    dir.valid(),
                decreases count - i,
            {
                proof {
                    assert(32usize + i * 8usize + 8usize <= bs) by (nonlinear_arith)
                        requires 0 <= i < count <= limit, 32usize + limit * 8usize <= bs;
                }
                let nlblk = dx_entry_block(root_blk.as_slice(), 32usize, i);
                let np = match self.map(dir, nlblk) {
                    Ok(Some((p, _))) => p,
                    Ok(None) => return Ok(None),
                    Err(e) => return Err(e),
                };
                let nblk = match self.read_block(np) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if !parse_dx_node_check(nblk.as_slice(), bs) {
                    return Ok(None);
                }
                let (nlim, ncnt) = dx_count_limit(nblk.as_slice(), 8usize);
                if ncnt == 0usize || ncnt > nlim || 8usize + nlim * 8usize > bs {
                    return Ok(None);
                }
                let mut j: usize = 0;
                while j < ncnt
                    invariant
                        0 <= j <= ncnt <= nlim,
                        8usize + nlim * 8usize <= bs == self.bs == nblk@.len(),
                        1024 <= bs && bs <= 65536,
                        self.wf(),
                        self.spec_same_layout(old(self)),
                        dir.valid(),
                    decreases ncnt - j,
                {
                    proof {
                        assert(8usize + j * 8usize + 8usize <= bs) by (nonlinear_arith)
                            requires 0 <= j < ncnt <= nlim, 8usize + nlim * 8usize <= bs;
                    }
                    let llblk = dx_entry_block(nblk.as_slice(), 8usize, j);
                    match self.map(dir, llblk) {
                        Ok(Some((lp, _))) => out.push((llblk, lp)),
                        Ok(None) => return Ok(None),
                        Err(e) => return Err(e),
                    }
                    j += 1usize;
                }
                i += 1usize;
            }
        }
        let hash_unsigned = (le32(self.sb.as_slice(), SB_FLAGS) & EXT2_FLAGS_UNSIGNED_HASH) != 0u32;
        let hash_seed = [
            le32(self.sb.as_slice(), SB_HASH_SEED),
            le32(self.sb.as_slice(), SB_HASH_SEED + 4),
            le32(self.sb.as_slice(), SB_HASH_SEED + 8),
            le32(self.sb.as_slice(), SB_HASH_SEED + 12),
        ];
        Ok(Some((out, info.hash_version, hash_unsigned, hash_seed)))
    }

    pub(crate) fn sorted_leaf_entries_cached(
        &mut self,
        p: u64,
        hv: u8,
        hu: bool,
        hseed: &[u32; 4],
        dots_first: bool,
    ) -> (res: Result<Arc<Vec<(usize, u32, usize, u8)>>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).spec_same_layout(old(self)),
            res matches Ok(arc) ==> Self::spec_sorted_dir_ents_ok((*arc)@, final(self).bs),
    {
        if let Some((df, arc)) = self.dir_sort_cache.get(&p) {
            if *df == dots_first {
                proof { Self::lemma_dir_sort_cache_get_ok(self.dir_sort_cache@, p, (*df, *arc), self.bs); }
                return Ok(Arc::clone(arc));
            }
        }
        let bs = self.bs;
        let blk = match self.read_block_ref(p) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        let sorted = htree_sorted_leaf_entries(blk, bs, hv, hu, hseed, dots_first)?;
        let arc = Arc::new(sorted);
        if self.dir_sort_cache.len() >= 64usize {
            self.dir_sort_cache.clear();
            proof { Self::lemma_dir_sort_cache_empty_wf(self.dir_sort_cache@, bs); }
        }
        let ghost pre_ds = self.dir_sort_cache@;
        let pair = (dots_first, Arc::clone(&arc));
        let _ = self.dir_sort_cache.insert(p, pair);
        proof { Self::lemma_dir_sort_cache_insert_wf(pre_ds, self.dir_sort_cache@, p, pair, bs); }
        Ok(arc)
    }

    pub(crate) fn readdir_inner(&mut self, dir: u32) -> (res: Result<Vec<DirEntry>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let d = match self.read_inode(dir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !d.is_dir() { return Err(Error::NotDir); }
        if d.links() == 0 { return Err(Error::NoEntry); }
        let bs = self.bs;
        let (blocks, htree_meta) = match self.dir_blocks_htree(&d) {
            Ok(Some((ht_blocks, hv, hu, hseed))) => (ht_blocks, Some((hv, hu, hseed))),
            Ok(None) => {
                let lin = match self.dir_blocks(&d) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                (lin, None)
            }
            Err(e) => return Err(e),
        };
        let single_dx = blocks.len() == 1usize;
        let mut out: Vec<DirEntry> = Vec::new();
        let mut bi: usize = 0;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                self.wf(),
                bs == self.bs,
                1024 <= bs && bs <= 65536,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
            if bi > 0usize || single_dx {
                if let Some((hv, hu, ref hseed)) = htree_meta {
                    let sorted = match self.sorted_leaf_entries_cached(p, hv, hu, hseed, single_dx) {
                        Ok(a) => a,
                        Err(e) => return Err(e),
                    };
                    let blk = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    let mut si: usize = 0;
                    while si < sorted.len()
                        invariant
                            0 <= si <= sorted@.len(),
                            blk@.len() == bs,
                            1024 <= bs && bs <= 65536,
                            Ext4::<D>::spec_sorted_dir_ents_ok((*sorted)@, bs),
                        decreases sorted@.len() - si,
                    {
                        let (o, ino, nl, ft) = sorted[si];
                        let name_s = self.decode_str(&blk.as_slice()[o + 8..o + 8 + nl]);
                        out.push(DirEntry {
                            ino,
                            ftype: ft,
                            name: name_s,
                        });
                        si += 1;
                    }
                    bi += 1;
                    continue;
                }
            }
            let blk = match self.read_block(p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let ents = dirblock_entries(blk.as_slice(), bs);
            let mut ei: usize = 0;
            while ei < ents.len()
                invariant
                    0 <= ei <= ents@.len(),
                    blk@.len() == bs,
                    1024 <= bs && bs <= 65536,
                    forall|i: int| 0 <= i < ents@.len() ==> spec_valid_dir_entry(#[trigger] ents@[i], bs as int),
                decreases ents@.len() - ei,
            {
                let e = ents[ei];
                proof {
                    assert(spec_valid_dir_entry(ents@[ei as int], bs as int));
                }
                if e.ino != 0 && e.name_len > 0 {
                    let name_s = self.decode_str(&blk.as_slice()[e.offset + 8..e.offset + 8 + e.name_len]);
                    out.push(DirEntry {
                        ino: e.ino,
                        ftype: e.file_type,
                        name: name_s,
                    });
                }
                ei += 1;
            }
            bi += 1;
        }
        Ok(out)
    }

    pub fn readdir(&mut self, dir: u32) -> (res: Result<Vec<DirEntry>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.readdir_inner(dir);
        self.check_err(r)
    }

    pub(crate) fn getdents64_into_inner(
        &mut self,
        dir: u32,
        start_idx: usize,
        dst: &mut [u8],
    ) -> (res: Result<(usize, usize, Stat)>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(dst)@.len() == old(dst)@.len(),
            res matches Ok((pos, _, _)) ==> pos <= old(dst)@.len(),
    {
        let d = match self.read_inode(dir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !d.is_dir() { return Err(Error::NotDir); }
        if d.links() == 0 { return Err(Error::NoEntry); }
        let dir_stat = self.inode_to_stat(dir, &d);
        let bs = self.bs;
        let (blocks, htree_meta) = match self.dir_blocks_htree(&d) {
            Ok(Some((ht_blocks, hv, hu, hseed))) => (ht_blocks, Some((hv, hu, hseed))),
            Ok(None) => {
                let lin = match self.dir_blocks(&d) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                (lin, None)
            }
            Err(e) => return Err(e),
        };
        let single_dx = blocks.len() == 1usize;
        let cap = dst.len();
        let mut pos: usize = 0;
        let mut cur: usize = 0;
        let mut bi: usize = 0;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                0 <= pos <= cap,
                cap == dst@.len(),
                cap == old(dst)@.len(),
                self.wf(),
                bs == self.bs,
                1024 <= bs && bs <= 65536,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
            let mut early_stop: u8 = 0;
            if bi > 0usize || single_dx {
                if let Some((hv, hu, ref hseed)) = htree_meta {
                    let sorted = match self.sorted_leaf_entries_cached(p, hv, hu, hseed, single_dx) {
                        Ok(a) => a,
                        Err(e) => return Err(e),
                    };
                    if cur <= start_idx && sorted.len() <= start_idx - cur {
                        cur += sorted.len();
                        bi += 1;
                        continue;
                    }
                    let blk = match self.read_block_ref(p) {
                        Ok(s) => s,
                        Err(e) => return Err(e),
                    };
                    let mut si: usize = 0;
                    while si < sorted.len()
                        invariant
                            0 <= si <= sorted@.len(),
                            blk@.len() == bs,
                            1024 <= bs && bs <= 65536,
                            0 <= pos <= cap,
                            cap == dst@.len(),
                            cap == old(dst)@.len(),
                            Ext4::<D>::spec_sorted_dir_ents_ok((*sorted)@, bs),
                        decreases sorted@.len() - si,
                    {
                        let (o, ino, nl, ft) = sorted[si];
                        if cur >= start_idx {
                            let s: usize = nl + 27usize;
                            let reclen = s & !7usize;
                            proof {
                                assert((s & !7usize) >= nl + 20usize) by (bit_vector)
                                    requires nl <= 255usize, s == (nl + 27usize) as usize;
                            }
                            if reclen > cap - pos {
                                if pos == 0 {
                                    early_stop = 1;
                                } else {
                                    early_stop = 2;
                                }
                                break;
                            }
                            let next_off = (cur.saturating_add(1)) as u64;
                            let dtype: u8 = match ft {
                                1 => 8,
                                2 => 4,
                                3 => 2,
                                4 => 6,
                                5 => 1,
                                6 => 12,
                                7 => 10,
                                _ => 0,
                            };
                            set32(dst, pos, ino);
                            set32(dst, pos + 4, 0u32);
                            set32(dst, pos + 8, (next_off & 0xffff_ffffu64) as u32);
                            set32(dst, pos + 12, ((next_off >> 32u64) & 0xffff_ffffu64) as u32);
                            set16(dst, pos + 16, reclen as u16);
                            dst[pos + 18] = dtype;
                            copy_bytes_at(dst, pos + 19, &blk[o + 8..o + 8 + nl]);
                            let mut zi = pos + 19 + nl;
                            let zend = pos + reclen;
                            while zi < zend
                                invariant
                                    pos + 19 + nl <= zi <= zend <= cap,
                                    cap == dst@.len(),
                                decreases zend - zi,
                            {
                                dst[zi] = 0u8;
                                zi += 1;
                            }
                            pos += reclen;
                        }
                        cur = cur.saturating_add(1);
                        si += 1;
                    }
                    if early_stop == 1 {
                        return Err(Error::Invalid);
                    }
                    if early_stop == 2 {
                        return Ok((pos, cur, dir_stat));
                    }
                    bi += 1;
                    continue;
                }
            }
            let blk = match self.read_block_ref(p) {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            let mut o: usize = 0;
            while o + 8 <= bs
                invariant
                    0 <= o <= bs,
                    bs == blk@.len(),
                    1024 <= bs && bs <= 65536,
                    0 <= pos <= cap,
                    cap == dst@.len(),
                    cap == old(dst)@.len(),
                decreases bs - o,
            {
                let ino = le32(blk, o);
                let rl = le16(blk, o + 4) as usize;
                let nl = blk[o + 6] as usize;
                let ft = blk[o + 7];
                if rl < 8 || (rl % 4) != 0 || o + rl > bs {
                    break;
                }
                if ino != 0 && nl > 0 && 8 + nl <= rl {
                    if cur >= start_idx {
                        let s: usize = nl + 27usize;
                        let reclen = s & !7usize;
                        proof {
                            assert((s & !7usize) >= nl + 20usize) by (bit_vector)
                                requires nl <= 255usize, s == (nl + 27usize) as usize;
                        }
                        if reclen > cap - pos {
                            if pos == 0 {
                                early_stop = 1;
                            } else {
                                early_stop = 2;
                            }
                            break;
                        }
                        let next_off = (cur.saturating_add(1)) as u64;
                        let dtype: u8 = match ft {
                            1 => 8,
                            2 => 4,
                            3 => 2,
                            4 => 6,
                            5 => 1,
                            6 => 12,
                            7 => 10,
                            _ => 0,
                        };
                        set32(dst, pos, ino);
                        set32(dst, pos + 4, 0u32);
                        set32(dst, pos + 8, (next_off & 0xffff_ffffu64) as u32);
                        set32(dst, pos + 12, ((next_off >> 32u64) & 0xffff_ffffu64) as u32);
                        set16(dst, pos + 16, reclen as u16);
                        dst[pos + 18] = dtype;
                        copy_bytes_at(dst, pos + 19, &blk[o + 8..o + 8 + nl]);
                        let mut zi = pos + 19 + nl;
                        let zend = pos + reclen;
                        while zi < zend
                            invariant
                                pos + 19 + nl <= zi <= zend <= cap,
                                cap == dst@.len(),
                            decreases zend - zi,
                        {
                            dst[zi] = 0u8;
                            zi += 1;
                        }
                        pos += reclen;
                    }
                    cur = cur.saturating_add(1);
                }
                o += rl;
            }
            if early_stop == 1 {
                return Err(Error::Invalid);
            }
            if early_stop == 2 {
                return Ok((pos, cur, dir_stat));
            }
            bi += 1;
        }
        Ok((pos, cur, dir_stat))
    }

    /// Encode `getdents64` records directly from cached directory blocks without heap `String` / `Vec<DirEntry>` allocations.
    pub fn getdents64_into(
        &mut self,
        dir: u32,
        start_idx: usize,
        dst: &mut [u8],
    ) -> (res: Result<(usize, usize, Stat)>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(dst)@.len() == old(dst)@.len(),
            res matches Ok((pos, _, _)) ==> pos <= old(dst)@.len(),
    {
        let r = self.getdents64_into_inner(dir, start_idx, dst);
        self.check_err(r)
    }

    pub(crate) fn lookup_in_dir(&mut self, d: &Inode, name: &[u8]) -> (res: Result<u32>)
        requires
            old(self).wf(),
            d.valid(),
            d.raw@.len() == old(self).inode_size,
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            res matches Ok(ino) ==> ino != 0,
    {
        if !d.is_dir() { return Err(Error::NotDir); }
        if d.links() == 0 { return Err(Error::NoEntry); }
        let casefold = (d.flags() & IFLAG_CASEFOLD) != 0;
        if (d.flags() & IFLAG_INDEX) != 0 {
            match self.htree_lookup(d, name) {
                Ok(ino) => return Ok(ino),
                Err(Error::NoEntry) if casefold => {}
                Err(e) => return Err(e),
            }
        }
        let bs = self.bs;
        if d.size() == (bs as u64) {
            if let Some((p, _)) = match self.map(d, 0u32) {
                Ok(x) => x,
                Err(e) => return Err(e),
            } {
                let blk = match self.read_block_ref(p) {
                    Ok(s) => s,
                    Err(e) => return Err(e),
                };
                if let Some(ino) = dirblock_lookup(blk, bs, name) {
                    return Ok(ino);
                }
                if casefold {
                    if let Some(ino) = dirblock_lookup_casefold(blk, bs, name) {
                        return Ok(ino);
                    }
                }
            }
            return Err(Error::NoEntry);
        }
        let blocks = match self.dir_blocks(d) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut bi: usize = 0;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                self.wf(),
                self.spec_same_geom(old(self)),
                bs == self.bs,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
            let blk = match self.read_block_ref(p) {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            if let Some(ino) = dirblock_lookup(blk, bs, name) {
                return Ok(ino);
            }
            bi += 1;
        }
        if casefold {
            let mut bi2: usize = 0;
            while bi2 < blocks.len()
                invariant
                    0 <= bi2 <= blocks@.len(),
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    bs == self.bs,
                decreases blocks@.len() - bi2,
            {
                let p = blocks[bi2].1;
                let blk = match self.read_block_ref(p) {
                    Ok(s) => s,
                    Err(e) => return Err(e),
                };
                if let Some(ino) = dirblock_lookup_casefold(blk, bs, name) {
                    return Ok(ino);
                }
                bi2 += 1;
            }
        }
        Err(Error::NoEntry)
    }

    pub(crate) fn lookup_bytes(&mut self, dir: u32, name: &[u8]) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            res matches Ok(ino) ==> ino != 0,
    {
        let d = match self.read_inode(dir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        self.lookup_in_dir(&d, name)
    }

    pub fn lookup(&mut self, dir: u32, name: &str) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.lookup_bytes(dir, name.as_bytes());
        self.check_err(r)
    }

    pub(crate) fn find_child_name_inner(&mut self, dir: u32, child: u32) -> (res: Result<Option<String>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if child == 0 {
            return Ok(None);
        }
        let d = match self.read_inode(dir) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if !d.is_dir() { return Err(Error::NotDir); }
        if d.links() == 0 { return Err(Error::NoEntry); }
        let bs = self.bs;
        let blocks = match self.dir_blocks(&d) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut bi: usize = 0;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                self.wf(),
                bs == self.bs,
                child != 0,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
            let blk = match self.read_block(p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if let Some((ns, ne)) = dirblock_find_child(blk.as_slice(), bs, child) {
                return Ok(Some(self.decode_str(&blk.as_slice()[ns..ne])));
            }
            bi += 1;
        }
        Ok(None)
    }

    pub fn find_child_name(&mut self, dir: u32, child: u32) -> (res: Result<Option<String>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if child == 0 {
            return Ok(None);
        }
        let r = self.find_child_name_inner(dir, child);
        self.check_err(r)
    }

    /// Resolve an absolute path within this filesystem (no symlinks followed).
    pub fn resolve(&mut self, path: &str) -> (res: Result<u32>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let mut ino = ROOT_INO;
        let pb = path.as_bytes();
        let mut i: usize = 0;
        while i < pb.len()
            invariant
                0 <= i <= pb@.len(),
                self.wf(),
            decreases pb@.len() - i,
        {
            let ghost prev_i = i;
            while i < pb.len() && pb[i] == b'/'
                invariant prev_i <= i <= pb@.len(),
                decreases pb@.len() - i,
            {
                i += 1;
            }
            let start = i;
            while i < pb.len() && pb[i] != b'/'
                invariant start <= i <= pb@.len(),
                decreases pb@.len() - i,
            {
                i += 1;
            }
            proof {
                assert(i > prev_i);
            }
            if i > start {
                let r = self.lookup_bytes(ino, &pb[start..i]);
                ino = match self.check_err(r) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
            }
        }
        Ok(ino)
    }


    pub(crate) fn dirblock_insert(
        &mut self,
        pblk: u64,
        blk: &mut [u8],
        seed: u32,
        name: &[u8],
        ino: u32,
        ftype: u8,
    ) -> (res: Result<bool>)
        requires
            old(self).wf(),
            old(self).bs <= old(blk)@.len(),
            name@.len() <= 255,
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(self).csum == old(self).csum,
            final(self).csum_seed == old(self).csum_seed,
            final(self).huge_file == old(self).huge_file,
            final(self).gdt_block == old(self).gdt_block,
            final(self).sb@ == old(self).sb@,
            final(self).gdt@ == old(self).gdt@,
            final(blk)@.len() == old(blk)@.len(),
            (res.is_ok() && res.unwrap()
                && ino != 0u32
                && 1 <= name@.len()
                && spec_dirblock_valid_from(old(blk)@, 0, spec_dirblock_usable(old(self).bs as int, old(self).csum))
                && (old(self).csum ==> spec_dirblock_csum_tail(old(blk)@, old(self).bs as int))
                && spec_dirblock_lookup_from(old(blk)@, 0, spec_dirblock_usable(old(self).bs as int, old(self).csum), name@).is_none())
                ==> (
                    spec_dirblock_valid_from(final(blk)@, 0, old(self).bs as int)
                    && (old(self).csum ==> spec_dirblock_csum_tail(final(blk)@, old(self).bs as int))
                    && spec_dirblock_lookup_from(final(blk)@, 0, old(self).bs as int, name@) == Some(ino)
                ),
    {
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && self.active_txn.is_some();
        if dirblock_try_insert_ex(blk, self.bs, seed, self.csum, !defer_csum, name, ino, ftype) {
            match self.write_block(pblk, &blk[..self.bs]) {
                Ok(()) => {
                    if defer_csum {
                        self.dirty_dir_csum.insert(pblk, seed);
                    }
                    Ok(true)
                }
                Err(e) => Err(e),
            }
        } else {
            Ok(false)
        }
    }

    pub(crate) fn write_dir_block_csum(&mut self, p: u64, blk: Vec<u8>, defer_csum: bool, seed: u32) -> (res: Result<()>)
        requires
            old(self).wf(),
            blk@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        match self.write_block_owned(p, blk) {
            Ok(()) => {
                if defer_csum {
                    self.dirty_dir_csum.insert(p, seed);
                }
                Ok(())
            }
            Err(e) => Err(e),
        }
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(25)]
    pub(crate) fn add_entry(&mut self, dir: &mut Inode, name: &str, ino: u32, ftype: u8) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(dir).valid(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(dir).ino == old(dir).ino,
            final(dir).raw@.len() == old(dir).raw@.len(),
    {
        let nbytes = name.as_bytes();
        if nbytes.len() > 255usize { return Err(Error::NameTooLong); }
        let bs = self.bs;
        let seed = dir.seed(self.csum_seed);
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && self.active_txn.is_some();
        if (dir.flags() & IFLAG_INDEX) == 0u32 {
            if dir.size() == (bs as u64) {
                if let Some((p, _)) = match self.map(dir, 0u32) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                } {
                    let mut blk = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if dirblock_try_insert_ex(blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes, ino, ftype) {
                        return self.write_dir_block_csum(p, blk, defer_csum, seed);
                    }
                }
            } else {
                let blocks = match self.dir_blocks(dir) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                let mut bi: usize = blocks.len();
                while bi > 0usize
                    invariant
                        0 <= bi <= blocks@.len(),
                        self.wf(),
                        bs == self.bs,
                        self.bs == old(self).bs,
                        self.groups == old(self).groups,
                        self.bpg == old(self).bpg,
                        self.ipg == old(self).ipg,
                        self.inode_size == old(self).inode_size,
                        self.desc_size == old(self).desc_size,
                        self.first_data_block == old(self).first_data_block,
                        self.blocks_count == old(self).blocks_count,
                        self.inodes_count == old(self).inodes_count,
                        dir.valid(),
                        dir.ino == old(dir).ino,
                        dir.raw@.len() == old(dir).raw@.len(),
                        nbytes@.len() <= 255usize,
                    decreases bi,
                {
                    bi -= 1usize;
                    let p = blocks[bi].1;
                    let mut blk = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if dirblock_try_insert_ex(blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes, ino, ftype) {
                        return self.write_dir_block_csum(p, blk, defer_csum, seed);
                    }
                }
            }
            let has_dir_index = (le32(self.sb.as_slice(), SB_FEATURE_COMPAT) & COMPAT_DIR_INDEX) != 0u32;
            let mut promoted = false;
            if has_dir_index && dir.size() == (bs as u64) {
                let p0 = match self.map(dir, 0u32) {
                    Ok(Some((p, _))) => p,
                    Ok(None) => return Err(Error::Corrupt("dir block 0 missing")),
                    Err(e) => return Err(e),
                };
                let mut blk0 = match self.read_block(p0) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                let mut leaf = vec![0u8; bs];
                let raw_ver = self.sb[SB_DEF_HASH_VERSION];
                let hver = if raw_ver <= 5u8 { raw_ver } else { DX_HASH_HALF_MD4 };
                if dx_promote_root_to_leaf(blk0.as_mut_slice(), leaf.as_mut_slice(), bs, seed, self.csum, hver) {
                    let mut probe_leaf = slice_to_vec(leaf.as_slice());
                    let fits_one = dirblock_try_insert(probe_leaf.as_mut_slice(), bs, seed, self.csum, nbytes, ino, ftype);
                    let free_cnt = self.statfs().1;
                    if fits_one || free_cnt >= 2u64 {
                        let goal = p0.saturating_add(1u64);
                        let leaf_p = match self.alloc_mapped(dir, 1u32, goal) {
                            Ok(p) => p,
                            Err(e) => return Err(e),
                        };
                        dir.set_size(2u64 * (bs as u64));
                        let f = dir.flags() | IFLAG_INDEX;
                        dir.set_iflags(f);
                        match self.write_block(p0, blk0.as_slice()) {
                            Ok(()) => {
                                self.dirty_dir_csum.remove(&p0);
                            }
                            Err(e) => return Err(e),
                        }
                        match self.write_block(leaf_p, leaf.as_slice()) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                        if dir.raw.len() == self.inode_size {
                            match self.write_inode(dir) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                        }
                        promoted = true;
                    }
                } else {
                    return Err(Error::Corrupt("failed to promote directory to htree"));
                }
            }
            if !promoted {
                let l64 = dir.size() / (bs as u64);
                if l64 > (u32::MAX as u64) {
                    return Err(Error::NoSpace);
                }
                let l = l64 as u32;
                let goal = if l > 0u32 {
                    match self.map(dir, l - 1u32) {
                        Ok(Some((p, _))) => p.saturating_add(1u64),
                        Ok(None) => 0u64,
                        Err(e) => return Err(e),
                    }
                } else {
                    0u64
                };
                let p = match self.alloc_mapped(dir, l, goal) {
                    Ok(x) => x,
                    Err(e) => return Err(e),
                };
                let blk = dirblock_init_single(seed, bs, self.csum, ino, ftype, nbytes);
                match self.write_block(p, blk.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                let sz = dir.size().saturating_add(bs as u64);
                dir.set_size(sz);
                return Ok(());
            }
        }

        // Htree indexed insertion
        self.add_entry_htree(dir, nbytes, ino, ftype, seed)
    }


    pub(crate) fn remove_entry(&mut self, dir: &mut Inode, name: &str) -> (res: Result<u32>)
        requires
            old(self).wf(),
            old(dir).valid(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
            final(dir).ino == old(dir).ino,
            final(dir).raw@.len() == old(dir).raw@.len(),
    {
        let nbytes = name.as_bytes();
        let bs = self.bs;
        let seed = dir.seed(self.csum_seed);
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && self.active_txn.is_some();
        if (dir.flags() & IFLAG_INDEX) != 0u32 {
            let p0 = match self.map(dir, 0u32) {
                Ok(Some((p, _))) => p,
                Ok(None) => return Err(Error::Corrupt("dx_root missing")),
                Err(e) => return Err(e),
            };
            let root_blk = match self.read_block(p0) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let info = match parse_dx_root_info(root_blk.as_slice(), bs) {
                Some(i) => i,
                None => return Err(Error::Corrupt("invalid dx_root")),
            };
            let hash_unsigned = (le32(self.sb.as_slice(), SB_FLAGS) & EXT2_FLAGS_UNSIGNED_HASH) != 0u32;
            let hash_seed = [
                le32(self.sb.as_slice(), SB_HASH_SEED),
                le32(self.sb.as_slice(), SB_HASH_SEED + 4),
                le32(self.sb.as_slice(), SB_HASH_SEED + 8),
                le32(self.sb.as_slice(), SB_HASH_SEED + 12),
            ];
            let (h, _) = match dirhash(info.hash_version, hash_unsigned, &hash_seed, nbytes) {
                Some(x) => x,
                None => return Err(Error::Unsupported("dir hash version")),
            };
            let (mut frames, _, mut leaf_pblk, mut leaf_blk, _, _, _, _) = match self.htree_descend(dir, h) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            let max_l_raw = dir.size() / (bs as u64);
            let max_leaves = if max_l_raw == 0u64 { 1u64 } else { max_l_raw };
            let mut li: u64 = 0u64;
            while li < max_leaves
                invariant
                    0 <= li <= max_leaves,
                    leaf_blk@.len() == bs,
                    frames@.len() >= 1,
                    self.wf(),
                    bs == self.bs,
                    self.bs == old(self).bs,
                    self.groups == old(self).groups,
                    self.bpg == old(self).bpg,
                    self.ipg == old(self).ipg,
                    self.inode_size == old(self).inode_size,
                    self.desc_size == old(self).desc_size,
                    self.first_data_block == old(self).first_data_block,
                    self.blocks_count == old(self).blocks_count,
                    self.inodes_count == old(self).inodes_count,
                    dir.valid(),
                    forall|i: int| 0 <= i < frames@.len() ==> ({
                        let f = #[trigger] frames@[i];
                        let blk = f.2@;
                        let off = f.3;
                        let at = f.4;
                        let lim = spec_le16(blk, off as int) as usize;
                        let cnt = spec_le16(blk, (off + 2) as int) as usize;
                        blk.len() == bs
                            && (off == 32usize || off == 8usize)
                            && 1 <= cnt && cnt <= lim
                            && off + lim * 8 <= bs
                            && at < cnt
                    }),
                decreases max_leaves - li,
            {
                if let Some(eino) = dirblock_try_remove_ex(leaf_blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes) {
                    match self.write_block_owned(leaf_pblk, leaf_blk) {
                        Ok(()) => {
                            if defer_csum {
                                self.dirty_dir_csum.insert(leaf_pblk, seed);
                            }
                            return Ok(eino);
                        }
                        Err(e) => return Err(e),
                    }
                }
                match self.htree_advance_cont(dir, seed, h, &mut frames, false) {
                    Ok(Some((np, next_blk))) => {
                        leaf_pblk = np;
                        leaf_blk = next_blk;
                    }
                    Ok(None) => break,
                    Err(e) => return Err(e),
                }
                li += 1;
            }
            return Err(Error::NoEntry);
        }
        if dir.size() == (bs as u64) {
            if let Some((p, _)) = match self.map(dir, 0u32) {
                Ok(x) => x,
                Err(e) => return Err(e),
            } {
                let mut blk = match self.read_block(p) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                if let Some(eino) = dirblock_try_remove_ex(blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes) {
                    match self.write_block_owned(p, blk) {
                        Ok(()) => {
                            if defer_csum {
                                self.dirty_dir_csum.insert(p, seed);
                            }
                            return Ok(eino);
                        }
                        Err(e) => return Err(e),
                    }
                }
            }
            return Err(Error::NoEntry);
        }
        let blocks = match self.dir_blocks(dir) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut bi: usize = 0usize;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                self.wf(),
                bs == self.bs,
                self.bs == old(self).bs,
                self.groups == old(self).groups,
                self.bpg == old(self).bpg,
                self.ipg == old(self).ipg,
                self.inode_size == old(self).inode_size,
                self.desc_size == old(self).desc_size,
                self.first_data_block == old(self).first_data_block,
                self.blocks_count == old(self).blocks_count,
                self.inodes_count == old(self).inodes_count,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
            let mut blk = match self.read_block(p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if let Some(eino) = dirblock_try_remove_ex(blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes) {
                match self.write_block_owned(p, blk) {
                    Ok(()) => {
                        if defer_csum {
                            self.dirty_dir_csum.insert(p, seed);
                        }
                        return Ok(eino);
                    }
                    Err(e) => return Err(e),
                }
            }
            bi += 1;
        }
        Err(Error::NoEntry)
    }

    pub(crate) fn dir_is_empty(&mut self, dir: &Inode) -> (res: Result<bool>)
        requires
            old(self).wf(),
            dir.valid(),
        ensures
            final(self).wf(),
            final(self).bs == old(self).bs,
            final(self).groups == old(self).groups,
            final(self).bpg == old(self).bpg,
            final(self).ipg == old(self).ipg,
            final(self).inode_size == old(self).inode_size,
            final(self).desc_size == old(self).desc_size,
            final(self).first_data_block == old(self).first_data_block,
            final(self).blocks_count == old(self).blocks_count,
            final(self).inodes_count == old(self).inodes_count,
    {
        let blocks = match self.dir_blocks(dir) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut bi: usize = 0usize;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                self.wf(),
                self.bs == old(self).bs,
                self.groups == old(self).groups,
                self.bpg == old(self).bpg,
                self.ipg == old(self).ipg,
                self.inode_size == old(self).inode_size,
                self.desc_size == old(self).desc_size,
                self.first_data_block == old(self).first_data_block,
                self.blocks_count == old(self).blocks_count,
                self.inodes_count == old(self).inodes_count,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
            let blk = match self.read_block(p) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if !dirblock_is_empty(blk.as_slice(), self.bs) {
                return Ok(false);
            }
            bi += 1;
        }
        Ok(true)
    }

}

} // verus!
