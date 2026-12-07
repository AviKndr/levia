// SPDX-License-Identifier: Apache-2.0
//! HTree indexed directory descent, collision continuation, lookup, and indexed insertion.

use alloc::vec;
use alloc::vec::Vec;
use crate::dirblock::{dirblock_lookup, dirblock_try_insert};
use crate::htree::{
    dirhash, dx_bsearch, dx_count_limit, dx_csum_set, dx_csum_verify, dx_entry_block,
    dx_entry_hash, dx_grow_root_buf, dx_insert_at, dx_split_leaf_buf, dx_split_node_buf,
    parse_dx_node_check, parse_dx_root_info, EXT2_FLAGS_UNSIGNED_HASH,
};
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- directory entries & Htree --------------------------------------------

    pub(crate) fn htree_descend_with_root(
        &mut self,
        dir: &Inode,
        hash: u32,
        p0: u64,
        root_blk: Vec<u8>,
        info: crate::htree::DxRootInfo,
        verify_root: bool,
    ) -> (res: Result<(Vec<(u32, u64, Vec<u8>, usize, usize)>, u32, u64, Vec<u8>, u8, bool, [u32; 4], u8)>)
        requires
            old(self).wf(),
            dir.valid(),
            root_blk@.len() == old(self).bs,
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
            res matches Ok((frames, _, _, leaf_blk, _, _, _, ind_lvl)) ==> ({
                let bs = final(self).bs;
                frames@.len() >= 1
                    && frames@.len() == (ind_lvl as int) + 1
                    && ind_lvl <= 2u8
                    && leaf_blk@.len() == bs
                    && forall|i: int| 0 <= i < frames@.len() ==> ({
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
                    })
            }),
    {
        let bs = self.bs;
        let seed = dir.seed(self.csum_seed);
        if verify_root && self.csum && !dx_csum_verify(seed, bs, true, root_blk.as_slice(), true) {
            return Err(Error::Corrupt("dx_root checksum"));
        }
        if info.indirect_levels > 2u8 {
            return Err(Error::Corrupt("htree indirect levels > 2"));
        }
        let hash_unsigned = (le32(self.sb.as_slice(), SB_FLAGS) & EXT2_FLAGS_UNSIGNED_HASH) != 0u32;
        let hash_seed = [
            le32(self.sb.as_slice(), SB_HASH_SEED),
            le32(self.sb.as_slice(), SB_HASH_SEED + 4),
            le32(self.sb.as_slice(), SB_HASH_SEED + 8),
            le32(self.sb.as_slice(), SB_HASH_SEED + 12),
        ];

        let max_lvl = (info.indirect_levels as usize) + 1usize;
        let mut frames: Vec<(u32, u64, Vec<u8>, usize, usize)> = Vec::with_capacity(max_lvl);
        let mut cur_lblk: u32 = 0u32;
        let mut cur_pblk: u64 = p0;
        let mut cur_blk = root_blk;
        let mut lvl: usize = 0;
        while lvl < max_lvl
            invariant
                0 <= lvl <= max_lvl,
                max_lvl == (info.indirect_levels as usize) + 1usize <= 3usize,
                frames@.len() == lvl,
                cur_blk@.len() == bs,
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
                self.csum == old(self).csum,
                self.csum_seed == old(self).csum_seed,
                self.huge_file == old(self).huge_file,
                self.gdt_block == old(self).gdt_block,
                self.sb@ == old(self).sb@,
                self.gdt@ == old(self).gdt@,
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
            decreases max_lvl - lvl,
        {
            let count_off = if lvl == 0usize { 32usize } else { 8usize };
            if lvl > 0usize {
                if !parse_dx_node_check(cur_blk.as_slice(), bs) {
                    return Err(Error::Corrupt("invalid dx_node"));
                }
                if self.csum && !dx_csum_verify(seed, bs, true, cur_blk.as_slice(), false) {
                    return Err(Error::Corrupt("dx_node checksum"));
                }
            }
            let (limit, count) = dx_count_limit(cur_blk.as_slice(), count_off);
            if count == 0usize || count > limit || count_off + limit * 8usize > bs {
                return Err(Error::Corrupt("invalid dx_node count/limit"));
            }
            let (at, _, child_lblk) = dx_bsearch(cur_blk.as_slice(), count_off, count, hash);
            frames.push((cur_lblk, cur_pblk, cur_blk, count_off, at));
            let next_pblk = match self.map(dir, child_lblk) {
                Ok(Some((p, _))) => p,
                Ok(None) => return Err(Error::Corrupt("htree child missing")),
                Err(e) => return Err(e),
            };
            let next_blk = match self.read_block(next_pblk) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            cur_lblk = child_lblk;
            cur_pblk = next_pblk;
            cur_blk = next_blk;
            lvl += 1;
        }
        Ok((frames, cur_lblk, cur_pblk, cur_blk, info.hash_version, hash_unsigned, hash_seed, info.indirect_levels))
    }

    pub(crate) fn htree_descend(
        &mut self,
        dir: &Inode,
        hash: u32,
    ) -> (res: Result<(Vec<(u32, u64, Vec<u8>, usize, usize)>, u32, u64, Vec<u8>, u8, bool, [u32; 4], u8)>)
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
            final(self).csum == old(self).csum,
            final(self).csum_seed == old(self).csum_seed,
            final(self).huge_file == old(self).huge_file,
            final(self).gdt_block == old(self).gdt_block,
            final(self).sb@ == old(self).sb@,
            final(self).gdt@ == old(self).gdt@,
            res matches Ok((frames, _, _, leaf_blk, _, _, _, ind_lvl)) ==> ({
                let bs = final(self).bs;
                frames@.len() >= 1
                    && frames@.len() == (ind_lvl as int) + 1
                    && ind_lvl <= 2u8
                    && leaf_blk@.len() == bs
                    && forall|i: int| 0 <= i < frames@.len() ==> ({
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
                    })
            }),
    {
        let bs = self.bs;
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
        self.htree_descend_with_root(dir, hash, p0, root_blk, info, true)
    }

    pub(crate) fn htree_advance_cont(
        &mut self,
        dir: &Inode,
        seed: u32,
        h: u32,
        frames: &mut Vec<(u32, u64, Vec<u8>, usize, usize)>,
        check_csum: bool,
    ) -> (res: Result<Option<(u64, Vec<u8>)>>)
        requires
            old(self).wf(),
            dir.valid(),
            old(frames)@.len() >= 1,
            forall|i: int| 0 <= i < old(frames)@.len() ==> ({
                let f = #[trigger] old(frames)@[i];
                let blk = f.2@;
                let off = f.3;
                let at = f.4;
                let lim = spec_le16(blk, off as int) as usize;
                let cnt = spec_le16(blk, (off + 2) as int) as usize;
                blk.len() == old(self).bs
                    && (off == 32usize || off == 8usize)
                    && 1 <= cnt && cnt <= lim
                    && off + lim * 8 <= old(self).bs
                    && at < cnt
            }),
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
            final(frames)@.len() == old(frames)@.len(),
            forall|i: int| 0 <= i < final(frames)@.len() ==> ({
                let f = #[trigger] final(frames)@[i];
                let blk = f.2@;
                let off = f.3;
                let at = f.4;
                let lim = spec_le16(blk, off as int) as usize;
                let cnt = spec_le16(blk, (off + 2) as int) as usize;
                blk.len() == final(self).bs
                    && (off == 32usize || off == 8usize)
                    && 1 <= cnt && cnt <= lim
                    && off + lim * 8 <= final(self).bs
                    && at < cnt
            }),
            res matches Ok(Some((_, ref blk))) ==> blk@.len() == final(self).bs,
    {
        let bs = self.bs;
        let mut adv = frames.len();
        let mut next_lblk: Option<u32> = None;
        while adv > 0usize
            invariant
                0 <= adv <= frames@.len(),
                frames@.len() == old(frames)@.len(),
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
                self.csum == old(self).csum,
                self.csum_seed == old(self).csum_seed,
                self.huge_file == old(self).huge_file,
                self.gdt_block == old(self).gdt_block,
                self.sb@ == old(self).sb@,
                self.gdt@ == old(self).gdt@,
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
            decreases adv,
        {
            let lvl = adv - 1usize;
            let count_off = frames[lvl].3;
            let (_, count) = dx_count_limit(frames[lvl].2.as_slice(), count_off);
            let next_at = frames[lvl].4 + 1usize;
            if next_at < count {
                proof {
                    let f_lvl = frames@[lvl as int];
                    let lim_lvl = spec_le16(f_lvl.2@, count_off as int) as usize;
                    assert(next_at < lim_lvl && count_off + lim_lvl * 8 <= f_lvl.2@.len());
                    assert(count_off + next_at * 8 + 8 <= count_off + lim_lvl * 8) by (nonlinear_arith)
                        requires next_at < lim_lvl;
                }
                let next_hash = dx_entry_hash(frames[lvl].2.as_slice(), count_off, next_at);
                if (next_hash & !1u32) == h {
                    let old_f = &frames[lvl];
                    let nl_cur = old_f.0;
                    let np_cur = old_f.1;
                    let nblk_cur = slice_to_vec(old_f.2.as_slice());
                    frames[lvl] = (nl_cur, np_cur, nblk_cur, count_off, next_at);
                    let mut cur_c = dx_entry_block(frames[lvl].2.as_slice(), count_off, next_at);
                    let mut dl = lvl + 1usize;
                    while dl < frames.len()
                        invariant
                            lvl + 1 <= dl <= frames@.len(),
                            frames@.len() == old(frames)@.len(),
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
                            self.csum == old(self).csum,
                            self.csum_seed == old(self).csum_seed,
                            self.huge_file == old(self).huge_file,
                            self.gdt_block == old(self).gdt_block,
                            self.sb@ == old(self).sb@,
                            self.gdt@ == old(self).gdt@,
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
                        decreases frames@.len() - dl,
                    {
                        let cp = match self.map(dir, cur_c) {
                            Ok(Some((p, _))) => p,
                            Ok(None) => return Err(Error::Corrupt("htree cont node missing")),
                            Err(e) => return Err(e),
                        };
                        let cblk = match self.read_block(cp) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        };
                        if check_csum {
                            if !parse_dx_node_check(cblk.as_slice(), bs) {
                                return Err(Error::Corrupt("invalid dx_node"));
                            }
                            if self.csum && !dx_csum_verify(seed, bs, true, cblk.as_slice(), false) {
                                return Err(Error::Corrupt("dx_node checksum"));
                            }
                        }
                        let (clim, ccnt) = dx_count_limit(cblk.as_slice(), 8usize);
                        if ccnt == 0usize || ccnt > clim || 8usize + clim * 8usize > bs {
                            return Err(Error::Corrupt("invalid dx_node count"));
                        }
                        cur_c = dx_entry_block(cblk.as_slice(), 8usize, 0usize);
                        let f_lblk = frames[dl].0;
                        frames[dl] = (f_lblk, cp, cblk, 8usize, 0usize);
                        dl += 1;
                    }
                    next_lblk = Some(cur_c);
                }
                break;
            }
            adv -= 1usize;
        }
        match next_lblk {
            None => Ok(None),
            Some(nl) => {
                let lp = match self.map(dir, nl) {
                    Ok(Some((p, _))) => p,
                    Ok(None) => return Err(Error::Corrupt("htree cont leaf missing")),
                    Err(e) => return Err(e),
                };
                let leaf = match self.read_block(lp) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                Ok(Some((lp, leaf)))
            }
        }
    }

    pub(crate) fn htree_lookup(&mut self, dir: &Inode, name: &[u8]) -> (res: Result<u32>)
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
            final(self).csum == old(self).csum,
            final(self).csum_seed == old(self).csum_seed,
            final(self).huge_file == old(self).huge_file,
            final(self).gdt_block == old(self).gdt_block,
            final(self).sb@ == old(self).sb@,
            final(self).gdt@ == old(self).gdt@,
            res matches Ok(ino) ==> ino != 0,
    {
        let bs = self.bs;
        let seed = dir.seed(self.csum_seed);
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
        if self.csum && !dx_csum_verify(seed, bs, true, root_blk.as_slice(), true) {
            return Err(Error::Corrupt("dx_root checksum"));
        }
        let is_dot = name.len() == 1usize && name[0] == b'.';
        let is_dotdot = name.len() == 2usize && name[0] == b'.' && name[1] == b'.';
        if is_dot || is_dotdot {
            return match dirblock_lookup(root_blk.as_slice(), bs, name) {
                Some(ino) => Ok(ino),
                None => Err(Error::NoEntry),
            };
        }
        let hash_unsigned = (le32(self.sb.as_slice(), SB_FLAGS) & EXT2_FLAGS_UNSIGNED_HASH) != 0u32;
        let hash_seed = [
            le32(self.sb.as_slice(), SB_HASH_SEED),
            le32(self.sb.as_slice(), SB_HASH_SEED + 4),
            le32(self.sb.as_slice(), SB_HASH_SEED + 8),
            le32(self.sb.as_slice(), SB_HASH_SEED + 12),
        ];
        let (h, _) = match dirhash(info.hash_version, hash_unsigned, &hash_seed, name) {
            Some(x) => x,
            None => return Err(Error::Unsupported("dir hash version")),
        };
        let (mut frames, _, _, mut leaf_blk, _, _, _, _) = match self.htree_descend_with_root(dir, h, p0, root_blk, info, false) {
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
                self.csum == old(self).csum,
                self.csum_seed == old(self).csum_seed,
                self.huge_file == old(self).huge_file,
                self.gdt_block == old(self).gdt_block,
                self.sb@ == old(self).sb@,
                self.gdt@ == old(self).gdt@,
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
            if let Some(ino) = dirblock_lookup(leaf_blk.as_slice(), bs, name) {
                return Ok(ino);
            }
            match self.htree_advance_cont(dir, seed, h, &mut frames, true) {
                Ok(Some((_, next_blk))) => leaf_blk = next_blk,
                Ok(None) => break,
                Err(e) => return Err(e),
            }
            li += 1;
        }
        Err(Error::NoEntry)
    }


    pub(crate) fn add_entry_htree(&mut self, dir: &mut Inode, nbytes: &[u8], ino: u32, ftype: u8, seed: u32) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(dir).valid(),
            nbytes@.len() <= 255usize,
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
        let bs = self.bs;
        let has_csum = self.csum;
        let hash_unsigned = (le32(self.sb.as_slice(), SB_FLAGS) & EXT2_FLAGS_UNSIGNED_HASH) != 0u32;
        let hash_seed = [
            le32(self.sb.as_slice(), SB_HASH_SEED),
            le32(self.sb.as_slice(), SB_HASH_SEED + 4),
            le32(self.sb.as_slice(), SB_HASH_SEED + 8),
            le32(self.sb.as_slice(), SB_HASH_SEED + 12),
        ];
        let defer_csum = has_csum && self.opts.defer_commit && self.journal.is_some() && self.active_txn.is_some();
        let p0 = match self.map(dir, 0u32) {
            Ok(Some((p, _))) => p,
            Ok(None) => return Err(Error::Corrupt("dx_root missing")),
            Err(e) => return Err(e),
        };
        let (h, info, fast_child_lblk) = {
            let root_sl = match self.read_block_ref(p0) {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            let info = match parse_dx_root_info(root_sl, bs) {
                Some(i) => i,
                None => return Err(Error::Corrupt("invalid dx_root")),
            };
            if has_csum && !dx_csum_verify(seed, bs, true, root_sl, true) {
                return Err(Error::Corrupt("dx_root checksum"));
            }
            let (h, _) = match dirhash(info.hash_version, hash_unsigned, &hash_seed, nbytes) {
                Some(x) => x,
                None => return Err(Error::Unsupported("dir hash version")),
            };
            let child_lblk_opt = if info.indirect_levels == 0u8 {
                let (limit, count) = dx_count_limit(root_sl, 32usize);
                if count == 0usize || count > limit || 32usize + limit * 8usize > bs {
                    return Err(Error::Corrupt("invalid dx_root count/limit"));
                }
                let (_, _, child_lblk) = dx_bsearch(root_sl, 32usize, count, h);
                Some(child_lblk)
            } else {
                None
            };
            (h, info, child_lblk_opt)
        };
        if let Some(child_lblk) = fast_child_lblk {
            let leaf_pblk = match self.map(dir, child_lblk) {
                Ok(Some((p, _))) => p,
                Ok(None) => return Err(Error::Corrupt("htree child missing")),
                Err(e) => return Err(e),
            };
            let mut leaf_blk = match self.read_block(leaf_pblk) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            if crate::dirblock_try_insert_ex(leaf_blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes, ino, ftype) {
                return self.write_dir_block_csum(leaf_pblk, leaf_blk, defer_csum, seed);
            }
            if self.blk_pool.len() < 16usize {
                self.blk_pool.push(leaf_blk);
            }
        }
        let root_blk = match self.read_block(p0) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let (frames, _, leaf_pblk, mut leaf_blk, hash_ver, hash_unsigned, hash_seed, indirect_levels) =
            match self.htree_descend_with_root(dir, h, p0, root_blk, info, false) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
        match self.dirblock_insert(leaf_pblk, leaf_blk.as_mut_slice(), seed, nbytes, ino, ftype) {
            Ok(true) => return Ok(()),
            Ok(false) => {}
            Err(e) => return Err(e),
        }

        let max_indirect = if (le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT) & INCOMPAT_LARGEDIR) != 0u32 {
            2u8
        } else {
            1u8
        };
        let mut all_full = true;
        let mut fi: usize = 0usize;
        while fi < frames.len()
            invariant
                0 <= fi <= frames@.len(),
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
                bs == self.bs,
                1024 <= bs && bs <= 65536,
            decreases frames@.len() - fi,
        {
            let (lim, cnt) = dx_count_limit(frames[fi].2.as_slice(), frames[fi].3);
            if cnt < lim {
                all_full = false;
                break;
            }
            fi += 1;
        }
        if all_full && indirect_levels >= max_indirect {
            return Err(Error::NoSpace);
        }

        let nlblk64 = dir.size() / (bs as u64);
        if nlblk64 > (u32::MAX as u64) {
            return Err(Error::NoSpace);
        }
        let new_leaf_lblk = nlblk64 as u32;
        let goal = leaf_pblk.saturating_add(1u64);
        let new_leaf_pblk = match self.alloc_mapped(dir, new_leaf_lblk, goal) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        dir.set_size(dir.size().saturating_add(bs as u64));

        let mut new_leaf_blk = vec![0u8; bs];
        let split_hash = match dx_split_leaf_buf(
            leaf_blk.as_mut_slice(),
            new_leaf_blk.as_mut_slice(),
            bs,
            seed,
            self.csum,
            hash_ver,
            hash_unsigned,
            &hash_seed,
        ) {
            Ok(sh) => sh,
            Err(e) => return Err(e),
        };
        let go_right = h >= split_hash;
        let inserted = if go_right {
            dirblock_try_insert(new_leaf_blk.as_mut_slice(), bs, seed, self.csum, nbytes, ino, ftype)
                || ((split_hash & 1u32) != 0u32 && dirblock_try_insert(leaf_blk.as_mut_slice(), bs, seed, self.csum, nbytes, ino, ftype))
        } else {
            dirblock_try_insert(leaf_blk.as_mut_slice(), bs, seed, self.csum, nbytes, ino, ftype)
                || ((split_hash & 1u32) != 0u32 && dirblock_try_insert(new_leaf_blk.as_mut_slice(), bs, seed, self.csum, nbytes, ino, ftype))
        };
        if !inserted {
            return Err(Error::NoSpace);
        }
        match self.write_block(leaf_pblk, leaf_blk.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.write_block(new_leaf_pblk, new_leaf_blk.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }

        let mut ins_hash = split_hash;
        let mut ins_lblk = new_leaf_lblk;
        let mut lvl = frames.len();
        while lvl > 0usize
            invariant
                0 <= lvl <= frames@.len(),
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
                dir.ino == old(dir).ino,
                dir.raw@.len() == old(dir).raw@.len(),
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
            decreases lvl,
        {
            lvl -= 1usize;
            let is_root = lvl == 0usize;
            let count_off = frames[lvl].3;
            let at_here = frames[lvl].4;
            let pb = frames[lvl].1;
            let (limit, count) = dx_count_limit(frames[lvl].2.as_slice(), count_off);
            if count < limit {
                let mut fblk = slice_to_vec(frames[lvl].2.as_slice());
                if !dx_insert_at(fblk.as_mut_slice(), count_off, at_here, ins_hash, ins_lblk) {
                    return Err(Error::Corrupt("htree dx_insert_at failed"));
                }
                let _ = dx_csum_set(seed, bs, self.csum, fblk.as_mut_slice(), is_root);
                return self.write_block(pb, fblk.as_slice());
            }
            let nn_lblk64 = dir.size() / (bs as u64);
            if nn_lblk64 > (u32::MAX as u64) {
                return Err(Error::NoSpace);
            }
            let new_node_lblk = nn_lblk64 as u32;
            let new_node_pblk = match self.alloc_mapped(dir, new_node_lblk, pb.saturating_add(1u64)) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            dir.set_size(dir.size().saturating_add(bs as u64));
            let mut new_node = vec![0u8; bs];
            let mut fblk = slice_to_vec(frames[lvl].2.as_slice());
            if !is_root {
                let (up_hash, icount1) = match dx_split_node_buf(
                    fblk.as_mut_slice(),
                    new_node.as_mut_slice(),
                    bs,
                    self.csum,
                    seed,
                ) {
                    Some(x) => x,
                    None => return Err(Error::Corrupt("htree dx_node split failed")),
                };
                if at_here < icount1 {
                    let _ = dx_insert_at(fblk.as_mut_slice(), 8usize, at_here, ins_hash, ins_lblk);
                } else {
                    let _ = dx_insert_at(new_node.as_mut_slice(), 8usize, at_here - icount1, ins_hash, ins_lblk);
                }
                let _ = dx_csum_set(seed, bs, self.csum, fblk.as_mut_slice(), false);
                let _ = dx_csum_set(seed, bs, self.csum, new_node.as_mut_slice(), false);
                match self.write_block(pb, fblk.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                match self.write_block(new_node_pblk, new_node.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                ins_hash = up_hash;
                ins_lblk = new_node_lblk;
            } else {
                if indirect_levels >= max_indirect {
                    return Err(Error::NoSpace);
                }
                if !dx_grow_root_buf(
                    fblk.as_mut_slice(),
                    new_node.as_mut_slice(),
                    bs,
                    self.csum,
                    seed,
                    new_node_lblk,
                ) {
                    return Err(Error::Corrupt("htree dx_root grow failed"));
                }
                if !dx_insert_at(new_node.as_mut_slice(), 8usize, at_here, ins_hash, ins_lblk) {
                    return Err(Error::Corrupt("htree node insert after grow failed"));
                }
                let _ = dx_csum_set(seed, bs, self.csum, new_node.as_mut_slice(), false);
                match self.write_block(pb, fblk.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                match self.write_block(new_node_pblk, new_node.as_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                return Ok(());
            }
        }
        Ok(())
    }

}

} // verus!
