// SPDX-License-Identifier: Apache-2.0
//! Block and inode group allocators, bitmap initialization, and block/inode freeing.

use alloc::vec;
use alloc::vec::Vec;
use crate::bitmap::{bitmap_find_contig_run, bitmap_set_range, mark_blk_if_in_bg};
#[cfg(verus_keep_ghost)]
use crate::bitmap::spec_bitmap_bit;
use crate::raw::*;
use crate::superblock::{
    bg_has_super_calc, block_group_and_bit, gd_set_u32, gd_slice_bounds, gd_store_bitmap_csum,
    gd_u32, gd_u64, gd_update_csum, inode_table_blocks, mark_bitmap_end_verified,
    num_base_meta_blocks_calc, sb_add_free_blocks_raw, sb_update_csum,
};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- allocation -----------------------------------------------------------------

    /// Clear `EXT4_VALID_FS` (bit 0 of `s_state`) on disk before the first
    /// unjournalled write so a crash leaves the image marked dirty.
    pub(crate) fn check_writable_mut(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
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
            final(self).gdt@ == old(self).gdt@,
            final(self).journal == old(self).journal,
            final(self).active_txn == old(self).active_txn,
    {
        if self.read_only {
            return Err(Error::Unsupported("read-only filesystem"));
        }
        if !self.mounted_dirty {
            let st = le16(self.sb.as_slice(), SB_STATE) & !EXT4_VALID_FS;
            set16(self.sb.as_mut_slice(), SB_STATE, st);
            let (now_sec, _) = self.now_ns();
            set32(self.sb.as_mut_slice(), SB_WTIME, now_sec as u32);
            sb_update_csum(self.sb.as_mut_slice(), self.csum);
            match self.disk.write_at(1024, self.sb.as_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            match self.disk.flush() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            self.mounted_dirty = true;
            self.sb_dirty = false;
        }
        Ok(())
    }

    pub(crate) fn bg_has_super(&self, g: usize) -> bool
        requires self.wf(),
    {
        let compat = le32(self.sb.as_slice(), SB_FEATURE_COMPAT);
        let ro = le32(self.sb.as_slice(), SB_FEATURE_RO_COMPAT);
        let b0 = le32(self.sb.as_slice(), SB_BACKUP_BGS);
        let b1 = le32(self.sb.as_slice(), SB_BACKUP_BGS + 4);
        bg_has_super_calc(g, compat, ro, b0, b1)
    }

    pub(crate) fn init_block_bitmap(&mut self, g: usize) -> (res: Result<Vec<u8>>)
        requires
            old(self).wf(),
            g < old(self).groups,
        ensures
            final(self).wf(),
            res matches Ok(bm) ==> bm@.len() == final(self).bs,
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
            final(self).gdt@.len() == old(self).gdt@.len(),
            final(self).journal == old(self).journal,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            match (final(self).active_txn, old(self).active_txn) {
                (Some(a), Some(b)) => a.alloced_blocks@ == b.alloced_blocks@ && a.freed_blocks@ == b.freed_blocks@,
                _ => true,
            },
    {
        proof {
            assert((g as int) * (self.bpg as int) <= ((self.groups as int) - 1) * (self.bpg as int))
                by (nonlinear_arith)
                requires g < self.groups, self.bpg > 0;
        }
        let base = self.first_data_block + (g as u64) * (self.bpg as u64);
        let rem_b = self.blocks_count - base;
        let limit64 = if rem_b < (self.bpg as u64) { rem_b } else { self.bpg as u64 };
        let limit = limit64 as usize;
        let compat_incompat = le32(self.sb.as_slice(), SB_FEATURE_INCOMPAT);
        let first_meta = le32(self.sb.as_slice(), SB_FIRST_META_BG) as usize;
        let reserved = le16(self.sb.as_slice(), SB_RESERVED_GDT_BLOCKS) as usize;
        let has_super = self.bg_has_super(g);
        proof {
            assert(self.groups <= ((usize::MAX - self.bs) as usize) / self.desc_size) by (nonlinear_arith)
                requires
                    self.gdt@.len() == self.groups * self.desc_size,
                    (self.gdt@.len() as int) + (self.bs as int) <= (usize::MAX as int),
                    self.bs <= 65536,
                    self.desc_size >= 32;
        }
        let meta_raw = num_base_meta_blocks_calc(
            g, self.bs, self.desc_size, self.groups, compat_incompat, first_meta, reserved, has_super,
        );
        let meta = if meta_raw < limit { meta_raw } else { limit };
        let mut bm = vec![0u8; self.bs];
        let mut bit: usize = 0;
        while bit < meta
            invariant
                0 <= bit <= meta <= limit <= (self.bpg as usize) <= 8 * self.bs,
                bm@.len() == self.bs,
                self.wf(),
            decreases meta - bit,
        {
            let idx = bit / 8usize;
            let mask = 1u8 << ((bit % 8usize) as u8);
            bm[idx] = bm[idx] | mask;
            bit += 1;
        }
        let itb = inode_table_blocks(self.ipg, self.inode_size, self.bs);
        let mut k: usize = 0;
        while k < self.groups
            invariant
                0 <= k <= self.groups,
                limit <= 8 * self.bs,
                base + (limit as u64) <= self.blocks_count <= u64::MAX,
                bm@.len() == self.bs,
                self.wf(),
            decreases self.groups - k,
        {
            let bbm = gd_u64(self.gdt.as_slice(), k, self.groups, self.desc_size, GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI);
            mark_blk_if_in_bg(bm.as_mut_slice(), base, limit, bbm);
            let ibm = gd_u64(self.gdt.as_slice(), k, self.groups, self.desc_size, GD_INODE_BITMAP_LO, GD_INODE_BITMAP_HI);
            mark_blk_if_in_bg(bm.as_mut_slice(), base, limit, ibm);
            let it = gd_u64(self.gdt.as_slice(), k, self.groups, self.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
            let mut j: u64 = 0;
            while j < (itb as u64)
                invariant
                    0 <= j <= (itb as u64),
                    limit <= 8 * self.bs,
                    base + (limit as u64) <= self.blocks_count <= u64::MAX,
                    bm@.len() == self.bs,
                    self.wf(),
                decreases (itb as u64) - j,
            {
                if it <= u64::MAX - j {
                    mark_blk_if_in_bg(bm.as_mut_slice(), base, limit, it + j);
                }
                j += 1;
            }
            k += 1;
        }
        mark_bitmap_end_verified(limit, bm.as_mut_slice());
        let bb = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI);
        match self.write_block(bb, bm.as_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        let f = le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & !BG_BLOCK_UNINIT;
        set16(self.gdt.as_mut_slice(), s + GD_FLAGS, f);
        gd_store_bitmap_csum(
            self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
            bm.as_slice(), self.bpg, self.ipg, true,
        );
        gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
        self.gd_dirty = true;
        Ok(bm)
    }

    pub(crate) fn mask_freed_blocks(&self, bm: &[u8], base: u64, limit: usize) -> (masked: Vec<u8>)
        requires
            self.wf(),
            bm@.len() == self.bs,
            self.bs <= 65536usize,
            limit <= 8 * self.bs,
            base + (limit as u64) <= self.blocks_count <= u64::MAX,
        ensures
            masked@.len() == self.bs,
            self.active_txn.is_some() ==> forall|blk: u64| #[trigger] self.active_txn.unwrap().freed_blocks@.contains(blk) ==> (
                (base <= blk && blk < base + (limit as u64))
                    ==> spec_bitmap_bit(masked@, (blk - base) as int)
            ),
            self.journal.is_some() ==> forall|blk: u64| #[trigger] self.journal.unwrap().pending.freed_blocks@.contains(blk) ==> (
                (base <= blk && blk < base + (limit as u64))
                    ==> spec_bitmap_bit(masked@, (blk - base) as int)
            ),
    {
        let mut masked = slice_to_vec(bm);
        if let Some(ref txn) = self.active_txn {
            let fbs = txn.freed_blocks.elems();
            let mut fi: usize = 0;
            while fi < fbs.len()
                invariant
                    0 <= fi <= fbs@.len(),
                    masked@.len() == self.bs,
                    self.bs <= 65536usize,
                    limit <= 8 * self.bs,
                    base + (limit as u64) <= self.blocks_count <= u64::MAX,
                    forall|prev: int| 0 <= prev < (fi as int) ==> (
                        (base <= fbs@[prev] && fbs@[prev] < base + (limit as u64))
                            ==> #[trigger] spec_bitmap_bit(masked@, (fbs@[prev] - base) as int)
                    ),
                decreases fbs@.len() - fi,
            {
                mark_blk_if_in_bg(masked.as_mut_slice(), base, limit, fbs[fi]);
                fi += 1;
            }
            proof {
                assert forall|blk: u64|
                    #[trigger] self.active_txn.unwrap().freed_blocks@.contains(blk)
                    && base <= blk
                    && blk < base + (limit as u64)
                    implies spec_bitmap_bit(masked@, (blk - base) as int)
                by {
                    let p = choose|p: int| 0 <= p < fbs@.len() && fbs@[p] == blk;
                    assert(spec_bitmap_bit(masked@, (fbs@[p] - base) as int));
                };
            }
        }
        if let Some(ref jw) = self.journal {
            let fbs = jw.pending.freed_blocks.elems();
            let mut fi: usize = 0;
            while fi < fbs.len()
                invariant
                    0 <= fi <= fbs@.len(),
                    masked@.len() == self.bs,
                    self.bs <= 65536usize,
                    limit <= 8 * self.bs,
                    base + (limit as u64) <= self.blocks_count <= u64::MAX,
                    self.active_txn.is_some() ==> forall|blk: u64| #[trigger] self.active_txn.unwrap().freed_blocks@.contains(blk) ==> (
                        (base <= blk && blk < base + (limit as u64))
                            ==> spec_bitmap_bit(masked@, (blk - base) as int)
                    ),
                    forall|prev: int| 0 <= prev < (fi as int) ==> (
                        (base <= fbs@[prev] && fbs@[prev] < base + (limit as u64))
                            ==> #[trigger] spec_bitmap_bit(masked@, (fbs@[prev] - base) as int)
                    ),
                decreases fbs@.len() - fi,
            {
                mark_blk_if_in_bg(masked.as_mut_slice(), base, limit, fbs[fi]);
                fi += 1;
            }
            proof {
                assert forall|blk: u64|
                    #[trigger] self.journal.unwrap().pending.freed_blocks@.contains(blk)
                    && base <= blk
                    && blk < base + (limit as u64)
                    implies spec_bitmap_bit(masked@, (blk - base) as int)
                by {
                    let p = choose|p: int| 0 <= p < fbs@.len() && fbs@[p] == blk;
                    assert(spec_bitmap_bit(masked@, (fbs@[p] - base) as int));
                };
            }
        }
        masked
    }

    pub(crate) fn find_group_run(
        &self,
        bm: &[u8],
        free_cnt: u32,
        base: u64,
        limit: usize,
        start: usize,
        want_eff: u32,
    ) -> (res: Option<(usize, usize)>)
        requires
            self.wf(),
            bm@.len() == self.bs,
            self.bs <= 65536usize,
            limit <= 8 * self.bs,
            limit >= 1usize,
            start <= limit,
            free_cnt >= 1u32,
            want_eff >= 1u32,
            base + (limit as u64) <= self.blocks_count <= u64::MAX,
        ensures
            res matches Some((bit, got)) ==> ({
                let p0_g = (base + (bit as u64)) as u64;
                got >= 1usize
                    && got <= (want_eff as usize)
                    && got <= (free_cnt as usize)
                    && bit < limit
                    && bit + got <= limit
                    && match self.active_txn {
                        Some(t) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] t.freed_blocks@.contains((p0_g + x) as u64),
                        None => true,
                    }
                    && match self.journal {
                        Some(j) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] j.pending.freed_blocks@.contains((p0_g + x) as u64),
                        None => true,
                    }
            }),
    {
        let mut start = start;
        if self.blk_rover >= base && (self.blk_rover - base) < (limit as u64) {
            let rs = (self.blk_rover - base) as usize;
            if rs > start && (start >= limit || (bm[start / 8usize] & (1u8 << ((start % 8usize) as u8))) != 0u8) {
                start = rs;
            }
        }
        let mut want_here: usize = want_eff as usize;
        if (free_cnt as usize) < want_here { want_here = free_cnt as usize; }
        if limit < want_here { want_here = limit; }
        if want_here < 1usize { want_here = 1usize; }
        proof {
            assert(want_here <= (want_eff as usize));
        }
        let has_active_freed = match &self.active_txn {
            Some(t) => !t.freed_blocks.is_empty(),
            None => false,
        };
        let has_pending_freed = match &self.journal {
            Some(j) => !j.pending.freed_blocks.is_empty(),
            None => false,
        };
        let found = if has_active_freed || has_pending_freed {
            if want_here == 1usize {
                let mut bit_found: Option<usize> = None;
                let mut pass: usize = 0;
                while pass < 2usize && bit_found.is_none()
                    invariant
                        0 <= pass <= 2usize,
                        self.wf(),
                        bm@.len() == self.bs,
                        limit <= 8 * self.bs,
                        start <= limit,
                        base + (limit as u64) <= self.blocks_count <= u64::MAX,
                        bit_found matches Some(bf) ==> ({
                            let p_g = (base + (bf as u64)) as u64;
                            bf < limit
                                && match self.active_txn {
                                    Some(t) => !t.freed_blocks@.contains(p_g),
                                    None => true,
                                }
                                && match self.journal {
                                    Some(j) => !j.pending.freed_blocks@.contains(p_g),
                                    None => true,
                                }
                        }),
                    decreases 2usize - pass,
                {
                    let lo = if pass == 0 { start } else { 0usize };
                    let hi = if pass == 0 { limit } else { start };
                    let mut i = lo;
                    while i < hi
                        invariant
                            lo <= i <= hi <= limit <= 8 * self.bs,
                            self.wf(),
                            bm@.len() == self.bs,
                            base + (limit as u64) <= self.blocks_count <= u64::MAX,
                            bit_found matches Some(bf) ==> ({
                                let p_g = (base + (bf as u64)) as u64;
                                bf < limit
                                    && match self.active_txn {
                                        Some(t) => !t.freed_blocks@.contains(p_g),
                                        None => true,
                                    }
                                    && match self.journal {
                                        Some(j) => !j.pending.freed_blocks@.contains(p_g),
                                        None => true,
                                    }
                            }),
                        decreases hi - i,
                    {
                        if (i % 8usize) == 0usize && bm[i / 8usize] == 0xffu8 {
                            let rem = hi - i;
                            i += if rem >= 8usize { 8usize } else { rem };
                            continue;
                        }
                        if (bm[i / 8usize] & (1u8 << ((i % 8usize) as u8))) == 0u8 {
                            let cand = base + (i as u64);
                            let in_act = match &self.active_txn {
                                Some(t) => t.freed_blocks.contains(&cand),
                                None => false,
                            };
                            let in_pend = match &self.journal {
                                Some(j) => j.pending.freed_blocks.contains(&cand),
                                None => false,
                            };
                            if !in_act && !in_pend {
                                bit_found = Some(i);
                                break;
                            }
                        }
                        i += 1;
                    }
                    pass += 1;
                }
                return match bit_found {
                    Some(b) => Some((b, 1usize)),
                    None => None,
                };
            } else {
                let masked = self.mask_freed_blocks(bm, base, limit);
                bitmap_find_contig_run(masked.as_slice(), start, limit, want_here)
            }
        } else {
            bitmap_find_contig_run(bm, start, limit, want_here)
        };
        if let Some((bit, got)) = found {
            proof {
                let p0_g = (base + (bit as u64)) as u64;
                if self.active_txn.is_some() {
                    let t = self.active_txn.unwrap();
                    assert forall|x: int| 0 <= x < (got as int) implies !#[trigger] t.freed_blocks@.contains((p0_g + x) as u64) by {
                        let blk_g = (p0_g + x) as u64;
                        if t.freed_blocks@.contains(blk_g) {
                            assert(has_active_freed);
                            assert(0 <= bit + x < limit);
                            assert(base <= blk_g);
                            assert(blk_g < base + (limit as u64));
                            assert((blk_g - base) as int == bit + x);
                        }
                    };
                }
                if self.journal.is_some() {
                    let j = self.journal.unwrap();
                    assert forall|x: int| 0 <= x < (got as int) implies !#[trigger] j.pending.freed_blocks@.contains((p0_g + x) as u64) by {
                        let blk_g = (p0_g + x) as u64;
                        if j.pending.freed_blocks@.contains(blk_g) {
                            assert(has_pending_freed);
                            assert(0 <= bit + x < limit);
                            assert(base <= blk_g);
                            assert(blk_g < base + (limit as u64));
                            assert((blk_g - base) as int == bit + x);
                        }
                    };
                }
            }
            Some((bit, got))
        } else {
            None
        }
    }

    pub(crate) fn alloc_blocks_in_group(
        &mut self,
        g: usize,
        goal_opt: Option<u64>,
        want_eff: u32,
    ) -> (res: Result<Option<(u64, u32)>>)
        requires
            old(self).wf(),
            g < old(self).groups,
            want_eff >= 1u32,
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
            final(self).journal == old(self).journal,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            match (final(self).active_txn, old(self).active_txn) {
                (Some(a), Some(b)) => a.freed_blocks@ == b.freed_blocks@,
                _ => true,
            },
            res matches Ok(Some((p0, got))) ==> ({
                got >= 1u32
                    && (got as int) <= (want_eff as int)
                    && final(self).first_data_block <= p0
                    && (p0 as int) + (got as int) <= (final(self).blocks_count as int)
                    && match final(self).active_txn {
                        Some(t) => forall|x: int| 0 <= x < (got as int) ==> #[trigger] t.alloced_blocks@.contains((p0 + x) as u64),
                        None => true,
                    }
                    && match old(self).active_txn {
                        Some(t) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] t.freed_blocks@.contains((p0 + x) as u64),
                        None => true,
                    }
                    && match old(self).journal {
                        Some(j) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] j.pending.freed_blocks@.contains((p0 + x) as u64),
                        None => true,
                    }
            }),
    {
        let free_cnt = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI);
        if free_cnt == 0 {
            return Ok(None);
        }
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        let is_uninit = (le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & BG_BLOCK_UNINIT) != 0;
        let bb = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI);
        proof {
            assert((g as int) * (self.bpg as int) <= ((self.groups as int) - 1) * (self.bpg as int))
                by (nonlinear_arith)
                requires g < self.groups, self.bpg > 0;
        }
        let base = self.first_data_block + (g as u64) * (self.bpg as u64);
        let rem_b = self.blocks_count - base;
        let limit64 = if rem_b < (self.bpg as u64) { rem_b } else { self.bpg as u64 };
        let limit = limit64 as usize;
        let mut start = match goal_opt {
            Some(goal_c) => {
                if goal_c >= base && (goal_c - base) <= (limit as u64) {
                    (goal_c - base) as usize
                } else {
                    0usize
                }
            }
            None => 0usize,
        };
        if want_eff == 1u32 {
            let has_act_f = match &self.active_txn {
                Some(t) => !t.freed_blocks.is_empty(),
                None => false,
            };
            let has_pend_f = match &self.journal {
                Some(j) => !j.pending.freed_blocks.is_empty(),
                None => false,
            };
            if (has_act_f || has_pend_f)
                && self.blk_rover >= base
                && (self.blk_rover - base) < (limit as u64)
            {
                let rs = (self.blk_rover - base) as usize;
                if rs > start {
                    start = rs;
                }
            }
        }
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
        if !is_uninit && defer_csum && self.active_txn.is_some() {
            let in_txn_run = match &self.active_txn {
                Some(txn) => match txn.meta_blocks.get(&bb) {
                    Some(bm_vec) => Some(self.find_group_run(bm_vec.as_slice(), free_cnt, base, limit, start, want_eff)),
                    None => None,
                },
                None => None,
            };
            if let Some(run_opt) = in_txn_run {
                let (bit, got) = match run_opt {
                    Some(x) => x,
                    None => return Ok(None),
                };
                let p0 = base + (bit as u64);
                let updated = match &mut self.active_txn {
                    Some(txn) => txn.meta_blocks.set_bitmap_range_existing(&bb, bit, got),
                    None => false,
                };
                if updated {
                    let new_free = free_cnt - (got as u32);
                    gd_set_u32(
                        self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                        GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI, new_free,
                    );
                    self.mark_bb_csum_dirty(g as u32);
                    self.gd_dirty = true;
                    sb_add_free_blocks_raw(self.sb.as_mut_slice(), -(got as i64));
                    self.sb_dirty = true;
                    self.blk_rover = p0.saturating_add(got as u64);
                    if let Some(ref mut txn) = self.active_txn {
                        txn.alloced_blocks.insert_range(p0, got as u64);
                    }
                    return Ok(Some((p0, got as u32)));
                }
            }
        }
        let bm = if is_uninit {
            match self.init_block_bitmap(g) {
                Ok(v) => v,
                Err(er) => return Err(er),
            }
        } else {
            match self.read_block(bb) {
                Ok(v) => v,
                Err(er) => return Err(er),
            }
        };
        let (bit, got) = match self.find_group_run(bm.as_slice(), free_cnt, base, limit, start, want_eff) {
            Some(x) => x,
            None => return Ok(None),
        };
        let p0 = base + (bit as u64);
        match self.commit_group_alloc(g, bb, free_cnt, p0, bm, bit, got) {
            Ok(()) => {
                self.blk_rover = p0.saturating_add(got as u64);
                Ok(Some((p0, got as u32)))
            }
            Err(er) => Err(er),
        }
    }

    pub(crate) fn commit_group_alloc(
        &mut self,
        g: usize,
        bb: u64,
        free_cnt: u32,
        p0: u64,
        mut bm: Vec<u8>,
        bit: usize,
        got: usize,
    ) -> (res: Result<()>)
        requires
            old(self).wf(),
            g < old(self).groups,
            bm@.len() == old(self).bs,
            got >= 1usize,
            got <= (free_cnt as usize),
            bit + got <= bm@.len() * 8usize,
            p0 + (got as u64) <= u64::MAX,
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
            final(self).journal == old(self).journal,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
            match (final(self).active_txn, old(self).active_txn) {
                (Some(a), Some(b)) => a.freed_blocks@ == b.freed_blocks@,
                _ => true,
            },
            res is Ok ==> match final(self).active_txn {
                Some(t) => forall|x: int| 0 <= x < (got as int) ==> #[trigger] t.alloced_blocks@.contains((p0 + x) as u64),
                None => true,
            },
    {
        bitmap_set_range(bm.as_mut_slice(), bit, got);
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
        if !defer_csum {
            gd_store_bitmap_csum(
                self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
                bm.as_slice(), self.bpg, self.ipg, true,
            );
        }
        match self.write_block_owned(bb, bm) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        let new_free = free_cnt - (got as u32);
        gd_set_u32(
            self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
            GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI, new_free,
        );
        if defer_csum {
            self.mark_bb_csum_dirty(g as u32);
        } else {
            gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
        }
        self.gd_dirty = true;
        sb_add_free_blocks_raw(self.sb.as_mut_slice(), -(got as i64));
        self.sb_dirty = true;
        if let Some(ref mut txn) = self.active_txn {
            txn.alloced_blocks.insert_range(p0, got as u64);
        }
        Ok(())
    }

    /// Multiblock contiguous allocator (`mballoc`): allocates up to `want` contiguous blocks
    /// from one block group bitmap with single bitmap/GD/SB metadata updates.
    pub(crate) fn alloc_blocks_contig(&mut self, goal: u64, want: u32) -> (res: Result<(u64, u32)>)
        requires old(self).wf(),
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
            final(self).journal == old(self).journal,
            res matches Ok((p0, got)) ==> ({
                let w: int = if want < 1u32 { 1 } else { want as int };
                got >= 1u32
                    && (got as int) <= w
                    && final(self).first_data_block <= p0
                    && (p0 as int) + (got as int) <= (final(self).blocks_count as int)
                    && match final(self).active_txn {
                        Some(t) => forall|x: int| 0 <= x < (got as int) ==> #[trigger] t.alloced_blocks@.contains((p0 + x) as u64),
                        None => true,
                    }
                    && match old(self).active_txn {
                        Some(t) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] t.freed_blocks@.contains((p0 + x) as u64),
                        None => true,
                    }
                    && match old(self).journal {
                        Some(j) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] j.pending.freed_blocks@.contains((p0 + x) as u64),
                        None => true,
                    }
            }),
    {
        let want_eff: u32 = if want < 1u32 { 1u32 } else { want };
        let max_b = self.blocks_count - 1u64;
        let goal_c = if goal < self.first_data_block {
            self.first_data_block
        } else if goal > max_b {
            max_b
        } else {
            goal
        };
        let g0_raw = ((goal_c - self.first_data_block) / (self.bpg as u64)) as usize;
        let g0 = if g0_raw < self.groups { g0_raw } else { 0usize };
        let mut k: usize = 0;
        while k < self.groups
            invariant
                0 <= k <= self.groups,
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
                self.journal == old(self).journal,
                goal_c >= self.first_data_block && goal_c < self.blocks_count,
                want_eff >= 1u32,
                want_eff == (if want < 1u32 { 1u32 } else { want }),
                g0 < self.groups,
                self.active_txn.is_some() == old(self).active_txn.is_some(),
                (self.active_txn.is_some() && old(self).active_txn.is_some())
                    ==> (self.active_txn.unwrap().freed_blocks@ == old(self).active_txn.unwrap().freed_blocks@),
            decreases self.groups - k,
        {
            let g = (g0 + k) % self.groups;
            let goal_opt = if k == 0 { Some(goal_c) } else { None };
            match self.alloc_blocks_in_group(g, goal_opt, want_eff) {
                Ok(Some((p0, got))) => return Ok((p0, got)),
                Ok(None) => {
                    k += 1;
                }
                Err(er) => return Err(er),
            }
        }
        Err(Error::NoSpace)
    }

    pub(crate) fn try_realloc_trunc_block(&mut self, p: u64) -> (res: Result<bool>)
        requires old(self).wf(),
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
            final(self).journal.is_some() == old(self).journal.is_some(),
            res matches Ok(true) ==> final(self).first_data_block <= p && p < final(self).blocks_count,
    {
        if p < self.first_data_block || p >= self.blocks_count {
            return Ok(false);
        }
        let (g, bit) = block_group_and_bit(p, self.first_data_block, self.blocks_count, self.bpg, self.groups, self.bs);
        let free_cnt = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI);
        if free_cnt == 0 {
            return Ok(false);
        }
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        if (le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & BG_BLOCK_UNINIT) != 0 {
            return Ok(false);
        }
        proof {
            assert((g as int) * (self.bpg as int) <= ((self.groups as int) - 1) * (self.bpg as int))
                by (nonlinear_arith)
                requires g < self.groups, self.bpg > 0;
        }
        let base = self.first_data_block + (g as u64) * (self.bpg as u64);
        let rem_b = self.blocks_count - base;
        let limit64 = if rem_b < (self.bpg as u64) { rem_b } else { self.bpg as u64 };
        let limit = limit64 as usize;
        if bit >= limit {
            return Ok(false);
        }
        let bb = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_BLOCK_BITMAP_LO, GD_BLOCK_BITMAP_HI);
        let mut bm = match self.read_block(bb) {
            Ok(v) => v,
            Err(er) => return Err(er),
        };
        if (bm[bit / 8usize] & (1u8 << ((bit % 8usize) as u8))) != 0u8 {
            return Ok(false);
        }
        bitmap_set_range(bm.as_mut_slice(), bit, 1usize);
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
        if !defer_csum {
            gd_store_bitmap_csum(
                self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
                bm.as_slice(), self.bpg, self.ipg, true,
            );
        }
        match self.write_block_owned(bb, bm) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        let new_free = free_cnt - 1u32;
        gd_set_u32(
            self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
            GD_FREE_BLOCKS_LO, GD_FREE_BLOCKS_HI, new_free,
        );
        if defer_csum {
            self.mark_bb_csum_dirty(g as u32);
        } else {
            gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
        }
        self.gd_dirty = true;
        sb_add_free_blocks_raw(self.sb.as_mut_slice(), -1i64);
        self.sb_dirty = true;
        if let Some(ref mut txn) = self.active_txn {
            let _ = txn.freed_blocks.remove(&p);
            let _ = txn.revokes.remove(&p);
        }
        if let Some(ref mut jw) = self.journal {
            let _ = jw.pending.freed_blocks.remove(&p);
            let _ = jw.pending.revokes.remove(&p);
        }
        Ok(true)
    }

    /// One free block, preferring `goal` and then the groups after it.
    pub(crate) fn alloc_block(&mut self, goal: u64) -> (res: Result<u64>)
        requires old(self).wf(),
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
            final(self).journal == old(self).journal,
            res matches Ok(p) ==> final(self).first_data_block <= p && p < final(self).blocks_count,
    {
        match self.alloc_blocks_contig(goal, 1u32) {
            Ok((p, _)) => Ok(p),
            Err(e) => Err(e),
        }
    }

}

} // verus!
