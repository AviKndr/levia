// SPDX-License-Identifier: Apache-2.0
//! Inode group allocation, freeing, and i_blocks accounting.

use crate::inode::Inode;
use crate::raw::*;
use crate::superblock::{
    gd_set_u32, gd_slice_bounds, gd_store_bitmap_csum, gd_u32, gd_u64, gd_update_csum,
    sb_add_free_inodes_raw,
};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    pub(crate) fn alloc_inode(&mut self, near: u32, dir: bool) -> (res: Result<u32>)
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
            res matches Ok(ino) ==> 1u32 <= ino && ino <= final(self).inodes_count,
    {
        let near_c = if near < 1u32 {
            1u32
        } else if near > self.inodes_count {
            self.inodes_count
        } else {
            near
        };
        let g0_raw = ((near_c - 1u32) / self.ipg) as usize;
        let g0 = if g0_raw < self.groups { g0_raw } else { 0usize };
        let first_ino = le32(self.sb.as_slice(), SB_FIRST_INO);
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
                g0 < self.groups,
            decreases self.groups - k,
        {
            let g = (g0 + k) % self.groups;
            let free_inodes = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_FREE_INODES_LO, GD_FREE_INODES_HI);
            if free_inodes == 0 {
                k += 1;
                continue;
            }
            let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
            let is_uninit = (le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & BG_INODE_UNINIT) != 0;
            let ib = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_INODE_BITMAP_LO, GD_INODE_BITMAP_HI);
            let ipg_u = self.ipg as usize;
            let start = if self.ino_rover < ipg_u { self.ino_rover } else { 0usize };
            let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
            if !is_uninit && defer_csum && self.active_txn.is_some() {
                let in_txn_bit: Option<Option<usize>> = match &self.active_txn {
                    Some(txn) => match txn.meta_blocks.get(&ib) {
                        Some(bm_vec) => {
                            let bms = bm_vec.as_slice();
                            let mut bit_opt: Option<usize> = None;
                            let mut pass: usize = 0;
                            while pass < 2usize && bit_opt.is_none()
                                invariant
                                    0 <= pass <= 2usize,
                                    start < ipg_u,
                                    ipg_u == self.ipg as usize <= 8 * self.bs,
                                    bms@.len() == self.bs,
                                    bit_opt matches Some(b) ==> ({
                                        let ino64 = (g as u64) * (self.ipg as u64) + (b as u64) + 1u64;
                                        b < ipg_u && 1u64 <= ino64 && ino64 <= (self.inodes_count as u64)
                                    }),
                                decreases 2usize - pass,
                            {
                                let lo = if pass == 0usize { start } else { 0usize };
                                let hi = if pass == 0usize { ipg_u } else { start };
                                let mut i: usize = lo;
                                while i < hi
                                    invariant
                                        lo <= i <= hi <= ipg_u,
                                        ipg_u == self.ipg as usize <= 8 * self.bs,
                                        bms@.len() == self.bs,
                                        bit_opt matches Some(b) ==> ({
                                            let ino64 = (g as u64) * (self.ipg as u64) + (b as u64) + 1u64;
                                            b < ipg_u && 1u64 <= ino64 && ino64 <= (self.inodes_count as u64)
                                        }),
                                    decreases hi - i,
                                {
                                    if (i % 8usize) == 0usize && bms[i / 8usize] == 0xffu8 {
                                        let rem = hi - i;
                                        i += if rem >= 8usize { 8usize } else { rem };
                                        continue;
                                    }
                                    let mut ok = false;
                                    if let Some(base_ino) = (g as u64).checked_mul(self.ipg as u64) {
                                        if let Some(ino64) = base_ino.checked_add((i as u64) + 1u64) {
                                            if ino64 >= 1u64 && ino64 >= (first_ino as u64) && ino64 <= (self.inodes_count as u64) {
                                                let b_byte = bms[i / 8usize];
                                                let b_mask = 1u8 << ((i % 8usize) as u8);
                                                if (b_byte & b_mask) == 0u8 {
                                                    ok = true;
                                                }
                                            }
                                        }
                                    }
                                    if ok {
                                        bit_opt = Some(i);
                                        break;
                                    }
                                    i += 1;
                                }
                                pass += 1;
                            }
                            Some(bit_opt)
                        }
                        None => None,
                    },
                    None => None,
                };
                if let Some(bit_res) = in_txn_bit {
                    let bit = match bit_res {
                        Some(b) => b,
                        None => {
                            k += 1;
                            continue;
                        }
                    };
                    let updated = match &mut self.active_txn {
                        Some(txn) => txn.meta_blocks.set_bitmap_range_existing(&ib, bit, 1usize),
                        None => false,
                    };
                    if updated {
                        gd_set_u32(
                            self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                            GD_FREE_INODES_LO, GD_FREE_INODES_HI, free_inodes - 1u32,
                        );
                        if dir {
                            let u = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_USED_DIRS_LO, GD_USED_DIRS_HI);
                            gd_set_u32(
                                self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                                GD_USED_DIRS_LO, GD_USED_DIRS_HI, u.saturating_add(1u32),
                            );
                        }
                        let unused = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_ITABLE_UNUSED_LO, GD_ITABLE_UNUSED_HI);
                        let need = self.ipg - ((bit as u32) + 1u32);
                        if need < unused {
                            gd_set_u32(
                                self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                                GD_ITABLE_UNUSED_LO, GD_ITABLE_UNUSED_HI, need,
                            );
                        }
                        self.mark_ib_csum_dirty(g as u32);
                        self.gd_dirty = true;
                        sb_add_free_inodes_raw(self.sb.as_mut_slice(), -1i64);
                        self.sb_dirty = true;
                        self.ino_rover = (bit + 1usize) % ipg_u;
                        let ino_res = ((g as u64) * (self.ipg as u64) + (bit as u64) + 1u64) as u32;
                        return Ok(ino_res);
                    }
                }
            }
            let mut bm = if is_uninit {
                match self.init_inode_bitmap(g) {
                    Ok(v) => v,
                    Err(er) => return Err(er),
                }
            } else {
                match self.read_block(ib) {
                    Ok(v) => v,
                    Err(er) => return Err(er),
                }
            };
            let mut bit_opt: Option<usize> = None;
            let mut pass: usize = 0;
            while pass < 2usize && bit_opt.is_none()
                invariant
                    0 <= pass <= 2usize,
                    start < ipg_u,
                    ipg_u == self.ipg as usize <= 8 * self.bs,
                    bm@.len() == self.bs,
                    bit_opt matches Some(b) ==> ({
                        let ino64 = (g as u64) * (self.ipg as u64) + (b as u64) + 1u64;
                        b < ipg_u && ino64 <= (self.inodes_count as u64)
                    }),
                decreases 2usize - pass,
            {
                let lo = if pass == 0usize { start } else { 0usize };
                let hi = if pass == 0usize { ipg_u } else { start };
                let mut i: usize = lo;
                while i < hi
                    invariant
                        lo <= i <= hi <= ipg_u,
                        ipg_u == self.ipg as usize <= 8 * self.bs,
                        bm@.len() == self.bs,
                        bit_opt matches Some(b) ==> ({
                            let ino64 = (g as u64) * (self.ipg as u64) + (b as u64) + 1u64;
                            b < ipg_u && ino64 <= (self.inodes_count as u64)
                        }),
                    decreases hi - i,
                {
                    if (i % 8usize) == 0usize && bm[i / 8usize] == 0xffu8 {
                        let rem = hi - i;
                        i += if rem >= 8usize { 8usize } else { rem };
                        continue;
                    }
                    let mut ok = false;
                    if let Some(base_ino) = (g as u64).checked_mul(self.ipg as u64) {
                        if let Some(ino64) = base_ino.checked_add((i as u64) + 1u64) {
                            if ino64 >= (first_ino as u64) && ino64 <= (self.inodes_count as u64) {
                                let b_byte = bm[i / 8usize];
                                let b_mask = 1u8 << ((i % 8usize) as u8);
                                if (b_byte & b_mask) == 0u8 {
                                    ok = true;
                                }
                            }
                        }
                    }
                    if ok {
                        bit_opt = Some(i);
                        break;
                    }
                    i += 1;
                }
                pass += 1;
            }
            let bit = match bit_opt {
                Some(b) => b,
                None => {
                    k += 1;
                    continue;
                }
            };
            let idx = bit / 8usize;
            let mask = 1u8 << ((bit % 8usize) as u8);
            bm[idx] = bm[idx] | mask;
            let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
            if !defer_csum {
                gd_store_bitmap_csum(
                    self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
                    bm.as_slice(), self.bpg, self.ipg, false,
                );
            }
            match self.write_block_owned(ib, bm) {
                Ok(()) => {}
                Err(er) => return Err(er),
            }
            gd_set_u32(
                self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                GD_FREE_INODES_LO, GD_FREE_INODES_HI, free_inodes - 1u32,
            );
            if dir {
                let u = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_USED_DIRS_LO, GD_USED_DIRS_HI);
                gd_set_u32(
                    self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                    GD_USED_DIRS_LO, GD_USED_DIRS_HI, u.saturating_add(1u32),
                );
            }
            // bg_itable_unused counts never-used inodes at the table's end.
            let unused = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_ITABLE_UNUSED_LO, GD_ITABLE_UNUSED_HI);
            let need = self.ipg - ((bit as u32) + 1u32);
            if need < unused {
                gd_set_u32(
                    self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                    GD_ITABLE_UNUSED_LO, GD_ITABLE_UNUSED_HI, need,
                );
            }
            if defer_csum {
                self.mark_ib_csum_dirty(g as u32);
            } else {
                gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
            }
            self.gd_dirty = true;
            sb_add_free_inodes_raw(self.sb.as_mut_slice(), -1i64);
            self.sb_dirty = true;
            self.ino_rover = (bit + 1usize) % ipg_u;
            let ino_res = ((g as u64) * (self.ipg as u64) + (bit as u64) + 1u64) as u32;
            return Ok(ino_res);
        }
        Err(Error::NoSpace)
    }

    pub(crate) fn inode_is_free(&mut self, ino: u32) -> (res: Result<bool>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        if ino == 0 || ino > self.inodes_count {
            return Ok(true);
        }
        let g = ((ino - 1u32) / self.ipg) as usize;
        if g >= self.groups {
            return Ok(true);
        }
        let (s, e) = gd_slice_bounds(g, self.groups, self.desc_size, self.gdt.len());
        if (le16(&self.gdt.as_slice()[s..e], GD_FLAGS) & BG_INODE_UNINIT) != 0 {
            return Ok(true);
        }
        let bit = ((ino - 1u32) % self.ipg) as usize;
        let ib = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_INODE_BITMAP_LO, GD_INODE_BITMAP_HI);
        let bm = match self.read_block(ib) {
            Ok(v) => v,
            Err(er) => return Err(er),
        };
        Ok((bm[bit / 8usize] & (1u8 << ((bit % 8usize) as u8))) == 0u8)
    }

    #[verifier::rlimit(30)]
    pub(crate) fn free_inode(&mut self, ino: u32, dir: bool) -> (res: Result<()>)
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
    {
        self.dirty_inodes.remove(&ino);
        if self.last_dirty_ino == ino {
            self.last_dirty_ino = 0;
        }
        self.inode_cache.remove(&ino);
        #[cfg(not(verus_keep_ghost))]
        {
            if self.read_fast_ino == ino {
                self.read_fast_ino = 0u32;
            }
        }
        if ino == 0 || ino > self.inodes_count {
            return Err(Error::Corrupt("free_inode out of range"));
        }
        let g = ((ino - 1u32) / self.ipg) as usize;
        if g >= self.groups {
            return Err(Error::Corrupt("free_inode group out of range"));
        }
        let bit = ((ino - 1u32) % self.ipg) as usize;
        let ib = gd_u64(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_INODE_BITMAP_LO, GD_INODE_BITMAP_HI);
        let mut bm = match self.read_block(ib) {
            Ok(v) => v,
            Err(er) => return Err(er),
        };
        let idx = bit / 8usize;
        let mask = !(1u8 << ((bit % 8usize) as u8));
        bm[idx] = bm[idx] & mask;
        let defer_csum = self.csum && self.opts.defer_commit && self.journal.is_some() && g <= (u32::MAX as usize);
        if !defer_csum {
            gd_store_bitmap_csum(
                self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size,
                bm.as_slice(), self.bpg, self.ipg, false,
            );
        }
        match self.write_block_owned(ib, bm) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        let f = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_FREE_INODES_LO, GD_FREE_INODES_HI);
        gd_set_u32(
            self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
            GD_FREE_INODES_LO, GD_FREE_INODES_HI, f.saturating_add(1u32),
        );
        if dir {
            let u = gd_u32(self.gdt.as_slice(), g, self.groups, self.desc_size, GD_USED_DIRS_LO, GD_USED_DIRS_HI);
            gd_set_u32(
                self.gdt.as_mut_slice(), g, self.groups, self.desc_size,
                GD_USED_DIRS_LO, GD_USED_DIRS_HI, u.saturating_sub(1u32),
            );
        }
        if defer_csum {
            self.mark_ib_csum_dirty(g as u32);
        } else {
            gd_update_csum(self.gdt.as_mut_slice(), self.csum, self.csum_seed, g, self.groups, self.desc_size);
        }
        self.gd_dirty = true;
        sb_add_free_inodes_raw(self.sb.as_mut_slice(), 1i64);
        self.sb_dirty = true;
        Ok(())
    }

    pub(crate) fn add_blocks512(&self, ind: &mut Inode, blocks: i64)
        requires
            self.wf(),
            old(ind).valid(),
            -0x1_0000_0000i64 <= blocks && blocks <= 0x1_0000_0000i64,
        ensures
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        let per = (self.bs / 512usize) as i64;
        let b512 = ind.blocks512();
        proof {
            assert((b512 as int) <= 0xffff_ffff_ffffi64 as int);
            assert((blocks as int) * (per as int) >= -0x80_0000_0000i64 as int
                && (blocks as int) * (per as int) <= 0x80_0000_0000i64 as int)
                by (nonlinear_arith)
                requires -0x1_0000_0000i64 <= blocks <= 0x1_0000_0000i64, 2 <= per <= 128;
        }
        let v = (b512 as i64) + blocks * per;
        ind.set_blocks512(v as u64);
    }
}

} // verus!
