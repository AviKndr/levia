// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Extent leaf transformation (`ext_mutate_leaf_at`) with splitting, propagation, and pruning.

use alloc::vec;
use alloc::vec::Vec;
use crate::extent::{extent_index_insert, extent_index_slot, extent_node_cap, extent_split_node, ExtentHeader};
use crate::extent_vec::{apply_leaf_transform_op, extent_leaf_parse_all, extent_leaf_write_all, leaf_extents_eq, LeafExtent, LeafTransformOp};
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    /// Transform the leaf covering `target_lblk` via `op`, handling splitting
    /// (with upfront block reservation), ancestor min-key propagation, and empty-node pruning.
    pub(crate) fn ext_mutate_leaf_at(
        &mut self,
        ind: &mut Inode,
        target_lblk: u32,
        goal: u64,
        op: LeafTransformOp,
    ) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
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
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        // Fast path for inline depth-0 extent append/first-insert (0 heap allocations).
        if let LeafTransformOp::Insert(ext) = op {
            if !ext.unwritten && ext.len >= 1u32 && ext.len <= 32768u32 && ext.pblk <= 0xffff_ffff_ffffu64 {
                let r_sl = ind.root();
                let magic = le16(r_sl, 0usize);
                let entries = le16(r_sl, 2usize) as usize;
                let max_ent = le16(r_sl, 4usize) as usize;
                let depth = le16(r_sl, 6usize);
                if magic == EXT_MAGIC && depth == 0u16 && max_ent >= 1usize && max_ent <= 4usize && entries <= max_ent {
                    let ep = ext.pblk;
                    proof {
                        assert((ep & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((ep >> 32u64) & 0xffffu64) <= 0xffffu64)
                            by (bit_vector);
                    }
                    let pblk_hi = ((ep >> 32u64) & 0xffffu64) as u16;
                    let pblk_lo = (ep & 0xffff_ffffu64) as u32;
                    if entries == 0usize {
                        set16(ind.raw.as_mut_slice(), I_BLOCK + 2usize, 1u16);
                        set32(ind.raw.as_mut_slice(), I_BLOCK + 12usize, ext.start);
                        set16(ind.raw.as_mut_slice(), I_BLOCK + 16usize, ext.len as u16);
                        set16(ind.raw.as_mut_slice(), I_BLOCK + 18usize, pblk_hi);
                        set32(ind.raw.as_mut_slice(), I_BLOCK + 20usize, pblk_lo);
                        return Ok(());
                    }
                    let last_off = 12usize + (entries - 1usize) * 12usize;
                    let last_start = le32(r_sl, last_off);
                    let last_raw_len = le16(r_sl, last_off + 4usize);
                    let last_unwritten = last_raw_len > 32768u16;
                    let last_len = if last_unwritten { (last_raw_len - 32768u16) as u32 } else { last_raw_len as u32 };
                    let last_pblk = ((le16(r_sl, last_off + 6usize) as u64) << 32u64) | (le32(r_sl, last_off + 8usize) as u64);
                    let last_end_ok = last_len >= 1u32 && (last_start as u64) + (last_len as u64) <= (u32::MAX as u64);
                    if last_end_ok {
                        let last_end = last_start + last_len;
                        if !last_unwritten
                            && ext.start == last_end
                            && last_pblk <= 0xffff_ffff_ffffu64 - (last_len as u64)
                            && ext.pblk == last_pblk + (last_len as u64)
                            && last_len + ext.len <= 32768u32
                        {
                            let new_len = (last_len + ext.len) as u16;
                            set16(ind.raw.as_mut_slice(), I_BLOCK + last_off + 4usize, new_len);
                            return Ok(());
                        }
                        if ext.start >= last_end && entries < max_ent {
                            let new_off = 12usize + entries * 12usize;
                            set16(ind.raw.as_mut_slice(), I_BLOCK + 2usize, (entries + 1usize) as u16);
                            set32(ind.raw.as_mut_slice(), I_BLOCK + new_off, ext.start);
                            set16(ind.raw.as_mut_slice(), I_BLOCK + new_off + 4usize, ext.len as u16);
                            set16(ind.raw.as_mut_slice(), I_BLOCK + new_off + 6usize, pblk_hi);
                            set32(ind.raw.as_mut_slice(), I_BLOCK + new_off + 8usize, pblk_lo);
                            return Ok(());
                        }
                    }
                }
            }
        }
        let mut path: Vec<(u64, Vec<u8>, usize)> = Vec::new();
        let mut cur_b: u64 = 0;
        let mut cur_buf = slice_to_vec(ind.root());
        let mut prev_depth: u16 = EXT4_MAX_EXTENT_DEPTH + 1u16;
        loop
            invariant
                self.wf(),
                self.spec_same_layout(old(self)),
                ind.raw@.len() == old(ind).raw@.len(),
                1u16 <= prev_depth && prev_depth <= EXT4_MAX_EXTENT_DEPTH + 1u16,
                path@.len() <= EXT4_MAX_EXTENT_DEPTH,
                path@.len() + (prev_depth as int) <= (EXT4_MAX_EXTENT_DEPTH as int) + 1,
                (cur_b == 0 <==> path@.len() == 0),
                forall|i: int| 0 <= i < path@.len() ==> ((i == 0) <==> (#[trigger] path@[i]).0 == 0),
                (cur_b == 0 ==> cur_buf@.len() == 60) && (cur_b != 0 ==> cur_buf@.len() == self.bs),
                forall|i: int| 0 <= i < path@.len() ==>
                    (#[trigger] path@[i]).1@.len() >= 12
                    && 12 + ((path@[i]).2 as int) * 12 + 12 <= (path@[i]).1@.len()
                    && ((path@[i]).0 == 0 ==> (path@[i]).1@.len() == 60)
                    && ((path@[i]).0 != 0 ==> (path@[i]).1@.len() == self.bs),
            decreases prev_depth,
        {
            let hdr = match ExtentHeader::parse(cur_buf.as_slice()) {
                Ok(h) => h,
                Err(e) => return Err(e),
            };
            if hdr.depth >= prev_depth {
                return Err(Error::Corrupt("extent tree depth not decreasing"));
            }
            if hdr.depth == 0 {
                proof {
                    assert(prev_depth >= 1u16);
                }
                break;
            }
            if hdr.entries == 0 {
                return Err(Error::Corrupt("empty internal extent node"));
            }
            let slot = extent_index_slot(cur_buf.as_slice(), &hdr, target_lblk);
            let e = 12 + slot * 12;
            let child = ((le16(cur_buf.as_slice(), e + 8) as u64) << 32u64) | (le32(cur_buf.as_slice(), e + 4) as u64);
            if child == 0 {
                return Err(Error::Corrupt("zero extent child block"));
            }
            path.push((cur_b, cur_buf, slot));
            cur_b = child;
            prev_depth = hdr.depth;
            cur_buf = match self.read_block(child) {
                Ok(v) => v,
                Err(er) => return Err(er),
            };
        }

        let old_exts = match extent_leaf_parse_all(cur_buf.as_slice()) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let old_first = if !old_exts.is_empty() { Some(old_exts[0].start) } else { None };
        let (new_exts, freed_spans) = apply_leaf_transform_op(old_exts.as_slice(), op);
        if leaf_extents_eq(new_exts.as_slice(), old_exts.as_slice()) && freed_spans.is_empty() {
            return Ok(());
        }

        let hdr = match ExtentHeader::parse(cur_buf.as_slice()) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        proof {
            assert(12 + (spec_le16(cur_buf@, 4) as int) * 12 <= cur_buf@.len());
        }
        if new_exts.is_empty() {
            if cur_b == 0 {
                let empty_exts: Vec<LeafExtent> = Vec::new();
                let _ = extent_leaf_write_all(cur_buf.as_mut_slice(), empty_exts.as_slice());
                ind.copy_to_root(cur_buf.as_slice());
            } else {
                match self.free_blocks_run(cur_b, 1u32, true) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                self.add_blocks512(ind, -1i64);
                let mut idx = path.len();
                while idx > 0
                    invariant
                        0 <= idx <= path@.len(),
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
                        ind.valid(),
                        ind.ino == old(ind).ino,
                        ind.raw@.len() == old(ind).raw@.len(),
                        forall|i: int| 0 <= i < path@.len() ==>
                            (#[trigger] path@[i]).1@.len() >= 12
                            && 12 + ((path@[i]).2 as int) * 12 + 4 <= (path@[i]).1@.len()
                            && ((path@[i]).0 == 0 ==> (path@[i]).1@.len() == 60)
                            && ((path@[i]).0 != 0 ==> (path@[i]).1@.len() == self.bs),
                    decreases idx,
                {
                    idx -= 1;
                    let pb = path[idx].0;
                    let pslot = path[idx].2;
                    let pn = le16(path[idx].1.as_slice(), 2) as usize;
                    if pn == 0 || pslot >= pn || 12 + pn * 12 > path[idx].1.len() {
                        return Err(Error::Corrupt("extent parent slot out of bounds"));
                    }
                    {
                        let pbuf = path[idx].1.as_mut_slice();
                        let ghost pbuf_len = pbuf@.len();
                        let mut j = pslot;
                        while j + 1 < pn
                            invariant
                                pslot <= j && j <= pn - 1,
                                12 + pn * 12 <= pbuf@.len(),
                                pbuf@.len() == pbuf_len,
                                pbuf@.len() <= 65536usize,
                            decreases pn - 1 - j,
                        {
                            proof {
                                assert(12 + (j as int) * 12 + 12 <= (pbuf@.len() as int)
                                    && 12 + ((j + 1) as int) * 12 + 12 <= (pbuf@.len() as int))
                                    by (nonlinear_arith)
                                    requires j + 1 < pn, 12 + (pn as int) * 12 <= pbuf@.len() as int;
                            }
                            let dst = 12 + j * 12;
                            let src = 12 + (j + 1) * 12;
                            copy_within_bytes(pbuf, dst, src, 12usize);
                            j += 1;
                        }
                        let last = 12 + (pn - 1) * 12;
                        fill_bytes_at(pbuf, last, 12usize, 0u8);
                        set16(pbuf, 2, (pn - 1) as u16);
                    }
                    if pn - 1 == 0 {
                        if pb == 0 {
                            set16(path[idx].1.as_mut_slice(), 4, 4u16);
                            set16(path[idx].1.as_mut_slice(), 6, 0u16);
                            ind.copy_to_root(path[idx].1.as_slice());
                            break;
                        } else {
                            match self.free_blocks_run(pb, 1u32, true) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                            self.add_blocks512(ind, -1i64);
                        }
                    } else {
                        if pb == 0 {
                            ind.copy_to_root(path[idx].1.as_slice());
                        } else {
                            let mut clone = slice_to_vec(path[idx].1.as_slice());
                            match self.write_node(ind, pb, clone.as_mut_slice()) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                        }
                        if pslot == 0 {
                            let new_min = le32(path[idx].1.as_slice(), 12);
                            match self.ext_propagate_min_key(ind, &mut path, idx, new_min) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                        }
                        break;
                    }
                }
            }
        } else if extent_leaf_write_all(cur_buf.as_mut_slice(), new_exts.as_slice()) {
            if cur_b == 0 {
                ind.copy_to_root(cur_buf.as_slice());
            } else {
                match self.write_node(ind, cur_b, cur_buf.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                let changed_first = match old_first {
                    Some(of) => of != new_exts[0].start,
                    None => true,
                };
                if changed_first {
                    let new_min = new_exts[0].start;
                    let start_up = path.len();
                    match self.ext_propagate_min_key(ind, &mut path, start_up, new_min) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                }
            }
        } else {
            let mut need: usize = 1;
            let mut pi = path.len();
            while pi > 0
                invariant
                    0 <= pi <= path@.len(),
                    path@.len() <= EXT4_MAX_EXTENT_DEPTH,
                    1 <= need && need <= 1 + path@.len() - pi,
                    forall|i: int| 0 <= i < path@.len() ==> (#[trigger] path@[i]).1@.len() >= 12,
                decreases pi,
            {
                pi -= 1;
                let pbuf = path[pi].1.as_slice();
                if le16(pbuf, 2) >= le16(pbuf, 4) {
                    need += 1;
                } else {
                    break;
                }
            }
            let root_depth = le16(ind.root(), 6);
            if need > path.len() + 1 && root_depth >= EXT4_MAX_EXTENT_DEPTH {
                return Err(Error::Corrupt("extent tree depth exceeds max"));
            }
            if cur_b != 0 && new_exts.len() > (hdr.max as usize) * 2usize {
                return Err(Error::Corrupt("extent leaf split exceeds 2 nodes"));
            }
            let mut reserved: Vec<u64> = Vec::new();
            while reserved.len() < need
                invariant
                    0 <= reserved@.len() <= need,
                    self.wf(),
                    ind.raw@.len() == old(ind).raw@.len(),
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
                decreases need - reserved@.len(),
            {
                match self.alloc_block(goal) {
                    Ok(b) => reserved.push(b),
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                }
            }
            if cur_b == 0 {
                let nb = match self.grow_root(ind, goal, &mut reserved) {
                    Ok(b) => b,
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                };
                let mut blk = match self.read_block(nb) {
                    Ok(v) => v,
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                };
                match ExtentHeader::parse(blk.as_slice()) {
                    Ok(_) => {}
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                }
                if !extent_leaf_write_all(blk.as_mut_slice(), new_exts.as_slice()) {
                    self.free_reserved_blocks(&reserved);
                    return Err(Error::Corrupt("grown leaf cannot hold extents"));
                }
                match self.write_node(ind, nb, blk.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                }
            } else {
                let mut mid = new_exts.len() / 2usize;
                if old_exts.len() == (hdr.max as usize) && new_exts.len() == (hdr.max as usize) + 1usize {
                    let split_key = old_exts[old_exts.len() / 2usize].start;
                    if mid + 1 <= (hdr.max as usize) && new_exts[mid].start < split_key {
                        mid += 1;
                    }
                }
                let left = &new_exts.as_slice()[..mid];
                let right = &new_exts.as_slice()[mid..];
                if left.is_empty() || right.is_empty() {
                    self.free_reserved_blocks(&reserved);
                    return Err(Error::Corrupt("empty split half"));
                }
                if !extent_leaf_write_all(cur_buf.as_mut_slice(), left) {
                    self.free_reserved_blocks(&reserved);
                    return Err(Error::Corrupt("split left leaf overflow"));
                }
                match self.write_node(ind, cur_b, cur_buf.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                }
                let changed_left_first = match old_first {
                    Some(of) => of != left[0].start,
                    None => true,
                };
                if changed_left_first {
                    let new_min = left[0].start;
                    let start_up = path.len();
                    match self.ext_propagate_min_key(ind, &mut path, start_up, new_min) {
                        Ok(()) => {}
                        Err(e) => {
                            self.free_reserved_blocks(&reserved);
                            return Err(e);
                        }
                    }
                }
                let nb = match self.take_reserved(&mut reserved, goal) {
                    Ok(b) => b,
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                };
                self.add_blocks512(ind, 1i64);
                let mut new_leaf = vec![0u8; self.bs];
                set16(new_leaf.as_mut_slice(), 0, EXT_MAGIC);
                set16(new_leaf.as_mut_slice(), 4, extent_node_cap(self.bs));
                set16(new_leaf.as_mut_slice(), 6, 0u16);
                if !extent_leaf_write_all(new_leaf.as_mut_slice(), right) {
                    self.free_reserved_blocks(&reserved);
                    return Err(Error::Corrupt("split right leaf overflow"));
                }
                match self.write_node(ind, nb, new_leaf.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => {
                        self.free_reserved_blocks(&reserved);
                        return Err(e);
                    }
                }
                let mut ins_k = right[0].start;
                let mut ins_b = nb;
                let mut lvl = path.len();
                while lvl > 0
                    invariant
                        0 <= lvl <= path@.len(),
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
                        ind.valid(),
                        ind.ino == old(ind).ino,
                        ind.raw@.len() == old(ind).raw@.len(),
                        forall|i: int| 0 <= i < path@.len() ==> ((i == 0) <==> (#[trigger] path@[i]).0 == 0),
                        forall|i: int| 0 <= i < path@.len() ==>
                            (#[trigger] path@[i]).1@.len() >= 12
                            && ((path@[i]).0 == 0 ==> (path@[i]).1@.len() == 60)
                            && ((path@[i]).0 != 0 ==> (path@[i]).1@.len() == self.bs),
                    decreases lvl,
                {
                    lvl -= 1;
                    let pb = path[lvl].0;
                    let ph = match ExtentHeader::parse(path[lvl].1.as_slice()) {
                        Ok(h) => h,
                        Err(e) => {
                            self.free_reserved_blocks(&reserved);
                            return Err(e);
                        }
                    };
                    if ph.entries < ph.max {
                        extent_index_insert(path[lvl].1.as_mut_slice(), ins_k, ins_b);
                        if pb == 0 {
                            ind.copy_to_root(path[lvl].1.as_slice());
                        } else {
                            let mut clone = slice_to_vec(path[lvl].1.as_slice());
                            match self.write_node(ind, pb, clone.as_mut_slice()) {
                                Ok(()) => {}
                                Err(e) => {
                                    self.free_reserved_blocks(&reserved);
                                    return Err(e);
                                }
                            }
                        }
                        break;
                    }
                    if lvl > 0 {
                        let mut split_idx = extent_split_node(path[lvl].1.as_mut_slice(), self.bs);
                        let sh = match ExtentHeader::parse(split_idx.as_slice()) {
                            Ok(h) => h,
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        };
                        let lh = match ExtentHeader::parse(path[lvl].1.as_slice()) {
                            Ok(h) => h,
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        };
                        if sh.entries == 0 || sh.entries >= sh.max || lh.entries >= lh.max {
                            self.free_reserved_blocks(&reserved);
                            return Err(Error::Corrupt("split internal node invariant"));
                        }
                        if ins_k >= le32(split_idx.as_slice(), 12) {
                            extent_index_insert(split_idx.as_mut_slice(), ins_k, ins_b);
                        } else {
                            extent_index_insert(path[lvl].1.as_mut_slice(), ins_k, ins_b);
                        }
                        let p_nb = match self.take_reserved(&mut reserved, goal) {
                            Ok(b) => b,
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        };
                        self.add_blocks512(ind, 1i64);
                        let mut clone = slice_to_vec(path[lvl].1.as_slice());
                        match self.write_node(ind, pb, clone.as_mut_slice()) {
                            Ok(()) => {}
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        }
                        match self.write_node(ind, p_nb, split_idx.as_mut_slice()) {
                            Ok(()) => {}
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        }
                        ins_k = le32(split_idx.as_slice(), 12);
                        ins_b = p_nb;
                    } else {
                        let root_nb = match self.grow_root(ind, goal, &mut reserved) {
                            Ok(b) => b,
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        };
                        let mut blk = match self.read_block(root_nb) {
                            Ok(v) => v,
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        };
                        let rh = match ExtentHeader::parse(blk.as_slice()) {
                            Ok(h) => h,
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        };
                        if rh.entries >= rh.max {
                            self.free_reserved_blocks(&reserved);
                            return Err(Error::Corrupt("grown root full on split"));
                        }
                        extent_index_insert(blk.as_mut_slice(), ins_k, ins_b);
                        match self.write_node(ind, root_nb, blk.as_mut_slice()) {
                            Ok(()) => {}
                            Err(e) => {
                                self.free_reserved_blocks(&reserved);
                                return Err(e);
                            }
                        }
                    }
                }
            }
            self.free_reserved_blocks(&reserved);
        }

        let mut fi: usize = 0;
        while fi < freed_spans.len()
            invariant
                0 <= fi <= freed_spans@.len(),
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
                ind.valid(),
                ind.ino == old(ind).ino,
                ind.raw@.len() == old(ind).raw@.len(),
            decreases freed_spans@.len() - fi,
        {
            let (fp, flen) = freed_spans[fi];
            match self.free_blocks_run(fp, flen, false) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            self.add_blocks512(ind, -(flen as i64));
            fi += 1;
        }
        Ok(())
    }

}

} // verus!
