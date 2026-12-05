// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Extent tree insertion, growth, allocation, min-key propagation, and tail truncation.

use alloc::vec;
use alloc::vec::Vec;
use crate::extent::*;
use crate::extent_vec::{LeafExtent, LeafTransformOp};
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- extent tree growth, split, punch & zero --------------------------------

    pub(crate) fn write_node(&mut self, ind: &Inode, b: u64, node: &mut [u8]) -> (res: Result<()>)
        requires
            old(self).wf(),
            ind.valid(),
            old(node)@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
            final(node)@.len() == old(node)@.len(),
    {
        let _ = extent_tail_csum(ind.seed(self.csum_seed), self.csum, node);
        self.write_block(b, node)
    }

    /// How many new blocks inserting `lblk -> pblk` will take: one for every
    /// node that must split, from the leaf up while they are full, the root's
    /// growth counted the same way.
    pub(crate) fn ext_insert_need(&mut self, ind: &Inode, lblk: u32, pblk: u64) -> (res: Result<usize>)
        requires
            old(self).wf(),
            ind.valid(),
        ensures
            final(self).wf(),
            final(self).spec_same_layout(old(self)),
    {
        let mut full: Vec<bool> = Vec::new();
        let mut node = slice_to_vec(ind.root());
        let mut prev_depth: u16 = EXT4_MAX_EXTENT_DEPTH + 1u16;
        loop
            invariant
                self.wf(),
                self.spec_same_layout(old(self)),
                prev_depth <= EXT4_MAX_EXTENT_DEPTH + 1u16,
                node@.len() >= 12,
            decreases prev_depth,
        {
            let hdr = match ExtentHeader::parse(node.as_slice()) {
                Ok(h) => h,
                Err(e) => return Err(e),
            };
            if hdr.depth >= prev_depth {
                return Err(Error::Corrupt("extent tree depth not decreasing"));
            }
            if hdr.depth == 0 {
                full.push(!extent_leaf_insert(node.as_mut_slice(), lblk, pblk));
                break;
            }
            if hdr.entries == 0 {
                return Err(Error::Corrupt("empty internal extent node"));
            }
            full.push(hdr.entries >= hdr.max);
            let slot = extent_index_slot(node.as_slice(), &hdr, lblk);
            let e = 12 + slot * 12;
            let child = ((le16(node.as_slice(), e + 8) as u64) << 32u64) | (le32(node.as_slice(), e + 4) as u64);
            prev_depth = hdr.depth;
            node = match self.read_block(child) {
                Ok(v) => v,
                Err(er) => return Err(er),
            };
        }
        let mut cnt: usize = 0;
        let mut idx = full.len();
        while idx > 0
            invariant 0 <= cnt && cnt <= full@.len() - idx && idx <= full@.len(),
            decreases idx,
        {
            idx -= 1;
            if full[idx] {
                cnt += 1;
            } else {
                break;
            }
        }
        Ok(cnt)
    }

    /// A block for the tree from the ones `ext_insert()` set aside.
    pub(crate) fn take_reserved(&mut self, reserved: &mut Vec<u64>, goal: u64) -> (res: Result<u64>)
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
        match reserved.pop() {
            Some(b) => Ok(b),
            None => self.alloc_block(goal),
        }
    }

    pub(crate) fn free_reserved_blocks(&mut self, reserved: &Vec<u64>)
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
        let mut i: usize = 0;
        while i < reserved.len()
            invariant
                0 <= i <= reserved@.len(),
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
            decreases reserved@.len() - i,
        {
            let _ = self.free_block(reserved[i]);
            i += 1;
        }
    }

    pub(crate) fn insert_below(
        &mut self,
        ind: &mut Inode,
        b: u64,
        lblk: u32,
        pblk: u64,
        reserved: &mut Vec<u64>,
        max_depth: u16,
    ) -> (res: Result<Option<(u32, u64)>>)
        requires
            old(self).wf(),
            old(ind).valid(),
            max_depth <= EXT4_MAX_EXTENT_DEPTH,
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
        decreases max_depth,
    {
        let mut node = match self.read_block(b) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let hdr = match ExtentHeader::parse(node.as_slice()) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if hdr.depth > max_depth {
            return Err(Error::Corrupt("extent tree depth mismatch"));
        }
        if hdr.depth == 0 {
            if extent_leaf_insert(node.as_mut_slice(), lblk, pblk) {
                match self.write_node(ind, b, node.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                return Ok(None);
            }
            let mut new = extent_split_node(node.as_mut_slice(), self.bs);
            let k = le32(new.as_slice(), 12);
            if lblk >= k {
                let _ = extent_leaf_insert(new.as_mut_slice(), lblk, pblk);
            } else {
                let _ = extent_leaf_insert(node.as_mut_slice(), lblk, pblk);
            }
            let nb = match self.take_reserved(reserved, pblk) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            self.add_blocks512(ind, 1i64);
            match self.write_node(ind, b, node.as_mut_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            match self.write_node(ind, nb, new.as_mut_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            return Ok(Some((le32(new.as_slice(), 12), nb)));
        }
        if hdr.entries == 0 {
            return Err(Error::Corrupt("empty internal extent node"));
        }
        let slot = extent_index_slot(node.as_slice(), &hdr, lblk);
        let e = 12 + slot * 12;
        if lblk < le32(node.as_slice(), e) {
            set32(node.as_mut_slice(), e, lblk);
        }
        let child = ((le16(node.as_slice(), e + 8) as u64) << 32u64) | (le32(node.as_slice(), e + 4) as u64);
        let split = match self.insert_below(ind, child, lblk, pblk, reserved, hdr.depth - 1u16) {
            Ok(s) => s,
            Err(er) => return Err(er),
        };
        let (k, cb) = match split {
            Some(x) => x,
            None => {
                match self.write_node(ind, b, node.as_mut_slice()) {
                    Ok(()) => return Ok(None),
                    Err(er) => return Err(er),
                }
            }
        };
        if le16(node.as_slice(), 2) < le16(node.as_slice(), 4) {
            extent_index_insert(node.as_mut_slice(), k, cb);
            match self.write_node(ind, b, node.as_mut_slice()) {
                Ok(()) => return Ok(None),
                Err(er) => return Err(er),
            }
        }
        if le16(node.as_slice(), 4) < 2 {
            return Err(Error::Corrupt("extent index node max < 2"));
        }
        let mut new = extent_split_node(node.as_mut_slice(), self.bs);
        if k >= le32(new.as_slice(), 12) {
            extent_index_insert(new.as_mut_slice(), k, cb);
        } else {
            extent_index_insert(node.as_mut_slice(), k, cb);
        }
        let nb = match self.take_reserved(reserved, pblk) {
            Ok(x) => x,
            Err(er) => return Err(er),
        };
        self.add_blocks512(ind, 1i64);
        match self.write_node(ind, b, node.as_mut_slice()) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        match self.write_node(ind, nb, new.as_mut_slice()) {
            Ok(()) => {}
            Err(er) => return Err(er),
        }
        Ok(Some((le32(new.as_slice(), 12), nb)))
    }

    pub(crate) fn grow_root(&mut self, ind: &mut Inode, goal: u64, reserved: &mut Vec<u64>) -> (res: Result<u64>)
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
        let root = slice_to_vec(ind.root());
        let hdr = match ExtentHeader::parse(root.as_slice()) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if hdr.depth >= EXT4_MAX_EXTENT_DEPTH {
            return Err(Error::Corrupt("extent tree depth exceeds max"));
        }
        let nb = match self.take_reserved(reserved, goal) {
            Ok(b) => b,
            Err(e) => return Err(e),
        };
        self.add_blocks512(ind, 1i64);
        let mut blk = extent_grow_root_buf(root.as_slice(), self.bs, extent_node_cap(self.bs));
        match self.write_node(ind, nb, blk.as_mut_slice()) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let mut next_root = vec![0u8; 60usize];
        extent_reset_root_for_grow(next_root.as_mut_slice(), hdr.depth, nb);
        ind.copy_to_root(next_root.as_slice());
        Ok(nb)
    }

    pub(crate) fn ext_insert(&mut self, ind: &mut Inode, lblk: u32, pblk: u64) -> (res: Result<()>)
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
        let cur = match self.map_extent(ind, lblk) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        match cur {
            ExtentLookup::Hole => {}
            _ => return Err(Error::Corrupt("overlapping extent insert")),
        }
        let need = match self.ext_insert_need(ind, lblk, pblk) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
        let mut reserved: Vec<u64> = Vec::new();
        while reserved.len() < need
            invariant
                0 <= reserved@.len() <= need,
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
            decreases need - reserved@.len(),
        {
            match self.alloc_block(pblk) {
                Ok(b) => reserved.push(b),
                Err(e) => {
                    self.free_reserved_blocks(&reserved);
                    return Err(e);
                }
            }
        }
        let r = self.ext_insert_with(ind, lblk, pblk, &mut reserved);
        self.free_reserved_blocks(&reserved);
        r
    }

    pub(crate) fn ext_insert_with(&mut self, ind: &mut Inode, lblk: u32, pblk: u64, reserved: &mut Vec<u64>) -> (res: Result<()>)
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
        let mut root = slice_to_vec(ind.root());
        let rh = match ExtentHeader::parse(root.as_slice()) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if rh.depth == 0 {
            if extent_leaf_insert(root.as_mut_slice(), lblk, pblk) {
                ind.copy_to_root(root.as_slice());
                return Ok(());
            }
            match self.grow_root(ind, pblk, reserved) {
                Ok(_) => {}
                Err(e) => return Err(e),
            }
            root = slice_to_vec(ind.root());
        }
        let n = le16(root.as_slice(), 2) as usize;
        let hdr = match ExtentHeader::parse(root.as_slice()) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if hdr.depth == 0 || hdr.entries == 0 {
            return Err(Error::Corrupt("invalid grown root extent header"));
        }
        let slot = extent_index_slot(root.as_slice(), &hdr, lblk);
        let e = 12 + slot * 12;
        if lblk < le32(root.as_slice(), e) {
            set32(root.as_mut_slice(), e, lblk);
            ind.copy_to_root(root.as_slice());
        }
        let child = ((le16(root.as_slice(), e + 8) as u64) << 32u64) | (le32(root.as_slice(), e + 4) as u64);
        let split = match self.insert_below(ind, child, lblk, pblk, reserved, hdr.depth - 1u16) {
            Ok(s) => s,
            Err(er) => return Err(er),
        };
        let (k, cb) = match split {
            Some(x) => x,
            None => return Ok(()),
        };
        if n < 4 {
            let mut r = slice_to_vec(ind.root());
            let rh = match ExtentHeader::parse(r.as_slice()) {
                Ok(h) => h,
                Err(er) => return Err(er),
            };
            if rh.entries < rh.max {
                extent_index_insert(r.as_mut_slice(), k, cb);
                ind.copy_to_root(r.as_slice());
                return Ok(());
            }
            return Err(Error::Corrupt("root extent header entries full"));
        }
        let nb = match self.grow_root(ind, pblk, reserved) {
            Ok(b) => b,
            Err(er) => return Err(er),
        };
        let mut blk = match self.read_block(nb) {
            Ok(v) => v,
            Err(er) => return Err(er),
        };
        let bh = match ExtentHeader::parse(blk.as_slice()) {
            Ok(h) => h,
            Err(er) => return Err(er),
        };
        if bh.entries >= bh.max {
            return Err(Error::Corrupt("grown root block full"));
        }
        extent_index_insert(blk.as_mut_slice(), k, cb);
        self.write_node(ind, nb, blk.as_mut_slice())
    }

    /// Allocate `1..=want` contiguous blocks disjoint from prior active allocations and
    /// Live extent allocation theorem: allocates up to `want` contiguous blocks disjoint from
    /// prior pending freed-block sets (both active transaction and journal pending freed blocks),
    /// within filesystem bounds, and inserts the mapped extent into `ind`.
    pub(crate) fn extent_alloc(&mut self, ind: &mut Inode, lblk: u32, goal: u64, want: u32) -> (res: Result<(u64, u32)>)
        requires
            old(self).wf(),
            old(ind).valid(),
            want >= 1u32,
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
            res matches Ok((p0, got)) ==> (
                got >= 1u32
                && got <= want
                && final(self).first_data_block <= p0
                && (p0 as int) + (got as int) <= (final(self).blocks_count as int)
                && match old(self).active_txn {
                    Some(t) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] t.freed_blocks@.contains((p0 + x) as u64),
                    None => true,
                }
                && match old(self).journal {
                    Some(j) => forall|x: int| 0 <= x < (got as int) ==> !#[trigger] j.pending.freed_blocks@.contains((p0 + x) as u64),
                    None => true,
                }
            ),
    {
        let (p, got) = match self.alloc_blocks_contig(goal, want) {
            Ok(x) => x,
            Err(e) => return Err(e),
        };
        if got == 1u32 {
            match self.ext_insert(ind, lblk, p) {
                Ok(()) => {}
                Err(e) => {
                    if e == Error::NoSpace {
                        let _ = self.free_block(p);
                    }
                    return Err(e);
                }
            }
            self.add_blocks512(ind, 1i64);
        } else {
            let ext = LeafExtent { start: lblk, len: got, pblk: p, unwritten: false };
            match self.ext_mutate_leaf_at(ind, lblk, goal, LeafTransformOp::Insert(ext)) {
                Ok(()) => {}
                Err(e) => {
                    if e == Error::NoSpace {
                        let _ = self.free_blocks_run(p, got, false);
                    }
                    return Err(e);
                }
            }
            self.add_blocks512(ind, got as i64);
        }
        Ok((p, got))
    }

    pub(crate) fn alloc_mapped(&mut self, ind: &mut Inode, lblk: u32, goal: u64) -> (res: Result<u64>)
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
            res matches Ok(p) ==> final(self).first_data_block <= p && p < final(self).blocks_count,
    {
        match self.extent_alloc(ind, lblk, goal, 1u32) {
            Ok((p, _)) => Ok(p),
            Err(e) => Err(e),
        }
    }

    pub(crate) fn ext_propagate_min_key(
        &mut self,
        ind: &mut Inode,
        path: &mut Vec<(u64, Vec<u8>, usize)>,
        start_up: usize,
        new_min: u32,
    ) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(ind).valid(),
            start_up <= old(path)@.len(),
            forall|i: int| 0 <= i < old(path)@.len() ==>
                (#[trigger] old(path)@[i]).1@.len() >= 12
                && 12 + ((old(path)@[i]).2 as int) * 12 + 4 <= (old(path)@[i]).1@.len()
                && ((old(path)@[i]).0 == 0 ==> (old(path)@[i]).1@.len() == 60)
                && ((old(path)@[i]).0 != 0 ==> (old(path)@[i]).1@.len() == old(self).bs),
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
            final(path)@.len() == old(path)@.len(),
            forall|i: int| 0 <= i < final(path)@.len() ==>
                (#[trigger] final(path)@[i]).0 == old(path)@[i].0
                && final(path)@[i].2 == old(path)@[i].2
                && final(path)@[i].1@.len() == old(path)@[i].1@.len(),
    {
        let mut up = start_up;
        while up > 0
            invariant
                0 <= up <= path@.len(),
                path@.len() == old(path)@.len(),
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
                    (#[trigger] path@[i]).0 == old(path)@[i].0
                    && path@[i].2 == old(path)@[i].2
                    && path@[i].1@.len() == old(path)@[i].1@.len()
                    && path@[i].1@.len() >= 12
                    && 12 + (path@[i].2 as int) * 12 + 4 <= path@[i].1@.len()
                    && (path@[i].0 == 0 ==> path@[i].1@.len() == 60)
                    && (path@[i].0 != 0 ==> path@[i].1@.len() == self.bs),
            decreases up,
        {
            up -= 1;
            let ub = path[up].0;
            let uslot = path[up].2;
            set32(path[up].1.as_mut_slice(), 12 + uslot * 12, new_min);
            if ub == 0 {
                ind.copy_to_root(path[up].1.as_slice());
            } else {
                let mut clone = slice_to_vec(path[up].1.as_slice());
                match self.write_node(ind, ub, clone.as_mut_slice()) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            if uslot != 0 {
                break;
            }
        }
        Ok(())
    }


    pub(crate) fn release_blocks(&mut self, ind: &mut Inode, keep: u32) -> (res: Result<()>)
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
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
    {
        if !ind.uses_extents() { return Ok(()); }
        let leaf_is_meta = ind.is_dir() || (ind.mode() & S_IFMT) == S_IFLNK;
        let mut root = slice_to_vec(ind.root());
        match self.remove_tail(ind, root.as_mut_slice(), keep, leaf_is_meta, EXT4_MAX_EXTENT_DEPTH) {
            Ok(_) => {}
            Err(e) => return Err(e),
        }
        if le16(root.as_slice(), 2) == 0u16 && le16(root.as_slice(), 6) != 0u16 {
            set16(root.as_mut_slice(), 4, 4u16);
            set16(root.as_mut_slice(), 6, 0u16);
        }
        ind.copy_to_root(root.as_slice());
        Ok(())
    }

    pub(crate) fn remove_tail(
        &mut self,
        ind: &mut Inode,
        node: &mut [u8],
        keep: u32,
        leaf_is_meta: bool,
        max_depth: u16,
    ) -> (res: Result<bool>)
        requires
            old(self).wf(),
            old(ind).valid(),
            max_depth <= EXT4_MAX_EXTENT_DEPTH,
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
            final(ind).ino == old(ind).ino,
            final(ind).raw@.len() == old(ind).raw@.len(),
            final(node)@.len() == old(node)@.len(),
        decreases max_depth,
    {
        let hdr = match ExtentHeader::parse(node) {
            Ok(h) => h,
            Err(e) => return Err(e),
        };
        if hdr.depth > max_depth {
            return Err(Error::Corrupt("extent tree depth mismatch"));
        }
        let mut n = hdr.entries as usize;
        let mut changed = false;
        if hdr.depth == 0 {
            while n > 0
                invariant
                    0 <= n <= (hdr.entries as usize),
                    12 + (hdr.entries as usize) * 12 <= node@.len(),
                    node@.len() == old(node)@.len(),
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
                    ind.valid(),
                    ind.ino == old(ind).ino,
                    ind.raw@.len() == old(ind).raw@.len(),
                decreases n,
            {
                let e = 12 + (n - 1) * 12;
                let start = le32(node, e);
                let raw = le16(node, e + 4) as u32;
                let (len, unwritten) = if raw > 32768u32 { (raw - 32768u32, 32768u32) } else { (raw, 0u32) };
                if (start as u64) + (len as u64) <= (keep as u64) { break; }
                let p = ((le16(node, e + 6) as u64) << 32u64) | (le32(node, e + 8) as u64);
                let stays = if keep > start { keep - start } else { 0u32 };
                let drop_cnt = len - stays;
                match self.free_blocks_run(p.saturating_add(stays as u64), drop_cnt, leaf_is_meta) {
                    Ok(()) => {}
                    Err(er) => return Err(er),
                }
                self.add_blocks512(ind, -(drop_cnt as i64));
                changed = true;
                if stays > 0 {
                    set16(node, e + 4, (stays + unwritten) as u16);
                    break;
                }
                fill_bytes_at(node, e, 12usize, 0u8);
                n -= 1;
                set16(node, 2, n as u16);
            }
            return Ok(changed);
        }
        while n > 0
            invariant
                0 <= n <= (hdr.entries as usize),
                12 + (hdr.entries as usize) * 12 <= node@.len(),
                node@.len() == old(node)@.len(),
                max_depth <= EXT4_MAX_EXTENT_DEPTH,
                hdr.depth > 0 && hdr.depth <= max_depth,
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
                ind.valid(),
                ind.ino == old(ind).ino,
                ind.raw@.len() == old(ind).raw@.len(),
            decreases n,
        {
            let e = 12 + (n - 1) * 12;
            let b = ((le16(node, e + 8) as u64) << 32u64) | (le32(node, e + 4) as u64);
            let mut child = match self.read_block(b) {
                Ok(v) => v,
                Err(er) => return Err(er),
            };
            let child_changed = match self.remove_tail(ind, child.as_mut_slice(), keep, leaf_is_meta, hdr.depth - 1u16) {
                Ok(c) => c,
                Err(er) => return Err(er),
            };
            if le16(child.as_slice(), 2) != 0u16 {
                if child_changed {
                    match self.write_node(ind, b, child.as_mut_slice()) {
                        Ok(()) => {}
                        Err(er) => return Err(er),
                    }
                }
                break;
            }
            match self.free_blocks_run(b, 1u32, true) {
                Ok(()) => {}
                Err(er) => return Err(er),
            }
            self.add_blocks512(ind, -1i64);
            fill_bytes_at(node, e, 12usize, 0u8);
            n -= 1;
            set16(node, 2, n as u16);
            changed = true;
        }
        Ok(changed)
    }

}

} // verus!
