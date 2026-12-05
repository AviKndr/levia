// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Directory traversal, lookup, linear entry insertion/removal, and path resolution.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use crate::dirblock::*;
use crate::htree::{dirhash, dx_promote_root_to_leaf, parse_dx_root_info, DX_HASH_HALF_MD4, EXT2_FLAGS_UNSIGNED_HASH};
use crate::inode::Inode;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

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
        let blocks = match self.dir_blocks(&d) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let mut out: Vec<DirEntry> = Vec::new();
        let mut bi: usize = 0;
        while bi < blocks.len()
            invariant
                0 <= bi <= blocks@.len(),
                self.wf(),
                bs == self.bs,
            decreases blocks@.len() - bi,
        {
            let p = blocks[bi].1;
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
        let blocks = match self.dir_blocks(&d) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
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
            let blk = match self.read_block_ref(p) {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            let mut o: usize = 0;
            let mut early_stop: u8 = 0;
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
        if (d.flags() & IFLAG_INDEX) != 0 {
            return self.htree_lookup(d, name);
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

    fn write_dir_block_csum(&mut self, p: u64, blk: Vec<u8>, defer_csum: bool, seed: u32) -> (res: Result<()>)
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
                        dir.valid(),
                        dir.ino == old(dir).ino,
                        dir.raw@.len() == old(dir).raw@.len(),
                        nbytes@.len() <= 255usize,
                    decreases blocks@.len() - bi,
                {
                    let p = blocks[bi].1;
                    let mut blk = match self.read_block(p) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    if dirblock_try_insert_ex(blk.as_mut_slice(), bs, seed, self.csum, !defer_csum, nbytes, ino, ftype) {
                        return self.write_dir_block_csum(p, blk, defer_csum, seed);
                    }
                    bi += 1usize;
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
