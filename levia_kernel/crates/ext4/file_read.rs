// SPDX-License-Identifier: Apache-2.0 OR MIT
//! File reading with extent readahead, symlink reading, and SEEK_DATA/SEEK_HOLE.

use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use crate::extent::{extent_leaf_lookup, ExtentHeader, ExtentLookup};
#[cfg(verus_keep_ghost)]
use crate::extent::spec_extent_header_valid;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    // ---- reading ------------------------------------------------------------------------

    pub(crate) fn read_inner(&mut self, ino: u32, off: u64, buf: &mut [u8]) -> (res: Result<usize>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(buf)@.len() == old(buf)@.len(),
    {
        // Zero-alloc fast path for single-block cached reads on inline-extent inodes.
        let bs = self.bs;
        if self.active_txn.is_none()
            && self.opts.data_mode != JournalDataMode::Journal
            && buf.len() > 0
            && buf.len() <= bs
        {
            if let Some(ind_ref) = self.inode_cache.get(&ino) {
                if !ind_ref.is_dir() && ind_ref.uses_extents() {
                    let size = ind_ref.size();
                    if off >= size {
                        return Ok(0);
                    }
                    let rem64 = size - off;
                    let n = if rem64 >= (buf.len() as u64) { buf.len() } else { rem64 as usize };
                    if let Some((lblk, in_blk, take)) = block_chunk_bounds(off, 0usize, n, bs) {
                        if take == n {
                            let r0 = ind_ref.root();
                            if let Ok(hdr0) = ExtentHeader::parse(r0) {
                                if hdr0.depth == 0 {
                                    if let ExtentLookup::Mapped(p, _) = extent_leaf_lookup(r0, &hdr0, lblk) {
                                        if self.dirty_data_len() > 0 {
                                            if let Some(dv) = self.dirty_data_get(p) {
                                                copy_bytes_at(buf, 0usize, &dv[in_blk..in_blk + take]);
                                                return Ok(take);
                                            }
                                        }
                                        if let Some((Some(cv), _)) = self.cache.get(&p) {
                                            copy_bytes_at(buf, 0usize, &cv.as_slice()[in_blk..in_blk + take]);
                                            return Ok(take);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        let size = ind.size();
        if off >= size { return Ok(0); }
        let max_batch_raw = 262144usize / bs;
        let max_batch = if max_batch_raw > 1 { max_batch_raw } else { 1 };
        let j_active = match &self.journal {
            Some(j) => j.committed.len() > 0usize || !j.pending.meta_blocks.is_empty(),
            None => false,
        };
        let data_in_journal = self.opts.data_mode == JournalDataMode::Journal
            && (self.active_txn.is_some() || j_active);
        let rem64 = size - off;
        let n = if rem64 >= (buf.len() as u64) { buf.len() } else { rem64 as usize };
        let mut done: usize = 0;
        while done < n
            invariant
                0 <= done <= n,
                n <= buf@.len(),
                buf@.len() == old(buf)@.len(),
                self.wf(),
                bs == self.bs,
                ind.valid(),
                max_batch >= 1,
            decreases n - done,
        {
            let (lblk, in_blk, take) = match block_chunk_bounds(off, done, n, bs) {
                Some(x) => x,
                None => return Err(Error::Corrupt("read offset overflow")),
            };
            let ext_res = match self.map_extent(&ind, lblk) {
                Ok(x) => x,
                Err(e) => return Err(e),
            };
            match ext_res {
                ExtentLookup::Mapped(p, contig) => {
                    if !data_in_journal && in_blk == 0 && (n - done) >= bs && !self.dirty_data_has(p) && !self.cache.contains_key(&p) {
                        let mut max_b: usize = contig as usize;
                        let rem_blks = (n - done) / bs;
                        if rem_blks < max_b { max_b = rem_blks; }
                        if max_batch < max_b { max_b = max_batch; }
                        let tail_blks = if self.blocks_count > p { self.blocks_count - p } else { 0u64 };
                        if tail_blks < (max_b as u64) { max_b = tail_blks as usize; }
                        let mut k: usize = 0;
                        while k < max_b && !self.dirty_data_has(p + k as u64) && !self.cache.contains_key(&(p + k as u64))
                            invariant
                                0 <= k <= max_b,
                                max_b <= rem_blks,
                                rem_blks == ((n - done) as int) / (bs as int),
                                max_b >= 1 ==> (p < self.blocks_count && (max_b as u64) <= self.blocks_count - p),
                                self.wf(),
                                bs == self.bs,
                            decreases max_b - k,
                        {
                            k += 1;
                        }
                        if k >= 2 {
                            proof {
                                assert((k as int) * (bs as int) <= (rem_blks as int) * (bs as int) && (rem_blks as int) * (bs as int) <= n - done)
                                    by (nonlinear_arith)
                                    requires 0 <= k <= rem_blks, rem_blks == ((n - done) as int) / (bs as int), bs > 0;
                                assert((p as int) * (bs as int) <= (self.blocks_count as int) * (self.bs as int))
                                    by (nonlinear_arith)
                                    requires p < self.blocks_count, bs == self.bs, bs > 0;
                            }
                            let bytes = k * bs;
                            proof {
                                assert(bytes > 0) by (nonlinear_arith)
                                    requires k >= 2, bs >= 1024, bytes == k * bs;
                            }
                            let off_b = p * (bs as u64);
                            let r = self.disk.read_at(off_b, &mut buf[done..done + bytes]);
                            match r {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                            done += bytes;
                            continue;
                        }
                    }
                    if !data_in_journal && !self.dirty_data_has(p) && !self.cache.contains_key(&p) {
                        let mut max_ra: usize = contig as usize;
                        if 16usize < max_ra { max_ra = 16usize; }
                        let tail_ra = if self.blocks_count > p { self.blocks_count - p } else { 0u64 };
                        if tail_ra < (max_ra as u64) { max_ra = tail_ra as usize; }
                        let mut k: usize = 1;
                        while k < max_ra && !self.dirty_data_has(p + k as u64) && !self.cache.contains_key(&(p + k as u64))
                            invariant
                                1 <= k <= (if max_ra == 0 { 1usize } else { max_ra }),
                                max_ra <= 16usize,
                                max_ra > 1 ==> (p < self.blocks_count && (max_ra as u64) <= self.blocks_count - p),
                                self.wf(),
                                bs == self.bs,
                            decreases (if max_ra > k { max_ra - k } else { 0 }),
                        {
                            k += 1;
                        }
                        if k > 1 && k <= max_ra {
                            proof {
                                assert((k as int) * (bs as int) <= 16 * 65536)
                                    by (nonlinear_arith)
                                    requires k <= 16, bs <= 65536;
                                assert((p as int) * (bs as int) <= (self.blocks_count as int) * (self.bs as int))
                                    by (nonlinear_arith)
                                    requires p < self.blocks_count, bs == self.bs, bs > 0;
                            }
                            let mut raw = vec![0u8; k * bs];
                            let off_b = p * (bs as u64);
                            match self.disk.read_at(off_b, raw.as_mut_slice()) {
                                Ok(()) => {}
                                Err(e) => return Err(e),
                            }
                            let mut i: usize = 0;
                            while i < k
                                invariant
                                    0 <= i <= k,
                                    k <= 16,
                                    p < self.blocks_count,
                                    (k as u64) <= self.blocks_count - p,
                                    raw@.len() == k * bs,
                                    self.wf(),
                                    bs == self.bs,
                                    1024 <= bs && bs <= 65536,
                                decreases k - i,
                            {
                                proof {
                                    assert(
                                        (i as int) * (bs as int) <= ((i + 1) as int) * (bs as int)
                                        && ((i + 1) as int) * (bs as int) <= (k as int) * (bs as int)
                                        && ((i + 1) as int) * (bs as int) - (i as int) * (bs as int) == (bs as int)
                                    )
                                        by (nonlinear_arith)
                                        requires 0 <= i < k, bs > 0;
                                }
                                let blk_vec = slice_to_vec(&raw.as_slice()[i * bs..(i + 1) * bs]);
                                self.cache_put(p + i as u64, blk_vec);
                                i += 1;
                            }
                        }
                    }
                    let b = match self.read_block_ref(p) {
                        Ok(s) => s,
                        Err(e) => return Err(e),
                    };
                    copy_bytes_at(buf, done, &b[in_blk..in_blk + take]);
                    done += take;
                }
                ExtentLookup::Unwritten(_, rem) => {
                    let span = if in_blk == 0 {
                        let sb = (rem as usize).saturating_mul(bs);
                        let m = if sb > take { sb } else { take };
                        if m < (n - done) { m } else { n - done }
                    } else {
                        take
                    };
                    fill_bytes_at(buf, done, span, 0u8);
                    done += span;
                }
                ExtentLookup::Hole => {
                    let span = if in_blk == 0 && (n - done) > bs {
                        let next_opt = if lblk < u32::MAX {
                            let mut root_cp = vec![0u8; 60usize];
                            copy_bytes(root_cp.as_mut_slice(), ind.root());
                            match self.ext_next_extent_after(root_cp.as_slice(), lblk + 1) {
                                Ok(x) => x,
                                Err(e) => return Err(e),
                            }
                        } else {
                            None
                        };
                        match next_opt {
                            Some(next) => {
                                if next > lblk {
                                    let sb = ((next - lblk) as usize).saturating_mul(bs);
                                    let cand = if sb > take { sb } else { take };
                                    if cand < (n - done) { cand } else { n - done }
                                } else {
                                    take
                                }
                            }
                            None => n - done,
                        }
                    } else {
                        take
                    };
                    fill_bytes_at(buf, done, span, 0u8);
                    done += span;
                }
            }
        }
        Ok(n)
    }

    pub fn read(&mut self, ino: u32, off: u64, buf: &mut [u8]) -> (res: Result<usize>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(buf)@.len() == old(buf)@.len(),
    {
        let r = self.read_inner(ino, off, buf);
        self.check_err(r)
    }

    /// Single-lookup combined read + stat for VFS `read_with_attr`: on cached inline-extent
    /// regular files, avoids cloning the inode or looking up `inode_cache` twice.
    pub fn read_with_stat(&mut self, ino: u32, off: u64, buf: &mut [u8]) -> (res: Result<(usize, Stat)>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(buf)@.len() == old(buf)@.len(),
    {
        let bs = self.bs;
        if self.active_txn.is_none()
            && self.opts.data_mode != JournalDataMode::Journal
            && buf.len() > 0
            && buf.len() <= bs
        {
            if let Some(ind_ref) = self.inode_cache.get(&ino) {
                if ind_ref.is_dir() {
                    return Err(Error::IsDir);
                }
                if ind_ref.uses_extents() {
                    let size = ind_ref.size();
                    if off >= size {
                        let st = self.inode_to_stat(ino, ind_ref);
                        return Ok((0, st));
                    }
                    let rem64 = size - off;
                    let n = if rem64 >= (buf.len() as u64) { buf.len() } else { rem64 as usize };
                    if let Some((lblk, in_blk, take)) = block_chunk_bounds(off, 0usize, n, bs) {
                        if take == n {
                            let r0 = ind_ref.root();
                            if let Ok(hdr0) = ExtentHeader::parse(r0) {
                                if hdr0.depth == 0 {
                                    if let ExtentLookup::Mapped(p, _) = extent_leaf_lookup(r0, &hdr0, lblk) {
                                        if self.dirty_data_len() > 0 {
                                            if let Some(dv) = self.dirty_data_get(p) {
                                                copy_bytes_at(buf, 0usize, &dv[in_blk..in_blk + take]);
                                                let st = self.inode_to_stat(ino, ind_ref);
                                                return Ok((take, st));
                                            }
                                        }
                                        if let Some((Some(cv), _)) = self.cache.get(&p) {
                                            copy_bytes_at(buf, 0usize, &cv.as_slice()[in_blk..in_blk + take]);
                                            let st = self.inode_to_stat(ino, ind_ref);
                                            return Ok((take, st));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let st = match self.stat_inner(ino) {
            Ok(s) => s,
            Err(e) => return self.check_err(Err(e)),
        };
        if (st.mode & 0o170000u16) == 0o040000u16 {
            return Err(Error::IsDir);
        }
        let n = match self.read_inner(ino, off, buf) {
            Ok(n) => n,
            Err(e) => return self.check_err(Err(e)),
        };
        Ok((n, st))
    }

    /// Zero-copy single-page fetch for cached 4 KiB ext4 blocks: returns an `Arc<Vec<u8>>`
    /// directly from `dirty_data` or `cache` so the VFS can `copy_to_user` without a second
    /// 4 KiB buffer copy (and without holding the filesystem mutex during user copy).
    pub fn read_page_arc(&mut self, ino: u32, pg: usize) -> (res: Result<Option<(Option<Arc<Vec<u8>>>, usize, Stat)>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if self.bs != 4096usize
            || self.active_txn.is_some()
            || self.opts.data_mode == JournalDataMode::Journal
            || pg > (u32::MAX as usize)
        {
            return Ok(None);
        }
        if let Some(ind_ref) = self.inode_cache.get(&ino) {
            if ind_ref.is_dir() {
                return Err(Error::IsDir);
            }
            if ind_ref.uses_extents() {
                let size64 = ind_ref.size();
                if size64 <= (usize::MAX as u64) {
                    let size = size64 as usize;
                    let pg_off = (pg as u64).saturating_mul(4096u64);
                    if pg_off >= size64 {
                        let st = self.inode_to_stat(ino, ind_ref);
                        return Ok(Some((None, size, st)));
                    }
                    let r0 = ind_ref.root();
                    if let Ok(hdr0) = ExtentHeader::parse(r0) {
                        if hdr0.depth == 0 {
                            match extent_leaf_lookup(r0, &hdr0, pg as u32) {
                                ExtentLookup::Mapped(p, _) => {
                                    if self.dirty_data_len() > 0 {
                                        if let Some(da) = self.dirty_data_get_arc(p) {
                                            let st = self.inode_to_stat(ino, ind_ref);
                                            return Ok(Some((Some(da), size, st)));
                                        }
                                    }
                                    if let Some((Some(cv), _)) = self.cache.get(&p) {
                                        let ca = Arc::clone(cv);
                                        let st = self.inode_to_stat(ino, ind_ref);
                                        return Ok(Some((Some(ca), size, st)));
                                    }
                                }
                                ExtentLookup::Hole | ExtentLookup::Unwritten(_, _) => {
                                    let st = self.inode_to_stat(ino, ind_ref);
                                    return Ok(Some((None, size, st)));
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(None)
    }

    /// Zero-copy multi-page fetch for cached 4 KiB ext4 blocks: fills `out[..need]`
    /// when all requested pages up to EOF are cache-resident (or holes) on a depth-0 extent file.
    pub fn read_pages_arc_into(
        &mut self,
        ino: u32,
        start_pg: usize,
        out: &mut [Option<Arc<Vec<u8>>>],
    ) -> (res: Result<Option<(usize, usize, Stat)>>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(out)@.len() == old(out)@.len(),
    {
        if self.bs != 4096usize
            || self.active_txn.is_some()
            || self.opts.data_mode == JournalDataMode::Journal
            || out.is_empty()
        {
            return Ok(None);
        }
        let Some(ind_ref) = self.inode_cache.get(&ino) else {
            return Ok(None);
        };
        if ind_ref.is_dir() {
            return Err(Error::IsDir);
        }
        if !ind_ref.uses_extents() {
            return Ok(None);
        }
        let size64 = ind_ref.size();
        if size64 > (usize::MAX as u64) {
            return Ok(None);
        }
        let size = size64 as usize;
        let start_off = match (start_pg as u64).checked_mul(4096u64) {
            Some(v) => v,
            None => return Ok(None),
        };
        if start_off >= size64 {
            let st = self.inode_to_stat(ino, ind_ref);
            return Ok(Some((0, size, st)));
        }
        let rem_bytes = size64 - start_off;
        let eof_pgs64 = (rem_bytes / 4096u64).saturating_add(if (rem_bytes % 4096u64) != 0 { 1u64 } else { 0u64 });
        let need = if (out.len() as u64) < eof_pgs64 { out.len() } else { eof_pgs64 as usize };
        if (start_pg as u64).saturating_add(need as u64) > (u32::MAX as u64) {
            return Ok(None);
        }
        let r0 = ind_ref.root();
        let Ok(hdr0) = ExtentHeader::parse(r0) else {
            return Ok(None);
        };
        if hdr0.depth != 0 {
            return Ok(None);
        }
        let has_dirty = self.dirty_data_len() > 0;
        let mut ext_lblk: u32 = 0;
        let mut ext_rem: u32 = 0;
        let mut ext_pblk: u64 = 0;
        let mut pi: usize = 0;
        while pi < need
            invariant
                0 <= pi <= need <= out@.len(),
                out@.len() == old(out)@.len(),
                self.wf(),
                (start_pg as u64) + (need as u64) <= (u32::MAX as u64),
                ind_ref.valid(),
                ind_ref.raw@.len() == self.inode_size,
                spec_extent_header_valid(r0@, hdr0),
                hdr0.depth == 0,
            decreases need - pi,
        {
            let lblk = ((start_pg as u64) + (pi as u64)) as u32;
            let p_opt = if lblk >= ext_lblk && (lblk - ext_lblk) < ext_rem {
                Some(ext_pblk.saturating_add((lblk - ext_lblk) as u64))
            } else {
                match extent_leaf_lookup(r0, &hdr0, lblk) {
                    ExtentLookup::Mapped(p, rem) => {
                        ext_lblk = lblk;
                        ext_rem = rem;
                        ext_pblk = p;
                        Some(p)
                    }
                    ExtentLookup::Hole | ExtentLookup::Unwritten(_, _) => {
                        ext_rem = 0;
                        None
                    }
                }
            };
            if let Some(p) = p_opt {
                let mut found: Option<Arc<Vec<u8>>> = None;
                if has_dirty {
                    if let Some(da) = self.dirty_data_get_arc(p) {
                        found = Some(da);
                    }
                }
                if found.is_none() {
                    if let Some((Some(cv), _)) = self.cache.get(&p) {
                        found = Some(Arc::clone(cv));
                    }
                }
                match found {
                    Some(a) => out[pi] = Some(a),
                    None => return Ok(None),
                }
            } else {
                out[pi] = None;
            }
            pi += 1;
        }
        let st = self.inode_to_stat(ino, ind_ref);
        Ok(Some((need, size, st)))
    }

    pub(crate) fn read_link_inner(&mut self, ino: u32) -> (res: Result<String>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let ind = match self.read_inode(ino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if (ind.mode() & S_IFMT) != S_IFLNK { return Err(Error::Invalid); }
        let size64 = ind.size();
        if size64 > (16u64 * 1024u64 * 1024u64) {
            return Err(Error::Corrupt("symlink too long"));
        }
        let size = size64 as usize;
        // A "fast" symlink keeps its target in i_block and has no extents.
        if !ind.uses_extents() && size < 60 {
            return Ok(self.decode_str(&ind.root()[..size]));
        }
        let bs = self.bs;
        let mut v = vec![0u8; size];
        let mut done: usize = 0;
        while done < size
            invariant
                0 <= done <= size,
                v@.len() == size,
                size <= 16usize * 1024usize * 1024usize,
                self.wf(),
                bs == self.bs,
                ind.valid(),
            decreases size - done,
        {
            let lblk = (done / bs) as u32;
            let rem = size - done;
            let take = if rem < bs { rem } else { bs };
            let p = match self.map(&ind, lblk) {
                Ok(Some((p, _))) => p,
                Ok(None) => return Err(Error::Corrupt("symlink hole")),
                Err(e) => return Err(e),
            };
            let b = match self.read_block_ref(p) {
                Ok(s) => s,
                Err(e) => return Err(e),
            };
            copy_bytes_at(v.as_mut_slice(), done, &b[..take]);
            done += take;
        }
        Ok(self.decode_str(v.as_slice()))
    }

    pub fn read_link(&mut self, ino: u32) -> (res: Result<String>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.read_link_inner(ino);
        self.check_err(r)
    }


    pub fn seek_data_opt(&mut self, ino: u32, off: u64) -> (res: Result<Option<u64>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.read_inode(ino);
        let ind = match self.check_err(r) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        let size = ind.size();
        if off >= size { return Ok(None); }
        let bs = self.bs as u64;
        let lblk64 = off / bs;
        let q_end = size / bs;
        proof {
            assert(q_end <= u64::MAX / 1024u64) by (nonlinear_arith)
                requires q_end == size / bs, bs >= 1024u64;
        }
        let end_blk64 = q_end + (if (size % bs) != 0u64 { 1u64 } else { 0u64 });
        if lblk64 > (u32::MAX as u64) {
            return Ok(None);
        }
        let mut lblk = lblk64 as u32;
        let end_blk = if end_blk64 > (u32::MAX as u64) { u32::MAX } else { end_blk64 as u32 };
        while lblk < end_blk
            invariant
                self.wf(),
                bs == self.bs as u64,
                bs <= 65536u64,
                ind.valid(),
            decreases (if end_blk > lblk { end_blk - lblk } else { 0 }),
        {
            match self.map(&ind, lblk) {
                Ok(Some(_)) => {
                    proof {
                        assert((lblk as int) * (bs as int) <= (u64::MAX as int)) by (nonlinear_arith)
                            requires bs <= 65536u64, lblk <= u32::MAX;
                    }
                    let b_off = (lblk as u64) * bs;
                    return Ok(Some(if b_off > off { b_off } else { off }));
                }
                Ok(None) => {}
                Err(e) => return Err(e),
            }
            lblk += 1u32;
        }
        Ok(None)
    }

    pub fn seek_hole_opt(&mut self, ino: u32, off: u64) -> (res: Result<Option<u64>>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let r = self.read_inode(ino);
        let ind = match self.check_err(r) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        if ind.is_dir() { return Err(Error::IsDir); }
        let size = ind.size();
        if off >= size { return Ok(None); }
        let bs = self.bs as u64;
        let lblk64 = off / bs;
        let q_end = size / bs;
        proof {
            assert(q_end <= u64::MAX / 1024u64) by (nonlinear_arith)
                requires q_end == size / bs, bs >= 1024u64;
        }
        let end_blk64 = q_end + (if (size % bs) != 0u64 { 1u64 } else { 0u64 });
        if lblk64 > (u32::MAX as u64) {
            return Ok(Some(size));
        }
        let mut lblk = lblk64 as u32;
        let end_blk = if end_blk64 > (u32::MAX as u64) { u32::MAX } else { end_blk64 as u32 };
        while lblk < end_blk
            invariant
                self.wf(),
                bs == self.bs as u64,
                bs <= 65536u64,
                ind.valid(),
            decreases (if end_blk > lblk { end_blk - lblk } else { 0 }),
        {
            match self.map(&ind, lblk) {
                Ok(Some((_, contig))) => {
                    let step = if contig > 1u32 { contig } else { 1u32 };
                    lblk = lblk.saturating_add(step);
                }
                Ok(None) => {
                    proof {
                        assert((lblk as int) * (bs as int) <= (u64::MAX as int)) by (nonlinear_arith)
                            requires bs <= 65536u64, lblk <= u32::MAX;
                    }
                    let b_off = (lblk as u64) * bs;
                    return Ok(Some(if b_off > off { b_off } else { off }));
                }
                Err(e) => return Err(e),
            }
        }
        Ok(Some(size))
    }
}

} // verus!
