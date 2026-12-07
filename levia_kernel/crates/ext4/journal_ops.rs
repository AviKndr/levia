// SPDX-License-Identifier: Apache-2.0
//! Live JBD2 journal initialization, checkpointing, transaction block writing, and metadata staging.

use alloc::collections::VecDeque;
use alloc::sync::Arc;
use alloc::vec;
use alloc::vec::Vec;
use crate::dirblock::dirblock_csum_write;
use crate::jbd2;
use crate::raw::*;
use crate::superblock::{gd_u64, inode_group_and_index, inode_table_offset, sb_block_num, sb_update_csum};
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

fn slices_equal(a: &[u8], b: &[u8]) -> (eq: bool) {
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

impl<D: Disk> Ext4<D> {
    pub(crate) fn init_journal_writer(&mut self) -> (res: Result<()>)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        let jino = le32(&self.sb, jbd2::SB_JOURNAL_INUM);
        let ind = match self.read_inode(jino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let nblocks = match jbd2::journal_nblocks(ind.size(), self.bs) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
        let mut map = Vec::with_capacity(nblocks as usize);
        let mut l: u32 = 0;
        while l < nblocks
            invariant
                0 <= l <= nblocks,
                map@.len() == l,
                self.wf(),
                ind.valid(),
            decreases nblocks - l,
        {
            match self.map(&ind, l) {
                Ok(Some((p, _))) => map.push(p),
                Ok(None) => return Err(Error::Corrupt("journal inode has a hole")),
                Err(e) => return Err(e),
            }
            l += 1;
        }
        if map.is_empty() {
            return Err(Error::Corrupt("empty journal map"));
        }
        let map0_off = match map[0].checked_mul(self.bs as u64) {
            Some(x) => x,
            None => return Err(Error::Corrupt("journal superblock offset overflow")),
        };
        let mut jsb = vec![0u8; self.bs];
        match self.disk.read_at(map0_off, &mut jsb) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let parsed = match jbd2::parse_journal_superblock(&jsb, self.bs, nblocks) {
            Ok(p) => p,
            Err(e) => return Err(e),
        };
        if parsed.maxlen == 0 || parsed.first >= parsed.maxlen || (parsed.maxlen as usize) > map.len() {
            return Err(Error::Corrupt("invalid journal ring geometry"));
        }
        let mut incompat = (parsed.incompat & jbd2::FEAT_CSUM_V2) | jbd2::FEAT_REVOKE;
        if (le32(&self.sb, SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0
            || (parsed.incompat & jbd2::FEAT_64BIT) != 0
        {
            incompat |= jbd2::FEAT_64BIT;
        }
        if self.opts.journal_checksum || self.csum || self.opts.journal_async_commit {
            incompat = (incompat & !jbd2::FEAT_CSUM_V2) | jbd2::FEAT_CSUM_V3;
        } else {
            incompat &= !(jbd2::FEAT_CSUM_V2 | jbd2::FEAT_CSUM_V3 | jbd2::FEAT_ASYNC_COMMIT);
        }
        if self.opts.journal_async_commit && jbd2::jbd2_has_csum(incompat) {
            incompat |= jbd2::FEAT_ASYNC_COMMIT;
        }
        let seq = parsed.seq0;
        if incompat != parsed.incompat || parsed.start != 0 {
            jbd2::encode_journal_sb(&mut jsb, seq, 0, parsed.first, incompat, parsed.blocktype);
            match self.disk.write_at(map0_off, &jsb) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            if self.opts.barrier {
                match self.disk.flush() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        }
        self.journal = Some(jbd2::JournalWriter {
            first: parsed.first,
            maxlen: parsed.maxlen,
            incompat,
            blocktype: parsed.blocktype,
            uuid: parsed.uuid,
            seed: parsed.seed,
            map,
            jsb,
            head: parsed.first,
            tail: parsed.first,
            tail_seq: seq,
            next_seq: seq,
            used_blks: 0,
            barrier: self.opts.barrier,
            committed: VecDeque::new(),
            pending: jbd2::PendingTxn::empty(),
        });
        Ok(())
    }

    pub(crate) fn journal_write_txn_blocks(
        &mut self,
        jw: &mut jbd2::JournalWriter,
        mut meta: Vec<(u64, Vec<u8>)>,
        revokes: &[u64],
        ordered_data_dirty: bool,
        seq: u32,
        start_jblk: u32,
        was_empty: bool,
        free_avail: u32,
    ) -> (res: Result<(jbd2::VMap<u64, Vec<u8>>, u32, u32)>)
        requires
            old(self).wf(),
            Self::spec_journal_wf(old(jw)),
            start_jblk < old(jw).maxlen,
            forall|i: int| 0 <= i < meta@.len() ==> (#[trigger] meta@[i]).1@.len() == old(self).bs,
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal == old(self).journal,
            Self::spec_journal_wf(final(jw)),
            final(jw).first == old(jw).first,
            final(jw).maxlen == old(jw).maxlen,
            final(jw).used_blks == old(jw).used_blks,
            final(jw).committed == old(jw).committed,
            final(jw).pending == old(jw).pending,
            res matches Ok((hb, pos_out, written_out)) ==> (
                hb.wf()
                && pos_out < final(jw).maxlen
                && written_out <= free_avail
                && Self::spec_map_bs_ok(hb@, final(self).bs)
            ),
    {
        let bs = self.bs;
        let bs64 = bs as u64;
        let mut pos = start_jblk;
        let mut written_jblks = 0u32;
        let q_blks: usize = (256usize * 1024usize) / bs;
        proof {
            assert(q_blks as int == ((256 * 1024) as int) / (bs as int));
            assert(4 <= (q_blks as int) && (q_blks as int) * (bs as int) <= 256 * 1024) by (nonlinear_arith)
                requires
                    1024 <= bs && bs <= 65536,
                    q_blks as int == ((256 * 1024) as int) / (bs as int);
        }
        let max_jrun_blks = q_blks;
        proof {
            assert(bs <= max_jrun_blks * bs && max_jrun_blks * bs <= 256 * 1024) by (nonlinear_arith)
                requires
                    1024 <= bs && bs <= 65536,
                    max_jrun_blks == q_blks,
                    4 <= (q_blks as int),
                    (q_blks as int) * (bs as int) <= 256 * 1024;
        }
        let max_jrun = max_jrun_blks * bs;

        if was_empty {
            jbd2::encode_journal_sb(&mut jw.jsb, seq, start_jblk, jw.head, jw.incompat, jw.blocktype);
            let sb_off = match jw.map[0].checked_mul(bs64) {
                Some(o) => o,
                None => return Err(Error::Corrupt("journal sb offset overflow")),
            };
            match self.disk.write_at(sb_off, &jw.jsb) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        let mut jrun_start = 0u64;
        let mut jrun_buf: Vec<u8> = Vec::new();
        let mut r_idx = 0usize;
        while r_idx < revokes.len()
            invariant
                0 <= r_idx <= revokes@.len(),
                bs == self.bs,
                bs64 == bs as u64,
                1024 <= bs && bs <= 65536,
                bs <= max_jrun && max_jrun <= 256 * 1024,
                jrun_buf@.len() <= max_jrun,
                pos < jw.maxlen,
                written_jblks <= free_avail,
                self.wf(),
                Self::spec_journal_wf(jw),
            decreases revokes@.len() - r_idx,
        {
            let mut rblk = vec![0u8; bs];
            let n = jbd2::encode_revoke_block(&mut rblk, bs, jw.incompat, jw.seed, seq, revokes, r_idx);
            if (pos as usize) >= jw.map.len() {
                return Err(Error::Corrupt("jblk oob"));
            }
            let phys = jw.map[pos as usize];
            let cont = !jrun_buf.is_empty()
                && match jrun_start.checked_add((jrun_buf.len() / bs) as u64) {
                    Some(exp) => phys == exp,
                    None => false,
                }
                && jrun_buf.len() + bs <= max_jrun;
            if cont {
                jrun_buf.extend_from_slice(&rblk);
            } else {
                if !jrun_buf.is_empty() {
                    let wr_off = match jrun_start.checked_mul(bs64) {
                        Some(o) => o,
                        None => return Err(Error::Corrupt("jrun offset overflow")),
                    };
                    match self.disk.write_at(wr_off, &jrun_buf) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                    jrun_buf.clear();
                }
                jrun_start = phys;
                jrun_buf.extend_from_slice(&rblk);
            }
            pos = jbd2::wrap_jblock(pos, jw.first, jw.maxlen);
            if written_jblks >= free_avail {
                return Err(Error::NoSpace);
            }
            written_jblks += 1;
            r_idx += n;
        }
        let mut tags: Vec<jbd2::Tag> = Vec::with_capacity(meta.len());
        let mut escaped: Vec<Vec<u8>> = Vec::with_capacity(meta.len());
        let mut home_blocks: jbd2::VMap<u64, Vec<u8>> = jbd2::VMap::new();
        let mut mi: usize = 0;
        while mi < meta.len()
            invariant
                0 <= mi <= meta@.len(),
                tags@.len() == mi,
                escaped@.len() == mi,
                home_blocks.wf(),
                forall|k: int| mi <= k < meta@.len() ==> (#[trigger] meta@[k]).1@.len() == bs,
                forall|k: int| 0 <= k < escaped@.len() ==> (#[trigger] escaped@[k])@.len() == bs,
                Self::spec_map_bs_ok(home_blocks@, bs),
            decreases meta@.len() - mi,
        {
            let b = meta[mi].0;
            let mut orig: Vec<u8> = Vec::new();
            core::mem::swap(&mut orig, &mut meta[mi].1);
            let (esc, is_esc) = jbd2::escape_for_journal(&orig);
            let flags = if is_esc { jbd2::TAG_ESCAPE } else { 0u32 };
            let csum = jbd2::compute_data_tag_csum(jw.incompat, jw.seed, seq, &esc);
            tags.push(jbd2::Tag { block: b, flags, csum });
            escaped.push(esc);
            home_blocks.insert(b, orig);
            mi += 1;
        }
        let mut m_idx = 0usize;
        while m_idx < tags.len()
            invariant
                0 <= m_idx <= tags@.len(),
                tags@.len() <= usize::MAX,
                escaped@.len() == tags@.len(),
                forall|k: int| 0 <= k < escaped@.len() ==> (#[trigger] escaped@[k])@.len() == bs,
                bs == self.bs,
                bs64 == bs as u64,
                1024 <= bs && bs <= 65536,
                bs <= max_jrun && max_jrun <= 256 * 1024,
                jrun_buf@.len() <= max_jrun,
                pos < jw.maxlen,
                written_jblks <= free_avail,
                self.wf(),
                Self::spec_journal_wf(jw),
            decreases tags@.len() - m_idx,
        {
            let mut dblk = vec![0u8; bs];
            let n = jbd2::encode_descriptor_block(&mut dblk, bs, jw.incompat, jw.seed, seq, &jw.uuid, &tags, m_idx);
            if (pos as usize) >= jw.map.len() {
                return Err(Error::Corrupt("jblk oob"));
            }
            let phys = jw.map[pos as usize];
            let cont = !jrun_buf.is_empty()
                && match jrun_start.checked_add((jrun_buf.len() / bs) as u64) {
                    Some(exp) => phys == exp,
                    None => false,
                }
                && jrun_buf.len() + bs <= max_jrun;
            if cont {
                jrun_buf.extend_from_slice(&dblk);
            } else {
                if !jrun_buf.is_empty() {
                    let wr_off = match jrun_start.checked_mul(bs64) {
                        Some(o) => o,
                        None => return Err(Error::Corrupt("jrun offset overflow")),
                    };
                    match self.disk.write_at(wr_off, &jrun_buf) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                    jrun_buf.clear();
                }
                jrun_start = phys;
                jrun_buf.extend_from_slice(&dblk);
            }
            pos = jbd2::wrap_jblock(pos, jw.first, jw.maxlen);
            if written_jblks >= free_avail {
                return Err(Error::NoSpace);
            }
            written_jblks += 1;
            let mut k: usize = 0;
            while k < n
                invariant
                    0 <= k <= n,
                    m_idx + n <= tags@.len(),
                    tags@.len() <= usize::MAX,
                    escaped@.len() == tags@.len(),
                    forall|eidx: int| 0 <= eidx < escaped@.len() ==> (#[trigger] escaped@[eidx])@.len() == bs,
                    bs == self.bs,
                    bs64 == bs as u64,
                    1024 <= bs && bs <= 65536,
                    bs <= max_jrun && max_jrun <= 256 * 1024,
                    jrun_buf@.len() <= max_jrun,
                    pos < jw.maxlen,
                    written_jblks <= free_avail,
                    self.wf(),
                    Self::spec_journal_wf(jw),
                decreases n - k,
            {
                if (pos as usize) >= jw.map.len() {
                    return Err(Error::Corrupt("jblk oob"));
                }
                let phys_d = jw.map[pos as usize];
                let slice = escaped[m_idx + k].as_slice();
                let cont_d = !jrun_buf.is_empty()
                    && match jrun_start.checked_add((jrun_buf.len() / bs) as u64) {
                        Some(exp) => phys_d == exp,
                        None => false,
                    }
                    && jrun_buf.len() + bs <= max_jrun;
                if cont_d {
                    jrun_buf.extend_from_slice(slice);
                } else {
                    if !jrun_buf.is_empty() {
                        let wr_off = match jrun_start.checked_mul(bs64) {
                            Some(o) => o,
                            None => return Err(Error::Corrupt("jrun offset overflow")),
                        };
                        match self.disk.write_at(wr_off, &jrun_buf) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                        jrun_buf.clear();
                    }
                    jrun_start = phys_d;
                    jrun_buf.extend_from_slice(slice);
                }
                pos = jbd2::wrap_jblock(pos, jw.first, jw.maxlen);
                if written_jblks >= free_avail {
                    return Err(Error::NoSpace);
                }
                written_jblks += 1;
                k += 1;
            }
            m_idx += n;
        }
    let (sec, nsec) = self.now_ns();
        let mut cblk = vec![0u8; bs];
        jbd2::encode_commit_block(&mut cblk, bs, jw.incompat, jw.seed, seq, sec as u64, nsec);
        if (pos as usize) >= jw.map.len() {
            return Err(Error::Corrupt("jblk oob"));
        }
        let phys_c = jw.map[pos as usize];
        let c_off = match phys_c.checked_mul(bs64) {
            Some(o) => o,
            None => return Err(Error::Corrupt("commit offset overflow")),
        };
        let async_commit_fast = (jw.incompat & jbd2::FEAT_ASYNC_COMMIT) != 0
            && (!was_empty || (jw.incompat & jbd2::FEAT_CSUM_V3) != 0);
        if async_commit_fast {
            let _ = ordered_data_dirty;
            let cont_c = !jrun_buf.is_empty()
                && match jrun_start.checked_add((jrun_buf.len() / bs) as u64) {
                    Some(exp) => phys_c == exp,
                    None => false,
                }
                && jrun_buf.len() + bs <= max_jrun;
            if cont_c {
                jrun_buf.extend_from_slice(&cblk);
                let wr_off = match jrun_start.checked_mul(bs64) {
                    Some(o) => o,
                    None => return Err(Error::Corrupt("jrun offset overflow")),
                };
                match self.disk.write_at(wr_off, &jrun_buf) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                jrun_buf.clear();
            } else {
                if !jrun_buf.is_empty() {
                    let wr_off = match jrun_start.checked_mul(bs64) {
                        Some(o) => o,
                        None => return Err(Error::Corrupt("jrun offset overflow")),
                    };
                    match self.disk.write_at(wr_off, &jrun_buf) {
                        Ok(()) => {}
                        Err(e) => return Err(e),
                    }
                    jrun_buf.clear();
                }
                match self.disk.write_at(c_off, &cblk) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
        } else {
            if !jrun_buf.is_empty() {
                let wr_off = match jrun_start.checked_mul(bs64) {
                    Some(o) => o,
                    None => return Err(Error::Corrupt("jrun offset overflow")),
                };
                match self.disk.write_at(wr_off, &jrun_buf) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                jrun_buf.clear();
            }
            if jw.barrier && ((jw.incompat & jbd2::FEAT_ASYNC_COMMIT) == 0 || ordered_data_dirty || was_empty) {
                match self.disk.flush() {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
            }
            match self.disk.write_at(c_off, &cblk) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        pos = jbd2::wrap_jblock(pos, jw.first, jw.maxlen);
        if written_jblks >= free_avail {
            return Err(Error::NoSpace);
        }
        written_jblks += 1;
        if jw.barrier {
            match self.disk.flush() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
        }
        Ok((home_blocks, pos, written_jblks))
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(80)]
    pub(crate) fn flush_dirty_inodes_to_txn(&mut self, txn: &mut jbd2::PendingTxn) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(txn).meta_blocks.wf(),
            Self::spec_arc_map_bs_ok(old(txn).meta_blocks@, old(self).bs),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal == old(self).journal,
            final(txn).meta_blocks.wf(),
            Self::spec_arc_map_bs_ok(final(txn).meta_blocks@, final(self).bs),
            final(txn).revokes == old(txn).revokes,
            final(txn).alloced_blocks == old(txn).alloced_blocks,
            final(txn).freed_blocks == old(txn).freed_blocks,
            final(txn).discard_ranges == old(txn).discard_ranges,
            final(txn).ordered_data_dirty == old(txn).ordered_data_dirty,
            final(txn).started_sec == old(txn).started_sec,
    {
        if self.dirty_inodes.is_empty() {
            return Ok(());
        }
        let bs = self.bs;
        let inos = self.dirty_inodes.elems();
        self.dirty_inodes = jbd2::VSet::new();
        self.last_dirty_ino = 0;
        if inos.len() >= 2usize {
            let mut miss_blks: Vec<u64> = Vec::new();
            let mut pi: usize = 0;
            while pi < inos.len()
                invariant
                    0 <= pi <= inos@.len(),
                    bs == self.bs,
                    1024 <= bs && bs <= 65536,
                    txn.meta_blocks.wf(),
                    Self::spec_arc_map_bs_ok(txn.meta_blocks@, bs),
                    txn.revokes == old(txn).revokes,
                    txn.alloced_blocks == old(txn).alloced_blocks,
                    txn.freed_blocks == old(txn).freed_blocks,
                    txn.discard_ranges == old(txn).discard_ranges,
                    txn.ordered_data_dirty == old(txn).ordered_data_dirty,
                    txn.started_sec == old(txn).started_sec,
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal == old(self).journal,
                decreases inos@.len() - pi,
            {
                let ino_p = inos[pi];
                if self.inode_cache.contains_key(&ino_p) {
                    if let Ok((g, idx)) = inode_group_and_index(ino_p, self.inodes_count, self.ipg, self.groups) {
                        let (blk_off, _) = inode_table_offset(idx, self.ipg, self.inode_size, bs);
                        let b_base = gd_u64(&self.gdt, g, self.groups, self.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
                        if let Some(b) = b_base.checked_add(blk_off) {
                            let same_prev = if miss_blks.len() > 0usize {
                                miss_blks[miss_blks.len() - 1usize] == b
                            } else {
                                false
                            };
                            if b < self.blocks_count && !same_prev {
                                let in_active = match &self.active_txn {
                                    Some(at) => at.meta_blocks.contains_key(&b),
                                    None => false,
                                };
                                if !in_active
                                    && !txn.meta_blocks.contains_key(&b)
                                    && !self.cache.contains_key(&b)
                                    && !self.dirty_data_has(b)
                                {
                                    let mut in_journal = false;
                                    if let Some(ref jw) = self.journal {
                                        if jw.pending.meta_blocks.contains_key(&b) {
                                            in_journal = true;
                                        } else {
                                            let mut ci: usize = jw.committed.len();
                                            while ci > 0usize
                                                invariant
                                                    0 <= ci <= jw.committed@.len(),
                                                    Self::spec_journal_wf(jw),
                                                decreases ci,
                                            {
                                                ci -= 1usize;
                                                if jw.committed[ci].home_blocks.contains_key(&b) {
                                                    in_journal = true;
                                                    break;
                                                }
                                            }
                                        }
                                    }
                                    if !in_journal {
                                        miss_blks.push(b);
                                    }
                                }
                            }
                        }
                    }
                }
                pi += 1usize;
            }
            if miss_blks.len() >= 2usize {
                let max_run: usize = (256usize * 1024usize) / bs;
                proof {
                    assert(max_run as int == ((256 * 1024) as int) / (bs as int));
                    assert(1usize <= max_run && max_run <= 256usize && (max_run as int) * (bs as int) <= 256 * 1024)
                        by (nonlinear_arith)
                        requires
                            1024usize <= bs && bs <= 65536usize,
                            (max_run as int) == ((256 * 1024) as int) / (bs as int);
                }
                let mut pos: usize = 0;
                while pos < miss_blks.len()
                    invariant
                        0 <= pos <= miss_blks@.len(),
                        bs == self.bs,
                        1024usize <= bs && bs <= 65536usize,
                        1usize <= max_run && max_run <= 256usize,
                        (max_run as int) * (bs as int) <= 256 * 1024,
                        self.wf(),
                        self.spec_same_geom(old(self)),
                        self.journal == old(self).journal,
                    decreases miss_blks@.len() - pos,
                {
                    let b0 = miss_blks[pos];
                    let mut run: usize = 1usize;
                    while pos + run < miss_blks.len() && run < max_run
                        invariant
                            1usize <= run <= max_run,
                            pos + run <= miss_blks@.len(),
                        decreases max_run - run,
                    {
                        let next_ok = match b0.checked_add(run as u64) {
                            Some(exp) => exp < self.blocks_count && miss_blks[pos + run] == exp,
                            None => false,
                        };
                        if next_ok {
                            run += 1usize;
                        } else {
                            break;
                        }
                    }
                    if run >= 2usize {
                        if let Some(off_b) = b0.checked_mul(bs as u64) {
                            proof {
                                assert(0 < (run as int) * (bs as int) && (run as int) * (bs as int) <= 256 * 1024)
                                    by (nonlinear_arith)
                                    requires
                                        2usize <= run && run <= max_run,
                                        1024usize <= bs && bs <= 65536usize,
                                        (max_run as int) * (bs as int) <= 256 * 1024;
                            }
                            let mut raw = vec![0u8; run * bs];
                            if self.disk.read_at(off_b, raw.as_mut_slice()).is_ok() {
                                let mut k: usize = 0usize;
                                while k < run
                                    invariant
                                        0usize <= k <= run <= max_run <= 256usize,
                                        bs == self.bs,
                                        1024usize <= bs && bs <= 65536usize,
                                        raw@.len() == run * bs,
                                        self.wf(),
                                        self.spec_same_geom(old(self)),
                                        self.journal == old(self).journal,
                                    decreases run - k,
                                {
                                    proof {
                                        assert((k as int) * (bs as int) <= ((k + 1) as int) * (bs as int)
                                            && ((k + 1) as int) * (bs as int) <= (run as int) * (bs as int)
                                            && ((k + 1) as int) * (bs as int) - (k as int) * (bs as int) == (bs as int))
                                            by (nonlinear_arith)
                                            requires 0usize <= k && k < run, bs >= 1024usize;
                                    }
                                    let blk_v = slice_to_vec(&raw[k * bs..(k + 1usize) * bs]);
                                    self.cache_put(b0.wrapping_add(k as u64), blk_v);
                                    k += 1usize;
                                }
                            }
                        }
                    }
                    pos += run;
                }
            }
        }
        let mut ii: usize = 0;
        while ii < inos.len()
            invariant
                0 <= ii <= inos@.len(),
                bs == self.bs,
                1024 <= bs && bs <= 65536,
                txn.meta_blocks.wf(),
                Self::spec_arc_map_bs_ok(txn.meta_blocks@, bs),
                txn.revokes == old(txn).revokes,
                txn.alloced_blocks == old(txn).alloced_blocks,
                txn.freed_blocks == old(txn).freed_blocks,
                txn.discard_ranges == old(txn).discard_ranges,
                txn.ordered_data_dirty == old(txn).ordered_data_dirty,
                txn.started_sec == old(txn).started_sec,
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal == old(self).journal,
            decreases inos@.len() - ii,
        {
            let ino = inos[ii];
            let cached_opt = match self.inode_cache.get(&ino) {
                Some(c) => Some(c.clone_inode()),
                None => None,
            };
            if let Some(mut ind) = cached_opt {
                if self.csum {
                    let c = ind.compute_csum(self.csum_seed, self.inode_size);
                    set16(&mut ind.raw, I_CHECKSUM_LO, c as u16);
                    if ind.has_csum_hi(self.inode_size) {
                        set16(&mut ind.raw, I_CHECKSUM_HI, (c >> 16) as u16);
                    }
                }
                if let Ok((g, idx)) = inode_group_and_index(ind.ino, self.inodes_count, self.ipg, self.groups) {
                    let (blk_off, o) = inode_table_offset(idx, self.ipg, self.inode_size, self.bs);
                    let b_base = gd_u64(&self.gdt, g, self.groups, self.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
                    if let Some(b) = b_base.checked_add(blk_off) {
                        let existing_blk = match txn.meta_blocks.get(&b) {
                            Some(arc) => Some(slice_to_vec(arc.as_slice())),
                            None => None,
                        };
                        let mut blk = match existing_blk {
                            Some(v) => v,
                            None => match self.read_block(b) {
                                Ok(v) => v,
                                Err(e) => {
                                    self.mark_dirty_inode(ino);
                                    return Err(e);
                                }
                            },
                        };
                        copy_bytes_at(blk.as_mut_slice(), o, ind.raw.as_slice());
                        let new_arc = Arc::new(blk);
                        txn.meta_blocks.insert(b, Arc::clone(&new_arc));
                        self.cache_put_arc(b, new_arc);
                        self.inode_cache.insert(ino, ind);
                        #[cfg(not(verus_keep_ghost))]
                        {
                            if self.read_fast_ino == ino {
                                self.read_fast_ino = 0u32;
                            }
                        }
                    }
                }
            }
            ii += 1;
        }
        Ok(())
    }

    #[verifier::spinoff_prover]
    #[verifier::rlimit(40)]
    pub(crate) fn journal_commit_stage_meta(&mut self, txn: &mut jbd2::PendingTxn) -> (res: Result<()>)
        requires
            old(self).wf(),
            old(txn).meta_blocks.wf(),
            Self::spec_arc_map_bs_ok(old(txn).meta_blocks@, old(self).bs),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal == old(self).journal,
            final(txn).meta_blocks.wf(),
            Self::spec_arc_map_bs_ok(final(txn).meta_blocks@, final(self).bs),
            final(txn).revokes == old(txn).revokes,
            final(txn).alloced_blocks == old(txn).alloced_blocks,
            final(txn).freed_blocks == old(txn).freed_blocks,
            final(txn).discard_ranges == old(txn).discard_ranges,
            final(txn).ordered_data_dirty == old(txn).ordered_data_dirty,
            final(txn).started_sec == old(txn).started_sec,
    {
        let bs = self.bs;
        match self.flush_dirty_inodes_to_txn(txn) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        if !self.dirty_dir_csum.is_empty() {
            let dir_entries = self.dirty_dir_csum.take_entries();
            let mut di: usize = 0;
            while di < dir_entries.len()
                invariant
                    0 <= di <= dir_entries@.len(),
                    bs == self.bs,
                    1024 <= bs && bs <= 65536,
                    txn.meta_blocks.wf(),
                    Self::spec_arc_map_bs_ok(txn.meta_blocks@, bs),
                    txn.revokes == old(txn).revokes,
                    txn.alloced_blocks == old(txn).alloced_blocks,
                    txn.freed_blocks == old(txn).freed_blocks,
                    txn.discard_ranges == old(txn).discard_ranges,
                    txn.ordered_data_dirty == old(txn).ordered_data_dirty,
                    txn.started_sec == old(txn).started_sec,
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal == old(self).journal,
                decreases dir_entries@.len() - di,
            {
                let (b, seed) = dir_entries[di];
                if self.csum {
                    if let Some(arc) = txn.meta_blocks.get(&b) {
                        let sl = arc.as_slice();
                        let t = bs - 12usize;
                        if le32(sl, t) == 0u32 && le16(sl, t + 4) == 12u16 && sl[t + 6] == 0u8 && sl[t + 7] == 0xdeu8 {
                            let mut blk = slice_to_vec(sl);
                            dirblock_csum_write(seed, bs, true, blk.as_mut_slice());
                            let new_arc = Arc::new(blk);
                            txn.meta_blocks.insert(b, Arc::clone(&new_arc));
                            self.cache_put_arc(b, new_arc);
                        }
                    }
                }
                di += 1;
            }
        }
        if self.gd_dirty {
            match self.sync_dirty_gd_csums() {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            proof {
                assert((self.gdt_block as int) <= (u64::MAX as int) / 1024) by (nonlinear_arith)
                    requires
                        self.gdt_block == self.first_data_block + 1,
                        self.first_data_block < self.blocks_count,
                        (self.blocks_count as int) * (self.bs as int) <= u64::MAX as int,
                        self.bs >= 1024;
            }
            let glen = self.gdt.len();
            proof {
                assert(glen >= 32) by (nonlinear_arith)
                    requires
                        glen == self.groups * self.desc_size,
                        self.groups > 0,
                        self.desc_size >= 32;
            }
            let n_blks = (glen + bs - 1) / bs;
            proof {
                assert((n_blks as int) <= (glen as int) / 1024 + 1) by (nonlinear_arith)
                    requires
                        glen >= 32,
                        1024 <= bs && bs <= 65536,
                        n_blks as int == ((glen as int) + (bs as int) - 1) / (bs as int);
            }
            let mut bi: usize = 0;
            let mut any_gdt_blk = false;
            while bi < n_blks
                invariant
                    0 <= bi <= n_blks,
                    bs == self.bs,
                    glen == self.gdt@.len(),
                    glen >= 32,
                    n_blks as int == ((glen as int) + (bs as int) - 1) / (bs as int),
                    (n_blks as int) <= (glen as int) / 1024 + 1,
                    (self.gdt_block as int) <= (u64::MAX as int) / 1024,
                    1024 <= bs && bs <= 65536,
                    txn.meta_blocks.wf(),
                    Self::spec_arc_map_bs_ok(txn.meta_blocks@, bs),
                    txn.revokes == old(txn).revokes,
                    txn.alloced_blocks == old(txn).alloced_blocks,
                    txn.freed_blocks == old(txn).freed_blocks,
                    txn.discard_ranges == old(txn).discard_ranges,
                    txn.ordered_data_dirty == old(txn).ordered_data_dirty,
                    txn.started_sec == old(txn).started_sec,
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal == old(self).journal,
                decreases n_blks - bi,
            {
                proof {
                    assert((bi as int) * (bs as int) < (glen as int)) by (nonlinear_arith)
                        requires 0 <= bi < n_blks, n_blks as int == ((glen as int) + (bs as int) - 1) / (bs as int), bs >= 1024, glen >= 32;
                    assert((self.gdt_block as int) + (bi as int) <= u64::MAX as int) by (nonlinear_arith)
                        requires
                            (self.gdt_block as int) <= (u64::MAX as int) / 1024,
                            0 <= bi < n_blks,
                            (n_blks as int) <= (glen as int) / 1024 + 1,
                            glen <= usize::MAX;
                }
                let start = bi * bs;
                let rem = glen - start;
                let take = if rem < bs { rem } else { bs };
                if self.gdt_committed.len() == glen
                    && start + take <= self.gdt_committed.len()
                    && slices_equal(&self.gdt[start..start + take], &self.gdt_committed[start..start + take])
                {
                    bi += 1;
                    continue;
                }
                any_gdt_blk = true;
                let bno = self.gdt_block + bi as u64;
                let mut blk = match self.read_block(bno) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                copy_bytes_at(blk.as_mut_slice(), 0usize, &self.gdt[start..start + take]);
                txn.meta_blocks.insert(bno, Arc::new(blk));
                bi += 1;
            }
            if any_gdt_blk || self.gdt_committed.len() != glen {
                self.gdt_committed = slice_to_vec(self.gdt.as_slice());
            }
            self.gd_dirty = false;
        }
        if self.sb_dirty {
            let cur_fb = crate::superblock::sb_free_blocks(self.sb.as_slice());
            let cur_fi = crate::superblock::sb_free_inodes(self.sb.as_slice());
            if !self.sb_other_dirty
                && cur_fb == self.sb_committed_free_blocks
                && cur_fi == self.sb_committed_free_inodes
            {
                self.sb_dirty = false;
            } else {
                let (now_sec, _) = self.now_ns();
                set32(&mut self.sb, SB_WTIME, now_sec as u32);
                sb_update_csum(&mut self.sb, self.csum);
                let sb_bno = sb_block_num(bs);
                let blk = if bs == 1024 {
                    slice_to_vec(self.sb.as_slice())
                } else {
                    let mut b = match self.read_block(sb_bno) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    copy_bytes_at(b.as_mut_slice(), 1024usize, self.sb.as_slice());
                    b
                };
                txn.meta_blocks.insert(sb_bno, Arc::new(blk));
                self.sb_committed_free_blocks = cur_fb;
                self.sb_committed_free_inodes = cur_fi;
                self.sb_other_dirty = false;
                self.sb_dirty = false;
            }
        }
        if let Some((bb, orig_bm)) = self.bm_committed.take() {
            let matches = match txn.meta_blocks.get(&bb) {
                Some(cur_bm) => slices_equal(cur_bm.as_slice(), orig_bm.as_slice()),
                None => false,
            };
            if matches {
                let _ = txn.meta_blocks.remove(&bb);
            }
        }
        Ok(())
    }

}

} // verus!
