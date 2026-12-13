// SPDX-License-Identifier: Apache-2.0
//! JBD2 journal scanning, checksum verification, and crash-recovery replay.

use alloc::vec::Vec;
use crate::jbd2::*;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

struct Journal {
    first: u32,
    maxlen: u32,
    incompat: u32,
    seed: u32,
    map: Vec<u64>, // journal block -> disk block
}

impl Journal {
    fn next(&self, b: u32) -> (next: u32)
        ensures
            self.first < self.maxlen ==> next < self.maxlen,
    {
        wrap_jblock(b, self.first, self.maxlen)
    }

    fn tags(&self, blk: &[u8]) -> (out: Vec<Tag>)
        ensures out@.len() <= blk@.len(),
    {
        parse_journal_tags(blk, self.incompat)
    }

    fn desc_ok(&self, blk: &[u8]) -> bool {
        descriptor_csum_ok(blk, self.incompat, self.seed)
    }

    fn commit_ok(&self, blk: &[u8]) -> bool {
        commit_csum_ok(blk, self.incompat, self.seed)
    }

    fn data_ok(&self, t: &Tag, seq: u32, data: &[u8]) -> bool {
        data_csum_ok(self.incompat, self.seed, t.csum, seq, data)
    }
}

/// `h_commit_sec` of a jbd2 commit block (big-endian u64 at 0x30); 0 when
/// the block is too short to hold it.
fn commit_time_sec(blk: &[u8]) -> u64 {
    if blk.len() < 0x38 {
        return 0;
    }
    let mut v: u64 = 0;
    let mut i: usize = 0x30;
    while i < 0x38
        invariant 0x30 <= i <= 0x38, blk@.len() >= 0x38,
        decreases 0x38 - i,
    {
        v = (v << 8u64) | (blk[i] as u64);
        i += 1;
    }
    v
}

impl<D: Disk> Ext4<D> {
    fn jread(&self, j: &Journal, b: u32) -> (res: Result<Vec<u8>>)
        requires
            self.wf(),
        ensures
            match res {
                Ok(v) => v@.len() == self.bs,
                Err(_) => true,
            },
    {
        let bi = b as usize;
        if bi >= j.map.len() {
            return Err(Error::Corrupt("journal block beyond the journal"));
        }
        let d = j.map[bi];
        let off = match d.checked_mul(self.bs as u64) {
            Some(x) => x,
            None => return Err(Error::Corrupt("journal block offset overflow")),
        };
        let mut v = try_vec_zeroed(self.bs)?;
        match self.disk.read_at(off, &mut v) {
            Ok(()) => Ok(v),
            Err(e) => Err(e),
        }
    }

    /// Replay the journal if the filesystem needs it. Called by mount().
    pub(crate) fn recover_journal(&mut self) -> (res: Result<u32>)
        requires
            old(self).wf(),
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
            final(self).gdt@ == old(self).gdt@,
            final(self).journal == old(self).journal,
            final(self).active_txn.is_some() == old(self).active_txn.is_some(),
    {
        let jino = le32(&self.sb, SB_JOURNAL_INUM);
        if jino == 0 {
            return Err(Error::Unsupported("needs_recovery with an external journal"));
        }
        let ind = match self.read_inode(jino) {
            Ok(i) => i,
            Err(e) => return Err(e),
        };
        let nblocks = match journal_nblocks(ind.size(), self.bs) {
            Ok(n) => n,
            Err(e) => return Err(e),
        };
        if (nblocks as u64) > self.blocks_count || nblocks > 1_048_576u32 {
            return Err(Error::Corrupt("journal size exceeds filesystem blocks"));
        }
        let mut map = try_vec_with_capacity::<u64>(nblocks as usize)?;
        let mut l: u32 = 0;
        while l < nblocks
            invariant
                0 <= l <= nblocks,
                map@.len() == l,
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
                self.csum == old(self).csum,
                self.csum_seed == old(self).csum_seed,
                self.huge_file == old(self).huge_file,
                self.gdt_block == old(self).gdt_block,
                self.gdt@ == old(self).gdt@,
                self.journal == old(self).journal,
                self.active_txn.is_some() == old(self).active_txn.is_some(),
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
            return Err(Error::Corrupt("journal block beyond the journal"));
        }
        let mut jsb = try_vec_zeroed(self.bs)?;
        let d0 = map[0];
        let bs64 = self.bs as u64;
        if d0 > u64::MAX / bs64 {
            return Err(Error::Corrupt("journal superblock offset overflow"));
        }
        proof {
            assert((d0 as int) * (bs64 as int) <= u64::MAX as int) by (nonlinear_arith)
                requires d0 <= u64::MAX / bs64, bs64 > 0;
        }
        let off0 = d0 * bs64;
        match self.disk.read_at(off0, &mut jsb) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        let sb = match parse_journal_superblock(&jsb, self.bs, nblocks) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        if sb.start == 0 {
            return Ok(0); // already clean
        }
        let j = Journal { first: sb.first, maxlen: sb.maxlen, incompat: sb.incompat, seed: sb.seed, map };
        let sb_blocktype = sb.blocktype;
        let seq0 = sb.seq0;
        let start = sb.start;
        self.recover_journal_replay(j, jsb, off0, sb_blocktype, seq0, start)
    }

    fn recover_journal_replay(
        &self,
        j: Journal,
        mut jsb: Vec<u8>,
        off0: u64,
        sb_blocktype: u32,
        seq0: u32,
        start: u32,
    ) -> (res: Result<u32>)
        requires
            self.wf(),
            j.first < j.maxlen,
            j.map@.len() > 0,
            jsb@.len() == self.bs,
    {

        // SCAN: how far the committed log reaches. As in Linux do_one_pass,
        // a descriptor or revoke block with a bad checksum does not end the
        // log by itself (lazily initialised journals hold stale blocks): it
        // marks the transaction, and its commit block decides. A valid commit
        // no older than the last one means a committed transaction is corrupt
        // and recovery fails; an older one means stale data, and the log ends
        // before that transaction.
        let mut pos = start;
        let mut seq = seq0;
        let mut guard: u64 = 0;
        let mut need_check_commit_time = false;
        let mut last_commit_time: u64 = 0;
        let limit = journal_scan_limit(j.maxlen);
        while guard < limit
            invariant
                guard <= limit,
                limit == (j.maxlen as u64) * 2,
                self.wf(),
                j.first < j.maxlen,
                j.map@.len() > 0,
            decreases limit - guard,
        {
            guard += 1;
            let b = match self.jread(&j, pos) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let hdr = match parse_journal_header(&b) {
                Some(h) => h,
                None => break,
            };
            if hdr.sequence != seq {
                break;
            }
            if hdr.blocktype == DESCRIPTOR {
                if !j.desc_ok(&b) {
                    need_check_commit_time = true;
                }
                let tags = j.tags(&b);
                proof {
                    assert(tags@.len() <= b@.len());
                }
                let n = tags.len() as u32;
                let mut step: u32 = 0;
                while step <= n
                    invariant
                        step <= n + 1,
                        n <= self.bs <= 65536,
                    decreases (n + 1) - step,
                {
                    pos = j.next(pos);
                    step += 1;
                }
            } else if hdr.blocktype == COMMIT {
                if !j.commit_ok(&b) {
                    // torn last commit: the log ends before this transaction
                    break;
                }
                let ct = commit_time_sec(&b);
                if need_check_commit_time {
                    if ct >= last_commit_time {
                        return Err(Error::Corrupt("jbd2: checksum error in a committed transaction"));
                    }
                    // stale block from an earlier use of the journal
                    break;
                }
                last_commit_time = ct;
                seq = seq.wrapping_add(1);
                pos = j.next(pos);
            } else if hdr.blocktype == REVOKE {
                if !j.desc_ok(&b) {
                    need_check_commit_time = true;
                }
                pos = j.next(pos);
            } else {
                break;
            }
        }
        let end = seq;

        // REVOKE: the newest transaction to revoke each block
        let mut revoked: VMap<u64, u32> = VMap::new();
        {
            let mut pos = start;
            let mut seq = seq0;
            let mut guard: u64 = 0;
            while seq != end && guard < limit
                invariant
                    guard <= limit,
                    limit == (j.maxlen as u64) * 2,
                    self.wf(),
                    j.first < j.maxlen,
                    j.map@.len() > 0,
                    revoked.wf(),
                decreases limit - guard,
            {
                guard += 1;
                let b = match self.jread(&j, pos) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
                let hdr = match parse_journal_header(&b) {
                    Some(h) => h,
                    None => break,
                };
                if hdr.sequence != seq {
                    break;
                }
                if hdr.blocktype == DESCRIPTOR {
                    let tags = j.tags(&b);
                    proof {
                        assert(tags@.len() <= b@.len());
                    }
                    let n = tags.len() as u32;
                    let mut step: u32 = 0;
                    while step <= n
                        invariant
                            step <= n + 1,
                            n <= self.bs <= 65536,
                        decreases (n + 1) - step,
                    {
                        pos = j.next(pos);
                        step += 1;
                    }
                } else if hdr.blocktype == COMMIT {
                    seq = seq.wrapping_add(1);
                    pos = j.next(pos);
                } else if hdr.blocktype == REVOKE {
                    if !j.desc_ok(&b) {
                        return Err(Error::Corrupt("journal revoke checksum"));
                    }
                    let rblks = parse_revoke_entries(&b, self.bs, j.incompat);
                    let mut ri: usize = 0;
                    while ri < rblks.len()
                        invariant
                            0 <= ri <= rblks@.len(),
                            revoked.wf(),
                        decreases rblks@.len() - ri,
                    {
                        let blk = rblks[ri];
                        let replace = match revoked.get(&blk) {
                            None => true,
                            Some(e) => seq_newer(seq, *e),
                        };
                        if replace {
                            revoked.insert(blk, seq);
                        }
                        ri += 1;
                    }
                    pos = j.next(pos);
                } else {
                    break;
                }
            }
        }

        // REPLAY
        let mut written = 0u32;
        let mut pos = start;
        let mut seq = seq0;
        let mut guard: u64 = 0;
        while seq != end && guard < limit
            invariant
                guard <= limit,
                limit == (j.maxlen as u64) * 2,
                self.wf(),
                j.first < j.maxlen,
                j.map@.len() > 0,
                revoked.wf(),
            decreases limit - guard,
        {
            guard += 1;
            let b = match self.jread(&j, pos) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let hdr = match parse_journal_header(&b) {
                Some(h) => h,
                None => break,
            };
            if hdr.sequence != seq {
                break;
            }
            if hdr.blocktype == DESCRIPTOR {
                if !j.desc_ok(&b) {
                    return Err(Error::Corrupt("journal descriptor checksum"));
                }
                let tags = j.tags(&b);
                let mut ti: usize = 0;
                while ti < tags.len()
                    invariant
                        0 <= ti <= tags@.len(),
                        self.wf(),
                        j.first < j.maxlen,
                        revoked.wf(),
                    decreases tags@.len() - ti,
                {
                    let t = &tags[ti];
                    pos = j.next(pos);
                    let skip = match revoked.get(&t.block) {
                        Some(r) => seq_ge(*r, seq),
                        None => false,
                    };
                    if !skip {
                        let mut data = match self.jread(&j, pos) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        };
                        if !j.data_ok(t, seq, &data) {
                            return Err(Error::Corrupt("journal data block checksum"));
                        }
                        tag_escape_patch(&mut data, t.flags);
                        if t.block >= self.blocks_count {
                            return Err(Error::Corrupt("journal block outside the filesystem"));
                        }
                        proof {
                            assert((t.block as int) * (self.bs as int) <= (self.blocks_count as int) * (self.bs as int)) by (nonlinear_arith)
                                requires t.block < self.blocks_count, self.bs > 0;
                        }
                        match self.disk.write_at(t.block * self.bs as u64, &data) {
                            Ok(()) => {}
                            Err(e) => return Err(e),
                        }
                        written = written.saturating_add(1);
                    }
                    ti += 1;
                }
                pos = j.next(pos);
            } else if hdr.blocktype == COMMIT {
                seq = seq.wrapping_add(1);
                pos = j.next(pos);
            } else {
                pos = j.next(pos);
            }
        }

        // Flush all replayed home blocks before marking the journal clean.
        match self.disk.flush() {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        // the journal is empty from here, and the filesystem no longer needs it
        clear_journal_sb(&mut jsb, end, j.incompat, sb_blocktype);
        match self.disk.write_at(off0, &jsb) {
            Ok(()) => {}
            Err(e) => return Err(e),
        }
        match self.disk.flush() {
            Ok(()) => Ok(written),
            Err(e) => Err(e),
        }
    }
}

} // verus!
