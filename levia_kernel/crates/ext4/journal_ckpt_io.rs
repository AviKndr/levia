// SPDX-License-Identifier: Apache-2.0 OR MIT
//! JBD2 checkpoint contiguous run write-back and discard helpers.

use alloc::vec::Vec;
use crate::jbd2;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

impl<D: Disk> Ext4<D> {
    pub(crate) fn journal_checkpoint_write_runs(
        &mut self,
        popped: &Vec<jbd2::CommittedTxn>,
        merged_pairs: &Vec<(u64, usize)>,
        barrier: bool,
    ) -> (err: Option<Error>)
        requires
            old(self).wf(),
            forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal == old(self).journal,
    {
        let bs = self.bs;
        let bs64 = bs as u64;
        let max_run_blks = if 256usize * 1024usize / bs > 1usize { 256usize * 1024usize / bs } else { 1usize };
        proof {
            assert((((256 * 1024) as int) / (bs as int)) <= 256) by (nonlinear_arith)
                requires 1024 <= bs && bs <= 65536;
        }
        let mut run_start = 0u64;
        let mut run_blks = 0usize;
        let mut run_buf: Vec<u8> = Vec::new();
        let mut io_err: Option<Error> = None;
        let mut mi: usize = 0;
        while mi < merged_pairs.len()
            invariant
                0 <= mi <= merged_pairs@.len(),
                bs == self.bs,
                bs64 == bs as u64,
                1024 <= bs && bs <= 65536,
                1 <= max_run_blks && max_run_blks <= 256,
                run_blks <= max_run_blks,
                run_buf@.len() == run_blks * bs,
                forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
            decreases merged_pairs@.len() - mi,
        {
            let (b, tidx) = merged_pairs[mi];
            if tidx < popped.len() {
                if let Some(data) = popped[tidx].home_blocks.get(&b) {
                    if data.len() != bs {
                        io_err = Some(Error::Corrupt("journal home block size mismatch"));
                        break;
                    }
                    let cont = !run_buf.is_empty()
                        && match run_start.checked_add(run_blks as u64) {
                            Some(exp) => b == exp,
                            None => false,
                        }
                        && run_blks < max_run_blks;
                    if cont {
                        proof {
                            assert((run_blks as int) * (bs as int) + (bs as int) == ((run_blks + 1) as int) * (bs as int))
                                by (nonlinear_arith);
                        }
                        run_buf.extend_from_slice(data.as_slice());
                        run_blks += 1;
                    } else {
                        if !run_buf.is_empty() {
                            match run_start.checked_mul(bs64) {
                                Some(off) => {
                                    if let Err(e) = self.disk.write_at(off, &run_buf) {
                                        io_err = Some(e);
                                        break;
                                    }
                                }
                                None => {
                                    io_err = Some(Error::Corrupt("checkpoint offset overflow"));
                                    break;
                                }
                            }
                            run_buf.clear();
                        }
                        run_start = b;
                        run_buf.extend_from_slice(data.as_slice());
                        run_blks = 1;
                    }
                }
            }
            mi += 1;
        }
        if io_err.is_none() && !run_buf.is_empty() {
            match run_start.checked_mul(bs64) {
                Some(off) => {
                    if let Err(e) = self.disk.write_at(off, &run_buf) {
                        io_err = Some(e);
                    }
                }
                None => {
                    io_err = Some(Error::Corrupt("checkpoint offset overflow"));
                }
            }
        }
        if io_err.is_none() && barrier {
            if let Err(e) = self.disk.flush() {
                io_err = Some(e);
            }
        }
        io_err
    }

    pub(crate) fn journal_checkpoint_discard(&mut self, popped: &Vec<jbd2::CommittedTxn>, jw: &mut jbd2::JournalWriter)
        requires
            old(self).wf(),
            Self::spec_journal_wf(old(jw)),
            Self::spec_arc_map_bs_ok(old(jw).pending.meta_blocks@, old(self).bs),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal == old(self).journal,
            Self::spec_journal_wf(final(jw)),
            Self::spec_arc_map_bs_ok(final(jw).pending.meta_blocks@, final(self).bs),
            final(jw).map@ == old(jw).map@,
            final(jw).next_seq == old(jw).next_seq,
            final(jw).head == old(jw).head,
            final(jw).first == old(jw).first,
            final(jw).maxlen == old(jw).maxlen,
            final(jw).incompat == old(jw).incompat,
            final(jw).blocktype == old(jw).blocktype,
            final(jw).barrier == old(jw).barrier,
            final(jw).committed@ == old(jw).committed@,
            final(jw).jsb@ == old(jw).jsb@,
    {
        let mut pi: usize = 0;
        while pi < popped.len()
            invariant
                0 <= pi <= popped@.len(),
                Self::spec_journal_wf(jw),
                Self::spec_arc_map_bs_ok(jw.pending.meta_blocks@, self.bs),
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal == old(self).journal,
                jw.map@ == old(jw).map@,
                jw.next_seq == old(jw).next_seq,
                jw.head == old(jw).head,
                jw.first == old(jw).first,
                jw.maxlen == old(jw).maxlen,
                jw.incompat == old(jw).incompat,
                jw.blocktype == old(jw).blocktype,
                jw.barrier == old(jw).barrier,
                jw.committed@ == old(jw).committed@,
                jw.jsb@ == old(jw).jsb@,
            decreases popped@.len() - pi,
        {
            let mut di: usize = 0;
            while di < popped[pi].discard_ranges.len()
                invariant
                    0 <= pi < popped@.len(),
                    0 <= di <= popped@[pi as int].discard_ranges@.len(),
                    Self::spec_journal_wf(jw),
                    Self::spec_arc_map_bs_ok(jw.pending.meta_blocks@, self.bs),
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal == old(self).journal,
                    jw.map@ == old(jw).map@,
                    jw.next_seq == old(jw).next_seq,
                    jw.head == old(jw).head,
                    jw.first == old(jw).first,
                    jw.maxlen == old(jw).maxlen,
                    jw.incompat == old(jw).incompat,
                    jw.blocktype == old(jw).blocktype,
                    jw.barrier == old(jw).barrier,
                    jw.committed@ == old(jw).committed@,
                    jw.jsb@ == old(jw).jsb@,
                decreases popped@[pi as int].discard_ranges@.len() - di,
            {
                let (off, len) = popped[pi].discard_ranges[di];
                let _ = self.disk.discard(off, len);
                di += 1;
            }
            jw.used_blks = jw.used_blks.saturating_sub(popped[pi].n_jblks);
            pi += 1;
        }
    }
}

} // verus!
