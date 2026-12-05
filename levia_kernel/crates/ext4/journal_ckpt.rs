// SPDX-License-Identifier: Apache-2.0 OR MIT
//! JBD2 journal checkpointing (write-back of committed transactions to home blocks).

use alloc::vec::Vec;
use crate::jbd2;
use crate::raw::*;
use crate::Ext4;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

fn journal_checkpoint_merge_pairs(popped: &Vec<jbd2::CommittedTxn>) -> (pairs: Vec<(u64, usize)>)
    requires
        forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
{
    let mut merged_idx: jbd2::VMap<u64, usize> = jbd2::VMap::new();
    let mut ti: usize = 0;
    while ti < popped.len()
        invariant
            0 <= ti <= popped@.len(),
            merged_idx.wf(),
            forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
            forall|k: u64| merged_idx@.contains_key(k) ==> (#[trigger] merged_idx@[k]) < popped@.len(),
        decreases popped@.len() - ti,
    {
        let hkeys = popped[ti].home_blocks.keys();
        let mut hi: usize = 0;
        while hi < hkeys.len()
            invariant
                0 <= hi <= hkeys@.len(),
                ti < popped@.len(),
                merged_idx.wf(),
                forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
                forall|k: u64| merged_idx@.contains_key(k) ==> (#[trigger] merged_idx@[k]) < popped@.len(),
            decreases hkeys@.len() - hi,
        {
            merged_idx.insert(hkeys[hi], ti);
            hi += 1;
        }
        ti += 1;
    }
    let mut merged_pairs = merged_idx.entries_copy();
    sort_pairs_by_u64(&mut merged_pairs);
    merged_pairs
}

impl<D: Disk> Ext4<D> {
    pub(crate) fn journal_checkpoint(&mut self, max_txns: usize) -> (res: Result<()>)
        requires old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_same_geom(old(self)),
            final(self).journal.is_some() == old(self).journal.is_some(),
            old(self).journal.is_some() ==> (
                final(self).journal.is_some()
                && final(self).journal.unwrap().next_seq == old(self).journal.unwrap().next_seq
            ),
    {
        let mut jw = match self.journal.take() {
            Some(j) => j,
            None => return Ok(()),
        };
        let mut popped: Vec<jbd2::CommittedTxn> = Vec::new();
        while popped.len() < max_txns
            invariant
                Self::spec_journal_wf(&jw),
                Self::spec_arc_map_bs_ok(jw.pending.meta_blocks@, self.bs),
                self.wf(),
                self.spec_same_geom(old(self)),
                self.journal.is_none(),
                forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
            decreases max_txns - popped@.len(),
        {
            match jw.committed.pop_front() {
                Some(txn) => popped.push(txn),
                None => break,
            }
        }
        if popped.is_empty() {
            self.journal = Some(jw);
            return Ok(());
        }
        let merged_pairs = journal_checkpoint_merge_pairs(&popped);
        let io_err = self.journal_checkpoint_write_runs(&popped, &merged_pairs, jw.barrier);
        if let Some(e) = io_err {
            while let Some(t) = popped.pop()
                invariant
                    Self::spec_journal_wf(&jw),
                    Self::spec_arc_map_bs_ok(jw.pending.meta_blocks@, self.bs),
                    self.wf(),
                    self.spec_same_geom(old(self)),
                    self.journal.is_none(),
                    forall|pi: int| 0 <= pi < popped@.len() ==> (#[trigger] popped@[pi]).home_blocks.wf(),
                decreases popped@.len(),
            {
                jw.committed.push_front(t);
            }
            self.journal = Some(jw);
            return Err(e);
        }
        self.journal_checkpoint_discard(&popped, &mut jw);
        if jw.committed.len() > 0usize {
            let front = &jw.committed[0];
            if front.start_jblk < jw.maxlen {
                jw.tail = front.start_jblk;
            } else {
                jw.tail = jw.first;
            }
            jw.tail_seq = front.seq;
            jbd2::encode_journal_sb(&mut jw.jsb, jw.tail_seq, jw.tail, jw.head, jw.incompat, jw.blocktype);
        } else {
            jw.tail = jw.head;
            jw.tail_seq = jw.next_seq;
            jbd2::encode_journal_sb(&mut jw.jsb, jw.tail_seq, 0, jw.head, jw.incompat, jw.blocktype);
        }
        let bs64 = self.bs as u64;
        let sb_off = match jw.map[0].checked_mul(bs64) {
            Some(o) => o,
            None => {
                self.journal = Some(jw);
                return Err(Error::Corrupt("journal sb offset overflow"));
            }
        };
        let r = self.disk.write_at(sb_off, &jw.jsb);
        let r2 = if r.is_ok() && jw.barrier { self.disk.flush() } else { r };
        self.journal = Some(jw);
        r2
    }
}

} // verus!
