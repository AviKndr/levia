// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified protection keys (ARM64 POE), SWIOTLB contiguous slot allocator,
//! memory hotplug block state machine, hwpoison statistics, and MTE/BTI helpers.
use crate::usermm::{PROT_EXEC, PROT_READ, PROT_WRITE};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- Protection Keys (ARM64 POE / pkey_alloc / pkey_free / pkey_mprotect) ----

pub const MAX_PKEYS: usize = 8;
pub const PKEY_DISABLE_ACCESS: u32 = 1;
pub const PKEY_DISABLE_WRITE: u32 = 2;
pub const PKEY_ACCESS_MASK: u32 = PKEY_DISABLE_ACCESS | PKEY_DISABLE_WRITE;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PkeyTable {
    pub allocated: [bool; MAX_PKEYS],
    pub rights: [u32; MAX_PKEYS],
}

impl PkeyTable {
    pub open spec fn spec_wf(self) -> bool {
        self.allocated[0]
            && (forall|k: int| 0 <= k < MAX_PKEYS ==> (self.rights[k] & !PKEY_ACCESS_MASK) == 0u32)
    }

    pub const fn new() -> (t: Self)
        ensures
            t.spec_wf(),
            t.allocated[0],
            forall|k: int| 1 <= k < MAX_PKEYS ==> !t.allocated[k],
            forall|k: int| 0 <= k < MAX_PKEYS ==> t.rights[k] == 0u32,
    {
        let t = PkeyTable {
            allocated: [true, false, false, false, false, false, false, false],
            rights: [0u32; MAX_PKEYS],
        };
        proof {
            let m = PKEY_ACCESS_MASK;
            assert((0u32 & !m) == 0u32) by (bit_vector);
        }
        t
    }

    pub fn wf(&self) -> (ok: bool)
        ensures
            ok <==> self.spec_wf(),
    {
        if !self.allocated[0] {
            return false;
        }
        let mut i: usize = 0;
        while i < MAX_PKEYS
            invariant
                0 <= i <= MAX_PKEYS,
                self.allocated[0],
                forall|k: int| 0 <= k < i ==> (self.rights[k] & !PKEY_ACCESS_MASK) == 0u32,
            decreases MAX_PKEYS - i,
        {
            if (self.rights[i] & !PKEY_ACCESS_MASK) != 0u32 {
                return false;
            }
            i += 1;
        }
        true
    }

    pub fn alloc(&mut self, flags: u32, access_rights: u32) -> (res: Result<i32, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).allocated[0],
            res.is_ok() ==> ({
                let pk = res.unwrap();
                1i32 <= pk
                    && (pk as usize) < MAX_PKEYS
                    && !old(self).allocated[pk as int]
                    && final(self).allocated[pk as int]
                    && final(self).rights[pk as int] == access_rights
                    && (forall|k: int| 0 <= k < MAX_PKEYS && k != pk as int ==>
                        final(self).allocated[k] == old(self).allocated[k]
                        && final(self).rights[k] == old(self).rights[k])
            }),
            res.is_err() ==> (
                (res.unwrap_err() == EINVAL || res.unwrap_err() == ENOSPC)
                    && *final(self) == *old(self)
            ),
    {
        if flags != 0u32 || (access_rights & !PKEY_ACCESS_MASK) != 0u32 {
            return Err(EINVAL);
        }
        let mut i: usize = 1;
        while i < MAX_PKEYS
            invariant
                1 <= i <= MAX_PKEYS,
                (access_rights & !PKEY_ACCESS_MASK) == 0u32,
                self.spec_wf(),
                *self == *old(self),
                forall|k: int| 1 <= k < i ==> self.allocated[k],
            decreases MAX_PKEYS - i,
        {
            if !self.allocated[i] {
                self.allocated[i] = true;
                self.rights[i] = access_rights;
                return Ok(i as i32);
            }
            i += 1;
        }
        Err(ENOSPC)
    }

    pub fn free(&mut self, pkey: i32) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).allocated[0],
            pkey == 0i32 ==> (res.is_err() && res.unwrap_err() == EINVAL),
            res.is_ok() ==> (
                1i32 <= pkey
                    && (pkey as usize) < MAX_PKEYS
                    && old(self).allocated[pkey as int]
                    && !final(self).allocated[pkey as int]
                    && final(self).rights[pkey as int] == 0u32
                    && (forall|k: int| 0 <= k < MAX_PKEYS && k != pkey as int ==>
                        final(self).allocated[k] == old(self).allocated[k]
                        && final(self).rights[k] == old(self).rights[k])
            ),
            res.is_err() ==> (res.unwrap_err() == EINVAL && *final(self) == *old(self)),
    {
        if pkey <= 0i32 || (pkey as usize) >= MAX_PKEYS {
            return Err(EINVAL);
        }
        let idx = pkey as usize;
        if !self.allocated[idx] {
            return Err(EINVAL);
        }
        self.allocated[idx] = false;
        self.rights[idx] = 0u32;
        proof {
            let m = PKEY_ACCESS_MASK;
            assert((0u32 & !m) == 0u32) by (bit_vector);
        }
        Ok(())
    }

    pub fn is_allocated(&self, pkey: i32) -> (ok: bool)
        requires
            self.spec_wf(),
        ensures
            pkey == 0i32 ==> ok,
            ok <==> (0i32 <= pkey && (pkey as usize) < MAX_PKEYS && self.allocated[pkey as int]),
    {
        if pkey < 0i32 || (pkey as usize) >= MAX_PKEYS {
            false
        } else {
            self.allocated[pkey as usize]
        }
    }

    pub fn set_rights(&mut self, pkey: i32, rights: u32) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).allocated[0],
            res.is_ok() ==> (
                0i32 <= pkey
                    && (pkey as usize) < MAX_PKEYS
                    && old(self).allocated[pkey as int]
                    && final(self).rights[pkey as int] == rights
            ),
            res.is_err() ==> (res.unwrap_err() == EINVAL && *final(self) == *old(self)),
    {
        if pkey < 0i32 || (pkey as usize) >= MAX_PKEYS || (rights & !PKEY_ACCESS_MASK) != 0u32 {
            return Err(EINVAL);
        }
        let idx = pkey as usize;
        if !self.allocated[idx] {
            return Err(EINVAL);
        }
        self.rights[idx] = rights;
        Ok(())
    }

    pub open spec fn spec_get_rights(self, pkey: i32) -> u32 {
        if 0i32 <= pkey && (pkey as usize) < MAX_PKEYS && self.allocated[pkey as int] {
            self.rights[pkey as int]
        } else {
            0u32
        }
    }

    pub fn get_rights(&self, pkey: i32) -> (r: u32)
        requires
            self.spec_wf(),
        ensures
            r == self.spec_get_rights(pkey),
            (r & !PKEY_ACCESS_MASK) == 0u32,
            (0i32 <= pkey && (pkey as usize) < MAX_PKEYS && self.allocated[pkey as int])
                ==> r == self.rights[pkey as int],
    {
        proof {
            let m = PKEY_ACCESS_MASK;
            assert((0u32 & !m) == 0u32) by (bit_vector);
        }
        if pkey < 0i32 || (pkey as usize) >= MAX_PKEYS {
            return 0u32;
        }
        let idx = pkey as usize;
        if !self.allocated[idx] {
            0u32
        } else {
            self.rights[idx]
        }
    }

    pub fn check_access(&self, pkey: i32, is_write: bool) -> (ok: bool)
        requires
            self.spec_wf(),
        ensures
            ((self.spec_get_rights(pkey) & PKEY_DISABLE_ACCESS) != 0u32) ==> !ok,
            (is_write && (self.spec_get_rights(pkey) & PKEY_DISABLE_WRITE) != 0u32) ==> !ok,
    {
        let r = self.get_rights(pkey);
        if (r & PKEY_DISABLE_ACCESS) != 0u32 {
            false
        } else if is_write && (r & PKEY_DISABLE_WRITE) != 0u32 {
            false
        } else {
            true
        }
    }

    pub fn effective_prot(&self, base_prot: u32, pkey: i32) -> (prot: u32)
        requires
            self.spec_wf(),
        ensures
            ((self.spec_get_rights(pkey) & PKEY_DISABLE_ACCESS) != 0u32)
                ==> (prot & (PROT_READ | PROT_WRITE | PROT_EXEC)) == 0u32,
            ((self.spec_get_rights(pkey) & PKEY_DISABLE_WRITE) != 0u32)
                ==> (prot & PROT_WRITE) == 0u32,
    {
        let r = self.get_rights(pkey);
        if (r & PKEY_DISABLE_ACCESS) != 0u32 {
            let p = base_prot & !(PROT_READ | PROT_WRITE | PROT_EXEC);
            proof {
                assert((p & (PROT_READ | PROT_WRITE | PROT_EXEC)) == 0u32
                    && (p & PROT_WRITE) == 0u32) by (bit_vector)
                    requires p == (base_prot & !(PROT_READ | PROT_WRITE | PROT_EXEC));
            }
            p
        } else if (r & PKEY_DISABLE_WRITE) != 0u32 {
            let p = base_prot & !PROT_WRITE;
            proof {
                assert((p & PROT_WRITE) == 0u32) by (bit_vector)
                    requires p == (base_prot & !PROT_WRITE);
            }
            p
        } else {
            base_prot
        }
    }
}

pub proof fn lemma_pkey0_always_allocated(t: &PkeyTable)
    requires
        t.spec_wf(),
    ensures
        t.allocated[0],
        forall|k: int| 0 <= k < MAX_PKEYS ==> (t.rights[k] & !PKEY_ACCESS_MASK) == 0u32,
{
}

// ---- SWIOTLB Bounce Buffer Contiguous Slot Allocator -----------------------

pub const MAX_SWIOTLB_SLOTS: usize = 2048;
pub const SWIOTLB_SLOT_BYTES: usize = 2048;

pub open spec fn spec_count_used(slots: Seq<bool>, n: int) -> nat
    decreases n,
{
    if n <= 0 {
        0nat
    } else {
        spec_count_used(slots, n - 1) + (if slots[n - 1] { 1nat } else { 0nat })
    }
}

proof fn lemma_count_used_le_n(slots: Seq<bool>, n: int)
    requires
        0 <= n <= slots.len(),
    ensures
        spec_count_used(slots, n) <= n as nat,
    decreases n,
{
    if n > 0 {
        lemma_count_used_le_n(slots, n - 1);
    }
}

proof fn lemma_count_used_all_false(slots: Seq<bool>, n: int)
    requires
        0 <= n <= slots.len(),
        forall|k: int| 0 <= k < n ==> !slots[k],
    ensures
        spec_count_used(slots, n) == 0nat,
    decreases n,
{
    if n > 0 {
        lemma_count_used_all_false(slots, n - 1);
    }
}

proof fn lemma_count_used_set_true(old_s: Seq<bool>, new_s: Seq<bool>, idx: int, total: int)
    requires
        old_s.len() == new_s.len(),
        0 <= idx < total <= old_s.len(),
        !old_s[idx],
        new_s[idx],
        forall|k: int| 0 <= k < total && k != idx ==> new_s[k] == old_s[k],
    ensures
        spec_count_used(new_s, total) == spec_count_used(old_s, total) + 1nat,
    decreases total,
{
    if total > 0 {
        if total - 1 == idx {
            lemma_count_used_eq_prefix(old_s, new_s, total - 1);
        } else {
            lemma_count_used_set_true(old_s, new_s, idx, total - 1);
        }
    }
}

proof fn lemma_count_used_set_false(old_s: Seq<bool>, new_s: Seq<bool>, idx: int, total: int)
    requires
        old_s.len() == new_s.len(),
        0 <= idx < total <= old_s.len(),
        old_s[idx],
        !new_s[idx],
        forall|k: int| 0 <= k < total && k != idx ==> new_s[k] == old_s[k],
    ensures
        spec_count_used(old_s, total) >= 1nat,
        spec_count_used(new_s, total) == (spec_count_used(old_s, total) - 1nat) as nat,
    decreases total,
{
    if total > 0 {
        if total - 1 == idx {
            lemma_count_used_eq_prefix(old_s, new_s, total - 1);
        } else {
            lemma_count_used_set_false(old_s, new_s, idx, total - 1);
        }
    }
}

proof fn lemma_count_used_eq_prefix(a: Seq<bool>, b: Seq<bool>, n: int)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|k: int| 0 <= k < n ==> a[k] == b[k],
    ensures
        spec_count_used(a, n) == spec_count_used(b, n),
    decreases n,
{
    if n > 0 {
        lemma_count_used_eq_prefix(a, b, n - 1);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SwiotlbPool {
    pub total: usize,
    pub used: usize,
    pub slots: [bool; MAX_SWIOTLB_SLOTS],
}

impl SwiotlbPool {
    pub open spec fn spec_wf(self) -> bool {
        self.total <= MAX_SWIOTLB_SLOTS
            && self.used <= self.total
            && (self.used as nat) == spec_count_used(self.slots@, self.total as int)
            && (forall|k: int| (self.total as int) <= k < MAX_SWIOTLB_SLOTS ==> !self.slots[k])
    }

    pub const fn new(total_slots: usize) -> (p: Self)
        ensures
            p.spec_wf(),
            p.total == (if total_slots <= MAX_SWIOTLB_SLOTS { total_slots } else { MAX_SWIOTLB_SLOTS }),
            p.used == 0usize,
            forall|k: int| 0 <= k < MAX_SWIOTLB_SLOTS ==> !p.slots[k],
    {
        let total = if total_slots <= MAX_SWIOTLB_SLOTS {
            total_slots
        } else {
            MAX_SWIOTLB_SLOTS
        };
        let slots = [false; MAX_SWIOTLB_SLOTS];
        let p = SwiotlbPool {
            total,
            used: 0,
            slots,
        };
        proof {
            lemma_count_used_all_false(p.slots@, p.total as int);
        }
        p
    }

    pub fn used_slots(&self) -> (u: usize)
        requires
            self.spec_wf(),
        ensures
            u == self.used,
            u <= self.total,
    {
        self.used
    }

    pub fn free_slots_count(&self) -> (f: usize)
        requires
            self.spec_wf(),
        ensures
            f == self.total - self.used,
            self.used + f == self.total,
    {
        self.total - self.used
    }

    pub fn alloc_slots(&mut self, n_slots: usize) -> (res: Option<usize>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).total == old(self).total,
            res.is_none() ==> *final(self) == *old(self),
            res.is_some() ==> ({
                let start = res.unwrap();
                n_slots > 0usize
                    && start + n_slots <= final(self).total
                    && final(self).used == old(self).used + n_slots
                    && (forall|k: int| (start as int) <= k < (start as int) + (n_slots as int)
                        ==> !old(self).slots[k] && final(self).slots[k])
                    && (forall|k: int| 0 <= k < MAX_SWIOTLB_SLOTS
                        && !((start as int) <= k < (start as int) + (n_slots as int))
                        ==> final(self).slots[k] == old(self).slots[k])
            }),
    {
        if n_slots == 0usize || n_slots > self.total {
            return None;
        }
        let total = self.total;
        let mut run: usize = 0;
        let mut run_start: usize = 0;
        let mut i: usize = 0;
        let mut found: Option<usize> = None;
        while i < total
            invariant_except_break
                0 <= i <= total,
                0 <= run <= i,
                run < n_slots,
                run_start + run == i,
                found.is_none(),
                forall|k: int| (run_start as int) <= k < (i as int) ==> !self.slots[k],
            invariant
                total == old(self).total,
                total <= MAX_SWIOTLB_SLOTS,
                0 < n_slots <= total,
                self.spec_wf(),
                *self == *old(self),
            ensures
                found.is_some() ==> ({
                    let s = found.unwrap();
                    s + n_slots <= total
                        && (forall|k: int| (s as int) <= k < (s as int) + (n_slots as int) ==> !self.slots[k])
                }),
            decreases total - i,
        {
            if !self.slots[i] {
                if run == 0usize {
                    run_start = i;
                }
                run += 1usize;
                if run == n_slots {
                    found = Some(run_start);
                    break;
                }
            } else {
                run = 0usize;
                run_start = i + 1usize;
            }
            i += 1usize;
        }
        let start = match found {
            Some(s) => s,
            None => return None,
        };
        let end = start + n_slots;
        let mut j: usize = start;
        while j < end
            invariant
                start <= j <= end <= self.total <= MAX_SWIOTLB_SLOTS,
                end == start + n_slots,
                self.total == old(self).total,
                self.used == old(self).used + (j - start),
                self.used <= self.total,
                (self.used as nat) == spec_count_used(self.slots@, self.total as int),
                forall|k: int| (start as int) <= k < (j as int) ==> self.slots[k],
                forall|k: int| (j as int) <= k < (end as int) ==> !self.slots[k],
                forall|k: int| 0 <= k < MAX_SWIOTLB_SLOTS
                    && !((start as int) <= k < (j as int))
                    ==> self.slots[k] == old(self).slots[k],
                forall|k: int| (self.total as int) <= k < MAX_SWIOTLB_SLOTS ==> !self.slots[k],
            decreases end - j,
        {
            let ghost prev_slots = self.slots@;
            self.slots[j] = true;
            proof {
                lemma_count_used_set_true(prev_slots, self.slots@, j as int, self.total as int);
                lemma_count_used_le_n(self.slots@, self.total as int);
            }
            self.used += 1usize;
            j += 1usize;
        }
        Some(start)
    }

    pub fn free_slots(&mut self, start: usize, n_slots: usize)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).total == old(self).total,
            forall|k: int| (start as int) <= k < (start as int) + (n_slots as int) && k < (final(self).total as int)
                ==> !final(self).slots[k],
            forall|k: int| 0 <= k < MAX_SWIOTLB_SLOTS
                && !((start as int) <= k < (start as int) + (n_slots as int))
                ==> final(self).slots[k] == old(self).slots[k],
            ((start + n_slots <= old(self).total)
                && (forall|k: int| (start as int) <= k < (start as int) + (n_slots as int) ==> old(self).slots[k]))
                ==> final(self).used == old(self).used - n_slots,
    {
        if start >= self.total || n_slots == 0usize {
            return;
        }
        let rem = self.total - start;
        let count = if n_slots < rem { n_slots } else { rem };
        let end = start + count;
        let mut j: usize = start;
        while j < end
            invariant
                start <= j <= end <= self.total <= MAX_SWIOTLB_SLOTS,
                end == start + count,
                count as int == (if (n_slots as int) < (old(self).total as int) - (start as int) { n_slots as int } else { (old(self).total as int) - (start as int) }),
                self.total == old(self).total,
                self.spec_wf(),
                self.used <= old(self).used,
                forall|k: int| (start as int) <= k < (j as int) ==> !self.slots[k],
                forall|k: int| (j as int) <= k < MAX_SWIOTLB_SLOTS ==> self.slots[k] == old(self).slots[k],
                forall|k: int| 0 <= k < (start as int) ==> self.slots[k] == old(self).slots[k],
                (forall|k: int| (start as int) <= k < (end as int) ==> old(self).slots[k])
                    ==> self.used == old(self).used - (j - start),
            decreases end - j,
        {
            if self.slots[j] {
                let ghost prev_slots = self.slots@;
                self.slots[j] = false;
                proof {
                    lemma_count_used_set_false(prev_slots, self.slots@, j as int, self.total as int);
                }
                self.used -= 1usize;
            }
            j += 1usize;
        }
    }
}

// ---- Memory Hotplug Block State Machine -------------------------------------

pub const MAX_MEM_BLOCKS: usize = 64;
pub const MEM_BLOCK_BYTES: u64 = 128u64 * 1024u64 * 1024u64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemBlockState {
    Offline = 0,
    Online = 1,
    OnlineMovable = 2,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct MemHotplugTable {
    pub count: usize,
    pub states: [MemBlockState; MAX_MEM_BLOCKS],
    pub removable: [bool; MAX_MEM_BLOCKS],
    pub block_bytes: [u64; MAX_MEM_BLOCKS],
}

impl MemHotplugTable {
    pub open spec fn spec_wf(self) -> bool {
        1usize <= self.count
            && self.count <= MAX_MEM_BLOCKS
            && self.states[0] == MemBlockState::Online
            && !self.removable[0]
            && (forall|k: int| 0 <= k < self.count as int ==> self.block_bytes[k] <= MEM_BLOCK_BYTES)
    }

    pub const fn new() -> (t: Self)
        ensures
            t.spec_wf(),
            t.count == 1usize,
            t.states[0] == MemBlockState::Online,
            !t.removable[0],
    {
        MemHotplugTable {
            count: 1,
            states: [MemBlockState::Online; MAX_MEM_BLOCKS],
            removable: [false; MAX_MEM_BLOCKS],
            block_bytes: [MEM_BLOCK_BYTES; MAX_MEM_BLOCKS],
        }
    }

    pub fn init(total_ram_bytes: u64) -> (t: Self)
        ensures
            t.spec_wf(),
            t.states[0] == MemBlockState::Online,
            !t.removable[0],
    {
        let mut states = [MemBlockState::Offline; MAX_MEM_BLOCKS];
        let mut removable = [false; MAX_MEM_BLOCKS];
        let mut block_bytes = [0u64; MAX_MEM_BLOCKS];

        let mut count: usize = 1;
        if total_ram_bytes > 0u64 {
            let full = total_ram_bytes / MEM_BLOCK_BYTES;
            let rem = total_ram_bytes % MEM_BLOCK_BYTES;
            let needed = if rem > 0u64 { full.saturating_add(1u64) } else { full };
            count = if needed == 0u64 {
                1usize
            } else if needed > MAX_MEM_BLOCKS as u64 {
                MAX_MEM_BLOCKS
            } else {
                needed as usize
            };
        }

        let mut rem_bytes = total_ram_bytes;
        let mut i: usize = 0;
        while i < count
            invariant
                0 <= i <= count <= MAX_MEM_BLOCKS,
                1 <= count <= MAX_MEM_BLOCKS,
                i > 0 ==> (states[0] == MemBlockState::Online && !removable[0]),
                forall|k: int| 0 <= k < i ==> block_bytes[k] <= MEM_BLOCK_BYTES,
            decreases count - i,
        {
            states[i] = MemBlockState::Online;
            removable[i] = i != 0usize;
            let sz = if rem_bytes >= MEM_BLOCK_BYTES {
                MEM_BLOCK_BYTES
            } else {
                rem_bytes
            };
            block_bytes[i] = sz;
            rem_bytes = rem_bytes - sz;
            i += 1;
        }

        MemHotplugTable {
            count,
            states,
            removable,
            block_bytes,
        }
    }

    pub fn set_state(&mut self, idx: usize, next_state: MemBlockState) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).states[0] == MemBlockState::Online,
            !final(self).removable[0],
            (idx == 0usize && matches!(next_state, MemBlockState::Offline))
                ==> (res.is_err() && res.unwrap_err() == EBUSY),
            (idx >= old(self).count)
                ==> (res.is_err() && res.unwrap_err() == EINVAL),
            res.is_ok() ==> (idx < final(self).count && final(self).states[idx as int] == next_state),
            res.is_err() ==> *final(self) == *old(self),
    {
        if idx >= self.count {
            return Err(EINVAL);
        }
        if matches!(next_state, MemBlockState::Offline) {
            if idx == 0usize || !self.removable[idx] {
                return Err(EBUSY);
            }
        }
        if idx == 0usize && !matches!(next_state, MemBlockState::Online) {
            return Err(EINVAL);
        }
        self.states[idx] = next_state;
        Ok(())
    }

    pub fn state_name(&self, idx: usize) -> (name: &'static str)
        requires
            self.spec_wf(),
    {
        if idx >= self.count {
            return "invalid";
        }
        match self.states[idx] {
            MemBlockState::Offline => "offline",
            MemBlockState::Online => "online",
            MemBlockState::OnlineMovable => "online_movable",
        }
    }

    pub fn block_count(&self) -> (n: usize)
        requires
            self.spec_wf(),
        ensures
            n == self.count,
            1usize <= n && n <= MAX_MEM_BLOCKS,
    {
        self.count
    }

    pub fn is_removable(&self, idx: usize) -> (rem: bool)
        requires
            self.spec_wf(),
        ensures
            idx == 0usize ==> !rem,
    {
        if idx >= self.count {
            false
        } else {
            self.removable[idx]
        }
    }

    pub fn online_bytes(&self) -> (bytes: u64)
        requires
            self.spec_wf(),
        ensures
            bytes <= (self.count as u64) * MEM_BLOCK_BYTES,
    {
        let mut total: u64 = 0;
        let mut i: usize = 0;
        while i < self.count
            invariant
                0 <= i <= self.count <= MAX_MEM_BLOCKS,
                self.spec_wf(),
                (total as int) <= (i as int) * (MEM_BLOCK_BYTES as int),
            decreases self.count - i,
        {
            proof {
                assert(MEM_BLOCK_BYTES == 134_217_728u64) by (compute);
                assert(
                    (i as int) * (MEM_BLOCK_BYTES as int) + (MEM_BLOCK_BYTES as int)
                        == ((i as int) + 1) * (MEM_BLOCK_BYTES as int)
                        && ((i as int) + 1) * (MEM_BLOCK_BYTES as int) <= 64 * 134_217_728
                ) by (nonlinear_arith)
                    requires
                        0 <= i < MAX_MEM_BLOCKS,
                        MEM_BLOCK_BYTES == 134_217_728u64,
                        MAX_MEM_BLOCKS == 64usize;
            }
            if !matches!(self.states[i], MemBlockState::Offline) {
                total = total + self.block_bytes[i];
            }
            i += 1;
        }
        total
    }
}

pub proof fn lemma_mem_hotplug_block0_online(t: &MemHotplugTable)
    requires
        t.spec_wf(),
    ensures
        t.states[0] == MemBlockState::Online,
        !t.removable[0],
{
}

// ---- Hardware Memory Failure (hwpoison) Statistics --------------------------

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct HwpoisonStats {
    pub total: u64,
    pub recovered: u64,
    pub delayed: u64,
    pub failed: u64,
    pub ignored: u64,
}

impl HwpoisonStats {
    pub open spec fn spec_wf(self) -> bool {
        (self.total as int)
            == (self.recovered as int)
                + (self.delayed as int)
                + (self.failed as int)
                + (self.ignored as int)
    }

    pub const fn new() -> (s: Self)
        ensures
            s.spec_wf(),
            s.total == 0u64,
    {
        HwpoisonStats {
            total: 0,
            recovered: 0,
            delayed: 0,
            failed: 0,
            ignored: 0,
        }
    }

    pub fn record(&mut self, soft_offline: bool, ok: bool, delayed: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            old(self).total < u64::MAX ==> final(self).total == old(self).total + 1u64,
    {
        if self.total == u64::MAX {
            return;
        }
        if delayed {
            self.delayed += 1u64;
        } else if ok {
            self.recovered += 1u64;
        } else if soft_offline {
            self.ignored += 1u64;
        } else {
            self.failed += 1u64;
        }
        self.total += 1u64;
    }
}

// ---- ARM64 MTE Tagged Address Control & BTI PTE Helpers ---------------------

pub const PROT_BTI: u32 = 0x10;
pub const PROT_MTE: u32 = 0x20;
pub const PTE_GP: u64 = 1u64 << 50;
pub const PTE_MTE_NORMAL_TAGGED: u64 = 4u64 << 2;

pub const PR_SET_TAGGED_ADDR_CTRL: u32 = 55;
pub const PR_GET_TAGGED_ADDR_CTRL: u32 = 56;

pub const PR_TAGGED_ADDR_ENABLE: u64 = 1u64;
pub const PR_MTE_TCF_NONE: u64 = 0u64;
pub const PR_MTE_TCF_SYNC: u64 = 2u64;
pub const PR_MTE_TCF_ASYNC: u64 = 4u64;
pub const PR_MTE_TCF_SHIFT: u64 = 1u64;
pub const PR_MTE_TCF_MASK: u64 = 6u64;
pub const PR_MTE_TAG_SHIFT: u64 = 3u64;
pub const PR_MTE_TAG_MASK: u64 = 0xffffu64 << 3;
pub const PR_TAGGED_ADDR_VALID_MASK: u64 =
    PR_TAGGED_ADDR_ENABLE | PR_MTE_TCF_MASK | PR_MTE_TAG_MASK;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MteCtrl {
    pub ctrl: u64,
}

impl MteCtrl {
    pub open spec fn spec_wf(self) -> bool {
        (self.ctrl & !PR_TAGGED_ADDR_VALID_MASK) == 0u64
    }

    pub const fn new() -> (m: Self)
        ensures
            m.spec_wf(),
            m.ctrl == 0u64,
    {
        let m = MteCtrl { ctrl: 0 };
        proof {
            let mask = PR_TAGGED_ADDR_VALID_MASK;
            assert((0u64 & !mask) == 0u64) by (bit_vector);
        }
        m
    }

    pub fn wf(&self) -> (ok: bool)
        ensures
            ok <==> self.spec_wf(),
    {
        (self.ctrl & !PR_TAGGED_ADDR_VALID_MASK) == 0u64
    }

    pub fn set(&mut self, val: u64, mte_supported: bool) -> (res: Result<u64, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> (
                res.unwrap() == final(self).ctrl
                    && (final(self).ctrl & !PR_TAGGED_ADDR_VALID_MASK) == 0u64
            ),
            res.is_err() ==> (res.unwrap_err() == EINVAL && *final(self) == *old(self)),
    {
        let sanitized = validate_tagged_addr_ctrl(val)?;
        if !mte_supported && (sanitized & (PR_MTE_TCF_MASK | PR_MTE_TAG_MASK)) != 0u64 {
            return Err(EINVAL);
        }
        self.ctrl = sanitized;
        Ok(sanitized)
    }

    pub fn is_tagged_addr_enabled(&self) -> (en: bool)
        ensures
            en <==> ((self.ctrl & PR_TAGGED_ADDR_ENABLE) != 0u64),
    {
        (self.ctrl & PR_TAGGED_ADDR_ENABLE) != 0u64
    }

    pub fn tcf_mode(&self) -> (tcf: u64)
        ensures
            tcf == (self.ctrl & PR_MTE_TCF_MASK),
    {
        self.ctrl & PR_MTE_TCF_MASK
    }

    pub fn tag_mask(&self) -> (mask: u64) {
        (self.ctrl & PR_MTE_TAG_MASK) >> PR_MTE_TAG_SHIFT
    }
}

pub struct BtiHelpers;

impl BtiHelpers {
    pub fn is_bti_prot(prot: u32) -> (ok: bool)
        ensures
            ok <==> ((prot & PROT_BTI) != 0u32),
    {
        (prot & PROT_BTI) != 0u32
    }

    pub fn is_mte_prot(prot: u32) -> (ok: bool)
        ensures
            ok <==> ((prot & PROT_MTE) != 0u32),
    {
        (prot & PROT_MTE) != 0u32
    }
}

/// Validate a `PR_SET_TAGGED_ADDR_CTRL` control word, returning sanitized bits or `Err(EINVAL)`.
pub fn validate_tagged_addr_ctrl(val: u64) -> (res: Result<u64, i32>)
    ensures
        (val & !PR_TAGGED_ADDR_VALID_MASK) == 0u64 <==> res.is_ok(),
        res.is_ok() ==> (
            res.unwrap() == (val & PR_TAGGED_ADDR_VALID_MASK)
                && (res.unwrap() & !PR_TAGGED_ADDR_VALID_MASK) == 0u64
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (val & !PR_TAGGED_ADDR_VALID_MASK) != 0u64 {
        return Err(EINVAL);
    }
    let masked = val & PR_TAGGED_ADDR_VALID_MASK;
    proof {
        let m = PR_TAGGED_ADDR_VALID_MASK;
        assert(((val & m) & !m) == 0u64) by (bit_vector);
    }
    Ok(masked)
}

/// Compute extra architectural PTE attribute bits for ARM64 BTI (`PTE_GP`) and MTE.
pub fn vma_pte_bti_mte_flags(prot: u32, mte_supported: bool) -> (flags: u64)
    ensures
        ((prot & PROT_BTI) != 0u32) <==> ((flags & PTE_GP) != 0u64),
        (mte_supported && (prot & PROT_MTE) != 0u32) <==> ((flags & PTE_MTE_NORMAL_TAGGED) != 0u64),
{
    let gp_bit: u64 = if (prot & PROT_BTI) != 0u32 { PTE_GP } else { 0u64 };
    let mte_bits: u64 = if mte_supported && (prot & PROT_MTE) != 0u32 {
        PTE_MTE_NORMAL_TAGGED
    } else {
        0u64
    };
    let flags: u64 = gp_bit | mte_bits;
    proof {
        let gp_val: u64 = 0x0004_0000_0000_0000u64;
        let mte_val: u64 = 16u64;
        assert(PTE_GP == gp_val && PTE_GP != 0u64) by (compute);
        assert(PTE_MTE_NORMAL_TAGGED == mte_val && PTE_MTE_NORMAL_TAGGED != 0u64) by (compute);
        assert(
            (((flags & gp_val) != 0u64) <==> (gp_bit != 0u64))
                && (((flags & mte_val) != 0u64) <==> (mte_bits != 0u64))
        ) by (bit_vector)
            requires
                flags == (gp_bit | mte_bits),
                gp_val == 0x0004_0000_0000_0000u64,
                mte_val == 16u64,
                gp_bit == 0u64 || gp_bit == gp_val,
                mte_bits == 0u64 || mte_bits == mte_val;
        assert((flags & PTE_GP) == (flags & gp_val));
        assert((flags & PTE_MTE_NORMAL_TAGGED) == (flags & mte_val));
    }
    flags
}

} // verus!
