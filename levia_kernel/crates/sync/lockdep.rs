// SPDX-License-Identifier: Apache-2.0
//! The lock-order checker, scoped as PLAN.md decision D4 chose.
//!
//! What C lockdep proves, and this keeps: every lock belongs to a *class* (all
//! the locks one `static LockClass` names), and every time a context takes
//! class B while holding class A, the edge A -> B is recorded. If a later
//! acquisition would add an edge that closes a cycle -- A -> B recorded, and
//! now A taken while holding B -- two contexts running those two paths at
//! once can deadlock, whether or not they ever have. That is reported the
//! first time the *order* is seen, not the first time it deadlocks, which is
//! the whole value of the thing. Recursion on a class, releasing a lock not
//! held, and sleeping while atomic are reported too.
//!
//! What it leaves out, deliberately: C lockdep also tracks the interrupt
//! state each class was taken in (a class taken in hardirq context and
//! elsewhere with interrupts on is a deadlock with one CPU), read/write
//! classes, and subclass annotations. D4's rule is to grow those the first
//! time a bug of that shape reaches a test. The graph is a bit matrix over at
//! most 512 classes -- 32 KiB -- where C lockdep's .bss is 3.85 MB.
use crate::hooks;
#[cfg(not(verus_keep_ghost))]
use crate::vshim::{AtomicBool, AtomicU64, Ghost, Tracked};
#[cfg(verus_keep_ghost)]
use vstd::atomic_ghost::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::set_lib::set_int_range;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_CLASSES: usize = 512;
pub const MAX_HELD: usize = 48;
pub const WORDS: usize = MAX_CLASSES / 64;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Spin,
    Mutex,
    RwRead,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Held {
    pub class: u32,
    pub kind: Kind,
    pub instance: usize,
}

/// One context's held locks, innermost last. Lives in the task (or, before
/// there are tasks, in the CPU).
#[derive(Clone, Copy)]
pub struct HeldLocks {
    pub n: usize,
    pub held: [Held; MAX_HELD],
}

pub open spec fn spec_valid_class(id: u32) -> bool {
    1u32 <= id && (id as usize) <= MAX_CLASSES
}

pub open spec fn spec_word_idx(id: u32) -> int {
    ((id as int) - 1) / 64
}

pub open spec fn spec_bit_in_word(id: u32) -> int {
    ((id as int) - 1) % 64
}

pub open spec fn spec_bit_mask(id: u32) -> u64 {
    1u64 << (spec_bit_in_word(id) as u64)
}

pub const fn is_valid_class(id: u32) -> (ok: bool)
    ensures
        ok == spec_valid_class(id),
{
    id >= 1 && (id as usize) <= MAX_CLASSES
}

pub const fn bit_word(id: u32) -> (w: usize)
    requires
        spec_valid_class(id),
    ensures
        w < WORDS,
        w as int == spec_word_idx(id),
{
    ((id - 1) as usize) / 64
}

pub const fn bit_mask(id: u32) -> (m: u64)
    requires
        spec_valid_class(id),
    ensures
        m == spec_bit_mask(id),
        m != 0u64,
{
    let b = ((id - 1) % 64) as u64;
    let m = 1u64 << b;
    proof {
        assert((1u64 << b) != 0u64) by (bit_vector)
            requires b < 64u64;
    }
    m
}

pub const fn class_from_word_bit(w: usize, b: u32) -> (id: u32)
    requires
        w < WORDS,
        b < 64u32,
    ensures
        spec_valid_class(id),
        spec_word_idx(id) == w as int,
        spec_bit_in_word(id) == b as int,
        spec_bit_mask(id) == (1u64 << (b as u64)),
        (id as int) - 1 == (w as int) * 64 + (b as int),
{
    (w * 64) as u32 + b + 1
}

/// Allocate the next class ID (`1..=MAX_CLASSES`), returning `(id, next_id + 1)`
/// or `None` when class capacity (`MAX_CLASSES`) is exhausted.
pub const fn try_alloc_class_id(next_id: u32) -> (res: Option<(u32, u32)>)
    requires
        next_id >= 1u32,
    ensures
        (next_id as usize) <= MAX_CLASSES <==> res.is_some(),
        res.is_some() ==> ({
            let (id, nn) = res.unwrap();
            spec_valid_class(id) && id == next_id && nn == next_id + 1
                && 1u32 <= nn && (nn as usize) <= MAX_CLASSES + 1
        }),
{
    if (next_id as usize) > MAX_CLASSES {
        None
    } else {
        Some((next_id, next_id + 1))
    }
}

pub const fn class_count_from_next(next_id: u32) -> (cnt: u32)
    ensures
        (1u32 <= next_id && (next_id as usize) <= MAX_CLASSES + 1) ==> (
            cnt == next_id - 1 && (cnt as usize) <= MAX_CLASSES
        ),
{
    if next_id >= 1 { next_id - 1 } else { 0 }
}

pub open spec fn spec_count_spins(s: Seq<Held>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_count_spins(s.drop_last()) + (if s.last().kind == Kind::Spin { 1int } else { 0int })
    }
}

impl HeldLocks {
    pub open spec fn wf(&self) -> bool {
        self.n <= MAX_HELD
            && self.held@.len() == MAX_HELD
            && forall|i: int| 0 <= i < self.n ==> spec_valid_class(self.held@[i].class)
    }

    pub open spec fn view(&self) -> Seq<Held> {
        self.held@.subrange(0, self.n as int)
    }

    pub const fn new() -> (s: HeldLocks)
        ensures
            s.wf(),
            s.n == 0,
            s@ == Seq::<Held>::empty(),
    {
        HeldLocks {
            n: 0,
            held: [Held { class: 0, kind: Kind::Spin, instance: 0 }; MAX_HELD],
        }
    }

    /// Push a held lock onto the per-context stack if below `MAX_HELD`.
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn push(&mut self, h: Held) -> (pushed: bool)
        requires
            old(self).wf(),
            spec_valid_class(h.class),
        ensures
            final(self).wf(),
            pushed <==> old(self).n < MAX_HELD,
            pushed ==> (
                final(self).n == old(self).n + 1
                && final(self)@ == old(self)@.push(h)
            ),
            !pushed ==> (
                final(self).n == old(self).n
                && final(self)@ == old(self)@
            ),
    {
        if self.n < MAX_HELD {
            self.held[self.n] = h;
            self.n += 1;
            proof {
                assert(final(self)@ =~= old(self)@.push(h));
            }
            true
        } else {
            false
        }
    }

    /// Find the innermost (top-most) matching `(class, instance)` entry.
    pub fn find_matching(&self, class: u32, instance: usize) -> (found: Option<usize>)
        requires
            self.wf(),
        ensures
            found.is_some() ==> ({
                let idx = found.unwrap();
                idx < self.n
                    && self@[idx as int].class == class
                    && self@[idx as int].instance == instance
                    && forall|j: int| idx < j < self.n ==> !(self@[j].class == class && self@[j].instance == instance)
            }),
            found.is_none() ==> forall|j: int| 0 <= j < self.n ==> !(self@[j].class == class && self@[j].instance == instance),
    {
        let mut i = self.n;
        while i > 0
            invariant
                self.wf(),
                i <= self.n,
                forall|j: int| i <= j < self.n ==> !(self@[j].class == class && self@[j].instance == instance),
            decreases i,
        {
            i -= 1;
            if self.held[i].class == class && self.held[i].instance == instance {
                return Some(i);
            }
        }
        None
    }

    /// Remove entry at `idx` while preserving relative order of all remaining entries.
    pub fn remove_at(&mut self, idx: usize) -> (removed: Held)
        requires
            old(self).wf(),
            idx < old(self).n,
        ensures
            final(self).wf(),
            final(self).n == old(self).n - 1,
            removed == old(self)@[idx as int],
            final(self)@ == old(self)@.remove(idx as int),
    {
        let removed = self.held[idx];
        let mut j = idx;
        while j + 1 < self.n
            invariant
                self.n == old(self).n,
                self.n <= MAX_HELD,
                self.held@.len() == MAX_HELD,
                idx <= j && j < self.n,
                forall|k: int| 0 <= k < idx ==> self.held@[k] == old(self).held@[k],
                forall|k: int| idx <= k < j ==> self.held@[k] == old(self).held@[k + 1],
                forall|k: int| j < k < self.n ==> self.held@[k] == old(self).held@[k],
                forall|k: int| 0 <= k < self.n && k != j ==> spec_valid_class(self.held@[k].class),
            decreases self.n - j,
        {
            self.held[j] = self.held[j + 1];
            j += 1;
        }
        self.n -= 1;
        proof {
            assert(final(self)@ =~= old(self)@.remove(idx as int));
        }
        removed
    }

    /// Remove the innermost matching `(class, instance)` entry, returning `true` if found.
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn pop_matching(&mut self, class: u32, instance: usize) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok ==> (
                final(self).n == old(self).n - 1
                && exists|idx: int| 0 <= idx < old(self).n
                    && old(self)@[idx].class == class
                    && old(self)@[idx].instance == instance
                    && (forall|j: int| idx < j < old(self).n ==> !(old(self)@[j].class == class && old(self)@[j].instance == instance))
                    && final(self)@ == old(self)@.remove(idx)
            ),
            !ok ==> (
                final(self).n == old(self).n
                && final(self)@ == old(self)@
                && forall|j: int| 0 <= j < old(self).n ==> !(old(self)@[j].class == class && old(self)@[j].instance == instance)
            ),
    {
        match self.find_matching(class, instance) {
            Some(idx) => {
                self.remove_at(idx);
                true
            }
            None => false,
        }
    }

    /// Record the first lock of an empty stack; false if one is held already
    /// (the caller then takes the checked path).
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn push_first(&mut self, h: Held) -> (ok: bool)
        requires
            old(self).wf(),
            spec_valid_class(h.class),
        ensures
            final(self).wf(),
            ok <==> old(self).n == 0,
            ok ==> final(self)@ == seq![h],
            !ok ==> final(self)@ == old(self)@,
    {
        if self.n != 0 {
            return false;
        }
        self.held[0] = h;
        self.n = 1;
        proof {
            assert(final(self)@ =~= seq![h]);
        }
        true
    }

    /// pop_matching(), trying the innermost entry first: locks are mostly
    /// released in the reverse order.
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn pop(&mut self, class: u32, instance: usize) -> (ok: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            ok ==> final(self).n == old(self).n - 1 && exists|idx: int| 0 <= idx < old(self).n
                && old(self)@[idx].class == class && old(self)@[idx].instance == instance
                && #[trigger] old(self)@.remove(idx) == final(self)@,
            !ok ==> final(self)@ == old(self)@,
    {
        let n = self.n;
        if n > 0 && self.held[n - 1].class == class && self.held[n - 1].instance == instance {
            self.n = n - 1;
            proof {
                assert(old(self)@.remove(n - 1) =~= final(self)@);
            }
            return true;
        }
        self.pop_matching(class, instance)
    }

    /// A sleeping lock is being taken with `pre` as the preempt count. 0: it
    /// was the first lock and sleeping is allowed. Bit 0: other locks are
    /// held, nothing recorded. Bit 1: in atomic context, with the number of
    /// spinlocks held from bit 8 up.
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn enter_mutex(&mut self, h: Held, pre: u32, irqs_off: bool) -> (r: u64)
        requires
            old(self).wf(),
            spec_valid_class(h.class),
        ensures
            final(self).wf(),
            old(self).n == 0 ==> final(self)@ == seq![h],
            old(self).n != 0 ==> final(self)@ == old(self)@,
            r == 0 ==> old(self).n == 0 && pre == 0 && !irqs_off,
    {
        let spins = self.spinlocks() as u64;
        let first = self.push_first(h);
        let atomic = spins > 0 || pre > 0 || irqs_off;
        let r = (if atomic { 2u64 | (spins << 8) } else { 0u64 }) | (if first { 0u64 } else { 1u64 });
        proof {
            assert((2u64 | (spins << 8)) | 0u64 != 0u64 && (2u64 | (spins << 8)) | 1u64 != 0u64) by (bit_vector);
            assert(0u64 | 1u64 != 0u64) by (bit_vector);
        }
        r
    }

    /// The held classes if there are at most eight, else usize::MAX.
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn classes_to(&self, out: &mut [u32; 8]) -> (r: usize)
        requires
            self.wf(),
        ensures
            r <= 8 ==> r == self.n && forall|j: int| 0 <= j < r ==> #[trigger] final(out)@[j] == self@[j].class,
    {
        if self.n > 8 {
            return usize::MAX;
        }
        let mut i: usize = 0;
        while i < self.n
            invariant
                self.wf(),
                self.n <= 8,
                0 <= i <= self.n,
                forall|j: int| 0 <= j < i ==> #[trigger] out@[j] == self@[j].class,
            decreases self.n - i,
        {
            out[i] = self.held[i].class;
            i += 1;
        }
        self.n
    }

    /// Copy the held entries.
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn copy_to(&self, out: &mut HeldLocks)
        requires
            self.wf(),
        ensures
            final(out).n == self.n,
            forall|j: int| 0 <= j < self.n ==> #[trigger] final(out).held@[j] == self.held@[j],
    {
        out.n = self.n;
        let mut i: usize = 0;
        while i < self.n
            invariant
                self.wf(),
                out.n == self.n,
                0 <= i <= self.n,
                forall|j: int| 0 <= j < i ==> #[trigger] out.held@[j] == self.held@[j],
            decreases self.n - i,
        {
            out.held[i] = self.held[i];
            i += 1;
        }
    }

    pub fn spinlocks(&self) -> (cnt: usize)
        ensures
            cnt <= MAX_HELD,
            cnt <= self.n,
            self.n <= MAX_HELD ==> cnt as int == spec_count_spins(self@),
    {
        let limit = if self.n <= MAX_HELD { self.n } else { MAX_HELD };
        let mut cnt: usize = 0;
        let mut i: usize = 0;
        while i < limit
            invariant
                limit <= MAX_HELD,
                limit <= self.n,
                self.held@.len() == MAX_HELD,
                i <= limit,
                cnt <= i,
                cnt as int == spec_count_spins(self.held@.subrange(0, i as int)),
            decreases limit - i,
        {
            proof {
                assert(self.held@.subrange(0, (i + 1) as int).drop_last() =~= self.held@.subrange(0, i as int));
            }
            if matches!(self.held[i].kind, Kind::Spin) {
                cnt += 1;
            }
            i += 1;
        }
        proof {
            if self.n <= MAX_HELD {
                assert(self.held@.subrange(0, limit as int) =~= self@);
            }
        }
        cnt
    }
}

pub proof fn lemma_held_push_pop_lifo(s0: &mut HeldLocks, h: Held)
    requires
        old(s0).wf(),
        old(s0).n < MAX_HELD,
        spec_valid_class(h.class),
    ensures
        ({
            let pushed = old(s0)@.push(h);
            let removed_idx = (pushed.len() - 1) as int;
            pushed.remove(removed_idx) == old(s0)@
        }),
{
    let pushed = old(s0)@.push(h);
    assert(pushed.remove(pushed.len() - 1) =~= old(s0)@);
}

pub proof fn lemma_held_out_of_order_pop(s0: Seq<Held>, h1: Held, h2: Held)
    requires
        s0.len() + 2 <= MAX_HELD,
    ensures
        ({
            let s1 = s0.push(h1).push(h2);
            let idx = s0.len() as int;
            s1.remove(idx) == s0.push(h2)
        }),
{
    let s1 = s0.push(h1).push(h2);
    assert(s1.remove(s0.len() as int) =~= s0.push(h2));
}

pub proof fn lemma_held_spin_count_push_pop(s0: Seq<Held>, h: Held)
    ensures
        spec_count_spins(s0.push(h))
            == spec_count_spins(s0) + (if h.kind == Kind::Spin { 1int } else { 0int }),
        ({
            let pushed = s0.push(h);
            spec_count_spins(pushed.remove((pushed.len() - 1) as int)) == spec_count_spins(s0)
        }),
{
    let pushed = s0.push(h);
    assert(pushed.drop_last() =~= s0);
    assert(pushed.remove((pushed.len() - 1) as int) =~= s0);
}

pub open spec fn spec_bitset_has(words: Seq<u64>, id: u32) -> bool {
    spec_valid_class(id)
        && words.len() == WORDS
        && (words[spec_word_idx(id)] & spec_bit_mask(id)) != 0u64
}

pub open spec fn spec_visited_int_set(words: Seq<u64>) -> Set<int> {
    set_int_range(1, (MAX_CLASSES + 1) as int).filter(|x: int| spec_bitset_has(words, x as u32))
}

pub open spec fn spec_stack_contains(stack: Seq<u32>, sp: usize, id: u32) -> bool {
    exists|i: int| 0 <= i < sp && #[trigger] stack[i] == id
}

pub open spec fn spec_stack_int_seq(stack: Seq<u32>, sp: usize) -> Seq<int> {
    stack.subrange(0, sp as int).map(|_i: int, x: u32| x as int)
}

pub trait WordReader {
    spec fn spec_read(&self, n: u32, w: usize) -> u64;
    fn read(&self, n: u32, w: usize) -> (res: u64)
        requires
            spec_valid_class(n),
            w < WORDS,
        ensures
            res == self.spec_read(n, w);
}

pub open spec fn spec_reader_edge<R: WordReader>(reader: &R, u: u32, v: u32) -> bool {
    spec_valid_class(u) && spec_valid_class(v)
        && (reader.spec_read(u, spec_word_idx(v) as usize) & spec_bit_mask(v)) != 0u64
}

pub open spec fn spec_reader_path<R: WordReader>(reader: &R, path: Seq<u32>) -> bool {
    path.len() >= 1
        && (forall|i: int| 0 <= i < path.len() ==> spec_valid_class(#[trigger] path[i]))
        && (forall|i: int| 0 <= i < path.len() - 1 ==> spec_reader_edge(reader, #[trigger] path[i], path[i + 1]))
}

pub open spec fn spec_reader_reaches<R: WordReader>(reader: &R, from: u32, to: u32) -> bool {
    exists|path: Seq<u32>| #[trigger] spec_reader_path(reader, path) && path[0] == from && path.last() == to
}

proof fn lemma_visited_subset_len(words: Seq<u64>)
    requires
        words.len() == WORDS,
    ensures
        spec_visited_int_set(words).len() <= MAX_CLASSES,
{
    let universe = set_int_range(1, (MAX_CLASSES + 1) as int);
    vstd::set_lib::lemma_int_range(1, (MAX_CLASSES + 1) as int);
    let vs = spec_visited_int_set(words);
    assert(vs.subset_of(universe));
    vstd::set_lib::lemma_len_subset(vs, universe);
}

proof fn lemma_stack_len_bound(words: Seq<u64>, stack: Seq<u32>, sp: usize)
    requires
        words.len() == WORDS,
        sp <= stack.len(),
        stack.len() == MAX_CLASSES,
        forall|i: int| 0 <= i < sp ==> spec_valid_class(#[trigger] stack[i]),
        forall|i: int| 0 <= i < sp ==> spec_bitset_has(words, #[trigger] stack[i]),
        forall|i: int, j: int| 0 <= i < j < sp ==> stack[i] != stack[j],
    ensures
        sp <= spec_visited_int_set(words).len(),
        spec_visited_int_set(words).len() <= MAX_CLASSES,
        sp <= MAX_CLASSES,
        forall|m: u32| (spec_valid_class(m) && !spec_bitset_has(words, m)) ==> (
            spec_visited_int_set(words).len() < MAX_CLASSES && sp < MAX_CLASSES
        ),
{
    lemma_visited_subset_len(words);
    let s_int = spec_stack_int_seq(stack, sp);
    assert(s_int.len() == sp);
    assert(s_int.no_duplicates()) by {
        assert forall|i: int, j: int| 0 <= i < s_int.len() && 0 <= j < s_int.len() && i != j
            implies s_int[i] != s_int[j] by {
            if i < j {
                assert(stack[i] != stack[j]);
            } else {
                assert(stack[j] != stack[i]);
            }
        };
    };
    s_int.unique_seq_to_set();
    let s_set = s_int.to_set();
    let v_set = spec_visited_int_set(words);
    assert(s_set.subset_of(v_set)) by {
        assert forall|x: int| s_set.contains(x) implies v_set.contains(x) by {
            let idx = choose|idx: int| 0 <= idx < s_int.len() && s_int[idx] == x;
            assert(stack[idx] as int == x);
            assert(spec_valid_class(stack[idx]));
            assert(spec_bitset_has(words, stack[idx]));
        };
    };
    vstd::set_lib::lemma_len_subset(s_set, v_set);
    assert forall|m: u32| (spec_valid_class(m) && !spec_bitset_has(words, m)) implies (
        v_set.len() < MAX_CLASSES && sp < MAX_CLASSES
    ) by {
        let universe = set_int_range(1, (MAX_CLASSES + 1) as int);
        vstd::set_lib::lemma_int_range(1, (MAX_CLASSES + 1) as int);
        let v2 = v_set.insert(m as int);
        assert(!v_set.contains(m as int));
        assert(v2.subset_of(universe));
        vstd::set_lib::lemma_len_subset(v2, universe);
    };
}

const fn lowest_set_bit(x: u64) -> (b: u32)
    requires
        x != 0u64,
    ensures
        b < 64u32,
        (x & (1u64 << (b as u64))) != 0u64,
        (x & sub(1u64 << (b as u64), 1u64)) == 0u64,
{
    let (v1, b1): (u64, u32) = if (x & 0xffff_ffffu64) == 0 { (x >> 32, 32) } else { (x, 0) };
    let (v2, b2): (u64, u32) = if (v1 & 0xffffu64) == 0 { (v1 >> 16, b1 + 16) } else { (v1, b1) };
    let (v3, b3): (u64, u32) = if (v2 & 0xffu64) == 0 { (v2 >> 8, b2 + 8) } else { (v2, b2) };
    let (v4, b4): (u64, u32) = if (v3 & 0xfu64) == 0 { (v3 >> 4, b3 + 4) } else { (v3, b3) };
    let (v5, b5): (u64, u32) = if (v4 & 0x3u64) == 0 { (v4 >> 2, b4 + 2) } else { (v4, b4) };
    let b: u32 = if (v5 & 0x1u64) == 0 { b5 + 1 } else { b5 };
    proof {
        assert(b < 64u32
            && (x & (1u64 << (b as u64))) != 0u64
            && (x & sub(1u64 << (b as u64), 1u64)) == 0u64) by (bit_vector)
            requires
                x != 0u64,
                v1 == if (x & 0xffff_ffffu64) == 0u64 { x >> 32u64 } else { x },
                b1 == if (x & 0xffff_ffffu64) == 0u64 { 32u32 } else { 0u32 },
                v2 == if (v1 & 0xffffu64) == 0u64 { v1 >> 16u64 } else { v1 },
                b2 == if (v1 & 0xffffu64) == 0u64 { add(b1, 16u32) } else { b1 },
                v3 == if (v2 & 0xffu64) == 0u64 { v2 >> 8u64 } else { v2 },
                b3 == if (v2 & 0xffu64) == 0u64 { add(b2, 8u32) } else { b2 },
                v4 == if (v3 & 0xfu64) == 0u64 { v3 >> 4u64 } else { v3 },
                b4 == if (v3 & 0xfu64) == 0u64 { add(b3, 4u32) } else { b3 },
                v5 == if (v4 & 0x3u64) == 0u64 { v4 >> 2u64 } else { v4 },
                b5 == if (v4 & 0x3u64) == 0u64 { add(b4, 2u32) } else { b4 },
                b == if (v5 & 0x1u64) == 0u64 { add(b5, 1u32) } else { b5 };
    }
    b
}

pub open spec fn spec_abs_path(valid: spec_fn(u32) -> bool, edge: spec_fn(u32, u32) -> bool, path: Seq<u32>) -> bool {
    path.len() >= 1
        && (forall|i: int| 0 <= i < path.len() ==> valid(#[trigger] path[i]))
        && (forall|i: int| 0 <= i < path.len() - 1 ==> edge(#[trigger] path[i], path[i + 1]))
}

pub open spec fn spec_abs_reaches(valid: spec_fn(u32) -> bool, edge: spec_fn(u32, u32) -> bool, from: u32, to: u32) -> bool {
    exists|path: Seq<u32>| #[trigger] spec_abs_path(valid, edge, path) && path[0] == from && path.last() == to
}

pub open spec fn spec_abs_has_cycle(valid: spec_fn(u32) -> bool, edge: spec_fn(u32, u32) -> bool) -> bool {
    exists|path: Seq<u32>| #[trigger] spec_abs_path(valid, edge, path) && path.len() >= 2 && path[0] == path.last()
}

proof fn lemma_abs_closed_set(
    in_set: spec_fn(u32) -> bool,
    valid: spec_fn(u32) -> bool,
    edge: spec_fn(u32, u32) -> bool,
    path: Seq<u32>,
)
    requires
        spec_abs_path(valid, edge, path),
        in_set(path[0]),
        forall|x: u32, y: u32| in_set(x) && #[trigger] edge(x, y) ==> in_set(y),
    ensures
        forall|i: int| 0 <= i < path.len() ==> in_set(#[trigger] path[i]),
    decreases path.len(),
{
    if path.len() > 1 {
        let prefix = path.drop_last();
        assert(prefix[0] == path[0]);
        assert(spec_abs_path(valid, edge, prefix)) by {
            assert forall|i: int| 0 <= i < prefix.len() implies valid(#[trigger] prefix[i]) by {
                assert(prefix[i] == path[i]);
            };
            assert forall|i: int| 0 <= i < prefix.len() - 1 implies edge(#[trigger] prefix[i], prefix[i + 1]) by {
                assert(prefix[i] == path[i] && prefix[i + 1] == path[i + 1]);
            };
        };
        lemma_abs_closed_set(in_set, valid, edge, prefix);
        let k = path.len() - 2;
        assert(prefix[k] == path[k]);
        assert(in_set(prefix[k]));
        assert(edge(path[k], path.last()));
        assert forall|i: int| 0 <= i < path.len() implies in_set(#[trigger] path[i]) by {
            if i < path.len() - 1 {
                assert(path[i] == prefix[i]);
            }
        };
    }
}

proof fn lemma_bitset_insert_word(old_words: Seq<u64>, new_words: Seq<u64>, m: u32)
    requires
        old_words.len() == WORDS,
        new_words.len() == WORDS,
        spec_valid_class(m),
        !spec_bitset_has(old_words, m),
        forall|k: int| 0 <= k < WORDS && k != spec_word_idx(m) ==> new_words[k] == old_words[k],
        new_words[spec_word_idx(m)] == (old_words[spec_word_idx(m)] | spec_bit_mask(m)),
    ensures
        forall|x: u32| spec_bitset_has(old_words, x) ==> spec_bitset_has(new_words, x),
        spec_bitset_has(new_words, m),
        forall|x: u32| spec_bitset_has(new_words, x) ==> (spec_bitset_has(old_words, x) || x == m),
        spec_visited_int_set(old_words).subset_of(spec_visited_int_set(new_words)),
        spec_visited_int_set(new_words) =~= spec_visited_int_set(old_words).insert(m as int),
        spec_visited_int_set(new_words).len() == spec_visited_int_set(old_words).len() + 1,
{
    let w = spec_word_idx(m);
    let mask = spec_bit_mask(m);
    let ow = old_words[w];
    let nw = new_words[w];
    let bm = spec_bit_in_word(m) as u64;
    assert((nw & mask) != 0u64) by (bit_vector)
        requires nw == (ow | mask), mask == (1u64 << bm), bm < 64u64;
    assert forall|x: u32| spec_bitset_has(old_words, x) implies spec_bitset_has(new_words, x) by {
        if spec_word_idx(x) == w {
            let ox = old_words[w];
            let mx = spec_bit_mask(x);
            assert((ox & mx) != 0u64 ==> ((ox | mask) & mx) != 0u64) by (bit_vector);
        }
    };
    assert forall|x: u32| spec_bitset_has(new_words, x) implies (spec_bitset_has(old_words, x) || x == m) by {
        if spec_word_idx(x) == w {
            let ox = old_words[w];
            let mx = spec_bit_mask(x);
            let bx = spec_bit_in_word(x) as u64;
            assert((((ox | mask) & mx) != 0u64 && (ox & mx) == 0u64) ==> bx == bm)
                by (bit_vector)
                requires mask == (1u64 << bm), mx == (1u64 << bx), bm < 64u64, bx < 64u64;
        }
    };
    assert(spec_visited_int_set(new_words) =~= spec_visited_int_set(old_words).insert(m as int));
}

proof fn lemma_closed_set_reaches_stays_in<R: WordReader>(
    reader: &R,
    words: Seq<u64>,
    path: Seq<u32>,
)
    requires
        words.len() == WORDS,
        spec_reader_path(reader, path),
        spec_bitset_has(words, path[0]),
        forall|x: u32, y: u32|
            spec_bitset_has(words, x) && #[trigger] spec_reader_edge(reader, x, y)
                ==> spec_bitset_has(words, y),
    ensures
        forall|i: int| 0 <= i < path.len() ==> spec_bitset_has(words, #[trigger] path[i]),
{
    let in_set = |x: u32| spec_bitset_has(words, x);
    let valid = |x: u32| spec_valid_class(x);
    let edge = |x: u32, y: u32| spec_reader_edge(reader, x, y);
    assert(spec_abs_path(valid, edge, path)) by {
        assert forall|i: int| 0 <= i < path.len() - 1 implies edge(#[trigger] path[i], path[i + 1]) by {};
    };
    lemma_abs_closed_set(in_set, valid, edge, path);
}

proof fn lemma_extend_path<R: WordReader>(
    reader: &R,
    from: u32,
    n: u32,
    m: u32,
)
    requires
        spec_reader_reaches(reader, from, n),
        spec_reader_edge(reader, n, m),
    ensures
        spec_reader_reaches(reader, from, m),
{
    let p = choose|p: Seq<u32>| #[trigger] spec_reader_path(reader, p) && p[0] == from && p.last() == n;
    let p2 = p.push(m);
    assert(spec_reader_path(reader, p2)) by {
        assert forall|i: int| 0 <= i < p2.len() - 1 implies spec_reader_edge(reader, #[trigger] p2[i], p2[i + 1]) by {
            if i < p.len() - 1 {
                assert(p2[i] == p[i] && p2[i + 1] == p[i + 1]);
            } else {
                assert(p2[i] == n && p2[i + 1] == m);
            }
        };
    };
    assert(p2[0] == from && p2.last() == m);
}

/// DFS scratch state (stored globally under the graph lock in runtime lockdep).
pub struct DfsScratch {
    pub visited: [u64; WORDS],
    pub stack: [u32; MAX_CLASSES],
    pub sp: usize,
}

impl DfsScratch {
    pub const fn new() -> (s: Self)
        ensures
            s.visited@.len() == WORDS,
            s.stack@.len() == MAX_CLASSES,
    {
        DfsScratch {
            visited: [0; WORDS],
            stack: [0; MAX_CLASSES],
            sp: 0,
        }
    }
}

fn dfs_push_if_unvisited<R: WordReader>(
    sc: &mut DfsScratch,
    _reader: &R,
    _from: u32,
    _n: u32,
    m: u32,
)
    requires
        spec_valid_class(_from),
        spec_valid_class(_n),
        spec_valid_class(m),
        sc.visited@.len() == WORDS,
        sc.stack@.len() == MAX_CLASSES,
        sc.sp <= MAX_CLASSES,
        spec_bitset_has(sc.visited@, _from),
        spec_bitset_has(sc.visited@, _n),
        spec_reader_reaches(_reader, _from, _n),
        spec_reader_edge(_reader, _n, m),
        forall|i: int| 0 <= i < sc.sp ==> spec_valid_class(#[trigger] sc.stack@[i]),
        forall|i: int| 0 <= i < sc.sp ==> spec_bitset_has(sc.visited@, #[trigger] sc.stack@[i]),
        forall|i: int, j: int| 0 <= i < j < sc.sp ==> sc.stack@[i] != sc.stack@[j],
        forall|x: u32| spec_bitset_has(sc.visited@, x) ==> #[trigger] spec_reader_reaches(_reader, _from, x),
    ensures
        final(sc).visited@.len() == WORDS,
        final(sc).stack@.len() == MAX_CLASSES,
        final(sc).sp <= MAX_CLASSES,
        spec_visited_int_set(old(sc).visited@).subset_of(spec_visited_int_set(final(sc).visited@)),
        spec_visited_int_set(old(sc).visited@).len() <= spec_visited_int_set(final(sc).visited@).len(),
        forall|x: u32| #[trigger] spec_bitset_has(old(sc).visited@, x) ==> spec_bitset_has(final(sc).visited@, x),
        forall|x: u32| #[trigger] spec_bitset_has(final(sc).visited@, x)
            ==> (spec_bitset_has(old(sc).visited@, x) || x == m),
        spec_bitset_has(final(sc).visited@, m),
        forall|i: int| 0 <= i < final(sc).sp ==> spec_valid_class(#[trigger] final(sc).stack@[i]),
        forall|i: int| 0 <= i < final(sc).sp ==> spec_bitset_has(final(sc).visited@, #[trigger] final(sc).stack@[i]),
        forall|i: int, j: int| 0 <= i < j < final(sc).sp ==> final(sc).stack@[i] != final(sc).stack@[j],
        forall|x: u32| spec_bitset_has(final(sc).visited@, x) ==> #[trigger] spec_reader_reaches(_reader, _from, x),
        forall|z: u32| spec_stack_contains(old(sc).stack@, old(sc).sp, z)
            ==> #[trigger] spec_stack_contains(final(sc).stack@, final(sc).sp, z),
        forall|z: u32| spec_stack_contains(final(sc).stack@, final(sc).sp, z)
            ==> (#[trigger] spec_stack_contains(old(sc).stack@, old(sc).sp, z) || z == m),
        spec_bitset_has(old(sc).visited@, m) ==> *final(sc) == *old(sc),
        !spec_bitset_has(old(sc).visited@, m) ==> (
            spec_visited_int_set(final(sc).visited@).len() == spec_visited_int_set(old(sc).visited@).len() + 1
            && spec_stack_contains(final(sc).stack@, final(sc).sp, m)
        ),
{
    let mw = bit_word(m);
    let mm = bit_mask(m);
    if (sc.visited[mw] & mm) == 0 {
        proof {
            assert(!spec_bitset_has(old(sc).visited@, m));
            lemma_stack_len_bound(sc.visited@, sc.stack@, sc.sp);
            assert(sc.sp < MAX_CLASSES);
        }
        sc.visited[mw] = sc.visited[mw] | mm;
        sc.stack[sc.sp] = m;
        sc.sp += 1;
        proof {
            lemma_bitset_insert_word(old(sc).visited@, final(sc).visited@, m);
            lemma_extend_path(_reader, _from, _n, m);
            assert(spec_stack_contains(final(sc).stack@, final(sc).sp, m)) by {
                assert(final(sc).stack@[old(sc).sp as int] == m);
            };
            assert forall|z: u32| spec_stack_contains(old(sc).stack@, old(sc).sp, z)
                implies #[trigger] spec_stack_contains(final(sc).stack@, final(sc).sp, z) by {
                let i = choose|i: int| 0 <= i < old(sc).sp && old(sc).stack@[i] == z;
                assert(final(sc).stack@[i] == z);
            };
            assert forall|z: u32| spec_stack_contains(final(sc).stack@, final(sc).sp, z)
                implies (#[trigger] spec_stack_contains(old(sc).stack@, old(sc).sp, z) || z == m) by {
                let i = choose|i: int| 0 <= i < final(sc).sp && final(sc).stack@[i] == z;
                if i < old(sc).sp {
                    assert(old(sc).stack@[i] == z);
                }
            };
        }
    }
}

fn dfs_expand_node<R: WordReader>(
    sc: &mut DfsScratch,
    reader: &R,
    from: u32,
    _to: u32,
    n: u32,
)
    requires
        spec_valid_class(from),
        spec_valid_class(_to),
        spec_valid_class(n),
        n != _to,
        sc.visited@.len() == WORDS,
        sc.stack@.len() == MAX_CLASSES,
        sc.sp < MAX_CLASSES,
        spec_bitset_has(sc.visited@, from),
        spec_bitset_has(sc.visited@, n),
        spec_reader_reaches(reader, from, n),
        forall|i: int| 0 <= i < sc.sp ==> spec_valid_class(#[trigger] sc.stack@[i]),
        forall|i: int| 0 <= i < sc.sp ==> spec_bitset_has(sc.visited@, #[trigger] sc.stack@[i]),
        forall|i: int, j: int| 0 <= i < j < sc.sp ==> sc.stack@[i] != sc.stack@[j],
        forall|x: u32| spec_bitset_has(sc.visited@, x) ==> #[trigger] spec_reader_reaches(reader, from, x),
        forall|x: u32, y: u32|
            x != n
                && spec_bitset_has(sc.visited@, x)
                && !spec_stack_contains(sc.stack@, sc.sp, x)
                && #[trigger] spec_reader_edge(reader, x, y)
                ==> spec_bitset_has(sc.visited@, y),
        spec_bitset_has(sc.visited@, _to) ==> spec_stack_contains(sc.stack@, sc.sp, _to),
        !spec_stack_contains(sc.stack@, sc.sp, n),
    ensures
        final(sc).visited@.len() == WORDS,
        final(sc).stack@.len() == MAX_CLASSES,
        final(sc).sp <= MAX_CLASSES,
        spec_visited_int_set(old(sc).visited@).subset_of(spec_visited_int_set(final(sc).visited@)),
        spec_visited_int_set(old(sc).visited@).len() <= spec_visited_int_set(final(sc).visited@).len(),
        spec_visited_int_set(final(sc).visited@).len() == spec_visited_int_set(old(sc).visited@).len()
            ==> final(sc).sp == old(sc).sp,
        spec_bitset_has(final(sc).visited@, from),
        forall|i: int| 0 <= i < final(sc).sp ==> spec_valid_class(#[trigger] final(sc).stack@[i]),
        forall|i: int| 0 <= i < final(sc).sp ==> spec_bitset_has(final(sc).visited@, #[trigger] final(sc).stack@[i]),
        forall|i: int, j: int| 0 <= i < j < final(sc).sp ==> final(sc).stack@[i] != final(sc).stack@[j],
        forall|x: u32| spec_bitset_has(final(sc).visited@, x) ==> #[trigger] spec_reader_reaches(reader, from, x),
        forall|x: u32, y: u32|
            spec_bitset_has(final(sc).visited@, x)
                && !spec_stack_contains(final(sc).stack@, final(sc).sp, x)
                && #[trigger] spec_reader_edge(reader, x, y)
                ==> spec_bitset_has(final(sc).visited@, y),
        spec_bitset_has(final(sc).visited@, _to) ==> spec_stack_contains(final(sc).stack@, final(sc).sp, _to),
{
    let mut w: usize = 0;
    while w < WORDS
        invariant
            w <= WORDS,
            spec_valid_class(from),
            spec_valid_class(_to),
            spec_valid_class(n),
            n != _to,
            sc.visited@.len() == WORDS,
            sc.stack@.len() == MAX_CLASSES,
            sc.sp <= MAX_CLASSES,
            spec_visited_int_set(old(sc).visited@).subset_of(spec_visited_int_set(sc.visited@)),
            spec_visited_int_set(old(sc).visited@).len() <= spec_visited_int_set(sc.visited@).len(),
            spec_visited_int_set(sc.visited@).len() == spec_visited_int_set(old(sc).visited@).len()
                ==> sc.sp == old(sc).sp,
            forall|x: u32| #[trigger] spec_bitset_has(old(sc).visited@, x) ==> spec_bitset_has(sc.visited@, x),
            spec_bitset_has(sc.visited@, from),
            spec_bitset_has(sc.visited@, n),
            spec_reader_reaches(reader, from, n),
            forall|i: int| 0 <= i < sc.sp ==> spec_valid_class(#[trigger] sc.stack@[i]),
            forall|i: int| 0 <= i < sc.sp ==> spec_bitset_has(sc.visited@, #[trigger] sc.stack@[i]),
            forall|i: int, j: int| 0 <= i < j < sc.sp ==> sc.stack@[i] != sc.stack@[j],
            forall|x: u32| spec_bitset_has(sc.visited@, x) ==> #[trigger] spec_reader_reaches(reader, from, x),
            forall|x: u32, y: u32|
                x != n
                    && spec_bitset_has(sc.visited@, x)
                    && !spec_stack_contains(sc.stack@, sc.sp, x)
                    && #[trigger] spec_reader_edge(reader, x, y)
                    ==> spec_bitset_has(sc.visited@, y),
            forall|y: u32|
                #[trigger] spec_reader_edge(reader, n, y) && spec_word_idx(y) < w as int
                    ==> spec_bitset_has(sc.visited@, y),
            spec_bitset_has(sc.visited@, _to) ==> spec_stack_contains(sc.stack@, sc.sp, _to),
            !spec_stack_contains(sc.stack@, sc.sp, n),
        decreases WORDS - w,
    {
        let orig_bits = reader.read(n, w);
        let mut bits = orig_bits;
        proof {
            assert((orig_bits & !orig_bits) == 0u64) by (bit_vector);
        }
        while bits != 0
            invariant
                w < WORDS,
                spec_valid_class(from),
                spec_valid_class(_to),
                spec_valid_class(n),
                n != _to,
                orig_bits == reader.spec_read(n, w),
                (bits & !orig_bits) == 0u64,
                sc.visited@.len() == WORDS,
                sc.stack@.len() == MAX_CLASSES,
                sc.sp <= MAX_CLASSES,
                spec_visited_int_set(old(sc).visited@).subset_of(spec_visited_int_set(sc.visited@)),
                spec_visited_int_set(old(sc).visited@).len() <= spec_visited_int_set(sc.visited@).len(),
                spec_visited_int_set(sc.visited@).len() == spec_visited_int_set(old(sc).visited@).len()
                    ==> sc.sp == old(sc).sp,
                forall|x: u32| #[trigger] spec_bitset_has(old(sc).visited@, x) ==> spec_bitset_has(sc.visited@, x),
                spec_bitset_has(sc.visited@, from),
                spec_bitset_has(sc.visited@, n),
                spec_reader_reaches(reader, from, n),
                forall|i: int| 0 <= i < sc.sp ==> spec_valid_class(#[trigger] sc.stack@[i]),
                forall|i: int| 0 <= i < sc.sp ==> spec_bitset_has(sc.visited@, #[trigger] sc.stack@[i]),
                forall|i: int, j: int| 0 <= i < j < sc.sp ==> sc.stack@[i] != sc.stack@[j],
                forall|x: u32| spec_bitset_has(sc.visited@, x) ==> #[trigger] spec_reader_reaches(reader, from, x),
                forall|x: u32, y: u32|
                    x != n
                        && spec_bitset_has(sc.visited@, x)
                        && !spec_stack_contains(sc.stack@, sc.sp, x)
                        && #[trigger] spec_reader_edge(reader, x, y)
                        ==> spec_bitset_has(sc.visited@, y),
                forall|y: u32|
                    #[trigger] spec_reader_edge(reader, n, y) && spec_word_idx(y) < w as int
                        ==> spec_bitset_has(sc.visited@, y),
                forall|y: u32|
                    spec_valid_class(y)
                        && spec_word_idx(y) == w as int
                        && (orig_bits & #[trigger] spec_bit_mask(y)) != 0u64
                        && (bits & spec_bit_mask(y)) == 0u64
                        ==> spec_bitset_has(sc.visited@, y),
                spec_bitset_has(sc.visited@, _to) ==> spec_stack_contains(sc.stack@, sc.sp, _to),
                !spec_stack_contains(sc.stack@, sc.sp, n),
            decreases bits,
        {
            let b = lowest_set_bit(bits);
            let next_bits = bits & (bits - 1);
            let m = class_from_word_bit(w, b);
            proof {
                let mm = spec_bit_mask(m);
                assert((orig_bits & mm) != 0u64) by (bit_vector)
                    requires
                        (bits & !orig_bits) == 0u64,
                        mm == (1u64 << (b as u64)),
                        (b as u64) < 64u64,
                        (bits & (1u64 << (b as u64))) != 0u64;
                assert(spec_reader_edge(reader, n, m));
            }
            dfs_push_if_unvisited(sc, reader, from, n, m);
            proof {
                assert(next_bits < bits) by (bit_vector)
                    requires bits != 0u64, next_bits == (bits & sub(bits, 1u64));
                assert((next_bits & !orig_bits) == 0u64) by (bit_vector)
                    requires (bits & !orig_bits) == 0u64, next_bits == (bits & sub(bits, 1u64));
                assert forall|k: u64| k < 64u64 implies (
                    (k == b as u64 ==> (next_bits & #[trigger] (1u64 << k)) == 0u64)
                    && (k != b as u64 ==> (next_bits & (1u64 << k)) == (bits & (1u64 << k)))
                ) by {
                    assert((k == b as u64 ==> (next_bits & (1u64 << k)) == 0u64)
                        && (k != b as u64 ==> (next_bits & (1u64 << k)) == (bits & (1u64 << k))))
                        by (bit_vector)
                        requires
                            bits != 0u64,
                            (b as u64) < 64u64,
                            k < 64u64,
                            (bits & (1u64 << (b as u64))) != 0u64,
                            (bits & sub(1u64 << (b as u64), 1u64)) == 0u64,
                            next_bits == (bits & sub(bits, 1u64));
                };
            }
            bits = next_bits;
        }
        proof {
            assert forall|y: u32|
                #[trigger] spec_reader_edge(reader, n, y) && spec_word_idx(y) == w as int
                    implies spec_bitset_has(sc.visited@, y) by {
                assert((0u64 & spec_bit_mask(y)) == 0u64) by (bit_vector);
            };
        }
        w += 1;
    }
}

/// Pure iterative bit-matrix DFS: returns `true` iff `to` is reachable from `from`
/// under the adjacency relation exposed by `reader`.
pub fn dfs_can_reach<R: WordReader>(
    sc: &mut DfsScratch,
    reader: &R,
    from: u32,
    to: u32,
) -> (found: bool)
    ensures
        (!spec_valid_class(from) || !spec_valid_class(to)) ==> !found,
        (spec_valid_class(from) && spec_valid_class(to)) ==> (
            found <==> spec_reader_reaches(reader, from, to)
        ),
{
    if !is_valid_class(from) || !is_valid_class(to) {
        return false;
    }

    let mut wi: usize = 0;
    while wi < WORDS
        invariant
            wi <= WORDS,
            sc.visited@.len() == WORDS,
            sc.stack@.len() == MAX_CLASSES,
            forall|k: int| 0 <= k < wi ==> sc.visited@[k] == 0u64,
        decreases WORDS - wi,
    {
        sc.visited[wi] = 0;
        wi += 1;
    }

    sc.sp = 0;
    let fw = bit_word(from);
    let fm = bit_mask(from);
    sc.stack[0] = from;
    sc.sp = 1;
    sc.visited[fw] = fm;

    proof {
        assert((fm & fm) != 0u64) by (bit_vector) requires fm != 0u64;
        assert(spec_bitset_has(sc.visited@, from));
        assert(sc.stack@[0] == from && 0 < sc.sp);
        assert(spec_stack_contains(sc.stack@, sc.sp, from));
        assert(forall|x: u32| spec_bitset_has(sc.visited@, x) ==> x == from) by {
            assert forall|x: u32| spec_bitset_has(sc.visited@, x) implies x == from by {
                let wx = spec_word_idx(x);
                if wx != fw as int {
                    let m_x = spec_bit_mask(x);
                    assert((0u64 & m_x) == 0u64) by (bit_vector);
                    assert(false);
                }
                assert(wx == fw as int);
                let bx = spec_bit_in_word(x) as u64;
                let bf = spec_bit_in_word(from) as u64;
                assert((fm & (1u64 << bx)) != 0u64 ==> bx == bf) by (bit_vector)
                    requires fm == (1u64 << bf), bf < 64u64, bx < 64u64;
                assert((x as int) - 1 == wx * 64 + (bx as int));
                assert((from as int) - 1 == (fw as int) * 64 + (bf as int));
            };
        };
        let p0 = seq![from];
        assert(spec_reader_path(reader, p0) && p0[0] == from && p0.last() == from);
        assert(spec_reader_reaches(reader, from, from));
        lemma_visited_subset_len(sc.visited@);
    }

    while sc.sp > 0
        invariant
            spec_valid_class(from),
            spec_valid_class(to),
            sc.visited@.len() == WORDS,
            sc.stack@.len() == MAX_CLASSES,
            sc.sp <= MAX_CLASSES,
            spec_bitset_has(sc.visited@, from),
            forall|i: int| 0 <= i < sc.sp ==> spec_valid_class(#[trigger] sc.stack@[i]),
            forall|i: int| 0 <= i < sc.sp ==> spec_bitset_has(sc.visited@, #[trigger] sc.stack@[i]),
            forall|i: int, j: int| 0 <= i < j < sc.sp ==> sc.stack@[i] != sc.stack@[j],
            forall|x: u32| spec_bitset_has(sc.visited@, x) ==> #[trigger] spec_reader_reaches(reader, from, x),
            forall|x: u32, y: u32|
                spec_bitset_has(sc.visited@, x)
                    && !spec_stack_contains(sc.stack@, sc.sp, x)
                    && #[trigger] spec_reader_edge(reader, x, y)
                    ==> spec_bitset_has(sc.visited@, y),
            spec_bitset_has(sc.visited@, to) ==> spec_stack_contains(sc.stack@, sc.sp, to),
        decreases
            MAX_CLASSES - spec_visited_int_set(sc.visited@).len(),
            sc.sp,
    {
        proof {
            lemma_visited_subset_len(sc.visited@);
        }
        sc.sp -= 1;
        let n = sc.stack[sc.sp];
        if n == to {
            return true;
        }
        proof {
            assert(spec_bitset_has(sc.visited@, n));
            assert(spec_reader_reaches(reader, from, n));
            assert(!spec_stack_contains(sc.stack@, sc.sp, n)) by {
                assert forall|i: int| 0 <= i < sc.sp implies sc.stack@[i] != n by {
                    assert(sc.stack@[sc.sp as int] == n);
                };
            };
        }
        dfs_expand_node(sc, reader, from, to, n);
        proof {
            lemma_visited_subset_len(sc.visited@);
        }
    }

    proof {
        assert(!spec_bitset_has(sc.visited@, to));
        assert(!spec_reader_reaches(reader, from, to)) by {
            if spec_reader_reaches(reader, from, to) {
                let path = choose|p: Seq<u32>| #[trigger] spec_reader_path(reader, p) && p[0] == from && p.last() == to;
                lemma_closed_set_reaches_stays_in(reader, sc.visited@, path);
                assert(spec_bitset_has(sc.visited@, to));
            }
        };
    }
    false
}

/// Pure adjacency-matrix representation of lockdep's dependency graph.
pub struct DepGraph {
    pub rows: [[u64; WORDS]; MAX_CLASSES + 1],
}

impl WordReader for DepGraph {
    open spec fn spec_read(&self, n: u32, w: usize) -> u64 {
        self.rows[n as int][w as int]
    }

    fn read(&self, n: u32, w: usize) -> (res: u64) {
        self.rows[n as usize][w]
    }
}

impl DepGraph {
    pub open spec fn spec_edge(&self, u: u32, v: u32) -> bool {
        spec_valid_class(u) && spec_valid_class(v)
            && (self.rows[u as int][spec_word_idx(v)] & spec_bit_mask(v)) != 0u64
    }

    pub open spec fn spec_path(&self, path: Seq<u32>) -> bool {
        path.len() >= 1
            && (forall|i: int| 0 <= i < path.len() ==> spec_valid_class(#[trigger] path[i]))
            && (forall|i: int| 0 <= i < path.len() - 1 ==> self.spec_edge(#[trigger] path[i], path[i + 1]))
    }

    pub open spec fn spec_reaches(&self, from: u32, to: u32) -> bool {
        exists|path: Seq<u32>| #[trigger] self.spec_path(path) && path[0] == from && path.last() == to
    }

    pub open spec fn spec_has_cycle(&self) -> bool {
        exists|path: Seq<u32>| #[trigger] self.spec_path(path) && path.len() >= 2 && path[0] == path.last()
    }

    pub const fn new() -> (g: Self)
        ensures
            forall|u: u32, v: u32| !g.spec_edge(u, v),
            !g.spec_has_cycle(),
    {
        let g = DepGraph {
            rows: [[0; WORDS]; MAX_CLASSES + 1],
        };
        proof {
            assert forall|u: u32, v: u32| !g.spec_edge(u, v) by {
                if spec_valid_class(u) && spec_valid_class(v) {
                    let m = spec_bit_mask(v);
                    assert((0u64 & m) == 0u64) by (bit_vector);
                }
            };
            if g.spec_has_cycle() {
                let c = choose|c: Seq<u32>| #[trigger] g.spec_path(c) && c.len() >= 2 && c[0] == c.last();
                assert(g.spec_edge(c[0], c[1]));
            }
        }
        g
    }

    pub fn has_edge(&self, u: u32, v: u32) -> (ok: bool)
        ensures
            ok == self.spec_edge(u, v),
    {
        if !is_valid_class(u) || !is_valid_class(v) {
            return false;
        }
        let w = bit_word(v);
        let m = bit_mask(v);
        (self.rows[u as usize][w] & m) != 0
    }

    pub fn add_edge(&mut self, u: u32, v: u32)
        requires
            spec_valid_class(u),
            spec_valid_class(v),
        ensures
            forall|x: u32, y: u32|
                final(self).spec_edge(x, y) <==> (old(self).spec_edge(x, y) || (x == u && y == v)),
    {
        let w = bit_word(v);
        let m = bit_mask(v);
        let old_word = self.rows[u as usize][w];
        self.rows[u as usize][w] = old_word | m;
        proof {
            assert forall|x: u32, y: u32|
                final(self).spec_edge(x, y) <==> (old(self).spec_edge(x, y) || (x == u && y == v)) by {
                if x == u && spec_valid_class(y) && spec_word_idx(y) == w as int {
                    let bm = spec_bit_mask(y);
                    let by = spec_bit_in_word(y) as u64;
                    let bv = spec_bit_in_word(v) as u64;
                    assert(((old_word | m) & bm) != 0u64 <==> ((old_word & bm) != 0u64 || by == bv))
                        by (bit_vector)
                        requires
                            m == (1u64 << bv),
                            bm == (1u64 << by),
                            bv < 64u64,
                            by < 64u64;
                }
            };
        }
    }

    pub fn can_reach(&self, from: u32, to: u32, sc: &mut DfsScratch) -> (found: bool)
        ensures
            (!spec_valid_class(from) || !spec_valid_class(to)) ==> !found,
            (spec_valid_class(from) && spec_valid_class(to)) ==> (found <==> self.spec_reaches(from, to)),
    {
        let found = dfs_can_reach(sc, self, from, to);
        proof {
            if spec_valid_class(from) && spec_valid_class(to) {
                if found {
                    let p = choose|p: Seq<u32>| #[trigger] spec_reader_path(self, p) && p[0] == from && p.last() == to;
                    assert(self.spec_path(p)) by {
                        assert forall|i: int| 0 <= i < p.len() - 1 implies self.spec_edge(#[trigger] p[i], p[i + 1]) by {
                            assert(spec_reader_edge(self, p[i], p[i + 1]));
                        };
                    };
                } else {
                    if self.spec_reaches(from, to) {
                        let p = choose|p: Seq<u32>| #[trigger] self.spec_path(p) && p[0] == from && p.last() == to;
                        assert(spec_reader_path(self, p)) by {
                            assert forall|i: int| 0 <= i < p.len() - 1 implies spec_reader_edge(self, #[trigger] p[i], p[i + 1]) by {
                                assert(self.spec_edge(p[i], p[i + 1]));
                            };
                        };
                        assert(spec_reader_reaches(self, from, to));
                    }
                }
            }
        }
        found
    }

    /// Check whether adding edge `u -> v` would close a cycle.
    pub fn creates_cycle(&self, u: u32, v: u32, sc: &mut DfsScratch) -> (cycle: bool)
        requires
            spec_valid_class(u),
            spec_valid_class(v),
        ensures
            cycle <==> self.spec_reaches(v, u),
    {
        self.can_reach(v, u, sc)
    }
}

// Own Z3 instance: alone this needs rlimit 2-3 on macOS and Linux x86_64, but
// after the rest of the module's queries in a shared instance it exceeded the
// default 10 on Linux x86_64 (CI run 48888980102).
#[verifier::spinoff_prover]
proof fn lemma_abs_cycle_iff_reaches(
    valid: spec_fn(u32) -> bool,
    edge0: spec_fn(u32, u32) -> bool,
    edge1: spec_fn(u32, u32) -> bool,
    u: u32,
    v: u32,
)
    requires
        valid(u),
        valid(v),
        !spec_abs_has_cycle(valid, edge0),
        forall|x: u32, y: u32| #[trigger] edge1(x, y) <==> (edge0(x, y) || (x == u && y == v)),
    ensures
        spec_abs_has_cycle(valid, edge1) <==> spec_abs_reaches(valid, edge0, v, u),
{
    if spec_abs_reaches(valid, edge0, v, u) {
        let p = choose|p: Seq<u32>| #[trigger] spec_abs_path(valid, edge0, p) && p[0] == v && p.last() == u;
        let c = seq![u].add(p);
        assert(spec_abs_path(valid, edge1, c)) by {
            assert forall|i: int| 0 <= i < c.len() - 1 implies edge1(#[trigger] c[i], c[i + 1]) by {
                if i == 0 {
                    assert(c[0] == u && c[1] == v);
                } else {
                    assert(c[i] == p[i - 1] && c[i + 1] == p[i]);
                    assert(edge0(p[i - 1], p[i]));
                }
            };
        };
        assert(c.len() >= 2 && c[0] == u && c.last() == u);
        assert(spec_abs_has_cycle(valid, edge1));
    }
    if spec_abs_has_cycle(valid, edge1) {
        let c = choose|c: Seq<u32>| #[trigger] spec_abs_path(valid, edge1, c) && c.len() >= 2 && c[0] == c.last();
        assert(exists|k: int| 0 <= k < c.len() - 1 && #[trigger] c[k] == u && c[k + 1] == v) by {
            if !exists|k: int| 0 <= k < c.len() - 1 && #[trigger] c[k] == u && c[k + 1] == v {
                assert(spec_abs_path(valid, edge0, c)) by {
                    assert forall|i: int| 0 <= i < c.len() - 1 implies edge0(#[trigger] c[i], c[i + 1]) by {
                        assert(edge1(c[i], c[i + 1]));
                    };
                };
                assert(spec_abs_has_cycle(valid, edge0));
            }
        };
        let k = choose|k: int| 0 <= k < c.len() - 1 && #[trigger] c[k] == u && c[k + 1] == v;
        let rot = c.subrange(k + 1, c.len() as int).add(c.subrange(1, k + 1));
        assert(rot.len() == c.len() - 1);
        assert(rot[0] == v);
        assert(rot.last() == u);
        assert(spec_abs_path(valid, edge1, rot)) by {
            assert forall|i: int| 0 <= i < rot.len() - 1 implies edge1(#[trigger] rot[i], rot[i + 1]) by {
                let tail_len = c.len() - 1 - k;
                if i + 1 < tail_len {
                    assert(rot[i] == c[k + 1 + i] && rot[i + 1] == c[k + 2 + i]);
                } else if i + 1 == tail_len {
                    assert(rot[i] == c.last() && c.last() == c[0] && rot[i + 1] == c[1]);
                } else {
                    let j = i - tail_len + 1;
                    assert(rot[i] == c[j] && rot[i + 1] == c[j + 1]);
                }
            };
        };
        let first_u = lemma_first_occurrence(rot, u);
        let p = rot.subrange(0, first_u + 1);
        assert(spec_abs_path(valid, edge0, p)) by {
            assert forall|i: int| 0 <= i < p.len() - 1 implies edge0(#[trigger] p[i], p[i + 1]) by {
                assert(p[i] == rot[i] && rot[i] != u);
                assert(edge1(rot[i], rot[i + 1]));
            };
        };
        if u != v {
            assert(p[0] == v && p.last() == u);
            assert(spec_abs_reaches(valid, edge0, v, u));
        } else {
            let p_self = seq![v];
            assert(spec_abs_path(valid, edge0, p_self) && p_self[0] == v && p_self.last() == u);
            assert(spec_abs_reaches(valid, edge0, v, u));
        }
    }
}

/// Core graph acyclicity theorem: if `g0` has no cycles, then adding edge `u -> v`
/// produces a cycle in `g1` if and only if `u` is already reachable from `v` in `g0`.
pub proof fn lemma_add_edge_creates_cycle_iff_reaches(
    g0: &DepGraph,
    g1: &DepGraph,
    u: u32,
    v: u32,
)
    requires
        spec_valid_class(u),
        spec_valid_class(v),
        !g0.spec_has_cycle(),
        forall|x: u32, y: u32| g1.spec_edge(x, y) <==> (g0.spec_edge(x, y) || (x == u && y == v)),
    ensures
        g1.spec_has_cycle() <==> g0.spec_reaches(v, u),
{
    let valid = |x: u32| spec_valid_class(x);
    let edge0 = |x: u32, y: u32| g0.spec_edge(x, y);
    let edge1 = |x: u32, y: u32| g1.spec_edge(x, y);
    assert(forall|p: Seq<u32>| #[trigger] g0.spec_path(p) <==> #[trigger] spec_abs_path(valid, edge0, p)) by {
        assert forall|p: Seq<u32>| #[trigger] g0.spec_path(p) <==> spec_abs_path(valid, edge0, p) by {
            assert forall|i: int| 0 <= i < p.len() - 1
                implies g0.spec_edge(#[trigger] p[i], p[i + 1]) <==> edge0(p[i], p[i + 1]) by {};
        };
    };
    assert(forall|p: Seq<u32>| #[trigger] g1.spec_path(p) <==> #[trigger] spec_abs_path(valid, edge1, p)) by {
        assert forall|p: Seq<u32>| #[trigger] g1.spec_path(p) <==> spec_abs_path(valid, edge1, p) by {
            assert forall|i: int| 0 <= i < p.len() - 1
                implies g1.spec_edge(#[trigger] p[i], p[i + 1]) <==> edge1(p[i], p[i + 1]) by {};
        };
    };
    assert(!spec_abs_has_cycle(valid, edge0)) by {
        if spec_abs_has_cycle(valid, edge0) {
            let c = choose|c: Seq<u32>| #[trigger] spec_abs_path(valid, edge0, c) && c.len() >= 2 && c[0] == c.last();
            assert(g0.spec_path(c));
        }
    };
    lemma_abs_cycle_iff_reaches(valid, edge0, edge1, u, v);
    assert(g1.spec_has_cycle() <==> spec_abs_has_cycle(valid, edge1)) by {
        if g1.spec_has_cycle() {
            let c = choose|c: Seq<u32>| #[trigger] g1.spec_path(c) && c.len() >= 2 && c[0] == c.last();
            assert(spec_abs_path(valid, edge1, c));
        }
        if spec_abs_has_cycle(valid, edge1) {
            let c = choose|c: Seq<u32>| #[trigger] spec_abs_path(valid, edge1, c) && c.len() >= 2 && c[0] == c.last();
            assert(g1.spec_path(c));
        }
    };
    assert(g0.spec_reaches(v, u) <==> spec_abs_reaches(valid, edge0, v, u)) by {
        if g0.spec_reaches(v, u) {
            let p = choose|p: Seq<u32>| #[trigger] g0.spec_path(p) && p[0] == v && p.last() == u;
            assert(spec_abs_path(valid, edge0, p));
        }
        if spec_abs_reaches(valid, edge0, v, u) {
            let p = choose|p: Seq<u32>| #[trigger] spec_abs_path(valid, edge0, p) && p[0] == v && p.last() == u;
            assert(g0.spec_path(p));
        }
    };
}

proof fn lemma_first_occurrence(s: Seq<u32>, target: u32) -> (idx: int)
    requires
        s.len() >= 1,
        s.last() == target,
    ensures
        0 <= idx < s.len(),
        s[idx] == target,
        forall|j: int| 0 <= j < idx ==> s[j] != target,
    decreases s.len(),
{
    if s[0] == target {
        0
    } else {
        let sub = s.subrange(1, s.len() as int);
        let sub_idx = lemma_first_occurrence(sub, target);
        assert forall|j: int| 0 <= j < 1 + sub_idx implies s[j] != target by {
            if j > 0 {
                assert(s[j] == sub[j - 1]);
            }
        };
        1 + sub_idx
    }
}

use crate::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, HookOp};
    #[cfg(not(verus_keep_ghost))]
    use crate::vshim::{PCell, PointsTo};
    #[cfg(verus_keep_ghost)]
    use vstd::cell::pcell::{PCell, PointsTo};

    struct GraphData {
        pub state: GraphState,
        pub names: [&'static str; MAX_CLASSES + 1],
    }

    impl GraphData {
        spec fn wf(&self) -> bool {
            self.state.wf() && self.names@.len() == MAX_CLASSES + 1
        }

        const fn new() -> (d: Self)
            ensures
                d.wf(),
        {
            GraphData {
                state: GraphState::new(),
                names: ["?"; MAX_CLASSES + 1],
            }
        }

        fn set_name(&mut self, id: u32, name: &'static str)
            requires
                old(self).wf(),
                spec_valid_class(id),
            ensures
                final(self).wf(),
        {
            self.names[id as usize] = name;
        }
    }

    struct_with_invariants! {
        struct GraphLock {
            locked: AtomicBool<_, Option<PointsTo<GraphData>>, _>,
            data: PCell<GraphData>,
        }

        #[verifier::type_invariant]
        closed spec fn wf(&self) -> bool {
            invariant on locked with (data) is (v: bool, g: Option<PointsTo<GraphData>>) {
                match g {
                    Some(p) => !v && p.id() == data.id() && p.value().wf(),
                    None => v,
                }
            }
        }
    }

    impl GraphLock {
        const fn new() -> (g: Self) {
            let (data, Tracked(perm)) = PCell::new(GraphData::new());
            GraphLock {
                locked: AtomicBool::new(Ghost(data), false, Tracked(Some(perm))),
                data,
            }
        }

        #[verifier::exec_allows_no_decreases_clause]
        fn acquire(&self) -> (res: (usize, Tracked<PointsTo<GraphData>>))
            ensures
                res.1@.id() == self.data.id(),
                res.1@.value().wf(),
        {
            proof { use_type_invariant(self); }
            let flags = hooks::call_op(HookOp::IrqSave);
            loop
                invariant
                    self.wf(),
            {
                let tracked mut out: Option<PointsTo<GraphData>> = None;
                let res = atomic_with_ghost!(
                    &self.locked => compare_exchange_weak(false, true);
                    update prev -> next_v;
                    returning ret;
                    ghost g => {
                        if ret.is_ok() {
                            if let Some(p) = g {
                                g = None;
                                out = Some(p);
                            }
                        }
                    }
                );
                if res.is_ok() {
                    return (flags, Tracked(out.tracked_unwrap()));
                }
                #[cfg(not(verus_keep_ghost))]
                core::hint::spin_loop();
            }
        }

        fn release(&self, flags: usize, _perm: Tracked<PointsTo<GraphData>>)
            requires
                _perm@.id() == self.data.id(),
                _perm@.value().wf(),
        {
            proof { use_type_invariant(self); }
            let tracked p = _perm.get();
            atomic_with_ghost!(&self.locked => store(false); ghost g => { g = Some(p); });
            let _ = hooks::call_op(HookOp::IrqRestore { flags });
        }

        #[cfg_attr(not(verus_keep_ghost), inline(always))]
        fn alloc_class(&self, c: &'static LockClass) -> (id: Option<u32>) {
            let id = c.id.load_relaxed();
            if id != 0 {
                return Some(id);
            }
            self.alloc_class_slow(c)
        }

        #[cfg_attr(not(verus_keep_ghost), inline(never))]
        fn alloc_class_slow(&self, c: &'static LockClass) -> (id: Option<u32>) {
            let (flags, _perm) = self.acquire();
            let cur = c.id.load();
            if cur != 0 {
                self.release(flags, _perm);
                return Some(cur);
            }
            let cur_next = NEXT_ID.load();
            if cur_next == 0 {
                self.release(flags, _perm);
                return None;
            }
            let allocated = match try_alloc_class_id(cur_next) {
                Some((new_id, new_next)) => {
                    NEXT_ID.store(new_next);
                    let tracked mut p = _perm.get();
                    {
                        let gd = self.data.borrow_mut(Tracked(&mut p));
                        gd.set_name(new_id, c.name);
                    }
                    c.id.store(new_id);
                    self.release(flags, Tracked(p));
                    Some(new_id)
                }
                None => {
                    self.release(flags, _perm);
                    None
                }
            };
            allocated
        }

        fn try_add_edge(&self, deps: &DepMatrix, held_class: u32, new_class: u32) -> (cycle_held: Option<&'static str>) {
            let (flags, _perm) = self.acquire();
            let tracked mut p = _perm.get();
            let res = {
                let gd = self.data.borrow_mut(Tracked(&mut p));
                let cycle = gd.state.try_add_edge_acyclic(deps, held_class, new_class);
                if cycle {
                    let held_name = if is_valid_class(held_class) {
                        gd.names[held_class as usize]
                    } else {
                        "?"
                    };
                    Some(held_name)
                } else {
                    None
                }
            };
            self.release(flags, Tracked(p));
            res
        }

        fn class_name(&self, id: u32) -> (name: &'static str) {
            if !is_valid_class(id) {
                return "";
            }
            let (flags, _perm) = self.acquire();
            let tracked p = _perm.get();
            let nm = {
                let gd = self.data.borrow(Tracked(&p));
                gd.names[id as usize]
            };
            self.release(flags, Tracked(p));
            nm
        }

        fn bad_unlock_names(&self, held: &HeldLocks, limit: usize) -> (out: [(&'static str, usize); 4])
            requires
                limit <= MAX_HELD,
                held.held@.len() == MAX_HELD,
        {
            let (flags, _perm) = self.acquire();
            let tracked p = _perm.get();
            let mut h0: (&'static str, usize) = ("", 0usize);
            let mut h1: (&'static str, usize) = ("", 0usize);
            let mut h2: (&'static str, usize) = ("", 0usize);
            let mut h3: (&'static str, usize) = ("", 0usize);
            {
                let gd = self.data.borrow(Tracked(&p));
                let mut k: usize = 0;
                while k < 4 && k < limit
                    invariant
                        limit <= MAX_HELD,
                        held.held@.len() == MAX_HELD,
                        gd.wf(),
                        k <= 4,
                        k <= limit,
                    decreases 4 - k,
                {
                    let idx = limit - 1 - k;
                    let entry = held.held[idx];
                    let nm = if is_valid_class(entry.class) {
                        gd.names[entry.class as usize]
                    } else {
                        "?"
                    };
                    if k == 0 {
                        h0 = (nm, entry.instance);
                    } else if k == 1 {
                        h1 = (nm, entry.instance);
                    } else if k == 2 {
                        h2 = (nm, entry.instance);
                    } else {
                        h3 = (nm, entry.instance);
                    }
                    k += 1;
                }
            }
            self.release(flags, Tracked(p));
            [h0, h1, h2, h3]
        }
    }

    struct_with_invariants! {
        pub struct DepWord {
            val: AtomicU64<_, (), _>,
        }

        #[verifier::type_invariant]
        pub closed spec fn wf(&self) -> bool {
            invariant on val is (v: u64, g: ()) { true }
        }
    }

    impl DepWord {
        pub const fn new() -> (w: Self) {
            DepWord { val: AtomicU64::new(Ghost(()), 0, Tracked(())) }
        }

        #[cfg_attr(not(verus_keep_ghost), inline(always))]
        pub fn load(&self) -> (v: u64) {
            proof { use_type_invariant(self); }
            atomic_with_ghost!(&self.val => load(); ghost g => {})
        }

        #[cfg_attr(not(verus_keep_ghost), inline(always))]
        pub fn load_relaxed(&self) -> (v: u64) {
            proof { use_type_invariant(self); }
            #[cfg(verus_keep_ghost)]
            {
                atomic_with_ghost!(&self.val => load(); ghost g => {})
            }
            #[cfg(not(verus_keep_ghost))]
            {
                self.val.inner.load(core::sync::atomic::Ordering::Relaxed)
            }
        }

        #[cfg_attr(not(verus_keep_ghost), inline)]
        pub fn fetch_or(&self, mask: u64) {
            proof { use_type_invariant(self); }
            let _ = atomic_with_ghost!(&self.val => fetch_or(mask); ghost g => {});
        }
    }

pub struct DepRow {
    words: [DepWord; WORDS],
}

impl DepRow {
    pub const fn new() -> (r: Self) {
        DepRow {
            words: [
                DepWord::new(), DepWord::new(), DepWord::new(), DepWord::new(),
                DepWord::new(), DepWord::new(), DepWord::new(), DepWord::new(),
            ],
        }
    }
}

pub struct DepBlock16 {
    rows: [DepRow; 16],
}

impl DepBlock16 {
    pub const fn new() -> (b: Self) {
        DepBlock16 {
            rows: [
                DepRow::new(), DepRow::new(), DepRow::new(), DepRow::new(),
                DepRow::new(), DepRow::new(), DepRow::new(), DepRow::new(),
                DepRow::new(), DepRow::new(), DepRow::new(), DepRow::new(),
                DepRow::new(), DepRow::new(), DepRow::new(), DepRow::new(),
            ],
        }
    }
}

/// Lockless atomic dependency bit-matrix backing `DEPS`.
pub struct DepMatrix {
    blocks: [DepBlock16; 32],
    extra: DepRow,
}

impl DepMatrix {
    pub const fn new() -> (m: Self) {
        DepMatrix {
            blocks: [
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
                DepBlock16::new(), DepBlock16::new(), DepBlock16::new(), DepBlock16::new(),
            ],
            extra: DepRow::new(),
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn word_ref(&self, u: u32, w: usize) -> (dw: &DepWord)
        requires
            spec_valid_class(u),
            w < WORDS,
    {
        let ui = u as usize;
        if ui < 512 {
            &self.blocks[ui / 16].rows[ui % 16].words[w]
        } else {
            &self.extra.words[w]
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn load_dep_word(&self, u: u32, w: usize) -> (bits: u64)
        requires
            spec_valid_class(u),
            w < WORDS,
    {
        self.word_ref(u, w).load_relaxed()
    }

    #[cfg_attr(not(verus_keep_ghost), inline)]
    pub fn has_edge(&self, a: u32, b: u32) -> (ok: bool) {
        if !is_valid_class(a) || !is_valid_class(b) {
            return false;
        }
        (self.load_dep_word(a, bit_word(b)) & bit_mask(b)) != 0
    }

    pub fn set_edge(&self, a: u32, b: u32)
        requires
            spec_valid_class(a),
            spec_valid_class(b),
    {
        self.word_ref(a, bit_word(b)).fetch_or(bit_mask(b));
    }

    pub fn count_edges(&self) -> (total: u32) {
        let mut total: u32 = 0;
        let mut bi: usize = 0;
        while bi < 32
            invariant
                bi <= 32,
            decreases 32 - bi,
        {
            let mut ri: usize = 0;
            while ri < 16
                invariant
                    bi < 32,
                    ri <= 16,
                decreases 16 - ri,
            {
                let mut wi: usize = 0;
                while wi < WORDS
                    invariant
                        bi < 32,
                        ri < 16,
                        wi <= WORDS,
                    decreases WORDS - wi,
                {
                    let c = self.blocks[bi].rows[ri].words[wi].load().count_ones();
                    total = total.saturating_add(c);
                    wi += 1;
                }
                ri += 1;
            }
            bi += 1;
        }
        let mut wi: usize = 0;
        while wi < WORDS
            invariant
                wi <= WORDS,
            decreases WORDS - wi,
        {
            let c = self.extra.words[wi].load().count_ones();
            total = total.saturating_add(c);
            wi += 1;
        }
        total
    }
}

/// Verified lock-protected dependency graph state proving acyclicity on every live edge.
pub struct GraphState {
    pub graph: DepGraph,
    pub scratch: DfsScratch,
}

impl GraphState {
    pub open spec fn spec_acyclic(&self) -> bool {
        !self.graph.spec_has_cycle()
    }

    pub open spec fn wf(&self) -> bool {
        self.spec_acyclic()
            && self.scratch.visited@.len() == WORDS
            && self.scratch.stack@.len() == MAX_CLASSES
    }

    pub const fn new() -> (s: Self)
        ensures
            s.wf(),
            s.spec_acyclic(),
    {
        GraphState {
            graph: DepGraph::new(),
            scratch: DfsScratch::new(),
        }
    }

    pub fn reaches(&mut self, from: u32, to: u32) -> (found: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).graph == old(self).graph,
            (!spec_valid_class(from) || !spec_valid_class(to)) ==> !found,
            (spec_valid_class(from) && spec_valid_class(to)) ==> (found <==> old(self).graph.spec_reaches(from, to)),
    {
        self.graph.can_reach(from, to, &mut self.scratch)
    }

    /// Check whether adding `held_class -> new_class` would close a cycle; if not,
    /// record it in both `self.graph` and `deps`, preserving `spec_acyclic()`.
    pub fn try_add_edge_acyclic(&mut self, deps: &DepMatrix, held_class: u32, new_class: u32) -> (cycle: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).spec_acyclic(),
            (spec_valid_class(held_class) && spec_valid_class(new_class)) ==> (
                (cycle <==> old(self).graph.spec_reaches(new_class, held_class))
                && (!cycle ==> forall|x: u32, y: u32|
                    final(self).graph.spec_edge(x, y) <==> (old(self).graph.spec_edge(x, y) || (x == held_class && y == new_class)))
                && (cycle ==> final(self).graph == old(self).graph)
            ),
            (!spec_valid_class(held_class) || !spec_valid_class(new_class)) ==> (
                !cycle && final(self).graph == old(self).graph
            ),
    {
        if !is_valid_class(held_class) || !is_valid_class(new_class) {
            return false;
        }
        let cycle = self.graph.creates_cycle(held_class, new_class, &mut self.scratch);
        if !cycle {
            let ghost g0 = self.graph;
            self.graph.add_edge(held_class, new_class);
            proof {
                lemma_add_edge_creates_cycle_iff_reaches(&g0, &self.graph, held_class, new_class);
            }
            deps.set_edge(held_class, new_class);
        }
        cycle
    }
}

/// A lock class: every lock declared with one `static LockClass` shares it.
pub struct LockClass {
    pub name: &'static str,
    id: AtomicU32Cell,
}

impl LockClass {
    pub const fn new(name: &'static str) -> (c: LockClass) {
        LockClass { name, id: AtomicU32Cell::new(0) }
    }
}

#[derive(Debug)]
pub enum Report {
    /// Taking `new` while holding `held` closes a cycle: somewhere, `new`
    /// was taken before `held`.
    CircularDependency { held: &'static str, new: &'static str },
    RecursiveLocking { class: &'static str, at: &'static str },
    BadUnlock { class: &'static str, instance: usize, held: [(&'static str, usize); 4], n: usize },
    SleepingInAtomic { what: &'static str, spinlocks_held: usize, at: &'static str },
    TooManyClasses,
}

exec static NEXT_ID: AtomicU32Cell = AtomicU32Cell::new(1);
/// DEPS[a] has bit `(b - 1)` set when a lock of class a was held while class b was taken.
exec static DEPS: DepMatrix = DepMatrix::new();
exec static GRAPH_LOCK: GraphLock = GraphLock::new();
exec static ENABLED: AtomicBoolCell = AtomicBoolCell::new(true);
exec static REPORTS: AtomicU32Cell = AtomicU32Cell::new(0);

fn report(r: &Report) {
    let _ = REPORTS.fetch_add(1);
    hooks::report(r);
}

/// Called with every acquisition, before the lock is taken -- so a report
/// comes out even when the acquisition would deadlock.
#[cfg_attr(not(verus_keep_ghost), track_caller)]
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn acquire(c: &'static LockClass, kind: Kind, instance: usize) {
    acquire_inner(c, kind, instance, true);
}

/// Record a non-blocking `trylock` acquisition that succeeded (never calls
/// `might_sleep()` and permits recursive read locks on the same `RwSem`).
#[cfg_attr(not(verus_keep_ghost), track_caller)]
#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn acquire_trylock(c: &'static LockClass, kind: Kind, instance: usize) {
    acquire_inner(c, kind, instance, false);
}

#[cfg_attr(not(verus_keep_ghost), track_caller)]
#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn check_held_deps(c: &'static LockClass, kind: Kind, instance: usize, new: u32) {
    let mut classes = [0u32; 8];
    let fast_n = hooks::held_classes_fast(&mut classes);
    if fast_n <= 8 {
        let mut recursive = false;
        let mut k: usize = 0;
        while k < fast_n
            invariant
                k <= fast_n <= 8,
            decreases fast_n - k,
        {
            if classes[k] == new {
                recursive = true;
                break;
            }
            k += 1;
        }
        if !recursive {
            let mut i: usize = 0;
            while i < fast_n
                invariant
                    i <= fast_n <= 8,
                decreases fast_n - i,
            {
                let hc = classes[i];
                if !DEPS.has_edge(hc, new) {
                    if let Some(held_name) = GRAPH_LOCK.try_add_edge(&DEPS, hc, new) {
                        report(&Report::CircularDependency { held: held_name, new: c.name });
                    }
                }
                i += 1;
            }
            return;
        }
    }
    let mut held = HeldLocks::new();
    if !hooks::held_snapshot(&mut held) {
        return;
    }
    let limit = if held.n <= MAX_HELD { held.n } else { MAX_HELD };
    let mut i: usize = 0;
    while i < limit
        invariant
            limit <= MAX_HELD,
            held.held@.len() == MAX_HELD,
            i <= limit,
        decreases limit - i,
    {
        let h = held.held[i];
        if h.class == new {
            if matches!(kind, Kind::RwRead) && matches!(h.kind, Kind::RwRead) && h.instance == instance {
                i += 1;
                continue;
            }
            report(&Report::RecursiveLocking { class: c.name, at: c.name });
            i += 1;
            continue;
        }
        if !DEPS.has_edge(h.class, new) {
            if let Some(held_name) = GRAPH_LOCK.try_add_edge(&DEPS, h.class, new) {
                report(&Report::CircularDependency { held: held_name, new: c.name });
            }
        }
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), track_caller)]
#[cfg_attr(not(verus_keep_ghost), inline)]
fn acquire_inner(c: &'static LockClass, kind: Kind, instance: usize, can_sleep: bool) {
    if !ENABLED.load_relaxed() {
        return;
    }
    let new = match GRAPH_LOCK.alloc_class(c) {
        Some(id) => id,
        None => {
            ENABLED.store(false);
            report(&Report::TooManyClasses);
            return;
        }
    };
    if can_sleep && matches!(kind, Kind::Mutex | Kind::RwRead) {
        might_sleep("mutex_lock");
    }
    let push_res = if is_valid_class(new) {
        hooks::call_op(HookOp::HeldPushIfEmpty { class: new, kind, instance })
    } else {
        hooks::call_op(HookOp::HeldCount)
    };
    if push_res == 0 || push_res == usize::MAX {
        return;
    }
    check_held_deps(c, kind, instance, new);
    if is_valid_class(new) {
        let _ = hooks::call_op(HookOp::HeldPush { class: new, kind, instance });
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn report_bad_unlock(c: &'static LockClass, instance: usize) {
    let mut held = HeldLocks::new();
    if hooks::held_snapshot(&mut held) {
        let limit = if held.n <= MAX_HELD { held.n } else { MAX_HELD };
        let h = GRAPH_LOCK.bad_unlock_names(&held, limit);
        report(&Report::BadUnlock { class: c.name, instance, held: h, n: held.n });
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn release(c: &'static LockClass, instance: usize) {
    if !ENABLED.load_relaxed() {
        return;
    }
    let id = c.id.load_relaxed();
    // Innermost first; out-of-order release is legal.
    let pop_res = hooks::call_op(HookOp::HeldPopMatching { class: id, instance });
    if pop_res == 0 {
        report_bad_unlock(c, instance);
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(never))]
fn enter_slow_deps(c: &'static LockClass, kind: Kind, instance: usize, new: u32) {
    check_held_deps(c, kind, instance, new);
    if is_valid_class(new) {
        let _ = hooks::call_op(HookOp::HeldPush { class: new, kind, instance });
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn active_class_id(c: &'static LockClass) -> (id: u32) {
    if !ENABLED.load_relaxed() {
        return 0;
    }
    match GRAPH_LOCK.alloc_class(c) {
        Some(id) => id,
        None => {
            ENABLED.store(false);
            report(&Report::TooManyClasses);
            0
        }
    }
}

/// Non-generic fused `spin_lock_irqsave` enter: masks IRQs, disables preemption,
/// and records lockdep acquisition in one hook call on the unnested fast path.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn spin_irq_enter(c: &'static LockClass, id_slot: &AtomicU64Cell) -> (flags: usize) {
    let cid = active_class_id(c);
    let lid = if cid != 0 { hooks::lock_id_of(id_slot) } else { 0 };
    let res = hooks::call_op(HookOp::SpinIrqEnter { class: cid, instance: lid });
    if (res & 0x1_0000usize) != 0 && cid != 0 {
        enter_slow_deps(c, Kind::Spin, lid, cid);
    }
    res & 0xffffusize
}

/// Non-generic fused `spin_unlock_irqrestore` exit: releases lockdep entry,
/// restores preemption + IRQs in one hook call.
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn spin_irq_exit(c: &'static LockClass, id_slot: &AtomicU64Cell, flags: usize) {
    let cid = if ENABLED.load_relaxed() { c.id.load_relaxed() } else { 0 };
    let lid = if cid != 0 { hooks::lock_id_of(id_slot) } else { 0 };
    let res = hooks::call_op(HookOp::SpinIrqExit { class: cid, instance: lid, flags });
    if cid != 0 && res == 0 {
        report_bad_unlock(c, lid);
    }
}

/// Non-generic fused `spin_lock` enter (preempt_disable + lockdep).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn spin_enter(c: &'static LockClass, id_slot: &AtomicU64Cell) {
    let cid = active_class_id(c);
    let lid = if cid != 0 { hooks::lock_id_of(id_slot) } else { 0 };
    let res = hooks::call_op(HookOp::SpinEnter { class: cid, instance: lid });
    if res != 0 && cid != 0 {
        enter_slow_deps(c, Kind::Spin, lid, cid);
    }
}

/// Non-generic fused `spin_unlock` exit (lockdep + preempt_enable).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn spin_exit(c: &'static LockClass, id_slot: &AtomicU64Cell) {
    let cid = if ENABLED.load_relaxed() { c.id.load_relaxed() } else { 0 };
    let lid = if cid != 0 { hooks::lock_id_of(id_slot) } else { 0 };
    let res = hooks::call_op(HookOp::SpinExit { class: cid, instance: lid });
    if cid != 0 && res == 0 {
        report_bad_unlock(c, lid);
    }
}

/// Non-generic fused `mutex_lock` enter (might_sleep + lockdep).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn mutex_enter(c: &'static LockClass, id_slot: &AtomicU64Cell) {
    let cid = active_class_id(c);
    if cid == 0 {
        return;
    }
    let lid = hooks::lock_id_of(id_slot);
    let res = hooks::call_op(HookOp::MutexEnter { class: cid, instance: lid });
    if (res & 2usize) != 0 {
        let spins = res >> 8;
        report(&Report::SleepingInAtomic { what: "mutex_lock", spinlocks_held: spins, at: c.name });
    }
    if (res & 1usize) != 0 {
        enter_slow_deps(c, Kind::Mutex, lid, cid);
    }
}

/// Non-generic fused `mutex_unlock` exit (lockdep pop without redundant DAIF ops).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn mutex_exit(c: &'static LockClass, id_slot: &AtomicU64Cell) {
    if !ENABLED.load_relaxed() {
        return;
    }
    let cid = c.id.load_relaxed();
    let lid = hooks::lock_id_of(id_slot);
    let res = hooks::call_op(HookOp::MutexExit { class: cid, instance: lid });
    if res == 0 {
        report_bad_unlock(c, lid);
    }
}

/// Fast-path `rwsem::read` lockdep enter (zero work when lockdep is disabled).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn rwread_enter(c: &'static LockClass, id_slot: &AtomicU64Cell) {
    if !ENABLED.load_relaxed() {
        return;
    }
    let lid = hooks::lock_id_of(id_slot);
    acquire(c, Kind::RwRead, lid);
}

/// Fast-path `rwsem::read` lockdep exit (zero work when lockdep is disabled).
#[cfg_attr(not(verus_keep_ghost), inline)]
pub(crate) fn rwread_exit(c: &'static LockClass, id_slot: &AtomicU64Cell) {
    if !ENABLED.load_relaxed() {
        return;
    }
    let lid = hooks::lock_id_of(id_slot);
    release(c, lid);
}

/// `might_sleep()`: report a sleep attempted while a spinlock is held or
/// preemption is off. The spinlock count comes from the held-lock stack, so
/// the report can say how many.
#[cfg_attr(not(verus_keep_ghost), track_caller)]
pub fn might_sleep(what: &'static str) {
    let spins = hooks::call_op(HookOp::HeldSpinlocks);
    let in_atom = hooks::call_op(HookOp::InAtomic) != 0;
    if spins > 0 || in_atom {
        report(&Report::SleepingInAtomic { what, spinlocks_held: spins, at: what });
    }
}

/// How many classes exist, for the boot log.
pub fn classes() -> (cnt: u32) {
    class_count_from_next(NEXT_ID.load())
}

/// How many dependency edges have been recorded.
pub fn edges() -> (cnt: u32) {
    DEPS.count_edges()
}

/// Total lockdep reports emitted since boot.
pub fn reports() -> (cnt: u32) {
    REPORTS.load()
}

/// Per-class lock statistics row (`acq`, `contend`, wait/hold cumulative + max ns).
pub struct LockStatClass {
    pub acq: AtomicU64Cell,
    pub contend: AtomicU64Cell,
    pub wait_ns: AtomicU64Cell,
    pub max_wait_ns: AtomicU64Cell,
    pub hold_ns: AtomicU64Cell,
    pub max_hold_ns: AtomicU64Cell,
}

impl LockStatClass {
    pub const fn new() -> (c: Self) {
        LockStatClass {
            acq: AtomicU64Cell::new(0),
            contend: AtomicU64Cell::new(0),
            wait_ns: AtomicU64Cell::new(0),
            max_wait_ns: AtomicU64Cell::new(0),
            hold_ns: AtomicU64Cell::new(0),
            max_hold_ns: AtomicU64Cell::new(0),
        }
    }

    fn reset(&self) {
        self.acq.store(0);
        self.contend.store(0);
        self.wait_ns.store(0);
        self.max_wait_ns.store(0);
        self.hold_ns.store(0);
        self.max_hold_ns.store(0);
    }
}

struct LockStatBlock16 {
    rows: [LockStatClass; 16],
}

impl LockStatBlock16 {
    const fn new() -> (b: Self) {
        LockStatBlock16 {
            rows: [
                LockStatClass::new(), LockStatClass::new(), LockStatClass::new(), LockStatClass::new(),
                LockStatClass::new(), LockStatClass::new(), LockStatClass::new(), LockStatClass::new(),
                LockStatClass::new(), LockStatClass::new(), LockStatClass::new(), LockStatClass::new(),
                LockStatClass::new(), LockStatClass::new(), LockStatClass::new(), LockStatClass::new(),
            ],
        }
    }
}

struct LockStatTable {
    blocks: [LockStatBlock16; 32],
    extra: LockStatClass,
}

impl LockStatTable {
    const fn new() -> (t: Self) {
        LockStatTable {
            blocks: [
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
                LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(), LockStatBlock16::new(),
            ],
            extra: LockStatClass::new(),
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn row(&self, cid: u32) -> (r: &LockStatClass)
        requires
            spec_valid_class(cid),
    {
        let idx = (cid as usize) - 1;
        if idx < 512 {
            let b = idx / 16;
            let r = idx % 16;
            &self.blocks[b].rows[r]
        } else {
            &self.extra
        }
    }
}

#[repr(C, align(128))]
struct LockstatFlags {
    stat: AtomicBoolCell,
    trace: AtomicBoolCell,
}

exec static LOCKSTAT_FLAGS: LockstatFlags = LockstatFlags {
    stat: AtomicBoolCell::new(false),
    trace: AtomicBoolCell::new(false),
};
exec static LOCKSTAT: LockStatTable = LockStatTable::new();

#[cfg_attr(not(verus_keep_ghost), inline)]
fn atomic_update_max(cell: &AtomicU64Cell, val: u64) {
    let mut i: usize = 0;
    while i < 8
        invariant
            i <= 8,
        decreases 8usize - i,
    {
        let cur = cell.load_relaxed();
        if val <= cur {
            return;
        }
        if cell.compare_exchange(cur, val).is_ok() {
            return;
        }
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn lockstat_enabled() -> (on: bool) {
    LOCKSTAT_FLAGS.stat.load_relaxed() || LOCKSTAT_FLAGS.trace.load_relaxed()
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn lockstat_counters_enabled() -> (on: bool) {
    LOCKSTAT_FLAGS.stat.load_relaxed()
}

pub fn lockstat_set_enabled(on: bool) {
    LOCKSTAT_FLAGS.stat.store(on);
}

pub fn lock_trace_set_enabled(on: bool) {
    LOCKSTAT_FLAGS.trace.store(on);
}

pub fn lockstat_reset() {
    let mut b: usize = 0;
    while b < 32
        invariant
            b <= 32,
        decreases 32usize - b,
    {
        let mut r: usize = 0;
        while r < 16
            invariant
                b < 32,
                r <= 16,
            decreases 16usize - r,
        {
            LOCKSTAT.blocks[b].rows[r].reset();
            r += 1;
        }
        b += 1;
    }
    LOCKSTAT.extra.reset();
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn lockstat_record_acquire(c: &'static LockClass, wait_ns: u64, contended: bool) {
    let mut cid = c.id.load_relaxed();
    if cid == 0 {
        cid = match GRAPH_LOCK.alloc_class(c) {
            Some(id) => id,
            None => 0,
        };
    }
    if !is_valid_class(cid) {
        return;
    }
    if LOCKSTAT_FLAGS.stat.load_relaxed() {
        let row = LOCKSTAT.row(cid);
        let _ = row.acq.fetch_add(1);
        if contended {
            let _ = row.contend.fetch_add(1);
            let _ = row.wait_ns.fetch_add(wait_ns);
            atomic_update_max(&row.max_wait_ns, wait_ns);
        }
    }
    if LOCKSTAT_FLAGS.trace.load_relaxed() {
        let _ = hooks::call_op(HookOp::LockTrace { class_id: cid, wait_ns, contended });
    }
}

#[cfg_attr(not(verus_keep_ghost), inline)]
pub fn lockstat_record_release(c: &'static LockClass, hold_ns: u64) {
    if !LOCKSTAT_FLAGS.stat.load_relaxed() {
        return;
    }
    let cid = c.id.load_relaxed();
    if !is_valid_class(cid) {
        return;
    }
    let row = LOCKSTAT.row(cid);
    let _ = row.hold_ns.fetch_add(hold_ns);
    atomic_update_max(&row.max_hold_ns, hold_ns);
}

pub fn lockstat_read_class(cid: u32) -> (res: (&'static str, u64, u64, u64, u64, u64, u64)) {
    if !is_valid_class(cid) {
        return ("", 0, 0, 0, 0, 0, 0);
    }
    let row = LOCKSTAT.row(cid);
    let acq = row.acq.load_relaxed();
    let contend = row.contend.load_relaxed();
    let wait_ns = row.wait_ns.load_relaxed();
    let max_wait_ns = row.max_wait_ns.load_relaxed();
    let hold_ns = row.hold_ns.load_relaxed();
    let max_hold_ns = row.max_hold_ns.load_relaxed();
    let name = if acq == 0 { "" } else { GRAPH_LOCK.class_name(cid) };
    (name, acq, contend, wait_ns, max_wait_ns, hold_ns, max_hold_ns)
}

} // verus!
