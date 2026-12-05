// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified POSIX/OFD/flock range-lock and wait-graph deadlock core (`fs/locks.c`).
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const F_RDLCK: i16 = 0;
pub const F_WRLCK: i16 = 1;
pub const F_UNLCK: i16 = 2;

pub const SEEK_SET: i16 = 0;
pub const SEEK_CUR: i16 = 1;
pub const SEEK_END: i16 = 2;

pub const LOCK_SH: u32 = 1;
pub const LOCK_EX: u32 = 2;
pub const LOCK_NB: u32 = 4;
pub const LOCK_UN: u32 = 8;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct FlockArg {
    pub l_type: i16,
    pub l_whence: i16,
    pub l_start: i64,
    pub l_len: i64,
    pub l_pid: i32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LockOwner {
    Posix(u32),
    Ofd(usize),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct RangeLock {
    pub owner: LockOwner,
    pub ltype: i16,
    pub start: i64,
    pub end: i64,
    pub pid: i32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FlockEntry {
    pub file_id: usize,
    pub exclusive: bool,
}

pub open spec fn spec_valid_range(start: i64, end: i64) -> bool {
    0i64 <= start && start <= end
}

pub open spec fn spec_valid_ltype(ltype: i16) -> bool {
    ltype == F_RDLCK || ltype == F_WRLCK
}

pub open spec fn spec_valid_range_lock(r: RangeLock) -> bool {
    spec_valid_ltype(r.ltype) && spec_valid_range(r.start, r.end)
}

pub open spec fn spec_ranges_overlap(a_s: i64, a_e: i64, b_s: i64, b_e: i64) -> bool {
    a_s <= b_e && b_s <= a_e
}

pub open spec fn spec_lock_types_compatible(a_type: i16, b_type: i16) -> bool {
    a_type == F_UNLCK || b_type == F_UNLCK || (a_type == F_RDLCK && b_type == F_RDLCK)
}

pub open spec fn spec_owner_eq(a: LockOwner, b: LockOwner) -> bool {
    match (a, b) {
        (LockOwner::Posix(x), LockOwner::Posix(y)) => x == y,
        (LockOwner::Ofd(x), LockOwner::Ofd(y)) => x == y,
        _ => false,
    }
}

pub open spec fn spec_conflicts(a_owner: LockOwner, a_type: i16, a_s: i64, a_e: i64, b: RangeLock) -> bool {
    !spec_owner_eq(a_owner, b.owner)
        && spec_ranges_overlap(a_s, a_e, b.start, b.end)
        && !spec_lock_types_compatible(a_type, b.ltype)
}

pub open spec fn spec_owner_disjoint(s: Seq<RangeLock>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() && spec_owner_eq((#[trigger] s[i]).owner, (#[trigger] s[j]).owner) ==>
            !spec_ranges_overlap(s[i].start, s[i].end, s[j].start, s[j].end)
}

pub open spec fn spec_no_cross_owner_conflicts(s: Seq<RangeLock>) -> bool {
    forall|i: int, j: int|
        0 <= i < s.len() && 0 <= j < s.len() ==>
            !spec_conflicts((#[trigger] s[i]).owner, s[i].ltype, s[i].start, s[i].end, #[trigger] s[j])
}

pub open spec fn spec_flock_conflict_free(s: Seq<FlockEntry>) -> bool {
    forall|i: int, j: int|
        0 <= i < j < s.len() ==> (
            (#[trigger] s[i]).file_id != (#[trigger] s[j]).file_id
            && !s[i].exclusive
            && !s[j].exclusive
        )
}

spec fn spec_sorted_owner_seq(s: Seq<RangeLock>, owner: LockOwner) -> bool {
    (forall|i: int| 0 <= i < s.len() ==> (
        spec_valid_range_lock(#[trigger] s[i])
        && spec_owner_eq(s[i].owner, owner)
    ))
    && (forall|i: int, j: int| 0 <= i < j < s.len() ==> (#[trigger] s[i]).end < (#[trigger] s[j]).start)
}

spec fn spec_coalesced_owner_seq(s: Seq<RangeLock>) -> bool {
    forall|i: int, j: int| 0 <= i && i + 1 == j && j < s.len() ==> !(
        (#[trigger] s[i]).ltype == (#[trigger] s[j]).ltype
        && s[i].end < i64::MAX
        && (s[i].end as int) + 1 == (s[j].start as int)
    )
}

pub open spec fn spec_all_valid_locks(s: Seq<RangeLock>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> spec_valid_range_lock(#[trigger] s[i])
}

#[verifier::opaque]
pub open spec fn spec_owner_byte_lock_rec(s: Seq<RangeLock>, owner: LockOwner, p: int, n: int) -> i16
    decreases n,
{
    if n <= 0 {
        F_UNLCK
    } else {
        let r = s[n - 1];
        if spec_owner_eq(r.owner, owner) && (r.start as int) <= p && p <= (r.end as int) {
            r.ltype
        } else {
            spec_owner_byte_lock_rec(s, owner, p, n - 1)
        }
    }
}

pub open spec fn spec_owner_byte_lock(s: Seq<RangeLock>, owner: LockOwner, p: int) -> i16 {
    spec_owner_byte_lock_rec(s, owner, p, s.len() as int)
}

proof fn lemma_byte_lock_rec_zero(s: Seq<RangeLock>, owner: LockOwner, p: int)
    ensures
        spec_owner_byte_lock_rec(s, owner, p, 0) == F_UNLCK,
{
    reveal(spec_owner_byte_lock_rec);
}

proof fn lemma_byte_lock_rec_step(s: Seq<RangeLock>, owner: LockOwner, p: int, i: int)
    requires
        0 <= i < s.len(),
    ensures
        spec_owner_byte_lock_rec(s, owner, p, i + 1) == (
            if spec_owner_eq(s[i].owner, owner) && (s[i].start as int) <= p && p <= (s[i].end as int) {
                s[i].ltype
            } else {
                spec_owner_byte_lock_rec(s, owner, p, i)
            }
        ),
{
    reveal(spec_owner_byte_lock_rec);
}

pub open spec fn spec_in_range(s: i64, e: i64, p: int) -> bool {
    (s as int) <= p && p <= (e as int)
}

pub const fn ranges_overlap(a_s: i64, a_e: i64, b_s: i64, b_e: i64) -> (ok: bool)
    ensures
        ok == spec_ranges_overlap(a_s, a_e, b_s, b_e),
        ok == spec_ranges_overlap(b_s, b_e, a_s, a_e),
        (a_s <= a_e && b_s <= b_e) ==> (
            ok <==> (exists|p: int| #[trigger] spec_in_range(a_s, a_e, p) && spec_in_range(b_s, b_e, p))
        ),
{
    let ok = a_s <= b_e && b_s <= a_e;
    proof {
        if a_s <= a_e && b_s <= b_e && ok {
            let p: int = if a_s >= b_s { a_s as int } else { b_s as int };
            assert(spec_in_range(a_s, a_e, p) && spec_in_range(b_s, b_e, p));
        }
    }
    ok
}

pub const fn lock_types_compatible(a_type: i16, b_type: i16) -> (ok: bool)
    ensures
        ok == spec_lock_types_compatible(a_type, b_type),
        (a_type == F_RDLCK && b_type == F_RDLCK) ==> ok,
        (a_type == F_WRLCK && b_type == F_RDLCK) ==> !ok,
        (a_type == F_RDLCK && b_type == F_WRLCK) ==> !ok,
        (a_type == F_WRLCK && b_type == F_WRLCK) ==> !ok,
        (a_type == F_UNLCK || b_type == F_UNLCK) ==> ok,
{
    a_type == F_UNLCK || b_type == F_UNLCK || (a_type == F_RDLCK && b_type == F_RDLCK)
}

pub const fn flock_conflicts(fid_a: usize, excl_a: bool, fid_b: usize, excl_b: bool) -> (ok: bool)
    ensures
        fid_a == fid_b ==> !ok,
        (fid_a != fid_b && !excl_a && !excl_b) ==> !ok,
        (fid_a != fid_b && (excl_a || excl_b)) ==> ok,
{
    fid_a != fid_b && (excl_a || excl_b)
}

pub const fn resolve_range_from_base(base: i64, l_start: i64, l_len: i64) -> (res: Result<(i64, i64), i32>)
    requires
        base >= 0i64,
    ensures
        res.is_ok() ==> spec_valid_range(res.unwrap().0, res.unwrap().1),
        res.is_ok() && l_len == 0i64 ==> (res.unwrap().0 as int == (base as int) + (l_start as int) && res.unwrap().1 == i64::MAX),
        res.is_ok() && l_len > 0i64 ==> ((res.unwrap().1 as int) - (res.unwrap().0 as int) == (l_len as int) - 1),
        res.is_ok() && l_len < 0i64 ==> ((res.unwrap().1 as int) - (res.unwrap().0 as int) == -(l_len as int) - 1),
{
    let Some(mut start) = base.checked_add(l_start) else {
        return Err(EOVERFLOW);
    };
    if l_len < 0 {
        let Some(end) = start.checked_sub(1) else {
            return Err(EINVAL);
        };
        let Some(s2) = start.checked_add(l_len) else {
            return Err(EINVAL);
        };
        start = s2;
        if start < 0 {
            return Err(EINVAL);
        }
        Ok((start, end))
    } else if l_len == 0 {
        if start < 0 {
            return Err(EINVAL);
        }
        Ok((start, i64::MAX))
    } else {
        if start < 0 {
            return Err(EINVAL);
        }
        let Some(end) = start.checked_add(l_len - 1) else {
            return Err(EOVERFLOW);
        };
        Ok((start, end))
    }
}

pub const fn range_to_flock_len(start: i64, end: i64) -> (len: i64)
    requires
        spec_valid_range(start, end),
    ensures
        end == i64::MAX ==> len == 0i64,
        end < i64::MAX ==> (len >= 1i64 && (len as int) == (end as int) - (start as int) + 1),
{
    if end == i64::MAX {
        0
    } else {
        end - start + 1
    }
}

fn owner_eq(a: LockOwner, b: LockOwner) -> (ok: bool)
    ensures
        ok == spec_owner_eq(a, b),
{
    match (a, b) {
        (LockOwner::Posix(x), LockOwner::Posix(y)) => x == y,
        (LockOwner::Ofd(x), LockOwner::Ofd(y)) => x == y,
        _ => false,
    }
}

pub fn conflicts(a_owner: LockOwner, a_type: i16, a_s: i64, a_e: i64, b: &RangeLock) -> (ok: bool)
    ensures
        ok == spec_conflicts(a_owner, a_type, a_s, a_e, *b),
{
    !owner_eq(a_owner, b.owner)
        && ranges_overlap(a_s, a_e, b.start, b.end)
        && !lock_types_compatible(a_type, b.ltype)
}

proof fn lemma_byte_lock_not_present(s: Seq<RangeLock>, owner: LockOwner, p: int)
    requires
        forall|i: int| 0 <= i < s.len() ==> !(
            spec_owner_eq((#[trigger] s[i]).owner, owner)
            && (s[i].start as int) <= p
            && p <= (s[i].end as int)
        ),
    ensures
        spec_owner_byte_lock(s, owner, p) == F_UNLCK,
{
    lemma_byte_lock_not_present_rec(s, owner, p, s.len() as int);
}

proof fn lemma_byte_lock_not_present_rec(s: Seq<RangeLock>, owner: LockOwner, p: int, n: int)
    requires
        0 <= n <= s.len(),
        forall|i: int| 0 <= i < n ==> !(
            spec_owner_eq((#[trigger] s[i]).owner, owner)
            && (s[i].start as int) <= p
            && p <= (s[i].end as int)
        ),
    ensures
        spec_owner_byte_lock_rec(s, owner, p, n) == F_UNLCK,
    decreases n,
{
    reveal(spec_owner_byte_lock_rec);
    if n > 0 {
        lemma_byte_lock_not_present_rec(s, owner, p, n - 1);
    }
}

proof fn lemma_byte_lock_disjoint_append(
    s: Seq<RangeLock>,
    r: RangeLock,
    owner: LockOwner,
    p: int,
)
    requires
        forall|i: int| 0 <= i < s.len() && spec_owner_eq((#[trigger] s[i]).owner, owner) ==>
            !spec_ranges_overlap(s[i].start, s[i].end, r.start, r.end) || !spec_owner_eq(r.owner, owner),
    ensures
        !spec_owner_eq(r.owner, owner) ==> spec_owner_byte_lock(s.push(r), owner, p) == spec_owner_byte_lock(s, owner, p),
        (spec_owner_eq(r.owner, owner) && (r.start as int) <= p && p <= (r.end as int))
            ==> spec_owner_byte_lock(s.push(r), owner, p) == r.ltype,
        (spec_owner_eq(r.owner, owner) && (p < (r.start as int) || p > (r.end as int)))
            ==> spec_owner_byte_lock(s.push(r), owner, p) == spec_owner_byte_lock(s, owner, p),
{
    reveal(spec_owner_byte_lock_rec);
    let s1 = s.push(r);
    assert(s1.len() == s.len() + 1);
    assert(s1[s.len() as int] == r);
    lemma_byte_lock_rec_prefix_eq(s, s1, owner, p, s.len() as int);
}

proof fn lemma_byte_lock_rec_prefix_eq(
    a: Seq<RangeLock>,
    b: Seq<RangeLock>,
    owner: LockOwner,
    p: int,
    n: int,
)
    requires
        0 <= n <= a.len(),
        n <= b.len(),
        forall|i: int| 0 <= i < n ==> a[i] == b[i],
    ensures
        spec_owner_byte_lock_rec(a, owner, p, n) == spec_owner_byte_lock_rec(b, owner, p, n),
    decreases n,
{
    reveal(spec_owner_byte_lock_rec);
    if n > 0 {
        lemma_byte_lock_rec_prefix_eq(a, b, owner, p, n - 1);
    }
}

proof fn lemma_byte_lock_concat(
    a: Seq<RangeLock>,
    b: Seq<RangeLock>,
    owner: LockOwner,
    p: int,
)
    requires
        forall|i: int| 0 <= i < b.len() ==> !spec_owner_eq((#[trigger] b[i]).owner, owner),
    ensures
        spec_owner_byte_lock(a.add(b), owner, p) == spec_owner_byte_lock(a, owner, p),
{
    lemma_byte_lock_concat_rec(a, b, owner, p, (a.len() + b.len()) as int);
}

proof fn lemma_byte_lock_concat_rec(
    a: Seq<RangeLock>,
    b: Seq<RangeLock>,
    owner: LockOwner,
    p: int,
    n: int,
)
    requires
        0 <= n <= a.len() + b.len(),
        forall|i: int| 0 <= i < b.len() ==> !spec_owner_eq((#[trigger] b[i]).owner, owner),
    ensures
        n <= a.len() ==> spec_owner_byte_lock_rec(a.add(b), owner, p, n) == spec_owner_byte_lock_rec(a, owner, p, n),
        n > a.len() ==> spec_owner_byte_lock_rec(a.add(b), owner, p, n) == spec_owner_byte_lock_rec(a, owner, p, a.len() as int),
    decreases n,
{
    reveal(spec_owner_byte_lock_rec);
    if n > 0 {
        lemma_byte_lock_concat_rec(a, b, owner, p, n - 1);
    }
}

proof fn lemma_byte_lock_concat_disjoint_a(
    a: Seq<RangeLock>,
    b: Seq<RangeLock>,
    owner: LockOwner,
    p: int,
)
    requires
        forall|i: int| 0 <= i < a.len() ==> !spec_owner_eq((#[trigger] a[i]).owner, owner),
    ensures
        spec_owner_byte_lock(a.add(b), owner, p) == spec_owner_byte_lock(b, owner, p),
{
    lemma_byte_lock_concat_disjoint_a_rec(a, b, owner, p, b.len() as int);
    lemma_byte_lock_not_present(a, owner, p);
}

proof fn lemma_byte_lock_concat_disjoint_a_rec(
    a: Seq<RangeLock>,
    b: Seq<RangeLock>,
    owner: LockOwner,
    p: int,
    nb: int,
)
    requires
        0 <= nb <= b.len(),
        forall|i: int| 0 <= i < a.len() ==> !spec_owner_eq((#[trigger] a[i]).owner, owner),
    ensures
        spec_owner_byte_lock_rec(a.add(b), owner, p, (a.len() as int) + nb) == spec_owner_byte_lock_rec(b, owner, p, nb),
    decreases nb,
{
    reveal(spec_owner_byte_lock_rec);
    if nb == 0 {
        lemma_byte_lock_not_present_rec(a.add(b), owner, p, a.len() as int);
    } else {
        lemma_byte_lock_concat_disjoint_a_rec(a, b, owner, p, nb - 1);
    }
}

#[allow(unused_variables)]
fn push_range_preserve(v: &mut Vec<RangeLock>, r: RangeLock, owner: LockOwner)
    requires
        spec_valid_range_lock(r),
        spec_owner_eq(r.owner, owner),
        forall|i: int| 0 <= i < old(v)@.len() && spec_owner_eq((#[trigger] old(v)@[i]).owner, owner)
            ==> !spec_ranges_overlap(old(v)@[i].start, old(v)@[i].end, r.start, r.end),
    ensures
        final(v)@ == old(v)@.push(r),
        forall|p: int| ((r.start as int) <= p && p <= (r.end as int))
            ==> #[trigger] spec_owner_byte_lock(final(v)@, owner, p) == r.ltype,
        forall|p: int| (p < (r.start as int) || p > (r.end as int))
            ==> #[trigger] spec_owner_byte_lock(final(v)@, owner, p) == spec_owner_byte_lock(old(v)@, owner, p),
{
    v.push(r);
    proof {
        assert forall|p: int| ((r.start as int) <= p && p <= (r.end as int))
            implies #[trigger] spec_owner_byte_lock(v@, owner, p) == r.ltype by {
            lemma_byte_lock_disjoint_append(old(v)@, r, owner, p);
        };
        assert forall|p: int| (p < (r.start as int) || p > (r.end as int))
            implies #[trigger] spec_owner_byte_lock(v@, owner, p) == spec_owner_byte_lock(old(v)@, owner, p) by {
            lemma_byte_lock_disjoint_append(old(v)@, r, owner, p);
        };
    }
}

fn insert_range_sorted(
    sorted: Vec<RangeLock>,
    item: RangeLock,
    owner: LockOwner,
) -> (out: Vec<RangeLock>)
    requires
        spec_sorted_owner_seq(sorted@, owner),
        spec_valid_range_lock(item),
        spec_owner_eq(item.owner, owner),
        forall|i: int| 0 <= i < sorted@.len() ==>
            !spec_ranges_overlap((#[trigger] sorted@[i]).start, sorted@[i].end, item.start, item.end),
    ensures
        spec_sorted_owner_seq(out@, owner),
        out@.len() == sorted@.len() + 1,
        forall|k: int| 0 <= k < out@.len() ==> (
            (#[trigger] out@[k]) == item
            || (exists|j: int| 0 <= j < sorted@.len() && sorted@[j] == out@[k])
        ),
        forall|p: int| ((item.start as int) <= p && p <= (item.end as int))
            ==> #[trigger] spec_owner_byte_lock(out@, owner, p) == item.ltype,
        forall|p: int| (p < (item.start as int) || p > (item.end as int))
            ==> #[trigger] spec_owner_byte_lock(out@, owner, p) == spec_owner_byte_lock(sorted@, owner, p),
{
    let mut out: Vec<RangeLock> = Vec::new();
    let n = sorted.len();
    let mut i: usize = 0;
    let mut inserted = false;
    proof {
        assert forall|p: int| ((item.start as int) <= p && p <= (item.end as int))
            implies #[trigger] spec_owner_byte_lock(out@, owner, p) == F_UNLCK by {
            lemma_byte_lock_rec_zero(out@, owner, p);
        };
        assert forall|p: int| (p < (item.start as int) || p > (item.end as int))
            implies #[trigger] spec_owner_byte_lock(out@, owner, p) == spec_owner_byte_lock_rec(sorted@, owner, p, 0) by {
            lemma_byte_lock_rec_zero(out@, owner, p);
            lemma_byte_lock_rec_zero(sorted@, owner, p);
        };
    }
    while i < n
        invariant
            i <= n,
            n == sorted@.len(),
            spec_sorted_owner_seq(sorted@, owner),
            spec_valid_range_lock(item),
            spec_owner_eq(item.owner, owner),
            forall|k: int| 0 <= k < sorted@.len() ==>
                !spec_ranges_overlap((#[trigger] sorted@[k]).start, sorted@[k].end, item.start, item.end),
            spec_sorted_owner_seq(out@, owner),
            !inserted ==> out@.len() == i,
            inserted ==> out@.len() == i + 1,
            forall|k: int| 0 <= k < out@.len() ==> (
                (#[trigger] out@[k]) == item
                || (exists|j: int| 0 <= j < i && sorted@[j] == out@[k])
            ),
            !inserted ==> (forall|k: int| 0 <= k < i ==> (#[trigger] sorted@[k]).end < item.start),
            !inserted && i > 0 ==> out@.last().end < item.start,
            inserted ==> (forall|k: int| i <= k < n ==> item.end < (#[trigger] sorted@[k]).start),
            inserted && i > 0 ==> out@.last() == sorted@[i - 1],
            inserted && i == 0 ==> out@.last() == item,
            forall|p: int| ((item.start as int) <= p && p <= (item.end as int))
                ==> #[trigger] spec_owner_byte_lock(out@, owner, p) == (if inserted { item.ltype } else { F_UNLCK }),
            forall|p: int| (p < (item.start as int) || p > (item.end as int))
                ==> #[trigger] spec_owner_byte_lock(out@, owner, p) == spec_owner_byte_lock_rec(sorted@, owner, p, i as int),
        decreases n - i,
    {
        let r = sorted[i];
        if !inserted && r.start > item.end {
            push_range_preserve(&mut out, item, owner);
            inserted = true;
        }
        push_range_preserve(&mut out, r, owner);
        proof {
            if !inserted {
                assert(!spec_ranges_overlap(r.start, r.end, item.start, item.end));
                assert(r.end < item.start);
            }
            assert(sorted@[i as int] == r);
            assert forall|p: int| (p < (item.start as int) || p > (item.end as int))
                implies #[trigger] spec_owner_byte_lock(out@, owner, p) == spec_owner_byte_lock_rec(sorted@, owner, p, (i + 1) as int) by {
                lemma_byte_lock_rec_step(sorted@, owner, p, i as int);
            };
        }
        i += 1;
    }
    if !inserted {
        push_range_preserve(&mut out, item, owner);
    }
    out
}

fn coalesce_sorted(sorted: Vec<RangeLock>, owner: LockOwner) -> (merged: Vec<RangeLock>)
    requires
        spec_sorted_owner_seq(sorted@, owner),
    ensures
        spec_sorted_owner_seq(merged@, owner),
        spec_coalesced_owner_seq(merged@),
        forall|p: int| #[trigger] spec_owner_byte_lock(merged@, owner, p) == spec_owner_byte_lock(sorted@, owner, p),
{
    let mut merged: Vec<RangeLock> = Vec::new();
    let mut cur_opt: Option<RangeLock> = None;
    let n = sorted.len();
    let mut i: usize = 0;
    proof {
        assert forall|p: int| spec_owner_byte_lock(merged@, owner, p) == #[trigger] spec_owner_byte_lock_rec(sorted@, owner, p, 0) by {
            lemma_byte_lock_rec_zero(merged@, owner, p);
            lemma_byte_lock_rec_zero(sorted@, owner, p);
        };
    }
    while i < n
        invariant
            i <= n,
            n == sorted@.len(),
            spec_sorted_owner_seq(sorted@, owner),
            spec_sorted_owner_seq(merged@, owner),
            spec_coalesced_owner_seq(merged@),
            cur_opt.is_none() ==> (i == 0 && merged@.len() == 0),
            i == 0 ==> cur_opt.is_none(),
            cur_opt.is_some() ==> ({
                let c = cur_opt.unwrap();
                spec_valid_range_lock(c)
                    && spec_owner_eq(c.owner, owner)
                    && (i > 0 ==> c.end == sorted@[i - 1].end)
                    && (merged@.len() > 0 ==> (
                        merged@.last().end < c.start
                        && !(merged@.last().ltype == c.ltype
                            && merged@.last().end < i64::MAX
                            && (merged@.last().end as int) + 1 == (c.start as int))
                    ))
            }),
            forall|p: int| ({
                let c_byte = match cur_opt {
                    None => F_UNLCK,
                    Some(c) => if (c.start as int) <= p && p <= (c.end as int) { c.ltype } else { F_UNLCK },
                };
                let m_byte = spec_owner_byte_lock(merged@, owner, p);
                let combined = if c_byte != F_UNLCK { c_byte } else { m_byte };
                combined == #[trigger] spec_owner_byte_lock_rec(sorted@, owner, p, i as int)
            }),
        decreases n - i,
    {
        let r = sorted[i];
        match cur_opt {
            None => {
                cur_opt = Some(r);
                proof {
                    assert forall|p: int| ({
                        let c_byte = if (r.start as int) <= p && p <= (r.end as int) { r.ltype } else { F_UNLCK };
                        let m_byte = spec_owner_byte_lock(merged@, owner, p);
                        if c_byte != F_UNLCK { c_byte } else { m_byte }
                    }) == #[trigger] spec_owner_byte_lock_rec(sorted@, owner, p, (i + 1) as int) by {
                        lemma_byte_lock_rec_step(sorted@, owner, p, i as int);
                        lemma_byte_lock_rec_zero(merged@, owner, p);
                        let _ = spec_owner_byte_lock_rec(sorted@, owner, p, i as int);
                    };
                }
            }
            Some(cur) => {
                proof {
                    assert(i > 0);
                    let _ = sorted@[i - 1];
                }
                if cur.ltype == r.ltype && cur.end < i64::MAX && cur.end + 1 == r.start {
                    let next_cur = RangeLock {
                        owner: cur.owner,
                        ltype: cur.ltype,
                        start: cur.start,
                        end: r.end,
                        pid: r.pid,
                    };
                    proof {
                        assert forall|p: int| ({
                            let c_byte = if (next_cur.start as int) <= p && p <= (next_cur.end as int) { next_cur.ltype } else { F_UNLCK };
                            let m_byte = spec_owner_byte_lock(merged@, owner, p);
                            if c_byte != F_UNLCK { c_byte } else { m_byte }
                        }) == #[trigger] spec_owner_byte_lock_rec(sorted@, owner, p, (i + 1) as int) by {
                            lemma_byte_lock_rec_step(sorted@, owner, p, i as int);
                            let _ = spec_owner_byte_lock_rec(sorted@, owner, p, i as int);
                        };
                    }
                    cur_opt = Some(next_cur);
                } else {
                    push_range_preserve(&mut merged, cur, owner);
                    proof {
                        assert forall|p: int| (
                            if (r.start as int) <= p && p <= (r.end as int) {
                                r.ltype
                            } else {
                                spec_owner_byte_lock(merged@, owner, p)
                            }
                        ) == #[trigger] spec_owner_byte_lock_rec(sorted@, owner, p, (i + 1) as int) by {
                            lemma_byte_lock_rec_step(sorted@, owner, p, i as int);
                            let _ = spec_owner_byte_lock_rec(sorted@, owner, p, i as int);
                        };
                    }
                    cur_opt = Some(r);
                }
            }
        }
        i += 1;
    }
    if let Some(cur) = cur_opt {
        push_range_preserve(&mut merged, cur, owner);
        proof {
            assert forall|p: int| #[trigger] spec_owner_byte_lock(merged@, owner, p) == spec_owner_byte_lock(sorted@, owner, p) by {
                let _ = spec_owner_byte_lock_rec(sorted@, owner, p, n as int);
            };
        }
    } else {
        proof {
            assert forall|p: int| #[trigger] spec_owner_byte_lock(merged@, owner, p) == spec_owner_byte_lock(sorted@, owner, p) by {
                let _ = spec_owner_byte_lock_rec(sorted@, owner, p, 0);
            };
        }
    }
    merged
}

proof fn lemma_sorted_implies_disjoint(s: Seq<RangeLock>, owner: LockOwner)
    requires
        spec_sorted_owner_seq(s, owner),
    ensures
        spec_owner_disjoint(s),
{
    assert forall|i: int, j: int|
        0 <= i < j < s.len() && spec_owner_eq((#[trigger] s[i]).owner, (#[trigger] s[j]).owner)
        implies !spec_ranges_overlap(s[i].start, s[i].end, s[j].start, s[j].end) by {
        lemma_sorted_end_lt_start(s, owner, i, j);
    };
}

proof fn lemma_sorted_end_lt_start(s: Seq<RangeLock>, owner: LockOwner, i: int, j: int)
    requires
        spec_sorted_owner_seq(s, owner),
        0 <= i < j < s.len(),
    ensures
        s[i].end < s[j].start,
    decreases j - i,
{
    if j == i + 1 {
        assert(s[i].end < s[i + 1].start);
    } else {
        lemma_sorted_end_lt_start(s, owner, i, j - 1);
        assert(s[j - 1].start <= s[j - 1].end);
        assert(s[j - 1].end < s[j].start);
    }
}

#[allow(unused_variables)]
fn insert_own_piece(
    own: Vec<RangeLock>,
    piece: RangeLock,
    orig_r: RangeLock,
    ranges: &Vec<RangeLock>,
    i: usize,
    owner: LockOwner,
    start: i64,
    end: i64,
) -> (out: Vec<RangeLock>)
    requires
        i < ranges@.len(),
        ranges@[i as int] == orig_r,
        spec_all_valid_locks(ranges@),
        spec_sorted_owner_seq(own@, owner),
        spec_valid_range_lock(piece),
        spec_owner_eq(piece.owner, owner),
        spec_owner_eq(orig_r.owner, owner),
        !spec_ranges_overlap(piece.start, piece.end, start, end),
        orig_r.start <= piece.start && piece.end <= orig_r.end,
        forall|k: int| 0 <= k < own@.len() ==> (
            !spec_ranges_overlap((#[trigger] own@[k]).start, own@[k].end, start, end)
            && !spec_ranges_overlap(own@[k].start, own@[k].end, piece.start, piece.end)
            && (exists|idx: int| 0 <= idx <= i
                && spec_owner_eq(ranges@[idx].owner, owner)
                && ranges@[idx].start <= own@[k].start
                && own@[k].end <= ranges@[idx].end)
        ),
    ensures
        spec_sorted_owner_seq(out@, owner),
        forall|k: int| 0 <= k < out@.len() ==> (
            #[trigger] out@[k] == piece
            || (exists|j: int| 0 <= j < own@.len() && own@[j] == out@[k])
        ),
        forall|k: int| 0 <= k < out@.len() ==> (
            !spec_ranges_overlap((#[trigger] out@[k]).start, out@[k].end, start, end)
            && (exists|idx: int| 0 <= idx <= i
                && spec_owner_eq(ranges@[idx].owner, owner)
                && ranges@[idx].start <= out@[k].start
                && out@[k].end <= ranges@[idx].end)
        ),
        forall|p: int| ((piece.start as int) <= p && p <= (piece.end as int))
            ==> #[trigger] spec_owner_byte_lock(out@, owner, p) == piece.ltype,
        forall|p: int| (p < (piece.start as int) || p > (piece.end as int))
            ==> #[trigger] spec_owner_byte_lock(out@, owner, p) == spec_owner_byte_lock(own@, owner, p),
{
    let out = insert_range_sorted(own, piece, owner);
    proof {
        assert forall|k: int| 0 <= k < out@.len() implies (
            !spec_ranges_overlap((#[trigger] out@[k]).start, out@[k].end, start, end)
            && (exists|idx: int| 0 <= idx <= i
                && spec_owner_eq(ranges@[idx].owner, owner)
                && ranges@[idx].start <= out@[k].start
                && out@[k].end <= ranges@[idx].end)
        ) by {
            if out@[k] == piece {
                assert(0 <= (i as int) <= (i as int) && ranges@[i as int] == orig_r);
            } else {
                let j = choose|j: int| 0 <= j < own@.len() && own@[j] == out@[k];
                let idx = choose|idx: int| 0 <= idx <= (i as int)
                    && spec_owner_eq(ranges@[idx].owner, owner)
                    && ranges@[idx].start <= own@[j].start
                    && own@[j].end <= ranges@[idx].end;
                assert(0 <= idx <= (i as int));
            }
        };
    }
    out
}

fn apply_owner_step(
    ranges: &Vec<RangeLock>,
    i: usize,
    kept: &mut Vec<RangeLock>,
    own: &mut Vec<RangeLock>,
    owner: LockOwner,
    start: i64,
    end: i64,
)
    requires
        i < ranges@.len(),
        spec_valid_range(start, end),
        spec_all_valid_locks(ranges@),
        spec_owner_disjoint(ranges@),
        spec_all_valid_locks(old(kept)@),
        spec_owner_disjoint(old(kept)@),
        forall|k: int| 0 <= k < old(kept)@.len() ==> (
            !spec_owner_eq((#[trigger] old(kept)@[k]).owner, owner)
            && (exists|idx: int| 0 <= idx < i && ranges@[idx] == old(kept)@[k])
        ),
        spec_sorted_owner_seq(old(own)@, owner),
        forall|k: int| 0 <= k < old(own)@.len() ==> (
            !spec_ranges_overlap((#[trigger] old(own)@[k]).start, old(own)@[k].end, start, end)
            && (exists|idx: int| 0 <= idx < i
                && spec_owner_eq(ranges@[idx].owner, owner)
                && ranges@[idx].start <= old(own)@[k].start
                && old(own)@[k].end <= ranges@[idx].end)
        ),
        forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
            #[trigger] spec_owner_byte_lock(old(kept)@, other, p)
            == spec_owner_byte_lock_rec(ranges@, other, p, i as int)
        ),
        forall|p: int| (p < (start as int) || p > (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(old(own)@, owner, p)
            == spec_owner_byte_lock_rec(ranges@, owner, p, i as int)
        ),
        forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(old(own)@, owner, p) == F_UNLCK
        ),
    ensures
        spec_all_valid_locks(final(kept)@),
        spec_owner_disjoint(final(kept)@),
        forall|k: int| 0 <= k < final(kept)@.len() ==> (
            !spec_owner_eq((#[trigger] final(kept)@[k]).owner, owner)
            && (exists|idx: int| 0 <= idx < (i + 1) as int && ranges@[idx] == final(kept)@[k])
        ),
        spec_sorted_owner_seq(final(own)@, owner),
        forall|k: int| 0 <= k < final(own)@.len() ==> (
            !spec_ranges_overlap((#[trigger] final(own)@[k]).start, final(own)@[k].end, start, end)
            && (exists|idx: int| 0 <= idx < (i + 1) as int
                && spec_owner_eq(ranges@[idx].owner, owner)
                && ranges@[idx].start <= final(own)@[k].start
                && final(own)@[k].end <= ranges@[idx].end)
        ),
        forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
            #[trigger] spec_owner_byte_lock(final(kept)@, other, p)
            == spec_owner_byte_lock_rec(ranges@, other, p, (i + 1) as int)
        ),
        forall|p: int| (p < (start as int) || p > (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(final(own)@, owner, p)
            == spec_owner_byte_lock_rec(ranges@, owner, p, (i + 1) as int)
        ),
        forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(final(own)@, owner, p) == F_UNLCK
        ),
{
    let r = ranges[i];
    if !owner_eq(r.owner, owner) {
        proof {
            assert forall|k: int| 0 <= k < old(kept)@.len() && spec_owner_eq(old(kept)@[k].owner, r.owner)
                implies !spec_ranges_overlap(old(kept)@[k].start, old(kept)@[k].end, r.start, r.end) by {
                let idx = choose|idx: int| 0 <= idx < (i as int) && ranges@[idx] == old(kept)@[k];
                assert(0 <= idx < (i as int));
            };
        }
        kept.push(r);
        proof {
            assert forall|k: int| 0 <= k < kept@.len() implies (
                !spec_owner_eq((#[trigger] kept@[k]).owner, owner)
                && (exists|idx: int| 0 <= idx < (i + 1) as int && ranges@[idx] == kept@[k])
            ) by {
                if k < old(kept)@.len() {
                    assert(kept@[k] == old(kept)@[k]);
                    let idx = choose|idx: int| 0 <= idx < (i as int) && ranges@[idx] == old(kept)@[k];
                    assert(0 <= idx < (i + 1) as int);
                } else {
                    assert(kept@[k] == r && ranges@[i as int] == r);
                }
            };
            assert forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) implies (
                #[trigger] spec_owner_byte_lock(kept@, other, p)
                == spec_owner_byte_lock_rec(ranges@, other, p, (i + 1) as int)
            ) by {
                assert(old(kept)@.push(r) =~= kept@);
                lemma_byte_lock_disjoint_append(old(kept)@, r, other, p);
                lemma_byte_lock_rec_step(ranges@, other, p, i as int);
            };
            assert forall|p: int| (p < (start as int) || p > (end as int)) implies (
                #[trigger] spec_owner_byte_lock(own@, owner, p)
                == spec_owner_byte_lock_rec(ranges@, owner, p, (i + 1) as int)
            ) by {
                lemma_byte_lock_rec_step(ranges@, owner, p, i as int);
            };
        }
    } else if r.end < start || r.start > end {
        let mut cur_own: Vec<RangeLock> = Vec::new();
        let mut j: usize = 0;
        let olen = own.len();
        while j < olen
            invariant
                j <= olen,
                olen == old(own)@.len(),
                own@ == old(own)@,
                cur_own@ == old(own)@.subrange(0, j as int),
            decreases olen - j,
        {
            cur_own.push(own[j]);
            j += 1;
        }
        proof {
            assert(cur_own@ =~= old(own)@);
            assert forall|k: int| 0 <= k < cur_own@.len() implies
                !spec_ranges_overlap((#[trigger] cur_own@[k]).start, cur_own@[k].end, r.start, r.end) by {
                let idx = choose|idx: int| 0 <= idx < (i as int)
                    && spec_owner_eq(ranges@[idx].owner, owner)
                    && ranges@[idx].start <= cur_own@[k].start
                    && cur_own@[k].end <= ranges@[idx].end;
                assert(!spec_ranges_overlap(ranges@[idx].start, ranges@[idx].end, r.start, r.end));
            };
        }
        let next_own = insert_own_piece(cur_own, r, r, ranges, i, owner, start, end);
        *own = next_own;
        proof {
            assert forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) implies (
                #[trigger] spec_owner_byte_lock(kept@, other, p)
                == spec_owner_byte_lock_rec(ranges@, other, p, (i + 1) as int)
            ) by {
                lemma_byte_lock_rec_step(ranges@, other, p, i as int);
            };
            assert forall|p: int| (p < (start as int) || p > (end as int)) implies (
                #[trigger] spec_owner_byte_lock(own@, owner, p)
                == spec_owner_byte_lock_rec(ranges@, owner, p, (i + 1) as int)
            ) by {
                lemma_byte_lock_rec_step(ranges@, owner, p, i as int);
            };
        }
    } else {
        let mut cur_own: Vec<RangeLock> = Vec::new();
        let mut j: usize = 0;
        let olen = own.len();
        while j < olen
            invariant
                j <= olen,
                olen == old(own)@.len(),
                own@ == old(own)@,
                cur_own@ == old(own)@.subrange(0, j as int),
            decreases olen - j,
        {
            cur_own.push(own[j]);
            j += 1;
        }
        proof {
            assert(cur_own@ =~= old(own)@);
        }
        if r.start < start {
            let left = RangeLock {
                owner: r.owner,
                ltype: r.ltype,
                start: r.start,
                end: start - 1,
                pid: r.pid,
            };
            proof {
                assert forall|k: int| 0 <= k < cur_own@.len() implies
                    !spec_ranges_overlap((#[trigger] cur_own@[k]).start, cur_own@[k].end, left.start, left.end) by {
                    let idx = choose|idx: int| 0 <= idx < (i as int)
                        && spec_owner_eq(ranges@[idx].owner, owner)
                        && ranges@[idx].start <= cur_own@[k].start
                        && cur_own@[k].end <= ranges@[idx].end;
                    assert(!spec_ranges_overlap(ranges@[idx].start, ranges@[idx].end, r.start, r.end));
                };
            }
            cur_own = insert_own_piece(cur_own, left, r, ranges, i, owner, start, end);
            proof {
                assert forall|k: int| 0 <= k < cur_own@.len() implies (
                    cur_own@[k].end < start
                    || (exists|idx: int| 0 <= idx < (i as int)
                        && spec_owner_eq(ranges@[idx].owner, owner)
                        && ranges@[idx].start <= cur_own@[k].start
                        && cur_own@[k].end <= ranges@[idx].end)
                ) by {
                    if cur_own@[k] == left {
                        assert(left.end < start);
                    } else {
                        let j = choose|j: int| 0 <= j < old(own)@.len() && old(own)@[j] == cur_own@[k];
                        let idx = choose|idx: int| 0 <= idx < (i as int)
                            && spec_owner_eq(ranges@[idx].owner, owner)
                            && ranges@[idx].start <= old(own)@[j].start
                            && old(own)@[j].end <= ranges@[idx].end;
                        assert(0 <= idx < (i as int));
                    }
                };
            }
        }
        if r.end > end {
            let right = RangeLock {
                owner: r.owner,
                ltype: r.ltype,
                start: end + 1,
                end: r.end,
                pid: r.pid,
            };
            proof {
                assert forall|k: int| 0 <= k < cur_own@.len() implies
                    !spec_ranges_overlap((#[trigger] cur_own@[k]).start, cur_own@[k].end, right.start, right.end) by {
                    if cur_own@[k].end < start {
                        assert(cur_own@[k].end < right.start);
                    } else {
                        let idx = choose|idx: int| 0 <= idx < (i as int)
                            && spec_owner_eq(ranges@[idx].owner, owner)
                            && ranges@[idx].start <= cur_own@[k].start
                            && cur_own@[k].end <= ranges@[idx].end;
                        assert(!spec_ranges_overlap(ranges@[idx].start, ranges@[idx].end, r.start, r.end));
                    }
                };
            }
            cur_own = insert_own_piece(cur_own, right, r, ranges, i, owner, start, end);
        }
        *own = cur_own;
        proof {
            assert forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) implies (
                #[trigger] spec_owner_byte_lock(kept@, other, p)
                == spec_owner_byte_lock_rec(ranges@, other, p, (i + 1) as int)
            ) by {
                lemma_byte_lock_rec_step(ranges@, other, p, i as int);
            };
            assert forall|p: int| (p < (start as int) || p > (end as int)) implies (
                #[trigger] spec_owner_byte_lock(own@, owner, p)
                == spec_owner_byte_lock_rec(ranges@, owner, p, (i + 1) as int)
            ) by {
                lemma_byte_lock_rec_step(ranges@, owner, p, i as int);
            };
        }
    }
}

#[allow(unused_variables)]
fn finish_apply_owner(
    ranges: &Vec<RangeLock>,
    kept: &mut Vec<RangeLock>,
    merged: &Vec<RangeLock>,
    owner: LockOwner,
    ltype: i16,
    start: i64,
    end: i64,
)
    requires
        spec_all_valid_locks(old(kept)@),
        spec_owner_disjoint(old(kept)@),
        forall|k: int| 0 <= k < old(kept)@.len() ==> !spec_owner_eq((#[trigger] old(kept)@[k]).owner, owner),
        spec_sorted_owner_seq(merged@, owner),
        forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
            #[trigger] spec_owner_byte_lock(old(kept)@, other, p)
            == spec_owner_byte_lock(ranges@, other, p)
        ),
        forall|p: int| (p < (start as int) || p > (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(merged@, owner, p)
            == spec_owner_byte_lock(ranges@, owner, p)
        ),
        forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(merged@, owner, p) == ltype
        ),
    ensures
        spec_all_valid_locks(final(kept)@),
        spec_owner_disjoint(final(kept)@),
        forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
            #[trigger] spec_owner_byte_lock(final(kept)@, other, p)
            == spec_owner_byte_lock(ranges@, other, p)
        ),
        forall|p: int| (p < (start as int) || p > (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(final(kept)@, owner, p)
            == spec_owner_byte_lock(ranges@, owner, p)
        ),
        forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(final(kept)@, owner, p) == ltype
        ),
{
    proof {
        lemma_sorted_implies_disjoint(merged@, owner);
    }
    let mlen = merged.len();
    let mut j: usize = 0;
    while j < mlen
        invariant
            j <= mlen,
            mlen == merged@.len(),
            kept@ == old(kept)@.add(merged@.subrange(0, j as int)),
        decreases mlen - j,
    {
        kept.push(merged[j]);
        proof {
            assert(old(kept)@.add(merged@.subrange(0, (j + 1) as int))
                =~= old(kept)@.add(merged@.subrange(0, j as int)).push(merged@[j as int]));
        }
        j += 1;
    }
    proof {
        assert(merged@.subrange(0, mlen as int) =~= merged@);
        assert(kept@ == old(kept)@.add(merged@));
        assert(spec_all_valid_locks(kept@));
        assert(spec_owner_disjoint(kept@)) by {
            assert forall|a: int, b: int|
                0 <= a < b < kept@.len() && spec_owner_eq((#[trigger] kept@[a]).owner, (#[trigger] kept@[b]).owner)
                implies !spec_ranges_overlap(kept@[a].start, kept@[a].end, kept@[b].start, kept@[b].end) by {
                if a < old(kept)@.len() && b < old(kept)@.len() {
                    assert(kept@[a] == old(kept)@[a] && kept@[b] == old(kept)@[b]);
                } else if a >= old(kept)@.len() && b >= old(kept)@.len() {
                    assert(kept@[a] == merged@[a - old(kept)@.len()]);
                    assert(kept@[b] == merged@[b - old(kept)@.len()]);
                } else {
                    assert(!spec_owner_eq(old(kept)@[a].owner, owner));
                    assert(spec_owner_eq(merged@[b - old(kept)@.len()].owner, owner));
                }
            };
        };
        assert forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) implies (
            #[trigger] spec_owner_byte_lock(kept@, other, p)
            == spec_owner_byte_lock(ranges@, other, p)
        ) by {
            lemma_byte_lock_concat(old(kept)@, merged@, other, p);
        };
        assert forall|p: int| (p < (start as int) || p > (end as int)) implies (
            #[trigger] spec_owner_byte_lock(kept@, owner, p)
            == spec_owner_byte_lock(ranges@, owner, p)
        ) by {
            lemma_byte_lock_concat_disjoint_a(old(kept)@, merged@, owner, p);
        };
        assert forall|p: int| ((start as int) <= p && p <= (end as int)) implies (
            #[trigger] spec_owner_byte_lock(kept@, owner, p) == ltype
        ) by {
            lemma_byte_lock_concat_disjoint_a(old(kept)@, merged@, owner, p);
        };
    }
}

pub fn apply_owner_range(
    ranges: &mut Vec<RangeLock>,
    owner: LockOwner,
    ltype: i16,
    start: i64,
    end: i64,
    pid: i32,
)
    requires
        ltype == F_RDLCK || ltype == F_WRLCK || ltype == F_UNLCK,
        spec_valid_range(start, end),
        spec_all_valid_locks(old(ranges)@),
        spec_owner_disjoint(old(ranges)@),
    ensures
        spec_all_valid_locks(final(ranges)@),
        spec_owner_disjoint(final(ranges)@),
        forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
            #[trigger] spec_owner_byte_lock(final(ranges)@, other, p)
            == spec_owner_byte_lock(old(ranges)@, other, p)
        ),
        forall|p: int| (p < (start as int) || p > (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(final(ranges)@, owner, p)
            == spec_owner_byte_lock(old(ranges)@, owner, p)
        ),
        forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(final(ranges)@, owner, p) == ltype
        ),
{
    let mut kept: Vec<RangeLock> = Vec::new();
    let mut own: Vec<RangeLock> = Vec::new();
    let n = ranges.len();
    let mut i: usize = 0;
    proof {
        assert forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) implies (
            #[trigger] spec_owner_byte_lock(kept@, other, p)
            == spec_owner_byte_lock_rec(old(ranges)@, other, p, 0)
        ) by {
            lemma_byte_lock_rec_zero(kept@, other, p);
            lemma_byte_lock_rec_zero(old(ranges)@, other, p);
        };
        assert forall|p: int| (p < (start as int) || p > (end as int)) implies (
            #[trigger] spec_owner_byte_lock(own@, owner, p)
            == spec_owner_byte_lock_rec(old(ranges)@, owner, p, 0)
        ) by {
            lemma_byte_lock_rec_zero(own@, owner, p);
            lemma_byte_lock_rec_zero(old(ranges)@, owner, p);
        };
        assert forall|p: int| ((start as int) <= p && p <= (end as int)) implies (
            #[trigger] spec_owner_byte_lock(own@, owner, p) == F_UNLCK
        ) by {
            lemma_byte_lock_rec_zero(own@, owner, p);
        };
    }
    while i < n
        invariant
            i <= n,
            n == old(ranges)@.len(),
            ranges@ == old(ranges)@,
            spec_valid_range(start, end),
            spec_all_valid_locks(old(ranges)@),
            spec_owner_disjoint(old(ranges)@),
            spec_all_valid_locks(kept@),
            spec_owner_disjoint(kept@),
            forall|k: int| 0 <= k < kept@.len() ==> (
                !spec_owner_eq((#[trigger] kept@[k]).owner, owner)
                && (exists|idx: int| 0 <= idx < i && old(ranges)@[idx] == kept@[k])
            ),
            spec_sorted_owner_seq(own@, owner),
            forall|k: int| 0 <= k < own@.len() ==> (
                !spec_ranges_overlap((#[trigger] own@[k]).start, own@[k].end, start, end)
                && (exists|idx: int| 0 <= idx < i
                    && spec_owner_eq(old(ranges)@[idx].owner, owner)
                    && old(ranges)@[idx].start <= own@[k].start
                    && own@[k].end <= old(ranges)@[idx].end)
            ),
            forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
                #[trigger] spec_owner_byte_lock(kept@, other, p)
                == spec_owner_byte_lock_rec(old(ranges)@, other, p, i as int)
            ),
            forall|p: int| (p < (start as int) || p > (end as int)) ==> (
                #[trigger] spec_owner_byte_lock(own@, owner, p)
                == spec_owner_byte_lock_rec(old(ranges)@, owner, p, i as int)
            ),
            forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
                #[trigger] spec_owner_byte_lock(own@, owner, p) == F_UNLCK
            ),
        decreases n - i,
    {
        apply_owner_step(ranges, i, &mut kept, &mut own, owner, start, end);
        i += 1;
    }

    if ltype != F_UNLCK {
        let new_r = RangeLock { owner, ltype, start, end, pid };
        own = insert_range_sorted(own, new_r, owner);
    }

    let merged = coalesce_sorted(own, owner);
    finish_apply_owner(ranges, &mut kept, &merged, owner, ltype, start, end);
    *ranges = kept;
}

pub open spec fn spec_edge_in(edges: Seq<(u32, u32)>, u: u32, v: u32) -> bool {
    exists|i: int| 0 <= i < edges.len() && (#[trigger] edges[i]).0 == u && edges[i].1 == v
}

pub open spec fn spec_wait_path(edges: Seq<(u32, u32)>, path: Seq<u32>) -> bool {
    path.len() >= 1
        && (forall|i: int| 0 <= i < path.len() - 1 ==> spec_edge_in(edges, #[trigger] path[i], path[i + 1]))
}

pub open spec fn spec_wait_reaches(edges: Seq<(u32, u32)>, from: u32, to: u32) -> bool {
    exists|path: Seq<u32>| #[trigger] spec_wait_path(edges, path) && path[0] == from && path.last() == to
}

pub open spec fn spec_wait_has_cycle(edges: Seq<(u32, u32)>) -> bool {
    exists|path: Seq<u32>| #[trigger] spec_wait_path(edges, path) && path.len() >= 2 && path[0] == path.last()
}

pub open spec fn spec_edge_targets_rec(edges: Seq<(u32, u32)>, n: int) -> Set<u32>
    decreases n,
{
    if n <= 0 {
        Set::empty()
    } else {
        spec_edge_targets_rec(edges, n - 1).insert(edges[n - 1].1)
    }
}

pub open spec fn spec_edge_targets(edges: Seq<(u32, u32)>) -> Set<u32> {
    spec_edge_targets_rec(edges, edges.len() as int)
}

proof fn lemma_edge_targets_props(edges: Seq<(u32, u32)>, n: int)
    requires
        0 <= n <= edges.len(),
    ensures
        forall|i: int| 0 <= i < n ==> spec_edge_targets_rec(edges, n).contains((#[trigger] edges[i]).1),
    decreases n,
{
    if n > 0 {
        lemma_edge_targets_props(edges, n - 1);
    }
}

fn contains_u32(v: &Vec<u32>, x: u32) -> (ok: bool)
    ensures
        ok == v@.contains(x),
{
    let n = v.len();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == v@.len(),
            forall|k: int| 0 <= k < i ==> v@[k] != x,
        decreases n - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

proof fn lemma_closed_wait_set(
    edges: Seq<(u32, u32)>,
    visited: Seq<u32>,
    path: Seq<u32>,
)
    requires
        spec_wait_path(edges, path),
        visited.contains(path[0]),
        forall|x: u32, y: u32| visited.contains(x) && spec_edge_in(edges, x, y) ==> visited.contains(y),
    ensures
        visited.contains(path.last()),
    decreases path.len(),
{
    if path.len() > 1 {
        let sub = path.subrange(1, path.len() as int);
        assert(spec_edge_in(edges, path[0], path[1]));
        assert(visited.contains(path[1]));
        assert(spec_wait_path(edges, sub)) by {
            assert forall|i: int| 0 <= i < sub.len() - 1 implies spec_edge_in(edges, #[trigger] sub[i], sub[i + 1]) by {
                assert(sub[i] == path[i + 1] && sub[i + 1] == path[i + 2]);
            };
        };
        lemma_closed_wait_set(edges, visited, sub);
    }
}

proof fn lemma_extend_wait_path(edges: Seq<(u32, u32)>, start: u32, cur: u32, h: u32)
    requires
        spec_wait_reaches(edges, start, cur),
        spec_edge_in(edges, cur, h),
    ensures
        spec_wait_reaches(edges, start, h),
{
    let p_cur = choose|p: Seq<u32>| #[trigger] spec_wait_path(edges, p) && p[0] == start && p.last() == cur;
    let p_h = p_cur.push(h);
    assert(spec_wait_path(edges, p_h)) by {
        assert forall|k: int| 0 <= k < p_h.len() - 1 implies spec_edge_in(edges, #[trigger] p_h[k], p_h[k + 1]) by {
            if k < p_cur.len() - 1 {
                assert(p_h[k] == p_cur[k] && p_h[k + 1] == p_cur[k + 1]);
            } else {
                assert(p_h[k] == cur && p_h[k + 1] == h);
            }
        };
    };
    assert(p_h[0] == start && p_h.last() == h);
}

proof fn lemma_push_set_grows(
    pre_set: Set<u32>,
    prev_seq: Seq<u32>,
    cur_seq: Seq<u32>,
    universe: Set<u32>,
    h: u32,
)
    requires
        cur_seq == prev_seq.push(h),
        !prev_seq.contains(h),
        pre_set.subset_of(prev_seq.to_set()),
        prev_seq.to_set().subset_of(universe),
        universe.contains(h),
    ensures
        pre_set.subset_of(cur_seq.to_set()),
        cur_seq.to_set().subset_of(universe),
        cur_seq.to_set().len() >= pre_set.len() + 1,
        forall|z: u32| prev_seq.contains(z) ==> cur_seq.contains(z),
{
    assert forall|z: u32| prev_seq.contains(z) implies cur_seq.contains(z) by {
        let k = choose|k: int| 0 <= k < prev_seq.len() && prev_seq[k] == z;
        assert(cur_seq[k] == z);
    };
    assert(prev_seq.to_set().subset_of(cur_seq.to_set())) by {
        assert forall|z: u32| #[trigger] prev_seq.to_set().contains(z) implies cur_seq.to_set().contains(z) by {
            assert(prev_seq.contains(z));
        };
    };
    assert(pre_set.subset_of(cur_seq.to_set()));
    assert(cur_seq.to_set().subset_of(universe)) by {
        assert forall|z: u32| #[trigger] cur_seq.to_set().contains(z) implies universe.contains(z) by {
            assert(cur_seq.contains(z));
            if z != h {
                assert(prev_seq.contains(z));
                assert(prev_seq.to_set().contains(z));
            }
        };
    };
    assert(!pre_set.contains(h)) by {
        if pre_set.contains(h) {
            assert(prev_seq.to_set().contains(h));
            assert(prev_seq.contains(h));
        }
    };
    assert(pre_set.insert(h).subset_of(cur_seq.to_set())) by {
        assert(cur_seq.last() == h);
        assert(cur_seq.contains(h));
    };
    vstd::set_lib::lemma_len_subset(pre_set.insert(h), cur_seq.to_set());
}

pub open spec fn spec_wait_universe(edges: Seq<(u32, u32)>, start: u32) -> Set<u32> {
    spec_edge_targets(edges).insert(start)
}

#[allow(unused_variables)]
fn push_seen_stack(
    edges: &Vec<(u32, u32)>,
    ei: usize,
    start: u32,
    cur: u32,
    target: u32,
    h: u32,
    seen: &mut Vec<u32>,
    stack: &mut Vec<u32>,
)
    requires
        ei < edges@.len(),
        edges@[ei as int] == (cur, h),
        !old(seen)@.contains(h),
        forall|k: int| 0 <= k < edges@.len() ==> spec_edge_targets(edges@).contains((#[trigger] edges@[k]).1),
        old(seen)@.to_set().subset_of(spec_wait_universe(edges@, start)),
        old(seen)@.contains(start),
        spec_wait_reaches(edges@, start, cur),
        forall|i: int| 0 <= i < old(stack)@.len() ==> old(seen)@.contains(#[trigger] old(stack)@[i]),
        forall|i: int| 0 <= i < old(seen)@.len() ==> spec_wait_reaches(edges@, start, #[trigger] old(seen)@[i]),
        forall|x: u32, y: u32|
            old(seen)@.contains(x) && !old(stack)@.contains(x) && x != cur && #[trigger] spec_edge_in(edges@, x, y) ==> old(seen)@.contains(y),
        forall|k: int| 0 <= k < ei && (#[trigger] edges@[k]).0 == cur ==> old(seen)@.contains(edges@[k].1),
        old(seen)@.contains(target) ==> old(stack)@.contains(target),
    ensures
        final(seen)@ == old(seen)@.push(h),
        final(seen)@.drop_last() == old(seen)@,
        final(stack)@ == old(stack)@.push(h),
        forall|z: u32| old(seen)@.contains(z) ==> final(seen)@.contains(z),
        old(seen)@.to_set().subset_of(final(seen)@.to_set()),
        final(seen)@.to_set().subset_of(spec_wait_universe(edges@, start)),
        final(seen)@.to_set().len() >= old(seen)@.to_set().len() + 1,
        final(seen)@.contains(start),
        (forall|i: int| 0 <= i < final(stack)@.len() ==> final(seen)@.contains(#[trigger] final(stack)@[i])),
        (forall|i: int| 0 <= i < final(seen)@.len() ==> spec_wait_reaches(edges@, start, #[trigger] final(seen)@[i])),
        (forall|x: u32, y: u32|
            final(seen)@.contains(x) && !final(stack)@.contains(x) && x != cur && #[trigger] spec_edge_in(edges@, x, y) ==> final(seen)@.contains(y)),
        (forall|k: int| 0 <= k < (ei + 1) as int && (#[trigger] edges@[k]).0 == cur ==> final(seen)@.contains(edges@[k].1)),
        final(seen)@.contains(target) ==> final(stack)@.contains(target),
{
    seen.push(h);
    stack.push(h);
    proof {
        assert(seen@.drop_last() =~= old(seen)@);
        assert(spec_edge_targets(edges@).contains(edges@[ei as int].1));
        assert(spec_wait_universe(edges@, start).contains(h));
        assert(spec_edge_in(edges@, cur, h));
        lemma_push_set_grows(old(seen)@.to_set(), old(seen)@, seen@, spec_wait_universe(edges@, start), h);
        lemma_extend_wait_path(edges@, start, cur, h);
        assert forall|k: int| 0 <= k < stack@.len() implies seen@.contains(#[trigger] stack@[k]) by {
            if k < old(stack)@.len() {
                assert(stack@[k] == old(stack)@[k]);
                assert(old(seen)@.contains(old(stack)@[k]));
            } else {
                assert(stack@[k] == h);
                assert(seen@.last() == h);
            }
        };
        assert forall|k: int| 0 <= k < (ei + 1) as int && (#[trigger] edges@[k]).0 == cur implies seen@.contains(edges@[k].1) by {
            if k < (ei as int) {
                assert(old(seen)@.contains(edges@[k].1));
            } else {
                assert(edges@[k].1 == h);
                assert(seen@.last() == h);
            }
        };
        assert(seen@.contains(target) ==> stack@.contains(target)) by {
            if seen@.contains(target) {
                if target == h {
                    assert(stack@.last() == h);
                } else {
                    assert(old(seen)@.contains(target));
                    assert(old(stack)@.contains(target));
                    let k = choose|k: int| 0 <= k < old(stack)@.len() && old(stack)@[k] == target;
                    assert(stack@[k] == target);
                }
            }
        };
        assert forall|x: u32, y: u32|
            seen@.contains(x) && !stack@.contains(x) && x != cur && #[trigger] spec_edge_in(edges@, x, y)
            implies seen@.contains(y) by {
            assert(stack@.last() == h);
            assert(x != h);
            assert(old(seen)@.contains(x));
            assert(!old(stack)@.contains(x)) by {
                if old(stack)@.contains(x) {
                    let k = choose|k: int| 0 <= k < old(stack)@.len() && old(stack)@[k] == x;
                    assert(stack@[k] == x);
                }
            };
            assert(old(seen)@.contains(y));
        };
    }
}

fn expand_wait_node(
    edges: &Vec<(u32, u32)>,
    start: u32,
    target: u32,
    stack: &mut Vec<u32>,
    seen: &mut Vec<u32>,
) -> (found: bool)
    requires
        old(stack)@.len() > 0,
        forall|k: int| 0 <= k < edges@.len() ==> spec_edge_targets(edges@).contains((#[trigger] edges@[k]).1),
        old(seen)@.to_set().subset_of(spec_wait_universe(edges@, start)),
        old(seen)@.contains(start),
        forall|i: int| 0 <= i < old(stack)@.len() ==> old(seen)@.contains(#[trigger] old(stack)@[i]),
        forall|i: int| 0 <= i < old(seen)@.len() ==> spec_wait_reaches(edges@, start, #[trigger] old(seen)@[i]),
        forall|x: u32, y: u32|
            old(seen)@.contains(x) && !old(stack)@.contains(x) && #[trigger] spec_edge_in(edges@, x, y) ==> old(seen)@.contains(y),
        old(seen)@.contains(target) ==> old(stack)@.contains(target),
    ensures
        found ==> spec_wait_reaches(edges@, start, target),
        !found ==> (
            final(seen)@.to_set().subset_of(spec_wait_universe(edges@, start))
            && final(seen)@.contains(start)
            && (forall|i: int| 0 <= i < final(stack)@.len() ==> final(seen)@.contains(#[trigger] final(stack)@[i]))
            && (forall|i: int| 0 <= i < final(seen)@.len() ==> spec_wait_reaches(edges@, start, #[trigger] final(seen)@[i]))
            && (forall|x: u32, y: u32|
                final(seen)@.contains(x) && !final(stack)@.contains(x) && #[trigger] spec_edge_in(edges@, x, y) ==> final(seen)@.contains(y))
            && (final(seen)@.contains(target) ==> final(stack)@.contains(target))
            && final(seen)@.to_set().len() <= spec_wait_universe(edges@, start).len()
            && (
                final(seen)@.to_set().len() > old(seen)@.to_set().len()
                || (final(seen)@.to_set().len() == old(seen)@.to_set().len() && final(stack)@.len() < old(stack)@.len())
            )
        ),
{
    let cur = stack.pop().unwrap();
    if cur == target {
        proof {
            assert(seen@.contains(target));
        }
        return true;
    }
    proof {
        assert(old(stack)@ == stack@.push(cur));
        assert(stack@.len() + 1 == old(stack)@.len());
        assert(seen@.to_set() == old(seen)@.to_set());
        assert forall|x: u32| x != cur && old(stack)@.contains(x) implies stack@.contains(x) by {
            let k = choose|k: int| 0 <= k < old(stack)@.len() && old(stack)@[k] == x;
            assert(k < old(stack)@.len() - 1);
            assert(stack@[k] == x);
        };
    }
    let elen = edges.len();
    let mut ei: usize = 0;
    while ei < elen
        invariant
            ei <= elen,
            elen == edges@.len(),
            forall|k: int| 0 <= k < edges@.len() ==> spec_edge_targets(edges@).contains((#[trigger] edges@[k]).1),
            old(seen)@.to_set().subset_of(seen@.to_set()),
            seen@.to_set().subset_of(spec_wait_universe(edges@, start)),
            seen@.to_set().len() > old(seen)@.to_set().len() || stack@ == old(stack)@.drop_last(),
            old(stack)@.drop_last().len() + 1 == old(stack)@.len(),
            seen@.contains(start),
            seen@.contains(cur),
            spec_wait_reaches(edges@, start, cur),
            forall|i: int| 0 <= i < stack@.len() ==> seen@.contains(#[trigger] stack@[i]),
            forall|i: int| 0 <= i < seen@.len() ==> spec_wait_reaches(edges@, start, #[trigger] seen@[i]),
            forall|x: u32, y: u32|
                seen@.contains(x) && !stack@.contains(x) && x != cur && #[trigger] spec_edge_in(edges@, x, y) ==> seen@.contains(y),
            forall|k: int| 0 <= k < ei && (#[trigger] edges@[k]).0 == cur ==> seen@.contains(edges@[k].1),
            seen@.contains(target) ==> stack@.contains(target),
        decreases elen - ei,
    {
        let edge = edges[ei];
        if edge.0 == cur {
            let h = edge.1;
            if !contains_u32(seen, h) {
                proof {
                    vstd::set_lib::lemma_len_subset(old(seen)@.to_set(), seen@.to_set());
                }
                push_seen_stack(edges, ei, start, cur, target, h, seen, stack);
                proof {
                    assert forall|z: u32| #[trigger] old(seen)@.to_set().contains(z) implies seen@.to_set().contains(z) by {
                        assert(seen@.drop_last().to_set().contains(z));
                    };
                }
            }
        }
        ei += 1;
    }
    proof {
        vstd::set_lib::lemma_len_subset(old(seen)@.to_set(), seen@.to_set());
        vstd::set_lib::lemma_len_subset(seen@.to_set(), spec_wait_universe(edges@, start));
    }
    false
}

fn can_reach_pid(edges: &Vec<(u32, u32)>, start: u32, target: u32) -> (found: bool)
    ensures
        found <==> spec_wait_reaches(edges@, start, target),
{
    if start == target {
        proof {
            let p0 = seq![start];
            assert(spec_wait_path(edges@, p0) && p0[0] == start && p0.last() == target);
        }
        return true;
    }
    proof {
        lemma_edge_targets_props(edges@, edges@.len() as int);
    }
    let mut stack: Vec<u32> = Vec::new();
    let mut seen: Vec<u32> = Vec::new();
    stack.push(start);
    seen.push(start);
    proof {
        let p0 = seq![start];
        assert(spec_wait_path(edges@, p0) && p0[0] == start && p0.last() == start);
        vstd::set_lib::lemma_len_subset(seen@.to_set(), spec_wait_universe(edges@, start));
    }

    while stack.len() > 0
        invariant
            forall|k: int| 0 <= k < edges@.len() ==> spec_edge_targets(edges@).contains((#[trigger] edges@[k]).1),
            seen@.to_set().subset_of(spec_wait_universe(edges@, start)),
            seen@.to_set().len() <= spec_wait_universe(edges@, start).len(),
            seen@.contains(start),
            forall|i: int| 0 <= i < stack@.len() ==> seen@.contains(#[trigger] stack@[i]),
            forall|i: int| 0 <= i < seen@.len() ==> spec_wait_reaches(edges@, start, #[trigger] seen@[i]),
            forall|x: u32, y: u32|
                seen@.contains(x) && !stack@.contains(x) && #[trigger] spec_edge_in(edges@, x, y) ==> seen@.contains(y),
            seen@.contains(target) ==> stack@.contains(target),
        decreases
            spec_wait_universe(edges@, start).len() - seen@.to_set().len(),
            stack@.len(),
    {
        if expand_wait_node(edges, start, target, &mut stack, &mut seen) {
            return true;
        }
    }

    proof {
        assert(!seen@.contains(target));
        assert(!spec_wait_reaches(edges@, start, target)) by {
            if spec_wait_reaches(edges@, start, target) {
                let p = choose|p: Seq<u32>| #[trigger] spec_wait_path(edges@, p) && p[0] == start && p.last() == target;
                lemma_closed_wait_set(edges@, seen@, p);
                assert(seen@.contains(target));
            }
        };
    }
    false
}

proof fn lemma_wait_cycle_from_update(
    old_edges: Seq<(u32, u32)>,
    new_edges: Seq<(u32, u32)>,
    my_pid: u32,
)
    requires
        !spec_wait_has_cycle(old_edges),
        forall|u: u32, v: u32| spec_edge_in(new_edges, u, v) && u != my_pid ==> spec_edge_in(old_edges, u, v),
        forall|v: u32| spec_edge_in(new_edges, my_pid, v) ==> !spec_wait_reaches(old_edges, v, my_pid),
    ensures
        !spec_wait_has_cycle(new_edges),
{
    if spec_wait_has_cycle(new_edges) {
        let c = choose|c: Seq<u32>| #[trigger] spec_wait_path(new_edges, c) && c.len() >= 2 && c[0] == c.last();
        if !exists|k: int| 0 <= k < c.len() - 1 && #[trigger] c[k] == my_pid {
            assert(spec_wait_path(old_edges, c)) by {
                assert forall|i: int| 0 <= i < c.len() - 1 implies spec_edge_in(old_edges, #[trigger] c[i], c[i + 1]) by {
                    assert(spec_edge_in(new_edges, c[i], c[i + 1]));
                    assert(c[i] != my_pid);
                };
            };
            assert(spec_wait_has_cycle(old_edges));
        } else {
            let k = choose|k: int| 0 <= k < c.len() - 1 && #[trigger] c[k] == my_pid;
            let rot = c.subrange(k + 1, c.len() as int).add(c.subrange(1, k + 1));
            assert(rot.len() == c.len() - 1);
            assert(rot[0] == c[k + 1]);
            assert(rot.last() == my_pid);
            assert(spec_edge_in(new_edges, my_pid, rot[0]));
            assert(spec_wait_path(new_edges, rot)) by {
                assert forall|i: int| 0 <= i < rot.len() - 1 implies spec_edge_in(new_edges, #[trigger] rot[i], rot[i + 1]) by {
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
            let first_m = lemma_first_pid_occurrence(rot, my_pid);
            let p = rot.subrange(0, first_m + 1);
            assert(spec_wait_path(old_edges, p)) by {
                assert forall|i: int| 0 <= i < p.len() - 1 implies spec_edge_in(old_edges, #[trigger] p[i], p[i + 1]) by {
                    assert(p[i] == rot[i] && rot[i] != my_pid);
                    assert(spec_edge_in(new_edges, rot[i], rot[i + 1]));
                };
            };
            assert(p[0] == rot[0] && p.last() == my_pid);
            assert(spec_wait_reaches(old_edges, rot[0], my_pid));
        }
    }
}

proof fn lemma_first_pid_occurrence(s: Seq<u32>, target: u32) -> (idx: int)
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
        let sub_idx = lemma_first_pid_occurrence(sub, target);
        assert forall|j: int| 0 <= j < 1 + sub_idx implies s[j] != target by {
            if j > 0 {
                assert(s[j] == sub[j - 1]);
            }
        };
        1 + sub_idx
    }
}

pub open spec fn spec_edges_updated(
    old_edges: Seq<(u32, u32)>,
    new_edges: Seq<(u32, u32)>,
    my_pid: u32,
    blockers: Seq<u32>,
) -> bool {
    (forall|u: u32, v: u32|
        spec_edge_in(new_edges, u, v) <==> (
            (u != my_pid && spec_edge_in(old_edges, u, v))
            || (u == my_pid && (exists|i: int| 0 <= i < blockers.len() && #[trigger] blockers[i] == v))
        ))
}

proof fn lemma_cycle_without_edge_prefix(
    old_edges: Seq<(u32, u32)>,
    cand_edges: Seq<(u32, u32)>,
    my_pid: u32,
    blocker: u32,
)
    requires
        spec_edge_in(cand_edges, my_pid, blocker),
        forall|u: u32, v: u32| u != my_pid ==> (spec_edge_in(old_edges, u, v) ==> spec_edge_in(cand_edges, u, v)),
        spec_wait_reaches(old_edges, blocker, my_pid),
    ensures
        spec_wait_has_cycle(cand_edges),
{
    let p = choose|p: Seq<u32>| #[trigger] spec_wait_path(old_edges, p) && p[0] == blocker && p.last() == my_pid;
    let first_m = lemma_first_pid_occurrence(p, my_pid);
    let cyc = seq![my_pid].add(p.subrange(0, first_m + 1));
    assert(cyc.len() >= 2);
    assert(cyc[0] == my_pid);
    assert(cyc.last() == my_pid);
    assert(spec_wait_path(cand_edges, cyc)) by {
        assert forall|i: int| 0 <= i < cyc.len() - 1 implies spec_edge_in(cand_edges, #[trigger] cyc[i], cyc[i + 1]) by {
            if i == 0 {
                assert(cyc[0] == my_pid && cyc[1] == p[0] && p[0] == blocker);
            } else {
                let pi = i - 1;
                assert(0 <= pi < first_m);
                assert(cyc[i] == p[pi] && cyc[i + 1] == p[pi + 1]);
                assert(p[pi] != my_pid);
                assert(spec_edge_in(old_edges, p[pi], p[pi + 1]));
            }
        };
    };
    assert(spec_wait_has_cycle(cand_edges));
}

pub fn clear_wait_edges(edges: &mut Vec<(u32, u32)>, waiter: u32)
    ensures
        forall|k: int| 0 <= k < final(edges)@.len() ==> (#[trigger] final(edges)@[k]).0 != waiter,
        forall|u: u32, v: u32| spec_edge_in(final(edges)@, u, v) <==> (u != waiter && spec_edge_in(old(edges)@, u, v)),
        !spec_wait_has_cycle(old(edges)@) ==> !spec_wait_has_cycle(final(edges)@),
{
    let mut next: Vec<(u32, u32)> = Vec::new();
    let n = edges.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == old(edges)@.len(),
            edges@ == old(edges)@,
            forall|k: int| 0 <= k < next@.len() ==> (
                (#[trigger] next@[k]).0 != waiter
                && spec_edge_in(old(edges)@, next@[k].0, next@[k].1)
            ),
            forall|j: int| 0 <= j < i && (#[trigger] old(edges)@[j]).0 != waiter ==>
                spec_edge_in(next@, old(edges)@[j].0, old(edges)@[j].1),
        decreases n - i,
    {
        let e = edges[i];
        if e.0 != waiter {
            let ghost prev = next@;
            next.push(e);
            proof {
                assert(next@[next@.len() - 1] == e);
                assert forall|j: int| 0 <= j < i + 1 && (#[trigger] old(edges)@[j]).0 != waiter implies
                    spec_edge_in(next@, old(edges)@[j].0, old(edges)@[j].1) by {
                    if j < i as int {
                        let ej = old(edges)@[j];
                        assert(spec_edge_in(prev, ej.0, ej.1));
                        let k = choose|k: int| 0 <= k < prev.len() && (#[trigger] prev[k]).0 == ej.0 && prev[k].1 == ej.1;
                        assert(next@[k] == prev[k]);
                    }
                };
            }
        }
        i += 1;
    }
    *edges = next;
    proof {
        assert forall|u: u32, v: u32|
            spec_edge_in(edges@, u, v) <==> (u != waiter && spec_edge_in(old(edges)@, u, v)) by {
            if spec_edge_in(edges@, u, v) {
                let k = choose|k: int| 0 <= k < edges@.len() && (#[trigger] edges@[k]).0 == u && edges@[k].1 == v;
                assert(edges@[k].0 != waiter);
            }
            if u != waiter && spec_edge_in(old(edges)@, u, v) {
                let j = choose|j: int| 0 <= j < n && (#[trigger] old(edges)@[j]).0 == u && old(edges)@[j].1 == v;
                assert(spec_edge_in(edges@, old(edges)@[j].0, old(edges)@[j].1));
            }
        };
        if !spec_wait_has_cycle(old(edges)@) && spec_wait_has_cycle(edges@) {
            let c = choose|c: Seq<u32>| #[trigger] spec_wait_path(edges@, c) && c.len() >= 2 && c[0] == c.last();
            assert(spec_wait_path(old(edges)@, c)) by {
                assert forall|k: int| 0 <= k < c.len() - 1 implies spec_edge_in(old(edges)@, #[trigger] c[k], c[k + 1]) by {
                    assert(spec_edge_in(edges@, c[k], c[k + 1]));
                };
            };
        }
    }
}

pub fn update_wait_edges(edges: &mut Vec<(u32, u32)>, my_pid: u32, blockers: &[u32]) -> (ok: bool)
    ensures
        !ok ==> final(edges)@ == old(edges)@,
        !ok ==> (exists|i: int| 0 <= i < blockers@.len() && spec_wait_reaches(old(edges)@, #[trigger] blockers@[i], my_pid)),
        !ok ==> (exists|i: int| 0 <= i < blockers@.len() && #[trigger] spec_wait_has_cycle(old(edges)@.push((my_pid, blockers@[i])))),
        ok ==> (forall|i: int| 0 <= i < blockers@.len() ==> !spec_wait_reaches(old(edges)@, #[trigger] blockers@[i], my_pid)),
        ok ==> spec_edges_updated(old(edges)@, final(edges)@, my_pid, blockers@),
        (!spec_wait_has_cycle(old(edges)@) && ok) ==> !spec_wait_has_cycle(final(edges)@),
        (!spec_wait_has_cycle(old(edges)@)) ==> (
            !ok <==> (exists|i: int| 0 <= i < blockers@.len() && #[trigger] spec_wait_has_cycle(old(edges)@.push((my_pid, blockers@[i]))))
        ),
        (!spec_wait_has_cycle(old(edges)@)) ==> (
            forall|cand: Seq<(u32, u32)>| spec_edges_updated(old(edges)@, cand, my_pid, blockers@) ==> (!ok <==> spec_wait_has_cycle(cand))
        ),
{
    let blen = blockers.len();
    let mut bi: usize = 0;
    while bi < blen
        invariant
            bi <= blen,
            blen == blockers@.len(),
            edges@ == old(edges)@,
            forall|i: int| 0 <= i < bi ==> !spec_wait_reaches(old(edges)@, #[trigger] blockers@[i], my_pid),
        decreases blen - bi,
    {
        if can_reach_pid(edges, blockers[bi], my_pid) {
            proof {
                let p = choose|p: Seq<u32>| #[trigger] spec_wait_path(old(edges)@, p) && p[0] == blockers@[bi as int] && p.last() == my_pid;
                let added = old(edges)@.push((my_pid, blockers@[bi as int]));
                assert(added[added.len() - 1] == (my_pid, blockers@[bi as int]));
                assert(spec_edge_in(added, my_pid, blockers@[bi as int]));
                assert forall|u: u32, v: u32| u != my_pid && spec_edge_in(old(edges)@, u, v) implies spec_edge_in(added, u, v) by {
                    let k = choose|k: int| 0 <= k < old(edges)@.len() && (#[trigger] old(edges)@[k]).0 == u && old(edges)@[k].1 == v;
                    assert(added[k] == old(edges)@[k]);
                };
                lemma_cycle_without_edge_prefix(old(edges)@, added, my_pid, blockers@[bi as int]);
                assert forall|cand: Seq<(u32, u32)>| spec_edges_updated(old(edges)@, cand, my_pid, blockers@) implies spec_wait_has_cycle(cand) by {
                    assert(0 <= (bi as int) < blockers@.len() && blockers@[bi as int] == blockers@[bi as int]);
                    assert(spec_edge_in(cand, my_pid, blockers@[bi as int]));
                    lemma_cycle_without_edge_prefix(old(edges)@, cand, my_pid, blockers@[bi as int]);
                };
            }
            return false;
        }
        bi += 1;
    }

    let mut next: Vec<(u32, u32)> = Vec::new();
    let elen = edges.len();
    let mut ei: usize = 0;
    while ei < elen
        invariant
            ei <= elen,
            elen == old(edges)@.len(),
            edges@ == old(edges)@,
            forall|k: int| 0 <= k < next@.len() ==> (
                (#[trigger] next@[k]).0 != my_pid
                && spec_edge_in(old(edges)@, next@[k].0, next@[k].1)
            ),
            forall|j: int| 0 <= j < ei && (#[trigger] old(edges)@[j]).0 != my_pid ==>
                spec_edge_in(next@, old(edges)@[j].0, old(edges)@[j].1),
        decreases elen - ei,
    {
        let e = edges[ei];
        if e.0 != my_pid {
            let ghost prev = next@;
            next.push(e);
            proof {
                assert(old(edges)@[ei as int] == e);
                assert(next@[next@.len() - 1] == e);
                assert forall|j: int| 0 <= j < ei + 1 && (#[trigger] old(edges)@[j]).0 != my_pid implies
                    spec_edge_in(next@, old(edges)@[j].0, old(edges)@[j].1) by {
                    if j < ei as int {
                        let ej = old(edges)@[j];
                        assert(spec_edge_in(prev, ej.0, ej.1));
                        let k = choose|k: int| 0 <= k < prev.len() && (#[trigger] prev[k]).0 == ej.0 && prev[k].1 == ej.1;
                        assert(next@[k] == prev[k]);
                    }
                };
            }
        }
        ei += 1;
    }
    proof {
        assert forall|u: u32, v: u32| u != my_pid && spec_edge_in(old(edges)@, u, v) implies spec_edge_in(next@, u, v) by {
            let j = choose|j: int| 0 <= j < elen && (#[trigger] old(edges)@[j]).0 == u && old(edges)@[j].1 == v;
            assert(spec_edge_in(next@, old(edges)@[j].0, old(edges)@[j].1));
        };
    }

    let mut bj: usize = 0;
    while bj < blen
        invariant
            bj <= blen,
            blen == blockers@.len(),
            forall|u: u32, v: u32|
                u != my_pid && spec_edge_in(old(edges)@, u, v) ==> spec_edge_in(next@, u, v),
            forall|i: int| 0 <= i < bj ==> spec_edge_in(next@, my_pid, #[trigger] blockers@[i]),
            forall|k: int| 0 <= k < next@.len() ==> (
                ((#[trigger] next@[k]).0 != my_pid && spec_edge_in(old(edges)@, next@[k].0, next@[k].1))
                || (next@[k].0 == my_pid && (exists|i: int| 0 <= i < bj && #[trigger] blockers@[i] == next@[k].1))
            ),
        decreases blen - bj,
    {
        let ghost prev_next = next@;
        next.push((my_pid, blockers[bj]));
        proof {
            assert(next@[next@.len() - 1] == (my_pid, blockers@[bj as int]));
            assert forall|u: u32, v: u32| u != my_pid && spec_edge_in(old(edges)@, u, v) implies spec_edge_in(next@, u, v) by {
                assert(spec_edge_in(prev_next, u, v));
                let k = choose|k: int| 0 <= k < prev_next.len() && (#[trigger] prev_next[k]).0 == u && prev_next[k].1 == v;
                assert(next@[k] == prev_next[k]);
            };
            assert forall|i: int| 0 <= i < bj implies spec_edge_in(next@, my_pid, #[trigger] blockers@[i]) by {
                assert(spec_edge_in(prev_next, my_pid, blockers@[i]));
                let k = choose|k: int| 0 <= k < prev_next.len() && (#[trigger] prev_next[k]).0 == my_pid && prev_next[k].1 == blockers@[i];
                assert(next@[k] == prev_next[k]);
            };
        }
        bj += 1;
    }

    *edges = next;
    proof {
        assert(spec_edges_updated(old(edges)@, edges@, my_pid, blockers@)) by {
            assert forall|u: u32, v: u32|
                spec_edge_in(edges@, u, v) <==> (
                    (u != my_pid && spec_edge_in(old(edges)@, u, v))
                    || (u == my_pid && (exists|i: int| 0 <= i < blockers@.len() && #[trigger] blockers@[i] == v))
                ) by {
                if spec_edge_in(edges@, u, v) {
                    let k = choose|k: int| 0 <= k < edges@.len() && (#[trigger] edges@[k]).0 == u && edges@[k].1 == v;
                    assert(0 <= k < edges@.len());
                }
            };
        };
        if !spec_wait_has_cycle(old(edges)@) {
            assert forall|cand: Seq<(u32, u32)>| spec_edges_updated(old(edges)@, cand, my_pid, blockers@)
                implies !spec_wait_has_cycle(cand) by {
                assert forall|u: u32, v: u32| spec_edge_in(cand, u, v) && u != my_pid
                    implies spec_edge_in(old(edges)@, u, v) by {
                    assert(spec_edge_in(cand, u, v));
                };
                assert forall|v: u32| spec_edge_in(cand, my_pid, v)
                    implies !spec_wait_reaches(old(edges)@, v, my_pid) by {
                    let bi2 = choose|bi2: int| 0 <= bi2 < blockers@.len() && #[trigger] blockers@[bi2] == v;
                    assert(!spec_wait_reaches(old(edges)@, blockers@[bi2], my_pid));
                };
                lemma_wait_cycle_from_update(old(edges)@, cand, my_pid);
            };
            assert forall|i: int| 0 <= i < blockers@.len()
                implies !spec_wait_has_cycle(old(edges)@.push((my_pid, blockers@[i]))) by {
                let single = old(edges)@.push((my_pid, blockers@[i]));
                assert forall|u: u32, v: u32| spec_edge_in(single, u, v) && u != my_pid
                    implies spec_edge_in(old(edges)@, u, v) by {
                    let k = choose|k: int| 0 <= k < single.len() && (#[trigger] single[k]).0 == u && single[k].1 == v;
                    if k == old(edges)@.len() {
                        assert(false);
                    } else {
                        assert(single[k] == old(edges)@[k]);
                    }
                };
                assert forall|v: u32| spec_edge_in(single, my_pid, v)
                    implies !spec_wait_reaches(old(edges)@, v, my_pid) by {
                    let k = choose|k: int| 0 <= k < single.len() && (#[trigger] single[k]).0 == my_pid && single[k].1 == v;
                    if k == old(edges)@.len() {
                        assert(v == blockers@[i]);
                    } else {
                        let c0 = seq![my_pid, v];
                        assert(spec_wait_path(old(edges)@, c0)) by {
                            assert(old(edges)@[k] == (my_pid, v));
                        };
                        if spec_wait_reaches(old(edges)@, v, my_pid) {
                            let p = choose|p: Seq<u32>| #[trigger] spec_wait_path(old(edges)@, p) && p[0] == v && p.last() == my_pid;
                            let cyc = seq![my_pid].add(p);
                            assert(cyc.len() >= 2 && cyc[0] == cyc.last());
                            assert(spec_wait_path(old(edges)@, cyc)) by {
                                assert forall|ci: int| 0 <= ci < cyc.len() - 1 implies spec_edge_in(old(edges)@, #[trigger] cyc[ci], cyc[ci + 1]) by {
                                    if ci == 0 {
                                        assert(old(edges)@[k] == (my_pid, v));
                                    } else {
                                        assert(cyc[ci] == p[ci - 1] && cyc[ci + 1] == p[ci]);
                                    }
                                };
                            };
                            assert(spec_wait_has_cycle(old(edges)@));
                        }
                    }
                };
                lemma_wait_cycle_from_update(old(edges)@, single, my_pid);
            };
        }
    }
    true
}

proof fn lemma_byte_lock_rec_range(s: Seq<RangeLock>, i: int, p: int, n: int)
    requires
        spec_all_valid_locks(s),
        spec_owner_disjoint(s),
        0 <= i < n <= s.len(),
        (s[i].start as int) <= p && p <= (s[i].end as int),
    ensures
        spec_owner_byte_lock_rec(s, s[i].owner, p, n) == s[i].ltype,
    decreases n - i,
{
    reveal(spec_owner_byte_lock_rec);
    if n - 1 == i {
    } else {
        let r = s[n - 1];
        if spec_owner_eq(r.owner, s[i].owner) {
            assert(0 <= i < n - 1 < s.len());
            assert(!spec_ranges_overlap(s[i].start, s[i].end, r.start, r.end));
            assert(!(r.start as int <= p && p <= r.end as int));
        }
        lemma_byte_lock_rec_range(s, i, p, n - 1);
    }
}

proof fn lemma_range_at_byte(s: Seq<RangeLock>, i: int, p: int)
    requires
        spec_all_valid_locks(s),
        spec_owner_disjoint(s),
        0 <= i < s.len(),
        (s[i].start as int) <= p && p <= (s[i].end as int),
    ensures
        spec_owner_byte_lock(s, s[i].owner, p) == s[i].ltype,
{
    lemma_byte_lock_rec_range(s, i, p, s.len() as int);
}

proof fn lemma_byte_lock_witness_rec(s: Seq<RangeLock>, owner: LockOwner, p: int, n: int) -> (k: int)
    requires
        0 <= n <= s.len(),
        spec_owner_byte_lock_rec(s, owner, p, n) != F_UNLCK,
    ensures
        0 <= k < n,
        spec_owner_eq(s[k].owner, owner),
        (s[k].start as int) <= p && p <= (s[k].end as int),
        s[k].ltype == spec_owner_byte_lock_rec(s, owner, p, n),
    decreases n,
{
    reveal(spec_owner_byte_lock_rec);
    if n <= 0 {
        0
    } else {
        let r = s[n - 1];
        if spec_owner_eq(r.owner, owner) && (r.start as int) <= p && p <= (r.end as int) {
            n - 1
        } else {
            lemma_byte_lock_witness_rec(s, owner, p, n - 1)
        }
    }
}

proof fn lemma_byte_lock_witness(s: Seq<RangeLock>, owner: LockOwner, p: int) -> (k: int)
    requires
        spec_owner_byte_lock(s, owner, p) != F_UNLCK,
    ensures
        0 <= k < s.len(),
        spec_owner_eq(s[k].owner, owner),
        (s[k].start as int) <= p && p <= (s[k].end as int),
        s[k].ltype == spec_owner_byte_lock(s, owner, p),
{
    lemma_byte_lock_witness_rec(s, owner, p, s.len() as int)
}

pub proof fn lemma_apply_owner_range_conflict_free(
    old_s: Seq<RangeLock>,
    new_s: Seq<RangeLock>,
    owner: LockOwner,
    ltype: i16,
    start: i64,
    end: i64,
)
    requires
        ltype == F_RDLCK || ltype == F_WRLCK || ltype == F_UNLCK,
        spec_valid_range(start, end),
        spec_all_valid_locks(old_s),
        spec_owner_disjoint(old_s),
        spec_no_cross_owner_conflicts(old_s),
        spec_all_valid_locks(new_s),
        spec_owner_disjoint(new_s),
        forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
            #[trigger] spec_owner_byte_lock(new_s, other, p)
            == spec_owner_byte_lock(old_s, other, p)
        ),
        forall|p: int| (p < (start as int) || p > (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(new_s, owner, p)
            == spec_owner_byte_lock(old_s, owner, p)
        ),
        forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
            #[trigger] spec_owner_byte_lock(new_s, owner, p) == ltype
        ),
        ltype != F_UNLCK ==> (
            forall|k: int| 0 <= k < old_s.len() ==> !spec_conflicts(owner, ltype, start, end, #[trigger] old_s[k])
        ),
    ensures
        spec_no_cross_owner_conflicts(new_s),
{
    assert forall|i: int, j: int| 0 <= i < new_s.len() && 0 <= j < new_s.len() implies
        !spec_conflicts((#[trigger] new_s[i]).owner, new_s[i].ltype, new_s[i].start, new_s[i].end, #[trigger] new_s[j]) by {
        if spec_conflicts(new_s[i].owner, new_s[i].ltype, new_s[i].start, new_s[i].end, new_s[j]) {
            let ri = new_s[i];
            let rj = new_s[j];
            assert(spec_valid_range_lock(ri) && spec_valid_range_lock(rj));
            let p: int = if ri.start >= rj.start { ri.start as int } else { rj.start as int };
            assert((ri.start as int) <= p && p <= (ri.end as int));
            assert((rj.start as int) <= p && p <= (rj.end as int));
            lemma_range_at_byte(new_s, i, p);
            lemma_range_at_byte(new_s, j, p);
            assert(ri.ltype != F_UNLCK && rj.ltype != F_UNLCK);
            assert(!spec_owner_eq(ri.owner, rj.owner));
            let i_is_new_written = spec_owner_eq(ri.owner, owner) && (start as int) <= p && p <= (end as int);
            let j_is_new_written = spec_owner_eq(rj.owner, owner) && (start as int) <= p && p <= (end as int);
            if i_is_new_written {
                assert(ri.ltype == spec_owner_byte_lock(new_s, owner, p));
                assert(ri.ltype == ltype);
                assert(!spec_owner_eq(rj.owner, owner));
                assert(spec_owner_byte_lock(old_s, rj.owner, p) == rj.ltype);
                let kj = lemma_byte_lock_witness(old_s, rj.owner, p);
                assert(spec_ranges_overlap(start, end, old_s[kj].start, old_s[kj].end));
                assert(spec_conflicts(owner, ltype, start, end, old_s[kj]));
            } else if j_is_new_written {
                assert(rj.ltype == spec_owner_byte_lock(new_s, owner, p));
                assert(rj.ltype == ltype);
                assert(!spec_owner_eq(ri.owner, owner));
                assert(spec_owner_byte_lock(old_s, ri.owner, p) == ri.ltype);
                let ki = lemma_byte_lock_witness(old_s, ri.owner, p);
                assert(spec_ranges_overlap(start, end, old_s[ki].start, old_s[ki].end));
                assert(!spec_lock_types_compatible(ltype, old_s[ki].ltype));
                assert(spec_conflicts(owner, ltype, start, end, old_s[ki]));
            } else {
                assert(spec_owner_byte_lock(old_s, ri.owner, p) == ri.ltype);
                assert(spec_owner_byte_lock(old_s, rj.owner, p) == rj.ltype);
                let ki = lemma_byte_lock_witness(old_s, ri.owner, p);
                let kj = lemma_byte_lock_witness(old_s, rj.owner, p);
                assert(spec_ranges_overlap(old_s[ki].start, old_s[ki].end, old_s[kj].start, old_s[kj].end));
                assert(spec_conflicts(old_s[ki].owner, old_s[ki].ltype, old_s[ki].start, old_s[ki].end, old_s[kj]));
            }
        }
    };
}

pub struct FileLocks {
    pub ranges: Vec<RangeLock>,
    pub flocks: Vec<FlockEntry>,
    pub gen: u64,
}

impl FileLocks {
    pub open spec fn spec_wf(&self) -> bool {
        spec_all_valid_locks(self.ranges@)
            && spec_owner_disjoint(self.ranges@)
            && spec_no_cross_owner_conflicts(self.ranges@)
            && spec_flock_conflict_free(self.flocks@)
    }

    pub fn new() -> (out: Self)
        ensures
            out.spec_wf(),
            out.ranges@.len() == 0,
            out.flocks@.len() == 0,
            out.gen == 0u64,
    {
        FileLocks {
            ranges: Vec::new(),
            flocks: Vec::new(),
            gen: 0,
        }
    }

    pub fn getlk(&self, owner: LockOwner, ltype: i16, start: i64, end: i64) -> (out: Option<RangeLock>)
        requires
            self.spec_wf(),
        ensures
            out.is_some() ==> spec_conflicts(owner, ltype, start, end, out.unwrap()),
            out.is_none() ==> (
                forall|i: int| 0 <= i < self.ranges@.len() ==> !spec_conflicts(owner, ltype, start, end, #[trigger] self.ranges@[i])
            ),
    {
        let n = self.ranges.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.ranges@.len(),
                forall|k: int| 0 <= k < i ==> !spec_conflicts(owner, ltype, start, end, #[trigger] self.ranges@[k]),
            decreases n - i,
        {
            let r = self.ranges[i];
            if conflicts(owner, ltype, start, end, &r) {
                return Some(r);
            }
            i += 1;
        }
        None
    }

    pub fn unlock(&mut self, owner: LockOwner, start: i64, end: i64, pid: i32)
        requires
            old(self).spec_wf(),
            spec_valid_range(start, end),
        ensures
            final(self).spec_wf(),
            spec_owner_disjoint(final(self).ranges@),
            spec_no_cross_owner_conflicts(final(self).ranges@),
            final(self).flocks@ == old(self).flocks@,
            forall|p: int| ((start as int) <= p && p <= (end as int)) ==> (
                #[trigger] spec_owner_byte_lock(final(self).ranges@, owner, p) == F_UNLCK
            ),
            forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> (
                #[trigger] spec_owner_byte_lock(final(self).ranges@, other, p)
                == spec_owner_byte_lock(old(self).ranges@, other, p)
            ),
            forall|p: int| (p < (start as int) || p > (end as int)) ==> (
                #[trigger] spec_owner_byte_lock(final(self).ranges@, owner, p)
                == spec_owner_byte_lock(old(self).ranges@, owner, p)
            ),
    {
        let ghost old_ranges = self.ranges@;
        apply_owner_range(&mut self.ranges, owner, F_UNLCK, start, end, pid);
        self.gen = self.gen.wrapping_add(1);
        proof {
            lemma_apply_owner_range_conflict_free(old_ranges, self.ranges@, owner, F_UNLCK, start, end);
        }
    }

    pub fn setlk(
        &mut self,
        owner: LockOwner,
        ltype: i16,
        start: i64,
        end: i64,
        pid: i32,
    ) -> (res: Result<(), Vec<u32>>)
        requires
            old(self).spec_wf(),
            ltype == F_RDLCK || ltype == F_WRLCK || ltype == F_UNLCK,
            spec_valid_range(start, end),
        ensures
            final(self).spec_wf(),
            spec_owner_disjoint(final(self).ranges@),
            spec_no_cross_owner_conflicts(final(self).ranges@),
            final(self).flocks@ == old(self).flocks@,
            res.is_err() ==> (
                final(self).ranges@ == old(self).ranges@
                && final(self).flocks@ == old(self).flocks@
                && final(self).gen == old(self).gen
                && (exists|i: int| 0 <= i < old(self).ranges@.len() && spec_conflicts(owner, ltype, start, end, #[trigger] old(self).ranges@[i]))
            ),
            res.is_ok() ==> (
                (forall|p: int| ((start as int) <= p && p <= (end as int)) ==> #[trigger] spec_owner_byte_lock(final(self).ranges@, owner, p) == ltype)
                && (forall|other: LockOwner, p: int| !spec_owner_eq(other, owner) ==> #[trigger] spec_owner_byte_lock(final(self).ranges@, other, p) == spec_owner_byte_lock(old(self).ranges@, other, p))
                && (forall|p: int| (p < (start as int) || p > (end as int)) ==> #[trigger] spec_owner_byte_lock(final(self).ranges@, owner, p) == spec_owner_byte_lock(old(self).ranges@, owner, p))
            ),
    {
        if ltype == F_UNLCK {
            self.unlock(owner, start, end, pid);
            return Ok(());
        }
        let n = self.ranges.len();
        let mut blockers: Vec<u32> = Vec::new();
        let mut any_conflict = false;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.ranges@.len(),
                self.spec_wf(),
                !any_conflict ==> (forall|k: int| 0 <= k < i ==> !spec_conflicts(owner, ltype, start, end, #[trigger] self.ranges@[k])),
                any_conflict ==> (exists|k: int| 0 <= k < i && spec_conflicts(owner, ltype, start, end, #[trigger] self.ranges@[k])),
            decreases n - i,
        {
            let r = self.ranges[i];
            if conflicts(owner, ltype, start, end, &r) {
                any_conflict = true;
                if r.pid > 0 {
                    blockers.push(r.pid as u32);
                }
            }
            i += 1;
        }
        if any_conflict {
            return Err(blockers);
        }
        let ghost old_ranges = self.ranges@;
        apply_owner_range(&mut self.ranges, owner, ltype, start, end, pid);
        self.gen = self.gen.wrapping_add(1);
        proof {
            lemma_apply_owner_range_conflict_free(old_ranges, self.ranges@, owner, ltype, start, end);
        }
        Ok(())
    }

    pub fn release_owner(&mut self, owner: LockOwner) -> (changed: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            spec_owner_disjoint(final(self).ranges@),
            spec_no_cross_owner_conflicts(final(self).ranges@),
            final(self).flocks@ == old(self).flocks@,
            forall|k: int| 0 <= k < final(self).ranges@.len() ==> !spec_owner_eq((#[trigger] final(self).ranges@[k]).owner, owner),
    {
        let n = self.ranges.len();
        let mut kept: Vec<RangeLock> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == old(self).ranges@.len(),
                self.ranges@ == old(self).ranges@,
                old(self).spec_wf(),
                spec_all_valid_locks(kept@),
                spec_owner_disjoint(kept@),
                spec_no_cross_owner_conflicts(kept@),
                forall|k: int| 0 <= k < kept@.len() ==> (
                    !spec_owner_eq((#[trigger] kept@[k]).owner, owner)
                    && (exists|idx: int| 0 <= idx < i && old(self).ranges@[idx] == kept@[k])
                ),
            decreases n - i,
        {
            let r = self.ranges[i];
            if !owner_eq(r.owner, owner) {
                let ghost prev = kept@;
                kept.push(r);
                proof {
                    assert forall|a: int, b: int|
                        0 <= a < b < kept@.len() && spec_owner_eq((#[trigger] kept@[a]).owner, (#[trigger] kept@[b]).owner)
                        implies !spec_ranges_overlap(kept@[a].start, kept@[a].end, kept@[b].start, kept@[b].end) by {
                        if b < prev.len() {
                            assert(kept@[a] == prev[a] && kept@[b] == prev[b]);
                        } else {
                            assert(kept@[b] == r && kept@[a] == prev[a]);
                            let idx = choose|idx: int| 0 <= idx < (i as int) && old(self).ranges@[idx] == prev[a];
                            assert(0 <= idx < (i as int) < n);
                            assert(old(self).ranges@[i as int] == r);
                        }
                    };
                    assert forall|a: int, b: int|
                        0 <= a < kept@.len() && 0 <= b < kept@.len()
                        implies !spec_conflicts((#[trigger] kept@[a]).owner, kept@[a].ltype, kept@[a].start, kept@[a].end, #[trigger] kept@[b]) by {
                        if a < prev.len() && b < prev.len() {
                            assert(kept@[a] == prev[a] && kept@[b] == prev[b]);
                        } else if a < prev.len() {
                            assert(kept@[a] == prev[a] && kept@[b] == r);
                            let idx = choose|idx: int| 0 <= idx < (i as int) && old(self).ranges@[idx] == prev[a];
                            assert(old(self).ranges@[i as int] == r);
                        } else if b < prev.len() {
                            assert(kept@[b] == prev[b] && kept@[a] == r);
                            let idx = choose|idx: int| 0 <= idx < (i as int) && old(self).ranges@[idx] == prev[b];
                            assert(old(self).ranges@[i as int] == r);
                        } else {
                            assert(kept@[a] == r && kept@[b] == r);
                        }
                    };
                }
            }
            i += 1;
        }
        let changed = kept.len() != n;
        self.ranges = kept;
        if changed {
            self.gen = self.gen.wrapping_add(1);
        }
        changed
    }

    pub fn flock_can_acquire(&self, file_id: usize, exclusive: bool) -> (ok: bool)
        requires
            self.spec_wf(),
        ensures
            ok <==> (forall|k: int| 0 <= k < self.flocks@.len() ==> !(
                (#[trigger] self.flocks@[k]).file_id != file_id
                && (exclusive || self.flocks@[k].exclusive)
            )),
    {
        let n = self.flocks.len();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.flocks@.len(),
                forall|k: int| 0 <= k < i ==> !(
                    (#[trigger] self.flocks@[k]).file_id != file_id
                    && (exclusive || self.flocks@[k].exclusive)
                ),
            decreases n - i,
        {
            let e = self.flocks[i];
            if flock_conflicts(file_id, exclusive, e.file_id, e.exclusive) {
                return false;
            }
            i += 1;
        }
        true
    }

    pub fn flock_unlock(&mut self, file_id: usize) -> (changed: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            spec_flock_conflict_free(final(self).flocks@),
            final(self).ranges@ == old(self).ranges@,
            forall|k: int| 0 <= k < final(self).flocks@.len() ==> (
                (#[trigger] final(self).flocks@[k]).file_id != file_id
                && (exists|idx: int| 0 <= idx < old(self).flocks@.len() && old(self).flocks@[idx] == final(self).flocks@[k])
            ),
    {
        let n = self.flocks.len();
        let mut kept: Vec<FlockEntry> = Vec::new();
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == old(self).flocks@.len(),
                self.flocks@ == old(self).flocks@,
                old(self).spec_wf(),
                spec_flock_conflict_free(kept@),
                forall|k: int| 0 <= k < kept@.len() ==> (
                    (#[trigger] kept@[k]).file_id != file_id
                    && (exists|idx: int| 0 <= idx < i && old(self).flocks@[idx] == kept@[k])
                ),
            decreases n - i,
        {
            let e = self.flocks[i];
            if e.file_id != file_id {
                let ghost prev = kept@;
                kept.push(e);
                proof {
                    assert forall|a: int, b: int| 0 <= a < b < kept@.len() implies (
                        (#[trigger] kept@[a]).file_id != (#[trigger] kept@[b]).file_id
                        && !kept@[a].exclusive
                        && !kept@[b].exclusive
                    ) by {
                        if b < prev.len() {
                            assert(kept@[a] == prev[a] && kept@[b] == prev[b]);
                        } else {
                            assert(kept@[b] == e && kept@[a] == prev[a]);
                            let idx = choose|idx: int| 0 <= idx < (i as int) && old(self).flocks@[idx] == prev[a];
                            assert(old(self).flocks@[i as int] == e);
                        }
                    };
                }
            }
            i += 1;
        }
        let changed = kept.len() != n;
        let ghost kept_seq = kept@;
        self.flocks = kept;
        proof {
            assert forall|k: int| 0 <= k < self.flocks@.len() implies (
                (#[trigger] self.flocks@[k]).file_id != file_id
                && (exists|idx: int| 0 <= idx < old(self).flocks@.len() && old(self).flocks@[idx] == self.flocks@[k])
            ) by {
                assert(kept_seq[k] == self.flocks@[k]);
                assert(kept_seq[k].file_id != file_id);
                let idx = choose|idx: int| 0 <= idx < (n as int) && old(self).flocks@[idx] == kept_seq[k];
                assert(0 <= idx < old(self).flocks@.len() && old(self).flocks@[idx] == self.flocks@[k]);
            };
        }
        changed
    }

    pub fn flock_try_lock(&mut self, file_id: usize, exclusive: bool) -> (acquired: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            spec_flock_conflict_free(final(self).flocks@),
            final(self).ranges@ == old(self).ranges@,
            !acquired ==> final(self).flocks@ == old(self).flocks@,
    {
        if !self.flock_can_acquire(file_id, exclusive) {
            return false;
        }
        let _ = self.flock_unlock(file_id);
        let ghost prev = self.flocks@;
        self.flocks.push(FlockEntry { file_id, exclusive });
        proof {
            assert forall|a: int, b: int| 0 <= a < b < self.flocks@.len() implies (
                (#[trigger] self.flocks@[a]).file_id != (#[trigger] self.flocks@[b]).file_id
                && !self.flocks@[a].exclusive
                && !self.flocks@[b].exclusive
            ) by {
                if b < prev.len() {
                    assert(self.flocks@[a] == prev[a] && self.flocks@[b] == prev[b]);
                } else {
                    assert(b == prev.len() && 0 <= a < prev.len());
                    assert(self.flocks@[a] == prev[a]);
                    let pa = prev[a];
                    assert(pa.file_id != file_id);
                    let idx = choose|idx: int| 0 <= idx < old(self).flocks@.len() && old(self).flocks@[idx] == pa;
                    assert(!exclusive && !pa.exclusive);
                }
            };
        }
        true
    }

    pub fn release_file(&mut self, file_id: usize) -> (changed: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            spec_owner_disjoint(final(self).ranges@),
            spec_no_cross_owner_conflicts(final(self).ranges@),
            spec_flock_conflict_free(final(self).flocks@),
            forall|k: int| 0 <= k < final(self).ranges@.len() ==> !spec_owner_eq((#[trigger] final(self).ranges@[k]).owner, LockOwner::Ofd(file_id)),
            forall|k: int| 0 <= k < final(self).flocks@.len() ==> (#[trigger] final(self).flocks@[k]).file_id != file_id,
    {
        let c1 = self.release_owner(LockOwner::Ofd(file_id));
        let c2 = self.flock_unlock(file_id);
        c1 || c2
    }
}

} // verus!
