// SPDX-License-Identifier: Apache-2.0
//! Verified namespace copy/unshare rules, UID/GID extent maps, and bidirectional PidMap.
extern crate alloc;
use alloc::vec::Vec;
use image_mm_sched::cgroup::{check_clone_userns_flags, ns_inum_from_id};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const CLONE_NEWNS: u64 = 0x0002_0000;
pub const CLONE_SYSVSEM: u64 = 0x0004_0000;
pub const CLONE_NEWCGROUP: u64 = 0x0200_0000;
pub const CLONE_NEWUTS: u64 = 0x0400_0000;
pub const CLONE_NEWIPC: u64 = 0x0800_0000;
pub const CLONE_NEWUSER: u64 = 0x1000_0000;
pub const CLONE_NEWPID: u64 = 0x2000_0000;
pub const CLONE_NEWNET: u64 = 0x4000_0000;
pub const CLONE_NEWTIME: u64 = 0x80;
/// The namespaces built here.
pub const BUILT: u64 = CLONE_NEWNS | CLONE_NEWCGROUP | CLONE_NEWUSER | CLONE_NEWUTS | CLONE_NEWIPC | CLONE_NEWNET | CLONE_NEWPID | CLONE_NEWTIME;
pub const ALL_NS: u64 = CLONE_NEWNS | CLONE_NEWCGROUP | CLONE_NEWUTS | CLONE_NEWIPC | CLONE_NEWUSER | CLONE_NEWPID | CLONE_NEWNET | CLONE_NEWTIME;

/// The overflow ids an unmapped id reads as (/proc/sys/kernel/overflowuid).
pub const OVERFLOW_ID: u32 = 65534;
pub const MAX_NS_DEPTH: u32 = 32;
pub const MAX_ID_MAP_EXTENTS: usize = 340;
pub const PIDNS_MAX_PID: u32 = 32768;
pub const TIMENS_MAX_ABS_SEC: i64 = 4_000_000_000;
pub const TIMENS_NSEC_PER_SEC: i64 = 1_000_000_000;
#[allow(dead_code)]
pub const DEFAULT_MAX_USER_NAMESPACES: u32 = 7789;

/// One line of a uid_map or gid_map: ids [first, first + count) inside are
/// [lower, lower + count) in the parent namespace.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Extent { pub first: u32, pub lower: u32, pub count: u32 }

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct TimeOffsets {
    pub mono_sec: i64,
    pub mono_nsec: i64,
    pub boot_sec: i64,
    pub boot_nsec: i64,
    pub frozen: bool,
}

pub open spec fn spec_valid_extent(e: Extent) -> bool {
    e.count > 0u32
        && (e.first as int) + (e.count as int) <= (u32::MAX as int)
        && (e.lower as int) + (e.count as int) <= (u32::MAX as int)
}

pub open spec fn spec_intervals_disjoint(a: u32, n: u32, b: u32, m: u32) -> bool {
    (a as int) + (n as int) <= (b as int) || (b as int) + (m as int) <= (a as int)
}

pub open spec fn spec_extents_disjoint(a: Extent, b: Extent) -> bool {
    spec_intervals_disjoint(a.first, a.count, b.first, b.count)
        && spec_intervals_disjoint(a.lower, a.count, b.lower, b.count)
}

pub open spec fn spec_valid_id_map(map: Seq<Extent>) -> bool {
    map.len() <= MAX_ID_MAP_EXTENTS
        && (forall|i: int| 0 <= i < map.len() ==> spec_valid_extent(#[trigger] map[i]))
        && (forall|i: int, j: int| 0 <= i < j < map.len() ==> spec_extents_disjoint(map[i], map[j]))
}

pub open spec fn spec_extent_contains_first(e: Extent, id: u32) -> bool {
    e.first <= id && (id as int) < (e.first as int) + (e.count as int)
}

pub open spec fn spec_extent_contains_lower(e: Extent, id: u32) -> bool {
    e.lower <= id && (id as int) < (e.lower as int) + (e.count as int)
}

pub open spec fn spec_map_up_at(e: Extent, lower_id: u32) -> u32 {
    ((e.first as int) + ((lower_id as int) - (e.lower as int))) as u32
}

pub open spec fn spec_map_down_at(e: Extent, first_id: u32) -> u32 {
    ((e.lower as int) + ((first_id as int) - (e.first as int))) as u32
}

pub open spec fn spec_map_id_up_from(map: Seq<Extent>, lower_id: u32, idx: int) -> Option<u32>
    recommends
        0 <= idx <= map.len(),
    decreases map.len() - idx,
{
    if idx < 0 || idx >= map.len() {
        None
    } else if spec_extent_contains_lower(map[idx], lower_id) {
        Some(spec_map_up_at(map[idx], lower_id))
    } else {
        spec_map_id_up_from(map, lower_id, idx + 1)
    }
}

pub open spec fn spec_map_id_down_from(map: Seq<Extent>, first_id: u32, idx: int) -> Option<u32>
    recommends
        0 <= idx <= map.len(),
    decreases map.len() - idx,
{
    if idx < 0 || idx >= map.len() {
        None
    } else if spec_extent_contains_first(map[idx], first_id) {
        Some(spec_map_down_at(map[idx], first_id))
    } else {
        spec_map_id_down_from(map, first_id, idx + 1)
    }
}

pub open spec fn spec_map_id_up(map: Seq<Extent>, lower_id: u32) -> Option<u32> {
    spec_map_id_up_from(map, lower_id, 0)
}

pub open spec fn spec_map_id_down(map: Seq<Extent>, first_id: u32) -> Option<u32> {
    spec_map_id_down_from(map, first_id, 0)
}

pub open spec fn spec_map_id_up_or_overflow(map: Seq<Extent>, lower_id: u32) -> u32 {
    match spec_map_id_up(map, lower_id) {
        Some(v) => v,
        None => OVERFLOW_ID,
    }
}

pub proof fn lemma_map_up_from_spec(map: Seq<Extent>, lower_id: u32, idx: int)
    requires
        0 <= idx <= map.len(),
        forall|k: int| 0 <= k < map.len() ==> spec_valid_extent(#[trigger] map[k]),
        forall|k: int| 0 <= k < idx ==> !spec_extent_contains_lower(#[trigger] map[k], lower_id),
        forall|a: int, b: int| 0 <= a < b < map.len() ==> spec_extents_disjoint(map[a], map[b]),
    ensures
        spec_map_id_up_from(map, lower_id, idx).is_some()
            <==> (exists|k: int| idx <= k < map.len() && spec_extent_contains_lower(#[trigger] map[k], lower_id)),
        forall|k: int| idx <= k < map.len() && spec_extent_contains_lower(#[trigger] map[k], lower_id)
            ==> spec_map_id_up_from(map, lower_id, idx) == Some(spec_map_up_at(map[k], lower_id)),
    decreases map.len() - idx,
{
    if idx < map.len() {
        if spec_extent_contains_lower(map[idx], lower_id) {
            assert forall|k: int| idx <= k < map.len() && spec_extent_contains_lower(#[trigger] map[k], lower_id)
                implies spec_map_id_up_from(map, lower_id, idx) == Some(spec_map_up_at(map[k], lower_id)) by {
                if k != idx {
                    assert(spec_extents_disjoint(map[idx], map[k]));
                }
            };
        } else {
            lemma_map_up_from_spec(map, lower_id, idx + 1);
        }
    }
}

pub proof fn lemma_map_down_from_spec(map: Seq<Extent>, first_id: u32, idx: int)
    requires
        0 <= idx <= map.len(),
        forall|k: int| 0 <= k < map.len() ==> spec_valid_extent(#[trigger] map[k]),
        forall|k: int| 0 <= k < idx ==> !spec_extent_contains_first(#[trigger] map[k], first_id),
        forall|a: int, b: int| 0 <= a < b < map.len() ==> spec_extents_disjoint(map[a], map[b]),
    ensures
        spec_map_id_down_from(map, first_id, idx).is_some()
            <==> (exists|k: int| idx <= k < map.len() && spec_extent_contains_first(#[trigger] map[k], first_id)),
        forall|k: int| idx <= k < map.len() && spec_extent_contains_first(#[trigger] map[k], first_id)
            ==> spec_map_id_down_from(map, first_id, idx) == Some(spec_map_down_at(map[k], first_id)),
    decreases map.len() - idx,
{
    if idx < map.len() {
        if spec_extent_contains_first(map[idx], first_id) {
            assert forall|k: int| idx <= k < map.len() && spec_extent_contains_first(#[trigger] map[k], first_id)
                implies spec_map_id_down_from(map, first_id, idx) == Some(spec_map_down_at(map[k], first_id)) by {
                if k != idx {
                    assert(spec_extents_disjoint(map[idx], map[k]));
                }
            };
        } else {
            lemma_map_down_from_spec(map, first_id, idx + 1);
        }
    }
}

pub proof fn lemma_id_map_roundtrip_up_down(map: Seq<Extent>, lower_id: u32, first_id: u32)
    requires
        spec_valid_id_map(map),
        spec_map_id_up(map, lower_id) == Some(first_id),
    ensures
        spec_map_id_down(map, first_id) == Some(lower_id),
{
    lemma_map_up_from_spec(map, lower_id, 0);
    let k = choose|k: int| 0 <= k < map.len() && spec_extent_contains_lower(map[k], lower_id);
    assert(spec_map_up_at(map[k], lower_id) == first_id);
    assert(spec_extent_contains_first(map[k], first_id));
    assert(spec_map_down_at(map[k], first_id) == lower_id);
    lemma_map_down_from_spec(map, first_id, 0);
}

pub proof fn lemma_id_map_roundtrip_down_up(map: Seq<Extent>, first_id: u32, lower_id: u32)
    requires
        spec_valid_id_map(map),
        spec_map_id_down(map, first_id) == Some(lower_id),
    ensures
        spec_map_id_up(map, lower_id) == Some(first_id),
{
    lemma_map_down_from_spec(map, first_id, 0);
    let k = choose|k: int| 0 <= k < map.len() && spec_extent_contains_first(map[k], first_id);
    assert(spec_map_down_at(map[k], first_id) == lower_id);
    assert(spec_extent_contains_lower(map[k], lower_id));
    assert(spec_map_up_at(map[k], lower_id) == first_id);
    lemma_map_up_from_spec(map, lower_id, 0);
}

pub proof fn lemma_id_map_bijective(map: Seq<Extent>)
    requires
        spec_valid_id_map(map),
    ensures
        forall|l: u32, f: u32| spec_map_id_up(map, l) == Some(f) ==> spec_map_id_down(map, f) == Some(l),
        forall|f: u32, l: u32| spec_map_id_down(map, f) == Some(l) ==> spec_map_id_up(map, l) == Some(f),
        forall|l1: u32, l2: u32, f: u32| (spec_map_id_up(map, l1) == Some(f) && spec_map_id_up(map, l2) == Some(f)) ==> l1 == l2,
        forall|f1: u32, f2: u32, l: u32| (spec_map_id_down(map, f1) == Some(l) && spec_map_id_down(map, f2) == Some(l)) ==> f1 == f2,
{
    assert forall|l: u32, f: u32| spec_map_id_up(map, l) == Some(f)
        implies spec_map_id_down(map, f) == Some(l) by {
        lemma_id_map_roundtrip_up_down(map, l, f);
    };
    assert forall|f: u32, l: u32| spec_map_id_down(map, f) == Some(l)
        implies spec_map_id_up(map, l) == Some(f) by {
        lemma_id_map_roundtrip_down_up(map, f, l);
    };
    assert forall|l1: u32, l2: u32, f: u32| (spec_map_id_up(map, l1) == Some(f) && spec_map_id_up(map, l2) == Some(f))
        implies l1 == l2 by {
        lemma_id_map_roundtrip_up_down(map, l1, f);
        lemma_id_map_roundtrip_up_down(map, l2, f);
    };
    assert forall|f1: u32, f2: u32, l: u32| (spec_map_id_down(map, f1) == Some(l) && spec_map_id_down(map, f2) == Some(l))
        implies f1 == f2 by {
        lemma_id_map_roundtrip_down_up(map, f1, l);
        lemma_id_map_roundtrip_down_up(map, f2, l);
    };
}

pub const fn validate_extent(first: u32, lower: u32, count: u32) -> (res: Result<Extent, i32>)
    ensures
        res.is_ok() <==> (
            count > 0u32
            && (first as int) + (count as int) <= (u32::MAX as int)
            && (lower as int) + (count as int) <= (u32::MAX as int)
        ),
        res.is_ok() ==> (
            res.unwrap() == (Extent { first, lower, count })
            && spec_valid_extent(res.unwrap())
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if count == 0 || first > u32::MAX - count || lower > u32::MAX - count {
        Err(EINVAL)
    } else {
        Ok(Extent { first, lower, count })
    }
}

pub const fn intervals_overlap(a: u32, n: u32, b: u32, m: u32) -> (ov: bool)
    requires
        n > 0u32,
        m > 0u32,
        (a as int) + (n as int) <= (u32::MAX as int),
        (b as int) + (m as int) <= (u32::MAX as int),
    ensures
        ov <==> !spec_intervals_disjoint(a, n, b, m),
{
    a <= b + (m - 1) && b <= a + (n - 1)
}

pub fn push_id_map_extent(map: &mut Vec<Extent>, e: Extent) -> (res: Result<(), i32>)
    requires
        spec_valid_id_map(old(map)@),
        spec_valid_extent(e),
    ensures
        final(map)@.len() <= MAX_ID_MAP_EXTENTS,
        spec_valid_id_map(final(map)@),
        res.is_ok() ==> (
            final(map)@ == old(map)@.push(e)
            && old(map)@.len() < MAX_ID_MAP_EXTENTS
        ),
        res.is_err() ==> (
            res.unwrap_err() == EINVAL
            && final(map)@ == old(map)@
        ),
{
    let len = map.len();
    if len >= MAX_ID_MAP_EXTENTS {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == map@.len(),
            len < MAX_ID_MAP_EXTENTS,
            spec_valid_id_map(map@),
            spec_valid_extent(e),
            forall|k: int| 0 <= k < i ==> spec_extents_disjoint(e, #[trigger] map@[k]),
        decreases len - i,
    {
        let x = map[i];
        if intervals_overlap(e.first, e.count, x.first, x.count)
            || intervals_overlap(e.lower, e.count, x.lower, x.count)
        {
            return Err(EINVAL);
        }
        i += 1;
    }
    map.push(e);
    proof {
        let m = final(map)@;
        assert forall|a: int, b: int| 0 <= a < b < m.len()
            implies spec_extents_disjoint(m[a], m[b]) by {
            if b == len as int {
                assert(spec_extents_disjoint(e, map@[a]));
            }
        };
    }
    Ok(())
}

#[allow(dead_code)]
pub fn map_id_up(map: &[Extent], id: u32) -> (res: Option<u32>)
    requires
        spec_valid_id_map(map@),
    ensures
        res == spec_map_id_up(map@, id),
        res.is_none() <==> (forall|k: int| 0 <= k < map@.len() ==> !spec_extent_contains_lower(#[trigger] map@[k], id)),
        res.is_some() ==> (exists|k: int| 0 <= k < map@.len()
            && spec_extent_contains_lower(#[trigger] map@[k], id)
            && res.unwrap() == spec_map_up_at(map@[k], id)
            && spec_extent_contains_first(map@[k], res.unwrap())),
{
    let len = map.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == map@.len(),
            spec_valid_id_map(map@),
            forall|k: int| 0 <= k < i ==> !spec_extent_contains_lower(#[trigger] map@[k], id),
        decreases len - i,
    {
        let e = map[i];
        if id >= e.lower && id - e.lower < e.count {
            let mapped = e.first + (id - e.lower);
            proof {
                lemma_map_up_from_spec(map@, id, 0);
            }
            return Some(mapped);
        }
        i += 1;
    }
    proof {
        lemma_map_up_from_spec(map@, id, 0);
    }
    None
}

#[allow(dead_code)]
pub fn map_id_down(map: &[Extent], id: u32) -> (res: Option<u32>)
    requires
        spec_valid_id_map(map@),
    ensures
        res == spec_map_id_down(map@, id),
        res.is_none() <==> (forall|k: int| 0 <= k < map@.len() ==> !spec_extent_contains_first(#[trigger] map@[k], id)),
        res.is_some() ==> (exists|k: int| 0 <= k < map@.len()
            && spec_extent_contains_first(#[trigger] map@[k], id)
            && res.unwrap() == spec_map_down_at(map@[k], id)
            && spec_extent_contains_lower(map@[k], res.unwrap())),
{
    let len = map.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == map@.len(),
            spec_valid_id_map(map@),
            forall|k: int| 0 <= k < i ==> !spec_extent_contains_first(#[trigger] map@[k], id),
        decreases len - i,
    {
        let e = map[i];
        if id >= e.first && id - e.first < e.count {
            let mapped = e.lower + (id - e.first);
            proof {
                lemma_map_down_from_spec(map@, id, 0);
            }
            return Some(mapped);
        }
        i += 1;
    }
    proof {
        lemma_map_down_from_spec(map@, id, 0);
    }
    None
}

#[allow(dead_code)]
pub fn map_id_up_or_overflow(map: &[Extent], id: u32) -> (res: u32)
    requires
        spec_valid_id_map(map@),
    ensures
        res == spec_map_id_up_or_overflow(map@, id),
        spec_map_id_up(map@, id).is_none() ==> res == OVERFLOW_ID,
        spec_map_id_up(map@, id).is_some() ==> res == spec_map_id_up(map@, id).unwrap(),
{
    match map_id_up(map, id) {
        Some(v) => v,
        None => OVERFLOW_ID,
    }
}

pub fn map_id_up_checked(map: &[Extent], id: u32) -> (res: Option<u32>)
    ensures
        spec_valid_id_map(map@) ==> res == spec_map_id_up(map@, id),
{
    let len = map.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == map@.len(),
            spec_valid_id_map(map@) ==> (forall|k: int| 0 <= k < i ==> !spec_extent_contains_lower(#[trigger] map@[k], id)),
        decreases len - i,
    {
        let e = map[i];
        if id >= e.lower && id - e.lower < e.count {
            let off = id - e.lower;
            if e.first <= u32::MAX - off {
                let mapped = e.first + off;
                proof {
                    if spec_valid_id_map(map@) {
                        lemma_map_up_from_spec(map@, id, 0);
                    }
                }
                return Some(mapped);
            }
            return None;
        }
        i += 1;
    }
    proof {
        if spec_valid_id_map(map@) {
            lemma_map_up_from_spec(map@, id, 0);
        }
    }
    None
}

pub fn map_id_down_checked(map: &[Extent], id: u32) -> (res: Option<u32>)
    ensures
        spec_valid_id_map(map@) ==> res == spec_map_id_down(map@, id),
{
    let len = map.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == map@.len(),
            spec_valid_id_map(map@) ==> (forall|k: int| 0 <= k < i ==> !spec_extent_contains_first(#[trigger] map@[k], id)),
        decreases len - i,
    {
        let e = map[i];
        if id >= e.first && id - e.first < e.count {
            let off = id - e.first;
            if e.lower <= u32::MAX - off {
                let mapped = e.lower + off;
                proof {
                    if spec_valid_id_map(map@) {
                        lemma_map_down_from_spec(map@, id, 0);
                    }
                }
                return Some(mapped);
            }
            return None;
        }
        i += 1;
    }
    proof {
        if spec_valid_id_map(map@) {
            lemma_map_down_from_spec(map@, id, 0);
        }
    }
    None
}

pub fn init_root_id_map() -> (map: Vec<Extent>)
    ensures
        spec_valid_id_map(map@),
        map@.len() == 1,
        map@[0] == (Extent { first: 0, lower: 0, count: u32::MAX }),
{
    let mut v = Vec::new();
    v.push(Extent { first: 0, lower: 0, count: u32::MAX });
    v
}

pub const fn can_nest_ns(parent_level: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> parent_level < MAX_NS_DEPTH,
        res.is_ok() ==> (res.unwrap() == parent_level + 1u32 && res.unwrap() <= MAX_NS_DEPTH),
        res.is_err() ==> res.unwrap_err() == EUSERS,
{
    if parent_level >= MAX_NS_DEPTH {
        Err(EUSERS)
    } else {
        Ok(parent_level + 1)
    }
}

pub const fn pidns_next_candidate(cur_next: u32) -> (next: u32)
    requires
        1u32 <= cur_next && cur_next <= PIDNS_MAX_PID,
    ensures
        1u32 <= next && next <= PIDNS_MAX_PID,
        cur_next >= PIDNS_MAX_PID ==> next == 2u32,
        cur_next < PIDNS_MAX_PID ==> next == cur_next + 1u32,
{
    if cur_next >= PIDNS_MAX_PID {
        2
    } else {
        cur_next + 1
    }
}

pub const fn pidns_validate_set_last_pid(val: u32, max_pid: u32) -> (res: Result<u32, i32>)
    ensures
        ({
            let cap = if max_pid < PIDNS_MAX_PID { max_pid } else { PIDNS_MAX_PID };
            (res.is_ok() <==> val < cap)
                && (res.is_ok() ==> (1u32 <= res.unwrap() && res.unwrap() <= PIDNS_MAX_PID))
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let cap = if max_pid < PIDNS_MAX_PID { max_pid } else { PIDNS_MAX_PID };
    if val >= cap {
        return Err(EINVAL);
    }
    let next = if val + 1 >= cap { 2 } else { val + 1 };
    Ok(next)
}

pub const fn try_admit_user_ns(cur_count: u32, max_user_ns: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (cur_count < max_user_ns && cur_count < u32::MAX),
        res.is_ok() ==> (res.unwrap() == cur_count + 1u32 && res.unwrap() <= max_user_ns),
        res.is_err() ==> res.unwrap_err() == ENOSPC,
{
    if cur_count >= max_user_ns || cur_count == u32::MAX {
        Err(ENOSPC)
    } else {
        Ok(cur_count + 1)
    }
}

#[allow(dead_code)]
pub const fn release_user_ns(cur_count: u32) -> (next: u32)
    requires
        cur_count > 0u32,
    ensures
        next == cur_count - 1u32,
{
    cur_count - 1
}

pub open spec fn spec_valid_timens_offset(sec: i64, nsec: i64) -> bool {
    -TIMENS_MAX_ABS_SEC <= sec
        && sec <= TIMENS_MAX_ABS_SEC
        && 0i64 <= nsec
        && nsec < TIMENS_NSEC_PER_SEC
}

pub open spec fn spec_valid_time_offsets(o: TimeOffsets) -> bool {
    spec_valid_timens_offset(o.mono_sec, o.mono_nsec)
        && spec_valid_timens_offset(o.boot_sec, o.boot_nsec)
}

pub const fn validate_timens_offset(sec: i64, nsec: i64) -> (res: Result<(), i32>)
    ensures
        (nsec < 0i64 || nsec >= TIMENS_NSEC_PER_SEC) ==> res == Err::<(), i32>(EINVAL),
        (0i64 <= nsec && nsec < TIMENS_NSEC_PER_SEC && (sec < -TIMENS_MAX_ABS_SEC || sec > TIMENS_MAX_ABS_SEC))
            ==> res == Err::<(), i32>(ERANGE),
        res.is_ok() <==> spec_valid_timens_offset(sec, nsec),
{
    if nsec < 0 || nsec >= TIMENS_NSEC_PER_SEC {
        return Err(EINVAL);
    }
    if sec < -TIMENS_MAX_ABS_SEC || sec > TIMENS_MAX_ABS_SEC {
        return Err(ERANGE);
    }
    Ok(())
}

pub const fn timens_offsets_to_ns(o: TimeOffsets, clock: u32) -> (ns: i128)
    requires
        spec_valid_time_offsets(o),
    ensures
        -4_000_000_000_000_000_000i128 <= ns,
        ns <= 4_000_000_000_999_999_999i128,
        (clock == 1u32 || clock == 4u32 || clock == 6u32)
            ==> ns == (o.mono_sec as i128) * 1_000_000_000i128 + (o.mono_nsec as i128),
        (clock == 7u32 || clock == 9u32)
            ==> ns == (o.boot_sec as i128) * 1_000_000_000i128 + (o.boot_nsec as i128),
        (clock != 1u32 && clock != 4u32 && clock != 6u32 && clock != 7u32 && clock != 9u32)
            ==> ns == 0i128,
{
    if clock == 1 || clock == 4 || clock == 6 {
        (o.mono_sec as i128) * 1_000_000_000 + (o.mono_nsec as i128)
    } else if clock == 7 || clock == 9 {
        (o.boot_sec as i128) * 1_000_000_000 + (o.boot_nsec as i128)
    } else {
        0
    }
}

/// The id checks clone() makes on namespace flags (copy_process()).
pub const fn check_clone(flags: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (flags & (CLONE_NEWUSER | 0x200u64)) != (CLONE_NEWUSER | 0x200u64)
            && (flags & (CLONE_NEWUSER | 0x800u64)) != (CLONE_NEWUSER | 0x800u64)
            && ((flags & 0x10000u64) == 0u64 || (flags & (CLONE_NEWUSER | CLONE_NEWPID)) == 0u64)
            && (flags & CLONE_NEWTIME) == 0u64
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    const CLONE_FS: u64 = 0x200;
    const CLONE_SIGHAND: u64 = 0x800;
    const CLONE_THREAD: u64 = 0x10000;
    if (flags & (CLONE_NEWUSER | CLONE_FS)) == (CLONE_NEWUSER | CLONE_FS) { return Err(EINVAL); }
    if (flags & (CLONE_NEWUSER | CLONE_SIGHAND)) == (CLONE_NEWUSER | CLONE_SIGHAND) { return Err(EINVAL); }
    if (flags & CLONE_THREAD) != 0 && (flags & (CLONE_NEWUSER | CLONE_NEWPID)) != 0 { return Err(EINVAL); }
    if (flags & CLONE_NEWTIME) != 0 { return Err(EINVAL); } // an unshare flag only
    proof {
        assert((flags & (0x1000_0000u64 | 0x200u64)) != (0x1000_0000u64 | 0x200u64)
            ==> ((flags & 0x1000_0000u64) == 0u64 || (flags & 0x200u64) == 0u64)) by (bit_vector);
        assert((flags & (0x1000_0000u64 | 0x800u64)) != (0x1000_0000u64 | 0x800u64)
            ==> ((flags & 0x1000_0000u64) == 0u64 || (flags & 0x800u64) == 0u64)) by (bit_vector);
        assert((flags & 0x10000u64) == 0u64 || (flags & (0x1000_0000u64 | 0x2000_0000u64)) == 0u64
            ==> ((flags & 0x1000_0000u64) == 0u64 || (flags & 0x10000u64) == 0u64)) by (bit_vector);
        assert(((flags & 0x1000_0000u64) == 0u64
            || ((flags & 0x200u64) == 0u64 && (flags & 0x800u64) == 0u64 && (flags & 0x10000u64) == 0u64))
            ==> ((flags & 0x1000_0000u64) == 0u64 || (flags & (0x200u64 | 0x800u64 | 0x10000u64)) == 0u64))
            by (bit_vector);
    }
    check_clone_userns_flags(flags)
}

pub const fn normalize_unshare_flags(flags: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() ==> ({
            let f = res.unwrap();
            (f & !(0x10000u64 | 0x200u64 | CLONE_NEWNS | 0x800u64 | 0x100u64 | 0x400u64 | CLONE_SYSVSEM | ALL_NS)) == 0u64
                && ((flags & CLONE_NEWUSER) != 0u64 ==> (f & (0x10000u64 | 0x200u64)) == (0x10000u64 | 0x200u64))
                && ((flags & CLONE_NEWNS) != 0u64 ==> (f & 0x200u64) != 0u64)
                && ((flags & CLONE_NEWPID) != 0u64 ==> (f & 0x10000u64) != 0u64)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    const CLONE_VM: u64 = 0x100;
    const CLONE_FS: u64 = 0x200;
    const CLONE_FILES: u64 = 0x400;
    const CLONE_SIGHAND: u64 = 0x800;
    const CLONE_THREAD: u64 = 0x10000;
    let mut f = flags;
    if (f & CLONE_NEWUSER) != 0 { f |= CLONE_THREAD | CLONE_FS; }
    if (f & CLONE_VM) != 0 { f |= CLONE_SIGHAND; }
    if (f & CLONE_SIGHAND) != 0 { f |= CLONE_THREAD; }
    if (f & CLONE_NEWNS) != 0 { f |= CLONE_FS; }
    if (f & CLONE_NEWPID) != 0 { f |= CLONE_THREAD; }
    if (f & !(CLONE_THREAD | CLONE_FS | CLONE_NEWNS | CLONE_SIGHAND | CLONE_VM | CLONE_FILES | CLONE_SYSVSEM | ALL_NS)) != 0 {
        return Err(EINVAL);
    }
    proof {
        assert(((flags & 0x1000_0000u64) != 0u64 ==> (f & (0x10000u64 | 0x200u64)) == (0x10000u64 | 0x200u64))
            && ((flags & 0x0002_0000u64) != 0u64 ==> (f & 0x200u64) != 0u64)
            && ((flags & 0x2000_0000u64) != 0u64 ==> (f & 0x10000u64) != 0u64)) by (bit_vector)
            requires
                f == {
                    let f1 = if (flags & 0x1000_0000u64) != 0u64 { flags | (0x10000u64 | 0x200u64) } else { flags };
                    let f2 = if (f1 & 0x100u64) != 0u64 { f1 | 0x800u64 } else { f1 };
                    let f3 = if (f2 & 0x800u64) != 0u64 { f2 | 0x10000u64 } else { f2 };
                    let f4 = if (f3 & 0x0002_0000u64) != 0u64 { f3 | 0x200u64 } else { f3 };
                    if (f4 & 0x2000_0000u64) != 0u64 { f4 | 0x10000u64 } else { f4 }
                };
    }
    Ok(f)
}

fn ns_bytes_eq(a: &[u8], lit: &[u8]) -> (eq: bool)
    ensures eq ==> a@ == lit@,
{
    if a.len() != lit.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < lit.len()
        invariant
            0 <= i <= lit@.len(),
            a@.len() == lit@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == lit@[k],
        decreases lit@.len() - i,
    {
        if a[i] != lit[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= lit@);
    }
    true
}

/// A namespace's nsfs inode: initial namespaces use Linux standard proc_ns inodes
/// (`PROC_*_INIT_INO` in `0xEFFF_FFFA..=0xEFFF_FFFF` / `0xF000_0007..`),
/// and dynamic ones increment monotonically from `0xF000_0100` via `NS_SEQ`.
pub fn inum(kind: &str, id: u32) -> (res: u64)
    ensures
        res >= 0xEFFF_FFFAu64,
        res > 0u64,
        id > 0u32 ==> res > 0xF000_0100u64,
{
    let b = kind.as_bytes();
    let init_ino: u64 = if ns_bytes_eq(b, b"ipc") {
        0xEFFF_FFFF
    } else if ns_bytes_eq(b, b"uts") {
        0xEFFF_FFFE
    } else if ns_bytes_eq(b, b"user") {
        0xEFFF_FFFD
    } else if ns_bytes_eq(b, b"pid") || ns_bytes_eq(b, b"pid_for_children") {
        0xEFFF_FFFC
    } else if ns_bytes_eq(b, b"cgroup") {
        0xEFFF_FFFB
    } else if ns_bytes_eq(b, b"time") || ns_bytes_eq(b, b"time_for_children") {
        0xEFFF_FFFA
    } else if ns_bytes_eq(b, b"net") {
        0xF000_0007
    } else if ns_bytes_eq(b, b"mnt") {
        0xF000_0008
    } else {
        0xF000_0009
    };
    ns_inum_from_id(init_ino, id)
}

// ---- Verified ID maps, PID namespace maps, and containment theorems --------

/// Validated UID/GID mapping vector with verified disjointness and bijective translation.
#[allow(dead_code)]
pub struct UidGidMap {
    pub extents: Vec<Extent>,
}

#[allow(dead_code)]
impl UidGidMap {
    pub open spec fn view(&self) -> Seq<Extent> {
        self.extents@
    }

    pub open spec fn spec_wf(&self) -> bool {
        spec_valid_id_map(self.extents@)
    }

    pub fn new_root() -> (res: Self)
        ensures
            res.spec_wf(),
            res@.len() == 1,
            spec_map_id_up(res@, 0u32) == Some(0u32),
            spec_map_id_down(res@, 0u32) == Some(0u32),
    {
        let extents = init_root_id_map();
        proof {
            lemma_map_up_from_spec(extents@, 0u32, 0);
            lemma_map_down_from_spec(extents@, 0u32, 0);
        }
        UidGidMap { extents }
    }

    pub fn from_extents(extents: Vec<Extent>) -> (res: Self)
        requires
            spec_valid_id_map(extents@),
        ensures
            res.spec_wf(),
            res@ == extents@,
    {
        UidGidMap { extents }
    }

    pub fn push_extent(&mut self, e: Extent) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
            spec_valid_extent(e),
        ensures
            final(self).spec_wf(),
            res.is_ok() ==> final(self)@ == old(self)@.push(e),
            res.is_err() ==> final(self)@ == old(self)@,
    {
        push_id_map_extent(&mut self.extents, e)
    }

    pub fn map_up(&self, lower_id: u32) -> (res: Option<u32>)
        requires
            self.spec_wf(),
        ensures
            res == spec_map_id_up(self@, lower_id),
            res.is_some() ==> spec_map_id_down(self@, res.unwrap()) == Some(lower_id),
    {
        let res = map_id_up_checked(self.extents.as_slice(), lower_id);
        proof {
            if res.is_some() {
                lemma_id_map_bijective(self.extents@);
            }
        }
        res
    }

    pub fn map_down(&self, first_id: u32) -> (res: Option<u32>)
        requires
            self.spec_wf(),
        ensures
            res == spec_map_id_down(self@, first_id),
            res.is_some() ==> spec_map_id_up(self@, res.unwrap()) == Some(first_id),
    {
        let res = map_id_down_checked(self.extents.as_slice(), first_id);
        proof {
            if res.is_some() {
                lemma_id_map_bijective(self.extents@);
            }
        }
        res
    }

    /// Bijection theorem: a valid `UidGidMap` induces a strict partial bijection
    /// between lower namespace IDs and upper namespace IDs.
    pub proof fn lemma_uid_gid_map_bijective(&self)
        requires
            self.spec_wf(),
        ensures
            forall|l: u32, f: u32| spec_map_id_up(self@, l) == Some(f) ==> spec_map_id_down(self@, f) == Some(l),
            forall|f: u32, l: u32| spec_map_id_down(self@, f) == Some(l) ==> spec_map_id_up(self@, l) == Some(f),
            forall|l1: u32, l2: u32, f: u32| (spec_map_id_up(self@, l1) == Some(f) && spec_map_id_up(self@, l2) == Some(f)) ==> l1 == l2,
            forall|f1: u32, f2: u32, l: u32| (spec_map_id_down(self@, f1) == Some(l) && spec_map_id_down(self@, f2) == Some(l)) ==> f1 == f2,
    {
        lemma_id_map_bijective(self.extents@);
    }
}

/// Verified sorted `u32 -> u32` map backing `PidMap`.
struct PidU32Map {
    entries: Vec<(u32, u32)>,
}

impl PidU32Map {
    closed spec fn spec_sorted(s: Seq<(u32, u32)>) -> bool {
        forall|i: int, j: int|
            0 <= i < j < s.len() ==> (#[trigger] s[i]).0 < (#[trigger] s[j]).0
    }

    closed spec fn spec_entries_map(s: Seq<(u32, u32)>, n: int) -> Map<u32, u32>
        decreases n,
    {
        if n <= 0 {
            Map::empty()
        } else {
            Self::spec_entries_map(s, n - 1).insert(s[n - 1].0, s[n - 1].1)
        }
    }

    closed spec fn wf(&self) -> bool {
        Self::spec_sorted(self.entries@)
    }

    closed spec fn view(&self) -> Map<u32, u32> {
        Self::spec_entries_map(self.entries@, self.entries@.len() as int)
    }

    proof fn lemma_sorted_unique(s: Seq<(u32, u32)>)
        requires
            Self::spec_sorted(s),
        ensures
            forall|i: int, j: int| 0 <= i < s.len() && 0 <= j < s.len() && i != j
                ==> (#[trigger] s[i]).0 != (#[trigger] s[j]).0,
    {
        assert forall|i: int, j: int|
            0 <= i < s.len() && 0 <= j < s.len() && i != j
            implies (#[trigger] s[i]).0 != (#[trigger] s[j]).0 by {
            if i < j {
                assert(s[i].0 < s[j].0);
            } else {
                assert(s[j].0 < s[i].0);
            }
        };
    }

    proof fn lemma_entries_map_lookup(s: Seq<(u32, u32)>, n: int, k: u32)
        requires
            0 <= n <= s.len(),
            Self::spec_sorted(s),
        ensures
            Self::spec_entries_map(s, n).contains_key(k)
                <==> exists|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k,
            forall|i: int| 0 <= i < n && (#[trigger] s[i]).0 == k
                ==> Self::spec_entries_map(s, n)[k] == s[i].1,
        decreases n,
    {
        Self::lemma_sorted_unique(s);
        if n > 0 {
            Self::lemma_entries_map_lookup(s, n - 1, k);
            if s[n - 1].0 == k {
                assert(0 <= n - 1 < n && s[n - 1].0 == k);
            }
        }
    }

    const fn new() -> (m: Self)
        ensures
            m.wf(),
            m@ == Map::<u32, u32>::empty(),
    {
        let m = PidU32Map { entries: Vec::new() };
        proof {
            assert(m@ =~= Map::<u32, u32>::empty());
        }
        m
    }

    fn bsearch(&self, key: u32) -> (res: Result<usize, usize>)
        requires
            self.wf(),
        ensures
            res.is_ok() ==> (
                res.unwrap() < self.entries@.len()
                && self.entries@[res.unwrap() as int].0 == key
                && self@.contains_key(key)
                && self@[key] == self.entries@[res.unwrap() as int].1
            ),
            res.is_err() ==> (
                res.unwrap_err() <= self.entries@.len()
                && !self@.contains_key(key)
                && (forall|j: int| 0 <= j < res.unwrap_err() ==> (#[trigger] self.entries@[j]).0 < key)
                && (forall|j: int| res.unwrap_err() <= j < self.entries@.len() ==> key < (#[trigger] self.entries@[j]).0)
            ),
    {
        let mut lo: usize = 0;
        let mut hi: usize = self.entries.len();
        while lo < hi
            invariant
                self.wf(),
                lo <= hi,
                hi <= self.entries@.len(),
                forall|j: int| 0 <= j < lo ==> (#[trigger] self.entries@[j]).0 < key,
                forall|j: int| hi <= j < self.entries@.len() ==> key < (#[trigger] self.entries@[j]).0,
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let k = self.entries[mid].0;
            if k == key {
                proof {
                    Self::lemma_entries_map_lookup(self.entries@, self.entries@.len() as int, key);
                }
                return Ok(mid);
            } else if k < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        proof {
            Self::lemma_entries_map_lookup(self.entries@, self.entries@.len() as int, key);
        }
        Err(lo)
    }

    fn contains_key(&self, key: u32) -> (found: bool)
        requires
            self.wf(),
        ensures
            found <==> self@.contains_key(key),
    {
        self.bsearch(key).is_ok()
    }

    fn get(&self, key: u32) -> (res: Option<u32>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> self@.contains_key(key),
            res.is_some() ==> res.unwrap() == self@[key],
    {
        match self.bsearch(key) {
            Ok(idx) => Some(self.entries[idx].1),
            Err(_) => None,
        }
    }

    fn insert_update(&mut self, idx: usize, key: u32, val: u32) -> (prev: u32)
        requires
            old(self).wf(),
            idx < old(self).entries@.len(),
            old(self).entries@[idx as int].0 == key,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(key, val),
            prev == old(self)@[key],
    {
        let mut pair = (key, val);
        let slice = self.entries.as_mut_slice();
        core::mem::swap(&mut slice[idx], &mut pair);
        let old_val = pair.1;
        proof {
            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, key);
            assert forall|i: int, j: int|
                0 <= i < j < final(self).entries@.len()
                implies (#[trigger] final(self).entries@[i]).0 < (#[trigger] final(self).entries@[j]).0 by {
                assert(final(self).entries@[i].0 == old(self).entries@[i].0);
                assert(final(self).entries@[j].0 == old(self).entries@[j].0);
            };
            assert(final(self)@ =~= old(self)@.insert(key, val)) by {
                assert forall|k: u32| final(self)@.contains_key(k) <==> old(self)@.insert(key, val).contains_key(k) by {
                    Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                    Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                    if k == key {
                        assert(final(self).entries@[idx as int].0 == k);
                    } else if old(self)@.contains_key(k) {
                        let p = choose|p: int| 0 <= p < old(self).entries@.len() && old(self).entries@[p].0 == k;
                        assert(final(self).entries@[p].0 == k);
                    }
                };
                assert forall|k: u32| final(self)@.contains_key(k) implies final(self)@[k] == old(self)@.insert(key, val)[k] by {
                    Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                    Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                    if k != key {
                        let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                        assert(p != idx as int);
                        assert(old(self).entries@[p].0 == k);
                    } else {
                        assert(final(self).entries@[idx as int].0 == key);
                        assert(final(self).entries@[idx as int].1 == val);
                    }
                };
            };
        }
        old_val
    }

    fn insert_at(&mut self, idx: usize, key: u32, val: u32)
        requires
            old(self).wf(),
            idx <= old(self).entries@.len(),
            !old(self)@.contains_key(key),
            forall|j: int| 0 <= j < idx ==> (#[trigger] old(self).entries@[j]).0 < key,
            forall|j: int| idx <= j < old(self).entries@.len() ==> key < (#[trigger] old(self).entries@[j]).0,
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(key, val),
    {
        self.entries.insert(idx, (key, val));
        proof {
            assert forall|i: int, j: int|
                0 <= i < j < final(self).entries@.len()
                implies (#[trigger] final(self).entries@[i]).0 < (#[trigger] final(self).entries@[j]).0 by {
                if j < idx as int {
                    assert(final(self).entries@[i] == old(self).entries@[i]);
                    assert(final(self).entries@[j] == old(self).entries@[j]);
                } else if j == idx as int {
                    assert(final(self).entries@[i] == old(self).entries@[i]);
                    assert(final(self).entries@[j].0 == key);
                } else if i == idx as int {
                    assert(final(self).entries@[i].0 == key);
                    assert(final(self).entries@[j] == old(self).entries@[j - 1]);
                } else if i > idx as int {
                    assert(final(self).entries@[i] == old(self).entries@[i - 1]);
                    assert(final(self).entries@[j] == old(self).entries@[j - 1]);
                } else {
                    assert(final(self).entries@[i] == old(self).entries@[i]);
                    assert(final(self).entries@[j] == old(self).entries@[j - 1]);
                }
            };
            assert(final(self)@ =~= old(self)@.insert(key, val)) by {
                assert forall|k: u32| final(self)@.contains_key(k) <==> old(self)@.insert(key, val).contains_key(k) by {
                    Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                    Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                    if k == key {
                        assert(final(self).entries@[idx as int].0 == k);
                    } else {
                        if final(self)@.contains_key(k) {
                            let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                            if p < idx as int {
                                assert(old(self).entries@[p].0 == k);
                            } else {
                                assert(old(self).entries@[p - 1].0 == k);
                            }
                        }
                        if old(self)@.contains_key(k) {
                            let p = choose|p: int| 0 <= p < old(self).entries@.len() && old(self).entries@[p].0 == k;
                            if p < idx as int {
                                assert(final(self).entries@[p].0 == k);
                            } else {
                                assert(final(self).entries@[p + 1].0 == k);
                            }
                        }
                    }
                };
                assert forall|k: u32| final(self)@.contains_key(k) implies final(self)@[k] == old(self)@.insert(key, val)[k] by {
                    Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                    Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                    if k != key {
                        let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                        if p < idx as int {
                            assert(old(self).entries@[p].0 == k);
                        } else {
                            assert(old(self).entries@[p - 1].0 == k);
                        }
                    }
                };
            };
        }
    }

    fn insert(&mut self, key: u32, val: u32) -> (prev: Option<u32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.insert(key, val),
            prev.is_some() <==> old(self)@.contains_key(key),
            prev.is_some() ==> prev.unwrap() == old(self)@[key],
    {
        match self.bsearch(key) {
            Ok(idx) => Some(self.insert_update(idx, key, val)),
            Err(idx) => {
                self.insert_at(idx, key, val);
                None
            }
        }
    }

    fn remove(&mut self, key: u32) -> (prev: Option<u32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.remove(key),
            prev.is_some() <==> old(self)@.contains_key(key),
            prev.is_some() ==> prev.unwrap() == old(self)@[key],
    {
        match self.bsearch(key) {
            Ok(idx) => {
                let (_, val) = self.entries.remove(idx);
                proof {
                    assert(final(self)@ =~= old(self)@.remove(key)) by {
                        assert forall|k: u32| final(self)@.contains_key(k) <==> old(self)@.remove(key).contains_key(k) by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            Self::lemma_sorted_unique(old(self).entries@);
                            if final(self)@.contains_key(k) {
                                let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                                let op = if p < idx as int { p } else { p + 1 };
                                assert(old(self).entries@[op].0 == k);
                            }
                            if old(self)@.remove(key).contains_key(k) {
                                let op = choose|op: int| 0 <= op < old(self).entries@.len() && old(self).entries@[op].0 == k;
                                if op < idx as int {
                                    assert(final(self).entries@[op].0 == k);
                                } else {
                                    assert(final(self).entries@[op - 1].0 == k);
                                }
                            }
                        };
                        assert forall|k: u32| final(self)@.contains_key(k) implies final(self)@[k] == old(self)@.remove(key)[k] by {
                            Self::lemma_entries_map_lookup(final(self).entries@, final(self).entries@.len() as int, k);
                            Self::lemma_entries_map_lookup(old(self).entries@, old(self).entries@.len() as int, k);
                            let p = choose|p: int| 0 <= p < final(self).entries@.len() && final(self).entries@[p].0 == k;
                            let op = if p < idx as int { p } else { p + 1 };
                            assert(old(self).entries@[op].0 == k);
                        };
                    };
                }
                Some(val)
            }
            Err(_) => None,
        }
    }

    fn as_slice(&self) -> (s: &[(u32, u32)])
        requires
            self.wf(),
        ensures
            s@ == self.entries@,
            forall|i: int| 0 <= i < s@.len() ==> (
                self@.contains_key((#[trigger] s@[i]).0) && self@[s@[i].0] == s@[i].1
            ),
    {
        let s = self.entries.as_slice();
        proof {
            assert forall|i: int| 0 <= i < s@.len() implies (
                self@.contains_key((#[trigger] s@[i]).0) && self@[s@[i].0] == s@[i].1
            ) by {
                Self::lemma_entries_map_lookup(self.entries@, self.entries@.len() as int, s@[i].0);
            };
        }
        s
    }
}

/// Bidirectional PID namespace table maintaining strict `vpid <-> host_pid` bijection.
pub struct PidMap {
    next: u32,
    v2h: PidU32Map,
    h2v: PidU32Map,
    dead: bool,
}

impl PidMap {
    pub open spec fn spec_bijective(v2h: Map<u32, u32>, h2v: Map<u32, u32>) -> bool {
        (forall|v: u32| #[trigger] v2h.contains_key(v) ==> (
            v > 0u32 && h2v.contains_key(v2h[v]) && h2v[v2h[v]] == v && v2h[v] > 0u32
        ))
        && (forall|h: u32| #[trigger] h2v.contains_key(h) ==> (
            h > 0u32 && v2h.contains_key(h2v[h]) && v2h[h2v[h]] == h && h2v[h] > 0u32
        ))
    }

    pub closed spec fn spec_wf(&self) -> bool {
        self.v2h.wf()
            && self.h2v.wf()
            && 1u32 <= self.next
            && self.next <= PIDNS_MAX_PID
            && Self::spec_bijective(self.v2h@, self.h2v@)
    }

    pub closed spec fn spec_v2h(&self) -> Map<u32, u32> {
        self.v2h@
    }

    pub closed spec fn spec_h2v(&self) -> Map<u32, u32> {
        self.h2v@
    }

    pub closed spec fn spec_is_dead(&self) -> bool {
        self.dead
    }

    pub closed spec fn spec_next(&self) -> u32 {
        self.next
    }

    pub const fn new() -> (m: Self)
        ensures
            m.spec_wf(),
            m.spec_v2h() == Map::<u32, u32>::empty(),
            m.spec_h2v() == Map::<u32, u32>::empty(),
            !m.spec_is_dead(),
            m.spec_next() == 1u32,
    {
        PidMap {
            next: 1,
            v2h: PidU32Map::new(),
            h2v: PidU32Map::new(),
            dead: false,
        }
    }

    pub fn vpid_of(&self, host_id: u32) -> (vp: u32)
        requires
            self.spec_wf(),
        ensures
            host_id == 0u32 ==> vp == 0u32,
            self.spec_h2v().contains_key(host_id) ==> (
                vp == self.spec_h2v()[host_id]
                && vp > 0u32
                && self.spec_v2h().contains_key(vp)
                && self.spec_v2h()[vp] == host_id
            ),
            !self.spec_h2v().contains_key(host_id) ==> vp == 0u32,
    {
        if host_id == 0 {
            return 0;
        }
        match self.h2v.get(host_id) {
            Some(vp) => vp,
            None => 0,
        }
    }

    pub fn host_of(&self, vpid: u32) -> (hp: Option<u32>)
        requires
            self.spec_wf(),
        ensures
            vpid == 0u32 ==> hp.is_none(),
            hp.is_some() <==> (vpid > 0u32 && self.spec_v2h().contains_key(vpid)),
            hp.is_some() ==> (
                hp.unwrap() == self.spec_v2h()[vpid]
                && hp.unwrap() > 0u32
                && self.spec_h2v().contains_key(hp.unwrap())
                && self.spec_h2v()[hp.unwrap()] == vpid
            ),
    {
        if vpid == 0 {
            return None;
        }
        self.v2h.get(vpid)
    }

    /// Allocate or retrieve the namespace PID for `host_id`. Returns `Ok((vp, true))`
    /// if a new bidirectional mapping `(vp <-> host_id)` was inserted, or `Ok((vp, false))`
    /// if `host_id` was already mapped.
    pub fn register_id(&mut self, host_id: u32) -> (res: Result<(u32, bool), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            old(self).spec_is_dead() ==> res.is_err(),
            host_id == 0u32 ==> res.is_err(),
            res.is_ok() ==> ({
                let (vp, _is_new) = res.unwrap();
                vp > 0u32
                    && host_id > 0u32
                    && final(self).spec_v2h().contains_key(vp)
                    && final(self).spec_v2h()[vp] == host_id
                    && final(self).spec_h2v().contains_key(host_id)
                    && final(self).spec_h2v()[host_id] == vp
                    && Self::spec_bijective(final(self).spec_v2h(), final(self).spec_h2v())
            }),
            res.is_err() ==> (
                final(self).spec_v2h() == old(self).spec_v2h()
                && final(self).spec_h2v() == old(self).spec_h2v()
            ),
    {
        if self.dead {
            return Err(ENOMEM);
        }
        if host_id == 0 {
            return Err(EINVAL);
        }
        if let Some(existing) = self.h2v.get(host_id) {
            return Ok((existing, false));
        }
        let mut found: u32 = 0;
        let mut steps: u32 = 0;
        while steps < PIDNS_MAX_PID
            invariant_except_break
                found == 0u32,
            invariant
                self.spec_wf(),
                steps <= PIDNS_MAX_PID,
                !self.h2v@.contains_key(host_id),
                !self.dead,
                host_id > 0u32,
            ensures
                found == 0u32 || (1u32 <= found && found <= PIDNS_MAX_PID && !self.v2h@.contains_key(found)),
            decreases PIDNS_MAX_PID - steps,
        {
            let p = self.next;
            self.next = pidns_next_candidate(p);
            if !self.v2h.contains_key(p) {
                found = p;
                break;
            }
            steps += 1;
        }
        if found == 0 {
            return Err(ENOMEM);
        }
        let _ = self.v2h.insert(found, host_id);
        let _ = self.h2v.insert(host_id, found);
        Ok((found, true))
    }

    /// alloc_pid() with set_tid: `want` becomes this namespace's number for
    /// `host_id`. EINVAL for 0 or past the pid limit, or for anything but 1 while
    /// the namespace has no pid 1 (no child reaper); EEXIST when it is taken.
    pub fn register_id_at(&mut self, host_id: u32, want: u32) -> (res: Result<u32, i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            old(self).spec_is_dead() ==> res.is_err(),
            (host_id == 0u32 || want == 0u32 || want >= PIDNS_MAX_PID) ==> res.is_err(),
            (want != 1u32 && !old(self).spec_v2h().contains_key(1u32)) ==> res.is_err(),
            old(self).spec_v2h().contains_key(want) ==> res.is_err(),
            res.is_ok() ==> (
                res.unwrap() == want
                && final(self).spec_v2h().contains_key(want)
                && final(self).spec_v2h()[want] == host_id
                && final(self).spec_h2v().contains_key(host_id)
                && final(self).spec_h2v()[host_id] == want
            ),
            res.is_err() ==> (
                final(self).spec_v2h() == old(self).spec_v2h()
                && final(self).spec_h2v() == old(self).spec_h2v()
            ),
    {
        if self.dead {
            return Err(ENOMEM);
        }
        if host_id == 0 || want == 0 || want >= PIDNS_MAX_PID {
            return Err(EINVAL);
        }
        if want != 1 && !self.v2h.contains_key(1) {
            return Err(EINVAL);
        }
        if self.v2h.contains_key(want) {
            return Err(EEXIST);
        }
        if self.h2v.contains_key(host_id) {
            return Err(EEXIST);
        }
        let _ = self.v2h.insert(want, host_id);
        let _ = self.h2v.insert(host_id, want);
        Ok(want)
    }

    pub fn unregister_id(&mut self, host_id: u32)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            !final(self).spec_h2v().contains_key(host_id),
            forall|h: u32| h != host_id ==> (
                final(self).spec_h2v().contains_key(h) == old(self).spec_h2v().contains_key(h)
                && (final(self).spec_h2v().contains_key(h) ==> final(self).spec_h2v()[h] == old(self).spec_h2v()[h])
            ),
    {
        if let Some(vp) = self.h2v.remove(host_id) {
            let _ = self.v2h.remove(vp);
        }
    }

    pub fn mark_dead_collect_others(&mut self) -> (others: Vec<u32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_is_dead(),
            final(self).spec_v2h() == old(self).spec_v2h(),
            final(self).spec_h2v() == old(self).spec_h2v(),
            forall|i: int| 0 <= i < others@.len() ==> (
                final(self).spec_h2v().contains_key((#[trigger] others@[i]))
                && final(self).spec_h2v()[others@[i]] != 1u32
            ),
    {
        self.dead = true;
        let mut out: Vec<u32> = Vec::new();
        let slice = self.v2h.as_slice();
        let len = slice.len();
        let mut i: usize = 0;
        while i < len
            invariant
                self.spec_wf(),
                slice@ == self.v2h.entries@,
                0 <= i <= len,
                len == slice@.len(),
                forall|k: int| 0 <= k < slice@.len() ==> (
                    self.v2h@.contains_key((#[trigger] slice@[k]).0)
                    && self.v2h@[slice@[k].0] == slice@[k].1
                ),
                forall|j: int| 0 <= j < out@.len() ==> (
                    self.h2v@.contains_key((#[trigger] out@[j]))
                    && self.h2v@[out@[j]] != 1u32
                ),
            decreases len - i,
        {
            let pair = slice[i];
            let vp = pair.0;
            let hp = pair.1;
            proof {
                assert(pair == slice@[i as int]);
                assert(self.v2h@.contains_key(vp) && self.v2h@[vp] == hp);
                assert(self.h2v@.contains_key(hp) && self.h2v@[hp] == vp);
            }
            if vp != 1 {
                out.push(hp);
            }
            i += 1;
        }
        out
    }

    pub fn all_vpids(&self) -> (pairs: Vec<(u32, u32)>)
        requires
            self.spec_wf(),
        ensures
            forall|i: int| 0 <= i < pairs@.len() ==> (
                self.spec_v2h().contains_key((#[trigger] pairs@[i]).0)
                && self.spec_v2h()[pairs@[i].0] == pairs@[i].1
                && self.spec_h2v().contains_key(pairs@[i].1)
                && self.spec_h2v()[pairs@[i].1] == pairs@[i].0
            ),
    {
        let mut out: Vec<(u32, u32)> = Vec::new();
        let slice = self.v2h.as_slice();
        let len = slice.len();
        let mut i: usize = 0;
        while i < len
            invariant
                self.spec_wf(),
                slice@ == self.v2h.entries@,
                0 <= i <= len,
                len == slice@.len(),
                forall|k: int| 0 <= k < slice@.len() ==> (
                    self.v2h@.contains_key((#[trigger] slice@[k]).0)
                    && self.v2h@[slice@[k].0] == slice@[k].1
                ),
                forall|j: int| 0 <= j < out@.len() ==> (
                    self.v2h@.contains_key((#[trigger] out@[j]).0)
                    && self.v2h@[out@[j].0] == out@[j].1
                    && self.h2v@.contains_key(out@[j].1)
                    && self.h2v@[out@[j].1] == out@[j].0
                ),
            decreases len - i,
        {
            let pair = slice[i];
            proof {
                assert(pair == slice@[i as int]);
                assert(self.v2h@.contains_key(pair.0) && self.v2h@[pair.0] == pair.1);
                assert(self.h2v@.contains_key(pair.1) && self.h2v@[pair.1] == pair.0);
            }
            out.push(pair);
            i += 1;
        }
        out
    }

    pub fn get_last_pid(&self) -> (last: u32)
        requires
            self.spec_wf(),
        ensures
            last == self.spec_next() - 1u32,
    {
        self.next - 1
    }

    pub fn set_last_pid(&mut self, val: u32, max_pid: u32) -> (res: Result<(), i32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_v2h() == old(self).spec_v2h(),
            final(self).spec_h2v() == old(self).spec_h2v(),
            res.is_err() ==> final(self).spec_next() == old(self).spec_next(),
    {
        let next = pidns_validate_set_last_pid(val, max_pid)?;
        self.next = next;
        Ok(())
    }

    /// PID map bijection theorem: `v2h` and `h2v` remain inverse bijections on positive PIDs.
    pub proof fn lemma_pid_map_bijective(&self)
        requires
            self.spec_wf(),
        ensures
            Self::spec_bijective(self.spec_v2h(), self.spec_h2v()),
    {
    }
}

/// Verified metadata descriptor for hierarchical namespaces (`UserNs`, `PidNs`).
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NsHierarchyMeta {
    pub id: u32,
    pub level: u32,
    pub parent_id: Option<u32>,
    pub owner_user_ns: u32,
}

/// Verified metadata descriptor for flat user-owned namespaces (`UTS`, `IPC`, `MNT`, `NET`, `CGROUP`, `TIME`).
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NsLeafMeta {
    pub id: u32,
    pub owner_user_ns: u32,
    pub owner_level: u32,
}

/// Verified snapshot of a `NsProxy`'s namespace hierarchy and user-namespace ownership relations.
#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct NsProxyMeta {
    pub user: NsHierarchyMeta,
    pub uts: NsLeafMeta,
    pub ipc: NsLeafMeta,
    pub net: NsLeafMeta,
    pub mnt: Option<NsLeafMeta>,
    pub pid: NsHierarchyMeta,
    pub pid_for_children: NsHierarchyMeta,
    pub time: NsLeafMeta,
    pub time_for_children: NsLeafMeta,
    pub cgroup: NsLeafMeta,
}

pub open spec fn spec_ns_hierarchy_valid(n: NsHierarchyMeta) -> bool {
    n.level <= MAX_NS_DEPTH
        && (n.id == 0u32 <==> n.level == 0u32)
        && (n.id == 0u32 ==> (n.parent_id.is_none() && n.owner_user_ns == 0u32))
        && (n.id != 0u32 ==> n.parent_id.is_some())
}

pub open spec fn spec_ns_parent_contained(child: NsHierarchyMeta, parent: NsHierarchyMeta) -> bool {
    spec_ns_hierarchy_valid(child)
        && spec_ns_hierarchy_valid(parent)
        && child.level == parent.level + 1u32
        && child.level <= MAX_NS_DEPTH
        && child.parent_id == Some(parent.id)
}

pub open spec fn spec_ns_contained_in_user(ns: NsLeafMeta, cur_user: NsHierarchyMeta) -> bool {
    spec_ns_hierarchy_valid(cur_user)
        && ns.owner_level <= cur_user.level
        && (ns.owner_level == cur_user.level ==> ns.owner_user_ns == cur_user.id)
}

pub open spec fn spec_nsproxy_containment(p: NsProxyMeta) -> bool {
    spec_ns_hierarchy_valid(p.user)
        && spec_ns_hierarchy_valid(p.pid)
        && spec_ns_hierarchy_valid(p.pid_for_children)
        && spec_ns_contained_in_user(p.uts, p.user)
        && spec_ns_contained_in_user(p.ipc, p.user)
        && spec_ns_contained_in_user(p.net, p.user)
        && (p.mnt.is_some() ==> spec_ns_contained_in_user(p.mnt.unwrap(), p.user))
        && spec_ns_contained_in_user(p.cgroup, p.user)
        && spec_ns_contained_in_user(p.time, p.user)
        && spec_ns_contained_in_user(p.time_for_children, p.user)
}

#[allow(dead_code)]
impl NsProxyMeta {
    pub const fn init_root() -> (p: Self)
        ensures
            spec_nsproxy_containment(p),
            p.user.level == 0u32,
            p.pid.level == 0u32,
    {
        let user = NsHierarchyMeta { id: 0, level: 0, parent_id: None, owner_user_ns: 0 };
        let pid = NsHierarchyMeta { id: 0, level: 0, parent_id: None, owner_user_ns: 0 };
        let leaf = NsLeafMeta { id: 0, owner_user_ns: 0, owner_level: 0 };
        NsProxyMeta {
            user,
            uts: leaf,
            ipc: leaf,
            net: leaf,
            mnt: None,
            pid,
            pid_for_children: pid,
            time: leaf,
            time_for_children: leaf,
            cgroup: leaf,
        }
    }

    /// Create a child `UserNs` descriptor if nesting depth `< MAX_NS_DEPTH` and `new_id != 0`.
    pub const fn nest_user_ns(parent: NsHierarchyMeta, new_id: u32) -> (res: Result<NsHierarchyMeta, i32>)
        requires
            spec_ns_hierarchy_valid(parent),
            new_id != 0u32,
        ensures
            res.is_ok() ==> spec_ns_parent_contained(res.unwrap(), parent),
            res.is_ok() ==> res.unwrap().owner_user_ns == parent.id,
            parent.level >= MAX_NS_DEPTH ==> res.is_err(),
    {
        let level = match can_nest_ns(parent.level) {
            Ok(l) => l,
            Err(e) => return Err(e),
        };
        Ok(NsHierarchyMeta {
            id: new_id,
            level,
            parent_id: Some(parent.id),
            owner_user_ns: parent.id,
        })
    }

    /// Create a child `PidNs` descriptor owned by `cur_user`, preserving depth bounds.
    pub const fn nest_pid_ns(
        parent: NsHierarchyMeta,
        cur_user: NsHierarchyMeta,
        new_id: u32,
    ) -> (res: Result<NsHierarchyMeta, i32>)
        requires
            spec_ns_hierarchy_valid(parent),
            spec_ns_hierarchy_valid(cur_user),
            new_id != 0u32,
        ensures
            res.is_ok() ==> spec_ns_parent_contained(res.unwrap(), parent),
            res.is_ok() ==> res.unwrap().owner_user_ns == cur_user.id,
            parent.level >= MAX_NS_DEPTH ==> res.is_err(),
    {
        let level = match can_nest_ns(parent.level) {
            Ok(l) => l,
            Err(e) => return Err(e),
        };
        Ok(NsHierarchyMeta {
            id: new_id,
            level,
            parent_id: Some(parent.id),
            owner_user_ns: cur_user.id,
        })
    }

    /// Create a child leaf namespace (`MNT`, `NET`, `CGROUP`, `UTS`, `IPC`, `TIME`)
    /// owned by the effective user namespace `effective_user`.
    pub const fn new_owned_leaf(effective_user: NsHierarchyMeta, new_id: u32) -> (leaf: NsLeafMeta)
        requires
            spec_ns_hierarchy_valid(effective_user),
        ensures
            spec_ns_contained_in_user(leaf, effective_user),
            leaf.id == new_id,
            leaf.owner_user_ns == effective_user.id,
            leaf.owner_level == effective_user.level,
    {
        NsLeafMeta {
            id: new_id,
            owner_user_ns: effective_user.id,
            owner_level: effective_user.level,
        }
    }

    /// Containment theorem: cloning/unsharing namespaces with `CLONE_NEW*` flags preserves
    /// depth bounds (`<= MAX_NS_DEPTH`), parent containment, and user-ns ownership hierarchy
    /// across User/PID/MNT/NET/CGROUP/UTS/IPC/TIME namespaces without altering uncloned namespaces.
    pub const fn copy_with_flags(
        &self,
        flags: u64,
        next_user_id: u32,
        next_pid_id: u32,
        next_uts_id: u32,
        next_ipc_id: u32,
        next_net_id: u32,
        next_mnt_id: u32,
        next_cg_id: u32,
        for_unshare: bool,
    ) -> (res: Result<Self, i32>)
        requires
            spec_nsproxy_containment(*self),
            next_user_id != 0u32,
            next_pid_id != 0u32,
        ensures
            res.is_ok() ==> spec_nsproxy_containment(res.unwrap()),
            res.is_ok() && (flags & CLONE_NEWUSER) != 0u64 ==> (
                res.unwrap().user.level == self.user.level + 1u32
                && res.unwrap().user.parent_id == Some(self.user.id)
                && res.unwrap().user.owner_user_ns == self.user.id
            ),
            res.is_ok() && (flags & CLONE_NEWPID) != 0u64 ==> (
                res.unwrap().pid_for_children.level == self.pid_for_children.level + 1u32
                && res.unwrap().pid_for_children.parent_id == Some(self.pid_for_children.id)
                && (!for_unshare ==> res.unwrap().pid == res.unwrap().pid_for_children)
                && (for_unshare ==> res.unwrap().pid == self.pid)
            ),
            res.is_ok() && (flags & CLONE_NEWNET) != 0u64 ==> (
                res.unwrap().net.owner_user_ns == res.unwrap().user.id
                && res.unwrap().net.owner_level == res.unwrap().user.level
            ),
            res.is_ok() && (flags & CLONE_NEWNET) == 0u64 ==> res.unwrap().net == self.net,
            res.is_ok() && (flags & CLONE_NEWCGROUP) != 0u64 ==> (
                res.unwrap().cgroup.owner_user_ns == res.unwrap().user.id
                && res.unwrap().cgroup.owner_level == res.unwrap().user.level
            ),
            res.is_ok() && (flags & CLONE_NEWCGROUP) == 0u64 ==> res.unwrap().cgroup == self.cgroup,
            res.is_ok() && (flags & CLONE_NEWNS) != 0u64 ==> (
                res.unwrap().mnt.is_some()
                && res.unwrap().mnt.unwrap().owner_user_ns == res.unwrap().user.id
                && res.unwrap().mnt.unwrap().owner_level == res.unwrap().user.level
            ),
            res.is_ok() && (flags & CLONE_NEWNS) == 0u64 ==> res.unwrap().mnt == self.mnt,
            res.is_ok() && (flags & CLONE_NEWUTS) == 0u64 ==> res.unwrap().uts == self.uts,
            res.is_ok() && (flags & CLONE_NEWIPC) == 0u64 ==> res.unwrap().ipc == self.ipc,
    {
        let mut out = *self;
        if (flags & CLONE_NEWUSER) != 0 {
            let child_u = match Self::nest_user_ns(self.user, next_user_id) {
                Ok(u) => u,
                Err(e) => return Err(e),
            };
            out.user = child_u;
        }
        if (flags & CLONE_NEWUTS) != 0 {
            out.uts = Self::new_owned_leaf(out.user, next_uts_id);
        }
        if (flags & CLONE_NEWIPC) != 0 {
            out.ipc = Self::new_owned_leaf(out.user, next_ipc_id);
        }
        if (flags & CLONE_NEWNET) != 0 {
            out.net = Self::new_owned_leaf(out.user, next_net_id);
        }
        if (flags & CLONE_NEWNS) != 0 {
            out.mnt = Some(Self::new_owned_leaf(out.user, next_mnt_id));
        }
        if (flags & CLONE_NEWCGROUP) != 0 {
            out.cgroup = Self::new_owned_leaf(out.user, next_cg_id);
        }
        if (flags & CLONE_NEWPID) != 0 {
            let child_pid = match Self::nest_pid_ns(self.pid_for_children, out.user, next_pid_id) {
                Ok(p) => p,
                Err(e) => return Err(e),
            };
            out.pid_for_children = child_pid;
            if !for_unshare {
                out.pid = child_pid;
            }
        }
        Ok(out)
    }
}


} // verus!
