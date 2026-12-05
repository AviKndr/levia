// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Host unit tests for `VerifiedArena` and `VerifiedMap` / `VerifiedU64Map`.
use crate::arena::VerifiedArena;
use crate::map::{VerifiedMap, VerifiedU64Map};

#[test]
fn arena_alloc_free_reuse_and_bounds() {
    let mut a: VerifiedArena<u64> = VerifiedArena::new(4);
    assert_eq!(a.capacity(), 4);
    assert_eq!(a.len(), 0);
    assert!(a.is_empty());

    let mut ids = Vec::new();
    for i in 0..4u64 {
        let id = a.alloc(100 + i).expect("slot available");
        assert!(a.contains(id));
        assert_eq!(a.get(id), Some(&(100 + i)));
        ids.push(id);
    }
    assert_eq!(a.len(), 4);
    assert!(!a.is_empty());
    // Capacity exhausted -> None
    assert_eq!(a.alloc(999), None);

    // Mutate in place via get_mut
    *a.get_mut(ids[1]).unwrap() += 50;
    assert_eq!(a.get(ids[1]), Some(&151));

    // Free and check no double-free, then re-allocate
    assert_eq!(a.free(ids[1]), Some(151));
    assert!(!a.contains(ids[1]));
    assert_eq!(a.free(ids[1]), None);
    assert_eq!(a.free(99), None);
    assert_eq!(a.get(ids[1]), None);
    assert_eq!(a.get_mut(ids[1]), None);
    assert_eq!(a.len(), 3);

    let reused = a.alloc(777).expect("freed slot reused");
    assert_eq!(reused, ids[1]);
    assert_eq!(a.get(reused), Some(&777));
    assert_eq!(a.len(), 4);
}

#[test]
fn arena_zero_capacity() {
    let mut a: VerifiedArena<u32> = VerifiedArena::new(0);
    assert_eq!(a.capacity(), 0);
    assert!(a.is_empty());
    assert_eq!(a.alloc(1), None);
    assert_eq!(a.free(0), None);
    assert_eq!(a.get(0), None);
}

#[test]
fn map_insert_lookup_overwrite_remove_and_sorted() {
    let mut m: VerifiedU64Map<u32> = VerifiedMap::new();
    assert!(m.is_empty());
    assert_eq!(m.len(), 0);
    assert!(!m.contains_key(&10));
    assert_eq!(m.get(&10), None);

    // Out-of-order inserts
    assert_eq!(m.insert(30, 3), None);
    assert_eq!(m.insert(10, 1), None);
    assert_eq!(m.insert(20, 2), None);
    assert_eq!(m.insert(5, 0), None);
    assert_eq!(m.len(), 4);
    assert!(!m.is_empty());

    assert!(m.contains_key(&10));
    assert_eq!(m.get(&5), Some(&0));
    assert_eq!(m.get(&10), Some(&1));
    assert_eq!(m.get(&20), Some(&2));
    assert_eq!(m.get(&30), Some(&3));
    assert_eq!(m.get(&15), None);

    // Overwrite existing key returns previous value without growing len
    assert_eq!(m.insert(20, 22), Some(2));
    assert_eq!(m.len(), 4);
    assert_eq!(m.get(&20), Some(&22));

    // In-place get_mut
    *m.get_mut(&10).unwrap() = 11;
    assert_eq!(m.get(&10), Some(&11));

    // Remove present and absent keys
    assert_eq!(m.remove(&20), Some(22));
    assert_eq!(m.len(), 3);
    assert!(!m.contains_key(&20));
    assert_eq!(m.remove(&20), None);
    assert_eq!(m.remove(&999), None);
    assert_eq!(m.len(), 3);

    // Other keys remain intact
    assert_eq!(m.get(&5), Some(&0));
    assert_eq!(m.get(&10), Some(&11));
    assert_eq!(m.get(&30), Some(&3));
}

#[test]
fn map_supports_multiple_key_types() {
    static STATIC_MAP: VerifiedU64Map<usize> = VerifiedMap::new();
    assert!(STATIC_MAP.is_empty());

    let mut by_usize: VerifiedMap<usize, &'static str> = VerifiedMap::new();
    by_usize.insert(42, "a");
    by_usize.insert(7, "b");
    assert_eq!(by_usize.get(&7), Some(&"b"));
    assert_eq!(by_usize.remove(&42), Some("a"));
    assert_eq!(by_usize.len(), 1);
}
