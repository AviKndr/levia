// SPDX-License-Identifier: Apache-2.0
//! Verified NUMA topology, nodemask bitops, memory policy validation, and node selection.
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_NODES: usize = 8;
pub const MAX_NUMA_CPUS: usize = 64;
pub const LOCAL_DISTANCE: u8 = 10;
pub const REMOTE_DISTANCE: u8 = 20;

pub const MPOL_DEFAULT: u16 = 0;
pub const MPOL_PREFERRED: u16 = 1;
pub const MPOL_BIND: u16 = 2;
pub const MPOL_INTERLEAVE: u16 = 3;
pub const MPOL_LOCAL: u16 = 4;
pub const MPOL_PREFERRED_MANY: u16 = 5;
pub const MPOL_WEIGHTED_INTERLEAVE: u16 = 6;
pub const MPOL_MAX: u16 = 7;

pub const MPOL_F_STATIC_NODES: u16 = 1 << 15;
pub const MPOL_F_RELATIVE_NODES: u16 = 1 << 14;
pub const MPOL_F_NUMA_BALANCING: u16 = 1 << 13;
pub const MPOL_MODE_FLAGS_MASK: u16 =
    MPOL_F_STATIC_NODES | MPOL_F_RELATIVE_NODES | MPOL_F_NUMA_BALANCING;

pub const MPOL_MF_STRICT: u32 = 1;
pub const MPOL_MF_MOVE: u32 = 2;
pub const MPOL_MF_MOVE_ALL: u32 = 4;
pub const MPOL_MF_VALID: u32 = MPOL_MF_STRICT | MPOL_MF_MOVE | MPOL_MF_MOVE_ALL;

pub const MPOL_F_NODE: u32 = 1;
pub const MPOL_F_ADDR: u32 = 2;
pub const MPOL_F_MEMS_ALLOWED: u32 = 4;
pub const MPOL_F_GET_VALID: u32 = MPOL_F_NODE | MPOL_F_ADDR | MPOL_F_MEMS_ALLOWED;

pub open spec fn spec_bit_set(mask: u64, bit_idx: u8) -> bool {
    (mask & (1u64 << (bit_idx as u64))) != 0u64
}

pub open spec fn spec_node_bit(node: u8) -> u64 {
    1u64 << (node as u64)
}

pub open spec fn spec_node_in_mask(mask: u64, node: u8) -> bool {
    (node as usize) < MAX_NODES && ((mask >> (node as u64)) & 1u64) != 0u64
}

pub open spec fn spec_popcount_upto(mask: u64, upto: u32) -> nat
    decreases upto,
{
    if upto == 0u32 {
        0nat
    } else {
        let prev = (upto - 1u32) as u32;
        spec_popcount_upto(mask, prev)
            + (if (mask & (1u64 << (prev as u64))) != 0u64 { 1nat } else { 0nat })
    }
}

pub open spec fn spec_prefix_mask(upto: u32) -> u64
    decreases upto,
{
    if upto == 0u32 {
        0u64
    } else {
        let prev = (upto - 1u32) as u32;
        spec_prefix_mask(prev) | (1u64 << (prev as u64))
    }
}

proof fn lemma_popcount_le_upto(mask: u64, upto: u32)
    requires
        upto <= 64u32,
    ensures
        spec_popcount_upto(mask, upto) <= upto as nat,
    decreases upto,
{
    if upto > 0u32 {
        lemma_popcount_le_upto(mask, (upto - 1u32) as u32);
    }
}

proof fn lemma_popcount_zero_iff(mask: u64, upto: u32)
    requires
        upto <= 64u32,
    ensures
        spec_popcount_upto(mask, upto) == 0nat <==> (mask & spec_prefix_mask(upto)) == 0u64,
    decreases upto,
{
    if upto > 0u32 {
        let prev = (upto - 1u32) as u32;
        lemma_popcount_zero_iff(mask, prev);
        let p = spec_prefix_mask(prev);
        let bit = 1u64 << (prev as u64);
        assert(((mask & (p | bit)) == 0u64) <==> ((mask & p) == 0u64 && (mask & bit) == 0u64))
            by (bit_vector);
    } else {
        assert((mask & 0u64) == 0u64) by (bit_vector);
    }
}

proof fn lemma_prefix_mask_64()
    ensures
        spec_prefix_mask(64u32) == u64::MAX,
{
    assert(spec_prefix_mask(64u32) == u64::MAX) by (compute_only);
}

proof fn lemma_bit_set_means_nonzero_and_shift(mask: u64, bit_idx: u8)
    requires
        bit_idx < 64u8,
        (mask & (1u64 << (bit_idx as u64))) != 0u64,
    ensures
        mask != 0u64,
        ((mask >> (bit_idx as u64)) & 1u64) != 0u64,
{
    assert(mask != 0u64 && ((mask >> (bit_idx as u64)) & 1u64) != 0u64) by (bit_vector)
        requires
            bit_idx < 64u8,
            (mask & (1u64 << (bit_idx as u64))) != 0u64;
}

proof fn lemma_valid_nodes_mask_implies_lt_8(mask: u64, bit_idx: u8)
    requires
        bit_idx < 64u8,
        (mask & !0xffu64) == 0u64,
        (mask & (1u64 << (bit_idx as u64))) != 0u64,
    ensures
        bit_idx < MAX_NODES as u8,
{
    assert(bit_idx < 8u8) by (bit_vector)
        requires
            bit_idx < 64u8,
            (mask & !0xffu64) == 0u64,
            (mask & (1u64 << (bit_idx as u64))) != 0u64;
}

/// Count set bits in `mask`.
pub fn mask_popcount(mask: u64) -> (cnt: u32)
    ensures
        cnt <= 64u32,
        cnt as nat == spec_popcount_upto(mask, 64u32),
        mask == 0u64 <==> cnt == 0u32,
        mask != 0u64 <==> cnt >= 1u32,
        (mask & !0xffu64) == 0u64 ==> cnt <= 8u32,
{
    let mut cnt: u32 = 0;
    let mut i: u32 = 0;
    while i < 64u32
        invariant
            0u32 <= i <= 64u32,
            cnt <= i,
            cnt as nat == spec_popcount_upto(mask, i),
            (mask & !0xffu64) == 0u64 ==> (i <= 8u32 ==> cnt <= i) && (i >= 8u32 ==> cnt <= 8u32),
        decreases 64u32 - i,
    {
        let bit = 1u64 << (i as u64);
        if (mask & bit) != 0u64 {
            if (mask & !0xffu64) == 0u64 {
                proof {
                    lemma_valid_nodes_mask_implies_lt_8(mask, i as u8);
                }
            }
            cnt += 1u32;
        }
        i += 1u32;
    }
    proof {
        lemma_popcount_zero_iff(mask, 64u32);
        lemma_prefix_mask_64();
        assert((mask & u64::MAX) == mask) by (bit_vector);
    }
    cnt
}

/// Return the lowest set bit index (`0..64`) in `mask`, or `None` if `mask == 0`.
pub fn mask_first_set(mask: u64) -> (res: Option<u8>)
    ensures
        res.is_some() <==> mask != 0u64,
        res.is_some() ==> ({
            let b = res.unwrap();
            b < 64u8
                && (mask & (1u64 << (b as u64))) != 0u64
                && ((mask >> (b as u64)) & 1u64) != 0u64
                && (forall|k: u8| k < b ==> !spec_bit_set(mask, k))
        }),
{
    let mut i: u32 = 0;
    let mut prefix: u64 = 0u64;
    proof {
        assert((mask & 0u64) == 0u64) by (bit_vector);
    }
    while i < 64u32
        invariant
            0u32 <= i <= 64u32,
            prefix == spec_prefix_mask(i),
            (mask & prefix) == 0u64,
            forall|k: u8| (k as u32) < i ==> !spec_bit_set(mask, k),
        decreases 64u32 - i,
    {
        let bit = 1u64 << (i as u64);
        if (mask & bit) != 0u64 {
            let b = i as u8;
            proof {
                lemma_bit_set_means_nonzero_and_shift(mask, b);
            }
            return Some(b);
        }
        proof {
            assert((mask & (prefix | bit)) == 0u64) by (bit_vector)
                requires (mask & prefix) == 0u64, (mask & bit) == 0u64;
        }
        prefix = prefix | bit;
        i += 1u32;
    }
    proof {
        lemma_prefix_mask_64();
        assert((mask & u64::MAX) == mask) by (bit_vector);
    }
    None
}

/// Return the `n`-th (0-indexed) set bit index (`0..64`) in `mask`, or `None` if fewer than `n + 1` bits are set.
pub fn mask_nth_set(mask: u64, n: u32) -> (res: Option<u8>)
    ensures
        res.is_some() <==> (n as nat) < spec_popcount_upto(mask, 64u32),
        res.is_some() ==> ({
            let b = res.unwrap();
            b < 64u8
                && (mask & (1u64 << (b as u64))) != 0u64
                && ((mask >> (b as u64)) & 1u64) != 0u64
        }),
{
    let mut seen: u32 = 0;
    let mut i: u32 = 0;
    while i < 64u32
        invariant
            0u32 <= i <= 64u32,
            seen <= i,
            seen as nat == spec_popcount_upto(mask, i),
            seen <= n,
        decreases 64u32 - i,
    {
        let bit = 1u64 << (i as u64);
        if (mask & bit) != 0u64 {
            if seen == n {
                let b = i as u8;
                proof {
                    lemma_bit_set_means_nonzero_and_shift(mask, b);
                    lemma_popcount_monotone_lt(mask, i, 64u32);
                }
                return Some(b);
            }
            seen += 1u32;
        }
        i += 1u32;
    }
    None
}

proof fn lemma_popcount_monotone_lt(mask: u64, lo: u32, hi: u32)
    requires
        lo < hi <= 64u32,
        (mask & (1u64 << (lo as u64))) != 0u64,
    ensures
        spec_popcount_upto(mask, lo) < spec_popcount_upto(mask, hi),
    decreases hi - lo,
{
    if hi == lo + 1u32 {
        assert(spec_popcount_upto(mask, hi) == spec_popcount_upto(mask, lo) + 1nat);
    } else {
        lemma_popcount_monotone_lt(mask, lo, (hi - 1u32) as u32);
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NumaTopology {
    pub nr_nodes: usize,
    pub nr_cpus: usize,
    pub online_mask: u64,
    pub cpu_to_node: [u8; MAX_NUMA_CPUS],
    pub distances: [[u8; MAX_NODES]; MAX_NODES],
    pub node_mem_pages: [u64; MAX_NODES],
}

impl NumaTopology {
    pub open spec fn spec_wf(self) -> bool {
        1usize <= self.nr_nodes
            && self.nr_nodes <= MAX_NODES
            && 1usize <= self.nr_cpus
            && self.nr_cpus <= MAX_NUMA_CPUS
            && (self.online_mask & 1u64) != 0u64
            && (self.online_mask & !0xffu64) == 0u64
            && (forall|c: int| 0 <= c < MAX_NUMA_CPUS ==> (self.cpu_to_node[c] as usize) < MAX_NODES)
    }

    pub const fn default_single_node(cpus: usize, pages: u64) -> (t: Self)
        ensures
            t.spec_wf(),
            t.nr_nodes == 1usize,
            t.online_mask == 1u64,
            t.node_mem_pages[0] == pages,
    {
        let clamped_cpus = if cpus == 0 {
            1usize
        } else if cpus > MAX_NUMA_CPUS {
            MAX_NUMA_CPUS
        } else {
            cpus
        };
        let d = LOCAL_DISTANCE;
        let r = REMOTE_DISTANCE;
        let distances = [
            [d, r, r, r, r, r, r, r],
            [r, d, r, r, r, r, r, r],
            [r, r, d, r, r, r, r, r],
            [r, r, r, d, r, r, r, r],
            [r, r, r, r, d, r, r, r],
            [r, r, r, r, r, d, r, r],
            [r, r, r, r, r, r, d, r],
            [r, r, r, r, r, r, r, d],
        ];
        let t = NumaTopology {
            nr_nodes: 1,
            nr_cpus: clamped_cpus,
            online_mask: 1u64,
            cpu_to_node: [0u8; MAX_NUMA_CPUS],
            distances,
            node_mem_pages: [pages, 0, 0, 0, 0, 0, 0, 0],
        };
        proof {
            assert(((1u64 & 1u64) != 0u64) && ((1u64 & !0xffu64) == 0u64)) by (bit_vector);
        }
        t
    }

    pub fn from_fdt_hints(nr_nodes: usize, online_mask: u64, cpus: usize, total_pages: u64) -> (t: Self)
        ensures
            t.spec_wf(),
    {
        let nodes = if nr_nodes == 0 {
            1usize
        } else if nr_nodes > MAX_NODES {
            MAX_NODES
        } else {
            nr_nodes
        };
        let clamped_cpus = if cpus == 0 {
            1usize
        } else if cpus > MAX_NUMA_CPUS {
            MAX_NUMA_CPUS
        } else {
            cpus
        };
        let limit_mask: u64 = if nodes >= MAX_NODES {
            let m = 0xffu64;
            proof {
                assert((m & !0xffu64) == 0u64) by (bit_vector)
                    requires m == 0xffu64;
            }
            m
        } else {
            let shifted = 1u64 << (nodes as u64);
            proof {
                assert(shifted >= 1u64 && (((shifted - 1u64) as u64) & !0xffu64) == 0u64) by (bit_vector)
                    requires
                        1usize <= nodes,
                        nodes < 8usize,
                        shifted == (1u64 << (nodes as u64));
            }
            shifted - 1u64
        };
        let eff_mask = (online_mask & limit_mask) | 1u64;
        proof {
            assert(((eff_mask & 1u64) != 0u64) && eff_mask != 0u64 && ((eff_mask & !0xffu64) == 0u64))
                by (bit_vector)
                requires
                    (limit_mask & !0xffu64) == 0u64,
                    eff_mask == ((online_mask & limit_mask) | 1u64);
        }

        let n_online = mask_popcount(eff_mask);
        let mut cpu_to_node = [0u8; MAX_NUMA_CPUS];
        let mut c: usize = 0;
        while c < clamped_cpus
            invariant
                0 <= c <= clamped_cpus <= MAX_NUMA_CPUS,
                1u32 <= n_online,
                n_online as nat == spec_popcount_upto(eff_mask, 64u32),
                (eff_mask & !0xffu64) == 0u64,
                forall|k: int| 0 <= k < MAX_NUMA_CPUS ==> (cpu_to_node[k] as usize) < MAX_NODES,
            decreases clamped_cpus - c,
        {
            let nth = (c as u32) % n_online;
            let chosen = match mask_nth_set(eff_mask, nth) {
                Some(nd) => {
                    proof {
                        lemma_valid_nodes_mask_implies_lt_8(eff_mask, nd);
                    }
                    nd
                }
                None => 0u8,
            };
            cpu_to_node[c] = chosen;
            c += 1;
        }

        let mut node_mem_pages = [0u64; MAX_NODES];
        let per_node = total_pages / (n_online as u64);
        let rem = total_pages % (n_online as u64);
        let mut ni: usize = 0;
        while ni < MAX_NODES
            invariant
                0 <= ni <= MAX_NODES,
            decreases MAX_NODES - ni,
        {
            if (eff_mask & (1u64 << (ni as u64))) != 0u64 {
                node_mem_pages[ni] = if ni == 0 {
                    per_node.saturating_add(rem)
                } else {
                    per_node
                };
            }
            ni += 1;
        }

        let d = LOCAL_DISTANCE;
        let r = REMOTE_DISTANCE;
        let distances = [
            [d, r, r, r, r, r, r, r],
            [r, d, r, r, r, r, r, r],
            [r, r, d, r, r, r, r, r],
            [r, r, r, d, r, r, r, r],
            [r, r, r, r, d, r, r, r],
            [r, r, r, r, r, d, r, r],
            [r, r, r, r, r, r, d, r],
            [r, r, r, r, r, r, r, d],
        ];
        NumaTopology {
            nr_nodes: nodes,
            nr_cpus: clamped_cpus,
            online_mask: eff_mask,
            cpu_to_node,
            distances,
            node_mem_pages,
        }
    }

    pub fn cpu_node(&self, cpu: usize) -> (node: u8)
        requires
            self.spec_wf(),
        ensures
            (node as usize) < MAX_NODES,
    {
        if cpu < MAX_NUMA_CPUS {
            self.cpu_to_node[cpu]
        } else {
            0
        }
    }

    pub fn distance(&self, from: usize, to: usize) -> (dist: u8)
        requires
            self.spec_wf(),
    {
        if from < MAX_NODES && to < MAX_NODES {
            self.distances[from][to]
        } else {
            REMOTE_DISTANCE
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MemPolicy {
    pub mode: u16,
    pub flags: u16,
    pub nodemask: u64,
    pub preferred_node: u8,
    pub home_node: i8,
    pub weights: [u8; MAX_NODES],
}

impl MemPolicy {
    pub const fn default_policy() -> (p: Self)
        ensures
            p.mode == MPOL_DEFAULT,
            p.flags == 0u16,
            p.nodemask == 0u64,
            p.preferred_node == 0u8,
            p.home_node == -1i8,
    {
        MemPolicy {
            mode: MPOL_DEFAULT,
            flags: 0,
            nodemask: 0,
            preferred_node: 0,
            home_node: -1,
            weights: [1u8; MAX_NODES],
        }
    }
}

/// Validate and normalize a Linux `set_mempolicy`/`mbind` memory policy specification.
pub fn validate_mempolicy(
    mode: u16,
    flags: u16,
    nodemask: u64,
    online_mask: u64,
) -> (res: Result<MemPolicy, i32>)
    ensures
        res.is_ok() ==> ({
            let p = res.unwrap();
            p.mode < MPOL_MAX
                && (p.flags & !MPOL_MODE_FLAGS_MASK) == 0u16
                && (p.preferred_node as usize) < MAX_NODES
                && (p.mode == MPOL_BIND ==> (p.nodemask & (online_mask & 0xffu64)) != 0u64)
        }),
        (res.is_ok() && (mode == MPOL_LOCAL || (mode == MPOL_PREFERRED && nodemask == 0u64))) ==> ({
            let p = res.unwrap();
            p.mode == MPOL_LOCAL && p.nodemask == 0u64
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & !MPOL_MODE_FLAGS_MASK) != 0u16 {
        return Err(EINVAL);
    }
    if (flags & MPOL_F_STATIC_NODES) != 0u16 && (flags & MPOL_F_RELATIVE_NODES) != 0u16 {
        return Err(EINVAL);
    }
    if (flags & MPOL_F_NUMA_BALANCING) != 0u16 && mode != MPOL_BIND {
        return Err(EINVAL);
    }
    if mode >= MPOL_MAX {
        return Err(EINVAL);
    }
    let valid_online = online_mask & 0xffu64;
    if valid_online == 0u64 {
        return Err(EINVAL);
    }

    if mode == MPOL_DEFAULT {
        if flags != 0u16 || nodemask != 0u64 {
            return Err(EINVAL);
        }
        proof {
            let fm = MPOL_MODE_FLAGS_MASK;
            assert((0u16 & !fm) == 0u16) by (bit_vector);
        }
        return Ok(MemPolicy::default_policy());
    }
    // mpol_new(): MPOL_LOCAL, and MPOL_PREFERRED with no node, take no
    // nodes and neither MPOL_F_STATIC_NODES nor MPOL_F_RELATIVE_NODES.
    if mode == MPOL_LOCAL {
        if nodemask != 0u64 || (flags & (MPOL_F_STATIC_NODES | MPOL_F_RELATIVE_NODES)) != 0u16 {
            return Err(EINVAL);
        }
        return Ok(MemPolicy {
            mode: MPOL_LOCAL,
            flags,
            nodemask: 0u64,
            preferred_node: 0u8,
            home_node: -1i8,
            weights: [1u8; MAX_NODES],
        });
    }
    if mode == MPOL_PREFERRED {
        if nodemask == 0u64 {
            if (flags & (MPOL_F_STATIC_NODES | MPOL_F_RELATIVE_NODES)) != 0u16 {
                return Err(EINVAL);
            }
            // Since 5.14 (7858d7bca7fb) it becomes MPOL_LOCAL outright, and
            // get_mempolicy() reports MPOL_LOCAL.
            return Ok(MemPolicy {
                mode: MPOL_LOCAL,
                flags,
                nodemask: 0u64,
                preferred_node: 0u8,
                home_node: -1i8,
                weights: [1u8; MAX_NODES],
            });
        }
        let eff = nodemask & valid_online;
        if eff == 0u64 {
            return Err(EINVAL);
        }
        let pref = match mask_first_set(eff) {
            Some(b) => {
                proof {
                    assert((eff & !0xffu64) == 0u64) by (bit_vector)
                        requires eff == (nodemask & (online_mask & 0xffu64));
                    lemma_valid_nodes_mask_implies_lt_8(eff, b);
                }
                b
            }
            None => return Err(EINVAL),
        };
        return Ok(MemPolicy {
            mode: MPOL_PREFERRED,
            flags,
            nodemask: eff,
            preferred_node: pref,
            home_node: -1i8,
            weights: [1u8; MAX_NODES],
        });
    }

    // MPOL_BIND, MPOL_INTERLEAVE, MPOL_PREFERRED_MANY, MPOL_WEIGHTED_INTERLEAVE
    let eff = nodemask & valid_online;
    if eff == 0u64 {
        return Err(EINVAL);
    }
    let first = match mask_first_set(eff) {
        Some(b) => {
            proof {
                assert((eff & !0xffu64) == 0u64) by (bit_vector)
                    requires eff == (nodemask & (online_mask & 0xffu64));
                lemma_valid_nodes_mask_implies_lt_8(eff, b);
            }
            b
        }
        None => return Err(EINVAL),
    };
    proof {
        assert((eff & (online_mask & 0xffu64)) == eff) by (bit_vector)
            requires eff == (nodemask & (online_mask & 0xffu64));
    }
    Ok(MemPolicy {
        mode,
        flags,
        nodemask: eff,
        preferred_node: first,
        home_node: -1i8,
        weights: [1u8; MAX_NODES],
    })
}

fn first_node_in_valid_mask(mask: u64) -> (node: u8)
    requires
        mask != 0u64,
        (mask & !0xffu64) == 0u64,
    ensures
        node < (MAX_NODES as u8),
        (mask & (1u64 << (node as u64))) != 0u64,
        ((mask >> (node as u64)) & 1u64) != 0u64,
{
    match mask_first_set(mask) {
        Some(b) => {
            proof {
                lemma_valid_nodes_mask_implies_lt_8(mask, b);
            }
            b
        }
        None => 0u8,
    }
}

fn node_is_in_valid_mask(mask: u64, node: u8) -> (ok: bool)
    requires
        (mask & !0xffu64) == 0u64,
    ensures
        ok <==> (node < (MAX_NODES as u8) && (mask & (1u64 << (node as u64))) != 0u64 && ((mask >> (node as u64)) & 1u64) != 0u64),
{
    if node >= MAX_NODES as u8 {
        return false;
    }
    let bit = 1u64 << (node as u64);
    let ok = (mask & bit) != 0u64;
    proof {
        if ok {
            lemma_bit_set_means_nonzero_and_shift(mask, node);
        }
        assert(((mask >> (node as u64)) & 1u64) != 0u64 <==> (mask & bit) != 0u64) by (bit_vector)
            requires node < 8u8, bit == (1u64 << (node as u64));
    }
    ok
}

proof fn lemma_submask_hit(sub: u64, sup: u64, node: u8)
    requires
        node < 8u8,
        (sub & !0xffu64) == 0u64,
        (sub & !sup) == 0u64,
        (sub & (1u64 << (node as u64))) != 0u64,
    ensures
        ((sup >> (node as u64)) & 1u64) != 0u64,
        (sup & (1u64 << (node as u64))) != 0u64,
{
    let bit = 1u64 << (node as u64);
    assert(((sup >> (node as u64)) & 1u64) != 0u64 && (sup & bit) != 0u64) by (bit_vector)
        requires
            node < 8u8,
            bit == (1u64 << (node as u64)),
            (sub & !sup) == 0u64,
            (sub & bit) != 0u64;
}

/// Select an online NUMA node according to `policy`, `online_mask`, `current_node`, and `interleave_idx`.
#[verifier::spinoff_prover]
pub fn select_node(
    policy: &MemPolicy,
    online_mask: u64,
    current_node: u8,
    interleave_idx: u64,
) -> (node: u8)
    requires
        (online_mask & 0xffu64) != 0u64,
    ensures
        node < (MAX_NODES as u8),
        ((online_mask >> (node as u64)) & 1u64) != 0u64,
        (policy.mode == MPOL_BIND && (policy.nodemask & (online_mask & 0xffu64)) != 0u64)
            ==> ((policy.nodemask >> (node as u64)) & 1u64) != 0u64,
{
    let valid_online = online_mask & 0xffu64;
    proof {
        assert((valid_online & !0xffu64) == 0u64 && (valid_online & !online_mask) == 0u64) by (bit_vector)
            requires valid_online == (online_mask & 0xffu64);
    }

    if policy.mode == MPOL_DEFAULT || policy.mode == MPOL_LOCAL {
        if node_is_in_valid_mask(valid_online, current_node) {
            proof { lemma_submask_hit(valid_online, online_mask, current_node); }
            return current_node;
        }
        let n = first_node_in_valid_mask(valid_online);
        proof { lemma_submask_hit(valid_online, online_mask, n); }
        return n;
    }

    if policy.mode == MPOL_PREFERRED {
        if policy.nodemask != 0u64 && node_is_in_valid_mask(valid_online, policy.preferred_node) {
            proof { lemma_submask_hit(valid_online, online_mask, policy.preferred_node); }
            return policy.preferred_node;
        }
        let nm = policy.nodemask;
        let cand = nm & valid_online;
        if cand != 0u64 {
            proof {
                assert((cand & !0xffu64) == 0u64 && (cand & !valid_online) == 0u64) by (bit_vector)
                    requires cand == (nm & valid_online), (valid_online & !0xffu64) == 0u64;
            }
            let n = first_node_in_valid_mask(cand);
            proof {
                lemma_submask_hit(cand, valid_online, n);
                lemma_submask_hit(valid_online, online_mask, n);
            }
            return n;
        }
        if node_is_in_valid_mask(valid_online, current_node) {
            proof { lemma_submask_hit(valid_online, online_mask, current_node); }
            return current_node;
        }
        let n = first_node_in_valid_mask(valid_online);
        proof { lemma_submask_hit(valid_online, online_mask, n); }
        return n;
    }

    let nm = policy.nodemask;
    let cand = nm & valid_online;
    if cand == 0u64 {
        if node_is_in_valid_mask(valid_online, current_node) {
            proof { lemma_submask_hit(valid_online, online_mask, current_node); }
            return current_node;
        }
        let n = first_node_in_valid_mask(valid_online);
        proof { lemma_submask_hit(valid_online, online_mask, n); }
        return n;
    }
    proof {
        assert((cand & !0xffu64) == 0u64 && (cand & !valid_online) == 0u64 && (cand & !nm) == 0u64)
            by (bit_vector)
            requires cand == (nm & valid_online), (valid_online & !0xffu64) == 0u64;
    }

    if policy.mode == MPOL_BIND || policy.mode == MPOL_PREFERRED_MANY {
        if policy.home_node >= 0i8 {
            let hn = policy.home_node as u8;
            if node_is_in_valid_mask(cand, hn) {
                proof {
                    lemma_submask_hit(cand, valid_online, hn);
                    lemma_submask_hit(valid_online, online_mask, hn);
                    lemma_submask_hit(cand, policy.nodemask, hn);
                }
                return hn;
            }
        }
        if node_is_in_valid_mask(cand, current_node) {
            proof {
                lemma_submask_hit(cand, valid_online, current_node);
                lemma_submask_hit(valid_online, online_mask, current_node);
                lemma_submask_hit(cand, policy.nodemask, current_node);
            }
            return current_node;
        }
        let n = first_node_in_valid_mask(cand);
        proof {
            lemma_submask_hit(cand, valid_online, n);
            lemma_submask_hit(valid_online, online_mask, n);
            lemma_submask_hit(cand, policy.nodemask, n);
        }
        return n;
    }

    if policy.mode == MPOL_INTERLEAVE {
        let cnt = mask_popcount(cand);
        let idx = (interleave_idx % (cnt as u64)) as u32;
        let n = match mask_nth_set(cand, idx) {
            Some(b) => {
                proof {
                    lemma_valid_nodes_mask_implies_lt_8(cand, b);
                }
                b
            }
            None => first_node_in_valid_mask(cand),
        };
        proof {
            lemma_submask_hit(cand, valid_online, n);
            lemma_submask_hit(valid_online, online_mask, n);
        }
        return n;
    }

    if policy.mode == MPOL_WEIGHTED_INTERLEAVE {
        let mut total_w: u64 = 0;
        let mut i: usize = 0;
        while i < MAX_NODES
            invariant
                0 <= i <= MAX_NODES,
                total_w <= (i as u64) * 255u64,
                policy.mode == MPOL_WEIGHTED_INTERLEAVE,
                cand != 0u64,
                (cand & !0xffu64) == 0u64,
                (cand & !valid_online) == 0u64,
                (valid_online & !0xffu64) == 0u64,
                (valid_online & !online_mask) == 0u64,
            decreases MAX_NODES - i,
        {
            if (cand & (1u64 << (i as u64))) != 0u64 {
                let w = if policy.weights[i] == 0u8 { 1u64 } else { policy.weights[i] as u64 };
                total_w += w;
            }
            i += 1;
        }
        if total_w > 0u64 {
            let target = interleave_idx % total_w;
            let mut acc: u64 = 0;
            let mut j: usize = 0;
            while j < MAX_NODES
                invariant
                    0 <= j <= MAX_NODES,
                    acc <= (j as u64) * 255u64,
                    policy.mode == MPOL_WEIGHTED_INTERLEAVE,
                    cand != 0u64,
                    (cand & !0xffu64) == 0u64,
                    (cand & !valid_online) == 0u64,
                    (valid_online & !0xffu64) == 0u64,
                    (valid_online & !online_mask) == 0u64,
                decreases MAX_NODES - j,
            {
                if (cand & (1u64 << (j as u64))) != 0u64 {
                    let w = if policy.weights[j] == 0u8 { 1u64 } else { policy.weights[j] as u64 };
                    acc += w;
                    if target < acc {
                        let n = j as u8;
                        proof {
                            lemma_submask_hit(cand, valid_online, n);
                            lemma_submask_hit(valid_online, online_mask, n);
                        }
                        return n;
                    }
                }
                j += 1;
            }
        }
        let n = first_node_in_valid_mask(cand);
        proof {
            lemma_submask_hit(cand, valid_online, n);
            lemma_submask_hit(valid_online, online_mask, n);
        }
        return n;
    }

    if node_is_in_valid_mask(valid_online, current_node) {
        proof { lemma_submask_hit(valid_online, online_mask, current_node); }
        return current_node;
    }
    let n = first_node_in_valid_mask(valid_online);
    proof { lemma_submask_hit(valid_online, online_mask, n); }
    n
}

} // verus!
