// SPDX-License-Identifier: Apache-2.0
//! Verified Binder IPC protocol constants, 1-copy mmap arena allocator,
//! offset validator, binderfs name validator, and priority + uclamp inheritance.
extern crate alloc;

use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const BINDERFS_SUPER_MAGIC: u64 = 0x6c6f_6f70;
pub const BINDER_CURRENT_PROTOCOL_VERSION: i32 = 8;
pub const BINDER_MAJOR: u32 = 248;
pub const BINDER_MAX_MMAP_SIZE: usize = 4 * 1024 * 1024;
pub const BINDER_MAX_NAME_LEN: usize = 255;

// ioctl commands (aarch64 Linux UAPI)
pub const BINDER_CTL_ADD: u32 = 0xc108_6201;
pub const BINDER_WRITE_READ: u32 = 0xc030_6201;
pub const BINDER_SET_IDLE_TIMEOUT: u32 = 0x4008_6203;
pub const BINDER_SET_MAX_THREADS: u32 = 0x4004_6205;
pub const BINDER_SET_IDLE_PRIORITY: u32 = 0x4004_6206;
pub const BINDER_SET_CONTEXT_MGR: u32 = 0x4004_6207;
pub const BINDER_THREAD_EXIT: u32 = 0x4004_6208;
pub const BINDER_VERSION: u32 = 0xc004_6209;
pub const BINDER_GET_NODE_DEBUG_INFO: u32 = 0xc018_620b;
pub const BINDER_SET_CONTEXT_MGR_EXT: u32 = 0x4018_620d;
pub const BINDER_FREEZE: u32 = 0x400c_620e;
pub const BINDER_GET_FROZEN_INFO: u32 = 0xc00c_620f;
pub const BINDER_ENABLE_ONEWAY_SPAM_DETECTION: u32 = 0x4004_6210;
pub const BINDER_GET_EXTENDED_ERROR: u32 = 0xc00c_6211;

// Driver write commands (BC_*)
pub const BC_TRANSACTION: u32 = 0x4040_6300;
pub const BC_REPLY: u32 = 0x4040_6301;
pub const BC_FREE_BUFFER: u32 = 0x4008_6303;
pub const BC_INCREFS: u32 = 0x4004_6304;
pub const BC_ACQUIRE: u32 = 0x4004_6305;
pub const BC_RELEASE: u32 = 0x4004_6306;
pub const BC_DECREFS: u32 = 0x4004_6307;
pub const BC_INCREFS_DONE: u32 = 0x4010_6308;
pub const BC_ACQUIRE_DONE: u32 = 0x4010_6309;
pub const BC_REGISTER_LOOPER: u32 = 0x0000_630b;
pub const BC_ENTER_LOOPER: u32 = 0x0000_630c;
pub const BC_EXIT_LOOPER: u32 = 0x0000_630d;
pub const BC_REQUEST_DEATH_NOTIFICATION: u32 = 0x400c_630e;
pub const BC_CLEAR_DEATH_NOTIFICATION: u32 = 0x400c_630f;
pub const BC_DEAD_BINDER_DONE: u32 = 0x4008_6310;
pub const BC_TRANSACTION_SG: u32 = 0x4048_6311;
pub const BC_REPLY_SG: u32 = 0x4048_6312;

// Driver read commands (BR_*)
pub const BR_ERROR: u32 = 0x8004_7200;
pub const BR_OK: u32 = 0x0000_7201;
pub const BR_TRANSACTION: u32 = 0x8040_7202;
pub const BR_TRANSACTION_SEC_CTX: u32 = 0x8048_7202;
pub const BR_REPLY: u32 = 0x8040_7203;
pub const BR_DEAD_REPLY: u32 = 0x0000_7205;
pub const BR_TRANSACTION_COMPLETE: u32 = 0x0000_7206;
pub const BR_INCREFS: u32 = 0x8010_7207;
pub const BR_ACQUIRE: u32 = 0x8010_7208;
pub const BR_RELEASE: u32 = 0x8010_7209;
pub const BR_DECREFS: u32 = 0x8010_720a;
pub const BR_NOOP: u32 = 0x0000_720c;
pub const BR_SPAWN_LOOPER: u32 = 0x0000_720d;
pub const BR_DEAD_BINDER: u32 = 0x8008_720f;
pub const BR_CLEAR_DEATH_NOTIFICATION_DONE: u32 = 0x8008_7210;
pub const BR_FAILED_REPLY: u32 = 0x0000_7211;
pub const BR_FROZEN_REPLY: u32 = 0x0000_7212;
pub const BR_ONEWAY_SPAM_SUSPECT: u32 = 0x0000_7213;
pub const BR_TRANSACTION_PENDING_FROZEN: u32 = 0x0000_7214;

// Binder object types
pub const BINDER_TYPE_BINDER: u32 = 0x7362_2a85;
pub const BINDER_TYPE_WEAK_BINDER: u32 = 0x7762_2a85;
pub const BINDER_TYPE_HANDLE: u32 = 0x7368_2a85;
pub const BINDER_TYPE_WEAK_HANDLE: u32 = 0x7768_2a85;
pub const BINDER_TYPE_FD: u32 = 0x6664_2a85;
pub const BINDER_TYPE_FDA: u32 = 0x6664_6185;
pub const BINDER_TYPE_PTR: u32 = 0x7074_2a85;

// Transaction & object flags
pub const TF_ONE_WAY: u32 = 0x01;
pub const TF_ROOT_OBJECT: u32 = 0x04;
pub const TF_STATUS_CODE: u32 = 0x08;
pub const TF_ACCEPT_FDS: u32 = 0x10;
pub const TF_CLEAR_BUF: u32 = 0x20;

pub const FLAT_BINDER_FLAG_PRIORITY_MASK: u32 = 0xff;
pub const FLAT_BINDER_FLAG_ACCEPTS_FDS: u32 = 0x100;
pub const FLAT_BINDER_FLAG_TXN_SECURITY_CTX: u32 = 0x1000;
pub const BINDER_BUFFER_FLAG_HAS_PARENT: u32 = 0x01;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BinderSchedState {
    pub policy: u32,
    pub rt_prio: i32,
    pub pi_prio: i32,
    pub nice: i32,
    pub uclamp_min: u32,
    pub uclamp_max: u32,
}

pub open spec fn spec_clamp_nice(n: i32) -> i32 {
    if n < -20i32 { -20i32 } else if n > 19i32 { 19i32 } else { n }
}

pub open spec fn spec_clamp_pi(p: i32) -> i32 {
    if p <= 0i32 { 0i32 } else if p > 99i32 { 99i32 } else { p }
}

pub open spec fn spec_clamp_uclamp(u: u32) -> u32 {
    if u > 1024u32 { 1024u32 } else { u }
}

fn clamp_nice(n: i32) -> (r: i32)
    ensures
        r == spec_clamp_nice(n),
        -20i32 <= r <= 19i32,
{
    if n < -20i32 { -20i32 } else if n > 19i32 { 19i32 } else { n }
}

fn clamp_pi(p: i32) -> (r: i32)
    ensures
        r == spec_clamp_pi(p),
        0i32 <= r <= 99i32,
{
    if p <= 0i32 { 0i32 } else if p > 99i32 { 99i32 } else { p }
}

fn clamp_uclamp(u: u32) -> (r: u32)
    ensures
        r == spec_clamp_uclamp(u),
        r <= 1024u32,
{
    if u > 1024u32 { 1024u32 } else { u }
}

/// Compute verified inherited scheduler boost (RT PI + nice + uclamp) for a
/// synchronous Binder transaction from `caller` to `target`.
pub fn compute_binder_inherited_boost(
    caller: BinderSchedState,
    target: BinderSchedState,
    min_priority: u32,
    inherit_rt: bool,
) -> (res: BinderSchedState)
    ensures
        0i32 <= res.pi_prio <= 99i32,
        res.pi_prio >= spec_clamp_pi(target.pi_prio),
        -20i32 <= res.nice <= 19i32,
        res.nice <= spec_clamp_nice(target.nice),
        res.uclamp_min <= 1024u32,
        res.uclamp_max <= 1024u32,
        res.uclamp_min <= res.uclamp_max,
        res.uclamp_min >= spec_clamp_uclamp(target.uclamp_min),
{
    let t_pi = clamp_pi(target.pi_prio);
    let caller_rt = if caller.policy == 1u32 || caller.policy == 2u32 {
        clamp_pi(caller.rt_prio)
    } else {
        0i32
    };
    let caller_pi = clamp_pi(caller.pi_prio);
    let caller_eff_pi = if caller_rt > caller_pi { caller_rt } else { caller_pi };
    let eff_pi = if inherit_rt && caller_eff_pi > t_pi {
        caller_eff_pi
    } else {
        t_pi
    };

    let t_nice = clamp_nice(target.nice);
    let c_nice = clamp_nice(caller.nice);
    let min_nice_raw = (min_priority & FLAT_BINDER_FLAG_PRIORITY_MASK) as i32;
    let node_min_nice = if min_nice_raw >= 100i32 && min_nice_raw <= 139i32 {
        min_nice_raw - 120i32
    } else {
        19i32
    };
    let floor_nice = if c_nice < node_min_nice { c_nice } else { node_min_nice };
    let eff_nice = if floor_nice < t_nice { floor_nice } else { t_nice };

    let t_umin = clamp_uclamp(target.uclamp_min);
    let c_umin = clamp_uclamp(caller.uclamp_min);
    let eff_umin = if c_umin > t_umin { c_umin } else { t_umin };

    let t_umax = clamp_uclamp(target.uclamp_max);
    let c_umax = clamp_uclamp(caller.uclamp_max);
    let mut eff_umax = if c_umax > t_umax { c_umax } else { t_umax };
    if eff_umax < eff_umin {
        eff_umax = eff_umin;
    }

    BinderSchedState {
        policy: target.policy,
        rt_prio: target.rt_prio,
        pi_prio: eff_pi,
        nice: eff_nice,
        uclamp_min: eff_umin,
        uclamp_max: eff_umax,
    }
}

pub fn binder_align8(n: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> (
            res.unwrap() >= n
            && (res.unwrap() & 7usize) == 0usize
            && res.unwrap() <= n + 7usize
        ),
{
    let bumped = match n.checked_add(7usize) {
        Some(v) => v,
        None => return None,
    };
    let out = bumped & !7usize;
    proof {
        assert(out == (bumped & !7usize));
        assert(bumped == n + 7) by (bit_vector)
            requires bumped == n + 7usize;
        assert((out & 7usize) == 0usize && out <= bumped && bumped <= out + 7usize) by (bit_vector)
            requires out == (bumped & !7usize);
    }
    Some(out)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BinderSpan {
    pub offset: usize,
    pub len: usize,
    pub free: bool,
    pub is_oneway: bool,
    pub clear_on_free: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct BinderBufLayout {
    pub offset: usize,
    pub total_len: usize,
    pub offsets_off: usize,
    pub extra_off: usize,
}

pub struct BinderAlloc {
    pub capacity: usize,
    pub async_free: usize,
    pub spans: Vec<BinderSpan>,
}

pub closed spec fn spec_binder_spans_wf(spans: Seq<BinderSpan>, cap: usize) -> bool {
    cap <= BINDER_MAX_MMAP_SIZE
    && (cap & 7usize) == 0usize
    && spans.len() <= BINDER_MAX_MMAP_SIZE
    && if cap == 0usize {
        spans.len() == 0
    } else {
        spans.len() >= 1
        && spans[0].offset == 0usize
        && spans[spans.len() - 1].offset + spans[spans.len() - 1].len == cap
        && (forall|i: int| 0 <= i < spans.len() ==> (
            (#[trigger] spans[i]).len > 0usize
            && (spans[i].offset & 7usize) == 0usize
            && (spans[i].len & 7usize) == 0usize
            && spans[i].offset + spans[i].len <= cap
        ))
        && (forall|i: int| 0 <= i && i + 1 < spans.len() ==> (
            (#[trigger] spans[i]).offset + spans[i].len == spans[i + 1].offset
        ))
    }
}

proof fn lemma_align8_sub_add(a: usize, b: usize)
    requires
        (a & 7usize) == 0usize,
        (b & 7usize) == 0usize,
        a + b <= usize::MAX,
    ensures
        (((a + b) as usize) & 7usize) == 0usize,
        a >= b ==> (((a - b) as usize) & 7usize) == 0usize,
{
    assert(
        ((a & 7usize) == 0usize && (b & 7usize) == 0usize && a + b <= usize::MAX) ==> (
            ((((a + b) as usize) & 7usize) == 0usize)
            && (a >= b ==> (((a - b) as usize) & 7usize) == 0usize)
        )
    ) by (bit_vector);
}

proof fn lemma_spans_get_wf(spans: Seq<BinderSpan>, cap: usize, idx: int)
    requires
        spec_binder_spans_wf(spans, cap),
        0 <= idx < spans.len(),
    ensures
        cap > 0usize,
        spans[idx].len > 0usize,
        (spans[idx].offset & 7usize) == 0usize,
        (spans[idx].len & 7usize) == 0usize,
        spans[idx].offset + spans[idx].len <= cap,
        spans.len() <= BINDER_MAX_MMAP_SIZE,
{
}

proof fn lemma_spans_replace_same_geom(old_s: Seq<BinderSpan>, new_s: Seq<BinderSpan>, cap: usize, idx: int)
    requires
        spec_binder_spans_wf(old_s, cap),
        0 <= idx < old_s.len(),
        new_s.len() == old_s.len(),
        new_s[idx].offset == old_s[idx].offset,
        new_s[idx].len == old_s[idx].len,
        forall|i: int| 0 <= i < old_s.len() && i != idx ==> new_s[i] == old_s[i],
    ensures
        spec_binder_spans_wf(new_s, cap),
{
    assert forall|i: int| 0 <= i < new_s.len() implies (
        (#[trigger] new_s[i]).len > 0usize
        && (new_s[i].offset & 7usize) == 0usize
        && (new_s[i].len & 7usize) == 0usize
        && new_s[i].offset + new_s[i].len <= cap
    ) by {
        assert(old_s[i].len > 0usize);
    }
    assert forall|i: int| 0 <= i && i + 1 < new_s.len() implies (
        (#[trigger] new_s[i]).offset + new_s[i].len == new_s[i + 1].offset
    ) by {
        assert(old_s[i].offset + old_s[i].len == old_s[i + 1].offset);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_spans_split_wf(
    old_s: Seq<BinderSpan>,
    new_s: Seq<BinderSpan>,
    cap: usize,
    idx: int,
    take_len: usize,
)
    requires
        spec_binder_spans_wf(old_s, cap),
        0 <= idx < old_s.len(),
        old_s.len() < BINDER_MAX_MMAP_SIZE,
        0usize < take_len < old_s[idx].len,
        (take_len & 7usize) == 0usize,
        new_s == old_s.update(idx, BinderSpan {
            offset: old_s[idx].offset,
            len: take_len,
            free: new_s[idx].free,
            is_oneway: new_s[idx].is_oneway,
            clear_on_free: new_s[idx].clear_on_free,
        }).insert(idx + 1, BinderSpan {
            offset: (old_s[idx].offset + take_len) as usize,
            len: (old_s[idx].len - take_len) as usize,
            free: true,
            is_oneway: false,
            clear_on_free: false,
        }),
    ensures
        spec_binder_spans_wf(new_s, cap),
{
    lemma_align8_sub_add(old_s[idx].len, take_len);
    lemma_align8_sub_add(old_s[idx].offset, take_len);
    let mid = old_s.update(idx, new_s[idx]);
    assert(new_s.len() == old_s.len() + 1);
    assert forall|i: int| 0 <= i < new_s.len() implies (
        (#[trigger] new_s[i]).len > 0usize
        && (new_s[i].offset & 7usize) == 0usize
        && (new_s[i].len & 7usize) == 0usize
        && new_s[i].offset + new_s[i].len <= cap
    ) by {
        if i < idx {
            assert(new_s[i] == old_s[i]);
        } else if i == idx {
            assert(old_s[idx].len > 0usize);
        } else if i == idx + 1 {
            assert(old_s[idx].offset + old_s[idx].len <= cap);
        } else {
            assert(new_s[i] == mid[i - 1]);
            assert(mid[i - 1] == old_s[i - 1]);
        }
    }
    assert forall|i: int| 0 <= i && i + 1 < new_s.len() implies (
        (#[trigger] new_s[i]).offset + new_s[i].len == new_s[i + 1].offset
    ) by {
        if i + 1 < idx {
            assert(new_s[i] == old_s[i] && new_s[i + 1] == old_s[i + 1]);
        } else if i + 1 == idx {
            assert(new_s[i] == old_s[i] && new_s[idx].offset == old_s[idx].offset);
        } else if i == idx {
            assert(new_s[idx].offset + new_s[idx].len == new_s[idx + 1].offset);
        } else if i == idx + 1 {
            assert(old_s[idx].offset + old_s[idx].len == old_s[idx + 1].offset);
            assert(new_s[idx + 2] == old_s[idx + 1]);
        } else {
            assert(new_s[i] == old_s[i - 1] && new_s[i + 1] == old_s[i]);
            assert(old_s[i - 1].offset + old_s[i - 1].len == old_s[i].offset);
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_spans_merge_pair_wf(old_s: Seq<BinderSpan>, new_s: Seq<BinderSpan>, cap: usize, left: int)
    requires
        spec_binder_spans_wf(old_s, cap),
        0 <= left && left + 1 < old_s.len(),
        new_s == old_s.remove(left + 1).update(left, BinderSpan {
            offset: old_s[left].offset,
            len: (old_s[left].len + old_s[left + 1].len) as usize,
            free: true,
            is_oneway: false,
            clear_on_free: false,
        }),
    ensures
        spec_binder_spans_wf(new_s, cap),
{
    lemma_align8_sub_add(old_s[left].len, old_s[left + 1].len);
    assert(old_s[left].offset + old_s[left].len == old_s[left + 1].offset);
    assert(old_s[left + 1].offset + old_s[left + 1].len <= cap);
    let rem = old_s.remove(left + 1);
    assert(new_s.len() == old_s.len() - 1);
    assert(new_s[0].offset == 0usize) by {
        if left > 0 {
            assert(new_s[0] == rem[0] && rem[0] == old_s[0]);
        }
    }
    assert forall|i: int| 0 <= i < new_s.len() implies (
        (#[trigger] new_s[i]).len > 0usize
        && (new_s[i].offset & 7usize) == 0usize
        && (new_s[i].len & 7usize) == 0usize
        && new_s[i].offset + new_s[i].len <= cap
    ) by {
        if i < left {
            assert(new_s[i] == rem[i]);
            assert(rem[i] == old_s[i]);
        } else if i > left {
            assert(new_s[i] == rem[i]);
            assert(rem[i] == old_s[i + 1]);
        }
    }
    assert forall|i: int| 0 <= i && i + 1 < new_s.len() implies (
        (#[trigger] new_s[i]).offset + new_s[i].len == new_s[i + 1].offset
    ) by {
        if i + 1 < left {
            assert(new_s[i] == rem[i] && rem[i] == old_s[i]);
            assert(new_s[i + 1] == rem[i + 1] && rem[i + 1] == old_s[i + 1]);
            assert(old_s[i].offset + old_s[i].len == old_s[i + 1].offset);
        } else if i + 1 == left {
            assert(new_s[i] == rem[i] && rem[i] == old_s[i]);
            assert(old_s[i].offset + old_s[i].len == old_s[left].offset);
        } else if i == left {
            assert(new_s[left + 1] == rem[left + 1] && rem[left + 1] == old_s[left + 2]);
            assert(old_s[left + 1].offset + old_s[left + 1].len == old_s[left + 2].offset);
        } else {
            assert(new_s[i] == rem[i] && rem[i] == old_s[i + 1]);
            assert(new_s[i + 1] == rem[i + 1] && rem[i + 1] == old_s[i + 2]);
            assert(old_s[i + 1].offset + old_s[i + 1].len == old_s[i + 2].offset);
        }
    }
    let last = new_s.len() - 1;
    assert(new_s[last].offset + new_s[last].len == cap) by {
        if left == last {
            assert(old_s[old_s.len() - 1] == old_s[left + 1]);
        } else {
            assert(new_s[last] == rem[last] && rem[last] == old_s[old_s.len() - 1]);
        }
    }
}

impl BinderAlloc {
    pub closed spec fn wf(&self) -> bool {
        spec_binder_spans_wf(self.spans@, self.capacity)
            && self.async_free <= self.capacity / 2usize
    }

    pub fn new(capacity: usize) -> (res: Self)
        requires
            capacity <= BINDER_MAX_MMAP_SIZE,
            (capacity & 7usize) == 0usize,
        ensures
            res.wf(),
            res.capacity == capacity,
    {
        let mut spans = Vec::new();
        if capacity > 0usize {
            spans.push(BinderSpan {
                offset: 0usize,
                len: capacity,
                free: true,
                is_oneway: false,
                clear_on_free: false,
            });
            proof {
                assert((0usize & 7usize) == 0usize) by (bit_vector);
                assert(spans@.len() == 1);
                assert(spans@[0].offset == 0usize);
                assert(spans@[0].offset + spans@[0].len == capacity);
            }
        }
        BinderAlloc {
            capacity,
            async_free: capacity / 2usize,
            spans,
        }
    }

    #[verifier::spinoff_prover]
    pub fn alloc(
        &mut self,
        data_size: usize,
        offsets_size: usize,
        extra_size: usize,
        is_oneway: bool,
        clear_on_free: bool,
    ) -> (res: Result<BinderBufLayout, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity == old(self).capacity,
            res.is_ok() ==> (
                res.unwrap().total_len > 0usize
                && res.unwrap().offset + res.unwrap().total_len <= final(self).capacity
                && res.unwrap().offsets_off <= res.unwrap().extra_off
                && res.unwrap().extra_off <= res.unwrap().total_len
                && (res.unwrap().offset & 7usize) == 0usize
                && (res.unwrap().total_len & 7usize) == 0usize
            ),
    {
        if self.capacity == 0usize {
            return Err(ENOMEM);
        }
        let d_aligned = match binder_align8(data_size) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let o_aligned = match binder_align8(offsets_size) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let e_aligned = match binder_align8(extra_size) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let offsets_off = d_aligned;
        let extra_off = match offsets_off.checked_add(o_aligned) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let raw_total = match extra_off.checked_add(e_aligned) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let total_len = if raw_total == 0usize { 8usize } else { raw_total };
        proof {
            assert((total_len & 7usize) == 0usize) by (bit_vector)
                requires
                    total_len == (if raw_total == 0usize { 8usize } else { raw_total }),
                    raw_total == (extra_off + e_aligned) as usize,
                    extra_off == (offsets_off + o_aligned) as usize,
                    offsets_off == d_aligned,
                    (d_aligned & 7usize) == 0usize,
                    (o_aligned & 7usize) == 0usize,
                    (e_aligned & 7usize) == 0usize;
        }
        if total_len > self.capacity {
            return Err(ENOSPC);
        }
        if is_oneway && total_len > self.async_free {
            return Err(ENOSPC);
        }
        if self.spans.len() >= BINDER_MAX_MMAP_SIZE {
            return Err(ENOSPC);
        }

        let mut i: usize = 0;
        let mut found: Option<usize> = None;
        while i < self.spans.len()
            invariant_except_break
                found.is_none(),
                0usize <= i <= self.spans@.len(),
                self.wf(),
            ensures
                self.wf(),
                found.is_some() ==> (
                    found.unwrap() < self.spans@.len()
                    && self.spans@[found.unwrap() as int].free
                    && self.spans@[found.unwrap() as int].len >= total_len
                ),
            decreases self.spans@.len() - i,
        {
            let sp = self.spans[i];
            if sp.free && sp.len >= total_len {
                found = Some(i);
                break;
            }
            i += 1;
        }
        let idx = match found {
            Some(k) => k,
            None => return Err(ENOSPC),
        };

        let sp = self.spans[idx];
        let sp_off = sp.offset;
        let sp_len = sp.len;
        let rem = sp_len - total_len;
        let next_off = sp_off + total_len;
        let ghost pre_spans = self.spans@;
        proof {
            lemma_spans_get_wf(pre_spans, self.capacity, idx as int);
            lemma_align8_sub_add(sp_len, total_len);
            lemma_align8_sub_add(sp_off, total_len);
        }
        self.spans[idx] = BinderSpan {
            offset: sp_off,
            len: total_len,
            free: false,
            is_oneway,
            clear_on_free,
        };
        if rem > 0usize {
            let tail = BinderSpan {
                offset: next_off,
                len: rem,
                free: true,
                is_oneway: false,
                clear_on_free: false,
            };
            self.spans.insert(idx + 1usize, tail);
            proof {
                lemma_spans_split_wf(pre_spans, self.spans@, self.capacity, idx as int, total_len);
            }
        } else {
            proof {
                lemma_spans_replace_same_geom(pre_spans, self.spans@, self.capacity, idx as int);
            }
        }
        if is_oneway {
            self.async_free = self.async_free - total_len;
        }
        Ok(BinderBufLayout {
            offset: sp_off,
            total_len,
            offsets_off,
            extra_off,
        })
    }

    #[verifier::spinoff_prover]
    pub fn free(&mut self, offset: usize) -> (res: Result<(usize, usize, bool), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).capacity == old(self).capacity,
            res.is_ok() ==> res.unwrap().0 == offset && offset + res.unwrap().1 <= final(self).capacity,
    {
        let mut i: usize = 0;
        let mut found: Option<usize> = None;
        while i < self.spans.len()
            invariant_except_break
                found.is_none(),
                0usize <= i <= self.spans@.len(),
                self.wf(),
            ensures
                self.wf(),
                found.is_some() ==> (
                    found.unwrap() < self.spans@.len()
                    && !self.spans@[found.unwrap() as int].free
                    && self.spans@[found.unwrap() as int].offset == offset
                ),
            decreases self.spans@.len() - i,
        {
            if !self.spans[i].free && self.spans[i].offset == offset {
                found = Some(i);
                break;
            }
            i += 1;
        }
        let mut idx = match found {
            Some(k) => k,
            None => return Err(EINVAL),
        };
        let ghost pre_spans = self.spans@;
        proof {
            lemma_spans_get_wf(pre_spans, self.capacity, idx as int);
        }
        let sp = self.spans[idx];
        let old_len = sp.len;
        let clear = sp.clear_on_free;
        if sp.is_oneway {
            let max_async = self.capacity / 2usize;
            if old_len <= max_async - self.async_free {
                self.async_free = self.async_free + old_len;
            } else {
                self.async_free = max_async;
            }
        }
        self.spans[idx] = BinderSpan {
            offset: sp.offset,
            len: old_len,
            free: true,
            is_oneway: false,
            clear_on_free: false,
        };
        proof {
            lemma_spans_replace_same_geom(pre_spans, self.spans@, self.capacity, idx as int);
        }
        if idx + 1usize < self.spans.len() && self.spans[idx + 1usize].free {
            let ghost s_before = self.spans@;
            proof {
                lemma_spans_get_wf(s_before, self.capacity, idx as int);
                lemma_spans_get_wf(s_before, self.capacity, (idx + 1) as int);
            }
            let next = self.spans.remove(idx + 1usize);
            let cur = self.spans[idx];
            let cur_len = cur.len;
            let next_len = next.len;
            self.spans[idx] = BinderSpan {
                offset: cur.offset,
                len: cur_len + next_len,
                free: true,
                is_oneway: false,
                clear_on_free: false,
            };
            proof {
                lemma_spans_merge_pair_wf(s_before, self.spans@, self.capacity, idx as int);
            }
        }
        if idx > 0usize && self.spans[idx - 1usize].free {
            let ghost s_before = self.spans@;
            let left = idx - 1usize;
            proof {
                lemma_spans_get_wf(s_before, self.capacity, left as int);
                lemma_spans_get_wf(s_before, self.capacity, idx as int);
            }
            let cur = self.spans.remove(idx);
            idx = left;
            let prev = self.spans[idx];
            let prev_len = prev.len;
            let cur_len = cur.len;
            self.spans[idx] = BinderSpan {
                offset: prev.offset,
                len: prev_len + cur_len,
                free: true,
                is_oneway: false,
                clear_on_free: false,
            };
            proof {
                lemma_spans_merge_pair_wf(s_before, self.spans@, self.capacity, left as int);
            }
        }
        Ok((offset, old_len, clear))
    }
}

/// Validate a sorted, 4-byte aligned array of Binder object offsets within `data_size`.
pub fn validate_binder_offsets(data_size: usize, offsets: &[u64]) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> (
            forall|i: int| 0 <= i < offsets@.len() ==> (
                (#[trigger] offsets@[i] & 3u64) == 0u64
                && (offsets@[i] as usize) + 24usize <= data_size
            )
        ),
{
    let mut prev_end: usize = 0usize;
    let mut i: usize = 0usize;
    while i < offsets.len()
        invariant
            0usize <= i <= offsets@.len(),
            forall|j: int| 0 <= j < i ==> (
                (#[trigger] offsets@[j] & 3u64) == 0u64
                && (offsets@[j] as usize) + 24usize <= data_size
            ),
        decreases offsets@.len() - i,
    {
        let o64 = offsets[i];
        if (o64 & 3u64) != 0u64 || o64 > (usize::MAX - 24usize) as u64 {
            return Err(EINVAL);
        }
        let o = o64 as usize;
        if o < prev_end {
            return Err(EINVAL);
        }
        let end = o + 24usize;
        if end > data_size {
            return Err(EINVAL);
        }
        prev_end = end;
        i += 1usize;
    }
    Ok(())
}

/// Validate a `binderfs` device node name (`struct binderfs_device.name`).
pub fn validate_binderfs_name(raw: &[u8]) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() ==> (1usize <= res.unwrap() && res.unwrap() <= BINDER_MAX_NAME_LEN && res.unwrap() <= raw@.len()),
{
    let mut len: usize = 0usize;
    let max_scan = if raw.len() < BINDER_MAX_NAME_LEN + 1usize { raw.len() } else { BINDER_MAX_NAME_LEN + 1usize };
    while len < max_scan && raw[len] != 0u8
        invariant
            0usize <= len <= max_scan,
            max_scan <= raw@.len(),
            max_scan <= BINDER_MAX_NAME_LEN + 1usize,
            forall|k: int| 0 <= k < len ==> raw@[k] != 0u8,
        decreases max_scan - len,
    {
        if raw[len] == b'/' || raw[len] < 0x20u8 || raw[len] >= 0x7fu8 {
            return Err(EINVAL);
        }
        len += 1usize;
    }
    if len == 0usize || len > BINDER_MAX_NAME_LEN {
        return Err(EINVAL);
    }
    if len == 1usize && raw[0] == b'.' {
        return Err(EINVAL);
    }
    if len == 2usize && raw[0] == b'.' && raw[1] == b'.' {
        return Err(EINVAL);
    }
    if vfs::vops::bytes_eq(&raw[..len], b"binder-control") {
        return Err(EEXIST);
    }
    Ok(len)
}

} // verus!
