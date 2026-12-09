// SPDX-License-Identifier: Apache-2.0
//! Verified futex opcode/bitset/timeout validators and wake/requeue waiter-queue models.
extern crate alloc;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const FUTEX_HASH_BITS: u32 = 10;
pub const FUTEX_HASH_BUCKETS: usize = 1024;
pub const FUTEX_WAIT_BITSET_ALL: u32 = u32::MAX;
pub const FUTEX_32: u32 = 2;
pub const FUTEX_PRIVATE_FLAG: u32 = 128;
pub const FUTEX_WAITV_MAX: u32 = 128;
pub const FUTEX_WAITV_STRIDE: u64 = 24;

pub const FUTEX_OP_SET: u32 = 0;
pub const FUTEX_OP_ADD: u32 = 1;
pub const FUTEX_OP_OR: u32 = 2;
pub const FUTEX_OP_ANDN: u32 = 3;
pub const FUTEX_OP_XOR: u32 = 4;
pub const FUTEX_OP_OPARG_SHIFT: u32 = 8;

pub const FUTEX_OP_CMP_EQ: u32 = 0;
pub const FUTEX_OP_CMP_NE: u32 = 1;
pub const FUTEX_OP_CMP_LT: u32 = 2;
pub const FUTEX_OP_CMP_LE: u32 = 3;
pub const FUTEX_OP_CMP_GT: u32 = 4;
pub const FUTEX_OP_CMP_GE: u32 = 5;

pub open spec fn spec_uaddr_aligned(uaddr: u64) -> bool {
    (uaddr & 3u64) == 0u64
}

pub open spec fn spec_valid_bitset(bitset: u32) -> bool {
    bitset != 0u32
}

pub open spec fn spec_valid_wake_nr(n: u32) -> bool {
    (n as i32) >= 0i32
}

pub open spec fn spec_bitset_matches(waiter_bitset: u32, wake_mask: u32) -> bool {
    (waiter_bitset & wake_mask) != 0u32
}

pub const fn is_uaddr_aligned(uaddr: u64) -> (ok: bool)
    ensures
        ok == spec_uaddr_aligned(uaddr),
        ok <==> (uaddr % 4u64 == 0u64),
{
    proof {
        assert(((uaddr & 3u64) == 0u64) <==> (uaddr % 4u64 == 0u64)) by (bit_vector);
    }
    (uaddr & 3) == 0
}

pub open spec fn spec_hash_bucket(space: usize, ino: u64, offset: u64) -> usize {
    let mixed = ((space as u64) ^ ino ^ (offset >> 2u64)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (((mixed >> 54u64) as usize) & 1023usize)
}

pub const fn hash_bucket(space: usize, ino: u64, offset: u64) -> (bucket: usize)
    ensures
        bucket == spec_hash_bucket(space, ino, offset),
        bucket < FUTEX_HASH_BUCKETS,
{
    let mixed = ((space as u64) ^ ino ^ (offset >> 2)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    let idx = ((mixed >> (64 - FUTEX_HASH_BITS)) as usize) & (FUTEX_HASH_BUCKETS - 1);
    proof {
        assert((idx & 1023usize) < 1024usize) by (bit_vector);
        assert(idx < 1024usize) by (bit_vector)
            requires idx == ((((mixed >> 54u64) as usize)) & 1023usize);
    }
    idx
}

pub const fn valid_wake_nr(n: u32) -> (ok: bool)
    ensures
        ok == spec_valid_wake_nr(n),
        ok <==> n <= (i32::MAX as u32),
{
    proof {
        assert(((n as i32) >= 0i32) <==> (n <= 0x7fff_ffffu32)) by (bit_vector);
    }
    (n as i32) >= 0
}

pub const fn bitset_matches(waiter_bitset: u32, wake_mask: u32) -> (ok: bool)
    ensures
        ok == spec_bitset_matches(waiter_bitset, wake_mask),
        (waiter_bitset == 0u32 || wake_mask == 0u32) ==> !ok,
        (waiter_bitset == FUTEX_WAIT_BITSET_ALL && wake_mask != 0u32) ==> ok,
        (wake_mask == FUTEX_WAIT_BITSET_ALL && waiter_bitset != 0u32) ==> ok,
{
    let ok = (waiter_bitset & wake_mask) != 0;
    proof {
        assert(((waiter_bitset == 0u32 || wake_mask == 0u32) ==> ((waiter_bitset & wake_mask) == 0u32))
            && ((waiter_bitset == 0xffff_ffffu32 && wake_mask != 0u32) ==> ((waiter_bitset & wake_mask) != 0u32))
            && ((wake_mask == 0xffff_ffffu32 && waiter_bitset != 0u32) ==> ((waiter_bitset & wake_mask) != 0u32)))
            by (bit_vector);
    }
    ok
}

pub const fn validate_wait_args(uaddr: u64, bitset: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (spec_valid_bitset(bitset) && spec_uaddr_aligned(uaddr)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if bitset == 0 || !is_uaddr_aligned(uaddr) {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn validate_wake_args(uaddr: u64, n: u32, bitset: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (spec_valid_bitset(bitset) && spec_valid_wake_nr(n) && spec_uaddr_aligned(uaddr)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if bitset == 0 || !valid_wake_nr(n) || !is_uaddr_aligned(uaddr) {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn validate_requeue_args(
    uaddr: u64,
    uaddr2: u64,
    nr_wake: u32,
    nr_requeue: u32,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_wake_nr(nr_wake)
            && spec_valid_wake_nr(nr_requeue)
            && spec_uaddr_aligned(uaddr)
            && spec_uaddr_aligned(uaddr2)
        ),
        res.is_ok() ==> ((nr_wake as int) + (nr_requeue as int) <= (u32::MAX as int) - 1),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if !valid_wake_nr(nr_wake) || !valid_wake_nr(nr_requeue) || !is_uaddr_aligned(uaddr) || !is_uaddr_aligned(uaddr2) {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WakeOpSpec {
    pub op: u32,
    pub cmp: u32,
    pub oparg: u32,
    pub cmparg: i32,
}

/// Sign-extend the low 12 bits of `v` into a signed 32-bit integer `[-2048, 2047]`.
pub const fn sign_extend12(v: u32) -> (res: i32)
    ensures
        -2048i32 <= res && res <= 2047i32,
{
    let low = v & 0xfff;
    proof {
        assert((low & 0x800u32) != 0u32 ==> ((low | 0xffff_f000u32) as i32) >= -2048i32 && ((low | 0xffff_f000u32) as i32) < 0i32) by (bit_vector)
            requires low == (v & 0xfffu32);
        assert((low & 0x800u32) == 0u32 ==> (low as i32) >= 0i32 && (low as i32) <= 2047i32) by (bit_vector)
            requires low == (v & 0xfffu32);
    }
    if (low & 0x800) != 0 {
        (low | 0xffff_f000u32) as i32
    } else {
        low as i32
    }
}

/// Decode a `FUTEX_WAKE_OP` `val3` encoding (`include/uapi/linux/futex.h`).
pub const fn decode_wake_op(encoded_op: u32) -> (res: Result<WakeOpSpec, i32>)
    ensures
        res.is_ok() <==> (
            ((encoded_op & 0x7000_0000u32) >> 28u32) <= FUTEX_OP_XOR
            && ((encoded_op & 0x0f00_0000u32) >> 24u32) <= FUTEX_OP_CMP_GE
        ),
        res.is_ok() ==> ({
            let s = res.unwrap();
            s.op <= FUTEX_OP_XOR
                && s.cmp <= FUTEX_OP_CMP_GE
                && -2048i32 <= s.cmparg && s.cmparg <= 2047i32
        }),
        res.is_err() ==> res.unwrap_err() == ENOSYS,
{
    let op = (encoded_op & 0x7000_0000) >> 28;
    let cmp = (encoded_op & 0x0f00_0000) >> 24;
    if op > FUTEX_OP_XOR || cmp > FUTEX_OP_CMP_GE {
        return Err(ENOSYS);
    }
    let raw_oparg = sign_extend12((encoded_op >> 12) & 0xfff);
    let oparg = if (encoded_op & (FUTEX_OP_OPARG_SHIFT << 28)) != 0 {
        let sh = (raw_oparg as u32) & 31;
        proof {
            assert((sh as u32) <= 31u32) by (bit_vector)
                requires sh == ((raw_oparg as u32) & 31u32);
        }
        1u32 << sh
    } else {
        raw_oparg as u32
    };
    let cmparg = sign_extend12(encoded_op & 0xfff);
    Ok(WakeOpSpec { op, cmp, oparg, cmparg })
}

/// Pure specification of `FUTEX_WAKE_OP`'s atomic RMW operation on `*uaddr2`.
pub const fn apply_wake_op(op: u32, oldval: u32, oparg: u32) -> (newval: u32)
    requires
        op <= FUTEX_OP_XOR,
{
    match op {
        FUTEX_OP_SET => oparg,
        FUTEX_OP_ADD => oldval.wrapping_add(oparg),
        FUTEX_OP_OR => oldval | oparg,
        FUTEX_OP_ANDN => oldval & !oparg,
        _ => oldval ^ oparg,
    }
}

/// Pure specification of `FUTEX_WAKE_OP`'s signed comparison on `oldval`.
pub const fn eval_wake_op_cmp(cmp: u32, oldval: u32, cmparg: i32) -> (matched: bool)
    requires
        cmp <= FUTEX_OP_CMP_GE,
{
    let ov = oldval as i32;
    match cmp {
        FUTEX_OP_CMP_EQ => ov == cmparg,
        FUTEX_OP_CMP_NE => ov != cmparg,
        FUTEX_OP_CMP_LT => ov < cmparg,
        FUTEX_OP_CMP_LE => ov <= cmparg,
        FUTEX_OP_CMP_GT => ov > cmparg,
        _ => ov >= cmparg,
    }
}

/// Validate `FUTEX_WAKE_OP` arguments (`uaddr`, `uaddr2` aligned; `nr_wake`, `nr_wake2` non-negative signed).
pub const fn validate_wake_op_args(
    uaddr: u64,
    uaddr2: u64,
    nr_wake: u32,
    nr_wake2: u32,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_wake_nr(nr_wake)
            && spec_valid_wake_nr(nr_wake2)
            && spec_uaddr_aligned(uaddr)
            && spec_uaddr_aligned(uaddr2)
        ),
        res.is_ok() ==> ((nr_wake as int) + (nr_wake2 as int) <= (u32::MAX as int) - 1),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    validate_requeue_args(uaddr, uaddr2, nr_wake, nr_wake2)
}

#[allow(unused_variables)]
pub const fn requeue_total_count(woken: u32, requeued: u32, nr_wake: u32, nr_requeue: u32) -> (total: u32)
    requires
        spec_valid_wake_nr(nr_wake),
        spec_valid_wake_nr(nr_requeue),
        woken <= nr_wake,
        requeued <= nr_requeue,
    ensures
        (total as int) == (woken as int) + (requeued as int),
        total <= nr_wake + nr_requeue,
        (nr_wake as int) + (nr_requeue as int) <= (u32::MAX as int) - 1,
{
    proof {
        assert(((nr_wake as i32) >= 0i32) ==> (nr_wake <= 0x7fff_ffffu32)) by (bit_vector);
        assert(((nr_requeue as i32) >= 0i32) ==> (nr_requeue <= 0x7fff_ffffu32)) by (bit_vector);
    }
    woken + requeued
}

pub const fn waitv_entry_addr(waiters_ptr: u64, idx: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (waiters_ptr as int) + (idx as int) * (FUTEX_WAITV_STRIDE as int) <= (u64::MAX as int),
        res.is_some() ==> (res.unwrap() as int) == (waiters_ptr as int) + (idx as int) * (FUTEX_WAITV_STRIDE as int),
{
    let off = (idx as u64).checked_mul(FUTEX_WAITV_STRIDE);
    match off {
        Some(o) => waiters_ptr.checked_add(o),
        None => None,
    }
}

pub const fn validate_waitv_entry(flags: u32, reserved: u32, val: u64) -> (res: Result<bool, i32>)
    ensures
        res.is_ok() <==> (
            reserved == 0u32
            && (flags & FUTEX_32) != 0u32
            && (flags & !(FUTEX_32 | FUTEX_PRIVATE_FLAG)) == 0u32
            && val <= (u32::MAX as u64)
        ),
        res.is_ok() ==> (res.unwrap() == ((flags & FUTEX_PRIVATE_FLAG) != 0u32)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if reserved != 0 || (flags & FUTEX_32) == 0 || (flags & !(FUTEX_32 | FUTEX_PRIVATE_FLAG)) != 0 {
        return Err(EINVAL);
    }
    if val > u32::MAX as u64 {
        return Err(EINVAL);
    }
    Ok((flags & FUTEX_PRIVATE_FLAG) != 0)
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WaiterKey {
    pub space: usize,
    pub ino: u64,
    pub offset: u64,
}

#[allow(dead_code)]
impl WaiterKey {
    pub open spec fn spec_eq(self, other: Self) -> bool {
        self.space == other.space && self.ino == other.ino && self.offset == other.offset
    }

    pub open spec fn spec_bucket(self) -> usize {
        spec_hash_bucket(self.space, self.ino, self.offset)
    }

    pub const fn bucket(self) -> (b: usize)
        ensures
            b == self.spec_bucket(),
            b < FUTEX_HASH_BUCKETS,
    {
        hash_bucket(self.space, self.ino, self.offset)
    }
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WaiterModel {
    pub id: u64,
    pub key: WaiterKey,
    pub bitset: u32,
}

#[allow(dead_code)]
pub fn wake_queue_model(
    q: &mut Vec<WaiterModel>,
    key: WaiterKey,
    n: u32,
    mask: u32,
) -> (woken: Vec<WaiterModel>)
    requires
        spec_valid_wake_nr(n),
        spec_valid_bitset(mask),
    ensures
        woken@.len() + final(q)@.len() == old(q)@.len(),
        woken@.len() <= n,
        forall|i: int| 0 <= i < woken@.len() ==> (
            (#[trigger] woken@[i]).key == key
            && spec_bitset_matches(woken@[i].bitset, mask)
        ),
{
    let mut out: Vec<WaiterModel> = Vec::new();
    let mut kept: Vec<WaiterModel> = Vec::new();
    let len = q.len();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            len == old(q)@.len(),
            q@ == old(q)@,
            out@.len() + kept@.len() == i,
            out@.len() <= n,
            forall|j: int| 0 <= j < out@.len() ==> (
                (#[trigger] out@[j]).key == key
                && spec_bitset_matches(out@[j].bitset, mask)
            ),
        decreases len - i,
    {
        let w = q[i];
        if w.key.space == key.space
            && w.key.ino == key.ino
            && w.key.offset == key.offset
            && bitset_matches(w.bitset, mask)
            && (out.len() as u32) < n
        {
            out.push(w);
        } else {
            kept.push(w);
        }
        i += 1;
    }
    *q = kept;
    out
}

#[allow(dead_code)]
pub fn requeue_queue_model(
    q: &mut Vec<WaiterModel>,
    k1: WaiterKey,
    k2: WaiterKey,
    nr_wake: u32,
    nr_requeue: u32,
) -> (res: (Vec<WaiterModel>, u32, u32))
    requires
        spec_valid_wake_nr(nr_wake),
        spec_valid_wake_nr(nr_requeue),
    ensures
        ({
            let (woken, requeued, total) = res;
            woken@.len() + final(q)@.len() == old(q)@.len()
                && woken@.len() <= nr_wake
                && requeued <= nr_requeue
                && (total as int) == (woken@.len() as int) + (requeued as int)
                && (total as int) <= (nr_wake as int) + (nr_requeue as int)
                && k2.spec_bucket() < FUTEX_HASH_BUCKETS
        }),
{
    let mut woken: Vec<WaiterModel> = Vec::new();
    let mut rem: Vec<WaiterModel> = Vec::new();
    let len = q.len();
    let mut i: usize = 0;
    while i < len
        invariant
            i <= len,
            len == old(q)@.len(),
            q@ == old(q)@,
            woken@.len() + rem@.len() == i,
            woken@.len() <= nr_wake,
        decreases len - i,
    {
        let w = q[i];
        if w.key.space == k1.space
            && w.key.ino == k1.ino
            && w.key.offset == k1.offset
            && (woken.len() as u32) < nr_wake
        {
            woken.push(w);
        } else {
            rem.push(w);
        }
        i += 1;
    }

    let mut final_q: Vec<WaiterModel> = Vec::new();
    let mut moved: Vec<WaiterModel> = Vec::new();
    let mut requeued: u32 = 0;
    let rlen = rem.len();
    let mut j: usize = 0;
    while j < rlen
        invariant
            j <= rlen,
            rlen == rem@.len(),
            woken@.len() + rlen == old(q)@.len(),
            final_q@.len() + moved@.len() == j,
            requeued == moved@.len(),
            requeued <= nr_requeue,
            woken@.len() <= nr_wake,
        decreases rlen - j,
    {
        let mut w = rem[j];
        if w.key.space == k1.space
            && w.key.ino == k1.ino
            && w.key.offset == k1.offset
            && requeued < nr_requeue
        {
            w.key = k2;
            moved.push(w);
            requeued += 1;
        } else {
            final_q.push(w);
        }
        j += 1;
    }

    let mlen = moved.len();
    let mut k: usize = 0;
    while k < mlen
        invariant
            k <= mlen,
            mlen == moved@.len(),
            final_q@.len() + (mlen - k) == rlen,
        decreases mlen - k,
    {
        final_q.push(moved[k]);
        k += 1;
    }
    *q = final_q;
    let _b2 = k2.bucket();
    let woken_cnt = woken.len() as u32;
    let total = requeue_total_count(woken_cnt, requeued, nr_wake, nr_requeue);
    (woken, requeued, total)
}

} // verus!
