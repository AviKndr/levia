// SPDX-License-Identifier: Apache-2.0
//! Verified userfaultfd API negotiation, non-overlapping registered range set, and event codec.
extern crate alloc;
use alloc::collections::VecDeque;
use alloc::vec::Vec;
use image_mm_sched::usermm::{PAGE, TASK_SIZE};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const UFFD_API: u64 = 0xAA;
pub const UFFD_USER_MODE_ONLY: u32 = 1;
pub const O_NONBLOCK: u32 = 0o4000;
pub const O_CLOEXEC: u32 = 0o2000000;

pub const UFFDIO_API: u32 = 0xc018_aa3f;
pub const UFFDIO_REGISTER: u32 = 0xc020_aa00;
pub const UFFDIO_UNREGISTER: u32 = 0x8010_aa01;
pub const UFFDIO_WAKE: u32 = 0x8010_aa02;
pub const UFFDIO_COPY: u32 = 0xc028_aa03;
pub const UFFDIO_ZEROPAGE: u32 = 0xc020_aa04;
pub const UFFDIO_MOVE: u32 = 0xc028_aa05;
pub const UFFDIO_WRITEPROTECT: u32 = 0xc018_aa06;
pub const UFFDIO_CONTINUE: u32 = 0xc020_aa07;
pub const UFFDIO_POISON: u32 = 0xc020_aa08;
pub const UFFDIO_RWPROTECT: u32 = 0xc018_aa09;
pub const UFFDIO_SET_MODE: u32 = 0x4010_aa0a;

pub const UFFDIO_REGISTER_MODE_MISSING: u64 = 1 << 0;
pub const UFFDIO_REGISTER_MODE_WP: u64 = 1 << 1;
pub const UFFDIO_REGISTER_MODE_MINOR: u64 = 1 << 2;
pub const UFFDIO_REGISTER_MODE_RWP: u64 = 1 << 3;
pub const UFFDIO_REGISTER_MODE_ALL: u64 =
    UFFDIO_REGISTER_MODE_MISSING
        | UFFDIO_REGISTER_MODE_WP
        | UFFDIO_REGISTER_MODE_MINOR
        | UFFDIO_REGISTER_MODE_RWP;

pub const UFFD_FEATURE_PAGEFAULT_FLAG_WP: u64 = 1 << 0;
pub const UFFD_FEATURE_MISSING_SHMEM: u64 = 1 << 5;
pub const UFFD_FEATURE_SIGBUS: u64 = 1 << 7;
pub const UFFD_FEATURE_THREAD_ID: u64 = 1 << 8;
pub const UFFD_FEATURE_MINOR_SHMEM: u64 = 1 << 10;
pub const UFFD_FEATURE_EXACT_ADDRESS: u64 = 1 << 11;
pub const UFFD_FEATURE_POISON: u64 = 1 << 14;
pub const UFFD_FEATURE_MOVE: u64 = 1 << 16;
pub const UFFD_FEATURE_RWP: u64 = 1 << 17;
pub const UFFD_FEATURE_RWP_ASYNC: u64 = 1 << 18;
pub const SUPPORTED_FEATURES: u64 =
    UFFD_FEATURE_PAGEFAULT_FLAG_WP
        | UFFD_FEATURE_MISSING_SHMEM
        | UFFD_FEATURE_SIGBUS
        | UFFD_FEATURE_THREAD_ID
        | UFFD_FEATURE_MINOR_SHMEM
        | UFFD_FEATURE_EXACT_ADDRESS
        | UFFD_FEATURE_POISON
        | UFFD_FEATURE_MOVE
        | UFFD_FEATURE_RWP
        | UFFD_FEATURE_RWP_ASYNC;

pub const UFFD_EVENT_PAGEFAULT: u8 = 0x12;
pub const UFFD_PAGEFAULT_FLAG_WRITE: u64 = 1 << 0;
pub const UFFD_PAGEFAULT_FLAG_WP: u64 = 1 << 1;
pub const UFFD_PAGEFAULT_FLAG_MINOR: u64 = 1 << 2;
pub const UFFD_PAGEFAULT_FLAG_RWP: u64 = 1 << 3;

pub const UFFD_COPY_MODE_DONTWAKE: u64 = 1;
pub const UFFD_MOVE_MODE_DONTWAKE: u64 = 1;
pub const UFFD_MOVE_MODE_ALLOW_SRC_HOLES: u64 = 2;
pub const UFFD_WP_MODE_WRITEPROTECT: u64 = 1;
pub const UFFD_WP_MODE_DONTWAKE: u64 = 2;
pub const UFFD_RWP_MODE_RWP: u64 = 1;
pub const UFFD_RWP_MODE_DONTWAKE: u64 = 2;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct UffdRange {
    pub start: u64,
    pub end: u64,
    pub mode: u64,
}

pub open spec fn spec_page_aligned(addr: u64) -> bool {
    (addr % PAGE) == 0u64
}

pub open spec fn spec_valid_uffd_range(start: u64, len: u64) -> bool {
    len > 0u64
        && spec_page_aligned(start)
        && spec_page_aligned(len)
        && (start as int) + (len as int) <= (TASK_SIZE as int)
}

pub open spec fn spec_valid_uffd_mode(mode: u64) -> bool {
    mode != 0u64
        && (mode & !UFFDIO_REGISTER_MODE_ALL) == 0u64
        && (mode & (UFFDIO_REGISTER_MODE_WP | UFFDIO_REGISTER_MODE_RWP))
            != (UFFDIO_REGISTER_MODE_WP | UFFDIO_REGISTER_MODE_RWP)
}

pub open spec fn spec_range_wf(r: UffdRange) -> bool {
    r.start < r.end
        && r.end <= TASK_SIZE
        && spec_page_aligned(r.start)
        && spec_page_aligned(r.end)
        && spec_valid_uffd_mode(r.mode)
}

pub open spec fn spec_ranges_overlap(s1: u64, e1: u64, s2: u64, e2: u64) -> bool {
    !(e1 <= s2 || s1 >= e2)
}

pub open spec fn spec_le64(b: Seq<u8>, o: int) -> u64 {
    (b[o] as u64)
        | ((b[o + 1] as u64) << 8u64)
        | ((b[o + 2] as u64) << 16u64)
        | ((b[o + 3] as u64) << 24u64)
        | ((b[o + 4] as u64) << 32u64)
        | ((b[o + 5] as u64) << 40u64)
        | ((b[o + 6] as u64) << 48u64)
        | ((b[o + 7] as u64) << 56u64)
}

pub const fn is_page_aligned(addr: u64) -> (ok: bool)
    ensures
        ok == spec_page_aligned(addr),
{
    let ok = (addr & (PAGE - 1)) == 0;
    proof {
        assert(((addr & 4095u64) == 0u64) <==> ((addr % 4096u64) == 0u64)) by (bit_vector);
    }
    ok
}

pub const fn validate_uffd_range(start: u64, len: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> spec_valid_uffd_range(start, len),
        res.is_ok() ==> ({
            let end = res.unwrap();
            (end as int) == (start as int) + (len as int)
                && start < end
                && end <= TASK_SIZE
                && spec_page_aligned(start)
                && spec_page_aligned(len)
                && spec_page_aligned(end)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if len == 0 || !is_page_aligned(start) || !is_page_aligned(len) {
        return Err(EINVAL);
    }
    if start > TASK_SIZE || len > TASK_SIZE - start {
        return Err(EINVAL);
    }
    let end = start + len;
    proof {
        assert(((start + len) as u64) % 4096u64 == 0u64) by (bit_vector)
            requires
                (start % 4096u64) == 0u64,
                (len % 4096u64) == 0u64,
                (start as int) + (len as int) <= (0x0001_0000_0000_0000u64 as int);
    }
    Ok(end)
}

pub const fn validate_uffd_api(api: u64, feat: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (api == UFFD_API && (feat & !SUPPORTED_FEATURES) == 0u64),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if api != UFFD_API || (feat & !SUPPORTED_FEATURES) != 0 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn validate_uffd_register(start: u64, len: u64, mode: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_uffd_range(start, len)
            && spec_valid_uffd_mode(mode)
        ),
        res.is_ok() ==> ({
            let end = res.unwrap();
            (end as int) == (start as int) + (len as int)
                && start < end
                && end <= TASK_SIZE
                && spec_page_aligned(start)
                && spec_page_aligned(end)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let wp_rwp = UFFDIO_REGISTER_MODE_WP | UFFDIO_REGISTER_MODE_RWP;
    if mode == 0 || (mode & !UFFDIO_REGISTER_MODE_ALL) != 0 || (mode & wp_rwp) == wp_rwp {
        return Err(EINVAL);
    }
    validate_uffd_range(start, len)
}

pub const fn validate_uffd_unregister(start: u64, len: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> spec_valid_uffd_range(start, len),
        res.is_ok() ==> ({
            let end = res.unwrap();
            (end as int) == (start as int) + (len as int)
                && start < end
                && end <= TASK_SIZE
                && spec_page_aligned(start)
                && spec_page_aligned(end)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    validate_uffd_range(start, len)
}

pub const fn validate_uffd_wake(start: u64, len: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> spec_valid_uffd_range(start, len),
        res.is_ok() ==> (res.unwrap() as int) == (start as int) + (len as int) && res.unwrap() <= TASK_SIZE,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    validate_uffd_range(start, len)
}

pub const fn validate_uffd_copy(dst: u64, src: u64, len: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (spec_valid_uffd_range(dst, len) && src <= u64::MAX - len),
        res.is_ok() ==> (
            (res.unwrap() as int) == (dst as int) + (len as int)
            && res.unwrap() <= TASK_SIZE
            && (src as int) + (len as int) <= (u64::MAX as int)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let end = match validate_uffd_range(dst, len) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    if len > u64::MAX - src {
        return Err(EINVAL);
    }
    Ok(end)
}

pub const fn validate_uffd_zeropage(start: u64, len: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> spec_valid_uffd_range(start, len),
        res.is_ok() ==> (res.unwrap() as int) == (start as int) + (len as int) && res.unwrap() <= TASK_SIZE,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    validate_uffd_range(start, len)
}

pub const fn validate_uffd_move(dst: u64, src: u64, len: u64, mode: u64) -> (res: Result<(u64, u64), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_uffd_range(dst, len)
            && spec_valid_uffd_range(src, len)
            && (mode & !3u64) == 0u64
        ),
        res.is_ok() ==> (
            (res.unwrap().0 as int) == (dst as int) + (len as int)
            && res.unwrap().0 <= TASK_SIZE
            && (res.unwrap().1 as int) == (src as int) + (len as int)
            && res.unwrap().1 <= TASK_SIZE
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (mode & !3) != 0 {
        return Err(EINVAL);
    }
    let dst_end = match validate_uffd_range(dst, len) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    let src_end = match validate_uffd_range(src, len) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    Ok((dst_end, src_end))
}

pub const fn validate_uffd_wp(start: u64, len: u64, mode: u64) -> (res: Result<(u64, bool, bool), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_uffd_range(start, len)
            && (mode & !3u64) == 0u64
            && (mode & 3u64) != 3u64
        ),
        res.is_ok() ==> (
            (res.unwrap().0 as int) == (start as int) + (len as int)
            && res.unwrap().0 <= TASK_SIZE
            && res.unwrap().1 == ((mode & UFFD_WP_MODE_WRITEPROTECT) != 0u64)
            && res.unwrap().2 == ((mode & UFFD_WP_MODE_DONTWAKE) != 0u64)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (mode & !3) != 0 || (mode & 3) == 3 {
        return Err(EINVAL);
    }
    let end = match validate_uffd_range(start, len) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    Ok((end, (mode & UFFD_WP_MODE_WRITEPROTECT) != 0, (mode & UFFD_WP_MODE_DONTWAKE) != 0))
}

pub const fn validate_uffd_continue(start: u64, len: u64, mode: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (spec_valid_uffd_range(start, len) && (mode & !1u64) == 0u64),
        res.is_ok() ==> (res.unwrap() as int) == (start as int) + (len as int) && res.unwrap() <= TASK_SIZE,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (mode & !1) != 0 {
        return Err(EINVAL);
    }
    validate_uffd_range(start, len)
}

pub const fn validate_uffd_poison(start: u64, len: u64, mode: u64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (spec_valid_uffd_range(start, len) && (mode & !1u64) == 0u64),
        res.is_ok() ==> (res.unwrap() as int) == (start as int) + (len as int) && res.unwrap() <= TASK_SIZE,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (mode & !1) != 0 {
        return Err(EINVAL);
    }
    validate_uffd_range(start, len)
}

/// Linux 7.3 `UFFDIO_RWPROTECT` validation (disallows unknown bits or RWP|DONTWAKE).
pub const fn validate_uffd_rwp(start: u64, len: u64, mode: u64) -> (res: Result<(u64, bool, bool), i32>)
    ensures
        res.is_ok() <==> (
            spec_valid_uffd_range(start, len)
            && (mode & !3u64) == 0u64
            && (mode & 3u64) != 3u64
        ),
        res.is_ok() ==> (
            (res.unwrap().0 as int) == (start as int) + (len as int)
            && res.unwrap().0 <= TASK_SIZE
            && res.unwrap().1 == ((mode & UFFD_RWP_MODE_RWP) != 0u64)
            && res.unwrap().2 == ((mode & UFFD_RWP_MODE_DONTWAKE) != 0u64)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (mode & !3) != 0 || (mode & 3) == 3 {
        return Err(EINVAL);
    }
    let end = match validate_uffd_range(start, len) {
        Ok(e) => e,
        Err(e) => return Err(e),
    };
    Ok((end, (mode & UFFD_RWP_MODE_RWP) != 0, (mode & UFFD_RWP_MODE_DONTWAKE) != 0))
}

/// Linux 7.3 `UFFDIO_SET_MODE` validation and feature bit update.
pub const fn validate_uffd_set_mode(
    cur_features: u64,
    enable: u64,
    disable: u64,
) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (
            (enable & disable) == 0u64
            && ((enable | disable) & !UFFD_FEATURE_RWP_ASYNC) == 0u64
        ),
        res.is_ok() ==> res.unwrap() == ((cur_features | enable) & !disable),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (enable & disable) != 0 || ((enable | disable) & !UFFD_FEATURE_RWP_ASYNC) != 0 {
        return Err(EINVAL);
    }
    Ok((cur_features | enable) & !disable)
}

pub const fn validate_userfaultfd_flags(
    flags: u32,
    unprivileged_allowed: bool,
    has_cap_sys_ptrace: bool,
) -> (res: Result<(), i32>)
    ensures
        (flags & !(O_CLOEXEC | O_NONBLOCK | UFFD_USER_MODE_ONLY)) != 0u32 ==> res == Err::<(), i32>(EINVAL),
        ((flags & !(O_CLOEXEC | O_NONBLOCK | UFFD_USER_MODE_ONLY)) == 0u32
            && !unprivileged_allowed
            && !has_cap_sys_ptrace
            && (flags & UFFD_USER_MODE_ONLY) == 0u32) ==> res == Err::<(), i32>(EPERM),
        res.is_ok() <==> (
            (flags & !(O_CLOEXEC | O_NONBLOCK | UFFD_USER_MODE_ONLY)) == 0u32
            && (unprivileged_allowed || has_cap_sys_ptrace || (flags & UFFD_USER_MODE_ONLY) != 0u32)
        ),
{
    if (flags & !(O_CLOEXEC | O_NONBLOCK | UFFD_USER_MODE_ONLY)) != 0 {
        return Err(EINVAL);
    }
    if !unprivileged_allowed && !has_cap_sys_ptrace && (flags & UFFD_USER_MODE_ONLY) == 0 {
        return Err(EPERM);
    }
    Ok(())
}

pub proof fn lemma_le64_roundtrip(x: u64)
    ensures
        ({
            let b0 = (x & 0xffu64) as u8;
            let b1 = ((x >> 8u64) & 0xffu64) as u8;
            let b2 = ((x >> 16u64) & 0xffu64) as u8;
            let b3 = ((x >> 24u64) & 0xffu64) as u8;
            let b4 = ((x >> 32u64) & 0xffu64) as u8;
            let b5 = ((x >> 40u64) & 0xffu64) as u8;
            let b6 = ((x >> 48u64) & 0xffu64) as u8;
            let b7 = ((x >> 56u64) & 0xffu64) as u8;
            ((b0 as u64)
                | ((b1 as u64) << 8u64)
                | ((b2 as u64) << 16u64)
                | ((b3 as u64) << 24u64)
                | ((b4 as u64) << 32u64)
                | ((b5 as u64) << 40u64)
                | ((b6 as u64) << 48u64)
                | ((b7 as u64) << 56u64)) == x
        }),
{
    let b0 = (x & 0xffu64) as u8;
    let b1 = ((x >> 8u64) & 0xffu64) as u8;
    let b2 = ((x >> 16u64) & 0xffu64) as u8;
    let b3 = ((x >> 24u64) & 0xffu64) as u8;
    let b4 = ((x >> 32u64) & 0xffu64) as u8;
    let b5 = ((x >> 40u64) & 0xffu64) as u8;
    let b6 = ((x >> 48u64) & 0xffu64) as u8;
    let b7 = ((x >> 56u64) & 0xffu64) as u8;
    assert(((b0 as u64)
        | ((b1 as u64) << 8u64)
        | ((b2 as u64) << 16u64)
        | ((b3 as u64) << 24u64)
        | ((b4 as u64) << 32u64)
        | ((b5 as u64) << 40u64)
        | ((b6 as u64) << 48u64)
        | ((b7 as u64) << 56u64)) == x) by (bit_vector)
        requires
            b0 == ((x & 0xffu64) as u8),
            b1 == (((x >> 8u64) & 0xffu64) as u8),
            b2 == (((x >> 16u64) & 0xffu64) as u8),
            b3 == (((x >> 24u64) & 0xffu64) as u8),
            b4 == (((x >> 32u64) & 0xffu64) as u8),
            b5 == (((x >> 40u64) & 0xffu64) as u8),
            b6 == (((x >> 48u64) & 0xffu64) as u8),
            b7 == (((x >> 56u64) & 0xffu64) as u8);
}

pub const fn encode_fault_event_tid(page: u64, flags: u64, ptid: u32) -> (ev: [u8; 32])
    ensures
        ev.len() == 32,
        ev[0] == UFFD_EVENT_PAGEFAULT,
        spec_le64(ev@, 8) == flags,
        spec_le64(ev@, 16) == page,
        ev[24] == (ptid & 0xff) as u8,
{
    let ev: [u8; 32] = [
        UFFD_EVENT_PAGEFAULT, 0, 0, 0, 0, 0, 0, 0,
        (flags & 0xff) as u8,
        ((flags >> 8) & 0xff) as u8,
        ((flags >> 16) & 0xff) as u8,
        ((flags >> 24) & 0xff) as u8,
        ((flags >> 32) & 0xff) as u8,
        ((flags >> 40) & 0xff) as u8,
        ((flags >> 48) & 0xff) as u8,
        ((flags >> 56) & 0xff) as u8,
        (page & 0xff) as u8,
        ((page >> 8) & 0xff) as u8,
        ((page >> 16) & 0xff) as u8,
        ((page >> 24) & 0xff) as u8,
        ((page >> 32) & 0xff) as u8,
        ((page >> 40) & 0xff) as u8,
        ((page >> 48) & 0xff) as u8,
        ((page >> 56) & 0xff) as u8,
        (ptid & 0xff) as u8,
        ((ptid >> 8) & 0xff) as u8,
        ((ptid >> 16) & 0xff) as u8,
        ((ptid >> 24) & 0xff) as u8,
        0, 0, 0, 0,
    ];
    proof {
        lemma_le64_roundtrip(flags);
        lemma_le64_roundtrip(page);
    }
    ev
}

pub const fn encode_fault_event(page: u64, flags: u64) -> (ev: [u8; 32])
    ensures
        ev.len() == 32,
        ev[0] == UFFD_EVENT_PAGEFAULT,
        spec_le64(ev@, 8) == flags,
        spec_le64(ev@, 16) == page,
{
    encode_fault_event_tid(page, flags, 0)
}

pub fn uffd_is_registered_mode(ranges: &Vec<UffdRange>, page: u64, mode_bit: u64) -> (hit: bool)
    ensures
        hit <==> (exists|i: int| 0 <= i < ranges@.len() && (
            ((#[trigger] ranges@[i]).mode & mode_bit) != 0u64
            && ranges@[i].start <= page
            && page < ranges@[i].end
        )),
{
    let len = ranges.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            len == ranges@.len(),
            forall|k: int| 0 <= k < i ==> !(
                ((#[trigger] ranges@[k]).mode & mode_bit) != 0u64
                && ranges@[k].start <= page
                && page < ranges@[k].end
            ),
        decreases len - i,
    {
        let r = &ranges[i];
        if (r.mode & mode_bit) != 0 && page >= r.start && page < r.end {
            return true;
        }
        i += 1;
    }
    false
}

#[allow(dead_code)]
pub fn uffd_register_range(
    ranges: &mut Vec<UffdRange>,
    start: u64,
    len: u64,
    mode: u64,
) -> (res: Result<u64, i32>)
    requires
        forall|i: int| 0 <= i < old(ranges)@.len() ==> spec_range_wf(#[trigger] old(ranges)@[i]),
    ensures
        forall|i: int| 0 <= i < final(ranges)@.len() ==> spec_range_wf(#[trigger] final(ranges)@[i]),
        res.is_ok() <==> (
            spec_valid_uffd_range(start, len)
            && spec_valid_uffd_mode(mode)
        ),
        res.is_err() ==> final(ranges)@ == old(ranges)@,
        res.is_ok() ==> (
            res.unwrap() <= TASK_SIZE
            && final(ranges)@.len() == old(ranges)@.len() + 1
            && final(ranges)@[old(ranges)@.len() as int] == UffdRange { start, end: res.unwrap(), mode }
        ),
{
    let end = validate_uffd_register(start, len, mode)?;
    ranges.push(UffdRange { start, end, mode });
    Ok(end)
}

pub fn uffd_unregister_range(
    ranges: &mut Vec<UffdRange>,
    start: u64,
    len: u64,
) -> (res: Result<u64, i32>)
    requires
        forall|i: int| 0 <= i < old(ranges)@.len() ==> spec_range_wf(#[trigger] old(ranges)@[i]),
    ensures
        res.is_ok() <==> spec_valid_uffd_range(start, len),
        res.is_err() ==> final(ranges)@ == old(ranges)@,
        forall|i: int| 0 <= i < final(ranges)@.len() ==> spec_range_wf(#[trigger] final(ranges)@[i]),
        res.is_ok() ==> ({
            let end = res.unwrap();
            (end as int) == (start as int) + (len as int)
                && end <= TASK_SIZE
                && (forall|i: int| 0 <= i < final(ranges)@.len() ==> !spec_ranges_overlap(
                    (#[trigger] final(ranges)@[i]).start,
                    final(ranges)@[i].end,
                    start,
                    end,
                ))
        }),
{
    let end = validate_uffd_unregister(start, len)?;
    let mut kept: Vec<UffdRange> = Vec::new();
    let n = ranges.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == ranges@.len(),
            start < end,
            end <= TASK_SIZE,
            spec_page_aligned(start),
            spec_page_aligned(end),
            forall|k: int| 0 <= k < n ==> spec_range_wf(#[trigger] ranges@[k]),
            forall|k: int| 0 <= k < kept@.len() ==> (
                spec_range_wf(#[trigger] kept@[k])
                && !spec_ranges_overlap(kept@[k].start, kept@[k].end, start, end)
            ),
        decreases n - i,
    {
        let r = ranges[i];
        if r.end <= start || r.start >= end {
            kept.push(r);
        } else {
            if r.start < start {
                kept.push(UffdRange { start: r.start, end: start, mode: r.mode });
            }
            if r.end > end {
                kept.push(UffdRange { start: end, end: r.end, mode: r.mode });
            }
        }
        i += 1;
    }
    *ranges = kept;
    Ok(end)
}

pub struct UffdState {
    pub api_ready: bool,
    pub features: u64,
    pub ranges: Vec<UffdRange>,
    pub events: VecDeque<[u8; 32]>,
    pub closed: bool,
}


} // verus!
