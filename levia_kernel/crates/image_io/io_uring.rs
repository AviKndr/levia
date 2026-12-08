// SPDX-License-Identifier: Apache-2.0
//! Verified io_uring SQ/CQ ring index math, bounds checks, and opcode/flag validators.
extern crate alloc;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const MAX_IO_URING_BUF: usize = 1_048_576;
pub const ETIMEDOUT_VAL: i32 = 110;
pub const ECANCELED_VAL: i32 = 125;

pub const PAGE_SIZE: usize = 4096;
pub const SQE_SIZE: usize = 64;
pub const CQE_SIZE: usize = 16;
pub const SQ_MAX_ENTRIES: u32 = 32768;
pub const CQ_MAX_ENTRIES: u32 = 65536;

pub const IORING_OFF_SQ_RING: u64 = 0;
pub const IORING_OFF_CQ_RING: u64 = 0x800_0000;
pub const IORING_OFF_SQES: u64 = 0x1000_0000;

pub const IORING_FEAT_SINGLE_MMAP: u32 = 1 << 0;
pub const IORING_FEAT_NODROP: u32 = 1 << 1;
pub const IORING_FEAT_SUBMIT_STABLE: u32 = 1 << 2;
pub const IORING_FEAT_RW_CUR_POS: u32 = 1 << 3;
pub const IORING_FEAT_EXT_ARG: u32 = 1 << 6;

pub const IORING_ENTER_GETEVENTS: u32 = 1 << 0;
pub const IORING_ENTER_SQ_WAKEUP: u32 = 1 << 1;
pub const IORING_ENTER_SQ_WAIT: u32 = 1 << 2;
pub const IORING_ENTER_EXT_ARG: u32 = 1 << 3;

pub const IORING_SETUP_SQPOLL: u32 = 1 << 1;
pub const IORING_SETUP_CQSIZE: u32 = 1 << 3;
pub const IORING_SETUP_CLAMP: u32 = 1 << 4;
pub const IORING_SETUP_SINGLE_ISSUER: u32 = 1 << 12;
pub const IORING_SETUP_DEFER_TASKRUN: u32 = 1 << 13;
pub const IORING_SETUP_NO_MMAP: u32 = 1 << 14;

pub const IORING_SQ_NEED_WAKEUP: u32 = 1 << 0;
pub const IORING_SQ_CQ_OVERFLOW: u32 = 1 << 1;

pub const IOSQE_FIXED_FILE: u8 = 1 << 0;
pub const IOSQE_IO_DRAIN: u8 = 1 << 1;
pub const IOSQE_IO_LINK: u8 = 1 << 2;
pub const IOSQE_IO_HARDLINK: u8 = 1 << 3;
pub const IOSQE_ASYNC: u8 = 1 << 4;
pub const IOSQE_CQE_SKIP_SUCCESS: u8 = 1 << 6;

pub const IORING_CQE_F_MORE: u32 = 1 << 1;
pub const IORING_TIMEOUT_ABS: u32 = 1 << 0;
pub const IORING_TIMEOUT_UPDATE: u32 = 1 << 1;
pub const IORING_POLL_ADD_MULTI: u32 = 1 << 0;
pub const SPLICE_F_FD_IN_FIXED: u32 = 1u32 << 31;

// Opcodes
pub const IORING_OP_NOP: u8 = 0;
pub const IORING_OP_READV: u8 = 1;
pub const IORING_OP_WRITEV: u8 = 2;
pub const IORING_OP_FSYNC: u8 = 3;
pub const IORING_OP_READ_FIXED: u8 = 4;
pub const IORING_OP_WRITE_FIXED: u8 = 5;
pub const IORING_OP_POLL_ADD: u8 = 6;
pub const IORING_OP_POLL_REMOVE: u8 = 7;
pub const IORING_OP_SYNC_FILE_RANGE: u8 = 8;
pub const IORING_OP_SENDMSG: u8 = 9;
pub const IORING_OP_RECVMSG: u8 = 10;
pub const IORING_OP_TIMEOUT: u8 = 11;
pub const IORING_OP_TIMEOUT_REMOVE: u8 = 12;
pub const IORING_OP_ACCEPT: u8 = 13;
pub const IORING_OP_ASYNC_CANCEL: u8 = 14;
pub const IORING_OP_CONNECT: u8 = 16;
pub const IORING_OP_FALLOCATE: u8 = 17;
pub const IORING_OP_OPENAT: u8 = 18;
pub const IORING_OP_CLOSE: u8 = 19;
pub const IORING_OP_STATX: u8 = 21;
pub const IORING_OP_READ: u8 = 22;
pub const IORING_OP_WRITE: u8 = 23;
pub const IORING_OP_FADVISE: u8 = 24;
pub const IORING_OP_MADVISE: u8 = 25;
pub const IORING_OP_SEND: u8 = 26;
pub const IORING_OP_RECV: u8 = 27;
pub const IORING_OP_OPENAT2: u8 = 28;
pub const IORING_OP_SPLICE: u8 = 30;
pub const IORING_OP_SHUTDOWN: u8 = 34;
pub const IORING_OP_RENAMEAT: u8 = 35;
pub const IORING_OP_UNLINKAT: u8 = 36;
pub const IORING_OP_MKDIRAT: u8 = 37;
pub const IORING_OP_SYMLINKAT: u8 = 38;
pub const IORING_OP_LINKAT: u8 = 39;
pub const IORING_OP_SOCKET: u8 = 45;

// Register opcodes
pub const IORING_REGISTER_BUFFERS: u32 = 0;
pub const IORING_UNREGISTER_BUFFERS: u32 = 1;
pub const IORING_REGISTER_FILES: u32 = 2;
pub const IORING_UNREGISTER_FILES: u32 = 3;
pub const IORING_REGISTER_EVENTFD: u32 = 4;
pub const IORING_UNREGISTER_EVENTFD: u32 = 5;
pub const IORING_REGISTER_PROBE: u32 = 8;
pub const IORING_REGISTER_BUFFERS2: u32 = 15;
pub const IORING_REGISTER_BUFFERS_UPDATE: u32 = 16;

pub const IORING_RSRC_REGISTER_SPARSE: u32 = 1 << 0;
/// Linux 7.4: extended buffer registration/update using 80-byte `io_uring_regbuf_desc`.
pub const IORING_RSRC_UPDATE_EXTENDED: u32 = 1 << 1;

pub const IO_REGBUF_TYPE_EMPTY: u32 = 0;
pub const IO_REGBUF_TYPE_UADDR: u32 = 1;
pub const IO_REGBUF_TYPE_DMABUF: u32 = 2;
pub const IO_URING_REGBUF_DESC_SIZE: usize = 80;
pub const IO_URING_RSRC_REGISTER_SIZE: usize = 32;
pub const IO_URING_RSRC_UPDATE2_SIZE: usize = 32;

pub const CQES_OFFSET: usize = 64;

#[derive(Clone, Copy)]
pub struct DecodedSqe {
    pub opcode: u8,
    pub flags: u8,
    #[allow(dead_code)]
    pub ioprio: u16,
    pub fd: i32,
    pub off: u64,
    pub addr: u64,
    pub len: u32,
    pub op_flags: u32,
    pub user_data: u64,
    pub buf_index: u16,
    pub splice_fd_in: i32,
    pub addr3: u64,
}

pub open spec fn spec_is_pow2(x: u32) -> bool {
    x > 0u32 && (x & (x - 1u32) as u32) == 0u32
}

pub open spec fn spec_ring_mask(entries: u32) -> u32 {
    (entries - 1u32) as u32
}

pub open spec fn spec_valid_setup_flags(flags: u32) -> bool {
    (flags & !(IORING_SETUP_CQSIZE | IORING_SETUP_CLAMP | IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_NO_MMAP | 0xfffu32)) == 0u32
}

pub open spec fn spec_valid_enter_flags(flags: u32) -> bool {
    (flags & !(IORING_ENTER_GETEVENTS | IORING_ENTER_SQ_WAKEUP | IORING_ENTER_SQ_WAIT | IORING_ENTER_EXT_ARG)) == 0u32
}

pub open spec fn spec_valid_mmap_off(off: u64) -> bool {
    off == IORING_OFF_SQ_RING || off == IORING_OFF_CQ_RING || off == IORING_OFF_SQES
}

pub proof fn lemma_pow2_mask_in_bounds(entries: u32, idx: u32)
    requires
        spec_is_pow2(entries),
    ensures
        (idx & spec_ring_mask(entries)) < entries,
{
    assert((idx & sub(entries, 1u32)) < entries) by (bit_vector)
        requires
            entries > 0u32,
            (entries & sub(entries, 1u32)) == 0u32;
}

pub proof fn lemma_pow2_double(p: u32)
    requires
        spec_is_pow2(p),
        p <= 0x4000_0000u32,
    ensures
        spec_is_pow2((p * 2u32) as u32),
{
    assert(((mul(p, 2u32)) > 0u32) && ((mul(p, 2u32) & sub(mul(p, 2u32), 1u32)) == 0u32)) by (bit_vector)
        requires
            p > 0u32,
            p <= 0x4000_0000u32,
            (p & sub(p, 1u32)) == 0u32;
}

pub proof fn lemma_ring_max_constants()
    ensures
        spec_is_pow2(SQ_MAX_ENTRIES),
        spec_is_pow2(CQ_MAX_ENTRIES),
        SQ_MAX_ENTRIES * 2u32 == CQ_MAX_ENTRIES,
{
    assert(
        (32768u32 & 32767u32) == 0u32
            && (65536u32 & 65535u32) == 0u32
            && 32768u32 * 2u32 == 65536u32
    ) by (bit_vector);
}

pub fn is_pow2_u32(x: u32) -> (ok: bool)
    ensures
        ok == spec_is_pow2(x),
{
    x > 0 && (x & (x - 1)) == 0
}

pub fn round_pow2_clamped(n: u32, max_v: u32, clamp: bool) -> (res: Result<u32, i32>)
    requires
        spec_is_pow2(max_v),
        1u32 <= max_v && max_v <= CQ_MAX_ENTRIES,
    ensures
        res.is_ok() ==> ({
            let r = res.unwrap();
            spec_is_pow2(r) && 1u32 <= r && r <= max_v && (!clamp ==> r >= n)
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if n == 0 {
        return Err(EINVAL);
    }
    if n > max_v {
        if clamp {
            return Ok(max_v);
        }
        return Err(EINVAL);
    }
    let mut p: u32 = 1;
    proof {
        assert((1u32 & 0u32) == 0u32) by (bit_vector);
    }
    while p < n && p < max_v
        invariant
            spec_is_pow2(p),
            spec_is_pow2(max_v),
            1u32 <= p <= max_v,
            n <= max_v,
            max_v <= CQ_MAX_ENTRIES,
        decreases max_v - p,
    {
        proof {
            lemma_pow2_double(p);
            assert(mul(p, 2u32) <= max_v) by (bit_vector)
                requires
                    p > 0u32,
                    p < max_v,
                    max_v <= 65536u32,
                    (p & sub(p, 1u32)) == 0u32,
                    (max_v & sub(max_v, 1u32)) == 0u32;
        }
        p = p * 2;
    }
    Ok(p)
}

pub fn compute_cq_entries(sq_entries: u32, has_cqsize: bool, req_cq: u32, clamp: bool) -> (res: Result<u32, i32>)
    requires
        spec_is_pow2(sq_entries),
        1u32 <= sq_entries && sq_entries <= SQ_MAX_ENTRIES,
    ensures
        res.is_ok() ==> ({
            let cq = res.unwrap();
            spec_is_pow2(cq) && sq_entries <= cq && cq <= CQ_MAX_ENTRIES
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if !is_pow2_u32(sq_entries) {
        return Err(EINVAL);
    }
    proof {
        lemma_ring_max_constants();
    }
    if has_cqsize {
        let cq = round_pow2_clamped(req_cq, CQ_MAX_ENTRIES, clamp)?;
        if cq < sq_entries {
            return Err(EINVAL);
        }
        Ok(cq)
    } else {
        let doubled = sq_entries * 2;
        proof {
            lemma_pow2_double(sq_entries);
        }
        Ok(if doubled <= CQ_MAX_ENTRIES { doubled } else { CQ_MAX_ENTRIES })
    }
}

pub fn compute_ring_layout(sq_entries: u32, cq_entries: u32) -> (res: (usize, usize, usize))
    requires
        spec_is_pow2(sq_entries),
        1u32 <= sq_entries && sq_entries <= SQ_MAX_ENTRIES,
        spec_is_pow2(cq_entries),
        sq_entries <= cq_entries && cq_entries <= CQ_MAX_ENTRIES,
    ensures
        res.0 == CQES_OFFSET + (cq_entries as usize) * CQE_SIZE,
        (res.0 % 16) == 0usize,
        1usize <= res.1 && res.1 <= 1024usize,
        1usize <= res.2 && res.2 <= 1024usize,
        res.0 + (sq_entries as usize) * 4usize <= res.1 * PAGE_SIZE,
        (sq_entries as usize) * SQE_SIZE <= res.2 * PAGE_SIZE,
        CQES_OFFSET + (cq_entries as usize) * CQE_SIZE <= res.1 * PAGE_SIZE,
{
    let sq_array_off = CQES_OFFSET + (cq_entries as usize) * CQE_SIZE;
    let rings_bytes = sq_array_off + (sq_entries as usize) * 4;
    let rings_pages = (rings_bytes + 4095) / PAGE_SIZE;
    let sqes_pages = ((sq_entries as usize) * SQE_SIZE + 4095) / PAGE_SIZE;
    (sq_array_off, rings_pages, sqes_pages)
}

pub fn sqe_frame_loc(idx: u32, _sq_entries: u32, _sqes_pages: usize) -> (loc: (usize, usize))
    requires
        idx < _sq_entries,
        _sq_entries <= SQ_MAX_ENTRIES,
        (_sq_entries as usize) * SQE_SIZE <= _sqes_pages * PAGE_SIZE,
    ensures
        loc.0 < _sqes_pages,
        loc.1 + SQE_SIZE <= PAGE_SIZE,
        (loc.1 % SQE_SIZE) == 0usize,
{
    let off = (idx as usize) * SQE_SIZE;
    let page_idx = off / PAGE_SIZE;
    let page_off = off % PAGE_SIZE;
    proof {
        assert(off + SQE_SIZE <= (_sq_entries as usize) * SQE_SIZE);
        assert(page_idx < _sqes_pages);
        assert((off % 4096) + 64 <= 4096 && ((off % 4096) % 64) == 0) by (nonlinear_arith)
            requires off == (idx as usize) * 64usize;
    }
    (page_idx, page_off)
}

pub fn cqe_frame_loc(tail: u32, cq_entries: u32, _rings_pages: usize) -> (loc: (usize, usize))
    requires
        spec_is_pow2(cq_entries),
        1u32 <= cq_entries && cq_entries <= CQ_MAX_ENTRIES,
        CQES_OFFSET + (cq_entries as usize) * CQE_SIZE <= _rings_pages * PAGE_SIZE,
    ensures
        loc.0 < _rings_pages,
        loc.1 + CQE_SIZE <= PAGE_SIZE,
        (loc.1 % CQE_SIZE) == 0usize,
{
    let mask = cq_entries - 1;
    let slot_u32 = tail & mask;
    proof {
        lemma_pow2_mask_in_bounds(cq_entries, tail);
    }
    let slot = slot_u32 as usize;
    let off = CQES_OFFSET + slot * CQE_SIZE;
    let page_idx = off / PAGE_SIZE;
    let page_off = off % PAGE_SIZE;
    proof {
        assert(off + CQE_SIZE <= CQES_OFFSET + (cq_entries as usize) * CQE_SIZE);
        assert(page_idx < _rings_pages);
        assert((off % 4096) + 16 <= 4096 && ((off % 4096) % 16) == 0) by (nonlinear_arith)
            requires off == 64usize + slot * 16usize;
    }
    (page_idx, page_off)
}

pub fn ring_u32_loc(byte_off: usize, _rings_pages: usize) -> (loc: (usize, usize))
    requires
        (byte_off % 4usize) == 0usize,
        byte_off + 4usize <= _rings_pages * PAGE_SIZE,
    ensures
        loc.0 < _rings_pages,
        loc.1 + 4usize <= PAGE_SIZE,
        (loc.1 % 4usize) == 0usize,
{
    let page_idx = byte_off / PAGE_SIZE;
    let page_off = byte_off % PAGE_SIZE;
    proof {
        assert((byte_off % 4096) + 4 <= 4096 && ((byte_off % 4096) % 4) == 0) by (nonlinear_arith)
            requires (byte_off % 4usize) == 0usize;
    }
    (page_idx, page_off)
}

pub fn sq_array_u32_loc(
    head: u32,
    sq_entries: u32,
    cq_entries: u32,
    _rings_pages: usize,
) -> (loc: (usize, usize))
    requires
        spec_is_pow2(sq_entries),
        1u32 <= sq_entries && sq_entries <= SQ_MAX_ENTRIES,
        spec_is_pow2(cq_entries),
        1u32 <= cq_entries && cq_entries <= CQ_MAX_ENTRIES,
        CQES_OFFSET + (cq_entries as usize) * CQE_SIZE + (sq_entries as usize) * 4usize <= _rings_pages * PAGE_SIZE,
    ensures
        loc.0 < _rings_pages,
        loc.1 + 4usize <= PAGE_SIZE,
        (loc.1 % 4usize) == 0usize,
{
    let mask = sq_entries - 1;
    let slot_u32 = head & mask;
    proof {
        lemma_pow2_mask_in_bounds(sq_entries, head);
    }
    let sq_array_off = CQES_OFFSET + (cq_entries as usize) * CQE_SIZE;
    let byte_off = sq_array_off + (slot_u32 as usize) * 4;
    proof {
        assert((byte_off % 4usize) == 0usize) by (nonlinear_arith)
            requires
                sq_array_off == 64usize + (cq_entries as usize) * 16usize,
                byte_off == sq_array_off + (slot_u32 as usize) * 4usize;
    }
    ring_u32_loc(byte_off, _rings_pages)
}

pub fn validate_mmap_region(off: u64, len: u64, rings_pages: usize, sqes_pages: usize) -> (res: Result<u8, i32>)
    requires
        rings_pages <= 1048576usize,
        sqes_pages <= 1048576usize,
    ensures
        res.is_ok() <==> (
            (
                (off == IORING_OFF_SQ_RING || off == IORING_OFF_CQ_RING)
                    && 1u64 <= len && len <= (rings_pages as u64) * 4096u64
            ) || (
                off == IORING_OFF_SQES
                    && 1u64 <= len && len <= (sqes_pages as u64) * 4096u64
            )
        ),
        res == Ok::<u8, i32>(0u8) ==> (
            (off == IORING_OFF_SQ_RING || off == IORING_OFF_CQ_RING)
                && 1u64 <= len && len <= (rings_pages as u64) * 4096u64
        ),
        res == Ok::<u8, i32>(1u8) ==> (
            off == IORING_OFF_SQES
                && 1u64 <= len && len <= (sqes_pages as u64) * 4096u64
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let region: u8 = if off == IORING_OFF_SQ_RING || off == IORING_OFF_CQ_RING {
        0
    } else if off == IORING_OFF_SQES {
        1
    } else {
        return Err(EINVAL);
    };
    let pages = if region == 0 { rings_pages } else { sqes_pages };
    let max_bytes = (pages as u64) * 4096;
    if len == 0 || len > max_bytes {
        return Err(EINVAL);
    }
    Ok(region)
}

pub fn validate_setup_flags(flags: u32) -> (ok: bool)
    ensures
        ok == spec_valid_setup_flags(flags),
{
    let allowed = IORING_SETUP_CQSIZE | IORING_SETUP_CLAMP | IORING_SETUP_SINGLE_ISSUER | IORING_SETUP_DEFER_TASKRUN | IORING_SETUP_NO_MMAP | 0xfff;
    (flags & !allowed) == 0
}

pub fn validate_enter_flags(flags: u32) -> (ok: bool)
    ensures
        ok == spec_valid_enter_flags(flags),
{
    let valid_flags = IORING_ENTER_GETEVENTS | IORING_ENTER_SQ_WAKEUP | IORING_ENTER_SQ_WAIT | IORING_ENTER_EXT_ARG;
    (flags & !valid_flags) == 0
}

pub fn fixed_buf_contains(b_base: u64, b_len: usize, addr: u64, len: u32) -> (ok: bool)
    ensures
        ok ==> (
            addr >= b_base
                && (addr as int) + (len as int) <= (b_base as int) + (b_len as int)
                && (addr as int) + (len as int) <= (u64::MAX as int)
        ),
{
    let Some(end) = addr.checked_add(len as u64) else {
        return false;
    };
    let Some(b_end) = b_base.checked_add(b_len as u64) else {
        return false;
    };
    addr >= b_base && end <= b_end
}

pub fn validate_reg_buf_range(base: u64, len: u64) -> (ok: bool)
    ensures
        ok <==> (1u64 <= len && len <= (1u64 << 30u64) && (base as int) + (len as int) <= (u64::MAX as int)),
{
    if len == 0 || len > (1u64 << 30) {
        return false;
    }
    base.checked_add(len).is_some()
}

/// Verified Linux 7.4 `struct io_uring_regbuf_desc` (80 bytes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RegBufDesc {
    Empty,
    Uaddr { uaddr: u64, size: u64 },
    DmaBuf { dmabuf_fd: i32, target_fd: i32, size: u64 },
}

pub fn parse_regbuf_desc(raw: &[u8; 80]) -> (res: Result<RegBufDesc, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res matches Ok(RegBufDesc::Uaddr { uaddr, size }) ==> (
            1u64 <= size && size <= (1u64 << 30u64)
                && (uaddr as int) + (size as int) <= (u64::MAX as int)
        ),
        res matches Ok(RegBufDesc::DmaBuf { dmabuf_fd, target_fd: _, size }) ==> (
            dmabuf_fd >= 0i32 && size <= (1u64 << 30u64)
        ),
{
    let kind = rd_u32(raw, 0);
    let flags = rd_u32(raw, 4);
    if flags != 0 {
        return Err(EINVAL);
    }
    let mut off: usize = 32;
    while off < 80
        invariant
            32 <= off <= 80,
            (off % 8) == 0,
        decreases 80 - off,
    {
        if rd_u64(raw, off) != 0 {
            return Err(EINVAL);
        }
        off += 8;
    }
    let size = rd_u64(raw, 8);
    let uaddr = rd_u64(raw, 16);
    #[verifier::truncate]
    let dmabuf_fd = rd_u32(raw, 24) as i32;
    #[verifier::truncate]
    let target_fd = rd_u32(raw, 28) as i32;
    if kind == IO_REGBUF_TYPE_EMPTY {
        if size != 0 || uaddr != 0 {
            return Err(EINVAL);
        }
        Ok(RegBufDesc::Empty)
    } else if kind == IO_REGBUF_TYPE_UADDR {
        if !validate_reg_buf_range(uaddr, size) {
            return Err(EINVAL);
        }
        Ok(RegBufDesc::Uaddr { uaddr, size })
    } else if kind == IO_REGBUF_TYPE_DMABUF {
        if dmabuf_fd < 0 || size > (1u64 << 30) || uaddr != 0 {
            return Err(EINVAL);
        }
        Ok(RegBufDesc::DmaBuf { dmabuf_fd, target_fd, size })
    } else {
        Err(EINVAL)
    }
}

/// Verified bounds check for a DMA-BUF registered buffer byte sub-range `[off, off + len)`.
pub fn dmabuf_subrange_ok(buf_size: usize, off: u64, len: u32) -> (ok: bool)
    ensures
        ok <==> (
            (off as int) + (len as int) <= (buf_size as int)
                && (off as int) + (len as int) <= (u64::MAX as int)
        ),
{
    let Some(end) = off.checked_add(len as u64) else {
        return false;
    };
    end <= (buf_size as u64)
}

pub fn rd_u16(b: &[u8], off: usize) -> u16
    requires off + 2 <= b.len(),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8u16)
}

pub fn rd_u32(b: &[u8], off: usize) -> u32
    requires off + 4 <= b.len(),
{
    (b[off] as u32) | ((b[off + 1] as u32) << 8u32) | ((b[off + 2] as u32) << 16u32) | ((b[off + 3] as u32) << 24u32)
}

pub fn rd_u64(b: &[u8], off: usize) -> u64
    requires off + 8 <= b.len(),
{
    (rd_u32(b, off) as u64) | ((rd_u32(b, off + 4) as u64) << 32u64)
}

pub fn sqe_decode_header(raw: &[u8; 64]) -> DecodedSqe {
    DecodedSqe {
        opcode: raw[0],
        flags: raw[1],
        ioprio: rd_u16(raw, 2),
        fd: rd_u32(raw, 4) as i32,
        off: rd_u64(raw, 8),
        addr: rd_u64(raw, 16),
        len: rd_u32(raw, 24),
        op_flags: rd_u32(raw, 28),
        user_data: rd_u64(raw, 32),
        buf_index: rd_u16(raw, 40),
        splice_fd_in: rd_u32(raw, 44) as i32,
        addr3: rd_u64(raw, 48),
    }
}

pub fn encode_cqe_bytes(user_data: u64, res: i32, flags: u32) -> [u8; 16] {
    let r = res as u32;
    [
        (user_data & 0xff) as u8,
        ((user_data >> 8) & 0xff) as u8,
        ((user_data >> 16) & 0xff) as u8,
        ((user_data >> 24) & 0xff) as u8,
        ((user_data >> 32) & 0xff) as u8,
        ((user_data >> 40) & 0xff) as u8,
        ((user_data >> 48) & 0xff) as u8,
        ((user_data >> 56) & 0xff) as u8,
        (r & 0xff) as u8,
        ((r >> 8) & 0xff) as u8,
        ((r >> 16) & 0xff) as u8,
        ((r >> 24) & 0xff) as u8,
        (flags & 0xff) as u8,
        ((flags >> 8) & 0xff) as u8,
        ((flags >> 16) & 0xff) as u8,
        ((flags >> 24) & 0xff) as u8,
    ]
}

pub const fn cq_has_space(head: u32, tail: u32, cq_entries: u32) -> bool {
    tail.wrapping_sub(head) < cq_entries
}

pub const fn link_should_cancel(hardlink: bool, prev_err: bool) -> bool {
    !hardlink && prev_err
}

pub const fn sqe_is_linked(flags: u8) -> bool {
    (flags & (IOSQE_IO_LINK | IOSQE_IO_HARDLINK)) != 0
}

pub fn timeout_timespec_to_ns(sec: i64, nsec: i64) -> Result<u64, i32> {
    if sec < 0 || nsec < 0 || nsec >= 1_000_000_000 {
        return Err(EINVAL);
    }
    let s_ns = (sec as u64).saturating_mul(1_000_000_000u64);
    Ok(s_ns.saturating_add(nsec as u64))
}

pub const fn op_is_supported(op: u8) -> bool {
    matches!(
        op,
        IORING_OP_NOP
            | IORING_OP_READV
            | IORING_OP_WRITEV
            | IORING_OP_FSYNC
            | IORING_OP_READ_FIXED
            | IORING_OP_WRITE_FIXED
            | IORING_OP_POLL_ADD
            | IORING_OP_POLL_REMOVE
            | IORING_OP_SYNC_FILE_RANGE
            | IORING_OP_SENDMSG
            | IORING_OP_RECVMSG
            | IORING_OP_TIMEOUT
            | IORING_OP_TIMEOUT_REMOVE
            | IORING_OP_ACCEPT
            | IORING_OP_ASYNC_CANCEL
            | IORING_OP_CONNECT
            | IORING_OP_FALLOCATE
            | IORING_OP_OPENAT
            | IORING_OP_CLOSE
            | IORING_OP_STATX
            | IORING_OP_READ
            | IORING_OP_WRITE
            | IORING_OP_FADVISE
            | IORING_OP_MADVISE
            | IORING_OP_SEND
            | IORING_OP_RECV
            | IORING_OP_OPENAT2
            | IORING_OP_SPLICE
            | IORING_OP_SHUTDOWN
            | IORING_OP_RENAMEAT
            | IORING_OP_UNLINKAT
            | IORING_OP_MKDIRAT
            | IORING_OP_SYMLINKAT
            | IORING_OP_LINKAT
            | IORING_OP_SOCKET
    )
}

pub fn encode_probe_response(nr_args: u32) -> (out: Vec<u8>)
    ensures out.len() >= 16,
{
    let ops_cnt: usize = if nr_args > 64 { 64 } else { nr_args as usize };
    let mut buf: Vec<u8> = Vec::new();
    buf.push(IORING_OP_SOCKET);
    buf.push(ops_cnt as u8);
    let mut zi: usize = 2;
    while zi < 16
        invariant 2 <= zi <= 16, buf.len() == zi,
        decreases 16 - zi,
    {
        buf.push(0);
        zi += 1;
    }
    let mut op: usize = 0;
    while op < ops_cnt
        invariant 0 <= op <= ops_cnt, buf.len() == 16 + op * 8,
        decreases ops_cnt - op,
    {
        buf.push(op as u8);
        buf.push(0);
        buf.push(if op_is_supported(op as u8) { 1u8 } else { 0u8 });
        buf.push(0);
        buf.push(0);
        buf.push(0);
        buf.push(0);
        buf.push(0);
        op += 1;
    }
    buf
}

pub const fn io_uring_rw_offset(off: u64) -> Option<u64> {
    if off == u64::MAX { None } else { Some(off) }
}

pub fn validate_open_how(flags: u64, mode: u64, resolve: u64) -> Result<(), i32> {
    let valid_resolve = 0x3fu64;
    if (resolve & !valid_resolve) != 0 {
        return Err(EINVAL);
    }
    let acc = (flags as u32) & 3;
    if acc == 3 {
        return Err(EINVAL);
    }
    if (mode & !0o7777) != 0 {
        return Err(EINVAL);
    }
    Ok(())
}

pub const fn sq_flags_update(cur: u32, set_need_wakeup: bool, clear_need_wakeup: bool, overflow: bool) -> u32 {
    let mut f = cur;
    if set_need_wakeup {
        f |= IORING_SQ_NEED_WAKEUP;
    }
    if clear_need_wakeup {
        f &= !IORING_SQ_NEED_WAKEUP;
    }
    if overflow {
        f |= IORING_SQ_CQ_OVERFLOW;
    } else {
        f &= !IORING_SQ_CQ_OVERFLOW;
    }
    f
}


} // verus!
