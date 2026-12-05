// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified Linux native AIO (io_setup/io_submit/io_getevents) ring/ABI validators and structs.
extern crate alloc;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[allow(dead_code)]
pub const AIO_DEFAULT_MAX_NR: u32 = 65536;

pub const IOCB_CMD_PREAD: u16 = 0;
pub const IOCB_CMD_PWRITE: u16 = 1;
pub const IOCB_CMD_FSYNC: u16 = 2;
pub const IOCB_CMD_FDSYNC: u16 = 3;
pub const IOCB_CMD_POLL: u16 = 5;
pub const IOCB_CMD_NOOP: u16 = 6;
pub const IOCB_CMD_PREADV: u16 = 7;
pub const IOCB_CMD_PWRITEV: u16 = 8;

pub const ECANCELED_VAL: i32 = 125;
pub const RWF_DSYNC_FLAG: u32 = 0x2;
pub const RWF_SYNC_FLAG: u32 = 0x4;

pub const IOCB_FLAG_RESFD: u32 = 1 << 0;
pub const RWF_NOWAIT: u32 = 8;
pub const RWF_SUPPORTED: u32 = 0x1 | 0x2 | 0x4 | 0x8 | 0x10 | 0x20 | 0x80 | 0x100;
pub const MAX_AIO_BUF: usize = 1 << 20;
pub const MAX_AIO_IOVCNT: usize = 1024;
#[allow(dead_code)]
pub const IOCB_SIZE: usize = 64;
pub const IO_EVENT_SIZE: usize = 32;
pub const AIO_RING_HEADER_SIZE: usize = 32;
#[allow(dead_code)]
pub const AIO_MAX_RING_CAP: u32 = 1_048_576;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Iocb {
    pub aio_data: u64,
    pub aio_key: u32,
    pub aio_rw_flags: u32,
    pub aio_lio_opcode: u16,
    pub aio_reqprio: i16,
    pub aio_fildes: u32,
    pub aio_buf: u64,
    pub aio_nbytes: u64,
    pub aio_offset: i64,
    pub aio_reserved2: u64,
    pub aio_flags: u32,
    pub aio_resfd: u32,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct IoEvent {
    pub data: u64,
    pub obj: u64,
    pub res: i64,
    pub res2: i64,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct AioSigset {
    pub sigmask: u64,
    pub sigsetsize: usize,
}

global size_of Iocb == 64;
global size_of IoEvent == 32;
global size_of AioSigset == 16;

pub open spec fn spec_can_reserve_aio(cur_nr: u32, nr_events: u32, max_nr: u32) -> bool {
    nr_events > 0u32 && (cur_nr as int) + (nr_events as int) <= (max_nr as int)
}

pub open spec fn spec_valid_iocb_opcode(op: u16) -> bool {
    op == IOCB_CMD_PREAD
        || op == IOCB_CMD_PWRITE
        || op == IOCB_CMD_FSYNC
        || op == IOCB_CMD_FDSYNC
        || op == IOCB_CMD_POLL
        || op == IOCB_CMD_NOOP
        || op == IOCB_CMD_PREADV
        || op == IOCB_CMD_PWRITEV
}

pub open spec fn spec_opcode_needs_offset(op: u16) -> bool {
    op == IOCB_CMD_PREAD
        || op == IOCB_CMD_PWRITE
        || op == IOCB_CMD_PREADV
        || op == IOCB_CMD_PWRITEV
}

pub const fn validate_io_setup_args(cur_ctx: u64, nr_events: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (cur_ctx == 0u64 && (nr_events as i32) > 0i32),
        res.is_ok() ==> nr_events >= 1u32 && nr_events <= (i32::MAX as u32),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if cur_ctx != 0 || (nr_events as i32) <= 0 {
        Err(EINVAL)
    } else {
        proof {
            assert(((nr_events as i32) > 0i32) ==> (nr_events >= 1u32 && nr_events <= (i32::MAX as u32))) by (bit_vector);
        }
        Ok(())
    }
}

pub const fn try_reserve_aio_nr(cur_nr: u32, nr_events: u32, max_nr: u32) -> (res: Result<u32, i32>)
    requires
        nr_events > 0u32,
    ensures
        res.is_ok() <==> spec_can_reserve_aio(cur_nr, nr_events, max_nr),
        res.is_ok() ==> ((res.unwrap() as int) == (cur_nr as int) + (nr_events as int) && res.unwrap() <= max_nr),
        res.is_err() ==> res.unwrap_err() == EAGAIN,
{
    if nr_events > max_nr || cur_nr > max_nr - nr_events {
        Err(EAGAIN)
    } else {
        Ok(cur_nr + nr_events)
    }
}

pub const fn aio_ctx_id_from_seq(seq: u64) -> (id: u64)
    requires
        1u64 <= seq,
        seq < (1u64 << 52u64),
    ensures
        id != 0u64,
        (id & 4095u64) == 0u64,
        (id >> 12u64) == seq,
{
    let id = seq << 12;
    proof {
        assert(id != 0u64 && (id & 4095u64) == 0u64 && (id >> 12u64) == seq) by (bit_vector)
            requires
                1u64 <= seq,
                seq < (1u64 << 52u64),
                id == (seq << 12u64);
    }
    id
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AioRingMeta {
    pub head: u32,
    pub tail: u32,
    pub cap: u32,
}

#[allow(dead_code)]
impl AioRingMeta {
    pub open spec fn spec_wf(self) -> bool {
        self.cap >= 2u32 && self.head < self.cap && self.tail < self.cap
    }

    pub open spec fn spec_count(self) -> int {
        if self.tail >= self.head {
            (self.tail - self.head) as int
        } else {
            (self.cap as int) - (self.head as int) + (self.tail as int)
        }
    }

    pub const fn new(max_events: u32) -> (res: Option<Self>)
        ensures
            (1u32 <= max_events && max_events < u32::MAX) <==> res.is_some(),
            res.is_some() ==> ({
                let m = res.unwrap();
                m.spec_wf()
                    && m.cap == max_events + 1u32
                    && m.spec_count() == 0int
            }),
    {
        if max_events == 0 || max_events == u32::MAX {
            None
        } else {
            Some(AioRingMeta {
                head: 0,
                tail: 0,
                cap: max_events + 1,
            })
        }
    }

    pub open spec fn spec_next_idx(idx: u32, cap: u32) -> u32 {
        if idx + 1u32 == cap { 0u32 } else { (idx + 1u32) as u32 }
    }

    pub const fn next_idx(idx: u32, cap: u32) -> (next: u32)
        requires
            cap >= 2u32,
            idx < cap,
        ensures
            next < cap,
            (next as int) == (((idx as int) + 1int) % (cap as int)),
            next == Self::spec_next_idx(idx, cap),
    {
        if idx + 1 == cap {
            proof {
                assert((cap as int) % (cap as int) == 0int) by (nonlinear_arith)
                    requires cap >= 2u32;
            }
            0
        } else {
            proof {
                assert((((idx as int) + 1int) % (cap as int)) == (idx as int) + 1int) by (nonlinear_arith)
                    requires 0 <= idx, idx + 1 < cap;
            }
            idx + 1
        }
    }

    pub const fn len(&self) -> (cnt: u32)
        requires
            self.spec_wf(),
        ensures
            (cnt as int) == self.spec_count(),
            cnt < self.cap,
    {
        if self.tail >= self.head {
            self.tail - self.head
        } else {
            (self.cap - self.head) + self.tail
        }
    }

    pub const fn is_empty(&self) -> (empty: bool)
        requires
            self.spec_wf(),
        ensures
            empty <==> (self.spec_count() == 0int),
    {
        self.head == self.tail
    }

    pub const fn is_full(&self) -> (full: bool)
        requires
            self.spec_wf(),
        ensures
            full <==> (self.spec_count() == (self.cap as int) - 1int),
    {
        Self::next_idx(self.tail, self.cap) == self.head
    }
}

pub const fn user_event_addr(base: u64, idx: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> ((base as int) + (idx as int) * (IO_EVENT_SIZE as int) <= (u64::MAX as int)),
        res.is_some() ==> ((res.unwrap() as int) == (base as int) + (idx as int) * (IO_EVENT_SIZE as int)),
{
    let idx_u64 = idx as u64;
    if idx_u64 > u64::MAX / (IO_EVENT_SIZE as u64) {
        return None;
    }
    let off = idx_u64 * (IO_EVENT_SIZE as u64);
    if base > u64::MAX - off {
        None
    } else {
        Some(base + off)
    }
}

pub const fn user_iocb_ptr_addr(base: u64, idx: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> ((base as int) + (idx as int) * 8int <= (u64::MAX as int)),
        res.is_some() ==> ((res.unwrap() as int) == (base as int) + (idx as int) * 8int),
{
    let idx_u64 = idx as u64;
    if idx_u64 > u64::MAX / 8 {
        return None;
    }
    let off = idx_u64 * 8;
    if base > u64::MAX - off {
        None
    } else {
        Some(base + off)
    }
}

pub const fn validate_iocb_fields(
    cb: &Iocb,
    readable: bool,
    writable: bool,
) -> (res: Result<(), i32>)
    ensures
        cb.aio_reserved2 != 0u64 ==> res == Err::<(), i32>(EINVAL),
        (cb.aio_reserved2 == 0u64 && (cb.aio_rw_flags & !RWF_SUPPORTED) != 0u32)
            ==> res == Err::<(), i32>(EOPNOTSUPP),
        res.is_ok() ==> (
            cb.aio_reserved2 == 0u64
            && (cb.aio_rw_flags & !RWF_SUPPORTED) == 0u32
            && spec_valid_iocb_opcode(cb.aio_lio_opcode)
            && ((cb.aio_lio_opcode == IOCB_CMD_PREAD || cb.aio_lio_opcode == IOCB_CMD_PREADV) ==> readable)
            && ((cb.aio_lio_opcode == IOCB_CMD_PWRITE || cb.aio_lio_opcode == IOCB_CMD_PWRITEV) ==> writable)
            && (spec_opcode_needs_offset(cb.aio_lio_opcode) ==> cb.aio_offset >= 0i64)
            && ((cb.aio_lio_opcode == IOCB_CMD_PREAD || cb.aio_lio_opcode == IOCB_CMD_PWRITE) && cb.aio_nbytes > 0u64
                ==> (cb.aio_nbytes <= (usize::MAX as u64) && cb.aio_buf != 0u64))
            && ((cb.aio_lio_opcode == IOCB_CMD_PREADV || cb.aio_lio_opcode == IOCB_CMD_PWRITEV)
                ==> cb.aio_nbytes <= (usize::MAX as u64))
        ),
{
    if cb.aio_reserved2 != 0 {
        return Err(EINVAL);
    }
    if (cb.aio_rw_flags & !RWF_SUPPORTED) != 0 {
        return Err(EOPNOTSUPP);
    }
    let op = cb.aio_lio_opcode;
    if op == IOCB_CMD_PREAD || op == IOCB_CMD_PREADV {
        if !readable {
            return Err(EBADF);
        }
    } else if op == IOCB_CMD_PWRITE || op == IOCB_CMD_PWRITEV {
        if !writable {
            return Err(EBADF);
        }
    } else if op == IOCB_CMD_FSYNC
        || op == IOCB_CMD_FDSYNC
        || op == IOCB_CMD_POLL
        || op == IOCB_CMD_NOOP
    {
    } else {
        return Err(EINVAL);
    }
    if op == IOCB_CMD_PREAD || op == IOCB_CMD_PWRITE || op == IOCB_CMD_PREADV || op == IOCB_CMD_PWRITEV {
        if cb.aio_offset < 0 {
            return Err(EINVAL);
        }
    }
    if (op == IOCB_CMD_PREAD || op == IOCB_CMD_PWRITE) && cb.aio_nbytes > 0 {
        if cb.aio_nbytes > usize::MAX as u64 {
            return Err(EINVAL);
        }
        if cb.aio_buf == 0 {
            return Err(EFAULT);
        }
    }
    if (op == IOCB_CMD_PREADV || op == IOCB_CMD_PWRITEV) && cb.aio_nbytes > usize::MAX as u64 {
        return Err(EINVAL);
    }
    Ok(())
}

pub const fn validate_iovec_count(cnt: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> cnt <= MAX_AIO_IOVCNT,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if cnt > MAX_AIO_IOVCNT {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn validate_iovec_entry(total: usize, len: u64) -> (res: Result<usize, i32>)
    requires
        total <= isize::MAX as usize,
    ensures
        res.is_ok() <==> (len <= (i64::MAX as u64) && (total as int) + (len as int) <= (isize::MAX as int)),
        res.is_ok() ==> (
            (res.unwrap() as int) == (total as int) + (len as int)
            && res.unwrap() <= (isize::MAX as usize)
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if len > i64::MAX as u64 {
        return Err(EINVAL);
    }
    let l = len as usize;
    if l > (isize::MAX as usize) - total {
        return Err(EINVAL);
    }
    Ok(total + l)
}

pub const fn validate_getevents_args(min_nr: i64, nr: i64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (min_nr >= 0i64 && nr >= 0i64 && min_nr <= nr),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if min_nr < 0 || nr < 0 || min_nr > nr {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub const fn aio_xfer_chunk_len(len: usize) -> (n: usize)
    ensures
        n <= MAX_AIO_BUF,
        n <= len,
        n == if len < MAX_AIO_BUF { len } else { MAX_AIO_BUF },
{
    if len < MAX_AIO_BUF {
        len
    } else {
        MAX_AIO_BUF
    }
}

pub const fn validate_timespec_rel_ns(sec: i64, nsec: i64) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() <==> (sec >= 0i64 && 0i64 <= nsec && nsec < 1_000_000_000i64),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sec < 0 || nsec < 0 || nsec >= 1_000_000_000 {
        return Err(EINVAL);
    }
    let s = sec as u64;
    let ns_s = if s <= u64::MAX / 1_000_000_000 { s * 1_000_000_000 } else { u64::MAX };
    let ns_n = nsec as u64;
    if ns_s <= u64::MAX - ns_n {
        Ok(ns_s + ns_n)
    } else {
        Ok(u64::MAX)
    }
}

pub const fn validate_aio_sigset(sigmask: u64, sigsetsize: usize) -> (res: Result<bool, i32>)
    ensures
        res.is_ok() <==> (sigmask == 0u64 || sigsetsize == 8usize),
        res.is_ok() ==> (res.unwrap() <==> sigmask != 0u64),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sigmask == 0 {
        Ok(false)
    } else if sigsetsize != 8 {
        Err(EINVAL)
    } else {
        Ok(true)
    }
}

pub const fn sanitize_aio_sigmask(mask: u64) -> (out: u64)
    ensures
        (out & ((1u64 << 8) | (1u64 << 18))) == 0u64,
{
    let cleaned = mask & !((1u64 << 8) | (1u64 << 18));
    proof {
        assert(((mask & !((1u64 << 8) | (1u64 << 18))) & ((1u64 << 8) | (1u64 << 18))) == 0u64) by (bit_vector);
    }
    cleaned
}

pub const fn validate_aio_poll_mask(raw: u64) -> (mask: u16)
    ensures
        mask <= 0x3fffu16,
{
    let masked = raw & 0x3fffu64;
    proof {
        assert((raw & 0x3fffu64) <= 0x3fffu64) by (bit_vector);
    }
    masked as u16
}

pub const fn aio_capacity_full(
    pending: usize,
    in_flight: usize,
    events: usize,
    max_events: u32,
) -> (full: bool)
    ensures
        full <==> ((pending as int) + (in_flight as int) + (events as int) >= (max_events as int)),
{
    let max_u = max_events as usize;
    if pending >= max_u {
        true
    } else if in_flight >= max_u - pending {
        true
    } else {
        events >= max_u - pending - in_flight
    }
}


} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<Iocb>() == 64);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<IoEvent>() == 32);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<AioSigset>() == 16);
