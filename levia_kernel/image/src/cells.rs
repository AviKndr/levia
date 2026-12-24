// SPDX-License-Identifier: Apache-2.0
//! Map values in shared atomic words. A program works on the map's own words,
//! as on Linux, so stores and atomics from several CPUs are not lost and nothing
//! has to be copied back when the program ends.
extern crate alloc;
use alloc::vec::Vec;
use image_sec::bpf::{BPF_ATOMIC_CMPXCHG, BPF_ATOMIC_XCHG};
use sync::hooks::AtomicU64Cell;
use vfs::errno::{EFAULT, EINVAL};
use vfs::vops::vec_zeroed;
use super::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {

pub open spec fn spec_width_ok(sz: usize) -> bool {
    sz == 1 || sz == 2 || sz == 4 || sz == 8
}

pub open spec fn spec_width_mask(sz: usize) -> u64 {
    if sz == 1 {
        0xffu64
    } else if sz == 2 {
        0xffffu64
    } else if sz == 4 {
        0xffff_ffffu64
    } else {
        0xffff_ffff_ffff_ffffu64
    }
}

pub fn width_mask(sz: usize) -> (m: u64)
    ensures
        m == spec_width_mask(sz),
{
    match sz {
        1 => 0xffu64,
        2 => 0xffffu64,
        4 => 0xffff_ffffu64,
        _ => 0xffff_ffff_ffff_ffffu64,
    }
}

/// What a BPF_ATOMIC instruction leaves in memory where `cur` was. Only the low
/// `sz` bytes of the operand and, for a compare-and-exchange, of R0 count.
pub open spec fn spec_atomic_next(imm: i32, sz: usize, cur: u64, src: u64, r0: u64) -> Option<u64> {
    let m = spec_width_mask(sz);
    let s = src & m;
    if imm == BPF_ATOMIC_XCHG {
        Some(s)
    } else if imm == BPF_ATOMIC_CMPXCHG {
        Some(if cur == r0 & m { s } else { cur })
    } else if imm == 0x00 || imm == 0x01 {
        Some((((cur + s) % 0x1_0000_0000_0000_0000) as u64) & m)
    } else if imm == 0x40 || imm == 0x41 {
        Some(cur | s)
    } else if imm == 0x50 || imm == 0x51 {
        Some(cur & s)
    } else if imm == 0xa0 || imm == 0xa1 {
        Some(cur ^ s)
    } else {
        None
    }
}

pub fn atomic_next(imm: i32, sz: usize, cur: u64, src: u64, r0: u64) -> (r: Option<u64>)
    ensures
        r == spec_atomic_next(imm, sz, cur, src, r0),
{
    let m = width_mask(sz);
    let s = src & m;
    if imm == BPF_ATOMIC_XCHG {
        Some(s)
    } else if imm == BPF_ATOMIC_CMPXCHG {
        Some(if cur == r0 & m { s } else { cur })
    } else {
        match imm {
            0x00 | 0x01 => Some(cur.wrapping_add(s) & m),
            0x40 | 0x41 => Some(cur | s),
            0x50 | 0x51 => Some(cur & s),
            0xa0 | 0xa1 => Some(cur ^ s),
            _ => None,
        }
    }
}

pub fn cells_load(cells: &[AtomicU64Cell], off: usize, sz: usize) -> (r: Option<u64>)
    ensures
        r.is_some() ==> spec_width_ok(sz) && off + sz <= cells@.len() * 8,
        r.is_none() ==> !spec_width_ok(sz) || off + sz > cells@.len() * 8,
{
    if sz != 1 && sz != 2 && sz != 4 && sz != 8 {
        return None;
    }
    let w = off / 8;
    let b = off % 8;
    if w >= cells.len() {
        return None;
    }
    let lo = cells[w].load_relaxed() >> ((b * 8) as u64);
    let v = if b + sz <= 8 {
        lo
    } else {
        if w + 1 >= cells.len() {
            return None;
        }
        lo | (cells[w + 1].load_relaxed() << ((64 - b * 8) as u64))
    };
    Some(v & width_mask(sz))
}

/// One atomic read-modify-write; returns the old value. The value must not
/// cross a word, which the checker's alignment rule for BPF_ATOMIC gives.
pub fn cells_update(cells: &[AtomicU64Cell], off: usize, sz: usize, imm: i32, src: u64, r0: u64) -> (r: Result<u64, i32>)
    ensures
        r.is_ok() ==> spec_width_ok(sz) && off % 8 + sz <= 8 && off + sz <= cells@.len() * 8,
        r matches Err(e) ==> e == EFAULT || (e == EINVAL && spec_atomic_next(imm, sz, 0, src, r0).is_none()),
{
    let w = off / 8;
    let b = off % 8;
    if (sz != 1 && sz != 2 && sz != 4 && sz != 8) || b + sz > 8 || w >= cells.len() {
        return Err(EFAULT);
    }
    let cell = &cells[w];
    if sz == 8 && (imm == 0 || imm == 1) {
        return Ok(cell.fetch_add(src));
    }
    let sh = (b * 8) as u64;
    let m = width_mask(sz);
    // Each retry is another CPU's progress; the count only shows an end.
    let mut tries = u64::MAX;
    while tries > 0
        invariant
            sh < 64,
            spec_width_ok(sz) && off % 8 + sz <= 8 && off + sz <= cells@.len() * 8,
        decreases tries,
    {
        tries -= 1;
        let word = cell.load_relaxed();
        let cur = (word >> sh) & m;
        let Some(next) = atomic_next(imm, sz, cur, src, r0) else {
            return Err(EINVAL);
        };
        if cell.compare_exchange(word, (word & !(m << sh)) | (next << sh)).is_ok() {
            return Ok(cur);
        }
    }
    Err(EFAULT)
}

pub fn cells_store(cells: &[AtomicU64Cell], off: usize, sz: usize, val: u64) -> (ok: bool)
    ensures
        ok <==> spec_width_ok(sz) && off + sz <= cells@.len() * 8 && off <= usize::MAX - 8,
{
    if (sz != 1 && sz != 2 && sz != 4 && sz != 8) || off > usize::MAX - 8 {
        return false;
    }
    let w = off / 8;
    if w >= cells.len() || (off % 8 + sz > 8 && w + 1 >= cells.len()) {
        return false;
    }
    if sz == 8 && off % 8 == 0 {
        cells[w].store(val);
        return true;
    }
    if off % 8 + sz <= 8 {
        let _ = cells_update(cells, off, sz, BPF_ATOMIC_XCHG, val, 0);
        return true;
    }
    let mut i: usize = 0;
    while i < sz
        invariant
            0 <= i <= sz <= 8,
            off + sz <= cells@.len() * 8,
            off <= usize::MAX - 8,
            w == off / 8 && off % 8 + sz <= 16 && w + 1 < cells@.len(),
        decreases sz - i,
    {
        let _ = cells_update(cells, off + i, 1, BPF_ATOMIC_XCHG, val >> ((i * 8) as u64), 0);
        i += 1;
    }
    true
}

pub fn cells_read(cells: &[AtomicU64Cell], off: usize, out: &mut [u8]) -> (ok: bool)
    ensures
        final(out)@.len() == old(out)@.len(),
        ok ==> off + old(out)@.len() <= cells@.len() * 8,
{
    let n = out.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            out@.len() == n,
            n == old(out)@.len(),
            i > 0 ==> off + i <= cells@.len() * 8,
        decreases n - i,
    {
        if i > usize::MAX - off {
            return false;
        }
        let Some(v) = cells_load(cells, off + i, 1) else {
            return false;
        };
        out[i] = (v & 0xff) as u8;
        i += 1;
    }
    n > 0 || off <= cells.len()
}

pub fn cells_write(cells: &[AtomicU64Cell], off: usize, data: &[u8]) -> (ok: bool)
    ensures
        ok ==> off + data@.len() <= cells@.len() * 8,
{
    let n = data.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == data@.len(),
            i > 0 ==> off + i <= cells@.len() * 8,
        decreases n - i,
    {
        if i > usize::MAX - off {
            return false;
        }
        let at = off + i;
        if at % 8 == 0 && n - i >= 8 {
            let v = vfs::vops::u64_from_le([
                data[i], data[i + 1], data[i + 2], data[i + 3],
                data[i + 4], data[i + 5], data[i + 6], data[i + 7],
            ]);
            if !cells_store(cells, at, 8, v) {
                return false;
            }
            i += 8;
        } else {
            if !cells_store(cells, at, 1, data[i] as u64) {
                return false;
            }
            i += 1;
        }
    }
    n > 0 || off <= cells.len()
}

/// One map value of `len` bytes, in whole words.
pub struct ValBuf {
    pub cells: Vec<AtomicU64Cell>,
    pub len: usize,
}

impl ValBuf {
    pub open spec fn wf(self) -> bool {
        self.len <= self.cells@.len() * 8
    }

    pub fn zeroed(len: usize) -> (r: ValBuf)
        ensures
            r.len == len,
            r.wf(),
    {
        let n = len / 8 + if len % 8 != 0 { 1usize } else { 0usize };
        let mut cells: Vec<AtomicU64Cell> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                cells@.len() == i,
            decreases n - i,
        {
            cells.push(AtomicU64Cell::new(0));
            i += 1;
        }
        ValBuf { cells, len }
    }

    pub fn new(data: &[u8]) -> (r: ValBuf)
        ensures
            r.len == data@.len(),
            r.wf(),
    {
        let r = Self::zeroed(data.len());
        let _ = cells_write(r.cells.as_slice(), 0, data);
        r
    }

    pub fn to_vec(&self) -> (v: Vec<u8>)
        ensures
            v@.len() == self.len,
    {
        let mut v = vec_zeroed(self.len);
        let _ = cells_read(self.cells.as_slice(), 0, &mut v);
        v
    }
}

} // verus!
