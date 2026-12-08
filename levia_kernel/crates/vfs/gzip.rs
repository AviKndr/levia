// SPDX-License-Identifier: Apache-2.0
//! RFC 1951 (DEFLATE) + RFC 1952 (gzip) decompressor for compressed initramfs
//! images (`initramfs.cpio.gz`). Supports streaming decompression with a 64 KiB
//! circular window (so large archives never exceed buddy `MAX_ORDER`),
//! concatenated gzip members, stored, fixed-Huffman, and dynamic-Huffman blocks
//! with CRC32 and ISIZE verification.
use alloc::vec;
use alloc::vec::Vec;
use crate::errno::EINVAL;
use crate::Result;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_BITS: usize = 15;
pub const FAST_BITS: usize = 9;
pub const FAST_SIZE: usize = 512; // 1 << FAST_BITS
pub const WIN_SIZE: usize = 65536; // >= 32768 max deflate distance
pub const WIN_MASK: usize = 65535; // WIN_SIZE - 1

pub open spec fn spec_crc32_step(c: u32, steps: nat) -> u32
    decreases steps,
{
    if steps == 0 {
        c
    } else {
        let prev = spec_crc32_step(c, (steps - 1) as nat);
        if (prev & 1u32) != 0u32 {
            (prev >> 1u32) ^ 0xedb8_8320u32
        } else {
            prev >> 1u32
        }
    }
}

pub open spec fn spec_crc32_byte(c: u32, b: u8) -> u32 {
    spec_crc32_step(c ^ (b as u32), 8)
}

pub open spec fn spec_crc32_raw(c: u32, s: Seq<u8>) -> u32
    decreases s.len(),
{
    if s.len() == 0 {
        c
    } else {
        spec_crc32_byte(spec_crc32_raw(c, s.drop_last()), s.last())
    }
}

pub open spec fn spec_crc32(init: u32, s: Seq<u8>) -> u32 {
    !spec_crc32_raw(!init, s)
}

proof fn lemma_crc32_step_one_xor(a: u32, b: u32)
    ensures
        spec_crc32_step(a ^ b, 1) == (spec_crc32_step(a, 1) ^ spec_crc32_step(b, 1)),
{
    reveal_with_fuel(spec_crc32_step, 2);
    assert(
        (if ((a ^ b) & 1u32) != 0u32 { ((a ^ b) >> 1u32) ^ 0xedb8_8320u32 } else { (a ^ b) >> 1u32 })
        == (
            (if (a & 1u32) != 0u32 { (a >> 1u32) ^ 0xedb8_8320u32 } else { a >> 1u32 })
            ^ (if (b & 1u32) != 0u32 { (b >> 1u32) ^ 0xedb8_8320u32 } else { b >> 1u32 })
        )
    ) by (bit_vector);
}

proof fn lemma_crc32_step_xor(a: u32, b: u32, k: nat)
    ensures
        spec_crc32_step(a ^ b, k) == (spec_crc32_step(a, k) ^ spec_crc32_step(b, k)),
    decreases k,
{
    if k > 0 {
        lemma_crc32_step_xor(a, b, (k - 1) as nat);
        let pa = spec_crc32_step(a, (k - 1) as nat);
        let pb = spec_crc32_step(b, (k - 1) as nat);
        lemma_crc32_step_one_xor(pa, pb);
        reveal_with_fuel(spec_crc32_step, 2);
        assert(spec_crc32_step(pa, 1) == spec_crc32_step(a, k));
        assert(spec_crc32_step(pb, 1) == spec_crc32_step(b, k));
        assert(spec_crc32_step(pa ^ pb, 1) == spec_crc32_step(a ^ b, k));
    }
}

proof fn lemma_crc32_step_high_byte(hi: u32)
    requires
        (hi & 0xffu32) == 0u32,
    ensures
        spec_crc32_step(hi, 8) == (hi >> 8u32),
{
    reveal_with_fuel(spec_crc32_step, 9);
    let s1 = hi >> 1u32;
    let s2 = hi >> 2u32;
    let s3 = hi >> 3u32;
    let s4 = hi >> 4u32;
    let s5 = hi >> 5u32;
    let s6 = hi >> 6u32;
    let s7 = hi >> 7u32;
    let s8 = hi >> 8u32;
    assert(
        (hi & 0xffu32) == 0u32 ==> (
            (hi & 1u32) == 0u32
            && (s1 & 1u32) == 0u32 && (s1 >> 1u32) == s2
            && (s2 & 1u32) == 0u32 && (s2 >> 1u32) == s3
            && (s3 & 1u32) == 0u32 && (s3 >> 1u32) == s4
            && (s4 & 1u32) == 0u32 && (s4 >> 1u32) == s5
            && (s5 & 1u32) == 0u32 && (s5 >> 1u32) == s6
            && (s6 & 1u32) == 0u32 && (s6 >> 1u32) == s7
            && (s7 & 1u32) == 0u32 && (s7 >> 1u32) == s8
        )
    ) by (bit_vector)
        requires
            s1 == (hi >> 1u32),
            s2 == (hi >> 2u32),
            s3 == (hi >> 3u32),
            s4 == (hi >> 4u32),
            s5 == (hi >> 5u32),
            s6 == (hi >> 6u32),
            s7 == (hi >> 7u32),
            s8 == (hi >> 8u32);
    assert(spec_crc32_step(hi, 0) == hi);
    assert(spec_crc32_step(hi, 1) == s1);
    assert(spec_crc32_step(hi, 2) == s2);
    assert(spec_crc32_step(hi, 3) == s3);
    assert(spec_crc32_step(hi, 4) == s4);
    assert(spec_crc32_step(hi, 5) == s5);
    assert(spec_crc32_step(hi, 6) == s6);
    assert(spec_crc32_step(hi, 7) == s7);
    assert(spec_crc32_step(hi, 8) == s8);
}

proof fn lemma_crc32_table_step(c: u32, b: u8, tbl: &[u32; 256])
    requires
        forall|j: int| 0 <= j < 256 ==> #[trigger] tbl@[j] == spec_crc32_step(j as u32, 8),
    ensures
        (tbl@[((c ^ (b as u32)) & 0xffu32) as int] ^ (c >> 8u32)) == spec_crc32_byte(c, b),
{
    let x = c ^ (b as u32);
    let hi = x & !0xffu32;
    let lo = x & 0xffu32;
    assert(
        (hi ^ lo) == x
        && (hi & 0xffu32) == 0u32
        && (hi >> 8u32) == (c >> 8u32)
        && lo < 256u32
    ) by (bit_vector)
        requires
            x == (c ^ (b as u32)),
            hi == (x & !0xffu32),
            lo == (x & 0xffu32);
    lemma_crc32_step_xor(hi, lo, 8);
    lemma_crc32_step_high_byte(hi);
    let tv = tbl@[lo as int];
    assert(tv == spec_crc32_step(lo, 8));
    assert((tv ^ (c >> 8u32)) == ((c >> 8u32) ^ tv)) by (bit_vector);
}

fn build_crc32_table() -> (t: [u32; 256])
    ensures
        forall|j: int| 0 <= j < 256 ==> #[trigger] t@[j] == spec_crc32_step(j as u32, 8),
{
    let mut t = [0u32; 256];
    let mut i: usize = 0;
    while i < 256
        invariant
            0 <= i <= 256,
            forall|j: int| 0 <= j < i ==> #[trigger] t@[j] == spec_crc32_step(j as u32, 8),
        decreases 256 - i,
    {
        let mut c = i as u32;
        let mut bit: usize = 0;
        while bit < 8
            invariant
                0 <= i < 256,
                0 <= bit <= 8,
                c == spec_crc32_step(i as u32, bit as nat),
            decreases 8 - bit,
        {
            c = if c & 1 != 0 { (c >> 1) ^ 0xedb8_8320 } else { c >> 1 };
            bit += 1;
        }
        t[i] = c;
        i += 1;
    }
    t
}

/// Table-accelerated IEEE 802.3 CRC32 (RFC 1952) over `data` starting from `init`.
pub fn crc32_with_table(init: u32, data: &[u8], tbl: &[u32; 256]) -> (res: u32)
    requires
        forall|j: int| 0 <= j < 256 ==> #[trigger] tbl@[j] == spec_crc32_step(j as u32, 8),
    ensures
        res == spec_crc32(init, data@),
        data@.len() == 0 ==> res == init,
{
    let mut c = !init;
    let mut i: usize = 0;
    while i < data.len()
        invariant
            0 <= i <= data@.len(),
            c == spec_crc32_raw(!init, data@.take(i as int)),
            forall|j: int| 0 <= j < 256 ==> #[trigger] tbl@[j] == spec_crc32_step(j as u32, 8),
        decreases data@.len() - i,
    {
        let b = data[i];
        let idx = ((c ^ (b as u32)) & 0xffu32) as usize;
        proof {
            assert(idx < 256usize) by (bit_vector)
                requires idx == (((c ^ (b as u32)) & 0xffu32) as usize);
            lemma_crc32_table_step(c, b, tbl);
        }
        c = tbl[idx] ^ (c >> 8u32);
        proof {
            let pref = data@.take((i + 1) as int);
            assert(pref.drop_last() =~= data@.take(i as int));
            assert(pref.last() == b);
        }
        i += 1;
    }
    proof {
        assert(data@.take(data@.len() as int) =~= data@);
        assert(!(!init) == init) by (bit_vector);
    }
    !c
}

/// IEEE 802.3 CRC32 (RFC 1952) over `data` starting from `init`.
pub fn crc32(init: u32, data: &[u8]) -> (res: u32)
    ensures
        res == spec_crc32(init, data@),
        data@.len() == 0 ==> res == init,
{
    let tbl = build_crc32_table();
    crc32_with_table(init, data, &tbl)
}

/// Generic fallible-free byte-range reader for streaming RFC 1952 decompression
/// without mapping or copying multi-megabyte archives into one contiguous slice.
pub trait ByteSource {
    spec fn source_len(&self) -> nat;

    fn source_len_exec(&self) -> (n: usize)
        ensures
            n as nat == self.source_len(),
    ;

    fn copy_range(&self, off: usize, dst: &mut [u8])
        requires
            off + old(dst)@.len() <= self.source_len(),
        ensures
            final(dst)@.len() == old(dst)@.len(),
    ;
}

struct SliceSource<'a> {
    data: &'a [u8],
}

impl<'a> ByteSource for SliceSource<'a> {
    closed spec fn source_len(&self) -> nat {
        self.data@.len()
    }

    fn source_len_exec(&self) -> (n: usize) {
        self.data.len()
    }

    fn copy_range(&self, off: usize, dst: &mut [u8]) {
        let _total = self.data.len();
        let dlen = dst.len();
        proof {
            assert(off + dlen <= _total);
        }
        let end = off + dlen;
        crate::vops::slice_copy_from_slice(dst, &self.data[off..end]);
    }
}

pub const BITS_BUF_SIZE: usize = 65536;

struct Bits<'a, R: ByteSource> {
    src: &'a R,
    total_len: usize,
    pos: usize,
    buf: u64,
    bits: u32,
    win: Vec<u8>,
    win_off: usize,
    win_len: usize,
}

impl<'a, R: ByteSource> Bits<'a, R> {
    spec fn inv(&self) -> bool {
        self.total_len as nat == self.src.source_len()
            && self.pos <= self.total_len
            && self.total_len <= usize::MAX
            && self.bits <= 64
            && (self.bits as int) <= (self.pos as int) * 8
            && self.win@.len() == BITS_BUF_SIZE
            && self.win_len <= BITS_BUF_SIZE
            && self.win_off <= self.total_len
            && self.win_off + self.win_len <= self.total_len
    }

    spec fn remaining_bits(&self) -> int {
        (self.total_len - self.pos) * 8 + (self.bits as int)
    }

    fn new(src: &'a R) -> (b: Self)
        ensures
            b.inv(),
            b.src == src,
            b.total_len as nat == src.source_len(),
            b.pos == 0,
            b.bits == 0,
    {
        let total_len = src.source_len_exec();
        let win = crate::vops::vec_zeroed(BITS_BUF_SIZE);
        Self { src, total_len, pos: 0, buf: 0, bits: 0, win, win_off: 0, win_len: 0 }
    }

    fn refill_window(&mut self) -> (res: Result<()>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).pos == old(self).pos,
            final(self).bits == old(self).bits,
            final(self).buf == old(self).buf,
            res.is_ok() ==> (
                old(self).pos < old(self).total_len
                    && final(self).win_off <= final(self).pos
                    && final(self).pos < final(self).win_off + final(self).win_len
            ),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if self.pos >= self.total_len {
            return Err(EINVAL);
        }
        if self.pos >= self.win_off && self.pos - self.win_off < self.win_len {
            return Ok(());
        }
        let rem = self.total_len - self.pos;
        let take = if rem < BITS_BUF_SIZE { rem } else { BITS_BUF_SIZE };
        self.src.copy_range(self.pos, &mut self.win.as_mut_slice()[..take]);
        self.win_off = self.pos;
        self.win_len = take;
        Ok(())
    }

    #[inline(always)]
    fn next_byte(&mut self) -> (res: Result<u8>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).bits == old(self).bits,
            final(self).buf == old(self).buf,
            res.is_ok() ==> (
                old(self).pos < old(self).total_len
                    && final(self).pos == old(self).pos + 1
                    && final(self).remaining_bits() == old(self).remaining_bits() - 8
            ),
            res.is_err() ==> (res.unwrap_err() == EINVAL && final(self).pos == old(self).pos),
    {
        self.refill_window()?;
        let idx = self.pos - self.win_off;
        let b = self.win[idx];
        self.pos += 1;
        Ok(b)
    }

    fn consume_if_zero(&mut self) -> (consumed: bool)
        requires
            old(self).inv(),
            old(self).bits == 0,
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).bits == 0,
            consumed ==> (old(self).pos < old(self).total_len && final(self).pos == old(self).pos + 1),
            !consumed ==> final(self).pos == old(self).pos,
    {
        if self.refill_window().is_err() {
            return false;
        }
        let idx = self.pos - self.win_off;
        if self.win[idx] == 0 {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    #[inline(always)]
    fn ensure(&mut self, n: u32) -> (res: Result<()>)
        requires
            old(self).inv(),
            n <= 57u32,
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).remaining_bits() == old(self).remaining_bits(),
            res.is_ok() ==> final(self).bits >= n,
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        while self.bits < n
            invariant
                self.inv(),
                self.src == old(self).src,
                self.total_len == old(self).total_len,
                self.remaining_bits() == old(self).remaining_bits(),
                n <= 57u32,
            decreases 64u32 - self.bits,
        {
            let b = self.next_byte()? as u64;
            let sh = self.bits as u64;
            self.buf |= b << sh;
            self.bits += 8;
        }
        Ok(())
    }

    #[inline(always)]
    fn refill_up_to(&mut self, n: u32)
        requires
            old(self).inv(),
            n <= 57u32,
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).remaining_bits() == old(self).remaining_bits(),
    {
        while self.bits < n && self.pos < self.total_len
            invariant
                self.inv(),
                self.src == old(self).src,
                self.total_len == old(self).total_len,
                self.remaining_bits() == old(self).remaining_bits(),
                n <= 57u32,
            decreases 64u32 - self.bits,
        {
            match self.next_byte() {
                Ok(byte) => {
                    let b = byte as u64;
                    let sh = self.bits as u64;
                    self.buf |= b << sh;
                    self.bits += 8;
                }
                Err(_) => break,
            }
        }
    }

    #[inline(always)]
    fn peek(&self, n: u32) -> (v: u32)
        requires
            self.inv(),
            n <= 32u32,
            n <= self.bits,
        ensures
            n < 32u32 ==> v < (1u32 << n),
    {
        proof {
            assert(n < 32u32 ==> 1u32 <= (1u32 << n)) by (bit_vector);
        }
        if n == 0 {
            return 0;
        }
        let buf_v = self.buf;
        proof {
            assert(1u32 <= n <= 32u32 ==> 1u64 <= (1u64 << (n as u64))) by (bit_vector);
        }
        let mask = (1u64 << (n as u64)) - 1u64;
        let masked = buf_v & mask;
        proof {
            assert(masked <= 0xffff_ffffu64) by (bit_vector)
                requires
                    1u32 <= n <= 32u32,
                    mask == (((1u64 << (n as u64)) - 1u64) as u64),
                    masked == (buf_v & mask);
            assert(n < 32u32 ==> (masked as u32) < (1u32 << n)) by (bit_vector)
                requires
                    1u32 <= n <= 32u32,
                    mask == (((1u64 << (n as u64)) - 1u64) as u64),
                    masked == (buf_v & mask);
        }
        masked as u32
    }

    #[inline(always)]
    fn peek_fast(&self) -> (idx: usize)
        requires
            self.inv(),
        ensures
            idx < FAST_SIZE,
    {
        let buf_usize = self.buf as usize;
        let idx = buf_usize & (FAST_SIZE - 1);
        proof {
            assert(idx < 512usize) by (bit_vector)
                requires idx == (buf_usize & 511usize);
        }
        idx
    }

    #[inline(always)]
    fn drop_bits(&mut self, n: u32)
        requires
            old(self).inv(),
            n <= 32u32,
            n <= old(self).bits,
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).bits == old(self).bits - n,
            final(self).pos == old(self).pos,
            final(self).remaining_bits() == old(self).remaining_bits() - (n as int),
    {
        if n > 0 {
            self.buf >>= n as u64;
            self.bits -= n;
        }
    }

    #[inline(always)]
    fn read(&mut self, n: u32) -> (res: Result<u32>)
        requires
            old(self).inv(),
            n <= 32u32,
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).remaining_bits() == old(self).remaining_bits() - (n as int) || res.is_err(),
            res.is_ok() && n < 32u32 ==> res.unwrap() < (1u32 << n),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if n == 0 {
            proof {
                assert((1u32 << 0u32) == 1u32) by (bit_vector);
            }
            return Ok(0);
        }
        self.ensure(n)?;
        let v = self.peek(n);
        self.drop_bits(n);
        Ok(v)
    }

    fn align_byte(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            final(self).bits % 8 == 0,
            final(self).pos == old(self).pos,
            final(self).remaining_bits() <= old(self).remaining_bits(),
    {
        let bits_v = self.bits;
        let drop = bits_v & 7;
        proof {
            assert(drop <= 7u32 && drop <= bits_v && ((bits_v - drop) as u32) % 8u32 == 0u32)
                by (bit_vector)
                requires drop == (bits_v & 7u32);
        }
        self.buf >>= drop as u64;
        self.bits -= drop;
    }

    fn read_vec(&mut self, n: usize) -> (res: Result<Vec<u8>>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            res.is_ok() ==> (final(self).bits == 0 && res.unwrap()@.len() == n && final(self).remaining_bits() <= old(self).remaining_bits() - (n as int) * 8),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        self.align_byte();
        let avail = (self.bits / 8) as usize;
        if avail > 0 {
            self.pos -= avail;
            self.buf = 0;
            self.bits = 0;
        }
        if n > self.total_len - self.pos {
            return Err(EINVAL);
        }
        let mut out = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                self.inv(),
                self.src == old(self).src,
                self.total_len == old(self).total_len,
                self.bits == 0,
                0 <= i <= n,
                n - i <= self.total_len - self.pos,
                out@.len() == i,
                self.remaining_bits() <= old(self).remaining_bits() - (i as int) * 8,
            decreases n - i,
        {
            let b = self.next_byte()?;
            out.push(b);
            i += 1;
        }
        Ok(out)
    }

    fn read_u16(&mut self) -> (res: Result<u16>)
        requires old(self).inv(),
        ensures final(self).inv(), final(self).src == old(self).src, final(self).total_len == old(self).total_len, res.is_ok() ==> final(self).bits == 0 && final(self).remaining_bits() <= old(self).remaining_bits() - 16,
    {
        let b = self.read_vec(2)?;
        Ok(crate::vops::u16_from_le([b[0], b[1]]))
    }

    fn read_u32(&mut self) -> (res: Result<u32>)
        requires old(self).inv(),
        ensures final(self).inv(), final(self).src == old(self).src, final(self).total_len == old(self).total_len, res.is_ok() ==> final(self).bits == 0 && final(self).remaining_bits() <= old(self).remaining_bits() - 32,
    {
        let b = self.read_vec(4)?;
        Ok(crate::vops::u32_from_le([b[0], b[1], b[2], b[3]]))
    }

    fn read_cstr(&mut self) -> (res: Result<Vec<u8>>)
        requires
            old(self).inv(),
            old(self).bits == 0,
        ensures
            final(self).inv(),
            final(self).src == old(self).src,
            final(self).total_len == old(self).total_len,
            res.is_ok() ==> final(self).bits == 0 && final(self).pos > old(self).pos && final(self).remaining_bits() <= old(self).remaining_bits() - 8,
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        let _start = self.pos;
        let mut out = Vec::new();
        while self.pos < self.total_len
            invariant
                self.inv(),
                self.src == old(self).src,
                self.total_len == old(self).total_len,
                self.bits == 0,
                _start == old(self).pos,
                _start <= self.pos <= self.total_len,
            decreases self.total_len - self.pos,
        {
            let b = self.next_byte()?;
            out.push(b);
            if b == 0 {
                return Ok(out);
            }
        }
        Err(EINVAL)
    }
}

pub open spec fn spec_sum_counts(counts: Seq<u16>, lo: int, hi: int) -> int
    decreases hi - lo,
{
    if hi <= lo || lo < 0 || hi > counts.len() {
        0
    } else {
        spec_sum_counts(counts, lo, hi - 1) + counts[hi - 1] as int
    }
}

proof fn lemma_sum_counts_nonneg(counts: Seq<u16>, lo: int, hi: int)
    ensures
        spec_sum_counts(counts, lo, hi) >= 0,
    decreases hi - lo,
{
    if !(hi <= lo || lo < 0 || hi > counts.len()) {
        lemma_sum_counts_nonneg(counts, lo, hi - 1);
    }
}

proof fn lemma_sum_counts_bounds(counts: Seq<u16>, lo: int, mid: int, hi: int)
    requires
        0 <= lo <= mid <= hi <= counts.len(),
    ensures
        spec_sum_counts(counts, lo, hi)
            == spec_sum_counts(counts, lo, mid) + spec_sum_counts(counts, mid, hi),
        spec_sum_counts(counts, lo, mid) >= 0,
        spec_sum_counts(counts, mid, hi) >= 0,
    decreases hi - mid,
{
    lemma_sum_counts_nonneg(counts, lo, mid);
    lemma_sum_counts_nonneg(counts, mid, hi);
    if mid < hi {
        lemma_sum_counts_bounds(counts, lo, mid, hi - 1);
    }
}

proof fn lemma_sum_counts_inc(old_c: Seq<u16>, new_c: Seq<u16>, target: int, lo: int, hi: int)
    requires
        0 <= lo <= hi <= old_c.len(),
        old_c.len() == new_c.len(),
        lo <= target < hi,
        new_c[target] as int == old_c[target] as int + 1,
        forall|k: int| 0 <= k < old_c.len() && k != target ==> new_c[k] == old_c[k],
    ensures
        spec_sum_counts(new_c, lo, hi) == spec_sum_counts(old_c, lo, hi) + 1,
    decreases hi - lo,
{
    if hi - 1 == target {
        assert(new_c.subrange(lo, target) =~= old_c.subrange(lo, target));
        if lo < target {
            lemma_sum_counts_same(old_c, new_c, lo, target, target);
        }
    } else {
        lemma_sum_counts_inc(old_c, new_c, target, lo, hi - 1);
    }
}

proof fn lemma_sum_counts_same(a: Seq<u16>, b: Seq<u16>, lo: int, hi: int, skip: int)
    requires
        0 <= lo <= hi <= a.len(),
        a.len() == b.len(),
        !(lo <= skip < hi),
        forall|k: int| 0 <= k < a.len() && k != skip ==> b[k] == a[k],
    ensures
        spec_sum_counts(b, lo, hi) == spec_sum_counts(a, lo, hi),
    decreases hi - lo,
{
    if hi > lo {
        lemma_sum_counts_same(a, b, lo, hi - 1, skip);
    }
}

pub open spec fn spec_count_eq(s: Seq<u8>, upto: int, val: u8) -> int
    decreases upto,
{
    if upto <= 0 || upto > s.len() {
        0
    } else {
        spec_count_eq(s, upto - 1, val) + if s[upto - 1] == val { 1int } else { 0int }
    }
}

proof fn lemma_count_eq_nonneg(s: Seq<u8>, a: int, val: u8)
    ensures
        spec_count_eq(s, a, val) >= 0,
    decreases a,
{
    if a > 0 && a <= s.len() {
        lemma_count_eq_nonneg(s, a - 1, val);
    }
}

proof fn lemma_count_eq_mono(s: Seq<u8>, a: int, b: int, val: u8)
    requires
        0 <= a <= b <= s.len(),
    ensures
        0 <= spec_count_eq(s, a, val) <= spec_count_eq(s, b, val),
    decreases b - a,
{
    lemma_count_eq_nonneg(s, a, val);
    if a < b {
        lemma_count_eq_mono(s, a, b - 1, val);
    }
}

pub open spec fn spec_pow2(n: nat) -> int
    decreases n,
{
    if n == 0 { 1 } else { 2 * spec_pow2((n - 1) as nat) }
}

pub open spec fn spec_kraft_left(counts: Seq<u16>, b: int) -> int
    decreases b,
{
    if b <= 0 {
        1
    } else if b >= counts.len() {
        0
    } else {
        2 * spec_kraft_left(counts, b - 1) - (counts[b] as int)
    }
}

pub open spec fn spec_counts_of(lengths: Seq<u8>) -> Seq<u16> {
    Seq::new((MAX_BITS + 1) as nat, |b: int|
        if b == 0 { 0u16 } else { spec_count_eq(lengths, lengths.len() as int, b as u8) as u16 }
    )
}

pub open spec fn spec_huff_lengths_ok(lengths: Seq<u8>) -> bool {
    lengths.len() <= 512
        && (forall|i: int| 0 <= i < lengths.len() ==> lengths[i] <= MAX_BITS as u8)
        && (forall|b: int| 1 <= b <= MAX_BITS ==> spec_kraft_left(spec_counts_of(lengths), b) >= 0)
}

#[derive(Debug)]
struct Huff {
    counts: [u16; MAX_BITS + 1],
    syms: Vec<u16>,
    fast: [u16; FAST_SIZE],
}

fn bit_reverse(mut v: u16, bits: usize) -> (r: u16)
    requires
        bits <= MAX_BITS,
    ensures
        r < (1u16 << (bits as u16)),
{
    proof {
        assert((1u16 << 0u16) == 1u16) by (bit_vector);
    }
    let mut r = 0u16;
    let mut i: usize = 0;
    while i < bits
        invariant
            0 <= i <= bits <= 15,
            r < (1u16 << (i as u16)),
        decreases bits - i,
    {
        let next_r = (r << 1) | (v & 1);
        proof {
            assert(next_r < (1u16 << ((i + 1) as u16))) by (bit_vector)
                requires
                    i < 15usize,
                    r < (1u16 << (i as u16)),
                    next_r == (((r << 1u16) | (v & 1u16)) as u16);
        }
        r = next_r;
        v >>= 1;
        i += 1;
    }
    r
}

spec fn fast_rem(k: usize) -> int {
    if k < FAST_SIZE { (FAST_SIZE - k) as int } else { 0 }
}

spec fn cache_inv(c: &Option<(Huff, Huff)>) -> bool {
    match c {
        Some(pair) => pair.0.inv() && pair.1.inv(),
        None => true,
    }
}

fn inc_count(counts: &mut [u16; MAX_BITS + 1], l: usize)
    requires
        1 <= l <= MAX_BITS,
        old(counts)@.len() == MAX_BITS + 1,
        old(counts)@[l as int] < 512u16,
    ensures
        final(counts)@.len() == MAX_BITS + 1,
        final(counts)@[l as int] == old(counts)@[l as int] + 1,
        forall|k: int| 0 <= k < MAX_BITS + 1 && k != l ==> final(counts)@[k] == old(counts)@[k],
        spec_sum_counts(final(counts)@, 1, (MAX_BITS + 1) as int)
            == spec_sum_counts(old(counts)@, 1, (MAX_BITS + 1) as int) + 1,
{
    counts[l] += 1;
    proof {
        lemma_sum_counts_inc(old(counts)@, final(counts)@, l as int, 1, (MAX_BITS + 1) as int);
    }
}

impl Huff {
    spec fn all_syms_below(&self, n: int) -> bool {
        (forall|i: int| 0 <= i < self.syms@.len() ==> (self.syms@[i] as int) < n)
            && (forall|k: int| 0 <= k < FAST_SIZE && #[trigger] self.fast@[k] != 0u16 ==>
                ((self.fast@[k] & 0x3ffu16) as int) < n)
    }

    spec fn inv(&self) -> bool {
        self.counts@.len() == MAX_BITS + 1
            && self.fast@.len() == FAST_SIZE
            && self.syms@.len() <= 512
            && spec_sum_counts(self.counts@, 1, (MAX_BITS + 1) as int) == self.syms@.len()
            && self.all_syms_below(512)
            && (forall|k: int| 0 <= k < FAST_SIZE && #[trigger] self.fast@[k] != 0u16 ==> (
                1u16 <= (self.fast@[k] >> 10u16)
                    && (self.fast@[k] >> 10u16) <= (FAST_BITS as u16)
            ))
    }

    fn build(lengths: &[u8]) -> (res: Result<Self>)
        ensures
            res.is_ok() ==> res.unwrap().inv() && res.unwrap().all_syms_below(lengths@.len() as int),
            spec_huff_lengths_ok(lengths@) ==> res.is_ok(),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if lengths.len() > 512 {
            return Err(EINVAL);
        }
        let mut counts = [0u16; MAX_BITS + 1];
        proof {
            assert(spec_sum_counts(counts@, 1, (MAX_BITS + 1) as int) == 0) by {
                reveal_with_fuel(spec_sum_counts, 17);
            };
        }
        let mut idx: usize = 0;
        while idx < lengths.len()
            invariant
                0 <= idx <= lengths@.len() <= 512,
                counts@.len() == MAX_BITS + 1,
                counts@[0] == 0u16,
                spec_sum_counts(counts@, 1, (MAX_BITS + 1) as int) <= idx,
                forall|b: int| 1 <= b <= MAX_BITS ==>
                    (counts@[b] as int) == spec_count_eq(lengths@, idx as int, b as u8),
                forall|b: int| 1 <= b <= MAX_BITS ==> (counts@[b] as int) <= idx,
            decreases lengths@.len() - idx,
        {
            let l = lengths[idx];
            if (l as usize) > MAX_BITS {
                return Err(EINVAL);
            }
            if l > 0 {
                proof {
                    lemma_count_eq_mono(lengths@, idx as int, idx as int, l);
                }
                inc_count(&mut counts, l as usize);
            }
            proof {
                let b_len = l as int;
                assert forall|b: int| 1 <= b <= MAX_BITS implies
                    (counts@[b] as int) == spec_count_eq(lengths@, (idx + 1) as int, b as u8)
                by {
                    if b != b_len {
                        assert(lengths@[idx as int] != (b as u8));
                    }
                };
            }
            idx += 1;
        }
        proof {
            assert(counts@ =~= spec_counts_of(lengths@));
        }

        let mut left: i32 = 1;
        let mut b: usize = 1;
        while b <= MAX_BITS
            invariant
                1 <= b <= MAX_BITS + 1,
                counts@.len() == MAX_BITS + 1,
                counts@ == spec_counts_of(lengths@),
                forall|k: int| 1 <= k <= MAX_BITS ==> (counts@[k] as int) <= 512,
                0 <= left <= spec_pow2((b - 1) as nat),
                left == spec_kraft_left(counts@, (b - 1) as int),
                forall|k: int| 1 <= k < b ==> spec_kraft_left(counts@, k) >= 0,
            decreases (MAX_BITS + 1) - b,
        {
            proof {
                if b <= 15 {
                    assert(spec_pow2((b - 1) as nat) <= 16384) by {
                        reveal_with_fuel(spec_pow2, 16);
                    };
                    assert((left << 1i32) == left * 2) by (bit_vector)
                        requires 0 <= left <= 16384i32;
                }
            }
            left = (left << 1) - counts[b] as i32;
            if left < 0 {
                proof {
                    assert(counts@ == spec_counts_of(lengths@));
                    assert(left == spec_kraft_left(spec_counts_of(lengths@), b as int));
                }
                return Err(EINVAL);
            }
            b += 1;
        }

        let mut offs = [0u16; MAX_BITS + 1];
        let mut total: u16 = 0;
        let mut b2: usize = 1;
        while b2 <= MAX_BITS
            invariant
                1 <= b2 <= MAX_BITS + 1,
                counts@.len() == MAX_BITS + 1,
                offs@.len() == MAX_BITS + 1,
                spec_sum_counts(counts@, 1, (MAX_BITS + 1) as int) <= 512,
                (total as int) == spec_sum_counts(counts@, 1, b2 as int),
                (total as int) <= 512,
                forall|k: int| 1 <= k <= MAX_BITS ==>
                    (counts@[k] as int) == spec_count_eq(lengths@, lengths@.len() as int, k as u8),
                forall|k: int| 1 <= k < b2 ==>
                    (#[trigger] offs@[k] as int) == spec_sum_counts(counts@, 1, k),
                forall|k: int| 1 <= k < b2 ==>
                    (offs@[k] as int) + (counts@[k] as int) <= spec_sum_counts(counts@, 1, b2 as int),
            decreases (MAX_BITS + 1) - b2,
        {
            offs[b2] = total;
            proof {
                lemma_count_eq_mono(lengths@, 0, lengths@.len() as int, b2 as u8);
                lemma_sum_counts_bounds(counts@, 1, (b2 + 1) as int, (MAX_BITS + 1) as int);
                lemma_sum_counts_bounds(counts@, 1, b2 as int, (b2 + 1) as int);
            }
            total = total + counts[b2];
            b2 += 1;
        }

        let mut syms: Vec<u16> = vec![0u16; total as usize];
        let mut cur = offs;
        let mut sym: usize = 0;
        while sym < lengths.len()
            invariant
                0 <= sym <= lengths@.len() <= 512,
                counts@.len() == MAX_BITS + 1,
                offs@.len() == MAX_BITS + 1,
                cur@.len() == MAX_BITS + 1,
                syms@.len() == total as int,
                (total as int) == spec_sum_counts(counts@, 1, (MAX_BITS + 1) as int),
                (total as int) <= 512,
                forall|k: int| 1 <= k <= MAX_BITS ==>
                    (counts@[k] as int) == spec_count_eq(lengths@, lengths@.len() as int, k as u8),
                forall|k: int| 1 <= k <= MAX_BITS ==>
                    (offs@[k] as int) + (counts@[k] as int) <= (total as int),
                forall|k: int| 1 <= k <= MAX_BITS ==>
                    (#[trigger] cur@[k] as int) == (offs@[k] as int) + spec_count_eq(lengths@, sym as int, k as u8),
                forall|k: int| 1 <= k <= MAX_BITS ==>
                    (offs@[k] as int) <= (cur@[k] as int),
                forall|j: int| 0 <= j < syms@.len() ==> (syms@[j] as usize) < lengths@.len(),
            decreases lengths@.len() - sym,
        {
            let l = lengths[sym];
            if (l as usize) > MAX_BITS {
                return Err(EINVAL);
            }
            if l > 0 {
                proof {
                    lemma_count_eq_mono(lengths@, sym as int, (sym + 1) as int, l);
                    lemma_count_eq_mono(lengths@, (sym + 1) as int, lengths@.len() as int, l);
                    assert(spec_count_eq(lengths@, (sym + 1) as int, l)
                        == spec_count_eq(lengths@, sym as int, l) + 1);
                    assert(spec_count_eq(lengths@, sym as int, l) < counts@[l as int] as int);
                }
                let ci = cur[l as usize];
                let idx_s = ci as usize;
                cur[l as usize] = ci + 1;
                syms[idx_s] = sym as u16;
            }
            proof {
                let b_len = l as int;
                assert forall|k: int| 1 <= k <= MAX_BITS implies
                    (#[trigger] cur@[k] as int) == (offs@[k] as int) + spec_count_eq(lengths@, (sym + 1) as int, k as u8)
                by {
                    if k != b_len {
                        assert(lengths@[sym as int] != (k as u8));
                    }
                };
            }
            sym += 1;
        }

        let mut fast = [0u16; FAST_SIZE];
        let mut code: u16 = 0;
        let mut bits: usize = 1;
        while bits <= FAST_BITS
            invariant
                1 <= bits <= FAST_BITS + 1,
                counts@.len() == MAX_BITS + 1,
                offs@.len() == MAX_BITS + 1,
                fast@.len() == FAST_SIZE,
                (total as int) == syms@.len(),
                syms@.len() <= 512,
                (code as int) + spec_kraft_left(counts@, (bits - 1) as int) == spec_pow2((bits - 1) as nat),
                forall|k: int| 1 <= k <= MAX_BITS ==> spec_kraft_left(counts@, k) >= 0,
                forall|k: int| 1 <= k <= MAX_BITS ==> (offs@[k] as int) + (counts@[k] as int) <= (total as int),
                forall|j: int| 0 <= j < syms@.len() ==> (syms@[j] as usize) < lengths@.len(),
                forall|k: int| 0 <= k < FAST_SIZE && #[trigger] fast@[k] != 0u16 ==> (
                    1u16 <= (fast@[k] >> 10u16)
                        && (fast@[k] >> 10u16) <= (FAST_BITS as u16)
                        && ((fast@[k] & 0x3ffu16) as usize) < lengths@.len()
                ),
            decreases (FAST_BITS + 1) - bits,
        {
            proof {
                assert(spec_pow2((bits - 1) as nat) <= 256) by {
                    reveal_with_fuel(spec_pow2, 10);
                };
                assert(code <= 256u16);
                assert((code << 1u16) == code * 2) by (bit_vector)
                    requires code <= 256u16;
            }
            code <<= 1;
            let cnt = counts[bits];
            let base = offs[bits] as usize;
            let mut i: usize = 0;
            while i < cnt as usize
                invariant
                    1 <= bits <= FAST_BITS,
                    0 <= i <= cnt as usize,
                    base + (cnt as usize) <= syms@.len(),
                    syms@.len() <= 512,
                    fast@.len() == FAST_SIZE,
                    (code as int) + (cnt as int - i as int) + spec_kraft_left(counts@, bits as int)
                        == spec_pow2(bits as nat),
                    spec_kraft_left(counts@, bits as int) >= 0,
                    forall|j: int| 0 <= j < syms@.len() ==> (syms@[j] as usize) < lengths@.len(),
                    forall|k: int| 0 <= k < FAST_SIZE && #[trigger] fast@[k] != 0u16 ==> (
                        1u16 <= (fast@[k] >> 10u16)
                            && (fast@[k] >> 10u16) <= (FAST_BITS as u16)
                            && ((fast@[k] & 0x3ffu16) as usize) < lengths@.len()
                    ),
                decreases (cnt as usize) - i,
            {
                proof {
                    assert(spec_pow2(bits as nat) <= 512) by {
                        reveal_with_fuel(spec_pow2, 10);
                    };
                }
                let s = syms[base + i];
                if s < 1024 {
                    let rev = bit_reverse(code, bits) as usize;
                    let step = 1usize << bits;
                    proof {
                        assert(step >= 2usize && step <= 512usize && (1u16 << (bits as u16)) <= 512u16)
                            by (bit_vector)
                            requires 1usize <= bits <= 9usize, step == (1usize << bits);
                    }
                    let entry = ((bits as u16) << 10) | s;
                    proof {
                        assert(entry != 0u16 && (entry >> 10u16) == (bits as u16) && (entry & 0x3ffu16) == s)
                            by (bit_vector)
                            requires
                                1usize <= bits <= 9usize,
                                s < 1024u16,
                                entry == ((((bits as u16) << 10u16) | s) as u16);
                    }
                    let mut k = rev;
                    while k < FAST_SIZE
                        invariant
                            fast@.len() == FAST_SIZE,
                            2 <= step <= 512,
                            entry != 0u16,
                            1u16 <= (entry >> 10u16) <= (FAST_BITS as u16),
                            ((entry & 0x3ffu16) as usize) < lengths@.len(),
                            forall|idx_f: int| 0 <= idx_f < FAST_SIZE && #[trigger] fast@[idx_f] != 0u16 ==> (
                                1u16 <= (fast@[idx_f] >> 10u16)
                                    && (fast@[idx_f] >> 10u16) <= (FAST_BITS as u16)
                                    && ((fast@[idx_f] & 0x3ffu16) as usize) < lengths@.len()
                            ),
                        decreases fast_rem(k),
                    {
                        fast[k] = entry;
                        k += step;
                    }
                }
                code += 1;
                i += 1;
            }
            bits += 1;
        }

        Ok(Self { counts, syms, fast })
    }

    #[inline(always)]
    fn decode<R: ByteSource>(&self, bs: &mut Bits<'_, R>) -> (res: Result<u16>)
        requires
            self.inv(),
            old(bs).inv(),
        ensures
            final(bs).inv(),
            final(bs).src == old(bs).src,
            final(bs).total_len == old(bs).total_len,
            res.is_ok() ==> (res.unwrap() as usize) < 512 && final(bs).remaining_bits() < old(bs).remaining_bits(),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if bs.bits < FAST_BITS as u32 {
            bs.refill_up_to(FAST_BITS as u32);
        }
        let fast_idx = bs.peek_fast();
        let entry = self.fast[fast_idx];
        if entry != 0 {
            let len = (entry >> 10) as u32;
            proof {
                assert(1u16 <= (entry >> 10u16) <= 9u16);
            }
            if bs.bits >= len {
                bs.drop_bits(len);
                let sym = entry & 0x3ff;
                proof {
                    assert((entry & 0x3ffu16) == sym);
                }
                return Ok(sym);
            }
        }
        let mut code: i32 = 0;
        let mut first: i32 = 0;
        let mut index: usize = 0;
        let mut len: usize = 1;
        proof {
            assert((0i32 & 1i32) == 0i32) by (bit_vector);
            assert(spec_pow2(1nat) == 2) by {
                reveal_with_fuel(spec_pow2, 2);
            };
        }
        while len <= MAX_BITS
            invariant
                1 <= len <= MAX_BITS + 1,
                self.inv(),
                bs.inv(),
                bs.src == old(bs).src,
                bs.total_len == old(bs).total_len,
                bs.remaining_bits() <= old(bs).remaining_bits() - (len as int - 1),
                0 <= first <= code <= spec_pow2(len as nat) - 2,
                (first & 1i32) == 0i32,
                (code & 1i32) == 0i32,
                index == spec_sum_counts(self.counts@, 1, len as int),
                index <= self.syms@.len(),
            decreases (MAX_BITS + 1) - len,
        {
            proof {
                assert(spec_pow2(len as nat) <= 32768) by {
                    reveal_with_fuel(spec_pow2, 16);
                };
            }
            bs.ensure(1)?;
            let buf_v = bs.buf;
            let bit: i32 = if (buf_v & 1) != 0 { 1 } else { 0 };
            bs.drop_bits(1);
            let prev_code = code;
            code = prev_code | bit;
            proof {
                assert(
                    (prev_code | bit) >= prev_code
                    && (prev_code | bit) == prev_code + bit
                    && (prev_code | bit) <= 32767i32
                ) by (bit_vector)
                    requires
                        0 <= prev_code <= 32766i32,
                        (prev_code & 1i32) == 0i32,
                        0 <= bit <= 1i32;
            }
            let count = self.counts[len] as i32;
            proof {
                lemma_sum_counts_bounds(self.counts@, 1, len as int, (len + 1) as int);
                lemma_sum_counts_bounds(self.counts@, 1, (len + 1) as int, (MAX_BITS + 1) as int);
            }
            if code - count < first {
                let sym_off = (code - first) as usize;
                return Ok(self.syms[index + sym_off]);
            }
            index += count as usize;
            first += count;
            proof {
                assert(first <= code <= 32767i32);
                assert(
                    (first << 1i32) == first * 2
                    && (code << 1i32) == code * 2
                    && ((first << 1i32) & 1i32) == 0i32
                    && ((code << 1i32) & 1i32) == 0i32
                ) by (bit_vector)
                    requires 0 <= first <= code <= 32767i32;
                assert(spec_pow2((len + 1) as nat) == 2 * spec_pow2(len as nat));
            }
            first <<= 1;
            code <<= 1;
            len += 1;
        }
        Err(EINVAL)
    }
}

proof fn lemma_fixed_ll_counts(lengths: Seq<u8>)
    requires
        lengths.len() == 288,
        forall|i: int| 0 <= i < 144 ==> lengths[i] == 8u8,
        forall|i: int| 144 <= i < 256 ==> lengths[i] == 9u8,
        forall|i: int| 256 <= i < 280 ==> lengths[i] == 7u8,
        forall|i: int| 280 <= i < 288 ==> lengths[i] == 8u8,
    ensures
        spec_huff_lengths_ok(lengths),
{
    // Prove counts for each bit length by splitting into the four constant ranges
    assert forall|b: int| 1 <= b <= 15 implies
        #[trigger] spec_count_eq(lengths, 288, b as u8) == (if b == 7 { 24int } else if b == 8 { 152int } else if b == 9 { 112int } else { 0int })
    by {
        lemma_count_eq_const_range(lengths, 288, b as u8);
    };
    let c = spec_counts_of(lengths);
    assert(c[1] == 0 && c[2] == 0 && c[3] == 0 && c[4] == 0 && c[5] == 0 && c[6] == 0);
    assert(c[7] == 24 && c[8] == 152 && c[9] == 112);
    assert(c[10] == 0 && c[11] == 0 && c[12] == 0 && c[13] == 0 && c[14] == 0 && c[15] == 0);
    assert_by(
        forall|b: int| 1 <= b <= 15 ==> #[trigger] spec_kraft_left(c, b) >= 0,
        {
            reveal_with_fuel(spec_kraft_left, 16);
        }
    );
}

proof fn lemma_count_eq_const_range(lengths: Seq<u8>, n: int, val: u8)
    requires
        lengths.len() == 288,
        0 <= n <= 288,
        forall|i: int| 0 <= i < 144 ==> lengths[i] == 8u8,
        forall|i: int| 144 <= i < 256 ==> lengths[i] == 9u8,
        forall|i: int| 256 <= i < 280 ==> lengths[i] == 7u8,
        forall|i: int| 280 <= i < 288 ==> lengths[i] == 8u8,
    ensures
        spec_count_eq(lengths, n, val) == (
            (if val == 8u8 { (if n < 144 { n } else { 144 }) + (if n > 280 { n - 280 } else { 0 }) } else { 0 })
            + (if val == 9u8 { if n <= 144 { 0 } else if n < 256 { n - 144 } else { 112 } } else { 0 })
            + (if val == 7u8 { if n <= 256 { 0 } else if n < 280 { n - 256 } else { 24 } } else { 0 })
        ),
    decreases n,
{
    if n > 0 {
        lemma_count_eq_const_range(lengths, n - 1, val);
    }
}

proof fn lemma_fixed_dist_counts(lengths: Seq<u8>)
    requires
        lengths.len() == 32,
        forall|i: int| 0 <= i < 32 ==> lengths[i] == 5u8,
    ensures
        spec_huff_lengths_ok(lengths),
{
    assert forall|b: int| 1 <= b <= 15 implies
        #[trigger] spec_count_eq(lengths, 32, b as u8) == (if b == 5 { 32int } else { 0int })
    by {
        lemma_count_eq_all5(lengths, 32, b as u8);
    };
    let c = spec_counts_of(lengths);
    assert(c[1] == 0 && c[2] == 0 && c[3] == 0 && c[4] == 0 && c[5] == 32);
    assert(c[6] == 0 && c[7] == 0 && c[8] == 0 && c[9] == 0 && c[10] == 0);
    assert(c[11] == 0 && c[12] == 0 && c[13] == 0 && c[14] == 0 && c[15] == 0);
    assert_by(
        forall|b: int| 1 <= b <= 15 ==> #[trigger] spec_kraft_left(c, b) >= 0,
        {
            reveal_with_fuel(spec_kraft_left, 16);
        }
    );
}

proof fn lemma_count_eq_all5(lengths: Seq<u8>, n: int, val: u8)
    requires
        lengths.len() == 32,
        0 <= n <= 32,
        forall|i: int| 0 <= i < 32 ==> lengths[i] == 5u8,
    ensures
        spec_count_eq(lengths, n, val) == (if val == 5u8 { n } else { 0 }),
    decreases n,
{
    if n > 0 {
        lemma_count_eq_all5(lengths, n - 1, val);
    }
}

fn fixed_tables() -> (res: (Huff, Huff))
    ensures
        res.0.inv() && res.0.all_syms_below(288),
        res.1.inv() && res.1.all_syms_below(32),
{
    let mut ll = [0u8; 288];
    let mut i: usize = 0;
    while i < 288
        invariant
            0 <= i <= 288,
            ll@.len() == 288,
            forall|j: int| 0 <= j < i && j < 144 ==> ll@[j] == 8u8,
            forall|j: int| 144 <= j < i && j < 256 ==> ll@[j] == 9u8,
            forall|j: int| 256 <= j < i && j < 280 ==> ll@[j] == 7u8,
            forall|j: int| 280 <= j < i ==> ll@[j] == 8u8,
        decreases 288 - i,
    {
        ll[i] = if i < 144 { 8 } else if i < 256 { 9 } else if i < 280 { 7 } else { 8 };
        i += 1;
    }
    let dist = [5u8; 32];
    proof {
        lemma_fixed_ll_counts(ll@);
        lemma_fixed_dist_counts(dist@);
    }
    (Huff::build(&ll).unwrap(), Huff::build(&dist).unwrap())
}

fn dynamic_tables<R: ByteSource>(bs: &mut Bits<'_, R>) -> (res: Result<(Huff, Huff)>)
    requires
        old(bs).inv(),
    ensures
        final(bs).inv(),
        final(bs).src == old(bs).src,
        final(bs).total_len == old(bs).total_len,
        res.is_ok() ==> {
            let (ll, dist) = res.unwrap();
            ll.inv() && ll.all_syms_below(286) && dist.inv() && dist.all_syms_below(30)
                && final(bs).remaining_bits() < old(bs).remaining_bits()
        },
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    const CL_ORDER: [usize; 19] = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];
    proof {
        assert((1u32 << 5u32) == 32u32 && (1u32 << 4u32) == 16u32 && (1u32 << 3u32) == 8u32
            && (1u32 << 2u32) == 4u32 && (1u32 << 7u32) == 128u32) by (bit_vector);
    }
    let hlit = bs.read(5)? as usize + 257;
    let hdist = bs.read(5)? as usize + 1;
    let hclen = bs.read(4)? as usize + 4;
    if hlit > 286 || hdist > 30 {
        return Err(EINVAL);
    }
    let mut cl_lens = [0u8; 19];
    let mut i: usize = 0;
    while i < hclen
        invariant
            0 <= i <= hclen <= 19,
            bs.inv(),
            bs.src == old(bs).src,
            bs.total_len == old(bs).total_len,
            bs.remaining_bits() <= old(bs).remaining_bits() - 14,
            cl_lens@.len() == 19,
        decreases hclen - i,
    {
        let ord = CL_ORDER[i];
        let cl_len = bs.read(3)?;
        proof {
            assert(cl_len < 8u32) by {
                assert((1u32 << 3u32) == 8u32) by (bit_vector);
            };
        }
        cl_lens[ord] = cl_len as u8;
        i += 1;
    }
    let cl_huff = Huff::build(&cl_lens)?;
    let total = hlit + hdist;
    let mut lens: Vec<u8> = Vec::with_capacity(total);
    while lens.len() < total
        invariant
            bs.inv(),
            bs.src == old(bs).src,
            bs.total_len == old(bs).total_len,
            bs.remaining_bits() <= old(bs).remaining_bits() - 14,
            cl_huff.inv(),
            258 <= total <= 316,
            lens@.len() <= total,
        decreases total - lens@.len(),
    {
        let sym = cl_huff.decode(bs)?;
        if sym <= 15 {
            lens.push(sym as u8);
        } else if sym == 16 {
            if lens.len() == 0 {
                return Err(EINVAL);
            }
            let prev = lens[lens.len() - 1];
            let rep = bs.read(2)? as usize + 3;
            let len_before = lens.len();
            if rep > total - len_before {
                return Err(EINVAL);
            }
            let mut k: usize = 0;
            while k < rep
                invariant
                    0 <= k <= rep,
                    rep >= 3,
                    len_before + rep <= total,
                    lens@.len() == len_before + k,
                decreases rep - k,
            {
                lens.push(prev);
                k += 1;
            }
        } else if sym == 17 {
            let rep = bs.read(3)? as usize + 3;
            let len_before = lens.len();
            if rep > total - len_before {
                return Err(EINVAL);
            }
            let mut k: usize = 0;
            while k < rep
                invariant
                    0 <= k <= rep,
                    rep >= 3,
                    len_before + rep <= total,
                    lens@.len() == len_before + k,
                decreases rep - k,
            {
                lens.push(0);
                k += 1;
            }
        } else if sym == 18 {
            let rep = bs.read(7)? as usize + 11;
            let len_before = lens.len();
            if rep > total - len_before {
                return Err(EINVAL);
            }
            let mut k: usize = 0;
            while k < rep
                invariant
                    0 <= k <= rep,
                    rep >= 11,
                    len_before + rep <= total,
                    lens@.len() == len_before + k,
                decreases rep - k,
            {
                lens.push(0);
                k += 1;
            }
        } else {
            return Err(EINVAL);
        }
    }
    if lens[256] == 0 {
        return Err(EINVAL);
    }
    let ll = Huff::build(&lens[..hlit])?;
    let dist = Huff::build(&lens[hlit..])?;
    Ok((ll, dist))
}

pub trait ByteSink {
    spec fn sink_inv(&self) -> bool;
    fn write_chunk(&mut self, chunk: &[u8]) -> (res: Result<()>)
        requires old(self).sink_inv(),
        ensures final(self).sink_inv();
}

struct VecSink {
    out: Vec<u8>,
}

impl ByteSink for VecSink {
    open spec fn sink_inv(&self) -> bool {
        true
    }
    fn write_chunk(&mut self, chunk: &[u8]) -> Result<()> {
        if chunk.len() > usize::MAX - self.out.len() {
            return Err(EINVAL);
        }
        self.out.extend_from_slice(chunk);
        Ok(())
    }
}

struct FnMutSink<'a, F: FnMut(&[u8]) -> Result<()>> {
    f: &'a mut F,
}

impl<'a, F: FnMut(&[u8]) -> Result<()>> ByteSink for FnMutSink<'a, F> {
    open spec fn sink_inv(&self) -> bool {
        forall|f2: F, s: &[u8]| f2.requires((s,))
    }
    fn write_chunk(&mut self, chunk: &[u8]) -> Result<()> {
        (self.f)(chunk)
    }
}

struct Window {
    buf: Vec<u8>,
    pos: usize,
    flushed: usize,
    total: u64,
    hist_len: usize,
    crc: u32,
    crc_tbl: [u32; 256],
}

impl Window {
    spec fn inv(&self) -> bool {
        self.buf@.len() == WIN_SIZE
            && self.pos < WIN_SIZE
            && self.flushed <= self.pos
            && self.hist_len <= WIN_SIZE
            && (forall|j: int| 0 <= j < 256 ==> #[trigger] self.crc_tbl@[j] == spec_crc32_step(j as u32, 8))
    }

    fn new() -> (w: Self)
        ensures
            w.inv(),
    {
        Self {
            buf: vec![0u8; WIN_SIZE],
            pos: 0,
            flushed: 0,
            total: 0,
            hist_len: 0,
            crc: 0,
            crc_tbl: build_crc32_table(),
        }
    }

    fn reset_member(&mut self)
        requires old(self).inv(),
        ensures final(self).inv(),
    {
        self.total = 0;
        self.hist_len = 0;
        self.crc = 0;
    }

    fn flush_range<S: ByteSink>(&mut self, start: usize, end: usize, sink: &mut S) -> (res: Result<()>)
        requires
            old(self).inv(),
            old(sink).sink_inv(),
            start <= end <= WIN_SIZE,
        ensures
            final(self).inv(),
            final(sink).sink_inv(),
            final(self).pos == old(self).pos,
            final(self).flushed == old(self).flushed,
            final(self).total == old(self).total,
            final(self).hist_len == old(self).hist_len,
            final(self).buf@.len() == old(self).buf@.len(),
    {
        if start < end {
            let chunk = &self.buf[start..end];
            self.crc = crc32_with_table(self.crc, chunk, &self.crc_tbl);
            sink.write_chunk(chunk)?;
        }
        Ok(())
    }

    #[inline(always)]
    fn push_byte<S: ByteSink>(&mut self, b: u8, sink: &mut S) -> (res: Result<()>)
        requires
            old(self).inv(),
            old(sink).sink_inv(),
        ensures
            final(self).inv(),
            final(sink).sink_inv(),
    {
        self.buf[self.pos] = b;
        let pos_v = self.pos;
        let p_inc = pos_v + 1;
        let next_pos = p_inc & WIN_MASK;
        proof {
            assert(next_pos < WIN_SIZE) by (bit_vector)
                requires next_pos == (p_inc & 0xffffusize);
            assert(pos_v < 65535usize ==> next_pos == pos_v + 1usize) by (bit_vector)
                requires pos_v < 65536usize, p_inc == (pos_v + 1usize) as usize, next_pos == (p_inc & 0xffffusize);
            assert(pos_v == 65535usize ==> next_pos == 0usize) by (bit_vector)
                requires p_inc == (pos_v + 1usize) as usize, next_pos == (p_inc & 0xffffusize);
        }
        self.pos = next_pos;
        self.total = self.total.wrapping_add(1);
        if self.hist_len < WIN_SIZE {
            self.hist_len += 1;
        }
        if self.pos == 0 {
            let start = self.flushed;
            self.flushed = 0;
            self.flush_range(start, WIN_SIZE, sink)?;
        } else if self.pos - self.flushed >= 32768 {
            let start = self.flushed;
            self.flushed = self.pos;
            self.flush_range(start, self.pos, sink)?;
        }
        Ok(())
    }

    fn flush<S: ByteSink>(&mut self, sink: &mut S) -> (res: Result<()>)
        requires
            old(self).inv(),
            old(sink).sink_inv(),
        ensures
            final(self).inv(),
            final(sink).sink_inv(),
    {
        if self.pos > self.flushed {
            let start = self.flushed;
            let end = self.pos;
            self.flushed = self.pos;
            self.flush_range(start, end, sink)?;
        }
        Ok(())
    }

    #[inline(always)]
    fn copy_back<S: ByteSink>(&mut self, dist: usize, len: usize, sink: &mut S) -> (res: Result<()>)
        requires
            old(self).inv(),
            old(sink).sink_inv(),
        ensures
            final(self).inv(),
            final(sink).sink_inv(),
    {
        if dist == 0 || dist > self.hist_len {
            return Err(EINVAL);
        }
        // Fast path: non-overlapping copy fully inside the current linear window segment
        // without wrapping or crossing the 32 KiB flush threshold.
        if len > 0
            && dist >= len
            && self.pos >= dist
            && len < WIN_SIZE - self.pos
            && (self.pos - self.flushed) + len < 32768
        {
            let src0 = self.pos - dist;
            let dst0 = self.pos;
            let mut k: usize = 0;
            while k < len
                invariant
                    self.inv(),
                    0 <= k <= len,
                    src0 + len <= dst0,
                    dst0 + len < WIN_SIZE,
                decreases len - k,
            {
                let b = self.buf[src0 + k];
                self.buf[dst0 + k] = b;
                k += 1;
            }
            self.pos = dst0 + len;
            self.total = self.total.wrapping_add(len as u64);
            let avail_h = WIN_SIZE - self.hist_len;
            if len < avail_h {
                self.hist_len += len;
            } else {
                self.hist_len = WIN_SIZE;
            }
            return Ok(());
        }
        let mut i: usize = 0;
        while i < len
            invariant
                self.inv(),
                sink.sink_inv(),
                0 <= i <= len,
            decreases len - i,
        {
            let pos_sub = self.pos.wrapping_sub(dist);
            let idx = pos_sub & WIN_MASK;
            proof {
                assert(idx < 65536usize) by (bit_vector)
                    requires idx == (pos_sub & 0xffffusize);
            }
            let b = self.buf[idx];
            self.push_byte(b, sink)?;
            i += 1;
        }
        Ok(())
    }
}

fn decode_codes<'a, R: ByteSource, S: ByteSink>(
    bs: &mut Bits<'a, R>,
    ll: &Huff,
    dist: &Huff,
    win: &mut Window,
    sink: &mut S,
) -> (res: Result<()>)
    requires
        old(bs).inv(),
        ll.inv(),
        dist.inv(),
        old(win).inv(),
        old(sink).sink_inv(),
    ensures
        final(bs).inv(),
        final(bs).src == old(bs).src,
        final(bs).total_len == old(bs).total_len,
        final(win).inv(),
        final(sink).sink_inv(),
        res.is_ok() ==> final(bs).remaining_bits() < old(bs).remaining_bits(),
{
    const LEN_BASE: [u16; 29] = [
        3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31,
        35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258,
    ];
    const LEN_EXTRA: [u32; 29] = [
        0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2,
        3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
    ];
    const DIST_BASE: [u16; 30] = [
        1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193,
        257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
    ];
    const DIST_EXTRA: [u32; 30] = [
        0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6,
        7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13,
    ];
    loop
        invariant
            bs.inv(),
            bs.src == old(bs).src,
            bs.total_len == old(bs).total_len,
            ll.inv(),
            dist.inv(),
            win.inv(),
            sink.sink_inv(),
            bs.remaining_bits() <= old(bs).remaining_bits(),
        decreases bs.remaining_bits(),
    {
        let sym = ll.decode(bs)?;
        if sym < 256 {
            win.push_byte(sym as u8, sink)?;
        } else if sym == 256 {
            return Ok(());
        } else {
            let lidx = (sym - 257) as usize;
            if lidx >= 29 {
                return Err(EINVAL);
            }
            let lextra = LEN_EXTRA[lidx];
            proof {
                assert(LEN_EXTRA@[0] <= 5 && LEN_EXTRA@[28] <= 5);
            }
            let length = LEN_BASE[lidx] as usize + bs.read(lextra)? as usize;
            let dsym = dist.decode(bs)? as usize;
            if dsym >= 30 {
                return Err(EINVAL);
            }
            let dextra = DIST_EXTRA[dsym];
            let distance = DIST_BASE[dsym] as usize + bs.read(dextra)? as usize;
            win.copy_back(distance, length, sink)?;
        }
    }
}

fn inflate_member<'a, R: ByteSource, S: ByteSink>(
    bs: &mut Bits<'a, R>,
    win: &mut Window,
    sink: &mut S,
) -> (res: Result<()>)
    requires
        old(bs).inv(),
        old(win).inv(),
        old(sink).sink_inv(),
    ensures
        final(bs).inv(),
        final(bs).src == old(bs).src,
        final(bs).total_len == old(bs).total_len,
        final(win).inv(),
        final(sink).sink_inv(),
        res.is_ok() ==> final(bs).remaining_bits() < old(bs).remaining_bits(),
{
    let mut fixed_cache: Option<(Huff, Huff)> = None;
    let mut bfinal: u32 = 0;
    while bfinal == 0
        invariant
            bs.inv(),
            bs.src == old(bs).src,
            bs.total_len == old(bs).total_len,
            win.inv(),
            sink.sink_inv(),
            bs.remaining_bits() <= old(bs).remaining_bits(),
            bfinal != 0u32 ==> bs.remaining_bits() < old(bs).remaining_bits(),
            cache_inv(&fixed_cache),
        decreases
            (if bfinal == 0u32 { 1int } else { 0int }),
            bs.remaining_bits(),
    {
        bfinal = bs.read(1)?;
        let btype = bs.read(2)?;
        if btype == 0 {
            let len = bs.read_u16()?;
            let nlen = bs.read_u16()?;
            if (len ^ nlen) != 0xffff {
                return Err(EINVAL);
            }
            let raw = bs.read_vec(len as usize)?;
            let mut i: usize = 0;
            while i < raw.len()
                invariant
                    0 <= i <= raw@.len(),
                    bs.inv(),
                    bs.src == old(bs).src,
                    bs.total_len == old(bs).total_len,
                    bs.remaining_bits() < old(bs).remaining_bits(),
                    win.inv(),
                    sink.sink_inv(),
                decreases raw@.len() - i,
            {
                win.push_byte(raw[i], sink)?;
                i += 1;
            }
        } else if btype == 1 {
            if fixed_cache.is_none() {
                fixed_cache = Some(fixed_tables());
            }
            match &fixed_cache {
                Some(pair) => decode_codes(bs, &pair.0, &pair.1, win, sink)?,
                None => return Err(EINVAL),
            }
        } else if btype == 2 {
            let (ll, dist) = dynamic_tables(bs)?;
            decode_codes(bs, &ll, &dist, win, sink)?;
        } else {
            return Err(EINVAL);
        }
    }
    win.flush(sink)
}

/// Stream-decompress an RFC 1952 gzip byte stream from any `ByteSource` using
/// only a 4 KiB input buffer and 64 KiB circular window, verifying CRC32 and
/// ISIZE per member.
pub fn decompress_source_with_sink<R: ByteSource, S: ByteSink>(src: &R, sink: &mut S) -> (res: Result<()>)
    requires
        old(sink).sink_inv(),
    ensures
        final(sink).sink_inv(),
{
    let src_len = src.source_len_exec();
    if src_len < 18 {
        return Err(EINVAL);
    }
    let mut bs = Bits::new(src);
    let mut win = Window::new();
    loop
        invariant
            bs.inv(),
            bs.src == src,
            bs.total_len == src_len,
            bs.bits == 0,
            win.inv(),
            sink.sink_inv(),
        decreases bs.remaining_bits(),
    {
        let _prev_pos = bs.pos;
        let hdr = bs.read_vec(10)?;
        if hdr[0] != 0x1f || hdr[1] != 0x8b || hdr[2] != 8 {
            return Err(EINVAL);
        }
        let flg = hdr[3];
        if flg & 0xe0 != 0 {
            return Err(EINVAL);
        }
        let want_hcrc = (flg & 2) != 0;
        let mut hcrc = if want_hcrc { crc32(0, hdr.as_slice()) } else { 0 };
        if flg & 4 != 0 {
            let xl = bs.read_vec(2)?;
            let xlen = crate::vops::u16_from_le([xl[0], xl[1]]) as usize;
            let extra = bs.read_vec(xlen)?;
            if want_hcrc {
                hcrc = crc32(hcrc, xl.as_slice());
                hcrc = crc32(hcrc, extra.as_slice());
            }
        }
        if flg & 8 != 0 {
            let name = bs.read_cstr()?;
            if want_hcrc {
                hcrc = crc32(hcrc, name.as_slice());
            }
        }
        if flg & 16 != 0 {
            let comment = bs.read_cstr()?;
            if want_hcrc {
                hcrc = crc32(hcrc, comment.as_slice());
            }
        }
        if want_hcrc {
            let want = bs.read_u16()?;
            #[verifier::truncate]
            let hcrc16 = (hcrc & 0xffff) as u16;
            if hcrc16 != want {
                return Err(EINVAL);
            }
        }

        win.reset_member();
        inflate_member(&mut bs, &mut win, sink)?;
        let want_crc = bs.read_u32()?;
        let want_len = bs.read_u32()?;
        #[verifier::truncate]
        let total32 = win.total as u32;
        if win.crc != want_crc || total32 != want_len {
            return Err(EINVAL);
        }

        while bs.pos < bs.total_len
            invariant
                bs.inv(),
                bs.src == src,
                bs.total_len == src_len,
                bs.bits == 0,
                bs.pos > _prev_pos,
            decreases bs.total_len - bs.pos,
        {
            if !bs.consume_if_zero() {
                break;
            }
        }
        if bs.pos >= bs.total_len {
            break;
        }
        if bs.total_len - bs.pos < 18 {
            return Err(EINVAL);
        }
    }
    Ok(())
}

/// Stream-decompress an RFC 1952 gzip byte stream into a `ByteSink` using only
/// a 64 KiB circular window, verifying CRC32 and ISIZE per member.
pub fn decompress_with_sink<S: ByteSink>(src: &[u8], sink: &mut S) -> (res: Result<()>)
    requires
        old(sink).sink_inv(),
    ensures
        final(sink).sink_inv(),
{
    let ss = SliceSource { data: src };
    decompress_source_with_sink(&ss, sink)
}

/// Stream-decompress an RFC 1952 gzip byte stream from any `ByteSource`
/// delivering decoded slices to `sink` before verifying CRC32 and ISIZE.
pub fn decompress_source_with<R: ByteSource, F: FnMut(&[u8]) -> Result<()>>(
    src: &R,
    mut sink: F,
) -> Result<()>
    requires
        forall|f2: F, s: &[u8]| f2.requires((s,)),
{
    let mut adapter = FnMutSink { f: &mut sink };
    decompress_source_with_sink(src, &mut adapter)
}

/// Stream-decompress an RFC 1952 gzip byte stream using only a 64 KiB circular
/// window, delivering decoded slices to `sink` before verifying CRC32 and ISIZE.
pub fn decompress_with<F: FnMut(&[u8]) -> Result<()>>(src: &[u8], sink: F) -> Result<()>
    requires
        forall|f2: F, s: &[u8]| f2.requires((s,)),
{
    let ss = SliceSource { data: src };
    decompress_source_with(&ss, sink)
}

/// Convenience wrapper returning an owned `Vec<u8>` (intended for host tests
/// and small streams <= 4 MiB).
pub fn decompress(src: &[u8]) -> Result<Vec<u8>> {
    let mut sink = VecSink { out: Vec::new() };
    decompress_with_sink(src, &mut sink)?;
    Ok(sink.out)
}

} // verus!
