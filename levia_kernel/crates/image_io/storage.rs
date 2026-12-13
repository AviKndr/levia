// SPDX-License-Identifier: Apache-2.0
//! Verified initramfs/gzip/cpio decoders, MBR parser, and sysfs string/hex formatters.
extern crate alloc;
use alloc::string::String;
use alloc::vec::Vec;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


global size_of usize == 8;

pub const PID_MAX_MIN: u32 = 301;
pub const PID_MAX_MAX: u32 = 4_194_304;
pub const DROP_CACHES_MAX: u32 = 4;
pub const PERF_PARANOID_MIN: i32 = -1;
pub const PERF_PARANOID_MAX: i32 = 4;
pub const PIPE_MAX_SIZE_MIN: u32 = 4096;
pub const LEASE_BREAK_TIME_MAX: u32 = 86400;
pub const MIN_FREE_KB_MIN: u64 = 128;
pub const MIN_FREE_KB_MAX: u64 = 262_144;
pub const MTU_MIN: u32 = 68;
pub const MTU_MAX: u32 = 65536;
pub const CORE_PATTERN_MAX_LEN: usize = 127;
pub const UTS_SYSCTL_MAX_LEN: usize = 64;
pub const DEFLATE_MAX_STORED_BLOCK: usize = 65535;

pub open spec fn spec_u16_le(b0: u8, b1: u8) -> u16 {
    (b0 as u16) | ((b1 as u16) << 8)
}

pub open spec fn spec_u32_le(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

pub fn fdt_total_size(hdr: &[u8]) -> (res: Option<usize>)
    requires hdr.len() >= 40,
    ensures
        match res {
            Some(sz) => {
                &&& hdr@[0] == 0xd0u8 && hdr@[1] == 0x0du8 && hdr@[2] == 0xfeu8 && hdr@[3] == 0xedu8
                &&& sz >= 40
            }
            None => true,
        },
{
    if hdr[0] != 0xd0u8 || hdr[1] != 0x0du8 || hdr[2] != 0xfeu8 || hdr[3] != 0xedu8 {
        return None;
    }
    let total = ((hdr[4] as u32) << 24u32)
        | ((hdr[5] as u32) << 16u32)
        | ((hdr[6] as u32) << 8u32)
        | (hdr[7] as u32);
    let sz = total as usize;
    if sz < 40 {
        None
    } else {
        Some(sz)
    }
}

pub fn valid_initrd_span(s: u64, e: u64) -> (res: Option<usize>)
    ensures
        match res {
            Some(len) => e >= s && (e - s) <= usize::MAX as u64 && len == (e - s) as usize,
            None => e < s || (e - s) > usize::MAX as u64,
        },
{
    if e < s || (e - s) > usize::MAX as u64 {
        None
    } else {
        Some((e - s) as usize)
    }
}

pub fn validate_pid_max(x: u32) -> (ok: bool)
    ensures ok <==> (PID_MAX_MIN <= x && x <= PID_MAX_MAX),
{
    x >= PID_MAX_MIN && x <= PID_MAX_MAX
}

pub fn validate_drop_caches(x: u32) -> (ok: bool)
    ensures ok <==> x <= DROP_CACHES_MAX,
{
    x <= DROP_CACHES_MAX
}

pub fn validate_perf_event_paranoid(x: i32) -> (ok: bool)
    ensures ok <==> (PERF_PARANOID_MIN <= x && x <= PERF_PARANOID_MAX),
{
    x >= PERF_PARANOID_MIN && x <= PERF_PARANOID_MAX
}

pub fn validate_pipe_max_size(x: u32) -> (ok: bool)
    ensures ok <==> x >= PIPE_MAX_SIZE_MIN,
{
    x >= PIPE_MAX_SIZE_MIN
}

pub fn validate_lease_break_time(x: u32) -> (ok: bool)
    ensures ok <==> x <= LEASE_BREAK_TIME_MAX,
{
    x <= LEASE_BREAK_TIME_MAX
}

/// fs.nr_open's range: sysctl_nr_open_min (BITS_PER_LONG) to
/// sysctl_nr_open_max.
pub const NR_OPEN_SYSCTL_MIN: u32 = 64;
pub const NR_OPEN_SYSCTL_MAX: u32 = 2_147_483_584;

pub fn validate_nr_open(x: u32) -> (ok: bool)
    ensures ok <==> (NR_OPEN_SYSCTL_MIN <= x && x <= NR_OPEN_SYSCTL_MAX),
{
    NR_OPEN_SYSCTL_MIN <= x && x <= NR_OPEN_SYSCTL_MAX
}

pub fn validate_u32_max(x: u32, max: u32) -> (ok: bool)
    ensures ok <==> x <= max,
{
    x <= max
}

pub fn validate_mtu(m: u32) -> (ok: bool)
    ensures ok <==> (MTU_MIN <= m && m <= MTU_MAX),
{
    m >= MTU_MIN && m <= MTU_MAX
}

pub fn validate_nonneg_i32(x: i32) -> (res: Option<u32>)
    ensures
        match res {
            Some(v) => x >= 0 && v as i32 == x,
            None => x < 0,
        },
{
    if x < 0 {
        None
    } else {
        Some(x as u32)
    }
}

pub fn validate_uts_sysctl_len(len: usize) -> (ok: bool)
    ensures ok <==> len <= UTS_SYSCTL_MAX_LEN,
{
    len <= UTS_SYSCTL_MAX_LEN
}

pub fn validate_core_pattern_len(len: usize) -> (ok: bool)
    ensures ok <==> len <= CORE_PATTERN_MAX_LEN,
{
    len <= CORE_PATTERN_MAX_LEN
}

pub fn calc_min_free_kbytes(total_kb: usize) -> (res: u64)
    ensures MIN_FREE_KB_MIN <= res && res <= MIN_FREE_KB_MAX,
{
    let kb64 = total_kb as u64;
    let max_kb = 4_294_967_296u64; // 262144^2 / 16
    if kb64 >= max_kb {
        return MIN_FREE_KB_MAX;
    }
    let n = kb64 * 16u64;
    let mut r: u64 = 0;
    while r < MIN_FREE_KB_MAX
        invariant
            0 <= r <= MIN_FREE_KB_MAX,
            r * r <= n,
        decreases MIN_FREE_KB_MAX - r,
    {
        let next = r + 1;
        proof {
            assert(next <= 262_144u64);
            assert(next * next <= 262_144u64 * 262_144u64) by (nonlinear_arith)
                requires next <= 262_144u64;
        }
        if next * next > n {
            break;
        }
        r = next;
    }
    if r < MIN_FREE_KB_MIN {
        MIN_FREE_KB_MIN
    } else {
        r
    }
}

fn push_u16_le(o: &mut Vec<u8>, v: u16)
    ensures
        final(o)@.len() == old(o)@.len() + 2,
        forall|i: int| 0 <= i < old(o)@.len() ==> #[trigger] final(o)@[i] == old(o)@[i],
        final(o)@[old(o)@.len() as int] == (v & 0xffu16) as u8,
        final(o)@[old(o)@.len() as int + 1] == (v >> 8u16) as u8,
        spec_u16_le(final(o)@[old(o)@.len() as int], final(o)@[old(o)@.len() as int + 1]) == v,
{
    let b0 = (v & 0xffu16) as u8;
    let b1 = (v >> 8u16) as u8;
    o.push(b0);
    o.push(b1);
    proof {
        assert(spec_u16_le(b0, b1) == v) by (bit_vector)
            requires
                b0 == ((v & 0xffu16) as u8),
                b1 == ((v >> 8u16) as u8);
    }
}

fn push_u32_le(o: &mut Vec<u8>, v: u32)
    ensures
        final(o)@.len() == old(o)@.len() + 4,
        forall|i: int| 0 <= i < old(o)@.len() ==> #[trigger] final(o)@[i] == old(o)@[i],
        spec_u32_le(
            final(o)@[old(o)@.len() as int],
            final(o)@[old(o)@.len() as int + 1],
            final(o)@[old(o)@.len() as int + 2],
            final(o)@[old(o)@.len() as int + 3],
        ) == v,
{
    let b0 = (v & 0xffu32) as u8;
    let b1 = ((v >> 8u32) & 0xffu32) as u8;
    let b2 = ((v >> 16u32) & 0xffu32) as u8;
    let b3 = (v >> 24u32) as u8;
    o.push(b0);
    o.push(b1);
    o.push(b2);
    o.push(b3);
    proof {
        assert(spec_u32_le(b0, b1, b2, b3) == v) by (bit_vector)
            requires
                b0 == ((v & 0xffu32) as u8),
                b1 == (((v >> 8u32) & 0xffu32) as u8),
                b2 == (((v >> 16u32) & 0xffu32) as u8),
                b3 == ((v >> 24u32) as u8);
    }
}

pub open spec fn spec_gzip_header_ok(o: Seq<u8>) -> bool {
    &&& o.len() >= 23
    &&& o[0] == 0x1fu8
    &&& o[1] == 0x8bu8
    &&& o[2] == 8u8
    &&& o[3] == 0u8
    &&& o[4] == 0u8 && o[5] == 0u8 && o[6] == 0u8 && o[7] == 0u8
    &&& o[8] == 0u8 && o[9] == 3u8
}

/// gzip of `data` with stored (uncompressed) deflate blocks: a valid
/// /proc/config.gz without a compressor in the kernel.
pub fn gzip_stored(data: &[u8]) -> (o: Vec<u8>)
    ensures
        spec_gzip_header_ok(o@),
        o@.len() >= data@.len() + 23,
        ({
            let t = (o@.len() - 8) as int;
            &&& spec_u32_le(o@[t], o@[t + 1], o@[t + 2], o@[t + 3]) == vfs::gzip::spec_crc32(0, data@)
            &&& spec_u32_le(o@[t + 4], o@[t + 5], o@[t + 6], o@[t + 7]) == ((data@.len() % 0x1_0000_0000nat) as u32)
        }),
        data@.len() == 0 ==> (
            o@.len() == 23
            && o@[10] == 1u8 && o@[11] == 0u8 && o@[12] == 0u8 && o@[13] == 0xffu8 && o@[14] == 0xffu8
        ),
{
    let crc = vfs::gzip::crc32(0, data);
    let mut o: Vec<u8> = Vec::new();
    o.push(0x1fu8);
    o.push(0x8bu8);
    o.push(8u8);
    o.push(0u8);
    o.push(0u8);
    o.push(0u8);
    o.push(0u8);
    o.push(0u8);
    o.push(0u8);
    o.push(3u8);
    if data.len() == 0 {
        o.push(1u8);
        push_u16_le(&mut o, 0u16);
        push_u16_le(&mut o, 0xffffu16);
        proof {
            assert(((0u16 & 0xffu16) as u8) == 0u8 && ((0u16 >> 8u16) as u8) == 0u8) by (bit_vector);
            assert(((0xffffu16 & 0xffu16) as u8) == 0xffu8 && ((0xffffu16 >> 8u16) as u8) == 0xffu8) by (bit_vector);
            assert(o@[10] == 1u8 && o@[11] == 0u8 && o@[12] == 0u8 && o@[13] == 0xffu8 && o@[14] == 0xffu8);
        }
    } else {
        let mut off: usize = 0;
        while off < data.len()
            invariant
                0 <= off <= data.len(),
                o@.len() >= 10 + off,
                off == 0 ==> o@.len() == 10,
                off > 0 ==> o@.len() >= 15 + off,
                o@[0] == 0x1fu8 && o@[1] == 0x8bu8 && o@[2] == 8u8 && o@[3] == 0u8,
                o@[4] == 0u8 && o@[5] == 0u8 && o@[6] == 0u8 && o@[7] == 0u8,
                o@[8] == 0u8 && o@[9] == 3u8,
            decreases data.len() - off,
        {
            let rem = data.len() - off;
            let chunk_len = if rem <= DEFLATE_MAX_STORED_BLOCK { rem } else { DEFLATE_MAX_STORED_BLOCK };
            let end = off + chunk_len;
            let is_last: u8 = if end == data.len() { 1u8 } else { 0u8 };
            o.push(is_last);
            let n = chunk_len as u16;
            let nlen = !n;
            proof {
                assert((n ^ nlen) == 0xffffu16) by (bit_vector)
                    requires nlen == !n;
            }
            push_u16_le(&mut o, n);
            push_u16_le(&mut o, nlen);
            let mut j = off;
            while j < end
                invariant
                    off <= j <= end <= data.len(),
                    chunk_len == end - off,
                    o@.len() >= 15 + j,
                    o@[0] == 0x1fu8 && o@[1] == 0x8bu8 && o@[2] == 8u8 && o@[3] == 0u8,
                    o@[4] == 0u8 && o@[5] == 0u8 && o@[6] == 0u8 && o@[7] == 0u8,
                    o@[8] == 0u8 && o@[9] == 3u8,
                decreases end - j,
            {
                o.push(data[j]);
                j = j + 1;
            }
            off = end;
        }
    }
    let isize_lo = (data.len() % 0x1_0000_0000usize) as u32;
    push_u32_le(&mut o, crc);
    push_u32_le(&mut o, isize_lo);
    proof {
        if data@.len() == 0 {
            assert(o@[10] == 1u8 && o@[11] == 0u8 && o@[12] == 0u8 && o@[13] == 0xffu8 && o@[14] == 0xffu8);
        }
    }
    o
}

struct DeflateOut {
    buf: Vec<u8>,
    bitbuf: u32,
    bits: u32,
}

impl DeflateOut {
    spec fn wf(&self) -> bool {
        self.bits < 8u32
        && self.buf@.len() >= 10
        && self.buf@[0] == 0x1fu8
        && self.buf@[1] == 0x8bu8
        && self.buf@[2] == 8u8
        && self.buf@[9] == 3u8
    }

    fn push_bits(&mut self, v: u32, n: u32)
        requires
            old(self).wf(),
            n <= 16u32,
        ensures
            final(self).wf(),
    {
        let mut i: u32 = 0;
        while i < n
            invariant
                0u32 <= i <= n,
                n <= 16u32,
                self.wf(),
            decreases n - i,
        {
            let b = (v >> i) & 1u32;
            if b != 0u32 {
                let mask: u32 = 1u32 << self.bits;
                self.bitbuf = self.bitbuf | mask;
            }
            self.bits += 1u32;
            if self.bits == 8u32 {
                let byte = (self.bitbuf % 256u32) as u8;
                self.buf.push(byte);
                self.bitbuf = 0u32;
                self.bits = 0u32;
            }
            i += 1u32;
        }
    }

    fn push_huff_msb(&mut self, code: u32, nbits: u32)
        requires
            old(self).wf(),
            1u32 <= nbits <= 16u32,
        ensures
            final(self).wf(),
    {
        let mut i: u32 = 0;
        while i < nbits
            invariant
                0u32 <= i <= nbits,
                1u32 <= nbits <= 16u32,
                self.wf(),
            decreases nbits - i,
        {
            let shift = nbits - 1u32 - i;
            let b = (code >> shift) & 1u32;
            self.push_bits(b, 1u32);
            i += 1u32;
        }
    }

    fn emit_lit(&mut self, sym: u8)
        requires old(self).wf(),
        ensures final(self).wf(),
    {
        if sym <= 143u8 {
            self.push_huff_msb(0x30u32 + (sym as u32), 8u32);
        } else {
            self.push_huff_msb(0x190u32 + ((sym as u32) - 144u32), 9u32);
        }
    }

    fn emit_match(&mut self, len: usize, dist: usize)
        requires
            old(self).wf(),
            3usize <= len && len <= 258usize,
            1usize <= dist && dist <= 32768usize,
        ensures
            final(self).wf(),
    {
        let (lcode, lbits, lval): (u32, u32, u32) = if len <= 10usize {
            (254u32 + len as u32, 0u32, 0u32)
        } else if len <= 18usize {
            let d = (len - 11usize) as u32;
            (265u32 + (d / 2u32), 1u32, d % 2u32)
        } else if len <= 34usize {
            let d = (len - 19usize) as u32;
            (269u32 + (d / 4u32), 2u32, d % 4u32)
        } else if len <= 66usize {
            let d = (len - 35usize) as u32;
            (273u32 + (d / 8u32), 3u32, d % 8u32)
        } else if len <= 130usize {
            let d = (len - 67usize) as u32;
            (277u32 + (d / 16u32), 4u32, d % 16u32)
        } else if len <= 257usize {
            let d = (len - 131usize) as u32;
            (281u32 + (d / 32u32), 5u32, d % 32u32)
        } else {
            (285u32, 0u32, 0u32)
        };
        if lcode <= 279u32 {
            self.push_huff_msb(lcode - 256u32, 7u32);
        } else {
            self.push_huff_msb(0xc0u32 + (lcode - 280u32), 8u32);
        }
        if lbits > 0u32 {
            self.push_bits(lval, lbits);
        }

        let dm1 = (dist - 1usize) as u32;
        if dm1 < 4u32 {
            self.push_huff_msb(dm1, 5u32);
        } else {
            let mut msb: u32 = 2u32;
            let mut pow: u32 = 4u32;
            while msb < 14u32 && pow * 2u32 <= dm1
                invariant
                    2u32 <= msb <= 14u32,
                    4u32 <= pow <= dm1,
                    dm1 <= 32767u32,
                decreases 14u32 - msb,
            {
                msb += 1u32;
                pow *= 2u32;
            }
            let ebits = msb - 1u32;
            let half_pow = pow / 2u32;
            let second_bit = (dm1 / half_pow) % 2u32;
            let dcode = ebits * 2u32 + 2u32 + second_bit;
            let dval = dm1 % half_pow;
            self.push_huff_msb(dcode, 5u32);
            self.push_bits(dval, ebits);
        }
    }
}

fn deflate_hash3(b: &[u8], i: usize) -> (h: usize)
    requires i + 3 <= b@.len(),
    ensures h < 512usize,
{
    let v: u32 = (b[i] as u32) | ((b[i + 1] as u32) << 8u32) | ((b[i + 2] as u32) << 16u32);
    let prod = v.wrapping_mul(2654435761u32);
    let h = ((prod >> 23u32) & 511u32) as usize;
    proof {
        assert((((prod >> 23u32) & 511u32) as usize) < 512usize) by (bit_vector);
    }
    h
}

pub open spec fn spec_gzip_deflate_ok(o: Seq<u8>) -> bool {
    &&& o.len() >= 20
    &&& o[0] == 0x1fu8
    &&& o[1] == 0x8bu8
    &&& o[2] == 8u8
    &&& o[9] == 3u8
}

/// Real RFC 1951 compressed Deflate (LZ77 + Fixed Huffman) wrapped in gzip framing.
pub fn gzip_deflate(data: &[u8]) -> (o: Vec<u8>)
    ensures
        spec_gzip_deflate_ok(o@),
{
    if data.len() == 0 {
        return gzip_stored(data);
    }
    let crc = vfs::gzip::crc32(0, data);
    let mut hdr: Vec<u8> = Vec::new();
    hdr.push(0x1fu8);
    hdr.push(0x8bu8);
    hdr.push(8u8);
    hdr.push(0u8);
    hdr.push(0u8);
    hdr.push(0u8);
    hdr.push(0u8);
    hdr.push(0u8);
    hdr.push(0u8);
    hdr.push(3u8);
    let mut dw = DeflateOut { buf: hdr, bitbuf: 0u32, bits: 0u32 };
    // BFINAL=1, BTYPE=01 (Fixed Huffman) => LSB-first bits: 1, 1, 0 = 0b011
    dw.push_bits(3u32, 3u32);

    let mut htab: Vec<usize> = Vec::with_capacity(512);
    let mut hi: usize = 0;
    while hi < 512
        invariant
            0 <= hi <= 512usize,
            htab@.len() == hi as int,
            dw.wf(),
        decreases 512usize - hi,
    {
        htab.push(usize::MAX);
        hi += 1;
    }

    let mut pos: usize = 0;
    while pos < data.len()
        invariant
            0 <= pos <= data@.len(),
            htab@.len() == 512,
            dw.wf(),
        decreases data@.len() - pos,
    {
        let mut did_match = false;
        if data.len() - pos >= 3 {
            let h = deflate_hash3(data, pos);
            let prev = htab[h];
            vfs::vops::vec_set(&mut htab, h, pos);
            if prev < pos && (pos - prev) <= 32768usize && data.len() - prev >= 3usize
                && data[prev] == data[pos]
                && data[prev + 1] == data[pos + 1]
                && data[prev + 2] == data[pos + 2]
            {
                let rem = data.len() - pos;
                let max_ml = if rem < 258usize { rem } else { 258usize };
                let mut ml: usize = 3;
                while ml < max_ml && data[prev + ml] == data[pos + ml]
                    invariant
                        3usize <= ml <= max_ml,
                        pos + max_ml <= data.len(),
                        prev < pos,
                    decreases max_ml - ml,
                {
                    ml += 1;
                }
                let dist = pos - prev;
                dw.emit_match(ml, dist);
                pos += ml;
                did_match = true;
            }
        }
        if !did_match {
            dw.emit_lit(data[pos]);
            pos += 1;
        }
    }
    dw.push_huff_msb(0u32, 7u32); // EOB (256)
    if dw.bits > 0u32 {
        let last_b = (dw.bitbuf % 256u32) as u8;
        dw.buf.push(last_b);
    }
    let mut o = dw.buf;
    if o.len() < 12 {
        while o.len() < 12
            invariant
                10usize <= o@.len() <= 12usize,
                o@[0] == 0x1fu8 && o@[1] == 0x8bu8 && o@[2] == 8u8 && o@[9] == 3u8,
            decreases 12usize - o@.len(),
        {
            o.push(0u8);
        }
    }
    let isize_lo = (data.len() % 0x1_0000_0000usize) as u32;
    push_u32_le(&mut o, crc);
    push_u32_le(&mut o, isize_lo);
    o
}

/// Converts UNIX epoch seconds to UTC `(year, month 1..=12, day 1..=31, hour, minute, second)`.
pub fn rtc_format_ymdhms(epoch: u64) -> (u64, u64, u64, u64, u64, u64) {
    let secs_in_day = epoch % 86400u64;
    let hour = secs_in_day / 3600u64;
    let min = (secs_in_day % 3600u64) / 60u64;
    let sec = secs_in_day % 60u64;
    let max_days = epoch / 86400u64;
    let mut days = max_days;
    let mut year: u64 = 1970u64;
    while days >= (if (year % 4u64 == 0u64 && year % 100u64 != 0u64) || (year % 400u64 == 0u64) { 366u64 } else { 365u64 })
        invariant
            year >= 1970u64,
            ((year as int) - 1970) * 365 + (days as int) <= (max_days as int),
            max_days == epoch / 86400u64,
        decreases days,
    {
        let is_leap = (year % 4u64 == 0u64 && year % 100u64 != 0u64) || (year % 400u64 == 0u64);
        let yd: u64 = if is_leap { 366u64 } else { 365u64 };
        days -= yd;
        year += 1u64;
    }
    let is_leap = (year % 4u64 == 0u64 && year % 100u64 != 0u64) || (year % 400u64 == 0u64);
    let mut mon: u64 = 1u64;
    while mon < 12u64
        invariant
            1u64 <= mon <= 12u64,
            days < 366u64,
        decreases 12u64 - mon,
    {
        let md: u64 = if mon == 1u64 || mon == 3u64 || mon == 5u64 || mon == 7u64 || mon == 8u64 || mon == 10u64 || mon == 12u64 {
            31u64
        } else if mon == 2u64 {
            if is_leap { 29u64 } else { 28u64 }
        } else {
            30u64
        };
        if days < md {
            break;
        }
        days -= md;
        mon += 1u64;
    }
    (year, mon, days + 1u64, hour, min, sec)
}

pub fn format_virtio_features(bits: u64) -> (out: Vec<u8>)
    ensures out@.len() == 65,
{
    let mut v: Vec<u8> = Vec::with_capacity(65);
    let mut i: u64 = 0;
    while i < 64u64
        invariant
            0u64 <= i <= 64u64,
            v@.len() == i as int,
        decreases 64u64 - i,
    {
        if ((bits >> i) & 1u64) != 0u64 {
            v.push(b'1');
        } else {
            v.push(b'0');
        }
        i += 1u64;
    }
    v.push(b'\n');
    v
}

pub fn u64_div_ceil(a: u64, b: u64) -> u64 {
    if a == 0 || b == 0 {
        0
    } else {
        (a - 1) / b + 1
    }
}

pub fn bytes_slice_to_string_lossy(b: &[u8]) -> String {
    if vfs::vops::is_valid_utf8(b) {
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) {
            return s;
        }
    }
    let mut out = String::new();
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let b0 = b[i];
        if b0 < 0x80u8 {
            out.push(b0 as char);
            i += 1;
        } else if b0 >= 0xc2u8 && b0 < 0xe0u8 && n - i >= 2 && (b[i + 1] & 0xc0u8) == 0x80u8 {
            match vfs::vops::bytes_slice_to_utf8_string(&b[i..i + 2]) {
                Ok(s) => out.push_str(s.as_str()),
                Err(_) => out.push_str("\u{FFFD}"),
            }
            i += 2;
        } else if b0 >= 0xe0u8
            && b0 < 0xf0u8
            && n - i >= 3
            && (b[i + 1] & 0xc0u8) == 0x80u8
            && (b[i + 2] & 0xc0u8) == 0x80u8
            && !(b0 == 0xe0u8 && b[i + 1] < 0xa0u8)
            && !(b0 == 0xedu8 && b[i + 1] >= 0xa0u8)
        {
            match vfs::vops::bytes_slice_to_utf8_string(&b[i..i + 3]) {
                Ok(s) => out.push_str(s.as_str()),
                Err(_) => out.push_str("\u{FFFD}"),
            }
            i += 3;
        } else if b0 >= 0xf0u8
            && b0 < 0xf5u8
            && n - i >= 4
            && (b[i + 1] & 0xc0u8) == 0x80u8
            && (b[i + 2] & 0xc0u8) == 0x80u8
            && (b[i + 3] & 0xc0u8) == 0x80u8
            && !(b0 == 0xf0u8 && b[i + 1] < 0x90u8)
            && !(b0 == 0xf4u8 && b[i + 1] > 0x8fu8)
        {
            match vfs::vops::bytes_slice_to_utf8_string(&b[i..i + 4]) {
                Ok(s) => out.push_str(s.as_str()),
                Err(_) => out.push_str("\u{FFFD}"),
            }
            i += 4;
        } else {
            out.push_str("\u{FFFD}");
            i += 1;
        }
    }
    out
}

pub fn bytes_to_trimmed_utf8(b: &[u8]) -> vfs::Result<String> {
    if !vfs::vops::is_valid_utf8(b) {
        return Err(vfs::errno::EINVAL);
    }
    let t = vfs::vops::bytes_trim(b);
    vfs::vops::bytes_slice_to_utf8_string(t)
}

pub fn trim_crlf_bytes(b: &[u8]) -> vfs::Result<String> {
    if !vfs::vops::is_valid_utf8(b) {
        return Err(vfs::errno::EINVAL);
    }
    let mut end = b.len();
    while end > 0 && (b[end - 1] == b'\r' || b[end - 1] == b'\n')
        invariant 0 <= end <= b@.len(),
        decreases end,
    {
        end -= 1;
    }
    vfs::vops::bytes_slice_to_utf8_string(&b[..end])
}

pub fn parse_trimmed_u64(b: &[u8]) -> vfs::Result<u64> {
    let s = bytes_to_trimmed_utf8(b)?;
    match vfs::vops::parse_u64_dec(s.as_str().as_bytes()) {
        Some(v) => Ok(v),
        None => Err(vfs::errno::EINVAL),
    }
}

pub fn parse_trimmed_u32(b: &[u8]) -> vfs::Result<u32> {
    let v = parse_trimmed_u64(b)?;
    if v > (u32::MAX as u64) {
        Err(vfs::errno::EINVAL)
    } else {
        Ok(v as u32)
    }
}

pub fn parse_trimmed_i32(b: &[u8]) -> vfs::Result<i32> {
    let s = bytes_to_trimmed_utf8(b)?;
    match vfs::vops::parse_i64_dec(s.as_str().as_bytes()) {
        Some(v) => {
            if v < (i32::MIN as i64) || v > (i32::MAX as i64) {
                Err(vfs::errno::EINVAL)
            } else {
                Ok(v as i32)
            }
        }
        None => Err(vfs::errno::EINVAL),
    }
}

pub fn parse_str_u32(s: &str) -> Option<u32> {
    match vfs::vops::parse_u64_dec(s.as_bytes()) {
        Some(v) if v <= (u32::MAX as u64) => Some(v as u32),
        _ => None,
    }
}

pub fn parse_uevent_action(b: &[u8]) -> String {
    match bytes_to_trimmed_utf8(b) {
        Ok(s) => {
            if s.is_empty() {
                String::from("change")
            } else {
                s
            }
        }
        Err(_) => String::from("change"),
    }
}

fn bytes_find_byte(b: &[u8], ch: u8) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < b@.len(),
{
    let mut i: usize = 0;
    let n = b.len();
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        if b[i] == ch {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn bytes_rfind_byte(b: &[u8], ch: u8) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < b@.len(),
{
    let mut i = b.len();
    while i > 0
        invariant 0 <= i <= b@.len(),
        decreases i,
    {
        i -= 1;
        if b[i] == ch {
            return Some(i);
        }
    }
    None
}

fn bytes_contains(hay: &[u8], needle: &[u8]) -> bool {
    let hl = hay.len();
    let nl = needle.len();
    if nl == 0 {
        return true;
    }
    if nl > hl {
        return false;
    }
    let limit = hl - nl;
    let mut i: usize = 0;
    while i <= limit
        invariant
            hl == hay@.len(),
            nl == needle@.len(),
            limit == hl - nl,
            0 <= i <= limit + 1,
        decreases (limit + 1) - i,
    {
        if vfs::vops::bytes_eq(&hay[i..i + nl], needle) {
            return true;
        }
        i += 1;
    }
    false
}

pub fn str_contains(s: &str, sub: &str) -> bool {
    bytes_contains(s.as_bytes(), sub.as_bytes())
}

pub fn str_sub_string(b: &[u8], start: usize, end: usize) -> String
    requires start <= end && end <= b@.len(),
{
    bytes_slice_to_string_lossy(&b[start..end])
}

pub fn str_strip_prefix(s: &str, pfx: &str) -> Option<String> {
    let sb = s.as_bytes();
    let pb = pfx.as_bytes();
    if vfs::vops::bytes_starts_with(sb, pb) {
        Some(str_sub_string(sb, pb.len(), sb.len()))
    } else {
        None
    }
}

pub fn str_strip_suffix(s: &str, sfx: &str) -> Option<String> {
    let sb = s.as_bytes();
    let xb = sfx.as_bytes();
    if vfs::vops::bytes_ends_with(sb, xb) {
        Some(str_sub_string(sb, 0, sb.len() - xb.len()))
    } else {
        None
    }
}

pub fn str_split_once_byte(s: &str, ch: u8) -> Option<(String, String)> {
    let sb = s.as_bytes();
    let slen = sb.len();
    match bytes_find_byte(sb, ch) {
        Some(idx) => Some((
            str_sub_string(sb, 0, idx),
            str_sub_string(sb, idx + 1, slen),
        )),
        None => None,
    }
}

pub fn str_split_byte(s: &str, ch: u8) -> (out: Vec<String>)
    ensures
        out@.len() >= 1usize,
{
    let sb = s.as_bytes();
    let mut out: Vec<String> = Vec::new();
    let mut start: usize = 0;
    let mut i: usize = 0;
    let n = sb.len();
    while i < n
        invariant
            n == sb@.len(),
            n <= usize::MAX,
            0 <= start <= i <= n,
        decreases n - i,
    {
        if sb[i] == ch {
            out.push(str_sub_string(sb, start, i));
            start = i + 1;
        }
        i += 1;
    }
    out.push(str_sub_string(sb, start, n));
    out
}

pub fn str_last_slash_seg(s: &str) -> String {
    let sb = s.as_bytes();
    let slen = sb.len();
    match bytes_rfind_byte(sb, b'/') {
        Some(idx) => str_sub_string(sb, idx + 1, slen),
        None => String::from(s),
    }
}

pub fn fmt_u64(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s
}

pub fn fmt_u64_nl(v: u64) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

pub fn fmt_i32_nl(v: i32) -> String {
    let mut s = String::new();
    vfs::vops::push_dec_i64(&mut s, v as i64);
    s.push('\n');
    s
}

pub fn fmt_str_nl(v: &str) -> String {
    let mut s = String::from(v);
    s.push('\n');
    s
}

pub fn fmt_concat2(a: &str, b: &str) -> String {
    let mut s = String::from(a);
    s.push_str(b);
    s
}

pub fn fmt_concat3(a: &str, b: &str, c: &str) -> String {
    let mut s = String::from(a);
    s.push_str(b);
    s.push_str(c);
    s
}

pub fn fmt_concat4(a: &str, b: &str, c: &str, d: &str) -> String {
    let mut s = String::from(a);
    s.push_str(b);
    s.push_str(c);
    s.push_str(d);
    s
}

pub fn fmt_path2(a: &str, b: &str) -> String {
    fmt_concat3(a, "/", b)
}

pub fn fmt_prefix_u64(pfx: &str, v: u64) -> String {
    let mut s = String::from(pfx);
    vfs::vops::push_dec_u64(&mut s, v);
    s
}

pub fn fmt_hex_width_nl(v: u64, width: usize, upper: bool) -> String {
    let mut s = String::new();
    vfs::vops::push_hex_u64_padded(&mut s, v, width, upper);
    s.push('\n');
    s
}

pub fn fmt_0x_hex_width_nl(v: u64, width: usize, upper: bool) -> String {
    let mut s = String::from("0x");
    vfs::vops::push_hex_u64_padded(&mut s, v, width, upper);
    s.push('\n');
    s
}

pub fn fmt_0x_hex_nl(v: u64) -> String {
    let mut s = String::from("0x");
    vfs::vops::push_hex_u64(&mut s, v);
    s.push('\n');
    s
}

pub fn fmt_uuid_nl(b: [u8; 16]) -> String {
    let mut s = String::new();
    let mut i: usize = 0;
    while i < 16
        invariant 0 <= i <= 16usize,
        decreases 16usize - i,
    {
        if i == 4 || i == 6 || i == 8 || i == 10 {
            s.push('-');
        }
        vfs::vops::push_hex_u64_padded(&mut s, b[i] as u64, 2, false);
        i += 1;
    }
    s.push('\n');
    s
}

pub fn fmt_mac_nl(m: [u8; 6]) -> String {
    let mut s = String::new();
    vfs::vops::push_mac(&mut s, m);
    s.push('\n');
    s
}


} // verus!
