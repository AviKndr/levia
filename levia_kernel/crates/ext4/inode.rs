// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Inode raw representation, checksums, timestamps, block cache, and inode I/O.

use alloc::vec;
use alloc::vec::Vec;
use crate::crc32c::{crc32c, crc32c_u32_le, crc32c_zeros};
use crate::raw::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- Inode raw representation -------------------------------------------------

#[derive(Clone)]
pub(crate) struct Inode {
    pub(crate) ino: u32,
    pub(crate) raw: Vec<u8>,
}

impl Inode {
    pub(crate) open spec fn valid(&self) -> bool {
        self.raw@.len() >= GOOD_OLD_INODE_SIZE
    }

    pub(crate) fn mode(&self) -> (m: u16)
        requires self.valid(),
        ensures m == spec_le16(self.raw@, I_MODE as int),
    {
        le16(self.raw.as_slice(), I_MODE)
    }

    pub(crate) fn flags(&self) -> (f: u32)
        requires self.valid(),
        ensures f == spec_le32(self.raw@, I_FLAGS as int),
    {
        le32(self.raw.as_slice(), I_FLAGS)
    }

    pub(crate) fn size(&self) -> (s: u64)
        requires self.valid(),
    {
        (le32(self.raw.as_slice(), I_SIZE_LO) as u64)
            | ((le32(self.raw.as_slice(), I_SIZE_HI) as u64) << 32u64)
    }

    pub(crate) fn set_size(&mut self, s: u64)
        requires old(self).valid(),
        ensures
            final(self).ino == old(self).ino,
            final(self).raw@.len() == old(self).raw@.len(),
    {
        proof {
            assert((s & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((s >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64)
                by (bit_vector);
        }
        let lo = (s & 0xffff_ffffu64) as u32;
        let hi = ((s >> 32u64) & 0xffff_ffffu64) as u32;
        put_le32(self.raw.as_mut_slice(), I_SIZE_LO, lo);
        put_le32(self.raw.as_mut_slice(), I_SIZE_HI, hi);
    }

    pub(crate) fn links(&self) -> (l: u16)
        requires self.valid(),
    {
        le16(self.raw.as_slice(), I_LINKS)
    }

    pub(crate) fn is_dir(&self) -> (d: bool)
        requires self.valid(),
    {
        (self.mode() & S_IFMT) == S_IFDIR
    }

    pub(crate) fn generation(&self) -> (g: u32)
        requires self.valid(),
    {
        le32(self.raw.as_slice(), I_GENERATION)
    }

    pub(crate) fn blocks512(&self) -> (b: u64)
        requires self.valid(),
        ensures b <= 0xffff_ffff_ffffu64,
    {
        let lo = le32(self.raw.as_slice(), I_BLOCKS_LO) as u64;
        let hi = le16(self.raw.as_slice(), I_BLOCKS_HI) as u64;
        let res = lo | (hi << 32u64);
        proof {
            assert((lo <= 0xffff_ffffu64 && hi <= 0xffffu64) ==> ((lo | (hi << 32u64)) <= 0xffff_ffff_ffffu64))
                by (bit_vector);
        }
        res
    }

    pub(crate) fn set_blocks512(&mut self, b: u64)
        requires old(self).valid(),
        ensures
            final(self).ino == old(self).ino,
            final(self).raw@.len() == old(self).raw@.len(),
    {
        proof {
            assert((b & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((b >> 32u64) & 0xffffu64) <= 0xffffu64)
                by (bit_vector);
        }
        let lo = (b & 0xffff_ffffu64) as u32;
        let hi = ((b >> 32u64) & 0xffffu64) as u16;
        put_le32(self.raw.as_mut_slice(), I_BLOCKS_LO, lo);
        put_le16(self.raw.as_mut_slice(), I_BLOCKS_HI, hi);
    }

    pub(crate) fn root(&self) -> (r: &[u8])
        requires self.valid(),
        ensures
            r@.len() == 60,
            r@ == self.raw@.subrange(I_BLOCK as int, (I_BLOCK + 60) as int),
    {
        &self.raw.as_slice()[I_BLOCK..I_BLOCK + 60]
    }

    pub(crate) fn clone_inode(&self) -> (out: Inode)
        ensures
            out.ino == self.ino,
            out.raw@ == self.raw@,
            self.valid() ==> out.valid(),
    {
        Inode { ino: self.ino, raw: slice_to_vec(self.raw.as_slice()) }
    }

    pub(crate) fn copy_to_root(&mut self, src: &[u8])
        requires
            old(self).valid(),
            src@.len() == 60,
        ensures
            final(self).ino == old(self).ino,
            final(self).raw@.len() == old(self).raw@.len(),
    {
        let mut i: usize = 0;
        while i < 60
            invariant
                0 <= i <= 60,
                src@.len() == 60,
                self.raw@.len() == old(self).raw@.len(),
                self.raw@.len() >= GOOD_OLD_INODE_SIZE,
            decreases 60 - i,
        {
            self.raw[I_BLOCK + i] = src[i];
            i += 1;
        }
    }

    pub(crate) fn uses_extents(&self) -> (u: bool)
        requires self.valid(),
    {
        (self.flags() & IFLAG_EXTENTS) != 0
    }

    pub(crate) fn has_csum_hi(&self, inode_size: usize) -> (ok: bool)
        requires
            self.valid(),
            inode_size == GOOD_OLD_INODE_SIZE || inode_size >= 256,
            self.raw@.len() >= inode_size,
        ensures
            ok ==> inode_size > GOOD_OLD_INODE_SIZE,
    {
        inode_size > GOOD_OLD_INODE_SIZE && (le16(self.raw.as_slice(), I_EXTRA_ISIZE) as usize) >= 4
    }

    pub(crate) fn csum_stored(&self, inode_size: usize) -> (c: u32)
        requires
            self.valid(),
            inode_size == GOOD_OLD_INODE_SIZE || inode_size >= 256,
            self.raw@.len() >= inode_size,
    {
        let lo = le16(self.raw.as_slice(), I_CHECKSUM_LO) as u32;
        if self.has_csum_hi(inode_size) {
            lo | ((le16(self.raw.as_slice(), I_CHECKSUM_HI) as u32) << 16u32)
        } else {
            lo
        }
    }

    pub(crate) fn compute_csum(&self, csum_seed: u32, inode_size: usize) -> (c: u32)
        requires
            self.valid(),
            inode_size == GOOD_OLD_INODE_SIZE || inode_size >= 256,
            self.raw@.len() >= inode_size,
    {
        let r = self.raw.as_slice();
        let mut c = crc32c_u32_le(csum_seed, self.ino);
        c = crc32c_u32_le(c, self.generation());
        c = crc32c(c, &r[..I_CHECKSUM_LO]);
        c = crc32c_zeros(c, 2);
        c = crc32c(c, &r[I_CHECKSUM_LO + 2..GOOD_OLD_INODE_SIZE]);
        if inode_size > GOOD_OLD_INODE_SIZE {
            c = crc32c(c, &r[GOOD_OLD_INODE_SIZE..I_CHECKSUM_HI]);
            if self.has_csum_hi(inode_size) {
                c = crc32c_zeros(c, 2);
                c = crc32c(c, &r[I_CHECKSUM_HI + 2..inode_size]);
            } else {
                c = crc32c(c, &r[I_CHECKSUM_HI..inode_size]);
            }
        }
        if !self.has_csum_hi(inode_size) { c & 0xffffu32 } else { c }
    }

    pub(crate) fn seed(&self, csum_seed: u32) -> (s: u32)
        requires self.valid(),
    {
        let c = crc32c_u32_le(csum_seed, self.ino);
        crc32c_u32_le(c, self.generation())
    }

    pub(crate) fn decode_rdev(&self) -> (rdev: u32)
        requires self.valid(),
    {
        let mode = self.mode();
        if (mode & S_IFMT) == S_IFCHR || (mode & S_IFMT) == S_IFBLK {
            let d0 = le32(self.raw.as_slice(), I_BLOCK);
            if d0 != 0 {
                let maj = (d0 >> 8u32) & 0xffu32;
                let min = d0 & 0xffu32;
                (maj << 8u32) | (min & 0xffu32) | ((min & !0xffu32) << 12u32)
            } else {
                le32(self.raw.as_slice(), I_BLOCK + 4)
            }
        } else {
            0
        }
    }

    pub(crate) fn file_acl(&self, fs64: bool) -> (b: u64)
        requires self.valid(),
    {
        let lo = le32(self.raw.as_slice(), I_FILE_ACL_LO) as u64;
        if fs64 {
            lo | ((le16(self.raw.as_slice(), I_FILE_ACL_HI) as u64) << 32u64)
        } else {
            lo
        }
    }

    pub(crate) fn set_file_acl(&mut self, fs64: bool, b: u64)
        requires old(self).valid(),
        ensures
            final(self).ino == old(self).ino,
            final(self).raw@.len() == old(self).raw@.len(),
    {
        proof {
            assert((b & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((b >> 32u64) & 0xffffu64) <= 0xffffu64)
                by (bit_vector);
        }
        let lo = (b & 0xffff_ffffu64) as u32;
        let hi = ((b >> 32u64) & 0xffffu64) as u16;
        put_le32(self.raw.as_mut_slice(), I_FILE_ACL_LO, lo);
        if fs64 {
            put_le16(self.raw.as_mut_slice(), I_FILE_ACL_HI, hi);
        }
    }

    pub(crate) fn set_iflags(&mut self, flags: u32)
        requires old(self).valid(),
        ensures
            final(self).ino == old(self).ino,
            final(self).raw@.len() == old(self).raw@.len(),
    {
        put_le32(self.raw.as_mut_slice(), I_FLAGS, flags);
    }

    pub(crate) fn extra_isize(&self, inode_size: usize) -> (ex: usize)
        requires
            self.valid(),
            self.raw@.len() >= inode_size,
    {
        if inode_size < 256 {
            0
        } else {
            le16(self.raw.as_slice(), I_EXTRA_ISIZE) as usize
        }
    }

    pub(crate) fn get_xtime_ns(&self, inode_size: usize, lo_off: usize, extra_off: usize) -> (t: (i64, u32))
        requires
            self.valid(),
            self.raw@.len() >= inode_size,
            lo_off + 4 <= GOOD_OLD_INODE_SIZE,
            extra_off == I_CTIME_EXTRA || extra_off == I_MTIME_EXTRA
                || extra_off == I_ATIME_EXTRA || extra_off == I_CRTIME_EXTRA,
    {
        if inode_size >= 256 && self.extra_isize(inode_size) >= 24 {
            let lo = le32(self.raw.as_slice(), lo_off);
            let extra = le32(self.raw.as_slice(), extra_off);
            decode_extra_time(lo, extra)
        } else {
            (le32(self.raw.as_slice(), lo_off) as i64, 0)
        }
    }

    pub(crate) fn set_xtime_ns(&mut self, inode_size: usize, lo_off: usize, extra_off: usize, sec: i64, nsec: u32)
        requires
            old(self).valid(),
            old(self).raw@.len() >= inode_size,
            lo_off + 4 <= GOOD_OLD_INODE_SIZE,
            extra_off == I_CTIME_EXTRA || extra_off == I_MTIME_EXTRA
                || extra_off == I_ATIME_EXTRA || extra_off == I_CRTIME_EXTRA,
        ensures
            final(self).ino == old(self).ino,
            final(self).raw@.len() == old(self).raw@.len(),
    {
        let (lo, extra) = encode_extra_time(sec, nsec);
        let has_ex = inode_size >= 256 && self.extra_isize(inode_size) >= 24;
        put_le32(self.raw.as_mut_slice(), lo_off, lo);
        if has_ex {
            put_le32(self.raw.as_mut_slice(), extra_off, extra);
        }
    }

    pub(crate) fn btime_ns(&self, inode_size: usize) -> (t: (i64, u32))
        requires
            self.valid(),
            self.raw@.len() >= inode_size,
    {
        if inode_size >= 256 && self.extra_isize(inode_size) >= 24 {
            let lo = le32(self.raw.as_slice(), I_CRTIME);
            let extra = le32(self.raw.as_slice(), I_CRTIME_EXTRA);
            decode_extra_time(lo, extra)
        } else {
            (0, 0)
        }
    }
}


pub fn encode_extra_time(sec: i64, nsec: u32) -> (res: (u32, u32))
{
    let clamped = if nsec >= 1_000_000_000u32 { 999_999_999u32 } else { nsec };
    let u = sec as u64;
    proof {
        assert((u & 0xffff_ffffu64) <= 0xffff_ffffu64) by (bit_vector);
    }
    let lo = (u & 0xffff_ffffu64) as u32;
    let lo_signed: i64 = if lo >= 0x8000_0000u32 {
        (lo as i64) - 0x1_0000_0000i64
    } else {
        lo as i64
    };
    let epoch_i = if sec >= lo_signed {
        let diff = ((sec as i128) - (lo_signed as i128)) / 0x1_0000_0000i128;
        if diff >= 0 && diff <= 3 { diff as u32 } else { (diff & 3i128) as u32 }
    } else {
        0u32
    };
    proof {
        assert((clamped << 2u32) <= 0xffff_fffcu32) by (bit_vector)
            requires clamped <= 999_999_999u32;
    }
    let extra = (epoch_i & 0x3u32) | (clamped << 2u32);
    (lo, extra)
}

pub fn decode_extra_time(lo: u32, extra: u32) -> (res: (i64, u32))
{
    let lo_signed: i64 = if lo >= 0x8000_0000u32 {
        (lo as i64) - 0x1_0000_0000i64
    } else {
        lo as i64
    };
    proof {
        assert((extra & 0x3u32) <= 3u32) by (bit_vector);
    }
    let epoch = (extra & 0x3u32) as i64;
    let sec = lo_signed + epoch * 0x1_0000_0000i64;
    let nsec = extra >> 2u32;
    (sec, nsec)
}

pub(crate) fn encode_rdev_into(raw: &mut [u8], rdev: u32)
    requires
        old(raw)@.len() >= GOOD_OLD_INODE_SIZE,
    ensures
        final(raw)@.len() == old(raw)@.len(),
{
    let maj = (rdev >> 8u32) & 0xfffu32;
    let min = (rdev & 0xffu32) | ((rdev >> 12u32) & !0xffu32);
    if maj < 256 && min < 256 {
        put_le32(raw, I_BLOCK, (maj << 8u32) | min);
        put_le32(raw, I_BLOCK + 4, 0);
    } else {
        put_le32(raw, I_BLOCK, 0);
        put_le32(raw, I_BLOCK + 4, rdev);
    }
}

pub(crate) fn init_raw_inode(inode_size: usize, mode: u16, now_sec: i64, now_nsec: u32, dir: bool, gen: u32) -> (raw: Vec<u8>)
    requires
        inode_size == GOOD_OLD_INODE_SIZE || (256 <= inode_size && inode_size <= 65536),
    ensures
        raw@.len() == inode_size,
{
    let mut raw = vec![0u8; inode_size];
    let (lo, extra) = encode_extra_time(now_sec, now_nsec);
    let sl = raw.as_mut_slice();
    put_le16(sl, I_MODE, mode);
    put_le32(sl, I_ATIME, lo);
    put_le32(sl, I_CTIME, lo);
    put_le32(sl, I_MTIME, lo);
    put_le16(sl, I_LINKS, if dir { 2 } else { 1 });
    put_le32(sl, I_GENERATION, gen);
    if inode_size > GOOD_OLD_INODE_SIZE {
        put_le16(sl, I_EXTRA_ISIZE, 32);
        put_le32(sl, I_CTIME_EXTRA, extra);
        put_le32(sl, I_MTIME_EXTRA, extra);
        put_le32(sl, I_ATIME_EXTRA, extra);
        put_le32(sl, I_CRTIME, lo);
        put_le32(sl, I_CRTIME_EXTRA, extra);
    }
    let ifmt = mode & S_IFMT;
    if ifmt == S_IFREG || ifmt == S_IFDIR || ifmt == S_IFLNK {
        put_le32(sl, I_FLAGS, IFLAG_EXTENTS);
        put_le16(sl, I_BLOCK, EXT_MAGIC);
        put_le16(sl, I_BLOCK + 4, 4);
    }
    raw
}

} // verus!
