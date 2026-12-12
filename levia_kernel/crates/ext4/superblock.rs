// SPDX-License-Identifier: Apache-2.0
//! Superblock parsing, filesystem geometry proofs, and GDT/SB update helpers.

use crate::crc32c::{crc32c, crc32c_u32_le, crc32c_zeros};
#[cfg(verus_keep_ghost)]
use crate::crc32c::spec_crc32c;
use crate::raw::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- Superblock & filesystem geometry -----------------------------------------

pub open spec fn spec_is_pow2_u64(x: u64) -> bool {
    x > 0u64 && (x & ((x - 1u64) as u64)) == 0u64
}

pub open spec fn spec_is_valid_block_size(bs: usize) -> bool {
    bs == 1024usize || bs == 2048usize || bs == 4096usize || bs == 8192usize
        || bs == 16384usize || bs == 32768usize || bs == 65536usize
}

pub fn is_pow2_usize(x: usize) -> (ok: bool)
    ensures
        ok == spec_is_pow2_u64(x as u64),
{
    if x == 0 {
        false
    } else {
        let x64 = x as u64;
        (x64 & (x64 - 1u64)) == 0u64
    }
}

proof fn lemma_pow2_32_65536(a: u64)
    requires
        32u64 <= a && a <= 65536u64 && (a & ((a - 1u64) as u64)) == 0u64,
    ensures
        a == 32u64 || a == 64u64 || a == 128u64 || a == 256u64 || a == 512u64
            || a == 1024u64 || a == 2048u64 || a == 4096u64 || a == 8192u64
            || a == 16384u64 || a == 32768u64 || a == 65536u64,
{
    assert(
        a == 32u64 || a == 64u64 || a == 128u64 || a == 256u64 || a == 512u64
            || a == 1024u64 || a == 2048u64 || a == 4096u64 || a == 8192u64
            || a == 16384u64 || a == 32768u64 || a == 65536u64
    ) by (bit_vector)
        requires
            32u64 <= a && a <= 65536u64 && (a & ((a - 1u64) as u64)) == 0u64;
}

proof fn lemma_pow2_divides_bs(a: usize, bs: usize)
    requires
        32 <= a && a <= bs && spec_is_valid_block_size(bs) && spec_is_pow2_u64(a as u64),
    ensures
        bs % a == 0,
        a <= 65536,
{
    lemma_pow2_32_65536(a as u64);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Superblock {
    pub inodes_count: u32,
    pub blocks_count: u64,
    pub first_data_block: u64,
    pub block_size: usize,
    pub blocks_per_group: u32,
    pub inodes_per_group: u32,
    pub inode_size: usize,
    pub desc_size: usize,
    pub groups: usize,
    pub gdt_block: u64,
    pub gdt_bytes: usize,
    pub gdt_alloc_bytes: usize,
    pub compat: u32,
    pub incompat: u32,
    pub ro_compat: u32,
    pub csum: bool,
    pub csum_seed: u32,
    pub huge_file: bool,
    pub first_ino: u32,
}

impl Superblock {
    pub open spec fn valid(&self) -> bool {
        spec_is_valid_block_size(self.block_size)
            && 1024 <= self.block_size && self.block_size <= 65536
            && spec_is_pow2_u64(self.block_size as u64)
            && self.blocks_per_group > 0
            && (self.blocks_per_group as usize) <= 8 * self.block_size
            && self.inodes_per_group > 0
            && (self.inodes_per_group as usize) <= 8 * self.block_size
            && self.inode_size >= 128 && self.inode_size <= self.block_size
            && (self.inode_size == 128usize || self.inode_size >= 256usize)
            && spec_is_pow2_u64(self.inode_size as u64)
            && (self.block_size % self.inode_size) == 0
            && self.desc_size >= 32 && self.desc_size <= self.block_size
            && (self.desc_size == 32usize || self.desc_size >= 64usize)
            && spec_is_pow2_u64(self.desc_size as u64)
            && (self.block_size % self.desc_size) == 0
            && self.blocks_count > self.first_data_block
            && self.first_data_block < u64::MAX
            && self.gdt_block == self.first_data_block + 1
            && (self.blocks_count as int) * (self.block_size as int) <= u64::MAX as int
            && self.groups > 0
            && (self.groups as int - 1) * (self.blocks_per_group as int)
                < (self.blocks_count as int) - (self.first_data_block as int)
            && (self.blocks_count as int) - (self.first_data_block as int)
                <= (self.groups as int) * (self.blocks_per_group as int)
            && self.inodes_count > 0
            && (self.inodes_count as int) <= (self.groups as int) * (self.inodes_per_group as int)
            && self.gdt_bytes == self.groups * self.desc_size
            && (self.gdt_bytes as int) + (self.block_size as int) <= (usize::MAX as int)
            && self.groups <= usize::MAX / 32usize
            && self.gdt_alloc_bytes >= self.gdt_bytes
            && (self.gdt_alloc_bytes % self.block_size) == 0
    }

    pub fn parse(sb: &[u8]) -> (res: Result<Superblock>)
        ensures
            res.is_ok() ==> ({
                let s = res.unwrap();
                sb@.len() >= 1024
                    && spec_le16(sb@, SB_MAGIC as int) == 0xef53u16
                    && s.valid()
                    && (s.incompat & INCOMPAT_FILETYPE) != 0u32
                    && (s.incompat & !SUPPORTED_INCOMPAT) == 0u32
                    && (s.csum ==> spec_crc32c(!0u32, sb@.subrange(0, SB_CHECKSUM as int)) == spec_le32(sb@, SB_CHECKSUM as int))
            }),
    {
        if sb.len() < 1024 {
            return Err(Error::Corrupt("short superblock"));
        }
        if le16(sb, SB_MAGIC) != 0xef53 {
            return Err(Error::Corrupt("bad superblock magic"));
        }
        let compat = le32(sb, SB_FEATURE_COMPAT);
        let incompat = le32(sb, SB_FEATURE_INCOMPAT);
        let ro = le32(sb, SB_FEATURE_RO_COMPAT);
        if (incompat & INCOMPAT_FILETYPE) == 0 {
            return Err(Error::Unsupported("no filetype feature"));
        }
        if (incompat & !SUPPORTED_INCOMPAT) != 0 {
            return Err(Error::Unsupported("unsupported incompat feature"));
        }
        let log_bs = le32(sb, SB_LOG_BLOCK_SIZE);
        if log_bs > 6 {
            return Err(Error::Corrupt("invalid log block size"));
        }
        let bs: usize = 1024usize << (log_bs as usize);
        proof {
            let bs64 = (1024u64 << (log_bs as u64));
            assert(
                (log_bs == 0u32 ==> bs64 == 1024u64)
                    && (log_bs == 1u32 ==> bs64 == 2048u64)
                    && (log_bs == 2u32 ==> bs64 == 4096u64)
                    && (log_bs == 3u32 ==> bs64 == 8192u64)
                    && (log_bs == 4u32 ==> bs64 == 16384u64)
                    && (log_bs == 5u32 ==> bs64 == 32768u64)
                    && (log_bs == 6u32 ==> bs64 == 65536u64)
                    && (bs64 & ((bs64 - 1u64) as u64)) == 0u64
            ) by (bit_vector)
                requires
                    log_bs <= 6u32,
                    bs64 == (1024u64 << (log_bs as u64));
            assert(bs as u64 == bs64);
        }
        let desc_size = if (incompat & INCOMPAT_64BIT) != 0 {
            le16(sb, SB_DESC_SIZE) as usize
        } else {
            32usize
        };
        if desc_size < 32 || desc_size > bs || !is_pow2_usize(desc_size) {
            return Err(Error::Corrupt("invalid group descriptor size"));
        }
        proof {
            assert(desc_size == 32usize || desc_size >= 64usize) by (bit_vector)
                requires
                    32usize <= desc_size && desc_size <= 65536usize,
                    ((desc_size as u64) & (((desc_size as u64) - 1u64) as u64)) == 0u64;
            lemma_pow2_divides_bs(desc_size, bs);
        }
        let bpg = le32(sb, SB_BLOCKS_PER_GROUP);
        let ipg = le32(sb, SB_INODES_PER_GROUP);
        if bpg == 0 || (bpg as usize) > 8 * bs {
            return Err(Error::Corrupt("invalid blocks_per_group"));
        }
        if ipg == 0 || (ipg as usize) > 8 * bs {
            return Err(Error::Corrupt("invalid inodes_per_group"));
        }
        let first_data_block = le32(sb, SB_FIRST_DATA_BLOCK) as u64;
        let blocks_lo = le32(sb, SB_BLOCKS_LO) as u64;
        let blocks_hi = if (incompat & INCOMPAT_64BIT) != 0 {
            (le32(sb, SB_BLOCKS_HI) as u64) << 32u64
        } else {
            0u64
        };
        let blocks_count = blocks_lo | blocks_hi;
        if blocks_count <= first_data_block {
            return Err(Error::Corrupt("blocks_count <= first_data_block"));
        }
        if first_data_block == u64::MAX {
            return Err(Error::Corrupt("first_data_block overflow"));
        }
        if blocks_count > u64::MAX / (bs as u64) {
            return Err(Error::Corrupt("filesystem byte size overflow"));
        }
        proof {
            assert((blocks_count as int) * (bs as int) <= u64::MAX as int) by (nonlinear_arith)
                requires blocks_count <= u64::MAX / (bs as u64), bs > 0;
        }
        let data_blocks: u64 = blocks_count - first_data_block;
        let bpg64: u64 = bpg as u64;
        let groups64: u64 = (data_blocks - 1u64) / bpg64 + 1u64;
        if groups64 > (usize::MAX as u64) {
            return Err(Error::Corrupt("too many block groups"));
        }
        let groups: usize = groups64 as usize;
        if groups > (usize::MAX - bs) / desc_size {
            return Err(Error::Corrupt("gdt byte size overflow"));
        }
        proof {
            assert(32 <= groups * desc_size && groups * desc_size <= (usize::MAX - bs) && groups <= usize::MAX / 32usize) by (nonlinear_arith)
                requires
                    groups >= 1 && desc_size >= 32,
                    groups <= ((usize::MAX - bs) as usize) / desc_size,
                    desc_size > 0;
        }
        let gdt_bytes: usize = groups * desc_size;
        let gdt_blocks: usize = (gdt_bytes - 1usize) / bs + 1usize;
        proof {
            let gb_m1 = (gdt_bytes - 1usize) as int;
            let bs_i = bs as int;
            let gq = gb_m1 / bs_i;
            let gr = gb_m1 % bs_i;
            assert(gb_m1 == gq * bs_i + gr && 0 <= gr && gr < bs_i) by (nonlinear_arith)
                requires
                    gb_m1 >= 0,
                    bs_i > 0,
                    gq == gb_m1 / bs_i,
                    gr == gb_m1 % bs_i;
            assert((gdt_bytes as int) <= (gdt_blocks as int) * bs_i && (gdt_blocks as int) * bs_i <= (gdt_bytes as int) + bs_i - 1)
                by (nonlinear_arith)
                requires
                    gdt_bytes as int == gb_m1 + 1,
                    gdt_blocks as int == gq + 1,
                    gb_m1 == gq * bs_i + gr,
                    0 <= gr && gr < bs_i;
        }
        let gdt_alloc_bytes: usize = gdt_blocks * bs;
        proof {
            let db_m1 = (data_blocks - 1u64) as int;
            let b_i = bpg64 as int;
            let q = db_m1 / b_i;
            let r = db_m1 % b_i;
            assert(db_m1 == q * b_i + r && 0 <= r && r < b_i) by (nonlinear_arith)
                requires
                    db_m1 >= 0,
                    b_i > 0,
                    q == db_m1 / b_i,
                    r == db_m1 % b_i;
            assert((data_blocks as int) <= (groups as int) * b_i) by (nonlinear_arith)
                requires
                    data_blocks as int == db_m1 + 1,
                    groups as int == q + 1,
                    db_m1 == q * b_i + r,
                    r < b_i;
            assert(((groups as int) - 1) * b_i < (data_blocks as int)) by (nonlinear_arith)
                requires
                    data_blocks as int == db_m1 + 1,
                    groups as int == q + 1,
                    db_m1 == q * b_i + r,
                    0 <= r;
            vstd::arithmetic::div_mod::lemma_mod_multiples_basic(gdt_blocks as int, bs as int);
        }
        let inodes_count = le32(sb, SB_INODES_COUNT);
        if inodes_count == 0 {
            return Err(Error::Corrupt("zero inodes_count"));
        }
        let g64 = groups as u64;
        let ipg64 = ipg as u64;
        let cap_limit = u64::MAX / ipg64;
        let inode_cap_ok = if g64 <= cap_limit {
            proof {
                assert((g64 as int) * (ipg64 as int) <= (u64::MAX as int)) by (nonlinear_arith)
                    requires g64 <= cap_limit, ipg64 > 0, cap_limit == u64::MAX / ipg64;
            }
            (inodes_count as u64) <= g64 * ipg64
        } else {
            proof {
                assert((g64 as int) * (ipg64 as int) > (u64::MAX as int)) by (nonlinear_arith)
                    requires g64 > cap_limit, ipg64 > 0, cap_limit == u64::MAX / ipg64;
            }
            true
        };
        if !inode_cap_ok {
            return Err(Error::Corrupt("inodes_count exceeds groups * ipg"));
        }
        let rev = le32(sb, SB_REV_LEVEL);
        let inode_size = if rev == 0 { 128usize } else { le16(sb, SB_INODE_SIZE) as usize };
        if inode_size < 128 || inode_size > bs || !is_pow2_usize(inode_size) {
            return Err(Error::Corrupt("invalid inode_size"));
        }
        proof {
            assert(inode_size == 128usize || inode_size >= 256usize) by (bit_vector)
                requires
                    128usize <= inode_size && inode_size <= 65536usize,
                    ((inode_size as u64) & (((inode_size as u64) - 1u64) as u64)) == 0u64;
            lemma_pow2_divides_bs(inode_size, bs);
        }
        let csum = (ro & RO_COMPAT_METADATA_CSUM) != 0;
        let csum_seed = if (incompat & INCOMPAT_CSUM_SEED) != 0 {
            le32(sb, SB_CHECKSUM_SEED)
        } else {
            crc32c(!0u32, &sb[SB_UUID..SB_UUID + 16])
        };
        if csum && crc32c(!0u32, &sb[..SB_CHECKSUM]) != le32(sb, SB_CHECKSUM) {
            return Err(Error::Corrupt("superblock checksum"));
        }
        let first_ino = le32(sb, SB_FIRST_INO);
        Ok(Superblock {
            inodes_count,
            blocks_count,
            first_data_block,
            block_size: bs,
            blocks_per_group: bpg,
            inodes_per_group: ipg,
            inode_size,
            desc_size,
            groups,
            gdt_block: first_data_block + 1u64,
            gdt_bytes,
            gdt_alloc_bytes,
            compat,
            incompat,
            ro_compat: ro,
            csum,
            csum_seed,
            huge_file: (ro & RO_COMPAT_HUGE_FILE) != 0,
            first_ino,
        })
    }
}

pub fn gd_slice_bounds(g: usize, groups: usize, desc_size: usize, gdt_len: usize) -> (res: (usize, usize))
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= gdt_len,
    ensures
        res.0 == g * desc_size,
        res.1 == (g + 1) * desc_size,
        res.1 <= gdt_len,
        res.1 - res.0 == desc_size,
{
    let _ = (groups, gdt_len);
    proof {
        assert(g * desc_size + desc_size == (g + 1) * desc_size && (g + 1) * desc_size <= groups * desc_size)
            by (nonlinear_arith)
            requires
                g < groups,
                desc_size >= 32;
    }
    let start = g * desc_size;
    let end = start + desc_size;
    (start, end)
}

pub fn gd_csum_raw(csum_seed: u32, g: usize, d: &[u8], desc_size: usize) -> (c: u16)
    requires
        desc_size >= 32,
        d@.len() >= desc_size,
    ensures
        c <= 0xffffu16,
{
    let mut c = crc32c_u32_le(csum_seed, g as u32);
    c = crc32c(c, &d[..GD_CHECKSUM]);
    c = crc32c_zeros(c, 2);
    if desc_size > GD_CHECKSUM + 2 {
        c = crc32c(c, &d[GD_CHECKSUM + 2..desc_size]);
    }
    proof {
        assert((c & 0xffffu32) <= 0xffffu32) by (bit_vector);
    }
    (c & 0xffffu32) as u16
}

pub fn inode_group_and_index(ino: u32, inodes_count: u32, ipg: u32, groups: usize) -> (res: Result<(usize, usize)>)
    requires
        ipg > 0,
        groups > 0,
        (inodes_count as int) <= (groups as int) * (ipg as int),
    ensures
        res.is_ok() <==> (1 <= ino && ino <= inodes_count),
        res.is_ok() ==> ({
            let (g, idx) = res.unwrap();
            g < groups && idx < (ipg as usize)
                && g == ((ino - 1) / (ipg as int))
                && idx == ((ino - 1) % (ipg as int))
        }),
{
    let _ = groups;
    if ino == 0 || ino > inodes_count {
        return Err(Error::Corrupt("inode number out of range"));
    }
    let n = ino - 1u32;
    let g = (n / ipg) as usize;
    let idx = (n % ipg) as usize;
    proof {
        assert((n / ipg) < (groups as int)) by (nonlinear_arith)
            requires
                0 <= (n as int) && (n as int) < (inodes_count as int),
                (inodes_count as int) <= (groups as int) * (ipg as int),
                ipg > 0;
    }
    Ok((g, idx))
}

pub fn inode_table_offset(idx: usize, ipg: u32, inode_size: usize, bs: usize) -> (res: (u64, usize))
    requires
        idx < (ipg as usize),
        (ipg as usize) <= 8 * bs,
        128 <= inode_size && inode_size <= bs && bs <= 65536,
        (bs % inode_size) == 0,
    ensures
        res.0 == ((idx * inode_size) / (bs as int)),
        res.1 == (idx * inode_size) % (bs as int),
        res.1 + inode_size <= bs,
{
    let _ = ipg;
    proof {
        assert((idx as int) * (inode_size as int) <= (8 * 65536 * 65536)) by (nonlinear_arith)
            requires
                idx < (ipg as int),
                (ipg as int) <= 8 * bs,
                bs <= 65536,
                inode_size <= bs;
    }
    let off = idx * inode_size;
    let blk_off = (off / bs) as u64;
    let in_blk = off % bs;
    proof {
        let q = bs / inode_size;
        assert(q >= 1 && q * inode_size == bs) by (nonlinear_arith)
            requires
                128 <= inode_size && inode_size <= bs,
                (bs % inode_size) == 0,
                q == bs / inode_size;
        let idx_q = idx / q;
        let idx_r = idx % q;
        assert(idx == idx_q * q + idx_r && 0 <= idx_r && idx_r < q) by (nonlinear_arith)
            requires
                q >= 1,
                idx_q == idx / q,
                idx_r == idx % q;
        assert(off == idx_q * bs + idx_r * inode_size) by (nonlinear_arith)
            requires
                off == idx * inode_size,
                idx == idx_q * q + idx_r,
                q * inode_size == bs;
        assert(0 <= idx_r * inode_size && idx_r * inode_size + inode_size <= bs) by (nonlinear_arith)
            requires
                0 <= idx_r && idx_r < q,
                inode_size > 0,
                q * inode_size == bs;
        vstd::arithmetic::div_mod::lemma_mod_multiples_vanish(idx_q as int, (idx_r * inode_size) as int, bs as int);
        vstd::arithmetic::div_mod::lemma_small_mod((idx_r * inode_size) as nat, bs as nat);
        assert(in_blk == idx_r * inode_size);
    }
    (blk_off, in_blk)
}

pub fn inode_table_blocks(ipg: u32, inode_size: usize, bs: usize) -> (itb: usize)
    requires
        ipg > 0,
        (ipg as usize) <= 8 * bs,
        128 <= inode_size && inode_size <= bs && bs <= 65536,
    ensures
        itb * bs >= (ipg as usize) * inode_size,
{
    proof {
        assert(128 <= (ipg as int) * (inode_size as int) && (ipg as int) * (inode_size as int) <= 8 * 65536 * 65536)
            by (nonlinear_arith)
            requires
                ipg > 0,
                (ipg as int) <= 8 * bs,
                128 <= inode_size && inode_size <= bs,
                bs <= 65536;
    }
    let total = (ipg as usize) * inode_size;
    let itb = (total - 1usize) / bs + 1usize;
    proof {
        let tm1 = (total - 1usize) as int;
        let q = tm1 / (bs as int);
        let r = tm1 % (bs as int);
        assert(tm1 == q * (bs as int) + r && 0 <= r && r < (bs as int)) by (nonlinear_arith)
            requires
                tm1 >= 0,
                bs > 0,
                q == tm1 / (bs as int),
                r == tm1 % (bs as int);
        assert(itb * bs >= total) by (nonlinear_arith)
            requires
                total as int == tm1 + 1,
                itb as int == q + 1,
                tm1 == q * (bs as int) + r,
                r < (bs as int);
    }
    itb
}

pub fn block_group_and_bit(
    b: u64,
    first_data_block: u64,
    blocks_count: u64,
    bpg: u32,
    groups: usize,
    bs: usize,
) -> (res: (usize, usize))
    requires
        first_data_block <= b && b < blocks_count,
        bpg > 0,
        (bpg as usize) <= 8 * bs,
        bs <= 65536,
        (blocks_count - first_data_block) as int <= (groups as int) * (bpg as int),
    ensures
        res.0 < groups,
        res.1 < (bpg as usize),
        res.1 / 8 < bs,
        res.1 % 8 < 8,
{
    let _ = (blocks_count, groups, bs);
    let rel = b - first_data_block;
    let bpg64 = bpg as u64;
    let g = (rel / bpg64) as usize;
    let bit = (rel % bpg64) as usize;
    proof {
        assert((rel / bpg64) < (groups as int)) by (nonlinear_arith)
            requires
                0 <= (rel as int) && (rel as int) < (blocks_count - first_data_block) as int,
                (blocks_count - first_data_block) as int <= (groups as int) * (bpg64 as int),
                bpg64 > 0;
        assert(bit / 8 < bs) by (nonlinear_arith)
            requires
                bit < (bpg as int),
                (bpg as int) <= 8 * bs;
    }
    (g, bit)
}

pub open spec fn spec_rem(hi: usize, cur: usize) -> int {
    if cur < hi { (hi - cur) as int } else { 0int }
}

pub fn bg_has_super_calc(g: usize, compat: u32, ro: u32, backup0: u32, backup1: u32) -> (res: bool) {
    if g == 0 {
        return true;
    }
    if (compat & COMPAT_SPARSE_SUPER2) != 0 {
        return (g <= (u32::MAX as usize)) && ((g as u32) == backup0 || (g as u32) == backup1);
    }
    if g <= 1 || (ro & RO_COMPAT_SPARSE_SUPER) == 0 {
        return true;
    }
    if (g & 1) == 0 {
        return false;
    }
    let mut base: usize = 3;
    let mut i: usize = 0;
    while i < 3
        invariant
            i == 0 ==> base == 3,
            i == 1 ==> base == 5,
            i == 2 ==> base == 7,
            i == 3 ==> base == 7,
            0 <= i <= 3,
        decreases 3 - i,
    {
        let mut v: usize = base;
        while v < g
            invariant
                base >= 3,
                v >= 3,
            decreases spec_rem(g, v),
        {
            match v.checked_mul(base) {
                Some(nv) => {
                    proof {
                        assert(nv > v && nv >= 3) by (nonlinear_arith)
                            requires
                                v >= 3,
                                base >= 3,
                                nv == v * base;
                    }
                    v = nv;
                }
                None => break,
            }
        }
        if v == g {
            return true;
        }
        base = if i == 0 { 5 } else { 7 };
        i += 1;
    }
    false
}

pub fn num_base_meta_blocks_calc(
    g: usize,
    bs: usize,
    desc_size: usize,
    groups: usize,
    incompat: u32,
    first_meta: usize,
    reserved_gdt_blocks: usize,
    has_super: bool,
) -> (res: usize)
    requires
        bs >= 1024,
        desc_size >= 32 && desc_size <= bs,
        groups > 0 && groups <= ((usize::MAX - bs) as usize) / desc_size,
        reserved_gdt_blocks <= 65535,
{
    let dpb = bs / desc_size;
    proof {
        assert(dpb >= 1 && dpb <= bs) by (nonlinear_arith)
            requires
                bs >= 1024,
                desc_size >= 32 && desc_size <= bs,
                dpb == bs / desc_size;
    }
    let gdb_count = (groups - 1usize) / dpb + 1usize;
    let has_sup: usize = if has_super { 1usize } else { 0usize };
    let meta_bg = (incompat & INCOMPAT_META_BG) != 0;
    if !meta_bg || (g / dpb) < first_meta {
        if has_sup != 0 {
            has_sup.saturating_add(gdb_count).saturating_add(reserved_gdt_blocks)
        } else {
            0
        }
    } else {
        let q = g / dpb;
        proof {
            assert(q * dpb <= g) by (nonlinear_arith)
                requires
                    dpb >= 1,
                    q == g / dpb;
        }
        let first = q * dpb;
        let last = first.saturating_add(dpb - 1usize);
        let num_gdb: usize = if g == first || g == first.saturating_add(1usize) || g == last { 1usize } else { 0usize };
        has_sup + num_gdb
    }
}

pub fn mark_bitmap_end_verified(used_bits: usize, bm: &mut [u8])
    requires
        old(bm)@.len() <= 65536,
    ensures
        final(bm)@.len() == old(bm)@.len(),
{
    let total_bits = bm.len() * 8;
    let mut i = used_bits;
    while i < total_bits
        invariant
            bm@.len() == old(bm)@.len(),
            total_bits == bm@.len() * 8,
            bm@.len() <= 65536,
        decreases spec_rem(total_bits, i),
    {
        let byte_idx = i / 8;
        let bit_idx = (i % 8) as u8;
        let mask: u8 = 1u8 << bit_idx;
        bm[byte_idx] = bm[byte_idx] | mask;
        i += 1;
    }
}


pub fn gd_u64(
    gdt: &[u8],
    g: usize,
    groups: usize,
    desc_size: usize,
    lo: usize,
    hi: usize,
) -> (v: u64)
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= gdt@.len(),
        lo + 4 <= 32,
        hi + 4 <= 64,
{
    let (s, e) = gd_slice_bounds(g, groups, desc_size, gdt.len());
    let d = &gdt[s..e];
    let v_lo = le32(d, lo) as u64;
    if desc_size >= 64 {
        v_lo | ((le32(d, hi) as u64) << 32u64)
    } else {
        v_lo
    }
}

pub fn gd_u32(
    gdt: &[u8],
    g: usize,
    groups: usize,
    desc_size: usize,
    lo: usize,
    hi: usize,
) -> (v: u32)
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= gdt@.len(),
        lo + 2 <= 32,
        hi + 2 <= 64,
{
    let (s, e) = gd_slice_bounds(g, groups, desc_size, gdt.len());
    let d = &gdt[s..e];
    let v_lo = le16(d, lo) as u32;
    if desc_size >= 64 {
        v_lo | ((le16(d, hi) as u32) << 16u32)
    } else {
        v_lo
    }
}

pub fn gd_set_u32(
    gdt: &mut [u8],
    g: usize,
    groups: usize,
    desc_size: usize,
    lo: usize,
    hi: usize,
    v: u32,
)
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= old(gdt)@.len(),
        lo + 2 <= 32,
        hi + 2 <= 64,
    ensures
        final(gdt)@.len() == old(gdt)@.len(),
{
    let (s, e) = gd_slice_bounds(g, groups, desc_size, gdt.len());
    proof {
        assert((v & 0xffffu32) <= 0xffffu32 && ((v >> 16u32) & 0xffffu32) <= 0xffffu32) by (bit_vector);
    }
    put_le16(&mut gdt[s..e], lo, (v & 0xffffu32) as u16);
    if desc_size >= 64 {
        put_le16(&mut gdt[s..e], hi, ((v >> 16u32) & 0xffffu32) as u16);
    }
}

pub fn gd_update_csum(
    gdt: &mut [u8],
    csum: bool,
    csum_seed: u32,
    g: usize,
    groups: usize,
    desc_size: usize,
)
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= old(gdt)@.len(),
    ensures
        final(gdt)@.len() == old(gdt)@.len(),
{
    if !csum {
        return;
    }
    let (s, e) = gd_slice_bounds(g, groups, desc_size, gdt.len());
    let c = gd_csum_raw(csum_seed, g, &gdt[s..e], desc_size);
    put_le16(&mut gdt[s..e], GD_CHECKSUM, c);
}

pub fn gd_store_bitmap_csum_val(
    gdt: &mut [u8],
    csum: bool,
    g: usize,
    groups: usize,
    desc_size: usize,
    c: u32,
    is_block: bool,
)
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= old(gdt)@.len(),
    ensures
        final(gdt)@.len() == old(gdt)@.len(),
{
    if !csum {
        return;
    }
    let (lo, hi) = if is_block {
        (GD_BLOCK_BITMAP_CSUM_LO, GD_BLOCK_BITMAP_CSUM_HI)
    } else {
        (GD_INODE_BITMAP_CSUM_LO, GD_INODE_BITMAP_CSUM_HI)
    };
    gd_set_u32(gdt, g, groups, desc_size, lo, hi, c);
}

pub fn gd_store_bitmap_csum(
    gdt: &mut [u8],
    csum: bool,
    csum_seed: u32,
    g: usize,
    groups: usize,
    desc_size: usize,
    bitmap: &[u8],
    bpg: u32,
    ipg: u32,
    is_block: bool,
)
    requires
        g < groups,
        desc_size >= 32,
        groups * desc_size <= old(gdt)@.len(),
        (bpg as usize) / 8usize <= bitmap@.len(),
        (ipg as usize) / 8usize <= bitmap@.len(),
    ensures
        final(gdt)@.len() == old(gdt)@.len(),
{
    if !csum {
        return;
    }
    let n = if is_block { (bpg as usize) / 8usize } else { (ipg as usize) / 8usize };
    let c = crc32c(csum_seed, &bitmap[..n]);
    let (lo, hi) = if is_block {
        (GD_BLOCK_BITMAP_CSUM_LO, GD_BLOCK_BITMAP_CSUM_HI)
    } else {
        (GD_INODE_BITMAP_CSUM_LO, GD_INODE_BITMAP_CSUM_HI)
    };
    gd_set_u32(gdt, g, groups, desc_size, lo, hi, c);
}

pub(crate) fn sb_free_blocks(sb: &[u8]) -> (n: u64)
    requires
        sb@.len() >= 1024,
{
    (le32(sb, SB_FREE_BLOCKS_LO) as u64) | ((le32(sb, SB_FREE_BLOCKS_HI) as u64) << 32u64)
}

pub(crate) fn sb_free_inodes(sb: &[u8]) -> (n: u64)
    requires
        sb@.len() >= 1024,
{
    le32(sb, SB_FREE_INODES) as u64
}

pub fn sb_add_free_blocks_raw(sb: &mut [u8], delta: i64)
    requires
        old(sb)@.len() >= 1024,
    ensures
        final(sb)@.len() == old(sb)@.len(),
{
    let cur = (le32(sb, SB_FREE_BLOCKS_LO) as u64) | ((le32(sb, SB_FREE_BLOCKS_HI) as u64) << 32u64);
    let next = if delta >= 0 {
        cur.saturating_add(delta as u64)
    } else {
        let sub = if delta == i64::MIN { (i64::MAX as u64) + 1u64 } else { (-delta) as u64 };
        cur.saturating_sub(sub)
    };
    proof {
        assert((next & 0xffff_ffffu64) <= 0xffff_ffffu64 && ((next >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64)
            by (bit_vector);
    }
    put_le32(sb, SB_FREE_BLOCKS_LO, (next & 0xffff_ffffu64) as u32);
    put_le32(sb, SB_FREE_BLOCKS_HI, ((next >> 32u64) & 0xffff_ffffu64) as u32);
}

pub fn sb_add_free_inodes_raw(sb: &mut [u8], delta: i64)
    requires
        old(sb)@.len() >= 1024,
    ensures
        final(sb)@.len() == old(sb)@.len(),
{
    let cur = le32(sb, SB_FREE_INODES) as u64;
    let next = if delta >= 0 {
        cur.saturating_add(delta as u64)
    } else {
        let sub = if delta == i64::MIN { (i64::MAX as u64) + 1u64 } else { (-delta) as u64 };
        cur.saturating_sub(sub)
    };
    let clamped = if next > (u32::MAX as u64) { u32::MAX } else { next as u32 };
    put_le32(sb, SB_FREE_INODES, clamped);
}

pub fn sb_update_csum(sb: &mut [u8], csum: bool)
    requires
        old(sb)@.len() >= 1024,
    ensures
        final(sb)@.len() == old(sb)@.len(),
{
    if csum {
        let c = crc32c(!0u32, &sb[..SB_CHECKSUM]);
        put_le32(sb, SB_CHECKSUM, c);
    }
}

/// The superblock lives at byte 1024: block 1 for 1 KiB blocks, else block 0.
pub fn sb_block_num(bs: usize) -> (bno: u64)
    ensures
        bno == (if bs == 1024usize { 1u64 } else { 0u64 }),
{
    if bs == 1024usize { 1u64 } else { 0u64 }
}


} // verus!
