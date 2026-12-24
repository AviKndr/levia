// SPDX-License-Identifier: Apache-2.0
//! Page tables: the four-level, 4 KiB-granule, 48-bit format the arm64
//! kernel runs on, built from the buddy allocator.
//!
//! `mmu.rs` in the image builds M1's identity map by hand as one table of
//! 1 GiB blocks. This is the general form: any virtual range to any
//! physical range, with block descriptors where the alignment allows and
//! page descriptors otherwise, intermediate tables taken from the zone as
//! needed. `translate` walks a table the same way the hardware would, which
//! is what the host tests check it against. The image uses it for the
//! kernel's high-half linear map (TTBR1) and for vmalloc.
use crate::buddy::Zone;
use crate::raw_mem::{phys_read, phys_write};
use crate::{Pfn, PAGE_SHIFT, PAGE_SIZE};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const LEVELS: usize = 4;
pub const ENTRIES: usize = 512;
pub const VA_BITS: usize = 48;

pub const VALID: u64 = 1u64 << 0;
pub const TABLE: u64 = 1u64 << 1;     // at levels 0-2: next level is a table
pub const PAGE: u64 = 1u64 << 1;      // at level 3: a page descriptor
pub const ATTR_INDX_SHIFT: u64 = 2;
pub const ATTR_INDX_MASK: u64 = 0x7u64 << 2;
pub const AP_USER: u64 = 1u64 << 6;
pub const AP_RO: u64 = 1u64 << 7;
pub const AP_SHIFT: u64 = 6;
pub const AP_MASK: u64 = 0x3u64 << 6;
pub const SH_SHIFT: u64 = 8;
pub const SH_MASK: u64 = 0x3u64 << 8;
pub const AF: u64 = 1u64 << 10;
pub const NG: u64 = 1u64 << 11;
pub const ADDR_MASK: u64 = 0x0000_ffff_ffff_f000;
pub const GP: u64 = 1u64 << 50;         // FEAT_BTI guarded page
pub const DBM: u64 = 1u64 << 51;        // FEAT_HAFDBS hardware dirty-bit modifier
pub const CONT: u64 = 1u64 << 52;       // Contiguous 64 KiB (16x4K) TLB hint
pub const PXN: u64 = 1u64 << 53;
pub const UXN: u64 = 1u64 << 54;
pub const ATTR_BITS_MASK: u64 = ATTR_INDX_MASK | AP_MASK | SH_MASK | AF | NG | GP | DBM | CONT | PXN | UXN;
pub const MAX_PA: u64 = 0x0000_ffff_ffff_ffff;
pub const MAX_PFN_48: u64 = 0x000f_ffff_ffff;

// ARMv8.4+ 16 KiB granule 3-level geometry (47-bit VA, native on Apple M1 DART & Android 16K).
pub const PAGE_SHIFT_16K: usize = 14;
pub const PAGE_SIZE_16K: usize = 16384;
pub const LEVELS_16K: usize = 3;
pub const ENTRIES_16K: usize = 2048;
pub const VA_BITS_16K: usize = 47;

pub open spec fn spec_level_shift_16k(level: usize) -> usize {
    (PAGE_SHIFT_16K + 11 * (LEVELS_16K - 1 - level)) as usize
}

pub open spec fn spec_index_16k(va: u64, level: usize) -> usize {
    ((va >> (spec_level_shift_16k(level) as u64)) & ((ENTRIES_16K - 1) as u64)) as usize
}

pub open spec fn spec_desc_gp(desc: u64) -> bool {
    (desc & GP) != 0u64
}

pub open spec fn spec_desc_dbm(desc: u64) -> bool {
    (desc & DBM) != 0u64
}

pub open spec fn spec_desc_cont(desc: u64) -> bool {
    (desc & CONT) != 0u64
}

/// Hardware dirty-bit state under `FEAT_HAFDBS`: valid + DBM set + AP_RO cleared by hardware write.
pub const fn pte_hw_dirty(desc: u64) -> (dirty: bool)
    ensures
        dirty <==> (spec_desc_valid(desc) && spec_desc_dbm(desc) && !spec_desc_is_ro(desc)),
{
    (desc & VALID) != 0 && (desc & DBM) != 0 && (desc & AP_RO) == 0
}

/// Check 64 KiB alignment required for ARM64 `PTE_CONT` (16 contiguous 4 KiB entries).
pub const fn is_cont_64k_aligned(va: u64, pa: u64) -> (ok: bool)
    ensures
        ok <==> ((va & 0xffffu64) == 0u64 && (pa & 0xffffu64) == 0u64),
{
    (va & 0xffff) == 0 && (pa & 0xffff) == 0
}

pub proof fn lemma_pgtable_16k_constants()
    ensures
        PAGE_SHIFT_16K == 14usize,
        PAGE_SIZE_16K == (1usize << 14usize),
        ENTRIES_16K == (1usize << 11usize),
        spec_level_shift_16k(0) == 36usize,
        spec_level_shift_16k(1) == 25usize,
        spec_level_shift_16k(2) == 14usize,
        LEVELS_16K * 11usize + PAGE_SHIFT_16K == VA_BITS_16K,
{
    assert((1usize << 14usize) == 16384usize && (1usize << 11usize) == 2048usize) by (bit_vector);
}

/// Exec shift for 3-level 16 KiB granule (`level` in `0..3` -> `36, 25, 14`).
pub const fn granule_level_shift_16k(level: usize) -> (shift: usize)
    requires
        level < LEVELS_16K,
    ensures
        shift == spec_level_shift_16k(level),
        shift == 36usize || shift == 25usize || shift == 14usize,
{
    PAGE_SHIFT_16K + 11 * (LEVELS_16K - 1 - level)
}

/// Exec table index (`0..2048`) for 3-level 16 KiB granule (`va`, `level` in `0..3`).
pub const fn granule_index_16k(va: u64, level: usize) -> (idx: usize)
    requires
        level < LEVELS_16K,
    ensures
        idx == spec_index_16k(va, level),
        idx < ENTRIES_16K,
{
    let sh = granule_level_shift_16k(level) as u64;
    let masked = (va >> sh) & 2047u64;
    proof {
        assert(((va >> sh) & 2047u64) < 2048u64) by (bit_vector);
    }
    masked as usize
}

/// Spec-level AArch64 4-level translation table bit shift for `level` in `0..LEVELS`.
pub open spec fn spec_level_shift(level: usize) -> usize {
    (PAGE_SHIFT + 9 * (LEVELS - 1 - level)) as usize
}

/// Spec-level AArch64 4-level index extraction (in `[0, 512)`).
pub open spec fn spec_index(va: u64, level: usize) -> usize {
    ((va >> (spec_level_shift(level) as u64)) & ((ENTRIES - 1) as u64)) as usize
}

/// Spec-level block/page span covered by one entry at `level`.
pub open spec fn spec_level_size(level: usize) -> u64 {
    1u64 << (spec_level_shift(level) as u64)
}

/// Canonical 48-bit virtual address check (TTBR0 `[63:48] == 0` or TTBR1 `[63:48] == 0xffff`).
pub open spec fn spec_is_canonical_va(va: u64) -> bool {
    (va >> VA_BITS) == 0u64 || (va >> VA_BITS) == 0xffffu64
}

/// 4 KiB-aligned 48-bit physical address.
pub open spec fn spec_is_valid_pa(pa: u64) -> bool {
    (pa & !ADDR_MASK) == 0u64
}

/// PFN within the 48-bit physical address space (fits in 36 bits).
pub open spec fn spec_is_valid_pfn(pfn: Pfn) -> bool {
    (pfn as u64) <= MAX_PFN_48
}

/// Descriptor valid bit (bit 0).
pub open spec fn spec_desc_valid(desc: u64) -> bool {
    (desc & VALID) != 0u64
}

/// Descriptor bit 1 (`TABLE` at levels 0-2, `PAGE` at level 3).
pub open spec fn spec_desc_type_bit(desc: u64) -> bool {
    (desc & TABLE) != 0u64
}

/// Descriptor is a valid next-level table descriptor at `level < 3`.
pub open spec fn spec_desc_is_table(desc: u64, level: usize) -> bool {
    level < LEVELS - 1 && spec_desc_valid(desc) && spec_desc_type_bit(desc)
}

/// Descriptor is a valid block descriptor at `level < 3`.
pub open spec fn spec_desc_is_block(desc: u64, level: usize) -> bool {
    level < LEVELS - 1 && spec_desc_valid(desc) && !spec_desc_type_bit(desc)
}

/// Descriptor is a valid L3 page descriptor.
pub open spec fn spec_desc_is_page(desc: u64, level: usize) -> bool {
    level == LEVELS - 1 && spec_desc_valid(desc) && spec_desc_type_bit(desc)
}

/// Physical address bits extracted via `ADDR_MASK` (`[47:12]`).
pub open spec fn spec_desc_pa(desc: u64) -> u64 {
    desc & ADDR_MASK
}

/// Decoded AttrIndx field (bits `[4:2]`).
pub open spec fn spec_desc_attr_indx(desc: u64) -> u64 {
    (desc & ATTR_INDX_MASK) >> ATTR_INDX_SHIFT
}

/// Decoded AP field (bits `[7:6]`).
pub open spec fn spec_desc_ap(desc: u64) -> u64 {
    (desc & AP_MASK) >> AP_SHIFT
}

/// Kernel/user read-only bit (`AP[2]`, bit 7).
pub open spec fn spec_desc_is_ro(desc: u64) -> bool {
    (desc & AP_RO) != 0u64
}

/// User-accessible bit (`AP[1]`, bit 6).
pub open spec fn spec_desc_is_user(desc: u64) -> bool {
    (desc & AP_USER) != 0u64
}

/// Shareability field (`SH`, bits `[9:8]`).
pub open spec fn spec_desc_sh(desc: u64) -> u64 {
    (desc & SH_MASK) >> SH_SHIFT
}

/// Access flag (`AF`, bit 10).
pub open spec fn spec_desc_af(desc: u64) -> bool {
    (desc & AF) != 0u64
}

/// The entry with its access flag cleared, if reclaim may age it: a valid,
/// read-only leaf that is not part of a contiguous run, used since the last
/// look. (The CPU may set a dirty bit in a writable one at any time.)
pub fn desc_make_old(desc: u64) -> (r: Option<u64>)
    ensures
        r is Some <==> (desc & VALID != 0 && spec_desc_af(desc) && desc & AP_RO != 0 && desc & CONT == 0),
        r matches Some(d) ==> !spec_desc_af(d) && d | AF == desc,
{
    if desc & VALID != 0 && desc & AF != 0 && desc & AP_RO != 0 && desc & CONT == 0 {
        let d = desc & !AF;
        assert(d & AF == 0 && d | AF == desc) by (bit_vector)
            requires d == desc & !AF, desc & AF != 0, AF == 1u64 << 10;
        Some(d)
    } else {
        None
    }
}

/// The entry with its access flag set again, if it is valid and has none.
pub fn desc_make_young(desc: u64) -> (r: Option<u64>)
    ensures
        r is Some <==> (desc & VALID != 0 && !spec_desc_af(desc)),
        r matches Some(d) ==> spec_desc_af(d) && d == desc | AF,
{
    if desc & VALID != 0 && desc & AF == 0 {
        let d = desc | AF;
        assert(d & AF != 0) by (bit_vector) requires d == desc | AF, AF == 1u64 << 10;
        Some(d)
    } else {
        None
    }
}

/// Not-global bit (`nG`, bit 11) for ASID-tagged EL0 translations.
pub open spec fn spec_desc_ng(desc: u64) -> bool {
    (desc & NG) != 0u64
}

/// Privileged execute-never (`PXN`, bit 53).
pub open spec fn spec_desc_pxn(desc: u64) -> bool {
    (desc & PXN) != 0u64
}

/// Unprivileged execute-never (`UXN`, bit 54).
pub open spec fn spec_desc_uxn(desc: u64) -> bool {
    (desc & UXN) != 0u64
}

/// W^X invariant: read-only OR non-executable at both EL1 (`PXN`) and EL0 (`UXN`).
pub open spec fn spec_is_wx_safe(bits: u64) -> bool {
    ((bits & AP_RO) != 0u64) || (((bits & PXN) != 0u64) && ((bits & UXN) != 0u64))
}

/// True iff `bits` uses only known stage-1 attribute bits (disjoint from PA/Valid/Table).
pub open spec fn spec_attrs_only(bits: u64) -> bool {
    (bits & !ATTR_BITS_MASK) == 0u64
}

/// Two `[base, base + size)` ranges fit in `u64` and are disjoint.
pub open spec fn spec_ranges_disjoint(a_base: int, a_size: int, b_base: int, b_size: int) -> bool {
    0 <= a_base && 0 <= a_size && 0 <= b_base && 0 <= b_size
        && a_base + a_size <= u64::MAX as int
        && b_base + b_size <= u64::MAX as int
        && (a_size == 0 || b_size == 0 || a_base + a_size <= b_base || b_base + b_size <= a_base)
}

pub open spec fn spec_pages_for(size: usize) -> usize {
    ((size / PAGE_SIZE) + if size % PAGE_SIZE != 0 { 1usize } else { 0usize }) as usize
}

pub proof fn lemma_pgtable_constants()
    ensures
        PAGE_SHIFT == 12usize,
        PAGE_SIZE == 4096usize,
        LEVELS == 4usize,
        ENTRIES == 512usize,
        VA_BITS == 48usize,
        (ATTR_BITS_MASK & ADDR_MASK) == 0u64,
        (ATTR_BITS_MASK & (VALID | TABLE)) == 0u64,
        (ADDR_MASK & (VALID | TABLE)) == 0u64,
{
    assert(PAGE_SIZE == 4096usize) by (bit_vector);
    assert((ATTR_BITS_MASK & ADDR_MASK) == 0u64
        && (ATTR_BITS_MASK & (VALID | TABLE)) == 0u64
        && (ADDR_MASK & (VALID | TABLE)) == 0u64) by (bit_vector);
}

pub proof fn lemma_level_size_props(level: usize)
    requires
        level < LEVELS,
    ensures
        spec_level_size(level) >= PAGE_SIZE as u64,
        (spec_level_size(level) & ((spec_level_size(level) - 1) as u64)) == 0u64,
        spec_level_size(level) % (PAGE_SIZE as u64) == 0u64,
        level == 0 ==> spec_level_size(level) == 0x80_0000_0000u64,
        level == 1 ==> spec_level_size(level) == 0x4000_0000u64,
        level == 2 ==> spec_level_size(level) == 0x20_0000u64,
        level == 3 ==> spec_level_size(level) == 0x1000u64,
{
    lemma_pgtable_constants();
    let shift = spec_level_shift(level) as u64;
    let sz = spec_level_size(level);
    assert(sz == (1u64 << shift));
    if level == 0 {
        assert(shift == 39u64);
        assert((1u64 << 39u64) == 0x80_0000_0000u64) by (bit_vector);
    } else if level == 1 {
        assert(shift == 30u64);
        assert((1u64 << 30u64) == 0x4000_0000u64) by (bit_vector);
    } else if level == 2 {
        assert(shift == 21u64);
        assert((1u64 << 21u64) == 0x20_0000u64) by (bit_vector);
    } else {
        assert(shift == 12u64);
        assert((1u64 << 12u64) == 0x1000u64) by (bit_vector);
    }
    assert(sz >= 4096u64
        && (sz & ((sz - 1) as u64)) == 0u64
        && sz % 4096u64 == 0u64) by (bit_vector)
        requires
            sz == 0x80_0000_0000u64
                || sz == 0x4000_0000u64
                || sz == 0x20_0000u64
                || sz == 0x1000u64;
}

/// Proof of AArch64 4-level PA/PFN roundtrip and attribute/address bit separation.
pub proof fn lemma_pa_pfn_roundtrip(pfn: Pfn)
    requires
        spec_is_valid_pfn(pfn),
    ensures
        spec_is_valid_pa(((pfn as u64) << (PAGE_SHIFT as u64))),
        (((pfn as u64) << (PAGE_SHIFT as u64)) >> (PAGE_SHIFT as u64)) == pfn as u64,
        spec_desc_pa(encode_table_desc_spec(pfn)) == ((pfn as u64) << (PAGE_SHIFT as u64)),
        (spec_desc_pa(encode_table_desc_spec(pfn)) >> (PAGE_SHIFT as u64)) == pfn as u64,
{
    let pu = pfn as u64;
    assert(
        (((pu << 12u64) & !ADDR_MASK) == 0u64)
            && (((pu << 12u64) >> 12u64) == pu)
            && ((((pu << 12u64) | VALID | TABLE) & ADDR_MASK) == (pu << 12u64))
            && (((((pu << 12u64) | VALID | TABLE) & ADDR_MASK) >> 12u64) == pu)
    ) by (bit_vector)
        requires pu <= MAX_PFN_48;
}

pub open spec fn encode_table_desc_spec(pfn: Pfn) -> u64 {
    ((pfn as u64) << (PAGE_SHIFT as u64)) | VALID | TABLE
}

pub open spec fn encode_leaf_desc_spec(pa: u64, attrs: Attrs, level: usize) -> u64 {
    pa | attrs.0 | VALID | if level == LEVELS - 1 { PAGE } else { 0u64 }
}

/// Memory attributes, as the descriptor bits the hardware reads.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Attrs(pub u64);

impl Attrs {
    pub open spec fn spec_attrs_only(self) -> bool {
        spec_attrs_only(self.0)
    }

    pub open spec fn spec_attr_indx(self) -> u64 {
        spec_desc_attr_indx(self.0)
    }

    pub open spec fn spec_ap(self) -> u64 {
        spec_desc_ap(self.0)
    }

    pub open spec fn spec_is_ro(self) -> bool {
        spec_desc_is_ro(self.0)
    }

    pub open spec fn spec_is_user(self) -> bool {
        spec_desc_is_user(self.0)
    }

    pub open spec fn spec_sh(self) -> u64 {
        spec_desc_sh(self.0)
    }

    pub open spec fn spec_af(self) -> bool {
        spec_desc_af(self.0)
    }

    pub open spec fn spec_ng(self) -> bool {
        spec_desc_ng(self.0)
    }

    pub open spec fn spec_pxn(self) -> bool {
        spec_desc_pxn(self.0)
    }

    pub open spec fn spec_uxn(self) -> bool {
        spec_desc_uxn(self.0)
    }

    pub open spec fn spec_is_wx_safe(self) -> bool {
        spec_is_wx_safe(self.0)
    }

    /// Normal write-back memory, inner shareable, kernel RW, no user access,
    /// executable by the kernel unless `nx`.
    pub const fn normal(nx: bool) -> (a: Attrs)
        ensures
            a.spec_attrs_only(),
            a.spec_attr_indx() == 0u64,
            a.spec_sh() == 3u64,
            a.spec_af(),
            !a.spec_ng(),
            !a.spec_is_user(),
            !a.spec_is_ro(),
            a.spec_uxn(),
            a.spec_pxn() == nx,
            nx ==> a.spec_is_wx_safe(),
    {
        let mut a = (0 << 2) | (3 << 8) | AF | (1 << 54); // AttrIndx 0, SH inner, AF, UXN
        if nx { a |= 1 << 53; }                             // PXN
        let res = Attrs(a);
        proof {
            let base: u64 = (0u64 << 2u64) | (3u64 << 8u64) | AF | (1u64 << 54u64);
            let final_bits: u64 = if nx { base | (1u64 << 53u64) } else { base };
            assert(a == final_bits);
            assert(spec_attrs_only(final_bits)
                && spec_desc_attr_indx(final_bits) == 0u64
                && spec_desc_sh(final_bits) == 3u64
                && spec_desc_af(final_bits)
                && !spec_desc_ng(final_bits)
                && !spec_desc_is_user(final_bits)
                && !spec_desc_is_ro(final_bits)
                && spec_desc_uxn(final_bits)
                && (spec_desc_pxn(final_bits) == nx)
                && (nx ==> spec_is_wx_safe(final_bits))) by (bit_vector)
                requires
                    base == ((0u64 << 2u64) | (3u64 << 8u64) | AF | (1u64 << 54u64)),
                    final_bits == (if nx { base | (1u64 << 53u64) } else { base });
        }
        res
    }

    /// Device nGnRnE, never executable.
    pub const fn device() -> (a: Attrs)
        ensures
            a.spec_attrs_only(),
            a.spec_attr_indx() == 1u64,
            a.spec_sh() == 2u64,
            a.spec_af(),
            !a.spec_ng(),
            !a.spec_is_user(),
            !a.spec_is_ro(),
            a.spec_uxn(),
            a.spec_pxn(),
            a.spec_is_wx_safe(),
    {
        let bits: u64 = (1 << 2) | (2 << 8) | AF | (1 << 53) | (1 << 54);
        proof {
            assert(spec_attrs_only(bits)
                && spec_desc_attr_indx(bits) == 1u64
                && spec_desc_sh(bits) == 2u64
                && spec_desc_af(bits)
                && !spec_desc_ng(bits)
                && !spec_desc_is_user(bits)
                && !spec_desc_is_ro(bits)
                && spec_desc_uxn(bits)
                && spec_desc_pxn(bits)
                && spec_is_wx_safe(bits)) by (bit_vector)
                requires bits == ((1u64 << 2u64) | (2u64 << 8u64) | AF | (1u64 << 53u64) | (1u64 << 54u64));
        }
        Attrs(bits)
    }

    /// Kernel read-only.
    pub const fn ro(self) -> (a: Attrs)
        ensures
            self.spec_attrs_only() ==> a.spec_attrs_only(),
            a.spec_is_ro(),
            a.spec_is_wx_safe(),
            a.spec_attr_indx() == self.spec_attr_indx(),
            a.spec_sh() == self.spec_sh(),
            a.spec_af() == self.spec_af(),
            a.spec_ng() == self.spec_ng(),
            a.spec_pxn() == self.spec_pxn(),
            a.spec_uxn() == self.spec_uxn(),
            a.spec_is_user() == self.spec_is_user(),
    {
        let orig = self.0;
        let bits = orig | (1 << 7);
        proof {
            assert((spec_attrs_only(orig) ==> spec_attrs_only(bits))
                && spec_desc_is_ro(bits)
                && spec_is_wx_safe(bits)
                && spec_desc_attr_indx(bits) == spec_desc_attr_indx(orig)
                && spec_desc_sh(bits) == spec_desc_sh(orig)
                && spec_desc_af(bits) == spec_desc_af(orig)
                && spec_desc_ng(bits) == spec_desc_ng(orig)
                && spec_desc_pxn(bits) == spec_desc_pxn(orig)
                && spec_desc_uxn(bits) == spec_desc_uxn(orig)
                && spec_desc_is_user(bits) == spec_desc_is_user(orig)) by (bit_vector)
                requires bits == (orig | (1u64 << 7u64));
        }
        Attrs(bits)
    }

    /// Set `FEAT_BTI` Guarded Page (`GP`, bit 50) attribute.
    pub const fn gp(self) -> (a: Attrs)
        ensures
            self.spec_attrs_only() ==> a.spec_attrs_only(),
            spec_desc_gp(a.0),
            a.spec_is_ro() == self.spec_is_ro(),
            a.spec_is_wx_safe() == self.spec_is_wx_safe(),
            a.spec_attr_indx() == self.spec_attr_indx(),
            a.spec_sh() == self.spec_sh(),
            a.spec_af() == self.spec_af(),
            a.spec_ng() == self.spec_ng(),
            a.spec_pxn() == self.spec_pxn(),
            a.spec_uxn() == self.spec_uxn(),
            a.spec_is_user() == self.spec_is_user(),
    {
        let orig = self.0;
        let bits = orig | GP;
        proof {
            assert((spec_attrs_only(orig) ==> spec_attrs_only(bits))
                && spec_desc_gp(bits)
                && spec_desc_is_ro(bits) == spec_desc_is_ro(orig)
                && spec_is_wx_safe(bits) == spec_is_wx_safe(orig)
                && spec_desc_attr_indx(bits) == spec_desc_attr_indx(orig)
                && spec_desc_sh(bits) == spec_desc_sh(orig)
                && spec_desc_af(bits) == spec_desc_af(orig)
                && spec_desc_ng(bits) == spec_desc_ng(orig)
                && spec_desc_pxn(bits) == spec_desc_pxn(orig)
                && spec_desc_uxn(bits) == spec_desc_uxn(orig)
                && spec_desc_is_user(bits) == spec_desc_is_user(orig)) by (bit_vector)
                requires bits == (orig | GP);
        }
        Attrs(bits)
    }

    /// Check whether these attributes satisfy W^X.
    pub fn is_wx_safe(self) -> (ok: bool)
        ensures
            ok <==> self.spec_is_wx_safe(),
    {
        ((self.0 & AP_RO) != 0) || (((self.0 & PXN) != 0) && ((self.0 & UXN) != 0))
    }

    /// Extract the stage-1 attribute bits from an encoded leaf descriptor.
    pub fn from_desc(desc: u64) -> (a: Attrs)
        ensures
            a.0 == (desc & ATTR_BITS_MASK),
            a.spec_attrs_only(),
            a.spec_attr_indx() == spec_desc_attr_indx(desc),
            a.spec_ap() == spec_desc_ap(desc),
            a.spec_is_ro() == spec_desc_is_ro(desc),
            a.spec_is_user() == spec_desc_is_user(desc),
            a.spec_sh() == spec_desc_sh(desc),
            a.spec_af() == spec_desc_af(desc),
            a.spec_ng() == spec_desc_ng(desc),
            a.spec_pxn() == spec_desc_pxn(desc),
            a.spec_uxn() == spec_desc_uxn(desc),
            a.spec_is_wx_safe() <==> spec_is_wx_safe(desc),
    {
        let bits = desc & ATTR_BITS_MASK;
        proof {
            assert(spec_attrs_only(bits)
                && spec_desc_attr_indx(bits) == spec_desc_attr_indx(desc)
                && spec_desc_ap(bits) == spec_desc_ap(desc)
                && spec_desc_is_ro(bits) == spec_desc_is_ro(desc)
                && spec_desc_is_user(bits) == spec_desc_is_user(desc)
                && spec_desc_sh(bits) == spec_desc_sh(desc)
                && spec_desc_af(bits) == spec_desc_af(desc)
                && spec_desc_ng(bits) == spec_desc_ng(desc)
                && spec_desc_pxn(bits) == spec_desc_pxn(desc)
                && spec_desc_uxn(bits) == spec_desc_uxn(desc)
                && (spec_is_wx_safe(bits) <==> spec_is_wx_safe(desc))) by (bit_vector)
                requires bits == (desc & ATTR_BITS_MASK);
        }
        Attrs(bits)
    }
}

/// Encode a next-level table descriptor pointing to `pfn`.
pub fn encode_table_desc(pfn: Pfn) -> (desc: u64)
    ensures
        desc == encode_table_desc_spec(pfn),
        spec_desc_valid(desc),
        spec_desc_type_bit(desc),
        spec_is_valid_pfn(pfn) ==> (
            spec_desc_pa(desc) == ((pfn as u64) << (PAGE_SHIFT as u64))
                && (spec_desc_pa(desc) >> (PAGE_SHIFT as u64)) == pfn as u64
        ),
{
    let desc = ((pfn as u64) << PAGE_SHIFT) | VALID | TABLE;
    proof {
        lemma_pgtable_constants();
        assert(spec_desc_valid(desc) && spec_desc_type_bit(desc)) by (bit_vector)
            requires desc == (((pfn as u64) << 12u64) | VALID | TABLE);
        if spec_is_valid_pfn(pfn) {
            lemma_pa_pfn_roundtrip(pfn);
        }
    }
    desc
}

/// Decode the 4 KiB-aligned target PFN from a descriptor via `ADDR_MASK`.
pub fn decode_desc_pfn(desc: u64) -> (pfn: Pfn)
    ensures
        spec_is_valid_pfn(pfn),
        (pfn as u64) == (spec_desc_pa(desc) >> (PAGE_SHIFT as u64)),
{
    let pa = desc & ADDR_MASK;
    let raw = pa >> PAGE_SHIFT;
    proof {
        assert(raw <= MAX_PFN_48) by (bit_vector)
            requires pa == (desc & ADDR_MASK), raw == (pa >> 12u64);
    }
    raw as Pfn
}

/// Encode a block (`level < 3`) or page (`level == 3`) descriptor.
pub fn encode_leaf_desc(pa: u64, attrs: Attrs, level: usize) -> (desc: u64)
    requires
        level < LEVELS,
    ensures
        desc == encode_leaf_desc_spec(pa, attrs, level),
        spec_desc_valid(desc),
        (level == LEVELS - 1) ==> spec_desc_is_page(desc, level),
        (level == LEVELS - 1) ==> !spec_desc_is_table(desc, level),
        spec_is_valid_pa(pa) && attrs.spec_attrs_only() ==> (
            ((level < LEVELS - 1) ==> spec_desc_is_block(desc, level))
                && !spec_desc_is_table(desc, level)
                && spec_desc_pa(desc) == pa
                && spec_desc_attr_indx(desc) == attrs.spec_attr_indx()
                && spec_desc_ap(desc) == attrs.spec_ap()
                && spec_desc_is_ro(desc) == attrs.spec_is_ro()
                && spec_desc_is_user(desc) == attrs.spec_is_user()
                && spec_desc_sh(desc) == attrs.spec_sh()
                && spec_desc_af(desc) == attrs.spec_af()
                && spec_desc_ng(desc) == attrs.spec_ng()
                && spec_desc_pxn(desc) == attrs.spec_pxn()
                && spec_desc_uxn(desc) == attrs.spec_uxn()
                && (spec_is_wx_safe(desc) <==> attrs.spec_is_wx_safe())
        ),
{
    let typ: u64 = if level == LEVELS - 1 { PAGE } else { 0 };
    let ab = attrs.0;
    let desc = pa | ab | VALID | typ;
    proof {
        lemma_pgtable_constants();
        assert(spec_desc_valid(desc)) by (bit_vector)
            requires desc == (pa | ab | VALID | typ);
        if level < LEVELS - 1 {
            assert(typ == 0u64);
            assert(spec_is_valid_pa(pa) && spec_attrs_only(ab) ==> (
                (desc & TABLE) == 0u64
                    && spec_desc_pa(desc) == pa
                    && spec_desc_attr_indx(desc) == spec_desc_attr_indx(ab)
                    && spec_desc_ap(desc) == spec_desc_ap(ab)
                    && spec_desc_is_ro(desc) == spec_desc_is_ro(ab)
                    && spec_desc_is_user(desc) == spec_desc_is_user(ab)
                    && spec_desc_sh(desc) == spec_desc_sh(ab)
                    && spec_desc_af(desc) == spec_desc_af(ab)
                    && spec_desc_ng(desc) == spec_desc_ng(ab)
                    && spec_desc_pxn(desc) == spec_desc_pxn(ab)
                    && spec_desc_uxn(desc) == spec_desc_uxn(ab)
                    && (spec_is_wx_safe(desc) <==> spec_is_wx_safe(ab))
            )) by (bit_vector)
                requires desc == (pa | ab | VALID | typ), typ == 0u64;
        } else {
            assert(typ == PAGE);
            assert((desc & TABLE) != 0u64) by (bit_vector)
                requires desc == (pa | ab | VALID | typ), typ == PAGE;
            assert(spec_is_valid_pa(pa) && spec_attrs_only(ab) ==> (
                spec_desc_pa(desc) == pa
                    && spec_desc_attr_indx(desc) == spec_desc_attr_indx(ab)
                    && spec_desc_ap(desc) == spec_desc_ap(ab)
                    && spec_desc_is_ro(desc) == spec_desc_is_ro(ab)
                    && spec_desc_is_user(desc) == spec_desc_is_user(ab)
                    && spec_desc_sh(desc) == spec_desc_sh(ab)
                    && spec_desc_af(desc) == spec_desc_af(ab)
                    && spec_desc_ng(desc) == spec_desc_ng(ab)
                    && spec_desc_pxn(desc) == spec_desc_pxn(ab)
                    && spec_desc_uxn(desc) == spec_desc_uxn(ab)
                    && (spec_is_wx_safe(desc) <==> spec_is_wx_safe(ab))
            )) by (bit_vector)
                requires desc == (pa | ab | VALID | typ), typ == PAGE;
        }
    }
    desc
}

/// Check whether `[a_base, a_base + a_size)` and `[b_base, b_base + b_size)` overlap (or return true on overflow).
pub fn ranges_overlap(a_base: u64, a_size: u64, b_base: u64, b_size: u64) -> (overlaps: bool)
    ensures
        !overlaps <==> spec_ranges_disjoint(a_base as int, a_size as int, b_base as int, b_size as int),
{
    if a_size > u64::MAX - a_base || b_size > u64::MAX - b_base {
        return true;
    }
    if a_size == 0 || b_size == 0 {
        return false;
    }
    !(a_base + a_size <= b_base || b_base + b_size <= a_base)
}

fn pt_new_table(zone: &mut Zone) -> (res: Option<Pfn>)
    requires
        old(zone).spec_wf(),
    ensures
        final(zone).spec_wf(),
        res.is_some() ==> ({
            let p = res.unwrap();
            old(zone).spec_base_pfn() <= p
                && p < old(zone).spec_base_pfn() + old(zone).spec_nr_pages()
                && p <= crate::pgtable::MAX_PFN_48
        }),
{
    let pfn = pt_alloc_page(zone)?;
    let mut i: usize = 0;
    while i < ENTRIES
        invariant
            0 <= i <= ENTRIES,
            zone.spec_wf(),
        decreases ENTRIES - i,
    {
        pt_write_entry(zone, pfn, i, 0);
        i += 1;
    }
    // `pfn` in physical RAM on a 48-bit machine is well below MAX_PFN_48 unless host-sim,
    // wait: on host test arenas `base_pfn` is e.g. `0x40000`, also <= MAX_PFN_48; let's check dynamically if needed.
    if (pfn as u64) > MAX_PFN_48 {
        pt_free_page(zone, pfn);
        return None;
    }
    Some(pfn)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn pt_read_entry_geom(base: usize, np: usize, va_base: usize, pfn: Pfn, idx: usize) -> (e: u64)
    requires
        idx < ENTRIES,
    ensures
        // purely reads entry slot; no state mutation. Outside the zone there is none.
        (pfn < base || pfn - base >= np) ==> e == 0,
{
    proof { lemma_pgtable_constants(); }
    if pfn < base || pfn - base >= np {
        return 0;
    }
    let off = pfn - base;
    if off > usize::MAX / PAGE_SIZE {
        return 0;
    }
    let byte_off = off * PAGE_SIZE;
    if va_base > usize::MAX - byte_off {
        return 0;
    }
    let page_va = va_base + byte_off;
    if page_va > usize::MAX - PAGE_SIZE {
        return 0;
    }
    proof {
        assert(page_va + (idx * 8) <= usize::MAX) by (nonlinear_arith)
            requires
                idx < 512usize,
                page_va + 4096 <= usize::MAX;
    }
    // SAFETY: `idx < ENTRIES` (512 u64 slots = 4096-byte page frame in `zone`).
    unsafe { phys_read::<u64>(page_va + idx * 8) }
}

fn pt_write_entry_geom(base: usize, np: usize, va_base: usize, pfn: Pfn, idx: usize, val: u64)
    requires
        idx < ENTRIES,
{
    proof { lemma_pgtable_constants(); }
    if pfn < base || pfn - base >= np {
        return;
    }
    let off = pfn - base;
    if off > usize::MAX / PAGE_SIZE {
        return;
    }
    let byte_off = off * PAGE_SIZE;
    if va_base > usize::MAX - byte_off {
        return;
    }
    let page_va = va_base + byte_off;
    if page_va > usize::MAX - PAGE_SIZE {
        return;
    }
    proof {
        assert(page_va + (idx * 8) <= usize::MAX) by (nonlinear_arith)
            requires
                idx < 512usize,
                page_va + 4096 <= usize::MAX;
    }
    // SAFETY: `idx < ENTRIES` (512 u64 slots = 4096-byte page frame in `zone`).
    unsafe { phys_write::<u64>(page_va + idx * 8, val) };
}

fn pt_read_entry(zone: &Zone, pfn: Pfn, idx: usize) -> u64
    requires
        zone.spec_wf(),
        idx < ENTRIES,
    ensures
        // purely reads entry slot; no state mutation
        true,
{
    pt_read_entry_geom(zone.base_pfn(), zone.nr_pages(), zone.va_base(), pfn, idx)
}

fn pt_write_entry(zone: &mut Zone, pfn: Pfn, idx: usize, val: u64)
    requires
        old(zone).spec_wf(),
        idx < ENTRIES,
    ensures
        final(zone).spec_wf(),
        final(zone).spec_base_pfn() == old(zone).spec_base_pfn(),
        final(zone).spec_nr_pages() == old(zone).spec_nr_pages(),
        final(zone).spec_va_base() == old(zone).spec_va_base(),
        final(zone).spec_nr_free() == old(zone).spec_nr_free(),
{
    pt_write_entry_geom(zone.base_pfn(), zone.nr_pages(), zone.va_base(), pfn, idx, val);
}

fn pt_alloc_page(zone: &mut Zone) -> (res: Option<Pfn>)
    requires
        old(zone).spec_wf(),
    ensures
        final(zone).spec_wf(),
        res.is_some() ==> ({
            let p = res.unwrap();
            old(zone).spec_base_pfn() <= p
                && p < old(zone).spec_base_pfn() + old(zone).spec_nr_pages()
        }),
{
    proof { crate::buddy::lemma_order_powers(0); }
    zone.alloc_pages(0)
}

fn pt_free_page(zone: &mut Zone, pfn: Pfn)
    requires
        old(zone).spec_wf(),
    ensures
        final(zone).spec_wf(),
{
    zone.free_pages(pfn, 0);
}

pub open spec fn spec_page_align_down(va: u64) -> u64 {
    (va - (va % (PAGE_SIZE as u64))) as u64
}

pub open spec fn spec_pt_walk(m: Map<u64, (u64, Attrs)>, va: u64) -> Option<(u64, Attrs)> {
    let page = spec_page_align_down(va);
    if m.dom().contains(page) {
        let (pa, attrs) = m[page];
        Some(((pa + (va % (PAGE_SIZE as u64))) as u64, attrs))
    } else {
        None
    }
}

pub open spec fn spec_pt_map(
    m: Map<u64, (u64, Attrs)>,
    va: u64,
    pa: u64,
    pages: nat,
    attrs: Attrs,
) -> Map<u64, (u64, Attrs)>
    decreases pages,
{
    if pages == 0 {
        m
    } else {
        let idx = (pages - 1) as nat;
        let p = (va + idx * (PAGE_SIZE as nat)) as u64;
        let q = (pa + idx * (PAGE_SIZE as nat)) as u64;
        spec_pt_map(m, va, pa, idx, attrs).insert(p, (q, attrs))
    }
}

pub open spec fn spec_pt_unmap_page(m: Map<u64, (u64, Attrs)>, va: u64) -> Map<u64, (u64, Attrs)> {
    m.remove(spec_page_align_down(va))
}

pub open spec fn spec_pt_protect(
    m: Map<u64, (u64, Attrs)>,
    va: u64,
    pages: nat,
    attrs: Attrs,
) -> Map<u64, (u64, Attrs)>
    decreases pages,
{
    if pages == 0 {
        m
    } else {
        let idx = (pages - 1) as nat;
        let m_prev = spec_pt_protect(m, va, idx, attrs);
        let p = (va + idx * (PAGE_SIZE as nat)) as u64;
        if m_prev.dom().contains(p) {
            m_prev.insert(p, (m_prev[p].0, attrs))
        } else {
            m_prev
        }
    }
}

proof fn lemma_spec_pt_map_lookup(
    m: Map<u64, (u64, Attrs)>,
    va: u64,
    pa: u64,
    pages: nat,
    attrs: Attrs,
    page: u64,
)
    requires
        (va % (PAGE_SIZE as u64)) == 0,
        (pa % (PAGE_SIZE as u64)) == 0,
        (page % (PAGE_SIZE as u64)) == 0,
        (va as nat) + pages * (PAGE_SIZE as nat) <= u64::MAX as nat,
        (pa as nat) + pages * (PAGE_SIZE as nat) <= u64::MAX as nat,
    ensures
        ({
            let m1 = spec_pt_map(m, va, pa, pages, attrs);
            if (va as nat) <= (page as nat) && (page as nat) < (va as nat) + pages * (PAGE_SIZE as nat) {
                m1.dom().contains(page)
                    && m1[page] == ((((pa as nat) + ((page as nat) - (va as nat))) as u64), attrs)
            } else {
                m1.dom().contains(page) == m.dom().contains(page)
                    && (m.dom().contains(page) ==> m1[page] == m[page])
            }
        }),
    decreases pages,
{
    lemma_pgtable_constants();
    if pages > 0 {
        let idx = (pages - 1) as nat;
        lemma_spec_pt_map_lookup(m, va, pa, idx, attrs, page);
        let p = (va + idx * (PAGE_SIZE as nat)) as u64;
        if (va as nat) <= (page as nat) && (page as nat) < (va as nat) + pages * (PAGE_SIZE as nat) {
            if (page as nat) >= (va as nat) + idx * (PAGE_SIZE as nat) {
                assert(((page as nat) - (va as nat)) % 4096 == 0) by (nonlinear_arith)
                    requires
                        (page as nat) % 4096 == 0,
                        (va as nat) % 4096 == 0,
                        va <= page;
                assert((page as nat) == (va as nat) + idx * 4096) by (nonlinear_arith)
                    requires
                        ((page as nat) - (va as nat)) % 4096 == 0,
                        (page as nat) >= (va as nat) + idx * 4096,
                        (page as nat) < (va as nat) + (idx + 1) * 4096;
                assert(page == p);
            }
        }
    }
}

proof fn lemma_spec_pt_protect_lookup(
    m: Map<u64, (u64, Attrs)>,
    va: u64,
    pages: nat,
    attrs: Attrs,
    page: u64,
)
    requires
        (va % (PAGE_SIZE as u64)) == 0,
        (page % (PAGE_SIZE as u64)) == 0,
        (va as nat) + pages * (PAGE_SIZE as nat) <= u64::MAX as nat,
    ensures
        ({
            let m1 = spec_pt_protect(m, va, pages, attrs);
            m1.dom().contains(page) == m.dom().contains(page)
                && (m.dom().contains(page) ==> (
                    if (va as nat) <= (page as nat) && (page as nat) < (va as nat) + pages * (PAGE_SIZE as nat) {
                        m1[page] == (m[page].0, attrs)
                    } else {
                        m1[page] == m[page]
                    }
                ))
        }),
    decreases pages,
{
    lemma_pgtable_constants();
    if pages > 0 {
        let idx = (pages - 1) as nat;
        lemma_spec_pt_protect_lookup(m, va, idx, attrs, page);
        let p = (va + idx * (PAGE_SIZE as nat)) as u64;
        if (va as nat) <= (page as nat) && (page as nat) < (va as nat) + pages * (PAGE_SIZE as nat)
            && (page as nat) >= (va as nat) + idx * (PAGE_SIZE as nat)
        {
            assert(((page as nat) - (va as nat)) % 4096 == 0) by (nonlinear_arith)
                requires
                    (page as nat) % 4096 == 0,
                    (va as nat) % 4096 == 0,
                    va <= page;
            assert((page as nat) == (va as nat) + idx * 4096) by (nonlinear_arith)
                requires
                    ((page as nat) - (va as nat)) % 4096 == 0,
                    (page as nat) >= (va as nat) + idx * 4096,
                    (page as nat) < (va as nat) + (idx + 1) * 4096;
            assert(page == p);
        }
    }
}

/// Live theorem: W^X and UXN/PXN isolation on AArch64 leaf descriptors.
pub proof fn theorem_pgtable_wx_and_uxn_pxn_isolation(pa: u64, attrs: Attrs, level: usize)
    requires
        level < LEVELS,
        spec_is_valid_pa(pa),
        attrs.spec_attrs_only(),
    ensures
        ({
            let desc = encode_leaf_desc_spec(pa, attrs, level);
            (attrs.spec_is_wx_safe() <==> spec_is_wx_safe(desc))
                && (spec_is_wx_safe(desc) <==> (spec_desc_is_ro(desc) || (spec_desc_pxn(desc) && spec_desc_uxn(desc))))
                && (spec_desc_uxn(desc) == attrs.spec_uxn())
                && (spec_desc_pxn(desc) == attrs.spec_pxn())
                && (spec_desc_is_user(desc) == attrs.spec_is_user())
                && (spec_desc_pa(desc) == pa)
        }),
{
    lemma_pgtable_constants();
    let typ: u64 = if level == LEVELS - 1 { PAGE } else { 0 };
    let ab = attrs.0;
    let desc = pa | ab | VALID | typ;
    assert(desc == encode_leaf_desc_spec(pa, attrs, level));
    assert(
        (spec_is_wx_safe(ab) <==> spec_is_wx_safe(desc))
            && (spec_is_wx_safe(desc) <==> (spec_desc_is_ro(desc) || (spec_desc_pxn(desc) && spec_desc_uxn(desc))))
            && (spec_desc_uxn(desc) == spec_desc_uxn(ab))
            && (spec_desc_pxn(desc) == spec_desc_pxn(ab))
            && (spec_desc_is_user(desc) == spec_desc_is_user(ab))
            && (spec_desc_pa(desc) == pa)
    ) by (bit_vector)
        requires
            desc == (pa | ab | VALID | typ),
            typ == 0u64 || typ == PAGE,
            spec_is_valid_pa(pa),
            spec_attrs_only(ab);
}

/// Live theorem: functional lookup equivalence of `spec_pt_map`, `spec_pt_unmap_page`,
/// and `spec_pt_protect` together with descriptor PA/attribute round-trip.
pub proof fn theorem_pgtable_map_unmap_protect_lookup_equiv(
    m: Map<u64, (u64, Attrs)>,
    va: u64,
    pa: u64,
    pages: nat,
    attrs: Attrs,
    new_attrs: Attrs,
    qva: u64,
)
    requires
        (va % (PAGE_SIZE as u64)) == 0,
        (pa % (PAGE_SIZE as u64)) == 0,
        (va as nat) + pages * (PAGE_SIZE as nat) <= u64::MAX as nat,
        (pa as nat) + pages * (PAGE_SIZE as nat) <= u64::MAX as nat,
        spec_is_valid_pa(pa),
        attrs.spec_attrs_only(),
        new_attrs.spec_attrs_only(),
    ensures
        ({
            let m1 = spec_pt_map(m, va, pa, pages, attrs);
            let page = spec_page_align_down(qva);
            if (va as nat) <= (page as nat) && (page as nat) < (va as nat) + pages * (PAGE_SIZE as nat) {
                spec_pt_walk(m1, qva) == Some((((pa + (page - va) + (qva % (PAGE_SIZE as u64))) as u64), attrs))
            } else {
                spec_pt_walk(m1, qva) == spec_pt_walk(m, qva)
            }
        }),
        ({
            let m2 = spec_pt_unmap_page(m, va);
            if spec_page_align_down(qva) == spec_page_align_down(va) {
                spec_pt_walk(m2, qva).is_none()
            } else {
                spec_pt_walk(m2, qva) == spec_pt_walk(m, qva)
            }
        }),
        ({
            let m3 = spec_pt_protect(m, va, pages, new_attrs);
            let page = spec_page_align_down(qva);
            match spec_pt_walk(m, qva) {
                None => spec_pt_walk(m3, qva).is_none(),
                Some((qpa, qattrs)) => {
                    if (va as nat) <= (page as nat) && (page as nat) < (va as nat) + pages * (PAGE_SIZE as nat) {
                        spec_pt_walk(m3, qva) == Some((qpa, new_attrs))
                    } else {
                        spec_pt_walk(m3, qva) == Some((qpa, qattrs))
                    }
                }
            }
        }),
{
    lemma_pgtable_constants();
    let page = spec_page_align_down(qva);
    assert((page % 4096u64) == 0u64) by (nonlinear_arith)
        requires page == (qva - (qva % 4096u64)) as u64;
    let va0 = spec_page_align_down(va);
    assert((va0 % 4096u64) == 0u64) by (nonlinear_arith)
        requires (va % 4096u64) == 0u64, va0 == (va - (va % 4096u64)) as u64;
    assert(va0 == va);
    lemma_spec_pt_map_lookup(m, va, pa, pages, attrs, page);
    lemma_spec_pt_protect_lookup(m, va, pages, new_attrs, page);
}

pub fn index(va: u64, level: usize) -> (idx: usize)
    requires
        level < LEVELS,
    ensures
        idx == spec_index(va, level),
        idx < ENTRIES,
{
    let shift = PAGE_SHIFT + 9 * (LEVELS - 1 - level);
    let idx = ((va >> shift) & (ENTRIES as u64 - 1)) as usize;
    proof {
        lemma_pgtable_constants();
        let s = shift as u64;
        assert(s == 39u64 || s == 30u64 || s == 21u64 || s == 12u64);
        assert(((va >> s) & 511u64) < 512u64) by (bit_vector)
            requires s == 39u64 || s == 30u64 || s == 21u64 || s == 12u64;
    }
    idx
}

pub fn level_size(level: usize) -> (sz: u64)
    requires
        level < LEVELS,
    ensures
        sz == spec_level_size(level),
        sz >= 4096u64,
        sz >= PAGE_SIZE as u64,
        (sz & ((sz - 1) as u64)) == 0u64,
        sz % (PAGE_SIZE as u64) == 0u64,
{
    proof { lemma_level_size_props(level); }
    1u64 << (PAGE_SHIFT + 9 * (LEVELS - 1 - level))
}

/// A root table and everything below it.
pub struct PageTables {
    pub root: Pfn,
    pub tables: usize, // frames spent on tables, for accounting
}

impl PageTables {
    pub fn new(zone: &mut Zone) -> (res: Option<PageTables>)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            res.is_some() ==> res.unwrap().tables == 1usize,
    {
        let root = pt_new_table(zone)?;
        Some(PageTables { root, tables: 1 })
    }

    /// Physical address of the root, for TTBRn.
    pub fn root_pa(&self) -> (pa: u64)
        ensures
            pa == ((self.root as u64) << (PAGE_SHIFT as u64)),
            spec_is_valid_pfn(self.root) ==> spec_is_valid_pa(pa),
    {
        proof {
            lemma_pgtable_constants();
            if spec_is_valid_pfn(self.root) {
                lemma_pa_pfn_roundtrip(self.root);
            }
        }
        (self.root as u64) << PAGE_SHIFT
    }

    /// Map `[va, va + size)` to `[pa, pa + size)` with `attrs`, using the
    /// largest descriptor the alignment of each step permits. Returns false
    /// if a table could not be allocated (the map is left partial).
    pub fn map(&mut self, zone: &mut Zone, va: u64, pa: u64, size: u64, attrs: Attrs) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables >= old(self).tables,
    {
        proof { lemma_pgtable_constants(); }
        let ps = PAGE_SIZE as u64;
        if va % ps != 0 || pa % ps != 0 || size % ps != 0
            || size > u64::MAX - va || size > u64::MAX - pa
        {
            return false;
        }
        let mut off = 0u64;
        while off < size
            invariant
                zone.spec_wf(),
                self.root == old(self).root,
                self.tables >= old(self).tables,
                ps == 4096u64,
                va % ps == 0,
                pa % ps == 0,
                size % ps == 0,
                va + size <= u64::MAX,
                pa + size <= u64::MAX,
                off <= size,
                off % ps == 0,
                spec_ranges_disjoint(va as int, off as int, va + off, size - off),
            decreases size - off,
        {
            let v = va + off;
            let p = pa + off;
            // the largest level whose block size divides both addresses and fits
            let mut level: usize = 1;
            while level < LEVELS - 1
                invariant
                    1 <= level <= LEVELS - 1,
                    off < size,
                ensures
                    level < LEVELS - 1 ==> (v % spec_level_size(level) == 0u64
                        && p % spec_level_size(level) == 0u64
                        && size - off >= spec_level_size(level)),
                decreases (LEVELS - 1) - level,
            {
                let bs = level_size(level);
                if v % bs == 0 && p % bs == 0 && size - off >= bs {
                    break;
                }
                level += 1;
            }
            proof {
                lemma_level_size_props(level);
                let step_sz = spec_level_size(level);
                if level < LEVELS - 1 {
                    assert(v % step_sz == 0u64 && p % step_sz == 0u64 && size - off >= step_sz);
                } else {
                    assert(step_sz == 4096u64);
                    assert(size - off >= 4096u64) by (nonlinear_arith)
                        requires
                            off < size,
                            size % 4096u64 == 0u64,
                            off % 4096u64 == 0u64;
                }
            }
            if !self.set(zone, v, p, level, attrs) {
                return false;
            }
            let bs = level_size(level);
            proof {
                assert(((off + bs) as int) % (ps as int) == 0) by (nonlinear_arith)
                    requires
                        (off as int) % (ps as int) == 0,
                        (bs as int) % (ps as int) == 0,
                        ps == 4096u64,
                        bs <= size - off,
                        off + bs <= u64::MAX;
            }
            off += bs;
        }
        true
    }

    fn set(&mut self, zone: &mut Zone, va: u64, pa: u64, target: usize, attrs: Attrs) -> (ok: bool)
        requires
            old(zone).spec_wf(),
            target < LEVELS,
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables >= old(self).tables,
    {
        let mut table = self.root;
        let mut level: usize = 0;
        while level < target
            invariant
                zone.spec_wf(),
                0 <= level <= target,
                target < LEVELS,
                self.root == old(self).root,
                self.tables >= old(self).tables,
            decreases target - level,
        {
            let idx = index(va, level);
            let e = pt_read_entry(&*zone, table, idx);
            let next = if (e & VALID) != 0 && (e & TABLE) != 0 {
                decode_desc_pfn(e)
            } else {
                let pfn = match pt_new_table(zone) {
                    Some(p) => p,
                    None => return false,
                };
                if self.tables < usize::MAX {
                    self.tables += 1;
                }
                pt_write_entry(zone, table, idx, encode_table_desc(pfn));
                pfn
            };
            table = next;
            level += 1;
        }
        let desc = encode_leaf_desc(pa, attrs, target);
        proof {
            if spec_is_valid_pa(pa) && attrs.spec_attrs_only() {
                theorem_pgtable_wx_and_uxn_pxn_isolation(pa, attrs, target);
            }
        }
        pt_write_entry(zone, table, index(va, target), desc);
        true
    }

    /// Walk as the hardware would: the physical address `va` maps to, or
    /// None. Block and page descriptors both resolve.
    pub fn translate(&self, zone: &Zone, va: u64) -> (res: Option<u64>)
        requires
            zone.spec_wf(),
        ensures
            !spec_is_canonical_va(va) ==> res.is_none(),
            res.is_some() ==> res.unwrap() <= MAX_PA,
    {
        if va >> VA_BITS != 0 && va >> VA_BITS != 0xffff {
            return None;
        }
        let mut table = self.root;
        let mut level: usize = 0;
        while level < LEVELS
            invariant
                zone.spec_wf(),
                0 <= level <= LEVELS,
                spec_is_canonical_va(va),
            decreases LEVELS - level,
        {
            let e = pt_read_entry(zone, table, index(va, level));
            if e & VALID == 0 {
                return None;
            }
            let is_table = level < LEVELS - 1 && e & TABLE != 0;
            if !is_table {
                let bs = level_size(level);
                let mask = (bs - 1) as u64;
                let pa = (e & ADDR_MASK & !mask) | (va & mask);
                proof {
                    lemma_level_size_props(level);
                    assert(pa <= MAX_PA) by (bit_vector)
                        requires
                            mask == ((bs - 1) as u64),
                            pa == ((e & ADDR_MASK & !mask) | (va & mask)),
                            bs == 0x80_0000_0000u64
                                || bs == 0x4000_0000u64
                                || bs == 0x20_0000u64
                                || bs == 0x1000u64;
                }
                return Some(pa);
            }
            table = decode_desc_pfn(e);
            level += 1;
        }
        None
    }

    /// Remove the page-level mapping of one page (blocks are not split).
    /// Walk L0->L1->L2 without allocating or locking `Zone`, returning the L3 table PFN if present.
    pub fn find_l3_table_geom(&self, base: usize, np: usize, va_base: usize, va: u64) -> Option<usize> {
        let mut table = self.root;
        let mut level: usize = 0;
        while level < LEVELS - 1
            invariant
                0 <= level <= LEVELS - 1,
            decreases (LEVELS - 1) - level,
        {
            let e = pt_read_entry_geom(base, np, va_base, table, index(va, level));
            if e & VALID == 0 || e & TABLE == 0 {
                return None;
            }
            table = decode_desc_pfn(e);
            level += 1;
        }
        Some(table)
    }

    /// The raw L3 entry of `va` in a cached L3 table PFN.
    pub fn read_l3_entry_geom(&self, base: usize, np: usize, va_base: usize, l3_pfn: usize, va: u64) -> (e: u64)
        ensures
            (l3_pfn < base || l3_pfn - base >= np) ==> e == 0,
    {
        pt_read_entry_geom(base, np, va_base, l3_pfn, index(va, LEVELS - 1))
    }

    /// Write a raw L3 entry directly into a cached L3 table PFN (`0` unmaps) without locking `Zone`.
    pub fn write_l3_entry_geom(&self, base: usize, np: usize, va_base: usize, l3_pfn: usize, va: u64, entry: u64) {
        pt_write_entry_geom(base, np, va_base, l3_pfn, index(va, LEVELS - 1), entry);
    }

    /// Write an L3 4 KiB leaf mapping directly into a cached L3 table PFN (`0` unmaps) without locking `Zone`.
    pub fn write_l3_leaf_geom(&self, base: usize, np: usize, va_base: usize, l3_pfn: usize, va: u64, pa: u64, attrs: Attrs) {
        pt_write_entry_geom(base, np, va_base, l3_pfn, index(va, LEVELS - 1), encode_leaf_desc(pa, attrs, LEVELS - 1));
    }

    /// Write an L3 4 KiB leaf mapping without locking `Zone` only if the existing L3 slot is zero.
    pub fn write_l3_leaf_if_empty_geom(&self, base: usize, np: usize, va_base: usize, l3_pfn: usize, va: u64, pa: u64, attrs: Attrs) -> (mapped: bool) {
        let idx = index(va, LEVELS - 1);
        if pt_read_entry_geom(base, np, va_base, l3_pfn, idx) != 0 {
            return false;
        }
        pt_write_entry_geom(base, np, va_base, l3_pfn, idx, encode_leaf_desc(pa, attrs, LEVELS - 1));
        true
    }

    /// Write an L3 4 KiB leaf CoW/shared mapping into both parent (only if changed) and child
    /// cached L3 table PFNs without locking `Zone`, returning `true` iff parent changed.
    pub fn cow_l3_leaf_geom(
        &self,
        base: usize,
        np: usize,
        va_base: usize,
        p_l3: usize,
        c_l3: usize,
        va: u64,
        pa: u64,
        attrs: Attrs,
        need_wp: bool,
    ) -> (changed: bool) {
        let idx = index(va, LEVELS - 1);
        let desc = encode_leaf_desc(pa, attrs, LEVELS - 1);
        let changed = if need_wp {
            let cur = pt_read_entry_geom(base, np, va_base, p_l3, idx);
            if cur == desc {
                false
            } else {
                pt_write_entry_geom(base, np, va_base, p_l3, idx, desc);
                true
            }
        } else {
            false
        };
        pt_write_entry_geom(base, np, va_base, c_l3, idx, desc);
        changed
    }

    /// Scan slots `start..end` (at most 64 entries) of page-table frame `pfn` using cached
    /// zone geometry and append every present child table PFN `(e & 3) == 3` into `out`.
    pub fn collect_table_children_geom_chunk(
        &self,
        base: usize,
        np: usize,
        va_base: usize,
        pfn: usize,
        start: usize,
        end: usize,
        out: &mut [usize; 64],
    ) -> (cnt: usize)
        requires
            start <= end,
            end <= ENTRIES,
            end - start <= 64,
        ensures
            cnt <= 64,
    {
        proof { lemma_pgtable_constants(); }
        if pfn < base || pfn - base >= np {
            return 0;
        }
        let off = pfn - base;
        if off > usize::MAX / PAGE_SIZE {
            return 0;
        }
        let byte_off = off * PAGE_SIZE;
        if va_base > usize::MAX - byte_off {
            return 0;
        }
        let page_va = va_base + byte_off;
        if page_va > usize::MAX - PAGE_SIZE {
            return 0;
        }
        let mut cnt: usize = 0;
        let mut i: usize = start;
        while i < end
            invariant
                start <= i <= end,
                cnt <= i - start,
                end <= ENTRIES,
                ENTRIES == 512usize,
                end - start <= 64,
                out@.len() == 64,
            decreases end - i,
        {
            let e = pt_read_entry_geom(base, np, va_base, pfn, i);
            if (e & 3u64) == 3u64 {
                out[cnt] = ((e & 0x0000_ffff_ffff_f000u64) >> 12u64) as usize;
                cnt += 1;
            }
            i += 1;
        }
        cnt
    }

    /// Walk L0->L1->L2 allocating intermediate page tables as needed, returning the L3 table PFN.
    pub fn ensure_l3_table(&mut self, zone: &mut Zone, va: u64) -> Option<usize>
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        let mut table = self.root;
        let mut level: usize = 0;
        while level < LEVELS - 1
            invariant
                zone.spec_wf(),
                0 <= level <= LEVELS - 1,
            decreases (LEVELS - 1) - level,
        {
            let idx = index(va, level);
            let e = pt_read_entry(&*zone, table, idx);
            if (e & VALID) != 0 {
                if (e & TABLE) == 0 {
                    return None;
                }
                table = decode_desc_pfn(e);
            } else {
                let pfn = match pt_new_table(zone) {
                    Some(p) => p,
                    None => return None,
                };
                if self.tables < usize::MAX {
                    self.tables += 1;
                }
                pt_write_entry(zone, table, idx, encode_table_desc(pfn));
                table = pfn;
            }
            level += 1;
        }
        Some(table)
    }

    /// Write an L3 4 KiB leaf mapping directly into a cached L3 table PFN.
    pub fn write_l3_leaf(&self, zone: &mut Zone, l3_pfn: usize, va: u64, pa: u64, attrs: Attrs)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        pt_write_entry(zone, l3_pfn, index(va, LEVELS - 1), encode_leaf_desc(pa, attrs, LEVELS - 1));
    }

    /// Write an L3 4 KiB leaf mapping into a cached L3 table PFN only if the slot is empty (`0`).
    pub fn write_l3_leaf_if_empty(&self, zone: &mut Zone, l3_pfn: usize, va: u64, pa: u64, attrs: Attrs) -> (mapped: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        let idx = index(va, LEVELS - 1);
        if pt_read_entry(&*zone, l3_pfn, idx) != 0 {
            return false;
        }
        pt_write_entry(zone, l3_pfn, idx, encode_leaf_desc(pa, attrs, LEVELS - 1));
        true
    }

    pub fn unmap_page(&mut self, zone: &mut Zone, va: u64) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        let mut table = self.root;
        let mut level: usize = 0;
        while level < LEVELS - 1
            invariant
                zone.spec_wf(),
                0 <= level <= LEVELS - 1,
            decreases (LEVELS - 1) - level,
        {
            let e = pt_read_entry(&*zone, table, index(va, level));
            if e & VALID == 0 || e & TABLE == 0 {
                return false;
            }
            table = decode_desc_pfn(e);
            level += 1;
        }
        pt_write_entry(zone, table, index(va, LEVELS - 1), 0);
        true
    }

    /// Read the active L2 block descriptor or L3 page/swap descriptor for `va`.
    /// Returns `Some((2, desc))` for a 2 MiB block, or `Some((3, desc))` for any non-zero L3 PTE
    /// (including non-present swap entries where bit 0 is clear).
    pub fn read_l2_or_l3_desc(&self, zone: &Zone, va: u64) -> (res: Option<(usize, u64)>)
        requires
            zone.spec_wf(),
    {
        let e0 = pt_read_entry(zone, self.root, index(va, 0));
        if (e0 & VALID) == 0 || (e0 & TABLE) == 0 {
            return None;
        }
        let l1 = decode_desc_pfn(e0);
        let e1 = pt_read_entry(zone, l1, index(va, 1));
        if (e1 & VALID) == 0 || (e1 & TABLE) == 0 {
            return None;
        }
        let l2 = decode_desc_pfn(e1);
        let e2 = pt_read_entry(zone, l2, index(va, 2));
        if (e2 & VALID) != 0 && (e2 & TABLE) == 0 {
            return Some((2usize, e2));
        }
        if (e2 & VALID) == 0 || (e2 & TABLE) == 0 {
            return None;
        }
        let l3 = decode_desc_pfn(e2);
        let e3 = pt_read_entry(zone, l3, index(va, 3));
        if e3 == 0 {
            None
        } else {
            Some((3usize, e3))
        }
    }

    /// Write a raw 64-bit L3 entry for `va` (used for swap PTEs and in-place updates).
    /// Returns `false` if allocation of intermediate tables fails or `va` is mapped as a 2 MiB block.
    pub fn write_l3_raw(&mut self, zone: &mut Zone, va: u64, desc: u64) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables >= old(self).tables,
    {
        let mut table = self.root;
        let mut level: usize = 0;
        while level < LEVELS - 1
            invariant
                zone.spec_wf(),
                self.root == old(self).root,
                self.tables >= old(self).tables,
                0 <= level <= LEVELS - 1,
            decreases (LEVELS - 1) - level,
        {
            let idx = index(va, level);
            let e = pt_read_entry(&*zone, table, idx);
            if (e & VALID) != 0 {
                if (e & TABLE) == 0 {
                    return false;
                }
                table = decode_desc_pfn(e);
            } else if desc == 0 {
                return false;
            } else {
                let pfn = match pt_new_table(zone) {
                    Some(p) => p,
                    None => return false,
                };
                if self.tables < usize::MAX {
                    self.tables += 1;
                }
                pt_write_entry(zone, table, idx, encode_table_desc(pfn));
                table = pfn;
            }
            level += 1;
        }
        pt_write_entry(zone, table, index(va, LEVELS - 1), desc);
        true
    }

    /// Update hardware leaf attributes across `[va, va + size)` while preserving each
    /// mapped page's physical frame address. Splits 2 MiB L2 blocks if encountered.
    pub fn protect(&mut self, zone: &mut Zone, va: u64, size: u64, attrs: Attrs) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables >= old(self).tables,
    {
        proof { lemma_pgtable_constants(); }
        let ps = PAGE_SIZE as u64;
        if va % ps != 0 || size % ps != 0 || size > u64::MAX - va {
            return false;
        }
        let mut off = 0u64;
        while off < size
            invariant
                zone.spec_wf(),
                self.root == old(self).root,
                self.tables >= old(self).tables,
                ps == 4096u64,
                va % ps == 0,
                size % ps == 0,
                va + size <= u64::MAX,
                off <= size,
                off % ps == 0,
            decreases size - off,
        {
            let page_va = va + off;
            if let Some((lvl, e)) = self.read_l2_or_l3_desc(&*zone, page_va) {
                if lvl == 2 {
                    if !self.split_huge_2m(zone, page_va) {
                        return false;
                    }
                }
                let e3 = if lvl == 2 {
                    match self.read_l2_or_l3_desc(&*zone, page_va) {
                        Some((l, d)) if l == 3 => d,
                        _ => e,
                    }
                } else {
                    e
                };
                if (e3 & VALID) != 0 {
                    let pa = e3 & ADDR_MASK;
                    let new_desc = encode_leaf_desc(pa, attrs, LEVELS - 1);
                    proof {
                        assert(spec_is_valid_pa(pa)) by (bit_vector)
                            requires pa == (e3 & ADDR_MASK);
                        if attrs.spec_attrs_only() {
                            theorem_pgtable_wx_and_uxn_pxn_isolation(pa, attrs, (LEVELS - 1) as usize);
                        }
                    }
                    let _ = self.write_l3_raw(zone, page_va, new_desc);
                }
            }
            off += ps;
        }
        true
    }

    /// Map a 2 MiB-aligned region (`va` and `pa` aligned to 2 MiB) as a single L2 block descriptor.
    pub fn map_huge_2m(&mut self, zone: &mut Zone, va: u64, pa: u64, attrs: Attrs) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        if (va & 0x1f_ffffu64) != 0 || (pa & 0x1f_ffffu64) != 0 {
            return false;
        }
        let mut table = self.root;
        let mut level: usize = 0;
        while level < 2
            invariant
                zone.spec_wf(),
                0 <= level <= 2,
            decreases 2 - level,
        {
            let idx = index(va, level);
            let e = pt_read_entry(&*zone, table, idx);
            if (e & VALID) != 0 {
                if (e & TABLE) == 0 {
                    return false;
                }
                table = decode_desc_pfn(e);
            } else {
                let pfn = match pt_new_table(zone) {
                    Some(p) => p,
                    None => return false,
                };
                if self.tables < usize::MAX {
                    self.tables += 1;
                }
                pt_write_entry(zone, table, idx, encode_table_desc(pfn));
                table = pfn;
            }
            level += 1;
        }
        let idx2 = index(va, 2);
        let e2 = pt_read_entry(&*zone, table, idx2);
        if (e2 & VALID) != 0 && (e2 & TABLE) != 0 {
            return false;
        }
        pt_write_entry(zone, table, idx2, encode_leaf_desc(pa, attrs, 2));
        true
    }

    /// Break-Before-Make Phase 1 for splitting a 2 MiB L2 block into 512 4 KiB L3 mappings:
    /// allocates & fills the L3 table, zeroes the live L2 block descriptor (`write 0`), and
    /// returns `Some((l2_table, idx2, l3))` so the caller can issue TLBI before `split_huge_2m_make`.
    pub fn split_huge_2m_break(&mut self, zone: &mut Zone, va_2m: u64) -> (res: Option<(usize, usize, usize)>)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables == old(self).tables,
            res.is_some() ==> res.unwrap().1 < ENTRIES,
    {
        let base_va = va_2m & !0x1f_ffffu64;
        let e0 = pt_read_entry(&*zone, self.root, index(base_va, 0));
        if (e0 & VALID) == 0 || (e0 & TABLE) == 0 {
            return None;
        }
        let e1 = pt_read_entry(&*zone, decode_desc_pfn(e0), index(base_va, 1));
        if (e1 & VALID) == 0 || (e1 & TABLE) == 0 {
            return None;
        }
        let l2_table = decode_desc_pfn(e1);
        let idx2 = index(base_va, 2);
        let e2 = pt_read_entry(&*zone, l2_table, idx2);
        if (e2 & VALID) == 0 || (e2 & TABLE) != 0 {
            return None;
        }
        let l3 = match pt_new_table(zone) {
            Some(p) => p,
            None => return None,
        };
        let masked = e2 & ADDR_MASK;
        let base_pa = masked & !0x1f_ffffu64;
        let attrs = Attrs::from_desc(e2);
        proof {
            assert(base_pa <= 0x0000_ffff_ffe0_0000u64) by (bit_vector)
                requires
                    masked == (e2 & ADDR_MASK),
                    ADDR_MASK == 0x0000_ffff_ffff_f000u64,
                    base_pa == (masked & !0x1f_ffffu64);
        }
        let mut i: usize = 0;
        while i < ENTRIES
            invariant
                zone.spec_wf(),
                0 <= i <= ENTRIES,
                ENTRIES == 512usize,
                base_pa <= 0x0000_ffff_ffe0_0000u64,
            decreases ENTRIES - i,
        {
            proof {
                assert(((i as u64) * 4096u64) < 0x20_0000u64) by (nonlinear_arith)
                    requires i < 512usize;
            }
            let sub_pa = base_pa + (i as u64) * 4096u64;
            pt_write_entry(zone, l3, i, encode_leaf_desc(sub_pa, attrs, LEVELS - 1));
            i += 1;
        }
        pt_write_entry(zone, l2_table, idx2, 0);
        Some((l2_table, idx2, l3))
    }

    /// Break-Before-Make Phase 2 for splitting a 2 MiB L2 block: installs `l3` at `l2_table[idx2]`.
    pub fn split_huge_2m_make(&mut self, zone: &mut Zone, l2_table: usize, idx2: usize, l3: usize)
        requires
            old(zone).spec_wf(),
            idx2 < ENTRIES,
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables >= old(self).tables,
    {
        pt_write_entry(zone, l2_table, idx2, encode_table_desc(l3));
        if self.tables < usize::MAX {
            self.tables += 1;
        }
    }

    /// Split a 2 MiB L2 block mapping covering `va_2m` into 512 contiguous 4 KiB L3 mappings.
    pub fn split_huge_2m(&mut self, zone: &mut Zone, va_2m: u64) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).root == old(self).root,
            final(self).tables >= old(self).tables,
    {
        match self.split_huge_2m_break(zone, va_2m) {
            Some((l2_table, idx2, l3)) => {
                self.split_huge_2m_make(zone, l2_table, idx2, l3);
                true
            }
            None => false,
        }
    }

    /// Detach an L3 table covering `va_2m` if all 512 entries are zero, without
    /// returning its frame to `zone` yet so the caller can issue TLBI before freeing.
    pub fn detach_empty_l3_at(&mut self, zone: &mut Zone, va_2m: u64) -> (freed_pfn: Option<Pfn>)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        let base_va = va_2m & !0x1f_ffffu64;
        let e0 = pt_read_entry(&*zone, self.root, index(base_va, 0));
        if (e0 & VALID) == 0 || (e0 & TABLE) == 0 {
            return None;
        }
        let e1 = pt_read_entry(&*zone, decode_desc_pfn(e0), index(base_va, 1));
        if (e1 & VALID) == 0 || (e1 & TABLE) == 0 {
            return None;
        }
        let l2_table = decode_desc_pfn(e1);
        let idx2 = index(base_va, 2);
        let e2 = pt_read_entry(&*zone, l2_table, idx2);
        if (e2 & VALID) == 0 || (e2 & TABLE) == 0 {
            return None;
        }
        let l3 = decode_desc_pfn(e2);
        let mut i: usize = 0;
        while i < ENTRIES
            invariant
                zone.spec_wf(),
                0 <= i <= ENTRIES,
                ENTRIES == 512usize,
            decreases ENTRIES - i,
        {
            if pt_read_entry(&*zone, l3, i) != 0 {
                return None;
            }
            i += 1;
        }
        pt_write_entry(zone, l2_table, idx2, 0);
        if self.tables > 0 {
            self.tables -= 1;
        }
        Some(l3)
    }

    /// Unmap a 2 MiB L2 block descriptor directly (`0`) without splitting into L3 tables.
    pub fn unmap_huge_2m(&mut self, zone: &mut Zone, va_2m: u64) -> (ok: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        let base_va = va_2m & !0x1f_ffffu64;
        let e0 = pt_read_entry(&*zone, self.root, index(base_va, 0));
        if (e0 & VALID) == 0 || (e0 & TABLE) == 0 {
            return false;
        }
        let e1 = pt_read_entry(&*zone, decode_desc_pfn(e0), index(base_va, 1));
        if (e1 & VALID) == 0 || (e1 & TABLE) == 0 {
            return false;
        }
        let l2_table = decode_desc_pfn(e1);
        let idx2 = index(base_va, 2);
        let e2 = pt_read_entry(&*zone, l2_table, idx2);
        if (e2 & VALID) == 0 || (e2 & TABLE) != 0 {
            return false;
        }
        pt_write_entry(zone, l2_table, idx2, 0);
        true
    }

    /// Free an empty L3 page-table PFN previously returned by `detach_empty_l3_at` after TLBI.
    pub fn free_detached_pfn(&self, zone: &mut Zone, l3: Pfn)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        pt_free_page(zone, l3);
    }

    /// Reclaim an L3 table covering `va_2m` if all 512 entries are zero.
    pub fn free_empty_l3_at(&mut self, zone: &mut Zone, va_2m: u64) -> (freed: bool)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
    {
        match self.detach_empty_l3_at(zone, va_2m) {
            Some(l3) => {
                pt_free_page(zone, l3);
                true
            }
            None => false,
        }
    }

    /// Read the active leaf descriptor at L1 block, L2 block, or L3 page for `va`.
    pub fn read_leaf_at(&self, zone: &Zone, va: u64) -> (res: Option<(usize, u64)>)
        requires
            zone.spec_wf(),
    {
        let mut table = self.root;
        let mut level: usize = 0;
        while level < LEVELS
            invariant
                zone.spec_wf(),
                0 <= level <= LEVELS,
            decreases LEVELS - level,
        {
            let e = pt_read_entry(zone, table, index(va, level));
            if (e & VALID) == 0 {
                return None;
            }
            let is_table = level < LEVELS - 1 && (e & TABLE) != 0;
            if !is_table {
                return Some((level, e));
            }
            table = decode_desc_pfn(e);
            level += 1;
        }
        None
    }

    /// Walk all valid descriptors reachable from `self.root` and count any leaf
    /// descriptor that violates W^X (`!Attrs::from_desc(e).is_wx_safe()`).
    pub fn count_rwx_leaves(&self, zone: &Zone) -> (rwx: usize)
        requires
            zone.spec_wf(),
    {
        let mut rwx: usize = 0;
        let mut i0: usize = 0;
        while i0 < ENTRIES
            invariant
                zone.spec_wf(),
                0 <= i0 <= ENTRIES,
                ENTRIES == 512usize,
            decreases ENTRIES - i0,
        {
            let e0 = pt_read_entry(zone, self.root, i0);
            if (e0 & VALID) != 0 && (e0 & TABLE) != 0 {
                let l1 = decode_desc_pfn(e0);
                let mut i1: usize = 0;
                while i1 < ENTRIES
                    invariant
                        zone.spec_wf(),
                        0 <= i1 <= ENTRIES,
                        ENTRIES == 512usize,
                    decreases ENTRIES - i1,
                {
                    let e1 = pt_read_entry(zone, l1, i1);
                    if (e1 & VALID) != 0 {
                        if (e1 & TABLE) == 0 {
                            if !Attrs::from_desc(e1).is_wx_safe() {
                                rwx = rwx.saturating_add(1);
                            }
                        } else {
                            let l2 = decode_desc_pfn(e1);
                            let mut i2: usize = 0;
                            while i2 < ENTRIES
                                invariant
                                    zone.spec_wf(),
                                    0 <= i2 <= ENTRIES,
                                    ENTRIES == 512usize,
                                decreases ENTRIES - i2,
                                {
                                    let e2 = pt_read_entry(zone, l2, i2);
                                    if (e2 & VALID) != 0 {
                                        if (e2 & TABLE) == 0 {
                                            if !Attrs::from_desc(e2).is_wx_safe() {
                                                rwx = rwx.saturating_add(1);
                                            }
                                        } else {
                                            let l3 = decode_desc_pfn(e2);
                                            let mut i3: usize = 0;
                                            while i3 < ENTRIES
                                                invariant
                                                    zone.spec_wf(),
                                                    0 <= i3 <= ENTRIES,
                                                    ENTRIES == 512usize,
                                                decreases ENTRIES - i3,
                                            {
                                                let e3 = pt_read_entry(zone, l3, i3);
                                                if (e3 & VALID) != 0 && !Attrs::from_desc(e3).is_wx_safe() {
                                                    rwx = rwx.saturating_add(1);
                                                }
                                                i3 += 1;
                                            }
                                        }
                                    }
                                    i2 += 1;
                                }
                        }
                    }
                    i1 += 1;
                }
            }
            i0 += 1;
        }
        rwx
    }
}

/// The kernel's high half: VA = LINEAR_BASE + PA, as the C tree's linear map
/// (PAGE_OFFSET) does, so `pa <-> va` is one addition each way.
pub const LINEAR_BASE: u64 = 0xffff_0000_0000_0000;

pub const VMALLOC_FREE_CAP: usize = 128;

/// A vmalloc-style area: virtually contiguous pages that need not be
/// physically contiguous, carved from a fixed window above the linear map,
/// with sorted coalescing VA free-range recycling and guard pages.
pub struct Vmalloc {
    next: u64,
    pub base: u64,
    pub end: u64,
    pub pages_mapped: usize,
    free_vas: [u64; VMALLOC_FREE_CAP],
    free_spans: [u64; VMALLOC_FREE_CAP],
    free_len: usize,
}

impl Vmalloc {
    pub closed spec fn spec_next(&self) -> u64 {
        self.next
    }

    pub closed spec fn spec_base(&self) -> u64 {
        self.base
    }

    pub closed spec fn spec_end(&self) -> u64 {
        self.end
    }

    pub closed spec fn spec_pages_mapped(&self) -> usize {
        self.pages_mapped
    }

    pub closed spec fn spec_free_len(&self) -> usize {
        self.free_len
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_base() <= self.spec_next()
            && self.spec_next() <= self.spec_end()
            && (self.spec_base() % (PAGE_SIZE as u64)) == 0u64
            && (self.spec_next() % (PAGE_SIZE as u64)) == 0u64
            && self.spec_free_len() <= VMALLOC_FREE_CAP
    }

    pub const fn new(base: u64, end: u64) -> (vm: Vmalloc)
        ensures
            vm.spec_base() == base,
            vm.spec_end() == end,
            vm.spec_next() == base,
            vm.spec_pages_mapped() == 0usize,
            vm.spec_free_len() == 0usize,
    {
        Vmalloc {
            next: base,
            base,
            end,
            pages_mapped: 0,
            free_vas: [0u64; VMALLOC_FREE_CAP],
            free_spans: [0u64; VMALLOC_FREE_CAP],
            free_len: 0,
        }
    }

    fn take_free_span(&mut self, span: u64) -> (res: Option<u64>)
        requires
            old(self).spec_wf(),
            span > 0,
            (span % 4096u64) == 0u64,
        ensures
            final(self).spec_wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).next == old(self).next,
            final(self).pages_mapped == old(self).pages_mapped,
            res.is_some() ==> (res.unwrap() % 4096u64) == 0u64 && res.unwrap() >= final(self).base && span <= final(self).next && res.unwrap() <= final(self).next - span,
    {
        proof { lemma_pgtable_constants(); }
        let mut best_idx: usize = self.free_len;
        let mut best_span: u64 = u64::MAX;
        let mut i: usize = 0;
        while i < self.free_len
            invariant
                0 <= i <= self.free_len,
                self.free_len <= VMALLOC_FREE_CAP,
                best_idx <= self.free_len,
                best_idx < self.free_len ==> (
                    self.free_spans[best_idx as int] >= span
                    && self.free_vas[best_idx as int] >= self.base
                    && self.free_spans[best_idx as int] <= self.next
                    && self.free_vas[best_idx as int] <= self.next - self.free_spans[best_idx as int]
                    && (self.free_vas[best_idx as int] % 4096u64) == 0u64
                ),
            decreases self.free_len - i,
        {
            let s = self.free_spans[i];
            let v = self.free_vas[i];
            if s >= span && v >= self.base && s <= self.next && v <= self.next - s && (v % 4096u64) == 0
                && (best_idx == self.free_len || s < best_span)
            {
                best_idx = i;
                best_span = s;
            }
            i += 1;
        }
        if best_idx >= self.free_len {
            return None;
        }
        let va = self.free_vas[best_idx];
        let rem = self.free_spans[best_idx] - span;
        if rem == 0 {
            let mut j = best_idx;
            while j + 1 < self.free_len
                invariant
                    best_idx <= j < self.free_len,
                    self.free_len <= VMALLOC_FREE_CAP,
                decreases self.free_len - j,
            {
                self.free_vas[j] = self.free_vas[j + 1];
                self.free_spans[j] = self.free_spans[j + 1];
                j += 1;
            }
            self.free_len -= 1;
        } else {
            self.free_vas[best_idx] = va + span;
            self.free_spans[best_idx] = rem;
        }
        Some(va)
    }

    fn push_free_span(&mut self, va: u64, span: u64)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).pages_mapped == old(self).pages_mapped,
    {
        proof { lemma_pgtable_constants(); }
        if span == 0 || (va % 4096u64) != 0 || (span % 4096u64) != 0 {
            return;
        }
        if va < self.base || span > self.next || va > self.next - span {
            return;
        }
        let mut new_va = va;
        let mut new_span = span;
        let mut pos: usize = 0;
        while pos < self.free_len && self.free_vas[pos] < new_va
            invariant
                0 <= pos <= self.free_len,
                self.free_len <= VMALLOC_FREE_CAP,
            decreases self.free_len - pos,
        {
            pos += 1;
        }
        if pos > 0 {
            let pva = self.free_vas[pos - 1];
            let psp = self.free_spans[pos - 1];
            if pva >= self.base && (pva % 4096u64) == 0 && (psp % 4096u64) == 0
                && psp <= new_va && pva == new_va - psp && psp <= u64::MAX - new_span
            {
                new_va = pva;
                new_span = psp + new_span;
                let mut j = pos - 1;
                while j + 1 < self.free_len
                    invariant
                        pos - 1 <= j < self.free_len,
                        self.free_len <= VMALLOC_FREE_CAP,
                    decreases self.free_len - j,
                {
                    self.free_vas[j] = self.free_vas[j + 1];
                    self.free_spans[j] = self.free_spans[j + 1];
                    j += 1;
                }
                self.free_len -= 1;
                pos -= 1;
            }
        }
        if pos < self.free_len {
            let nva = self.free_vas[pos];
            let nsp = self.free_spans[pos];
            if (nsp % 4096u64) == 0 && new_span <= nva && new_va == nva - new_span && nsp <= u64::MAX - new_span {
                new_span += nsp;
                let mut j = pos;
                while j + 1 < self.free_len
                    invariant
                        pos <= j < self.free_len,
                        self.free_len <= VMALLOC_FREE_CAP,
                    decreases self.free_len - j,
                {
                    self.free_vas[j] = self.free_vas[j + 1];
                    self.free_spans[j] = self.free_spans[j + 1];
                    j += 1;
                }
                self.free_len -= 1;
            }
        }
        if new_va >= self.base && (new_va % 4096u64) == 0 && new_span <= self.next && new_va == self.next - new_span {
            self.next = new_va;
            return;
        }
        if self.free_len < VMALLOC_FREE_CAP {
            let mut j = self.free_len;
            while j > pos
                invariant
                    pos <= j <= self.free_len,
                    self.free_len < VMALLOC_FREE_CAP,
                decreases j - pos,
            {
                self.free_vas[j] = self.free_vas[j - 1];
                self.free_spans[j] = self.free_spans[j - 1];
                j -= 1;
            }
            self.free_vas[pos] = new_va;
            self.free_spans[pos] = new_span;
            self.free_len += 1;
        }
    }

    fn alloc_va_span(&mut self, span: u64) -> (res: Option<(u64, bool)>)
        requires
            old(self).spec_wf(),
            span > 0,
            (span % 4096u64) == 0u64,
        ensures
            final(self).spec_wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).pages_mapped == old(self).pages_mapped,
            res.is_some() ==> ({
                let (va, _from_bump) = res.unwrap();
                final(self).base <= va && span <= final(self).next && va <= final(self).next - span && (va % 4096u64) == 0u64
            }),
    {
        proof { lemma_pgtable_constants(); }
        if let Some(va) = self.take_free_span(span) {
            return Some((va, false));
        }
        let va = self.next;
        if va > self.end || span > self.end - va {
            return None;
        }
        let next_va = va + span;
        proof {
            assert((next_va % 4096u64) == 0u64) by (nonlinear_arith)
                requires next_va == va + span, (va % 4096u64) == 0u64, (span % 4096u64) == 0u64;
        }
        self.next = next_va;
        Some((va, true))
    }

    fn unmap_span_pages(&mut self, pt: &mut PageTables, zone: &mut Zone, va: u64, pages: usize)
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
            pages <= (u64::MAX / 4096u64) as usize,
        ensures
            final(zone).spec_wf(),
            final(self).spec_wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).next == old(self).next,
            final(self).free_len == old(self).free_len,
    {
        proof { lemma_pgtable_constants(); }
        let ps = PAGE_SIZE as u64;
        let mut i: usize = 0;
        while i < pages
            invariant
                0 <= i <= pages,
                ps == 4096u64,
                pages <= (u64::MAX / ps) as usize,
                zone.spec_wf(),
                self.spec_wf(),
                self.base == old(self).base,
                self.end == old(self).end,
                self.next == old(self).next,
                self.free_len == old(self).free_len,
            decreases pages - i,
        {
            proof {
                assert((i as u64) * ps <= u64::MAX - ps) by (nonlinear_arith)
                    requires i < pages, pages <= (u64::MAX / ps) as usize, ps == 4096u64;
            }
            let off = (i as u64) * ps;
            if off <= u64::MAX - va {
                let v = va + off;
                if let Some(pa) = pt.translate(&*zone, v) {
                    pt.unmap_page(zone, v);
                    pt_free_page(zone, (pa >> PAGE_SHIFT) as Pfn);
                    if self.pages_mapped > 0 {
                        self.pages_mapped -= 1;
                    }
                }
            }
            i += 1;
        }
    }

    fn map_span_pages(
        &mut self,
        pt: &mut PageTables,
        zone: &mut Zone,
        va: u64,
        pages: usize,
    ) -> (ok: bool)
        requires
            old(self).spec_wf(),
            old(zone).spec_wf(),
            pages <= (u64::MAX / 4096u64) as usize,
            pages <= usize::MAX - old(self).pages_mapped,
            (pages as u64) * 4096u64 <= old(self).next,
            va <= old(self).next - (pages as u64) * 4096u64,
        ensures
            final(zone).spec_wf(),
            final(self).spec_wf(),
            final(self).base == old(self).base,
            final(self).end == old(self).end,
            final(self).next == old(self).next,
            final(self).free_len == old(self).free_len,
            ok ==> final(self).pages_mapped == old(self).pages_mapped + pages,
    {
        proof { lemma_pgtable_constants(); }
        let ps = PAGE_SIZE as u64;
        let mut i: usize = 0;
        while i < pages
            invariant
                0 <= i <= pages,
                ps == 4096u64,
                pages <= (u64::MAX / ps) as usize,
                zone.spec_wf(),
                self.spec_wf(),
                self.base == old(self).base,
                self.end == old(self).end,
                self.next == old(self).next,
                self.free_len == old(self).free_len,
                self.pages_mapped + (pages - i) <= usize::MAX,
                self.pages_mapped == old(self).pages_mapped + i,
                (pages as u64) * ps <= self.next,
                va <= self.next - (pages as u64) * ps,
            decreases pages - i,
        {
            let pfn = match pt_alloc_page(zone) {
                Some(p) => p,
                None => {
                    self.unmap_span_pages(pt, zone, va, i);
                    return false;
                }
            };
            let pa = (pfn as u64) << PAGE_SHIFT;
            proof {
                assert(((i as u64) * ps) < ((pages as u64) * ps)) by (nonlinear_arith)
                    requires i < pages, ps == 4096u64;
            }
            if !pt.map(zone, va + (i as u64) * ps, pa, ps, Attrs::normal(true)) {
                pt_free_page(zone, pfn);
                self.unmap_span_pages(pt, zone, va, i);
                return false;
            }
            self.pages_mapped += 1;
            i += 1;
        }
        true
    }

    /// Map `size` bytes of fresh pages (recycling freed VA ranges when available)
    /// with a trailing guard page. Returns the VA.
    pub fn alloc(&mut self, pt: &mut PageTables, zone: &mut Zone, size: usize) -> (res: Option<u64>)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).spec_base() == old(self).spec_base(),
            final(self).spec_end() == old(self).spec_end(),
            old(self).spec_wf() ==> final(self).spec_wf(),
            old(self).spec_wf() && res.is_some() ==> ({
                let va = res.unwrap();
                let pages = spec_pages_for(size);
                old(self).spec_base() <= va
                    && ((pages as int) + 1) * (PAGE_SIZE as int) <= final(self).spec_next()
                    && va + ((pages as int) + 1) * (PAGE_SIZE as int) <= final(self).spec_next()
                    && final(self).spec_next() <= final(self).spec_end()
                    && final(self).spec_pages_mapped() == old(self).spec_pages_mapped() + pages
            }),
    {
        proof { lemma_pgtable_constants(); }
        let pages = size / PAGE_SIZE + if size % PAGE_SIZE != 0 { 1 } else { 0 };
        let ps = PAGE_SIZE as u64;
        if pages > ((u64::MAX / ps) as usize) - 1 {
            return None;
        }
        if pages > usize::MAX - self.pages_mapped {
            return None;
        }
        if (self.base % ps) != 0 || (self.next % ps) != 0 || self.base > self.next || self.next > self.end || self.free_len > VMALLOC_FREE_CAP {
            return None;
        }
        let span = ((pages + 1) as u64) * ps;
        proof {
            assert((span % ps) == 0u64 && span > 0) by (nonlinear_arith)
                requires span == ((pages + 1) as u64) * ps, ps == 4096u64, pages <= ((u64::MAX / ps) as usize) - 1;
        }
        let (va, _from_bump) = match self.alloc_va_span(span) {
            Some(v) => v,
            None => return None,
        };
        proof {
            assert(((pages as u64) * ps) < span) by (nonlinear_arith)
                requires span == ((pages + 1) as u64) * ps, ps == 4096u64, pages <= ((u64::MAX / ps) as usize) - 1;
        }
        if !self.map_span_pages(pt, zone, va, pages) {
            self.push_free_span(va, span);
            return None;
        }
        Some(va)
    }

    /// Unmap, free physical pages, and recycle the VA range of an area returned by `alloc`.
    pub fn free(&mut self, pt: &mut PageTables, zone: &mut Zone, va: u64, size: usize)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).spec_base() == old(self).spec_base(),
            final(self).spec_end() == old(self).spec_end(),
            old(self).spec_wf() ==> final(self).spec_wf(),
    {
        proof { lemma_pgtable_constants(); }
        let pages = size / PAGE_SIZE + if size % PAGE_SIZE != 0 { 1 } else { 0 };
        let ps = PAGE_SIZE as u64;
        if pages > ((u64::MAX / ps) as usize) - 1 {
            return;
        }
        if (self.base % ps) != 0 || (self.next % ps) != 0 || self.base > self.next || self.next > self.end || self.free_len > VMALLOC_FREE_CAP {
            return;
        }
        self.unmap_span_pages(pt, zone, va, pages);
        let span = ((pages + 1) as u64) * ps;
        self.push_free_span(va, span);
    }

    /// Allocate `pages` order-0 pages surrounded by both a leading (bottom) and trailing
    /// (top) unmapped guard page, preventing stack overflows/underflows without contiguous
    /// high-order buddy allocations. Returns the usable stack base VA.
    pub fn alloc_kstack_guarded(&mut self, pt: &mut PageTables, zone: &mut Zone, pages: usize) -> (res: Option<u64>)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).spec_base() == old(self).spec_base(),
            final(self).spec_end() == old(self).spec_end(),
            old(self).spec_wf() ==> final(self).spec_wf(),
    {
        proof { lemma_pgtable_constants(); }
        let ps = PAGE_SIZE as u64;
        if pages == 0 || pages > ((u64::MAX / ps) as usize) - 2 {
            return None;
        }
        if pages > usize::MAX - self.pages_mapped {
            return None;
        }
        if (self.base % ps) != 0 || (self.next % ps) != 0 || self.base > self.next || self.next > self.end || self.free_len > VMALLOC_FREE_CAP {
            return None;
        }
        let span = ((pages + 2) as u64) * ps;
        proof {
            assert((span % ps) == 0u64 && span > ps) by (nonlinear_arith)
                requires span == ((pages + 2) as u64) * ps, ps == 4096u64, pages > 0, pages <= ((u64::MAX / ps) as usize) - 2;
        }
        let (span_va, _from_bump) = match self.alloc_va_span(span) {
            Some(v) => v,
            None => return None,
        };
        let stack_va = span_va + ps;
        proof {
            assert(((pages as u64) * ps) + ps < span) by (nonlinear_arith)
                requires span == ((pages + 2) as u64) * ps, ps == 4096u64, pages > 0, pages <= ((u64::MAX / ps) as usize) - 2;
            assert(((pages as u64) * ps) <= self.next && stack_va <= self.next - ((pages as u64) * ps));
        }
        if !self.map_span_pages(pt, zone, stack_va, pages) {
            self.push_free_span(span_va, span);
            return None;
        }
        Some(stack_va)
    }

    /// Unmap, free physical pages, and recycle the guard-surrounded VA span of a kernel stack.
    pub fn free_kstack_guarded(&mut self, pt: &mut PageTables, zone: &mut Zone, stack_va: u64, pages: usize)
        requires
            old(zone).spec_wf(),
        ensures
            final(zone).spec_wf(),
            final(self).spec_base() == old(self).spec_base(),
            final(self).spec_end() == old(self).spec_end(),
            old(self).spec_wf() ==> final(self).spec_wf(),
    {
        proof { lemma_pgtable_constants(); }
        let ps = PAGE_SIZE as u64;
        if pages == 0 || pages > ((u64::MAX / ps) as usize) - 2 {
            return;
        }
        if (self.base % ps) != 0 || (self.next % ps) != 0 || self.base > self.next || self.next > self.end || self.free_len > VMALLOC_FREE_CAP {
            return;
        }
        self.unmap_span_pages(pt, zone, stack_va, pages);
        if stack_va >= ps {
            let span = ((pages + 2) as u64) * ps;
            self.push_free_span(stack_va - ps, span);
        }
    }

    /// Return `(pages_mapped, free_range_count, va_bytes_consumed)`.
    pub fn vmalloc_stats(&self) -> (res: (usize, usize, u64)) {
        let used_va = if self.next >= self.base { self.next - self.base } else { 0 };
        (self.pages_mapped, self.free_len, used_va)
    }
}

} // verus!
