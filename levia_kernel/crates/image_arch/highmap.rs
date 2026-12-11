// SPDX-License-Identifier: Apache-2.0
//! The kernel's high half. Since M6 the image itself runs there (boot.rs),
//! so this no longer builds a second TTBR1: it adopts the boot root through
//! `mm::pgtable`, proves the linear map, and sets up vmalloc in the same
//! tables -- every later kernel mapping extends the live root.
//!
//! Proof, not assertion: a word written through the high alias is read back
//! through the identity alias the boot tables also provide, and a vmalloc
//! area of physically scattered pages is patterned and checked through its
//! virtual addresses.
use mm::buddy::Zone;
use mm::pgtable::{PageTables, Vmalloc, LINEAR_BASE};
use mm::{PAGE_SHIFT, PAGE_SIZE};
use sync::hooks::AtomicUsizeCell;
use sync::lockdep::LockClass;
use sync::spin::{LockInv, SpinLock};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const LINEAR_END: u64 = 0xffff_0400_0000_0000;
pub const VMALLOC_BASE: u64 = 0xffff_0400_0000_0000;
pub const VMALLOC_LIMIT: u64 = 0xffff_0800_0000_0000;
pub const IOREMAP_BASE: u64 = 0xffff_0800_0000_0000;
pub const IOREMAP_LIMIT: u64 = 0xffff_0c00_0000_0000;
pub const ALIGN_2M: u64 = 0x20_0000;
pub const CACHE_LINE_SIZE: u64 = 64;
pub const BOOT_LOW_GIB_END: u64 = 0x4000_0000;

/// Boot 1 GiB leaf descriptors (`boot.rs`), matching `mm::pgtable::Attrs`.
pub const BOOT_NORMAL_BLOCK_BITS: u64 = 0x0040_0000_0000_0701;
pub const BOOT_DEVICE_BLOCK_BITS: u64 = 0x0060_0000_0000_0605;

pub struct HighMap {
    pub tables: usize,
    pub vmalloc_pages: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct KernelWxAudit {
    pub rwx_leaves: usize,
    pub head_ro_pxn: bool,
    pub text_rx: bool,
    pub sysroot_rx: bool,
    pub rodata_ro_pxn: bool,
    pub data_rw_pxn: bool,
    pub ram_rw_pxn: bool,
    pub jit_rwx: bool,
    pub bti: bool,
}

pub const ECAM_BASE_PA: u64 = 0x40_0000_0000;
pub const ECAM_END_PA: u64 = 0x40_4000_0000;

/// Pre-Zone early linear mapping of DT/EFI RAM `[base, base + size)` into `boot_l1`
/// so >4 GiB RAM is accessible inside `memory::init()` before `highmap::init()`.
/// Skips `L1[0]` (MMIO), `L1[256]` (ECAM), slots `>= 512`, and already-mapped slots.
pub fn map_early_ram_range(base: u64, size: u64) {
    if size == 0 {
        return;
    }
    let l1_va = crate::sysreg::boot_l1_va();
    let end = base.saturating_add(size);
    if end <= base {
        return;
    }
    let start_gb = base >> 30u64;
    let mut last_gb = end.saturating_sub(1) >> 30u64;
    if last_gb >= 512u64 {
        last_gb = 511u64;
    }
    if start_gb > last_gb {
        return;
    }
    let mut gb = start_gb;
    while gb <= last_gb
        invariant
            gb <= 512u64,
            last_gb < 512u64,
        decreases 512u64 - gb,
    {
        if gb != 0u64 && gb != 256u64 {
            let slot_va = l1_va.saturating_add(gb.saturating_mul(8u64));
            let cur = crate::sysreg::mmio_read64(slot_va);
            if (cur & 1u64) == 0u64 {
                let desc = (gb << 30u64) | BOOT_NORMAL_BLOCK_BITS | mm::pgtable::PXN;
                crate::sysreg::mmio_write64(slot_va, desc);
            }
        }
        gb += 1u64;
    }
    barrier_dsb_ishst_isb();
}

/// Ensure the 1 GiB `boot_l1` slot containing `tramp_pa` is executable via `TTBR0`
/// right before jumping to the `kexec` physical trampoline.
pub fn kexec_allow_boot_exec(tramp_pa: u64) {
    let gb = tramp_pa >> 30u64;
    if gb == 0u64 || gb == 256u64 || gb >= 512u64 {
        return;
    }
    let l1_va = crate::sysreg::boot_l1_va();
    let slot_va = l1_va.saturating_add(gb.saturating_mul(8u64));
    let desc = (gb << 30u64) | BOOT_NORMAL_BLOCK_BITS;
    crate::sysreg::mmio_write64(slot_va, desc);
    barrier_dsb_ishst_isb();
    tlbi_vmalle1is();
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct IoremapPlan {
    pub pa_aligned: u64,
    pub off: u64,
    pub map_size: u64,
    pub va: u64,
    pub va_end: u64,
}

pub open spec fn spec_linear_p2v(pa: u64) -> u64 {
    (LINEAR_BASE + pa) as u64
}

pub open spec fn spec_linear_v2p(va: u64) -> u64 {
    (va - LINEAR_BASE) as u64
}

/// Convert a 48-bit physical address to its linear-map virtual address in TTBR1.
pub const fn linear_p2v(pa: u64) -> (res: Option<u64>)
    ensures
        (pa <= mm::pgtable::MAX_PA) <==> res.is_some(),
        res.is_some() ==> ({
            let va = res.unwrap();
            va == spec_linear_p2v(pa)
                && va >= LINEAR_BASE
                && mm::pgtable::spec_is_canonical_va(va)
                && (va - LINEAR_BASE) == pa
        }),
{
    if pa > mm::pgtable::MAX_PA {
        return None;
    }
    let va = LINEAR_BASE + pa;
    proof {
        assert((va >> 48u64) == 0xffffu64) by (bit_vector)
            requires
                pa <= mm::pgtable::MAX_PA,
                va == LINEAR_BASE + pa;
    }
    Some(va)
}

/// Convert a TTBR1 linear-map virtual address back to its 48-bit physical address.
pub const fn linear_v2p(va: u64) -> (res: Option<u64>)
    ensures
        (va >= LINEAR_BASE) <==> res.is_some(),
        res.is_some() ==> ({
            let pa = res.unwrap();
            pa == spec_linear_v2p(va) && pa <= mm::pgtable::MAX_PA && (LINEAR_BASE + pa) == va
        }),
{
    if va < LINEAR_BASE {
        return None;
    }
    let pa = va - LINEAR_BASE;
    proof {
        assert(pa <= mm::pgtable::MAX_PA) by (bit_vector)
            requires
                va >= LINEAR_BASE,
                pa == va - LINEAR_BASE;
    }
    Some(pa)
}

pub proof fn lemma_linear_roundtrip(pa: u64)
    requires
        pa <= mm::pgtable::MAX_PA,
    ensures
        spec_linear_p2v(pa) >= LINEAR_BASE,
        spec_linear_v2p(spec_linear_p2v(pa)) == pa,
        mm::pgtable::spec_is_canonical_va(spec_linear_p2v(pa)),
{
    assert((((LINEAR_BASE + pa) as u64) >> 48u64) == 0xffffu64) by (bit_vector)
        requires pa <= mm::pgtable::MAX_PA;
}

pub proof fn lemma_highmap_regions_disjoint()
    ensures
        LINEAR_END == ((LINEAR_BASE + (1u64 << 42u64)) as u64),
        VMALLOC_BASE == ((LINEAR_BASE + (1u64 << 42u64)) as u64),
        VMALLOC_LIMIT == ((LINEAR_BASE + (1u64 << 43u64)) as u64),
        IOREMAP_BASE == ((LINEAR_BASE + (2u64 << 42u64)) as u64),
        IOREMAP_LIMIT == ((LINEAR_BASE + (3u64 << 42u64)) as u64),
        ALIGN_2M == (2u64 << 20u64),
        LINEAR_BASE < LINEAR_END,
        LINEAR_END == VMALLOC_BASE,
        VMALLOC_BASE < VMALLOC_LIMIT,
        VMALLOC_LIMIT == IOREMAP_BASE,
        IOREMAP_BASE < IOREMAP_LIMIT,
        IOREMAP_LIMIT <= u64::MAX,
        (LINEAR_BASE % (PAGE_SIZE as u64)) == 0u64,
        (VMALLOC_BASE % (PAGE_SIZE as u64)) == 0u64,
        (VMALLOC_LIMIT % (PAGE_SIZE as u64)) == 0u64,
        (IOREMAP_BASE % (PAGE_SIZE as u64)) == 0u64,
        (IOREMAP_LIMIT % (PAGE_SIZE as u64)) == 0u64,
        mm::pgtable::spec_ranges_disjoint(
            LINEAR_BASE as int,
            (LINEAR_END - LINEAR_BASE) as int,
            VMALLOC_BASE as int,
            (VMALLOC_LIMIT - VMALLOC_BASE) as int,
        ),
        mm::pgtable::spec_ranges_disjoint(
            VMALLOC_BASE as int,
            (VMALLOC_LIMIT - VMALLOC_BASE) as int,
            IOREMAP_BASE as int,
            (IOREMAP_LIMIT - IOREMAP_BASE) as int,
        ),
        mm::pgtable::spec_ranges_disjoint(
            LINEAR_BASE as int,
            (LINEAR_END - LINEAR_BASE) as int,
            IOREMAP_BASE as int,
            (IOREMAP_LIMIT - IOREMAP_BASE) as int,
        ),
{
    mm::pgtable::lemma_pgtable_constants();
    assert(
        LINEAR_END == ((LINEAR_BASE + (1u64 << 42u64)) as u64)
            && VMALLOC_LIMIT == ((LINEAR_BASE + (1u64 << 43u64)) as u64)
            && IOREMAP_BASE == ((LINEAR_BASE + (2u64 << 42u64)) as u64)
            && IOREMAP_LIMIT == ((LINEAR_BASE + (3u64 << 42u64)) as u64)
            && ALIGN_2M == (2u64 << 20u64)
            && (1u64 << 43u64) == (2u64 << 42u64)
            && (LINEAR_BASE % 4096u64) == 0u64
            && (VMALLOC_BASE % 4096u64) == 0u64
            && (VMALLOC_LIMIT % 4096u64) == 0u64
            && (IOREMAP_BASE % 4096u64) == 0u64
            && (IOREMAP_LIMIT % 4096u64) == 0u64
    ) by (bit_vector);
}

/// Kernel code attributes: Normal WB, inner-shareable, RO, UXN, kernel-exec (W^X).
pub const fn kernel_text_attrs() -> (a: mm::pgtable::Attrs)
    ensures
        a.spec_attrs_only(),
        a.spec_is_ro(),
        !a.spec_is_user(),
        a.spec_uxn(),
        !a.spec_pxn(),
        a.spec_is_wx_safe(),
{
    mm::pgtable::Attrs::normal(false).ro()
}

/// Kernel BTI-guarded code attributes for JIT/BTI-enabled text pages (`PTE_GP` when `FEAT_BTI` is active).
pub fn kernel_bti_text_attrs() -> (a: mm::pgtable::Attrs)
    ensures
        a.spec_attrs_only(),
        a.spec_is_ro(),
        !a.spec_is_user(),
        a.spec_uxn(),
        !a.spec_pxn(),
        a.spec_is_wx_safe(),
{
    if crate::mmu::has_bti() {
        kernel_text_attrs().gp()
    } else {
        kernel_text_attrs()
    }
}

/// Kernel read-only data attributes: Normal WB, RO, PXN + UXN (W^X).
pub const fn kernel_rodata_attrs() -> (a: mm::pgtable::Attrs)
    ensures
        a.spec_attrs_only(),
        a.spec_is_ro(),
        !a.spec_is_user(),
        a.spec_pxn(),
        a.spec_uxn(),
        a.spec_is_wx_safe(),
{
    mm::pgtable::Attrs::normal(true).ro()
}

/// Kernel writable data attributes: Normal WB, RW, PXN + UXN (W^X).
pub const fn kernel_data_attrs() -> (a: mm::pgtable::Attrs)
    ensures
        a.spec_attrs_only(),
        !a.spec_is_ro(),
        !a.spec_is_user(),
        a.spec_pxn(),
        a.spec_uxn(),
        a.spec_is_wx_safe(),
{
    mm::pgtable::Attrs::normal(true)
}

/// Kernel MMIO device attributes: Device nGnRnE, RW, PXN + UXN (W^X).
pub const fn kernel_device_attrs() -> (a: mm::pgtable::Attrs)
    ensures
        a.spec_attrs_only(),
        !a.spec_is_ro(),
        !a.spec_is_user(),
        a.spec_pxn(),
        a.spec_uxn(),
        a.spec_is_wx_safe(),
        a.spec_attr_indx() == 1u64,
{
    mm::pgtable::Attrs::device()
}

/// Encode a W^X-checked kernel block (`level < 3`) or page (`level == 3`) descriptor.
pub fn encode_kernel_leaf(pa: u64, attrs: mm::pgtable::Attrs, level: usize) -> (desc: u64)
    requires
        level < mm::pgtable::LEVELS,
        mm::pgtable::spec_is_valid_pa(pa),
        attrs.spec_attrs_only(),
        attrs.spec_is_wx_safe(),
        !attrs.spec_is_user(),
    ensures
        mm::pgtable::spec_desc_valid(desc),
        mm::pgtable::spec_desc_pa(desc) == pa,
        !mm::pgtable::spec_desc_is_user(desc),
        mm::pgtable::spec_is_wx_safe(desc),
        !mm::pgtable::spec_desc_is_table(desc, level),
        (level < mm::pgtable::LEVELS - 1) ==> mm::pgtable::spec_desc_is_block(desc, level),
        (level == mm::pgtable::LEVELS - 1) ==> mm::pgtable::spec_desc_is_page(desc, level),
{
    mm::pgtable::encode_leaf_desc(pa, attrs, level)
}

/// Encode a kernel next-level table descriptor for `pfn`.
pub fn encode_kernel_table(pfn: mm::Pfn) -> (desc: u64)
    requires
        mm::pgtable::spec_is_valid_pfn(pfn),
    ensures
        mm::pgtable::spec_desc_valid(desc),
        mm::pgtable::spec_desc_type_bit(desc),
        mm::pgtable::spec_desc_pa(desc) == ((pfn as u64) << (mm::PAGE_SHIFT as u64)),
        (mm::pgtable::spec_desc_pa(desc) >> (mm::PAGE_SHIFT as u64)) == pfn as u64,
{
    mm::pgtable::encode_table_desc(pfn)
}

/// Check whether a raw descriptor at `level` preserves W^X (RO or PXN && UXN) if leaf.
pub fn is_wx_safe_entry(desc: u64, level: usize) -> (ok: bool)
    requires
        level < mm::pgtable::LEVELS,
    ensures
        !mm::pgtable::spec_desc_valid(desc) ==> ok,
        mm::pgtable::spec_desc_is_table(desc, level) ==> ok,
        (mm::pgtable::spec_desc_valid(desc) && !mm::pgtable::spec_desc_is_table(desc, level))
            ==> (ok <==> mm::pgtable::spec_is_wx_safe(desc)),
{
    if (desc & mm::pgtable::VALID) == 0 {
        return true;
    }
    if level < mm::pgtable::LEVELS - 1 && (desc & mm::pgtable::TABLE) != 0 {
        return true;
    }
    mm::pgtable::Attrs::from_desc(desc).is_wx_safe()
}

pub open spec fn spec_boot_device_attrs() -> mm::pgtable::Attrs {
    mm::pgtable::Attrs((1u64 << 2u64) | (2u64 << 8u64) | mm::pgtable::AF | (1u64 << 53u64) | (1u64 << 54u64))
}

pub open spec fn spec_boot_normal_attrs() -> mm::pgtable::Attrs {
    mm::pgtable::Attrs((0u64 << 2u64) | (3u64 << 8u64) | mm::pgtable::AF | (1u64 << 54u64))
}

pub proof fn lemma_boot_block_descriptors_match_attrs()
    ensures
        mm::pgtable::encode_leaf_desc_spec(0u64, spec_boot_device_attrs(), 1usize) == BOOT_DEVICE_BLOCK_BITS,
        mm::pgtable::encode_leaf_desc_spec(0u64, spec_boot_normal_attrs(), 1usize) == BOOT_NORMAL_BLOCK_BITS,
        mm::pgtable::spec_is_wx_safe(BOOT_DEVICE_BLOCK_BITS),
        mm::pgtable::spec_desc_pxn(BOOT_DEVICE_BLOCK_BITS),
        mm::pgtable::spec_desc_uxn(BOOT_DEVICE_BLOCK_BITS),
        mm::pgtable::spec_desc_uxn(BOOT_NORMAL_BLOCK_BITS),
{
    let dev_a = spec_boot_device_attrs().0;
    let norm_a = spec_boot_normal_attrs().0;
    assert(
        ((0u64 | dev_a | mm::pgtable::VALID | 0u64) == BOOT_DEVICE_BLOCK_BITS)
            && ((0u64 | norm_a | mm::pgtable::VALID | 0u64) == BOOT_NORMAL_BLOCK_BITS)
            && mm::pgtable::spec_is_wx_safe(BOOT_DEVICE_BLOCK_BITS)
            && mm::pgtable::spec_desc_pxn(BOOT_DEVICE_BLOCK_BITS)
            && mm::pgtable::spec_desc_uxn(BOOT_DEVICE_BLOCK_BITS)
            && mm::pgtable::spec_desc_uxn(BOOT_NORMAL_BLOCK_BITS)
    ) by (bit_vector)
        requires
            dev_a == ((1u64 << 2u64) | (2u64 << 8u64) | mm::pgtable::AF | (1u64 << 53u64) | (1u64 << 54u64)),
            norm_a == ((0u64 << 2u64) | (3u64 << 8u64) | mm::pgtable::AF | (1u64 << 54u64));
}

/// The live kernel root, as a `PageTables` new mappings go into.
pub fn kernel_tables() -> (pt: PageTables)
    ensures
        pt.tables == 2usize,
{
    PageTables { root: (crate::mmu::kernel_root_pa() >> PAGE_SHIFT) as usize, tables: 2 }
}

/// Fast path for MMIO inside the first 1 GiB already mapped by `boot_l1[0]`.
pub fn ioremap_low_linear(pa: u64, size: u64) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (size > 0u64 && pa <= u64::MAX - size && pa + size <= BOOT_LOW_GIB_END),
        res.is_some() ==> ({
            let va = res.unwrap();
            va == spec_linear_p2v(pa)
                && va >= LINEAR_BASE
                && mm::pgtable::spec_is_canonical_va(va)
        }),
{
    if size == 0 {
        return None;
    }
    let end = match pa.checked_add(size) {
        Some(e) => e,
        None => return None,
    };
    if end <= BOOT_LOW_GIB_END {
        linear_p2v(pa)
    } else {
        None
    }
}

/// Plan alignment, size rounding, and VA placement (with guard page) for `ioremap`.
pub fn plan_ioremap(next_va: u64, pa: u64, size: u64) -> (res: Option<IoremapPlan>)
    ensures
        res.is_some() ==> ({
            let p = res.unwrap();
            IOREMAP_BASE <= next_va
                && next_va <= IOREMAP_LIMIT
                && (next_va % (PAGE_SIZE as u64)) == 0u64
                && p.pa_aligned <= pa
                && p.off < (PAGE_SIZE as u64)
                && pa == p.pa_aligned + p.off
                && (p.pa_aligned % (PAGE_SIZE as u64)) == 0u64
                && (p.map_size % (PAGE_SIZE as u64)) == 0u64
                && p.map_size > 0u64
                && p.off + size <= p.map_size
                && next_va <= p.va
                && (p.va % (PAGE_SIZE as u64)) == 0u64
                && ((p.map_size >= ALIGN_2M && (p.pa_aligned % ALIGN_2M) == 0u64)
                    ==> (p.va % ALIGN_2M) == 0u64)
                && p.va_end == p.va + p.map_size + (PAGE_SIZE as u64)
                && p.va_end <= IOREMAP_LIMIT
                && (p.va_end % (PAGE_SIZE as u64)) == 0u64
                && p.va + p.off + size <= p.va + p.map_size
                && mm::pgtable::spec_is_canonical_va((p.va + p.off) as u64)
        }),
{
    proof { mm::pgtable::lemma_pgtable_constants(); }
    let ps = PAGE_SIZE as u64;
    if next_va < IOREMAP_BASE || next_va > IOREMAP_LIMIT || next_va % ps != 0 {
        return None;
    }
    if size == 0 {
        return None;
    }
    let _end = match pa.checked_add(size) {
        Some(e) => e,
        None => return None,
    };
    let mask = ps - 1u64;
    let pa_aligned = pa & !mask;
    proof {
        assert(
            pa_aligned <= pa
                && (pa_aligned % 4096u64) == 0u64
                && (pa - pa_aligned) < 4096u64
        ) by (bit_vector)
            requires
                mask == 4095u64,
                pa_aligned == (pa & !mask);
    }
    let off = pa - pa_aligned;
    let span = match off.checked_add(size) {
        Some(s) => s,
        None => return None,
    };
    let span_rounded = match span.checked_add(mask) {
        Some(r) => r,
        None => return None,
    };
    let map_size = span_rounded & !mask;
    proof {
        assert(
            (map_size % 4096u64) == 0u64
                && map_size >= span
                && map_size > 0u64
        ) by (bit_vector)
            requires
                mask == 4095u64,
                span >= 1u64,
                span_rounded == span + mask,
                map_size == (span_rounded & !mask);
    }
    let mut va = next_va;
    if map_size >= ALIGN_2M && pa_aligned % ALIGN_2M == 0 {
        if va > u64::MAX - (ALIGN_2M - 1u64) {
            return None;
        }
        let aligned = (va + (ALIGN_2M - 1u64)) & !(ALIGN_2M - 1u64);
        proof {
            assert(
                aligned >= va
                    && (aligned % 4096u64) == 0u64
                    && (aligned % ALIGN_2M) == 0u64
            ) by (bit_vector)
                requires
                    (va % 4096u64) == 0u64,
                    va <= u64::MAX - (ALIGN_2M - 1u64),
                    aligned == (((va + ((ALIGN_2M - 1u64) as u64)) as u64) & !((ALIGN_2M - 1u64) as u64));
        }
        va = aligned;
    }
    let va_map_end = match va.checked_add(map_size) {
        Some(e) => e,
        None => return None,
    };
    let va_end = match va_map_end.checked_add(ps) {
        Some(e) => e,
        None => return None,
    };
    if va_end > IOREMAP_LIMIT {
        return None;
    }
    proof {
        assert((va_end % 4096u64) == 0u64) by (bit_vector)
            requires
                (va % 4096u64) == 0u64,
                (map_size % 4096u64) == 0u64,
                ps == 4096u64,
                va_map_end == va + map_size,
                va_end == va_map_end + ps;
        let ret_va: u64 = (va + off) as u64;
        assert(mm::pgtable::spec_is_canonical_va(ret_va)) by (bit_vector)
            requires
                IOREMAP_BASE <= va,
                va + off < va_end,
                va_end <= IOREMAP_LIMIT,
                ret_va == ((va + off) as u64);
    }
    Some(IoremapPlan { pa_aligned, off, map_size, va, va_end })
}

/// Compute aligned 64-byte cache-line bounds `[first, last]` covering `[start, start + len)`.
pub fn cache_line_bounds(start: u64, len: usize) -> (res: Option<(u64, u64)>)
    ensures
        (len == 0usize) <==> res.is_none(),
        res.is_some() ==> ({
            let (first, last) = res.unwrap();
            (first % CACHE_LINE_SIZE) == 0u64
                && (last % CACHE_LINE_SIZE) == 0u64
                && first <= start
                && first <= last
        }),
{
    if len == 0 {
        return None;
    }
    let end_incl = start.saturating_add((len - 1) as u64);
    let mask = !(CACHE_LINE_SIZE - 1u64);
    let first = start & mask;
    let last = end_incl & mask;
    proof {
        assert(
            (first % 64u64) == 0u64
                && (last % 64u64) == 0u64
                && first <= start
                && first <= last
        ) by (bit_vector)
            requires
                mask == !63u64,
                start <= end_incl,
                first == (start & mask),
                last == (end_incl & mask);
    }
    Some((first, last))
}

#[inline(always)]
pub fn barrier_dsb_ishst_isb() {
    crate::sysreg::barrier_dsb_ishst_isb();
}

#[inline(always)]
fn flush_icache_lines(first: u64, last: u64)
    requires
        first <= last,
        (first % CACHE_LINE_SIZE) == 0u64,
        (last % CACHE_LINE_SIZE) == 0u64,
{
    crate::sysreg::flush_icache_lines(first, last);
}

/// Flush D-cache to PoU and invalidate I-cache for dynamically generated or
/// loaded kernel code in `[start, start + len)`.
pub fn flush_icache_range(start: u64, len: usize) {
    if let Some((first, last)) = cache_line_bounds(start, len) {
        flush_icache_lines(first, last);
    }
}

fn probe_alias_rw(pa: u64) -> Result<(), &'static str> {
    let high = match linear_p2v(pa) {
        Some(v) => v,
        None => return Err("probe address out of linear map range"),
    };
    crate::sysreg::mmio_write64(high, 0x5ca1_ab1e_0000_0001u64);
    if crate::sysreg::mmio_read64(pa) != 0x5ca1_ab1e_0000_0001u64 {
        return Err("write through the high alias not visible through the identity alias");
    }
    crate::sysreg::mmio_write64(pa, 0xfeed_face_cafe_beefu64);
    if crate::sysreg::mmio_read64(high) != 0xfeed_face_cafe_beefu64 {
        return Err("write through the identity alias not visible through the high alias");
    }
    Ok(())
}

fn fill_and_verify_vmalloc(va: u64, size: usize) -> (res: Result<(), &'static str>) {
    let mut i: usize = 0;
    while i < size
        invariant
            i <= size,
        decreases size - i,
    {
        let addr = match va.checked_add(i as u64) {
            Some(a) => a,
            None => return Err("vmalloc area overflow"),
        };
        crate::sysreg::mmio_write8(addr, (i % 251) as u8);
        i += 1;
    }
    let mut j: usize = 0;
    while j < size
        invariant
            j <= size,
        decreases size - j,
    {
        let addr = match va.checked_add(j as u64) {
            Some(a) => a,
            None => return Err("vmalloc area overflow"),
        };
        if crate::sysreg::mmio_read8(addr) != (j % 251) as u8 {
            return Err("vmalloc area corrupt");
        }
        j += 1;
    }
    Ok(())
}

#[inline(always)]
pub fn tlbi_vmalle1is() {
    crate::sysreg::tlbi_vmalle1is();
}

exec static IOREMAP_CLASS: LockClass = LockClass::new("ioremap");
exec static IOREMAP_NEXT: SpinLock<u64> = SpinLock::new(&IOREMAP_CLASS, IOREMAP_BASE);
exec static VMALLOC_CLASS: LockClass = LockClass::new("vmalloc");
exec static VMALLOC: SpinLock<Vmalloc> =
    SpinLock::new(&VMALLOC_CLASS, Vmalloc::new(VMALLOC_BASE, VMALLOC_LIMIT));

fn map_zone_device(z: &mut Zone, plan: IoremapPlan) -> (ok: bool)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut pt = kernel_tables();
    pt.map(z, plan.va, plan.pa_aligned, plan.map_size, kernel_device_attrs())
}

fn alloc_kstack_zone(z: &mut Zone, vm: &mut Vmalloc, pages: usize) -> (res: Option<u64>)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
        final(vm).spec_base() == old(vm).spec_base(),
        final(vm).spec_end() == old(vm).spec_end(),
        old(vm).spec_wf() ==> final(vm).spec_wf(),
{
    let mut pt = kernel_tables();
    vm.alloc_kstack_guarded(&mut pt, z, pages)
}

fn free_kstack_zone(z: &mut Zone, vm: &mut Vmalloc, stack_va: u64, pages: usize)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
        final(vm).spec_base() == old(vm).spec_base(),
        final(vm).spec_end() == old(vm).spec_end(),
        old(vm).spec_wf() ==> final(vm).spec_wf(),
{
    let mut pt = kernel_tables();
    vm.free_kstack_guarded(&mut pt, z, stack_va, pages);
}

/// Map physical MMIO range `[pa, pa + size)` as Device nGnRnE into TTBR1.
/// Addresses inside the first 1 GiB already sit in `L1[0]` of the boot map.
pub fn ioremap(pa: u64, size: u64) -> Option<u64> {
    if size == 0 || pa.checked_add(size).is_none() {
        return None;
    }
    if let Some(low_va) = ioremap_low_linear(pa, size) {
        return Some(low_va);
    }
    let mut next = IOREMAP_NEXT.lock_irqsave();
    let plan = match plan_ioremap(*next, pa, size) {
        Some(p) => p,
        None => return None,
    };
    let ok = crate::memory::with_zone!(|z| map_zone_device(z, plan));
    if !ok {
        return None;
    }
    barrier_dsb_ishst_isb();
    *next = plan.va_end;
    Some(plan.va + plan.off)
}

fn map_non_ecam_range(
    pt: &mut PageTables,
    zone: &mut Zone,
    start: u64,
    end: u64,
    attrs: mm::pgtable::Attrs,
) -> (ok: bool)
    requires
        old(zone).spec_wf(),
    ensures
        final(zone).spec_wf(),
        final(pt).root == old(pt).root,
        final(pt).tables >= old(pt).tables,
{
    if start >= end {
        return true;
    }
    if end <= ECAM_BASE_PA || start >= ECAM_END_PA {
        let va = match linear_p2v(start) {
            Some(v) => v,
            None => return false,
        };
        return pt.map(zone, va, start, end - start, attrs);
    }
    if start < ECAM_BASE_PA {
        let va1 = match linear_p2v(start) {
            Some(v) => v,
            None => return false,
        };
        if !pt.map(zone, va1, start, ECAM_BASE_PA - start, attrs) {
            return false;
        }
    }
    if end > ECAM_END_PA {
        let va2 = match linear_p2v(ECAM_END_PA) {
            Some(v) => v,
            None => return false,
        };
        if !pt.map(zone, va2, ECAM_END_PA, end - ECAM_END_PA, attrs) {
            return false;
        }
    }
    true
}

fn map_ram_with_kernel_wx(
    pt: &mut PageTables,
    zone: &mut Zone,
    ram_base: u64,
    ram_size: u64,
    bti: bool,
) -> (ok: bool)
    requires
        old(zone).spec_wf(),
    ensures
        final(zone).spec_wf(),
        final(pt).root == old(pt).root,
        final(pt).tables >= old(pt).tables,
{
    let head_pa = match linear_v2p(crate::sysreg::kernel_head_va()) {
        Some(p) => p & !0xfffu64,
        None => return false,
    };
    let text_pa = match linear_v2p(crate::sysreg::kernel_text_start_va()) {
        Some(p) => p,
        None => return false,
    };
    let sysroot_pa = match linear_v2p(crate::sysreg::kernel_sysroot_text_start_va()) {
        Some(p) => p,
        None => return false,
    };
    let rodata_pa = match linear_v2p(crate::sysreg::kernel_rodata_start_va()) {
        Some(p) => p,
        None => return false,
    };
    let data_pa = match linear_v2p(crate::sysreg::kernel_data_start_va()) {
        Some(p) => p,
        None => return false,
    };
    let end_pa = match linear_v2p(crate::sysreg::kernel_end_va()) {
        Some(p) => (p.saturating_add(4095u64)) & !0xfffu64,
        None => return false,
    };
    let k_2m_start = head_pa & !0x1f_ffffu64;
    let end_plus = end_pa.saturating_add(0x1f_ffffu64);
    let k_2m_end = end_plus & !0x1f_ffffu64;
    if k_2m_end <= k_2m_start || k_2m_end > mm::pgtable::MAX_PA {
        return false;
    }
    proof {
        assert((k_2m_start % 4096u64) == 0u64 && (k_2m_end % 4096u64) == 0u64) by (bit_vector)
            requires
                k_2m_start == (head_pa & !0x1f_ffffu64),
                k_2m_end == (end_plus & !0x1f_ffffu64);
    }

    let max_linear_pa = LINEAR_END - LINEAR_BASE;
    let mut ram_start = ram_base & !0xfffu64;
    let mut ram_end = ram_base.saturating_add(ram_size).saturating_add(4095u64) & !0xfffu64;
    if ram_start < BOOT_LOW_GIB_END {
        ram_start = BOOT_LOW_GIB_END;
    }
    if ram_end > max_linear_pa {
        ram_end = max_linear_pa;
    }
    if ram_start < k_2m_start && ram_start < ram_end {
        let pre_end = if ram_end < k_2m_start { ram_end } else { k_2m_start };
        if !map_non_ecam_range(pt, zone, ram_start, pre_end, kernel_data_attrs()) {
            return false;
        }
    }

    let text_attrs = if bti { kernel_text_attrs().gp() } else { kernel_text_attrs() };
    let sysroot_attrs = kernel_text_attrs();
    let rodata_attrs = kernel_rodata_attrs();
    let data_attrs = kernel_data_attrs();
    let mut pa = k_2m_start;
    while pa < k_2m_end
        invariant
            zone.spec_wf(),
            pt.root == old(pt).root,
            pt.tables >= old(pt).tables,
            (pa % 4096u64) == 0u64,
            (k_2m_end % 4096u64) == 0u64,
            pa <= k_2m_end,
            k_2m_end <= mm::pgtable::MAX_PA,
        decreases k_2m_end - pa,
    {
        let va = match linear_p2v(pa) {
            Some(v) => v,
            None => return false,
        };
        let attrs = if pa < text_pa {
            rodata_attrs
        } else if pa < sysroot_pa {
            text_attrs
        } else if pa < rodata_pa {
            sysroot_attrs
        } else if pa < data_pa {
            rodata_attrs
        } else {
            data_attrs
        };
        if !pt.map(zone, va, pa, 4096u64, attrs) {
            return false;
        }
        pa += 4096u64;
    }

    let post_start = if ram_start > k_2m_end { ram_start } else { k_2m_end };
    if post_start < ram_end {
        if !map_non_ecam_range(pt, zone, post_start, ram_end, kernel_data_attrs()) {
            return false;
        }
    }
    true
}

fn check_leaf_wx(desc_opt: Option<(usize, u64)>, expect_ro: bool, expect_pxn: bool) -> bool {
    match desc_opt {
        Some((_lvl, desc)) => {
            let ro = (desc & mm::pgtable::AP_RO) != 0u64;
            let pxn = (desc & mm::pgtable::PXN) != 0u64;
            let uxn = (desc & mm::pgtable::UXN) != 0u64;
            let wx = ro || (pxn && uxn);
            wx && ro == expect_ro && pxn == expect_pxn && uxn
        }
        None => false,
    }
}

/// Audit live `TTBR1` page tables for W^X + PXN compliance across all mapped leaves,
/// plus specific checks on kernel `.head`, `.text`, `.text.sysroot`, `.rodata`, `.data`,
/// linear RAM, and optional `sample_jit_va`.
pub fn audit_kernel_wx(sample_jit_va: u64) -> KernelWxAudit {
    let head_va = crate::sysreg::kernel_head_va();
    let text_va = crate::sysreg::kernel_text_start_va();
    let sysroot_va = crate::sysreg::kernel_sysroot_text_start_va();
    let rodata_va = crate::sysreg::kernel_rodata_start_va();
    let data_va = crate::sysreg::kernel_data_start_va();
    let ram_va = crate::sysreg::kernel_end_va().saturating_add(4096u64) & !0xfffu64;
    let pt = kernel_tables();
    let bti = crate::mmu::has_bti()
        && ((crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSctlrEl1, 0) & crate::mmu::SCTLR_EL1_BT1) != 0u64);
    crate::memory::with_zone!(|z| {
        let rwx_leaves = pt.count_rwx_leaves(z);
        let head_ro_pxn = check_leaf_wx(pt.read_leaf_at(z, head_va), true, true);
        let text_rx = check_leaf_wx(pt.read_leaf_at(z, text_va), true, false);
        let sysroot_rx = if sysroot_va < rodata_va {
            check_leaf_wx(pt.read_leaf_at(z, sysroot_va), true, false)
        } else {
            true
        };
        let rodata_ro_pxn = check_leaf_wx(pt.read_leaf_at(z, rodata_va), true, true);
        let data_rw_pxn = check_leaf_wx(pt.read_leaf_at(z, data_va), false, true);
        let ram_rw_pxn = check_leaf_wx(pt.read_leaf_at(z, ram_va), false, true);
        let jit_rwx = if sample_jit_va != 0u64 {
            !check_leaf_wx(pt.read_leaf_at(z, sample_jit_va), true, false)
        } else {
            false
        };
        KernelWxAudit {
            rwx_leaves,
            head_ro_pxn,
            text_rx,
            sysroot_rx,
            rodata_ro_pxn,
            data_rw_pxn,
            ram_rw_pxn,
            jit_rwx,
            bti,
        }
    })
}

pub fn init(zone: &mut Zone, ram_base: u64, ram_size: u64) -> (res: Result<HighMap, &'static str>)
    requires
        old(zone).spec_wf(),
    ensures
        final(zone).spec_wf(),
{
    proof { mm::pgtable::lemma_pgtable_constants(); }
    let bti = crate::mmu::probe_early_bti();
    let mut pt = match PageTables::new(zone) {
        Some(p) => p,
        None => return Err("alloc W^X kernel root failed"),
    };
    if !pt.map(zone, LINEAR_BASE, 0u64, BOOT_LOW_GIB_END, kernel_device_attrs()) {
        return Err("map low mmio failed");
    }
    if !pt.map(zone, LINEAR_BASE + ECAM_BASE_PA, ECAM_BASE_PA, 0x4000_0000u64, kernel_device_attrs()) {
        return Err("map ecam failed");
    }
    if !map_ram_with_kernel_wx(&mut pt, zone, ram_base, ram_size, bti) {
        return Err("map kernel W^X failed");
    }
    barrier_dsb_ishst_isb();
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteTtbr1El1, pt.root_pa());
    crate::mmu::set_kernel_root_pa(pt.root_pa());

    let probe = match zone.alloc_pages(0) {
        Some(p) => p,
        None => return Err("no probe page"),
    };
    let max_pfn = (mm::pgtable::MAX_PA >> (PAGE_SHIFT as u64)) as usize;
    if probe > max_pfn {
        zone.free_pages(probe, 0);
        return Err("probe page above MAX_PA");
    }
    let pa = (probe as u64) << (PAGE_SHIFT as u64);
    let probe_res = probe_alias_rw(pa);
    zone.free_pages(probe, 0);
    probe_res?;

    let mut vm = Vmalloc::new(VMALLOC_BASE, VMALLOC_LIMIT);
    let free0 = zone.nr_free();
    let tables0 = pt.tables;
    let size = 37 * PAGE_SIZE;
    let va = match vm.alloc(&mut pt, zone, size) {
        Some(v) => v,
        None => return Err("vmalloc failed"),
    };
    barrier_dsb_ishst_isb();
    let check_res = fill_and_verify_vmalloc(va, size);
    if check_res.is_err() {
        vm.free(&mut pt, zone, va, size);
        tlbi_vmalle1is();
        return Err("vmalloc area check failed");
    }
    let mut distinct: usize = 0;
    let mut last: u64 = 0;
    let mut i: u64 = 0;
    while i < 37u64
        invariant
            0 <= i <= 37u64,
            PAGE_SIZE == 4096usize,
            distinct <= i,
            zone.spec_wf(),
        decreases 37u64 - i,
    {
        let probe_va = match va.checked_add(i * (PAGE_SIZE as u64)) {
            Some(a) => a,
            None => {
                vm.free(&mut pt, zone, va, size);
                tlbi_vmalle1is();
                return Err("vmalloc va overflow");
            }
        };
        let translated = match pt.translate(&*zone, probe_va) {
            Some(p) => p,
            None => {
                vm.free(&mut pt, zone, va, size);
                tlbi_vmalle1is();
                return Err("vmalloc page not mapped");
            }
        };
        if last.checked_add(PAGE_SIZE as u64) != Some(translated) {
            distinct += 1;
        }
        last = translated;
        i += 1;
    }
    let mapped = size / PAGE_SIZE;
    vm.free(&mut pt, zone, va, size);
    tlbi_vmalle1is();
    if pt.translate(&*zone, va).is_some() {
        return Err("vmalloc area still mapped after free");
    }
    if pt.tables < tables0 || zone.nr_free().checked_add(pt.tables - tables0) != Some(free0) {
        return Err("vmalloc did not return its frames");
    }
    let mut line = crate::console::KLine::new();
    line.push_str("avos-rust: vmalloc: ");
    line.push_dec_u64(mapped as u64);
    line.push_str(" pages at ");
    line.push_hex_u64(va);
    line.push_str(", ");
    line.push_dec_u64(distinct as u64);
    line.push_str(" runs of frames, guard page after, freed");
    line.print_line();
    Ok(HighMap { tables: pt.tables, vmalloc_pages: mapped })
}

fn try_alloc_kstack_once(pages: usize) -> Option<u64> {
    let mut vm = VMALLOC.lock_irqsave();
    crate::memory::with_zone!(|z| alloc_kstack_zone(z, &mut vm, pages))
}

fn free_pcp_batch_zone(z: &mut Zone, batch: &[u64; mm::slab::PCP_MAG_CAP], n: usize)
    requires
        old(z).spec_wf(),
        n <= mm::slab::PCP_MAG_CAP,
    ensures
        final(z).spec_wf(),
{
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= mm::slab::PCP_MAG_CAP,
            z.spec_wf(),
        decreases n - i,
    {
        if let Some(pfn) = z.pfn_of_va(batch[i] as usize) {
            z.free_pages(pfn, 0);
        }
        i += 1;
    }
}

const KSTACK_CACHE_PAGES: usize = 8;
const KSTACK_MAG_CAP: usize = 4;

pub struct KstackMag {
    addrs: [u64; KSTACK_MAG_CAP],
    len: usize,
}

impl KstackMag {
    pub closed spec fn spec_wf(&self) -> bool {
        self.len <= KSTACK_MAG_CAP
    }

    pub const fn new() -> (m: Self)
        ensures
            m.spec_wf(),
    {
        KstackMag {
            addrs: [0u64; KSTACK_MAG_CAP],
            len: 0,
        }
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn pop(&mut self) -> (res: Option<u64>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        Some(self.addrs[self.len])
    }

    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    pub fn push(&mut self, addr: u64) -> (ok: bool)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
    {
        if self.len >= KSTACK_MAG_CAP {
            return false;
        }
        self.addrs[self.len] = addr;
        self.len += 1;
        true
    }
}

pub struct KstackMagInv;
impl LockInv<KstackMag> for KstackMagInv {
    open spec fn inv(v: &KstackMag) -> bool {
        v.spec_wf()
    }
}

exec static KSTACK_CACHE_CLASS: LockClass = LockClass::new("kstack_cache");
exec static KSTACK_CACHE: crate::percpu::PerCpu<SpinLock<KstackMag, KstackMagInv>> =
    crate::percpu::PerCpu::new(
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
        SpinLock::new_inv(&KSTACK_CACHE_CLASS, KstackMag::new()),
    );
exec static KSTACK_CACHE_COUNT: AtomicUsizeCell = AtomicUsizeCell::new(0);

pub fn drain_kstack_caches() {
    let mut kc: usize = 0;
    while kc < crate::percpu::MAX_CPUS
        invariant
            0 <= kc <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - kc,
    {
        let mut drained = [0u64; KSTACK_MAG_CAP];
        let mut d_len: usize = 0;
        {
            let mut ks = KSTACK_CACHE.on(kc).lock_irqsave_inv();
            let mut di: usize = 0;
            while di < KSTACK_MAG_CAP
                invariant
                    0 <= di <= KSTACK_MAG_CAP,
                    0 <= d_len <= di,
                    ks@.spec_wf(),
                decreases KSTACK_MAG_CAP - di,
            {
                if let Some(va) = ks.borrow_mut().pop() {
                    drained[d_len] = va;
                    d_len += 1;
                } else {
                    break;
                }
                di += 1;
            }
            ks.unlock();
        }
        if d_len > 0 {
            let _ = KSTACK_CACHE_COUNT.fetch_sub(d_len);
            let mut vm = VMALLOC.lock_irqsave();
            let mut fi: usize = 0;
            while fi < d_len
                invariant
                    0 <= fi <= d_len <= KSTACK_MAG_CAP,
                decreases d_len - fi,
            {
                crate::memory::with_zone!(|z| free_kstack_zone(z, &mut vm, drained[fi], KSTACK_CACHE_PAGES));
                fi += 1;
            }
            tlbi_vmalle1is();
        }
        kc += 1;
    }
}

/// Allocate `pages` order-0 frames in the kernel `vmalloc` area with both a leading
/// (bottom) and trailing (top) unmapped guard page, preventing order-3 buddy exhaustion
/// and turning stack overflows into deterministic faults.
pub fn alloc_kstack_guarded(pages: usize) -> Option<u64> {
    if pages == KSTACK_CACHE_PAGES && KSTACK_CACHE_COUNT.load_relaxed() != 0 {
        let mut ks = KSTACK_CACHE.this().lock_irqsave_inv();
        let pop = ks.borrow_mut().pop();
        ks.unlock();
        if let Some(va) = pop {
            let _ = KSTACK_CACHE_COUNT.fetch_sub(1);
            return Some(va);
        }
    }
    if let Some(va) = try_alloc_kstack_once(pages) {
        barrier_dsb_ishst_isb();
        return Some(va);
    }
    let mut batch = [0u64; mm::slab::PCP_MAG_CAP];
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant
            0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        let mut pg = crate::memory::PCP_PAGES.on(c).lock_irqsave_inv();
        let n = pg.borrow_mut().pop_batch(&mut batch[..], mm::slab::PCP_MAG_CAP);
        pg.unlock();
        if n > 0 {
            crate::memory::with_zone!(|z| free_pcp_batch_zone(z, &batch, n));
        }
        c += 1;
    }
    if KSTACK_CACHE_COUNT.load_relaxed() != 0 {
        drain_kstack_caches();
    }
    if !crate::sysreg::irqs_disabled() && !sync::hooks::in_atomic() {
        let _ = crate::memory::invoke_reclaim_hook(pages.saturating_add(4));
    }
    if let Some(va) = try_alloc_kstack_once(pages) {
        barrier_dsb_ishst_isb();
        return Some(va);
    }
    None
}

/// Unmap, free order-0 pages, flush TLB, and recycle the guard-paged vmalloc VA range.
pub fn free_kstack_guarded(stack_va: u64, pages: usize) {
    if pages == KSTACK_CACHE_PAGES {
        let mut ks = KSTACK_CACHE.this().lock_irqsave_inv();
        let pushed = ks.borrow_mut().push(stack_va);
        ks.unlock();
        if pushed {
            let _ = KSTACK_CACHE_COUNT.fetch_add(1);
            return;
        }
    }
    {
        let mut vm = VMALLOC.lock_irqsave();
        crate::memory::with_zone!(|z| free_kstack_zone(z, &mut vm, stack_va, pages));
        tlbi_vmalle1is();
    }
}

} // verus!
