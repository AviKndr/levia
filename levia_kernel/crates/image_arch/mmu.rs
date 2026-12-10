// SPDX-License-Identifier: Apache-2.0
//! The kernel's page tables since M6. boot.rs builds them in assembly before
//! the first Rust -- one L0 and one L1 table of 1 GiB blocks serving as both
//! the identity map (TTBR0, for booting CPUs) and the kernel's linear map
//! (TTBR1, where the image runs) -- and highmap.rs hands the same root to
//! `mm::pgtable` so anything mapped later (vmalloc) extends it. TTBR0 is
//! each process's from M6 on; a booting CPU still enters through the
//! identity map, which stays in the boot root.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ---- MAIR_EL1 encodings ----------------------------------------------------

pub const MAIR_ATTR_DEVICE_NGNRNE: u64 = 0x00;
pub const MAIR_ATTR_NORMAL_WB: u64 = 0xff;
pub const MAIR_IDX_NORMAL: u64 = 0;
pub const MAIR_IDX_DEVICE: u64 = 1;
pub const KERNEL_MAIR_EL1: u64 = 0xff;

pub open spec fn spec_mair_attr(mair: u64, idx: u8) -> u8 {
    ((mair >> ((idx as u64) * 8u64)) & 0xffu64) as u8
}

pub open spec fn spec_encode_mair_el1(attr0: u8, attr1: u8) -> u64 {
    (attr0 as u64) | ((attr1 as u64) << 8u64)
}

/// Encode MAIR_EL1 Attr0 (Normal WB) and Attr1 (Device nGnRnE).
pub const fn encode_mair_el1(attr0: u8, attr1: u8) -> (mair: u64)
    ensures
        mair == spec_encode_mair_el1(attr0, attr1),
        spec_mair_attr(mair, 0u8) == attr0,
        spec_mair_attr(mair, 1u8) == attr1,
{
    let mair = (attr0 as u64) | ((attr1 as u64) << 8u64);
    proof {
        assert(spec_mair_attr(mair, 0u8) == attr0 && spec_mair_attr(mair, 1u8) == attr1)
            by (bit_vector)
            requires mair == ((attr0 as u64) | ((attr1 as u64) << 8u64));
    }
    mair
}

/// Extract attribute byte `idx` (`0..8`) from a `MAIR_EL1` value.
pub const fn mair_attr_at(mair: u64, idx: u8) -> (attr: u8)
    requires
        idx < 8u8,
    ensures
        attr == spec_mair_attr(mair, idx),
{
    ((mair >> ((idx as u64) * 8u64)) & 0xffu64) as u8
}

// ---- TCR_EL1 encodings -----------------------------------------------------

pub const TCR_T0SZ_SHIFT: u64 = 0;
pub const TCR_T0SZ_MASK: u64 = 0x3fu64 << TCR_T0SZ_SHIFT;
pub const TCR_IRGN0_SHIFT: u64 = 8;
pub const TCR_IRGN0_MASK: u64 = 0x3u64 << TCR_IRGN0_SHIFT;
pub const TCR_ORGN0_SHIFT: u64 = 10;
pub const TCR_ORGN0_MASK: u64 = 0x3u64 << TCR_ORGN0_SHIFT;
pub const TCR_SH0_SHIFT: u64 = 12;
pub const TCR_SH0_MASK: u64 = 0x3u64 << TCR_SH0_SHIFT;
pub const TCR_TG0_SHIFT: u64 = 14;
pub const TCR_TG0_MASK: u64 = 0x3u64 << TCR_TG0_SHIFT;
pub const TCR_T1SZ_SHIFT: u64 = 16;
pub const TCR_T1SZ_MASK: u64 = 0x3fu64 << TCR_T1SZ_SHIFT;
pub const TCR_IRGN1_SHIFT: u64 = 24;
pub const TCR_IRGN1_MASK: u64 = 0x3u64 << TCR_IRGN1_SHIFT;
pub const TCR_ORGN1_SHIFT: u64 = 26;
pub const TCR_ORGN1_MASK: u64 = 0x3u64 << TCR_ORGN1_SHIFT;
pub const TCR_SH1_SHIFT: u64 = 28;
pub const TCR_SH1_MASK: u64 = 0x3u64 << TCR_SH1_SHIFT;
pub const TCR_TG1_SHIFT: u64 = 30;
pub const TCR_TG1_MASK: u64 = 0x3u64 << TCR_TG1_SHIFT;
pub const TCR_IPS_SHIFT: u64 = 32;
pub const TCR_IPS_MASK: u64 = 0x7u64 << TCR_IPS_SHIFT;

pub const TCR_T0SZ_48BIT: u64 = 16;
pub const TCR_T1SZ_48BIT: u64 = 16;
pub const TCR_RGN_WB_WA: u64 = 1;
pub const TCR_SH_INNER: u64 = 3;
pub const TCR_TG0_4K: u64 = 0;
pub const TCR_TG0_16K: u64 = 2;
pub const TCR_TG1_16K: u64 = 1;
pub const TCR_TG1_4K: u64 = 2;
pub const TCR_IPS_40BIT: u64 = 2;
pub const TCR_IPS_48BIT: u64 = 5;
pub const TCR_AS_16BIT: u64 = 1u64 << 36;
pub const TCR_HA: u64 = 1u64 << 39;
pub const TCR_HD: u64 = 1u64 << 40;
pub const TCR_TBI0: u64 = 1u64 << 37;
pub const TTBR_CNP: u64 = 1u64 << 0;

/// Boot TCR_EL1 (`boot.rs`): 48-bit VA on both halves, 4 KiB granules, WB
/// inner-shareable walks, 40-bit PA (`0x2_b510_3510`).
pub const KERNEL_TCR_EL1: u64 = 0x2_b510_3510;

pub open spec fn spec_tcr_t0sz(tcr: u64) -> u64 { (tcr & TCR_T0SZ_MASK) >> TCR_T0SZ_SHIFT }
pub open spec fn spec_tcr_irgn0(tcr: u64) -> u64 { (tcr & TCR_IRGN0_MASK) >> TCR_IRGN0_SHIFT }
pub open spec fn spec_tcr_orgn0(tcr: u64) -> u64 { (tcr & TCR_ORGN0_MASK) >> TCR_ORGN0_SHIFT }
pub open spec fn spec_tcr_sh0(tcr: u64) -> u64 { (tcr & TCR_SH0_MASK) >> TCR_SH0_SHIFT }
pub open spec fn spec_tcr_tg0(tcr: u64) -> u64 { (tcr & TCR_TG0_MASK) >> TCR_TG0_SHIFT }
pub open spec fn spec_tcr_t1sz(tcr: u64) -> u64 { (tcr & TCR_T1SZ_MASK) >> TCR_T1SZ_SHIFT }
pub open spec fn spec_tcr_irgn1(tcr: u64) -> u64 { (tcr & TCR_IRGN1_MASK) >> TCR_IRGN1_SHIFT }
pub open spec fn spec_tcr_orgn1(tcr: u64) -> u64 { (tcr & TCR_ORGN1_MASK) >> TCR_ORGN1_SHIFT }
pub open spec fn spec_tcr_sh1(tcr: u64) -> u64 { (tcr & TCR_SH1_MASK) >> TCR_SH1_SHIFT }
pub open spec fn spec_tcr_tg1(tcr: u64) -> u64 { (tcr & TCR_TG1_MASK) >> TCR_TG1_SHIFT }
pub open spec fn spec_tcr_ips(tcr: u64) -> u64 { (tcr & TCR_IPS_MASK) >> TCR_IPS_SHIFT }

pub open spec fn spec_encode_tcr_el1(
    t0sz: u64,
    t1sz: u64,
    tg0: u64,
    tg1: u64,
    irgn: u64,
    orgn: u64,
    sh: u64,
    ips: u64,
) -> u64 {
    (t0sz << TCR_T0SZ_SHIFT)
        | (irgn << TCR_IRGN0_SHIFT)
        | (orgn << TCR_ORGN0_SHIFT)
        | (sh << TCR_SH0_SHIFT)
        | (tg0 << TCR_TG0_SHIFT)
        | (t1sz << TCR_T1SZ_SHIFT)
        | (irgn << TCR_IRGN1_SHIFT)
        | (orgn << TCR_ORGN1_SHIFT)
        | (sh << TCR_SH1_SHIFT)
        | (tg1 << TCR_TG1_SHIFT)
        | (ips << TCR_IPS_SHIFT)
}

/// Encode `TCR_EL1` from validated field values with non-overlapping bitfields.
pub const fn encode_tcr_el1(
    t0sz: u64,
    t1sz: u64,
    tg0: u64,
    tg1: u64,
    irgn: u64,
    orgn: u64,
    sh: u64,
    ips: u64,
) -> (tcr: u64)
    requires
        t0sz < 64u64,
        t1sz < 64u64,
        tg0 < 4u64,
        tg1 < 4u64,
        irgn < 4u64,
        orgn < 4u64,
        sh < 4u64,
        ips < 8u64,
    ensures
        tcr == spec_encode_tcr_el1(t0sz, t1sz, tg0, tg1, irgn, orgn, sh, ips),
        spec_tcr_t0sz(tcr) == t0sz,
        spec_tcr_t1sz(tcr) == t1sz,
        spec_tcr_tg0(tcr) == tg0,
        spec_tcr_tg1(tcr) == tg1,
        spec_tcr_irgn0(tcr) == irgn,
        spec_tcr_orgn0(tcr) == orgn,
        spec_tcr_sh0(tcr) == sh,
        spec_tcr_irgn1(tcr) == irgn,
        spec_tcr_orgn1(tcr) == orgn,
        spec_tcr_sh1(tcr) == sh,
        spec_tcr_ips(tcr) == ips,
{
    let tcr = (t0sz << TCR_T0SZ_SHIFT)
        | (irgn << TCR_IRGN0_SHIFT)
        | (orgn << TCR_ORGN0_SHIFT)
        | (sh << TCR_SH0_SHIFT)
        | (tg0 << TCR_TG0_SHIFT)
        | (t1sz << TCR_T1SZ_SHIFT)
        | (irgn << TCR_IRGN1_SHIFT)
        | (orgn << TCR_ORGN1_SHIFT)
        | (sh << TCR_SH1_SHIFT)
        | (tg1 << TCR_TG1_SHIFT)
        | (ips << TCR_IPS_SHIFT);
    proof {
        assert(
            spec_tcr_t0sz(tcr) == t0sz
                && spec_tcr_t1sz(tcr) == t1sz
                && spec_tcr_tg0(tcr) == tg0
                && spec_tcr_tg1(tcr) == tg1
                && spec_tcr_irgn0(tcr) == irgn
                && spec_tcr_orgn0(tcr) == orgn
                && spec_tcr_sh0(tcr) == sh
                && spec_tcr_irgn1(tcr) == irgn
                && spec_tcr_orgn1(tcr) == orgn
                && spec_tcr_sh1(tcr) == sh
                && spec_tcr_ips(tcr) == ips
        ) by (bit_vector)
            requires
                t0sz < 64u64,
                t1sz < 64u64,
                tg0 < 4u64,
                tg1 < 4u64,
                irgn < 4u64,
                orgn < 4u64,
                sh < 4u64,
                ips < 8u64,
                tcr == spec_encode_tcr_el1(t0sz, t1sz, tg0, tg1, irgn, orgn, sh, ips);
    }
    tcr
}

/// Virtual address width (`64 - TnSZ`) for valid 4-level/5-level `TnSZ` in `12..=39`.
pub const fn tcr_va_bits(tsz: u64) -> (bits: Option<u64>)
    ensures
        (12u64 <= tsz && tsz <= 39u64) <==> bits.is_some(),
        bits.is_some() ==> bits.unwrap() == (64u64 - tsz) && 25u64 <= bits.unwrap() && bits.unwrap() <= 52u64,
{
    if tsz >= 12 && tsz <= 39 {
        Some(64 - tsz)
    } else {
        None
    }
}

/// Physical address width in bits encoded by `TCR_EL1.IPS`.
pub const fn tcr_ips_bits(ips: u64) -> (bits: Option<u64>)
    ensures
        ips <= 6u64 <==> bits.is_some(),
        bits.is_some() ==> 32u64 <= bits.unwrap() && bits.unwrap() <= 52u64,
        ips == TCR_IPS_40BIT ==> bits == Some(40u64),
{
    match ips {
        0 => Some(32),
        1 => Some(36),
        2 => Some(40),
        3 => Some(42),
        4 => Some(44),
        5 => Some(48),
        6 => Some(52),
        _ => None,
    }
}

// ---- SCTLR_EL1 encodings ---------------------------------------------------

pub const SCTLR_EL1_M: u64 = 1u64 << 0;
pub const SCTLR_EL1_A: u64 = 1u64 << 1;
pub const SCTLR_EL1_C: u64 = 1u64 << 2;
pub const SCTLR_EL1_I: u64 = 1u64 << 12;
pub const SCTLR_EL1_DZE: u64 = 1u64 << 14;
pub const SCTLR_EL1_UCT: u64 = 1u64 << 15;
pub const SCTLR_EL1_SPAN: u64 = 1u64 << 23;
pub const SCTLR_EL1_UCI: u64 = 1u64 << 26;
pub const SCTLR_EL1_BT1: u64 = 1u64 << 36;
/// RES1 bits set before enabling MMU in `boot.rs`: EOS(11), TSCXT(20),
/// EIS(22), SPAN(23), nTLSMD(28), LSMAOE(29).
pub const SCTLR_EL1_RES1: u64 = 0x30d0_0800;
/// Active kernel `SCTLR_EL1` after `boot.rs` enables MMU, caches, and EL0
/// cache/DC-ZVA/CTR instructions (before `uaccess::enable_pan` clears `SPAN`).
pub const KERNEL_SCTLR_EL1: u64 =
    SCTLR_EL1_RES1 | SCTLR_EL1_M | SCTLR_EL1_C | SCTLR_EL1_I | SCTLR_EL1_DZE | SCTLR_EL1_UCT | SCTLR_EL1_UCI;

pub open spec fn spec_sctlr_has(sctlr: u64, bit: u64) -> bool {
    (sctlr & bit) == bit
}

pub open spec fn spec_sctlr_preserves_res1(sctlr: u64) -> bool {
    (sctlr & SCTLR_EL1_RES1) == SCTLR_EL1_RES1
}

/// Clear `SCTLR_EL1.SPAN` so exceptions to EL1 automatically set `PSTATE.PAN`.
pub const fn sctlr_clear_span(sctlr: u64) -> (out: u64)
    ensures
        !spec_sctlr_has(out, SCTLR_EL1_SPAN),
        spec_sctlr_has(out, SCTLR_EL1_M) == spec_sctlr_has(sctlr, SCTLR_EL1_M),
        spec_sctlr_has(out, SCTLR_EL1_C) == spec_sctlr_has(sctlr, SCTLR_EL1_C),
        spec_sctlr_has(out, SCTLR_EL1_I) == spec_sctlr_has(sctlr, SCTLR_EL1_I),
        spec_sctlr_has(out, SCTLR_EL1_DZE) == spec_sctlr_has(sctlr, SCTLR_EL1_DZE),
        spec_sctlr_has(out, SCTLR_EL1_UCT) == spec_sctlr_has(sctlr, SCTLR_EL1_UCT),
        spec_sctlr_has(out, SCTLR_EL1_UCI) == spec_sctlr_has(sctlr, SCTLR_EL1_UCI),
        (out & !SCTLR_EL1_SPAN) == (sctlr & !SCTLR_EL1_SPAN),
{
    let out = sctlr & !SCTLR_EL1_SPAN;
    proof {
        assert(
            !spec_sctlr_has(out, SCTLR_EL1_SPAN)
                && spec_sctlr_has(out, SCTLR_EL1_M) == spec_sctlr_has(sctlr, SCTLR_EL1_M)
                && spec_sctlr_has(out, SCTLR_EL1_C) == spec_sctlr_has(sctlr, SCTLR_EL1_C)
                && spec_sctlr_has(out, SCTLR_EL1_I) == spec_sctlr_has(sctlr, SCTLR_EL1_I)
                && spec_sctlr_has(out, SCTLR_EL1_DZE) == spec_sctlr_has(sctlr, SCTLR_EL1_DZE)
                && spec_sctlr_has(out, SCTLR_EL1_UCT) == spec_sctlr_has(sctlr, SCTLR_EL1_UCT)
                && spec_sctlr_has(out, SCTLR_EL1_UCI) == spec_sctlr_has(sctlr, SCTLR_EL1_UCI)
                && (out & !SCTLR_EL1_SPAN) == (sctlr & !SCTLR_EL1_SPAN)
        ) by (bit_vector)
            requires out == (sctlr & !SCTLR_EL1_SPAN);
    }
    out
}

/// Encode `SCTLR_EL1` from `SCTLR_EL1_RES1` and control flags.
pub const fn encode_sctlr_el1(mmu: bool, dcache: bool, icache: bool, el0_cache: bool, span: bool) -> (s: u64)
    ensures
        spec_sctlr_has(s, SCTLR_EL1_M) == mmu,
        spec_sctlr_has(s, SCTLR_EL1_C) == dcache,
        spec_sctlr_has(s, SCTLR_EL1_I) == icache,
        spec_sctlr_has(s, SCTLR_EL1_DZE) == el0_cache,
        spec_sctlr_has(s, SCTLR_EL1_UCT) == el0_cache,
        spec_sctlr_has(s, SCTLR_EL1_UCI) == el0_cache,
        spec_sctlr_has(s, SCTLR_EL1_SPAN) == span,
        (s & (SCTLR_EL1_RES1 & !SCTLR_EL1_SPAN)) == (SCTLR_EL1_RES1 & !SCTLR_EL1_SPAN),
{
    let base = if span { SCTLR_EL1_RES1 } else { SCTLR_EL1_RES1 & !SCTLR_EL1_SPAN };
    let m_bit = if mmu { SCTLR_EL1_M } else { 0u64 };
    let c_bit = if dcache { SCTLR_EL1_C } else { 0u64 };
    let i_bit = if icache { SCTLR_EL1_I } else { 0u64 };
    let e_bit = if el0_cache { SCTLR_EL1_DZE | SCTLR_EL1_UCT | SCTLR_EL1_UCI } else { 0u64 };
    let s = base | m_bit | c_bit | i_bit | e_bit;
    proof {
        assert(
            spec_sctlr_has(s, SCTLR_EL1_M) == mmu
                && spec_sctlr_has(s, SCTLR_EL1_C) == dcache
                && spec_sctlr_has(s, SCTLR_EL1_I) == icache
                && spec_sctlr_has(s, SCTLR_EL1_DZE) == el0_cache
                && spec_sctlr_has(s, SCTLR_EL1_UCT) == el0_cache
                && spec_sctlr_has(s, SCTLR_EL1_UCI) == el0_cache
                && spec_sctlr_has(s, SCTLR_EL1_SPAN) == span
                && (s & (SCTLR_EL1_RES1 & !SCTLR_EL1_SPAN)) == (SCTLR_EL1_RES1 & !SCTLR_EL1_SPAN)
        ) by (bit_vector)
            requires
                base == (if span { SCTLR_EL1_RES1 } else { SCTLR_EL1_RES1 & !SCTLR_EL1_SPAN }),
                m_bit == (if mmu { SCTLR_EL1_M } else { 0u64 }),
                c_bit == (if dcache { SCTLR_EL1_C } else { 0u64 }),
                i_bit == (if icache { SCTLR_EL1_I } else { 0u64 }),
                e_bit == (if el0_cache { SCTLR_EL1_DZE | SCTLR_EL1_UCT | SCTLR_EL1_UCI } else { 0u64 }),
                s == (base | m_bit | c_bit | i_bit | e_bit);
    }
    s
}

pub proof fn lemma_kernel_mmu_sysreg_invariants()
    ensures
        spec_encode_mair_el1(MAIR_ATTR_NORMAL_WB as u8, MAIR_ATTR_DEVICE_NGNRNE as u8) == KERNEL_MAIR_EL1,
        spec_mair_attr(KERNEL_MAIR_EL1, 0u8) == 0xffu8,
        spec_mair_attr(KERNEL_MAIR_EL1, 1u8) == 0x00u8,
        spec_encode_tcr_el1(
            TCR_T0SZ_48BIT,
            TCR_T1SZ_48BIT,
            TCR_TG0_4K,
            TCR_TG1_4K,
            TCR_RGN_WB_WA,
            TCR_RGN_WB_WA,
            TCR_SH_INNER,
            TCR_IPS_40BIT,
        ) == KERNEL_TCR_EL1,
        spec_tcr_t0sz(KERNEL_TCR_EL1) == 16u64,
        spec_tcr_t1sz(KERNEL_TCR_EL1) == 16u64,
        64u64 - spec_tcr_t0sz(KERNEL_TCR_EL1) == mm::pgtable::VA_BITS as u64,
        64u64 - spec_tcr_t1sz(KERNEL_TCR_EL1) == mm::pgtable::VA_BITS as u64,
        spec_tcr_tg0(KERNEL_TCR_EL1) == TCR_TG0_4K,
        spec_tcr_tg1(KERNEL_TCR_EL1) == TCR_TG1_4K,
        spec_tcr_ips(KERNEL_TCR_EL1) == TCR_IPS_40BIT,
        spec_sctlr_preserves_res1(KERNEL_SCTLR_EL1),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_M),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_C),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_I),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_DZE),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_UCT),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_UCI),
        spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_SPAN),
{
    let m = spec_encode_mair_el1(MAIR_ATTR_NORMAL_WB as u8, MAIR_ATTR_DEVICE_NGNRNE as u8);
    assert(
        m == KERNEL_MAIR_EL1
            && spec_mair_attr(KERNEL_MAIR_EL1, 0u8) == 0xffu8
            && spec_mair_attr(KERNEL_MAIR_EL1, 1u8) == 0x00u8
    ) by (bit_vector)
        requires m == ((0xffu8 as u64) | ((0x00u8 as u64) << 8u64));
    let t = spec_encode_tcr_el1(
        TCR_T0SZ_48BIT,
        TCR_T1SZ_48BIT,
        TCR_TG0_4K,
        TCR_TG1_4K,
        TCR_RGN_WB_WA,
        TCR_RGN_WB_WA,
        TCR_SH_INNER,
        TCR_IPS_40BIT,
    );
    assert(
        t == KERNEL_TCR_EL1
            && spec_tcr_t0sz(t) == 16u64
            && spec_tcr_t1sz(t) == 16u64
            && spec_tcr_tg0(t) == 0u64
            && spec_tcr_tg1(t) == 2u64
            && spec_tcr_ips(t) == 2u64
    ) by (bit_vector)
        requires t == spec_encode_tcr_el1(16u64, 16u64, 0u64, 2u64, 1u64, 1u64, 3u64, 2u64);
    assert(
        spec_sctlr_preserves_res1(KERNEL_SCTLR_EL1)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_M)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_C)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_I)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_DZE)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_UCT)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_UCI)
            && spec_sctlr_has(KERNEL_SCTLR_EL1, SCTLR_EL1_SPAN)
    ) by (bit_vector);
}

use sync::hooks::{AtomicBoolCell, AtomicU64Cell, AtomicU8Cell};

exec static ACTIVE_KERNEL_ROOT_PA: AtomicU64Cell = AtomicU64Cell::new(0);

/// Physical address of the static identity boot root (`boot_l0`), kept intact for secondary CPU entry and kexec.
pub fn boot_root_pa() -> (pa: u64)
    ensures
        (pa % 4096u64) == 0u64,
        (pa % (mm::PAGE_SIZE as u64)) == 0u64,
{
    let raw = crate::memory::v2p(crate::sysreg::boot_l0_va());
    let pa = raw & !0xfffu64;
    proof {
        assert((mm::PAGE_SIZE as u64) == 4096u64) by (bit_vector);
        assert((pa % 4096u64) == 0u64) by (bit_vector)
            requires pa == (raw & !0xfffu64);
    }
    pa
}

pub fn set_kernel_root_pa(pa: u64) {
    ACTIVE_KERNEL_ROOT_PA.store(pa & !0xfffu64);
}

/// Physical address of the active kernel TTBR1 root table.
pub fn kernel_root_pa() -> (pa: u64)
    ensures
        (pa % 4096u64) == 0u64,
        (pa % (mm::PAGE_SIZE as u64)) == 0u64,
{
    let active = ACTIVE_KERNEL_ROOT_PA.load();
    let pa = if active != 0 {
        active & !0xfffu64
    } else {
        boot_root_pa()
    };
    proof {
        assert((mm::PAGE_SIZE as u64) == 4096u64) by (bit_vector);
        assert((pa % 4096u64) == 0u64) by (bit_vector)
            requires
                (active != 0u64 ==> pa == (active & !0xfffu64)),
                (active == 0u64 ==> (pa % 4096u64) == 0u64);
    }
    pa
}

pub const ASID_BITS: u64 = 16;
pub const ASID_MAX_8: u16 = 255;
pub const ASID_MAX: u16 = 65535;
pub const MAX_ASID_GEN: u64 = 0x0000_ffff_ffff_ffffu64;

/// ARMv8.4+ `FEAT_TTL` translation-table level hints (`[47:44]` of `TLBI VA*` operand).
pub const TLBI_TTL_UNKNOWN: u64 = 0;
pub const TLBI_TTL_4K_L1: u64 = 0b0101;
pub const TLBI_TTL_4K_L2: u64 = 0b0110;
pub const TLBI_TTL_4K_L3: u64 = 0b0111;
pub const TLBI_TTL_16K_L2: u64 = 0b1010;
pub const TLBI_TTL_16K_L3: u64 = 0b1011;

/// ARMv8.4 `FEAT_TLBIRANGE` TG encodings (`[47:46]` of `TLBI RVA*` operand).
pub const TLBI_RANGE_TG_4K: u64 = 1;
pub const TLBI_RANGE_TG_16K: u64 = 2;

/// Generational ARM64 hardware ASID allocator (`1..=max_asid`; `0` reserved for kernel).
/// Supports 16-bit ASIDs (`1..=65535`) on ARMv8.4-A+ (M1, Oryon, QEMU `max`) and 8-bit fallback.
pub struct AsidAllocator {
    next: u32,
    max_asid: u16,
    gen: u64,
    pub rollovers: u64,
}

impl AsidAllocator {
    pub closed spec fn spec_wf(&self) -> bool {
        self.max_asid >= 1u16
            && 1u32 <= self.next
            && self.next <= (self.max_asid as u32) + 1u32
            && 1u64 <= self.gen
            && self.gen <= MAX_ASID_GEN
    }

    pub closed spec fn spec_rollovers(&self) -> u64 {
        self.rollovers
    }

    pub closed spec fn spec_max_asid(&self) -> u16 {
        self.max_asid
    }

    pub const fn new() -> (a: Self)
        ensures
            a.spec_wf(),
            a.spec_rollovers() == 0,
            a.spec_max_asid() == ASID_MAX,
    {
        AsidAllocator { next: 1, max_asid: ASID_MAX, gen: 1, rollovers: 0 }
    }

    pub const fn new_with_max(max_asid: u16) -> (a: Self)
        requires
            max_asid >= 1u16,
        ensures
            a.spec_wf(),
            a.spec_rollovers() == 0,
            a.spec_max_asid() == max_asid,
    {
        AsidAllocator { next: 1, max_asid, gen: 1, rollovers: 0 }
    }

    pub fn max_asid(&self) -> (m: u16)
        requires
            self.spec_wf(),
        ensures
            m == self.spec_max_asid(),
            m >= 1u16,
    {
        self.max_asid
    }

    pub fn generation(&self) -> (g: u64)
        requires
            self.spec_wf(),
        ensures
            1 <= g && g <= MAX_ASID_GEN,
    {
        self.gen
    }

    /// Allocate `(generation << 16) | asid` and report whether generation rolled over
    /// (`tlbi vmalle1is` required across CPUs).
    pub fn alloc(&mut self) -> (res: (u64, bool))
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_wf(),
            final(self).spec_max_asid() == old(self).spec_max_asid(),
            (res.0 & 0xffffu64) >= 1 && (res.0 & 0xffffu64) <= (old(self).spec_max_asid() as u64),
            (res.0 >> 16u64) >= 1,
    {
        let asid: u64;
        let rolled: bool;
        let max_u32 = self.max_asid as u32;
        if self.next > max_u32 {
            self.gen = if self.gen < MAX_ASID_GEN { self.gen + 1 } else { 1 };
            if self.rollovers < u64::MAX {
                self.rollovers += 1;
            }
            asid = 1;
            self.next = 2;
            rolled = true;
        } else {
            asid = self.next as u64;
            self.next += 1;
            rolled = false;
        }
        let gen = self.gen;
        let token = (gen << 16u64) | asid;
        proof {
            assert(
                asid >= 1u64 && asid <= 65535u64 && gen >= 1u64 && gen <= MAX_ASID_GEN
                    && MAX_ASID_GEN == 0x0000_ffff_ffff_ffffu64
                    ==> ((((gen << 16u64) | asid) & 0xffffu64) == asid
                        && (((gen << 16u64) | asid) >> 16u64) == gen)
            ) by (bit_vector);
        }
        (token, rolled)
    }
}

pub const fn asid_of(token: u64) -> (asid: u16)
    ensures
        asid as u64 == (token & 0xffffu64),
{
    let lo = token & 0xffffu64;
    proof {
        assert(lo <= 65535u64) by (bit_vector)
            requires lo == (token & 0xffffu64);
    }
    lo as u16
}

pub const fn gen_of(token: u64) -> (gen: u64)
    ensures
        gen == (token >> 16u64),
{
    token >> 16u64
}

/// Encode 16-bit hardware ASID into `TTBR0_EL1[63:48]`, L0 table PA `[47:1]`, and optional `CnP` bit 0.
pub const fn encode_ttbr0_cnp(asid: u16, root_pa: u64, cnp: bool) -> (ttbr0: u64)
    ensures
        ((ttbr0 >> 48u64) & 0xffffu64) == (asid as u64),
        (ttbr0 & 0x0000_ffff_ffff_fffeu64) == (root_pa & 0x0000_ffff_ffff_fffeu64),
        ((ttbr0 & 1u64) != 0u64) == cnp,
{
    let hi = (asid as u64) << 48u64;
    let lo = root_pa & 0x0000_ffff_ffff_fffeu64;
    let cbit = if cnp { 1u64 } else { 0u64 };
    let ttbr0 = hi | lo | cbit;
    proof {
        assert(
            hi == ((asid as u64) << 48u64)
                && lo == (root_pa & 0x0000_ffff_ffff_fffeu64)
                && (cbit == 0u64 || cbit == 1u64)
                && ttbr0 == (hi | lo | cbit)
                ==> (((ttbr0 >> 48u64) & 0xffffu64) == (asid as u64)
                    && (ttbr0 & 0x0000_ffff_ffff_fffeu64) == lo
                    && (ttbr0 & 1u64) == cbit)
        ) by (bit_vector);
    }
    ttbr0
}

/// Encode 16-bit hardware ASID into `TTBR0_EL1[63:48]` alongside L0 table PA `[47:0]` (`CnP = 0`).
pub const fn encode_ttbr0(asid: u16, root_pa: u64) -> (ttbr0: u64)
    ensures
        ((ttbr0 >> 48u64) & 0xffffu64) == (asid as u64),
        (ttbr0 & 0x0000_ffff_ffff_fffeu64) == (root_pa & 0x0000_ffff_ffff_fffeu64),
{
    encode_ttbr0_cnp(asid, root_pa, false)
}

pub const fn decode_ttbr0_asid(ttbr0: u64) -> (asid: u16) {
    let hi = (ttbr0 >> 48u64) & 0xffffu64;
    proof {
        assert(hi <= 65535u64) by (bit_vector)
            requires hi == ((ttbr0 >> 48u64) & 0xffffu64);
    }
    hi as u16
}

/// Encode `(ASID[63:48] | TTL[47:44] | VA[55:12] in [43:0])` operand for ARMv8.4 `tlbi vae1is/vale1is, Xt`.
pub const fn tlbi_va_arg_ttl(asid: u16, va: u64, ttl: u64) -> (arg: u64)
    ensures
        (arg >> 48u64) == (asid as u64),
        ((arg >> 44u64) & 0xfu64) == (ttl & 0xfu64),
        (arg & 0x0000_0fff_ffff_ffffu64) == ((va >> 12u64) & 0x0000_0fff_ffff_ffffu64),
{
    let hi = (asid as u64) << 48u64;
    let tb = (ttl & 0xfu64) << 44u64;
    let lo = (va >> 12u64) & 0x0000_0fff_ffff_ffffu64;
    let arg = hi | tb | lo;
    proof {
        assert(
            hi == ((asid as u64) << 48u64)
                && tb == ((ttl & 0xfu64) << 44u64)
                && lo == ((va >> 12u64) & 0x0000_0fff_ffff_ffffu64)
                && arg == (hi | tb | lo)
                ==> ((arg >> 48u64) == (asid as u64)
                    && ((arg >> 44u64) & 0xfu64) == (ttl & 0xfu64)
                    && (arg & 0x0000_0fff_ffff_ffffu64) == lo)
        ) by (bit_vector);
    }
    arg
}

/// Encode `(ASID[63:48] | VA[55:12] in [43:0])` with `TTL = 0` (unknown level).
pub const fn tlbi_va_arg(asid: u16, va: u64) -> (arg: u64) {
    tlbi_va_arg_ttl(asid, va, TLBI_TTL_UNKNOWN)
}

/// Encode ARMv8.4 `FEAT_TLBIRANGE` (`TLBI RVAE1IS` / `RVALE1IS`) operand:
/// `[63:48]=ASID, [47:46]=TG, [45:44]=SCALE, [43:39]=NUM, [38:37]=TTL, [36:0]=BaseADDR`.
pub const fn encode_tlbi_range_arg(
    asid: u16,
    va: u64,
    num: u64,
    scale: u64,
    tg: u64,
    ttl_lvl: u64,
) -> (arg: u64)
    requires
        num < 32u64,
        scale < 4u64,
        tg < 4u64,
        ttl_lvl < 4u64,
    ensures
        (arg >> 48u64) == (asid as u64),
        ((arg >> 46u64) & 3u64) == tg,
        ((arg >> 44u64) & 3u64) == scale,
        ((arg >> 39u64) & 0x1fu64) == num,
        ((arg >> 37u64) & 3u64) == ttl_lvl,
        (arg & 0x0000_001f_ffff_ffffu64) == ((va >> 12u64) & 0x0000_001f_ffff_ffffu64),
{
    let a = (asid as u64) << 48u64;
    let g = tg << 46u64;
    let s = scale << 44u64;
    let n = num << 39u64;
    let t = ttl_lvl << 37u64;
    let b = (va >> 12u64) & 0x0000_001f_ffff_ffffu64;
    let arg = a | g | s | n | t | b;
    proof {
        assert(
            num < 32u64 && scale < 4u64 && tg < 4u64 && ttl_lvl < 4u64
                && a == ((asid as u64) << 48u64)
                && g == (tg << 46u64)
                && s == (scale << 44u64)
                && n == (num << 39u64)
                && t == (ttl_lvl << 37u64)
                && b == ((va >> 12u64) & 0x0000_001f_ffff_ffffu64)
                && arg == (a | g | s | n | t | b)
                ==> ((arg >> 48u64) == (asid as u64)
                    && ((arg >> 46u64) & 3u64) == tg
                    && ((arg >> 44u64) & 3u64) == scale
                    && ((arg >> 39u64) & 0x1fu64) == num
                    && ((arg >> 37u64) & 3u64) == ttl_lvl
                    && (arg & 0x0000_001f_ffff_ffffu64) == b)
        ) by (bit_vector);
    }
    arg
}

/// Plan one `TLBI RVA*` range invalidation step for `pages_left >= 2` (4 KiB pages):
/// returns `(scale, num, step_pages)` with `step_pages == (num + 1) * 2^(5*scale + 1) <= pages_left`.
pub const fn plan_tlbi_range_step(pages_left: u64) -> (res: (u64, u64, u64))
    requires
        pages_left >= 2u64,
    ensures
        res.0 < 4u64,
        res.1 < 32u64,
        res.2 >= 2u64,
        res.2 <= pages_left,
{
    if pages_left >= 65536u64 {
        let q = pages_left / 65536u64;
        let cnt = if q > 32u64 { 32u64 } else { q };
        (3u64, cnt - 1u64, cnt * 65536u64)
    } else if pages_left >= 2048u64 {
        let cnt = pages_left / 2048u64;
        (2u64, cnt - 1u64, cnt * 2048u64)
    } else if pages_left >= 64u64 {
        let cnt = pages_left / 64u64;
        (1u64, cnt - 1u64, cnt * 64u64)
    } else {
        let cnt = pages_left / 2u64;
        (0u64, cnt - 1u64, cnt * 2u64)
    }
}

pub const fn is_same_asid_gen(token: u64, cur_gen: u64) -> (ok: bool) {
    token != 0 && (token & 0xffffu64) != 0 && (token >> 16u64) == cur_gen
}

// ---- Runtime ARMv8.4+ MMU / CPU feature detection & activation ------------

exec static HW_ASID16: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_TLBIRANGE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_CNP: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_HAFDBS: AtomicU8Cell = AtomicU8Cell::new(0);
exec static HW_ECV: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_WFXT: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_SB: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_DIT: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_PAUTH: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_BTI: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_AES: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_SHA256: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_TGRAN16: AtomicBoolCell = AtomicBoolCell::new(false);
exec static HW_PA_BITS: AtomicU8Cell = AtomicU8Cell::new(40);

pub fn has_asid16() -> bool { HW_ASID16.load_relaxed() }
pub fn has_tlbirange() -> bool { HW_TLBIRANGE.load_relaxed() }
pub fn has_cnp() -> bool { HW_CNP.load_relaxed() }
pub fn hafdbs_level() -> u8 { HW_HAFDBS.load() }
pub fn has_ecv() -> bool { HW_ECV.load_relaxed() }
pub fn has_wfxt() -> bool { HW_WFXT.load_relaxed() }
pub fn has_sb() -> bool { HW_SB.load_relaxed() }
pub fn has_dit() -> bool { HW_DIT.load_relaxed() }
pub fn has_pauth() -> bool { HW_PAUTH.load_relaxed() }
pub fn has_bti() -> bool { HW_BTI.load_relaxed() }
pub fn has_aes_ce() -> bool { HW_AES.load_relaxed() }
pub fn has_sha256_ce() -> bool { HW_SHA256.load_relaxed() }
pub fn has_tgran16() -> bool { HW_TGRAN16.load_relaxed() }
pub fn hw_pa_bits() -> u8 { HW_PA_BITS.load() }

/// Clamp `ID_AA64MMFR0_EL1.PARange` to `TCR_EL1.IPS` (up to 48-bit = `5`, supporting M1 & Snapdragon 8 Elite).
pub const fn clamp_ips_from_parange(parange: u64) -> (ips: u64)
    ensures
        ips <= TCR_IPS_48BIT,
{
    let r = parange & 0xfu64;
    if r >= TCR_IPS_48BIT { TCR_IPS_48BIT } else { r }
}

/// Compute upgraded `TCR_EL1` enabling Top Byte Ignore (`TBI0`), 16-bit ASID (`AS`), hardware AF/DBM (`HA`/`HD`), and dynamic `IPS`.
pub const fn upgrade_tcr_el1(tcr: u64, asid16: bool, hafdbs: u8, parange: u64) -> (out: u64)
    ensures
        (out & TCR_TBI0) != 0u64,
        asid16 ==> (out & TCR_AS_16BIT) != 0u64,
        hafdbs >= 1u8 ==> (out & TCR_HA) != 0u64,
        hafdbs >= 2u8 ==> (out & TCR_HD) != 0u64,
{
    let ips = clamp_ips_from_parange(parange);
    let masked_or_ips = (tcr & !TCR_IPS_MASK) | (ips << TCR_IPS_SHIFT);
    let base = masked_or_ips | TCR_TBI0;
    let with_as = if asid16 { base | TCR_AS_16BIT } else { base };
    let with_ha = if hafdbs >= 1u8 { with_as | TCR_HA } else { with_as };
    let out = if hafdbs >= 2u8 { with_ha | TCR_HD } else { with_ha };
    proof {
        assert(
            ((out & TCR_TBI0) != 0u64)
                && (asid16 ==> (out & TCR_AS_16BIT) != 0u64)
                && (hafdbs >= 1u8 ==> (out & TCR_HA) != 0u64)
                && (hafdbs >= 2u8 ==> (out & TCR_HD) != 0u64)
        ) by (bit_vector)
            requires
                base == (masked_or_ips | TCR_TBI0),
                with_as == (if asid16 { base | TCR_AS_16BIT } else { base }),
                with_ha == (if hafdbs >= 1u8 { with_as | TCR_HA } else { with_as }),
                out == (if hafdbs >= 2u8 { with_ha | TCR_HD } else { with_ha });
    }
    out
}

/// Encode `TCR_EL1` for 16 KiB granule (Apple M1 native DART / Android 16K Snapdragon 8 Elite):
/// 47-bit VA (`T0SZ = T1SZ = 17`, 3-level tables), `TG0 = 2`, `TG1 = 1`, WB inner-shareable,
/// dynamic `IPS`, 16-bit ASID, and `FEAT_HAFDBS`.
pub const fn encode_tcr_el1_16k(ips: u64, asid16: bool, hafdbs: u8) -> (tcr: u64)
    requires
        ips < 8u64,
    ensures
        spec_tcr_t0sz(tcr) == 17u64,
        spec_tcr_t1sz(tcr) == 17u64,
        spec_tcr_tg0(tcr) == TCR_TG0_16K,
        spec_tcr_tg1(tcr) == TCR_TG1_16K,
        spec_tcr_ips(tcr) == ips,
        asid16 ==> (tcr & TCR_AS_16BIT) != 0u64,
        hafdbs >= 1u8 ==> (tcr & TCR_HA) != 0u64,
        hafdbs >= 2u8 ==> (tcr & TCR_HD) != 0u64,
{
    let base = encode_tcr_el1(
        17u64,
        17u64,
        TCR_TG0_16K,
        TCR_TG1_16K,
        TCR_RGN_WB_WA,
        TCR_RGN_WB_WA,
        TCR_SH_INNER,
        ips,
    );
    let with_as = if asid16 { base | TCR_AS_16BIT } else { base };
    let with_ha = if hafdbs >= 1u8 { with_as | TCR_HA } else { with_as };
    let tcr = if hafdbs >= 2u8 { with_ha | TCR_HD } else { with_ha };
    proof {
        assert(
            spec_tcr_t0sz(tcr) == 17u64
                && spec_tcr_t1sz(tcr) == 17u64
                && spec_tcr_tg0(tcr) == TCR_TG0_16K
                && spec_tcr_tg1(tcr) == TCR_TG1_16K
                && spec_tcr_ips(tcr) == ips
                && (asid16 ==> (tcr & TCR_AS_16BIT) != 0u64)
                && (hafdbs >= 1u8 ==> (tcr & TCR_HA) != 0u64)
                && (hafdbs >= 2u8 ==> (tcr & TCR_HD) != 0u64)
        ) by (bit_vector)
            requires
                ips < 8u64,
                base == spec_encode_tcr_el1(17u64, 17u64, TCR_TG0_16K, TCR_TG1_16K, TCR_RGN_WB_WA, TCR_RGN_WB_WA, TCR_SH_INNER, ips),
                with_as == (if asid16 { base | TCR_AS_16BIT } else { base }),
                with_ha == (if hafdbs >= 1u8 { with_as | TCR_HA } else { with_as }),
                tcr == (if hafdbs >= 2u8 { with_ha | TCR_HD } else { with_ha });
    }
    tcr
}

pub fn probe_early_bti() -> bool {
    let pfr1 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Pfr1El1, 0);
    (pfr1 & 0xfu64) >= 1u64
}

/// Probe ARMv8.4-A+ CPU/MMU ID registers and activate 16-bit ASIDs, `FEAT_HAFDBS`, dynamic `IPS`,
/// and `FEAT_TTCNP` (`TTBR1_EL1.CnP = 1`), plus `SCTLR_EL1.BT1` on `FEAT_BTI` hardware.
/// Must run on CPU 0 before bringing up secondaries.
pub fn init_arm84_features() {
    let mmfr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Mmfr0El1, 0);
    let mmfr1 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Mmfr1El1, 0);
    let mmfr2 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Mmfr2El1, 0);
    let isar0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Isar0El1, 0);
    let isar1 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Isar1El1, 0);
    let isar2 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSysregS3_0C0C6_2, 0);
    let pfr0 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Pfr0El1, 0);
    let pfr1 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadIdAa64Pfr1El1, 0);

    let parange = mmfr0 & 0xfu64;
    let asid16 = ((mmfr0 >> 4u64) & 0xfu64) == 2u64;
    let tgran16 = ((mmfr0 >> 20u64) & 0xfu64) >= 1u64;
    let ecv = ((mmfr0 >> 60u64) & 0xfu64) >= 1u64;
    let hafdbs = (mmfr1 & 0xfu64) as u8;
    let cnp = (mmfr2 & 0xfu64) >= 1u64;
    let tlbirange = ((isar0 >> 56u64) & 0xfu64) >= 2u64;
    let aes = ((isar0 >> 4u64) & 0xfu64) >= 1u64;
    let sha256 = ((isar0 >> 12u64) & 0xfu64) >= 1u64;
    let sb = ((isar1 >> 36u64) & 0xfu64) >= 1u64;
    let wfxt = (isar2 & 0xfu64) >= 2u64;
    let pauth = (((isar1 >> 4u64) & 0xfu64) >= 1u64)
        || (((isar1 >> 8u64) & 0xfu64) >= 1u64)
        || (((isar2 >> 12u64) & 0xfu64) >= 1u64);
    let dit = ((pfr0 >> 48u64) & 0xfu64) >= 1u64;
    let bti = (pfr1 & 0xfu64) >= 1u64;

    HW_ASID16.store(asid16);
    HW_TLBIRANGE.store(tlbirange);
    HW_CNP.store(cnp);
    HW_HAFDBS.store(hafdbs);
    HW_ECV.store(ecv);
    HW_WFXT.store(wfxt);
    HW_SB.store(sb);
    HW_DIT.store(dit);
    HW_PAUTH.store(pauth);
    HW_BTI.store(bti);
    HW_AES.store(aes);
    HW_SHA256.store(sha256);
    HW_TGRAN16.store(tgran16);
    let ips = clamp_ips_from_parange(parange);
    let pa_b = match tcr_ips_bits(ips) {
        Some(b) => b as u8,
        None => 40u8,
    };
    HW_PA_BITS.store(pa_b);

    let cur_tcr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadTcrEl1, 0);
    let new_tcr = upgrade_tcr_el1(cur_tcr, asid16, hafdbs, parange);
    if new_tcr != cur_tcr {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteTcrEl1, new_tcr);
    }
    if cnp {
        let cur_ttbr1 = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadTtbr1El1, 0);
        if (cur_ttbr1 & TTBR_CNP) == 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteTtbr1El1, cur_ttbr1 | TTBR_CNP);
        }
    }
    if bti {
        let cur_sctlr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSctlrEl1, 0);
        if (cur_sctlr & SCTLR_EL1_BT1) == 0 {
            let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteSctlrEl1, cur_sctlr | SCTLR_EL1_BT1);
            crate::sysreg::isb();
        }
    }
}

} // verus!
