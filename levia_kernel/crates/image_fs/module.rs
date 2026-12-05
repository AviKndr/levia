// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified ELF64 relocatable module validator, modinfo/vermagic parser, and dep solver (`kernel/module/`).

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_MOD_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_MOD_ORDER: usize = 20;

// ELF64 constants
pub const ELFCLASS64: u8 = 2;
pub const ELFDATA2LSB: u8 = 1;
pub const ET_REL: u16 = 1;
pub const EM_AARCH64: u16 = 183;

pub const SHT_PROGBITS: u32 = 1;
pub const SHT_SYMTAB: u32 = 2;
pub const SHT_STRTAB: u32 = 3;
pub const SHT_RELA: u32 = 4;
pub const SHT_NOBITS: u32 = 8;
pub const SHF_WRITE: u64 = 1;
pub const SHF_ALLOC: u64 = 2;
pub const SHF_EXECINSTR: u64 = 4;
pub const SHN_UNDEF: u16 = 0;
pub const SHN_ABS: u16 = 0xfff1;
pub const SHN_COMMON: u16 = 0xfff2;

// AArch64 relocations
pub const R_AARCH64_NONE: u32 = 0;
pub const R_AARCH64_NULL: u32 = 256;
pub const R_AARCH64_ABS64: u32 = 257;
pub const R_AARCH64_ABS32: u32 = 258;
pub const R_AARCH64_ABS16: u32 = 259;
pub const R_AARCH64_PREL64: u32 = 260;
pub const R_AARCH64_PREL32: u32 = 261;
pub const R_AARCH64_PREL16: u32 = 262;
pub const R_AARCH64_MOVW_UABS_G0: u32 = 263;
pub const R_AARCH64_MOVW_UABS_G0_NC: u32 = 264;
pub const R_AARCH64_MOVW_UABS_G1: u32 = 265;
pub const R_AARCH64_MOVW_UABS_G1_NC: u32 = 266;
pub const R_AARCH64_MOVW_UABS_G2: u32 = 267;
pub const R_AARCH64_MOVW_UABS_G2_NC: u32 = 268;
pub const R_AARCH64_MOVW_UABS_G3: u32 = 269;
pub const R_AARCH64_MOVW_SABS_G0: u32 = 270;
pub const R_AARCH64_MOVW_SABS_G1: u32 = 271;
pub const R_AARCH64_MOVW_SABS_G2: u32 = 272;
pub const R_AARCH64_LD_PREL_LO19: u32 = 273;
pub const R_AARCH64_ADR_PREL_LO21: u32 = 274;
pub const R_AARCH64_ADR_PREL_PG_HI21: u32 = 275;
pub const R_AARCH64_ADR_PREL_PG_HI21_NC: u32 = 276;
pub const R_AARCH64_ADD_ABS_LO12_NC: u32 = 277;
pub const R_AARCH64_LDST8_ABS_LO12_NC: u32 = 278;
pub const R_AARCH64_TSTBR14: u32 = 279;
pub const R_AARCH64_CONDBR19: u32 = 280;
pub const R_AARCH64_JUMP26: u32 = 282;
pub const R_AARCH64_CALL26: u32 = 283;
pub const R_AARCH64_LDST16_ABS_LO12_NC: u32 = 284;
pub const R_AARCH64_LDST32_ABS_LO12_NC: u32 = 285;
pub const R_AARCH64_LDST64_ABS_LO12_NC: u32 = 286;
pub const R_AARCH64_MOVW_PREL_G0: u32 = 287;
pub const R_AARCH64_MOVW_PREL_G0_NC: u32 = 288;
pub const R_AARCH64_MOVW_PREL_G1: u32 = 289;
pub const R_AARCH64_MOVW_PREL_G1_NC: u32 = 290;
pub const R_AARCH64_MOVW_PREL_G2: u32 = 291;
pub const R_AARCH64_MOVW_PREL_G2_NC: u32 = 292;
pub const R_AARCH64_MOVW_PREL_G3: u32 = 293;
pub const R_AARCH64_LDST128_ABS_LO12_NC: u32 = 299;

pub const PLT_LDR_X16: u32 = 0x5800_0050;
pub const PLT_BR_X16: u32 = 0xd61f_0200;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ModuleState {
    Coming,
    Live,
    Going,
}

#[derive(Clone, Copy)]
pub struct ModuleLifecycle {
    pub state: ModuleState,
    pub refcnt: u32,
}

impl ModuleLifecycle {
    pub open spec fn is_coming(self) -> bool {
        match self.state {
            ModuleState::Coming => true,
            _ => false,
        }
    }

    pub open spec fn is_live(self) -> bool {
        match self.state {
            ModuleState::Live => true,
            _ => false,
        }
    }

    pub open spec fn is_going(self) -> bool {
        match self.state {
            ModuleState::Going => true,
            _ => false,
        }
    }

    pub open spec fn spec_eq(self, other: Self) -> bool {
        self.refcnt == other.refcnt && match (self.state, other.state) {
            (ModuleState::Coming, ModuleState::Coming) => true,
            (ModuleState::Live, ModuleState::Live) => true,
            (ModuleState::Going, ModuleState::Going) => true,
            _ => false,
        }
    }

    pub fn new_coming() -> (res: Self)
        ensures
            res.is_coming(),
            res.refcnt == 0,
    {
        ModuleLifecycle { state: ModuleState::Coming, refcnt: 0 }
    }

    pub fn transition_live(&mut self) -> (ok: bool)
        ensures
            old(self).is_coming() ==> (ok && final(self).is_live() && final(self).refcnt == old(self).refcnt),
            !old(self).is_coming() ==> (!ok && final(self).spec_eq(*old(self))),
    {
        match self.state {
            ModuleState::Coming => {
                self.state = ModuleState::Live;
                true
            }
            _ => false,
        }
    }

    pub fn try_get(&mut self) -> (ok: bool)
        ensures
            (old(self).is_live() && old(self).refcnt < u32::MAX)
                ==> (ok && final(self).is_live() && final(self).refcnt == old(self).refcnt + 1),
            !(old(self).is_live() && old(self).refcnt < u32::MAX)
                ==> (!ok && final(self).spec_eq(*old(self))),
    {
        match self.state {
            ModuleState::Live => {
                if self.refcnt < u32::MAX {
                    self.refcnt = self.refcnt + 1;
                    true
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    pub fn try_put(&mut self) -> (ok: bool)
        ensures
            old(self).refcnt > 0
                ==> (ok && final(self).refcnt == old(self).refcnt - 1 && match (final(self).state, old(self).state) {
                    (ModuleState::Coming, ModuleState::Coming) => true,
                    (ModuleState::Live, ModuleState::Live) => true,
                    (ModuleState::Going, ModuleState::Going) => true,
                    _ => false,
                }),
            old(self).refcnt == 0 ==> (!ok && final(self).spec_eq(*old(self))),
    {
        if self.refcnt > 0 {
            self.refcnt = self.refcnt - 1;
            true
        } else {
            false
        }
    }

    pub fn try_unload(&mut self) -> (ok: bool)
        ensures
            (old(self).is_live() && old(self).refcnt == 0)
                ==> (ok && final(self).is_going() && final(self).refcnt == 0),
            !(old(self).is_live() && old(self).refcnt == 0)
                ==> (!ok && final(self).spec_eq(*old(self))),
    {
        match self.state {
            ModuleState::Live => {
                if self.refcnt == 0 {
                    self.state = ModuleState::Going;
                    true
                } else {
                    false
                }
            }
            _ => false,
        }
    }

    pub fn state_name(&self) -> (res: &'static str)
    {
        match self.state {
            ModuleState::Coming => "Loading",
            ModuleState::Live => "Live",
            ModuleState::Going => "Unloading",
        }
    }
}

pub open spec fn is_pow2(x: usize) -> bool {
    x > 0 && (x & sub(x, 1)) == 0
}

pub open spec fn spec_le16(b0: u8, b1: u8) -> u16 {
    (b0 as u16) | ((b1 as u16) << 8)
}

pub fn g16(b: &[u8], o: usize) -> (res: u16)
    requires o + 2 <= b.len(),
    ensures res == spec_le16(b@[o as int], b@[o + 1]),
{
    (b[o] as u16) | ((b[o + 1] as u16) << 8u16)
}

pub fn g32(b: &[u8], o: usize) -> (res: u32)
    requires o + 4 <= b.len(),
{
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

pub fn g64(b: &[u8], o: usize) -> (res: u64)
    requires o + 8 <= b.len(),
{
    (b[o] as u64)
        | ((b[o + 1] as u64) << 8u64)
        | ((b[o + 2] as u64) << 16u64)
        | ((b[o + 3] as u64) << 24u64)
        | ((b[o + 4] as u64) << 32u64)
        | ((b[o + 5] as u64) << 40u64)
        | ((b[o + 6] as u64) << 48u64)
        | ((b[o + 7] as u64) << 56u64)
}

pub fn g_i64(b: &[u8], o: usize) -> (res: i64)
    requires o + 8 <= b.len(),
{
    g64(b, o) as i64
}

pub struct EhdrMeta {
    pub shoff: usize,
    pub shentsize: usize,
    pub shnum: usize,
    pub shstrndx: usize,
    pub sh_end: usize,
}

impl EhdrMeta {
    pub open spec fn wf(&self, blob_len: nat) -> bool {
        &&& blob_len >= 64
        &&& self.shentsize >= 64
        &&& self.shnum > 0
        &&& self.shstrndx < self.shnum
        &&& self.sh_end == self.shoff + self.shnum * self.shentsize
        &&& self.sh_end <= blob_len
    }
}

pub struct Shdr {
    pub name_off: u32,
    pub sh_type: u32,
    pub flags: u64,
    pub offset: usize,
    pub size: usize,
    pub link: usize,
    pub info: usize,
    pub align: usize,
}

pub struct Sym {
    pub name_off: u32,
    pub info: u8,
    pub shndx: u16,
    pub value: u64,
}

pub struct RelaEntry {
    pub r_off: usize,
    pub r_add: i64,
    pub sym_i: usize,
    pub r_type: u32,
}

pub fn norm_align(raw: u64, min_align: usize, max_align: usize) -> (res: Option<usize>)
    requires
        is_pow2(min_align),
        is_pow2(max_align),
        min_align <= max_align,
    ensures
        match res {
            Some(a) => is_pow2(a) && min_align <= a && a <= max_align,
            None => true,
        },
{
    if raw == 0 {
        return Some(min_align);
    }
    if (raw & (raw - 1)) != 0 {
        return None;
    }
    let clamped = if raw >= max_align as u64 {
        max_align
    } else if raw <= min_align as u64 {
        min_align
    } else {
        raw as usize
    };
    proof {
        if raw >= max_align as u64 {
            assert(is_pow2(clamped));
        } else if raw <= min_align as u64 {
            assert(is_pow2(clamped));
        } else {
            let rm1: u64 = sub(raw, 1u64);
            let cm1: usize = sub(clamped, 1usize);
            assert((raw & rm1) == 0u64);
            assert(clamped > 0usize && (clamped & cm1) == 0usize) by (bit_vector)
                requires
                    raw > 0u64,
                    rm1 == sub(raw, 1u64),
                    (raw & rm1) == 0u64,
                    clamped as u64 == raw,
                    cm1 == sub(clamped, 1usize);
        }
    }
    Some(clamped)
}

pub fn align_up_checked(val: usize, align: usize) -> (res: Option<usize>)
    requires is_pow2(align),
    ensures
        match res {
            Some(v) => v >= val && (v & sub(align, 1)) == 0 && v < val + align,
            None => true,
        },
{
    let mask_low = align - 1;
    let bumped = val.checked_add(mask_low)?;
    let r = bumped & !mask_low;
    proof {
        assert(bumped >= val && bumped >= mask_low);
        assert(r >= val && (r & mask_low) == 0usize && r <= bumped) by (bit_vector)
            requires
                align > 0usize,
                mask_low == sub(align, 1usize),
                (align & mask_low) == 0usize,
                bumped == add(val, mask_low),
                bumped >= val,
                r == (bumped & !mask_low);
    }
    Some(r)
}

pub fn validate_ehdr(blob: &[u8]) -> (res: Option<EhdrMeta>)
    ensures
        match res {
            Some(m) => {
                &&& m.wf(blob@.len())
                &&& blob@[0] == 0x7fu8 && blob@[1] == b'E' && blob@[2] == b'L' && blob@[3] == b'F'
                &&& blob@[4] == ELFCLASS64 && blob@[5] == ELFDATA2LSB
                &&& spec_le16(blob@[16], blob@[17]) == ET_REL
                &&& spec_le16(blob@[18], blob@[19]) == EM_AARCH64
            }
            None => true,
        },
{
    if blob.len() < 64 {
        return None;
    }
    if blob[0] != 0x7f || blob[1] != b'E' || blob[2] != b'L' || blob[3] != b'F' {
        return None;
    }
    if blob[4] != ELFCLASS64 || blob[5] != ELFDATA2LSB {
        return None;
    }
    if g16(blob, 16) != ET_REL || g16(blob, 18) != EM_AARCH64 {
        return None;
    }
    let shoff = g64(blob, 40) as usize;
    let shentsize = g16(blob, 58) as usize;
    let shnum = g16(blob, 60) as usize;
    let shstrndx = g16(blob, 62) as usize;
    if shentsize < 64 || shnum == 0 || shstrndx >= shnum {
        return None;
    }
    let table_sz = shnum.checked_mul(shentsize)?;
    let sh_end = shoff.checked_add(table_sz)?;
    if sh_end > blob.len() {
        return None;
    }
    Some(EhdrMeta { shoff, shentsize, shnum, shstrndx, sh_end })
}

pub fn parse_shdr(blob: &[u8], meta: &EhdrMeta, idx: usize) -> (res: Option<Shdr>)
    requires
        meta.wf(blob@.len()),
        idx < meta.shnum,
    ensures
        match res {
            Some(sh) => {
                &&& is_pow2(sh.align)
                &&& sh.align <= 4096
                &&& (sh.sh_type != SHT_NOBITS ==> (sh.offset + sh.size <= blob@.len()))
            }
            None => true,
        },
{
    proof {
        assert(idx * meta.shentsize + meta.shentsize <= meta.shnum * meta.shentsize) by (nonlinear_arith)
            requires
                idx < meta.shnum,
                meta.shentsize >= 64;
    }
    let o = meta.shoff + idx * meta.shentsize;
    proof {
        assert(1usize <= 4096usize);
        assert((1usize & 0usize) == 0usize && (4096usize & 4095usize) == 0usize) by (bit_vector);
    }
    let align = norm_align(g64(blob, o + 48), 1, 4096)?;
    let offset = g64(blob, o + 24) as usize;
    let size = g64(blob, o + 32) as usize;
    let sh_type = g32(blob, o + 4);
    if sh_type != SHT_NOBITS {
        if offset > blob.len() || size > blob.len() - offset {
            return None;
        }
    }
    Some(Shdr {
        name_off: g32(blob, o),
        sh_type,
        flags: g64(blob, o + 8),
        offset,
        size,
        link: g32(blob, o + 40) as usize,
        info: g32(blob, o + 44) as usize,
        align,
    })
}

pub fn shdr_file_span(sh: &Shdr, blob_len: usize) -> (res: Option<(usize, usize)>)
    ensures
        match res {
            Some((start, end)) => {
                &&& sh.sh_type != SHT_NOBITS
                &&& start == sh.offset
                &&& end == sh.offset + sh.size
                &&& start <= end
                &&& end <= blob_len
            }
            None => true,
        },
{
    if sh.sh_type == SHT_NOBITS {
        return None;
    }
    let end = sh.offset.checked_add(sh.size)?;
    if end > blob_len {
        return None;
    }
    Some((sh.offset, end))
}

pub fn symtab_count(symtab_len: usize) -> (res: usize)
    ensures res * 24 <= symtab_len,
{
    symtab_len / 24
}

pub fn parse_sym(symtab_bytes: &[u8], idx: usize) -> (res: (Sym, usize))
    requires
        (idx + 1) * 24 <= symtab_bytes.len(),
{
    let o = idx * 24;
    let sym = Sym {
        name_off: g32(symtab_bytes, o),
        info: symtab_bytes[o + 4],
        shndx: g16(symtab_bytes, o + 6),
        value: g64(symtab_bytes, o + 8),
    };
    let sz = g64(symtab_bytes, o + 16) as usize;
    (sym, sz)
}

pub fn cstr_byte_span(tab: &[u8], off: usize) -> (res: (usize, usize))
    ensures
        off < tab.len() ==> res.0 == off,
        off >= tab.len() ==> (res.0 == 0 && res.1 == 0),
        res.0 <= res.1,
        res.1 <= tab.len(),
{
    if off >= tab.len() {
        return (0, 0);
    }
    let mut i = off;
    while i < tab.len()
        invariant
            off <= i <= tab.len(),
        decreases tab.len() - i,
    {
        if tab[i] == 0 {
            return (off, i);
        }
        i = i + 1;
    }
    (off, tab.len())
}

pub fn parse_rela_entry(r: &[u8]) -> (res: RelaEntry)
    requires r.len() >= 24,
{
    let r_off = g64(r, 0) as usize;
    let r_info = g64(r, 8);
    let r_add = g_i64(r, 16);
    let sym_i = (r_info >> 32u64) as usize;
    let r_type = (r_info & 0xffff_ffffu64) as u32;
    RelaEntry { r_off, r_add, sym_i, r_type }
}

pub fn compute_mod_order(total_bytes: usize) -> (res: Option<(usize, usize)>)
    ensures
        match res {
            Some((order, blk_bytes)) => {
                &&& order < MAX_MOD_ORDER
                &&& blk_bytes == (4096usize << order)
                &&& blk_bytes >= total_bytes
            }
            None => true,
        },
{
    let mut order: usize = 0;
    let mut blk: usize = 4096;
    proof {
        assert((4096usize << 0usize) == 4096usize) by (bit_vector);
    }
    while blk < total_bytes
        invariant
            order < MAX_MOD_ORDER,
            blk == (4096usize << order),
        decreases MAX_MOD_ORDER - order,
    {
        if order + 1 >= MAX_MOD_ORDER {
            return None;
        }
        let _prev = blk;
        order = order + 1;
        blk = 4096usize << order;
        proof {
            assert((4096usize << order) == 2usize * _prev) by (bit_vector)
                requires
                    0 < order,
                    order < 20usize,
                    _prev == (4096usize << sub(order, 1usize));
        }
    }
    Some((order, blk))
}

pub fn resolve_section_sym_va(sec_va: &[u64], shnum: usize, sym_shndx: u16, sym_value: u64) -> (res: Option<u64>)
    requires shnum == sec_va.len(),
{
    let s = sym_shndx as usize;
    if s >= shnum || sec_va[s] == 0 {
        None
    } else {
        Some(sec_va[s].wrapping_add(sym_value))
    }
}

pub open spec fn spec_reloc_width(r_type: u32) -> Option<usize> {
    match r_type {
        R_AARCH64_NONE | R_AARCH64_NULL => Some(0),
        R_AARCH64_ABS16 | R_AARCH64_PREL16 => Some(2),
        R_AARCH64_ABS64 | R_AARCH64_PREL64 => Some(8),
        R_AARCH64_ABS32
        | R_AARCH64_PREL32
        | R_AARCH64_MOVW_UABS_G0
        | R_AARCH64_MOVW_UABS_G0_NC
        | R_AARCH64_MOVW_UABS_G1
        | R_AARCH64_MOVW_UABS_G1_NC
        | R_AARCH64_MOVW_UABS_G2
        | R_AARCH64_MOVW_UABS_G2_NC
        | R_AARCH64_MOVW_UABS_G3
        | R_AARCH64_MOVW_SABS_G0
        | R_AARCH64_MOVW_SABS_G1
        | R_AARCH64_MOVW_SABS_G2
        | R_AARCH64_LD_PREL_LO19
        | R_AARCH64_ADR_PREL_LO21
        | R_AARCH64_ADR_PREL_PG_HI21
        | R_AARCH64_ADR_PREL_PG_HI21_NC
        | R_AARCH64_ADD_ABS_LO12_NC
        | R_AARCH64_LDST8_ABS_LO12_NC
        | R_AARCH64_TSTBR14
        | R_AARCH64_CONDBR19
        | R_AARCH64_LDST16_ABS_LO12_NC
        | R_AARCH64_LDST32_ABS_LO12_NC
        | R_AARCH64_LDST64_ABS_LO12_NC
        | R_AARCH64_MOVW_PREL_G0
        | R_AARCH64_MOVW_PREL_G0_NC
        | R_AARCH64_MOVW_PREL_G1
        | R_AARCH64_MOVW_PREL_G1_NC
        | R_AARCH64_MOVW_PREL_G2
        | R_AARCH64_MOVW_PREL_G2_NC
        | R_AARCH64_MOVW_PREL_G3
        | R_AARCH64_LDST128_ABS_LO12_NC
        | R_AARCH64_JUMP26
        | R_AARCH64_CALL26 => Some(4),
        _ => None,
    }
}

pub fn reloc_width(r_type: u32) -> (res: Option<usize>)
    ensures res == spec_reloc_width(r_type),
{
    match r_type {
        R_AARCH64_NONE | R_AARCH64_NULL => Some(0),
        R_AARCH64_ABS16 | R_AARCH64_PREL16 => Some(2),
        R_AARCH64_ABS64 | R_AARCH64_PREL64 => Some(8),
        R_AARCH64_ABS32
        | R_AARCH64_PREL32
        | R_AARCH64_MOVW_UABS_G0
        | R_AARCH64_MOVW_UABS_G0_NC
        | R_AARCH64_MOVW_UABS_G1
        | R_AARCH64_MOVW_UABS_G1_NC
        | R_AARCH64_MOVW_UABS_G2
        | R_AARCH64_MOVW_UABS_G2_NC
        | R_AARCH64_MOVW_UABS_G3
        | R_AARCH64_MOVW_SABS_G0
        | R_AARCH64_MOVW_SABS_G1
        | R_AARCH64_MOVW_SABS_G2
        | R_AARCH64_LD_PREL_LO19
        | R_AARCH64_ADR_PREL_LO21
        | R_AARCH64_ADR_PREL_PG_HI21
        | R_AARCH64_ADR_PREL_PG_HI21_NC
        | R_AARCH64_ADD_ABS_LO12_NC
        | R_AARCH64_LDST8_ABS_LO12_NC
        | R_AARCH64_TSTBR14
        | R_AARCH64_CONDBR19
        | R_AARCH64_LDST16_ABS_LO12_NC
        | R_AARCH64_LDST32_ABS_LO12_NC
        | R_AARCH64_LDST64_ABS_LO12_NC
        | R_AARCH64_MOVW_PREL_G0
        | R_AARCH64_MOVW_PREL_G0_NC
        | R_AARCH64_MOVW_PREL_G1
        | R_AARCH64_MOVW_PREL_G1_NC
        | R_AARCH64_MOVW_PREL_G2
        | R_AARCH64_MOVW_PREL_G2_NC
        | R_AARCH64_MOVW_PREL_G3
        | R_AARCH64_LDST128_ABS_LO12_NC
        | R_AARCH64_JUMP26
        | R_AARCH64_CALL26 => Some(4),
        _ => None,
    }
}

pub fn reloc_in_bounds(r_off: usize, tgt_size: usize, r_type: u32) -> (ok: bool)
    ensures
        ok ==> {
            &&& r_off < tgt_size
            &&& match spec_reloc_width(r_type) {
                Some(w) => r_off + w <= tgt_size,
                None => false,
            }
        },
{
    if r_off >= tgt_size {
        return false;
    }
    match reloc_width(r_type) {
        Some(w) => w <= tgt_size - r_off,
        None => false,
    }
}

pub fn add_signed_u64(s: u64, r_add: i64) -> (res: u64)
    ensures res as int == (s as int + r_add as int) % 0x1_0000_0000_0000_0000int,
{
    if r_add >= 0 {
        s.wrapping_add(r_add as u64)
    } else if r_add == i64::MIN {
        s.wrapping_sub(0x8000_0000_0000_0000u64)
    } else {
        s.wrapping_sub((-r_add) as u64)
    }
}

pub fn encode_abs64(sa: u64) -> (res: u64)
    ensures res == sa,
{
    sa
}

pub fn encode_abs32(sa: u64) -> (res: u32)
    ensures res == (sa as u32),
{
    sa as u32
}

pub fn encode_prel64(sa: u64, p: u64) -> (res: u64)
    ensures res == sa.wrapping_sub(p),
{
    sa.wrapping_sub(p)
}

pub fn encode_prel32(sa: u64, p: u64) -> (res: Option<i32>)
    ensures
        match res {
            Some(v) => {
                &&& (v as i64) == (sa.wrapping_sub(p) as i64)
                &&& i32::MIN as i64 <= (v as i64)
                &&& (v as i64) <= i32::MAX as i64
            }
            None => (sa.wrapping_sub(p) as i64) < i32::MIN as i64 || (sa.wrapping_sub(p) as i64) > i32::MAX as i64,
        },
{
    let delta = sa.wrapping_sub(p) as i64;
    if delta < i32::MIN as i64 || delta > i32::MAX as i64 {
        None
    } else {
        Some(delta as i32)
    }
}

pub fn encode_adrp_pg_hi21(ins: u32, sa: u64, p: u64) -> (res: Option<u32>)
    ensures
        match res {
            Some(out) => {
                let pg_sa: u64 = sa & !0xfffu64;
                let pg_p: u64 = p & !0xfffu64;
                let imm: i64 = (pg_sa.wrapping_sub(pg_p) as i64) >> 12i64;
                let uimm: u32 = imm as u32;
                let mask: u32 = !((3u32 << 29u32) | (0x7_ffffu32 << 5u32));
                &&& -1_048_576 <= imm && imm < 1_048_576
                &&& (out & mask) == (ins & mask)
                &&& ((out >> 29u32) & 3u32) == (uimm & 3u32)
                &&& ((out >> 5u32) & 0x7_ffffu32) == ((uimm >> 2u32) & 0x7_ffffu32)
                &&& ((((out >> 5u32) & 0x7_ffffu32) << 2u32) | ((out >> 29u32) & 3u32)) == (uimm & 0x1f_ffffu32)
            }
            None => true,
        },
{
    let pg_sa = sa & !0xfffu64;
    let pg_p = p & !0xfffu64;
    let imm = (pg_sa.wrapping_sub(pg_p) as i64) >> 12i64;
    if imm < -1_048_576 || imm >= 1_048_576 {
        return None;
    }
    let uimm = imm as u32;
    let mask = !((3u32 << 29u32) | (0x7_ffffu32 << 5u32));
    let out = (ins & mask) | ((uimm & 3u32) << 29u32) | (((uimm >> 2u32) & 0x7_ffffu32) << 5u32);
    proof {
        assert((out & mask) == (ins & mask)) by (bit_vector)
            requires
                mask == !((3u32 << 29u32) | (0x7_ffffu32 << 5u32)),
                out == ((ins & mask) | ((uimm & 3u32) << 29u32) | (((uimm >> 2u32) & 0x7_ffffu32) << 5u32));
        assert(((out >> 29u32) & 3u32) == (uimm & 3u32)) by (bit_vector)
            requires
                mask == !((3u32 << 29u32) | (0x7_ffffu32 << 5u32)),
                out == ((ins & mask) | ((uimm & 3u32) << 29u32) | (((uimm >> 2u32) & 0x7_ffffu32) << 5u32));
        assert(((out >> 5u32) & 0x7_ffffu32) == ((uimm >> 2u32) & 0x7_ffffu32)) by (bit_vector)
            requires
                mask == !((3u32 << 29u32) | (0x7_ffffu32 << 5u32)),
                out == ((ins & mask) | ((uimm & 3u32) << 29u32) | (((uimm >> 2u32) & 0x7_ffffu32) << 5u32));
        assert(((((out >> 5u32) & 0x7_ffffu32) << 2u32) | ((out >> 29u32) & 3u32)) == (uimm & 0x1f_ffffu32)) by (bit_vector)
            requires
                ((out >> 29u32) & 3u32) == (uimm & 3u32),
                ((out >> 5u32) & 0x7_ffffu32) == ((uimm >> 2u32) & 0x7_ffffu32);
    }
    Some(out)
}

pub fn lo12_shift(r_type: u32) -> (res: Option<u32>)
    ensures
        match res {
            Some(s) => s <= 4,
            None => true,
        },
{
    match r_type {
        R_AARCH64_ADD_ABS_LO12_NC | R_AARCH64_LDST8_ABS_LO12_NC => Some(0),
        R_AARCH64_LDST16_ABS_LO12_NC => Some(1),
        R_AARCH64_LDST32_ABS_LO12_NC => Some(2),
        R_AARCH64_LDST64_ABS_LO12_NC => Some(3),
        R_AARCH64_LDST128_ABS_LO12_NC => Some(4),
        _ => None,
    }
}

pub fn encode_lo12_nc(ins: u32, sa: u64, shift: u32) -> (res: u32)
    requires shift <= 4,
    ensures
        ({
            let imm12: u32 = ((sa as u32) & 0xfffu32) >> shift;
            let mask: u32 = !(0xfffu32 << 10u32);
            &&& imm12 <= 0xfffu32
            &&& (res & mask) == (ins & mask)
            &&& ((res >> 10u32) & 0xfffu32) == imm12
        }),
{
    let imm12 = ((sa as u32) & 0xfffu32) >> shift;
    let mask = !(0xfffu32 << 10u32);
    let out = (ins & mask) | (imm12 << 10u32);
    proof {
        assert(imm12 <= 0xfffu32 && (out & mask) == (ins & mask) && ((out >> 10u32) & 0xfffu32) == imm12) by (bit_vector)
            requires
                shift <= 4u32,
                imm12 == (((sa as u32) & 0xfffu32) >> shift),
                mask == !(0xfffu32 << 10u32),
                out == ((ins & mask) | (imm12 << 10u32));
    }
    out
}

pub fn encode_branch26(ins: u32, sa: u64, p: u64) -> (res: Option<u32>)
    ensures
        match res {
            Some(out) => {
                let delta: i64 = sa.wrapping_sub(p) as i64;
                let imm26: u32 = ((delta >> 2i64) as u32) & 0x03ff_ffffu32;
                &&& -134_217_728 <= delta && delta < 134_217_728
                &&& -33_554_432 <= (delta >> 2i64) && (delta >> 2i64) < 33_554_432
                &&& (out & !0x03ff_ffffu32) == (ins & !0x03ff_ffffu32)
                &&& (out & 0x03ff_ffffu32) == imm26
            }
            None => true,
        },
{
    let delta = sa.wrapping_sub(p) as i64;
    if delta < -134_217_728 || delta >= 134_217_728 {
        return None;
    }
    let shr = delta >> 2i64;
    let imm26 = (shr as u32) & 0x03ff_ffffu32;
    let out = (ins & !0x03ff_ffffu32) | imm26;
    proof {
        assert(-33_554_432i64 <= shr && shr < 33_554_432i64) by (bit_vector)
            requires
                -134_217_728i64 <= delta && delta < 134_217_728i64,
                shr == (delta >> 2i64);
        assert((out & !0x03ff_ffffu32) == (ins & !0x03ff_ffffu32) && (out & 0x03ff_ffffu32) == imm26) by (bit_vector)
            requires
                imm26 == ((shr as u32) & 0x03ff_ffffu32),
                out == ((ins & !0x03ff_ffffu32) | imm26);
    }
    Some(out)
}

pub fn can_alloc_plt_slot(cursor: u64, end: u64) -> (res: Option<u64>)
    ensures
        match res {
            Some(next) => cursor <= end && end - cursor >= 16 && next == cursor + 16 && next <= end,
            None => cursor > end || end - cursor < 16,
        },
{
    if cursor > end || end - cursor < 16 {
        None
    } else {
        Some(cursor + 16)
    }
}

pub fn plt_veneer_words(target: u64) -> (res: (u32, u32, u64))
    ensures res == (PLT_LDR_X16, PLT_BR_X16, target),
{
    (PLT_LDR_X16, PLT_BR_X16, target)
}

fn bytes_eq_at(hay: &[u8], off: usize, pat: &[u8]) -> (ok: bool)
    requires
        off + pat.len() <= hay.len(),
    ensures
        ok <==> (forall|j: int| 0 <= j < pat.len() ==> hay[off + j] == pat[j]),
{
    let mut i: usize = 0;
    while i < pat.len()
        invariant
            i <= pat.len(),
            off + pat.len() <= hay.len(),
            forall|j: int| 0 <= j < i ==> hay[off + j] == pat[j],
        decreases pat.len() - i,
    {
        if hay[off + i] != pat[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

fn vermagic_matches_rel(tag: &[u8], rel: &[u8]) -> (ok: bool)
    ensures
        ok ==> (rel.len() > 0 && tag.len() == 9 + rel.len() + 31),
{
    let pfx = b"vermagic=";
    let sfx = b" SMP preempt mod_unload aarch64";
    if rel.len() == 0 {
        return false;
    }
    let Some(mid) = pfx.len().checked_add(rel.len()) else { return false };
    let Some(tot) = mid.checked_add(sfx.len()) else { return false };
    if tag.len() != tot {
        return false;
    }
    bytes_eq_at(tag, 0, pfx) && bytes_eq_at(tag, pfx.len(), rel) && bytes_eq_at(tag, mid, sfx)
}

pub fn vermagic_matches(tag: &[u8], base_rel: &[u8], rust_rel: &[u8]) -> (ok: bool)
{
    vermagic_matches_rel(tag, base_rel) || vermagic_matches_rel(tag, rust_rel)
}

#[verifier::truncate]
pub fn encode_abs16(sa: u64) -> (res: Option<u16>)
{
    if sa > 0xffffu64 {
        None
    } else {
        Some(sa as u16)
    }
}

#[verifier::truncate]
pub fn encode_prel16(sa: u64, p: u64) -> (res: Option<u16>)
{
    let delta = sa.wrapping_sub(p) as i64;
    if delta < -32768 || delta > 65535 {
        None
    } else {
        Some((delta as i32) as u16)
    }
}

#[verifier::truncate]
pub fn encode_movw_imm16(ins: u32, raw_imm16: u32) -> (out: u32)
    ensures (out & !(0xffffu32 << 5u32)) == (ins & !(0xffffu32 << 5u32)),
{
    let imm16 = raw_imm16 & 0xffffu32;
    let mask = !(0xffffu32 << 5u32);
    let out = (ins & mask) | (imm16 << 5u32);
    proof {
        assert((out & mask) == (ins & mask)) by (bit_vector)
            requires
                mask == !(0xffffu32 << 5u32),
                imm16 == (raw_imm16 & 0xffffu32),
                out == ((ins & mask) | (imm16 << 5u32));
    }
    out
}

#[verifier::truncate]
pub fn encode_movw_uabs(ins: u32, sa: u64, shift: u32, check: bool) -> (res: Option<u32>)
    requires shift == 0u32 || shift == 16u32 || shift == 32u32 || shift == 48u32,
{
    let imm = sa >> (shift as u64);
    if check && imm > 0xffffu64 {
        return None;
    }
    let imm16 = (imm as u32) & 0xffffu32;
    Some(encode_movw_imm16(ins, imm16))
}

#[verifier::truncate]
pub fn encode_movw_sabs(ins: u32, sa: u64, shift: u32) -> (res: Option<u32>)
    requires shift == 0u32 || shift == 16u32 || shift == 32u32,
{
    let sval = sa as i64;
    let shifted = sval >> (shift as i64);
    let mut imm = shifted as u64;
    let op_mask = !(3u32 << 29u32);
    let mut out_ins = ins & op_mask;
    if sval >= 0 {
        out_ins = out_ins | (2u32 << 29u32);
    } else {
        imm = !imm;
    }
    if imm > 0xffffu64 {
        return None;
    }
    let imm16 = (imm as u32) & 0xffffu32;
    Some(encode_movw_imm16(out_ins, imm16))
}

#[verifier::truncate]
pub fn encode_movw_prel(
    ins: u32,
    sa: u64,
    p: u64,
    shift: u32,
    signed_movnz: bool,
    check: bool,
) -> (res: Option<u32>)
    requires shift == 0u32 || shift == 16u32 || shift == 32u32 || shift == 48u32,
{
    let sval = sa.wrapping_sub(p) as i64;
    let shifted = sval >> (shift as i64);
    let mut imm = shifted as u64;
    let mut out_ins = ins;
    if signed_movnz {
        let op_mask = !(3u32 << 29u32);
        out_ins = out_ins & op_mask;
        if sval >= 0 {
            out_ins = out_ins | (2u32 << 29u32);
        } else {
            imm = !imm;
        }
    }
    if check && imm > 0xffffu64 {
        return None;
    }
    let imm16 = (imm as u32) & 0xffffu32;
    Some(encode_movw_imm16(out_ins, imm16))
}

#[verifier::truncate]
pub fn encode_adrp_pg_hi21_nc(ins: u32, sa: u64, p: u64) -> (out: u32)
{
    let pg_sa = sa & !0xfffu64;
    let pg_p = p & !0xfffu64;
    let imm = (pg_sa.wrapping_sub(pg_p) as i64) >> 12i64;
    let uimm = imm as u32;
    let mask = !((3u32 << 29u32) | (0x7_ffffu32 << 5u32));
    (ins & mask) | ((uimm & 3u32) << 29u32) | (((uimm >> 2u32) & 0x7_ffffu32) << 5u32)
}

#[verifier::truncate]
pub fn encode_adr_prel_lo21(ins: u32, sa: u64, p: u64) -> (res: Option<u32>)
{
    let delta = sa.wrapping_sub(p) as i64;
    if delta < -1_048_576 || delta >= 1_048_576 {
        return None;
    }
    let uimm = delta as u32;
    let mask = !((3u32 << 29u32) | (0x7_ffffu32 << 5u32));
    let out = (ins & mask) | ((uimm & 3u32) << 29u32) | (((uimm >> 2u32) & 0x7_ffffu32) << 5u32);
    Some(out)
}

#[verifier::truncate]
pub fn encode_tstbr14(ins: u32, sa: u64, p: u64) -> (res: Option<u32>)
{
    let delta = sa.wrapping_sub(p) as i64;
    if (delta & 3i64) != 0 || delta < -32_768 || delta >= 32_768 {
        return None;
    }
    let imm14 = ((delta >> 2i64) as u32) & 0x3fffu32;
    let mask = !(0x3fffu32 << 5u32);
    Some((ins & mask) | (imm14 << 5u32))
}

#[verifier::truncate]
pub fn encode_condbr19(ins: u32, sa: u64, p: u64) -> (res: Option<u32>)
{
    let delta = sa.wrapping_sub(p) as i64;
    if (delta & 3i64) != 0 || delta < -1_048_576 || delta >= 1_048_576 {
        return None;
    }
    let imm19 = ((delta >> 2i64) as u32) & 0x7_ffffu32;
    let mask = !(0x7_ffffu32 << 5u32);
    Some((ins & mask) | (imm19 << 5u32))
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ModSecKind {
    Text,
    Rodata,
    Data,
}

pub fn classify_mod_section(flags: u64) -> (kind: ModSecKind)
{
    if (flags & SHF_EXECINSTR) != 0 {
        ModSecKind::Text
    } else if (flags & SHF_WRITE) == 0 {
        ModSecKind::Rodata
    } else {
        ModSecKind::Data
    }
}

pub fn rotl32_v(v: u32, c: u32) -> (out: u32)
    requires c < 32,
{
    if c == 0 {
        v
    } else {
        (v << c) | (v >> (32u32 - c))
    }
}

pub fn chacha_permute_v(x: &mut [u32; 16], nrounds: i32)
{
    let mut i: i32 = 0;
    let mut r = nrounds;
    if r < 0 { r = 0; }
    if r > 64 { r = 64; }
    while i < r
        invariant 0 <= i && i <= r + 1 && r <= 64,
        decreases r + 1 - i,
    {
        // col 0..3 then diag 0..3
        x[0] = x[0].wrapping_add(x[4]); x[12] = rotl32_v(x[12] ^ x[0], 16);
        x[8] = x[8].wrapping_add(x[12]); x[4] = rotl32_v(x[4] ^ x[8], 12);
        x[0] = x[0].wrapping_add(x[4]); x[12] = rotl32_v(x[12] ^ x[0], 8);
        x[8] = x[8].wrapping_add(x[12]); x[4] = rotl32_v(x[4] ^ x[8], 7);

        x[1] = x[1].wrapping_add(x[5]); x[13] = rotl32_v(x[13] ^ x[1], 16);
        x[9] = x[9].wrapping_add(x[13]); x[5] = rotl32_v(x[5] ^ x[9], 12);
        x[1] = x[1].wrapping_add(x[5]); x[13] = rotl32_v(x[13] ^ x[1], 8);
        x[9] = x[9].wrapping_add(x[13]); x[5] = rotl32_v(x[5] ^ x[9], 7);

        x[2] = x[2].wrapping_add(x[6]); x[14] = rotl32_v(x[14] ^ x[2], 16);
        x[10] = x[10].wrapping_add(x[14]); x[6] = rotl32_v(x[6] ^ x[10], 12);
        x[2] = x[2].wrapping_add(x[6]); x[14] = rotl32_v(x[14] ^ x[2], 8);
        x[10] = x[10].wrapping_add(x[14]); x[6] = rotl32_v(x[6] ^ x[10], 7);

        x[3] = x[3].wrapping_add(x[7]); x[15] = rotl32_v(x[15] ^ x[3], 16);
        x[11] = x[11].wrapping_add(x[15]); x[7] = rotl32_v(x[7] ^ x[11], 12);
        x[3] = x[3].wrapping_add(x[7]); x[15] = rotl32_v(x[15] ^ x[3], 8);
        x[11] = x[11].wrapping_add(x[15]); x[7] = rotl32_v(x[7] ^ x[11], 7);

        x[0] = x[0].wrapping_add(x[5]); x[15] = rotl32_v(x[15] ^ x[0], 16);
        x[10] = x[10].wrapping_add(x[15]); x[5] = rotl32_v(x[5] ^ x[10], 12);
        x[0] = x[0].wrapping_add(x[5]); x[15] = rotl32_v(x[15] ^ x[0], 8);
        x[10] = x[10].wrapping_add(x[15]); x[5] = rotl32_v(x[5] ^ x[10], 7);

        x[1] = x[1].wrapping_add(x[6]); x[12] = rotl32_v(x[12] ^ x[1], 16);
        x[11] = x[11].wrapping_add(x[12]); x[6] = rotl32_v(x[6] ^ x[11], 12);
        x[1] = x[1].wrapping_add(x[6]); x[12] = rotl32_v(x[12] ^ x[1], 8);
        x[11] = x[11].wrapping_add(x[12]); x[6] = rotl32_v(x[6] ^ x[11], 7);

        x[2] = x[2].wrapping_add(x[7]); x[13] = rotl32_v(x[13] ^ x[2], 16);
        x[8] = x[8].wrapping_add(x[13]); x[7] = rotl32_v(x[7] ^ x[8], 12);
        x[2] = x[2].wrapping_add(x[7]); x[13] = rotl32_v(x[13] ^ x[2], 8);
        x[8] = x[8].wrapping_add(x[13]); x[7] = rotl32_v(x[7] ^ x[8], 7);

        x[3] = x[3].wrapping_add(x[4]); x[14] = rotl32_v(x[14] ^ x[3], 16);
        x[9] = x[9].wrapping_add(x[14]); x[4] = rotl32_v(x[4] ^ x[9], 12);
        x[3] = x[3].wrapping_add(x[4]); x[14] = rotl32_v(x[14] ^ x[3], 8);
        x[9] = x[9].wrapping_add(x[14]); x[4] = rotl32_v(x[4] ^ x[9], 7);

        i = i + 2;
    }
}

pub fn mod_bytes_eq(a: &[u8], b: &[u8]) -> (ok: bool)
    ensures ok <==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let ok = bytes_eq_at(a, 0, b);
    proof {
        if ok {
            assert(a@ =~= b@);
        }
    }
    ok
}

pub fn is_d3_builtin_mod_name(b: &[u8]) -> (ok: bool)
{
    mod_bytes_eq(b, b"veth")
        || mod_bytes_eq(b, b"llc")
        || mod_bytes_eq(b, b"stp")
        || mod_bytes_eq(b, b"bridge")
        || mod_bytes_eq(b, b"garp")
        || mod_bytes_eq(b, b"mrp")
        || mod_bytes_eq(b, b"8021q")
        || mod_bytes_eq(b, b"macvlan")
        || mod_bytes_eq(b, b"tunnel4")
        || mod_bytes_eq(b, b"ip_tunnel")
        || mod_bytes_eq(b, b"sit")
        || mod_bytes_eq(b, b"psnap")
        || mod_bytes_eq(b, b"af_alg")
        || mod_bytes_eq(b, b"algif_rng")
        || mod_bytes_eq(b, b"sch_ingress")
        || mod_bytes_eq(b, b"cls_basic")
        || mod_bytes_eq(b, b"cls_flower")
        || mod_bytes_eq(b, b"act_gact")
        || mod_bytes_eq(b, b"act_mirred")
        || mod_bytes_eq(b, b"cuse")
        || mod_bytes_eq(b, b"nbd")
        || mod_bytes_eq(b, b"ramoops")
}

/// Parse one module parameter token from `uargs` starting at `pos`:
/// returns `Some(((k_start, k_end), val_span_opt, next_pos))`.
pub fn parse_uargs_next(b: &[u8], pos: usize) -> (res: Option<((usize, usize), Option<(usize, usize)>, usize)>)
    ensures
        match res {
            Some((k, vo, np)) => {
                &&& k.0 < k.1 && k.1 <= b@.len()
                &&& match vo { Some(v) => v.0 <= v.1 && v.1 <= b@.len(), None => true }
                &&& np > pos && np <= b@.len()
            }
            None => true,
        },
{
    let n = b.len();
    if pos >= n {
        return None;
    }
    let mut i = pos;
    while i < n && (b[i] == b' ' || b[i] == b'\t' || b[i] == b'\n' || b[i] == 0)
        invariant pos <= i && i <= n, n == b@.len(),
        decreases n - i,
    {
        i = i + 1;
    }
    if i >= n {
        return None;
    }
    let ks = i;
    while i < n && b[i] != b'=' && b[i] != b' ' && b[i] != b'\t' && b[i] != b'\n' && b[i] != 0
        invariant ks <= i && i <= n, n == b@.len(),
        decreases n - i,
    {
        i = i + 1;
    }
    let ke = i;
    if ks == ke {
        return None;
    }
    if i >= n || b[i] != b'=' {
        return Some(((ks, ke), None, i));
    }
    i = i + 1;
    if i < n && b[i] == b'"' {
        i = i + 1;
        let vs = i;
        while i < n && b[i] != b'"' && b[i] != 0
            invariant vs <= i && i <= n, n == b@.len(),
            decreases n - i,
        {
            i = i + 1;
        }
        let ve = i;
        let np = if i < n && b[i] == b'"' { i + 1 } else { i };
        return Some(((ks, ke), Some((vs, ve)), np));
    }
    let vs = i;
    while i < n && b[i] != b' ' && b[i] != b'\t' && b[i] != b'\n' && b[i] != 0
        invariant vs <= i && i <= n, n == b@.len(),
        decreases n - i,
    {
        i = i + 1;
    }
    Some(((ks, ke), Some((vs, i)), i))
}

pub fn parse_param_bool(b: &[u8]) -> (res: Option<bool>)
{
    if b.len() == 0 {
        return None;
    }
    if mod_bytes_eq(b, b"1") || mod_bytes_eq(b, b"y") || mod_bytes_eq(b, b"Y")
        || mod_bytes_eq(b, b"yes") || mod_bytes_eq(b, b"YES")
        || mod_bytes_eq(b, b"true") || mod_bytes_eq(b, b"TRUE")
        || mod_bytes_eq(b, b"on") || mod_bytes_eq(b, b"ON")
    {
        Some(true)
    } else if mod_bytes_eq(b, b"0") || mod_bytes_eq(b, b"n") || mod_bytes_eq(b, b"N")
        || mod_bytes_eq(b, b"no") || mod_bytes_eq(b, b"NO")
        || mod_bytes_eq(b, b"false") || mod_bytes_eq(b, b"FALSE")
        || mod_bytes_eq(b, b"off") || mod_bytes_eq(b, b"OFF")
    {
        Some(false)
    } else {
        None
    }
}

pub fn parse_param_u64_from(b: &[u8], start: usize) -> (res: Option<u64>)
    requires start <= b@.len(),
{
    let n = b.len();
    if start >= n {
        return None;
    }
    let rem = n - start;
    let mut i: usize = start;
    let mut base: u64 = 10;
    if rem >= 2 && b[start] == b'0' && (b[start + 1] == b'x' || b[start + 1] == b'X') {
        base = 16;
        i = start + 2;
    } else if rem >= 2 && b[start] == b'0' {
        base = 8;
        i = start + 1;
    }
    if i >= n {
        return None;
    }
    let mut acc: u64 = 0;
    while i < n
        invariant i <= n, n == b@.len(), base == 8u64 || base == 10u64 || base == 16u64,
        decreases n - i,
    {
        let c = b[i];
        let d: u64 = if c >= b'0' && c <= b'9' {
            (c - b'0') as u64
        } else if base == 16 && c >= b'a' && c <= b'f' {
            (c - b'a' + 10) as u64
        } else if base == 16 && c >= b'A' && c <= b'F' {
            (c - b'A' + 10) as u64
        } else {
            return None;
        };
        if d >= base {
            return None;
        }
        let Some(next) = acc.checked_mul(base) else { return None };
        let Some(sum) = next.checked_add(d) else { return None };
        acc = sum;
        i = i + 1;
    }
    Some(acc)
}

pub fn parse_param_u64(b: &[u8]) -> (res: Option<u64>)
{
    parse_param_u64_from(b, 0)
}

pub fn parse_param_i64(b: &[u8]) -> (res: Option<i64>)
{
    if b.len() == 0 {
        return None;
    }
    let (neg, start): (bool, usize) = if b[0] == b'-' {
        (true, 1)
    } else if b[0] == b'+' {
        (false, 1)
    } else {
        (false, 0)
    };
    let u = parse_param_u64_from(b, start)?;
    if neg {
        if u > 0x8000_0000_0000_0000u64 {
            return None;
        }
        if u == 0x8000_0000_0000_0000u64 {
            Some(i64::MIN)
        } else {
            Some(-(u as i64))
        }
    } else {
        if u > i64::MAX as u64 {
            return None;
        }
        Some(u as i64)
    }
}

pub fn modinfo_find_tag_value(mi: &[u8], prefix: &[u8]) -> (res: Option<(usize, usize)>)
    ensures
        match res {
            Some((vs, ve)) => vs <= ve && ve <= mi@.len(),
            None => true,
        },
{
    let n = mi.len();
    let plen = prefix.len();
    let mut pos: usize = 0;
    while pos < n
        invariant pos <= n, n == mi@.len(),
        decreases n - pos,
    {
        let (ts, te) = cstr_byte_span(mi, pos);
        if ts <= te && te <= n && plen <= te - ts && plen == prefix.len() {
            let end = ts + plen;
            if bytes_eq_at(mi, ts, prefix) {
                return Some((end, te));
            }
        }
        if te < pos || te >= n {
            break;
        }
        pos = te + 1;
    }
    None
}

const SHA256_K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

fn rotr32_v(v: u32, c: u32) -> (out: u32)
    requires 0 < c && c < 32,
{
    (v >> c) | (v << (32u32 - c))
}

fn sha256_compress_block(st: &mut [u32; 8], blk: &[u8; 64])
{
    let mut w = [0u32; 64];
    let mut i: usize = 0;
    while i < 16
        invariant i <= 16,
        decreases 16 - i,
    {
        let off = i * 4;
        w[i] = ((blk[off] as u32) << 24u32)
            | ((blk[off + 1] as u32) << 16u32)
            | ((blk[off + 2] as u32) << 8u32)
            | (blk[off + 3] as u32);
        i = i + 1;
    }
    while i < 64
        invariant 16 <= i && i <= 64,
        decreases 64 - i,
    {
        let s0 = rotr32_v(w[i - 15], 7) ^ rotr32_v(w[i - 15], 18) ^ (w[i - 15] >> 3u32);
        let s1 = rotr32_v(w[i - 2], 17) ^ rotr32_v(w[i - 2], 19) ^ (w[i - 2] >> 10u32);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        i = i + 1;
    }
    let mut a = st[0];
    let mut b = st[1];
    let mut c = st[2];
    let mut d = st[3];
    let mut e = st[4];
    let mut f = st[5];
    let mut g = st[6];
    let mut h = st[7];
    let mut j: usize = 0;
    while j < 64
        invariant j <= 64,
        decreases 64 - j,
    {
        let s1 = rotr32_v(e, 6) ^ rotr32_v(e, 11) ^ rotr32_v(e, 25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(SHA256_K[j]).wrapping_add(w[j]);
        let s0 = rotr32_v(a, 2) ^ rotr32_v(a, 13) ^ rotr32_v(a, 22);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
        j = j + 1;
    }
    st[0] = st[0].wrapping_add(a);
    st[1] = st[1].wrapping_add(b);
    st[2] = st[2].wrapping_add(c);
    st[3] = st[3].wrapping_add(d);
    st[4] = st[4].wrapping_add(e);
    st[5] = st[5].wrapping_add(f);
    st[6] = st[6].wrapping_add(g);
    st[7] = st[7].wrapping_add(h);
}

#[verifier::truncate]
pub fn sha256_digest(data: &[u8]) -> (out: [u8; 32])
{
    let mut st: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let mut blk = [0u8; 64];
    let mut bpos: usize = 0;
    let n = data.len();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, bpos < 64, n == data@.len(),
        decreases n - i,
    {
        blk[bpos] = data[i];
        bpos = bpos + 1;
        if bpos == 64 {
            sha256_compress_block(&mut st, &blk);
            bpos = 0;
        }
        i = i + 1;
    }
    blk[bpos] = 0x80;
    bpos = bpos + 1;
    if bpos > 56 {
        while bpos < 64
            invariant bpos <= 64,
            decreases 64 - bpos,
        {
            blk[bpos] = 0;
            bpos = bpos + 1;
        }
        sha256_compress_block(&mut st, &blk);
        bpos = 0;
    }
    while bpos < 56
        invariant bpos <= 56,
        decreases 56 - bpos,
    {
        blk[bpos] = 0;
        bpos = bpos + 1;
    }
    let bitlen = (n as u64).wrapping_mul(8);
    blk[56] = ((bitlen >> 56) & 0xff) as u8;
    blk[57] = ((bitlen >> 48) & 0xff) as u8;
    blk[58] = ((bitlen >> 40) & 0xff) as u8;
    blk[59] = ((bitlen >> 32) & 0xff) as u8;
    blk[60] = ((bitlen >> 24) & 0xff) as u8;
    blk[61] = ((bitlen >> 16) & 0xff) as u8;
    blk[62] = ((bitlen >> 8) & 0xff) as u8;
    blk[63] = (bitlen & 0xff) as u8;
    sha256_compress_block(&mut st, &blk);

    let mut out = [0u8; 32];
    let mut k: usize = 0;
    while k < 8
        invariant k <= 8,
        decreases 8 - k,
    {
        let v = st[k];
        let o = k * 4;
        out[o] = ((v >> 24) & 0xff) as u8;
        out[o + 1] = ((v >> 16) & 0xff) as u8;
        out[o + 2] = ((v >> 8) & 0xff) as u8;
        out[o + 3] = (v & 0xff) as u8;
        k = k + 1;
    }
    out
}

const AES_SBOX: [u8; 256] = [
    0x63,0x7c,0x77,0x7b,0xf2,0x6b,0x6f,0xc5,0x30,0x01,0x67,0x2b,0xfe,0xd7,0xab,0x76,
    0xca,0x82,0xc9,0x7d,0xfa,0x59,0x47,0xf0,0xad,0xd4,0xa2,0xaf,0x9c,0xa4,0x72,0xc0,
    0xb7,0xfd,0x93,0x26,0x36,0x3f,0xf7,0xcc,0x34,0xa5,0xe5,0xf1,0x71,0xd8,0x31,0x15,
    0x04,0xc7,0x23,0xc3,0x18,0x96,0x05,0x9a,0x07,0x12,0x80,0xe2,0xeb,0x27,0xb2,0x75,
    0x09,0x83,0x2c,0x1a,0x1b,0x6e,0x5a,0xa0,0x52,0x3b,0xd6,0xb3,0x29,0xe3,0x2f,0x84,
    0x53,0xd1,0x00,0xed,0x20,0xfc,0xb1,0x5b,0x6a,0xcb,0xbe,0x39,0x4a,0x4c,0x58,0xcf,
    0xd0,0xef,0xaa,0xfb,0x43,0x4d,0x33,0x85,0x45,0xf9,0x02,0x7f,0x50,0x3c,0x9f,0xa8,
    0x51,0xa3,0x40,0x8f,0x92,0x9d,0x38,0xf5,0xbc,0xb6,0xda,0x21,0x10,0xff,0xf3,0xd2,
    0xcd,0x0c,0x13,0xec,0x5f,0x97,0x44,0x17,0xc4,0xa7,0x7e,0x3d,0x64,0x5d,0x19,0x73,
    0x60,0x81,0x4f,0xdc,0x22,0x2a,0x90,0x88,0x46,0xee,0xb8,0x14,0xde,0x5e,0x0b,0xdb,
    0xe0,0x32,0x3a,0x0a,0x49,0x06,0x24,0x5c,0xc2,0xd3,0xac,0x62,0x91,0x95,0xe4,0x79,
    0xe7,0xc8,0x37,0x6d,0x8d,0xd5,0x4e,0xa9,0x6c,0x56,0xf4,0xea,0x65,0x7a,0xae,0x08,
    0xba,0x78,0x25,0x2e,0x1c,0xa6,0xb4,0xc6,0xe8,0xdd,0x74,0x1f,0x4b,0xbd,0x8b,0x8a,
    0x70,0x3e,0xb5,0x66,0x48,0x03,0xf6,0x0e,0x61,0x35,0x57,0xb9,0x86,0xc1,0x1d,0x9e,
    0xe1,0xf8,0x98,0x11,0x69,0xd9,0x8e,0x94,0x9b,0x1e,0x87,0xe9,0xce,0x55,0x28,0xdf,
    0x8c,0xa1,0x89,0x0d,0xbf,0xe6,0x42,0x68,0x41,0x99,0x2d,0x0f,0xb0,0x54,0xbb,0x16,
];

fn xtime_v(x: u8) -> (out: u8) {
    let hi = if (x & 0x80) != 0 { 0x1bu8 } else { 0u8 };
    (x << 1) ^ hi
}

fn gf_mul_v(mut a: u8, mut b: u8) -> (out: u8) {
    let mut res: u8 = 0;
    let mut i: usize = 0;
    while i < 8
        invariant i <= 8,
        decreases 8 - i,
    {
        if (b & 1) != 0 {
            res = res ^ a;
        }
        a = xtime_v(a);
        b = b >> 1;
        i = i + 1;
    }
    res
}

fn inv_mix_col_word(w: u32) -> (out: u32) {
    let b0 = (w & 0xff) as u8;
    let b1 = ((w >> 8) & 0xff) as u8;
    let b2 = ((w >> 16) & 0xff) as u8;
    let b3 = ((w >> 24) & 0xff) as u8;
    let r0 = gf_mul_v(0x0e, b0) ^ gf_mul_v(0x0b, b1) ^ gf_mul_v(0x0d, b2) ^ gf_mul_v(0x09, b3);
    let r1 = gf_mul_v(0x09, b0) ^ gf_mul_v(0x0e, b1) ^ gf_mul_v(0x0b, b2) ^ gf_mul_v(0x0d, b3);
    let r2 = gf_mul_v(0x0d, b0) ^ gf_mul_v(0x09, b1) ^ gf_mul_v(0x0e, b2) ^ gf_mul_v(0x0b, b3);
    let r3 = gf_mul_v(0x0b, b0) ^ gf_mul_v(0x0d, b1) ^ gf_mul_v(0x09, b2) ^ gf_mul_v(0x0e, b3);
    (r0 as u32) | ((r1 as u32) << 8) | ((r2 as u32) << 16) | ((r3 as u32) << 24)
}

fn aes_sbox(v: u8) -> (out: u8) {
    AES_SBOX[v as usize]
}

#[verifier::truncate]
pub fn aes_expand_words(key: &[u8], enc: &mut [u32; 60], dec: &mut [u32; 60]) -> (ok: bool)
{
    let n = key.len();
    let nk: usize = if n == 16 { 4 } else if n == 24 { 6 } else if n == 32 { 8 } else { return false };
    let nr: usize = nk + 6;
    let total: usize = (nr + 1) * 4;
    let mut i: usize = 0;
    while i < nk
        invariant i <= nk, nk == 4 || nk == 6 || nk == 8, n == key@.len(), n >= nk * 4,
        decreases nk - i,
    {
        let o = i * 4;
        enc[i] = (key[o] as u32)
            | ((key[o + 1] as u32) << 8)
            | ((key[o + 2] as u32) << 16)
            | ((key[o + 3] as u32) << 24);
        i = i + 1;
    }
    let mut rc: u8 = 1;
    while i < total
        invariant nk <= i && i <= total, nk == 4 || nk == 6 || nk == 8, total == (nk + 7) * 4, total <= 60,
        decreases total - i,
    {
        let mut t = enc[i - 1];
        if i % nk == 0 {
            let b0 = aes_sbox((t >> 8) as u8) as u32 ^ (rc as u32);
            let b1 = aes_sbox((t >> 16) as u8) as u32;
            let b2 = aes_sbox((t >> 24) as u8) as u32;
            let b3 = aes_sbox(t as u8) as u32;
            t = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
            rc = xtime_v(rc);
        } else if nk == 8 && i % nk == 4 {
            let b0 = aes_sbox(t as u8) as u32;
            let b1 = aes_sbox((t >> 8) as u8) as u32;
            let b2 = aes_sbox((t >> 16) as u8) as u32;
            let b3 = aes_sbox((t >> 24) as u8) as u32;
            t = b0 | (b1 << 8) | (b2 << 16) | (b3 << 24);
        }
        enc[i] = enc[i - nk] ^ t;
        i = i + 1;
    }
    let mut r: usize = 0;
    while r <= nr
        invariant r <= nr + 1, nr <= 14, total == (nr + 1) * 4, total <= 60,
        decreases (nr + 1) - r,
    {
        let src = (nr - r) * 4;
        let dst = r * 4;
        let mut c: usize = 0;
        while c < 4
            invariant c <= 4, src + 4 <= total, dst + 4 <= total, total <= 60,
            decreases 4 - c,
        {
            let w = enc[src + c];
            dec[dst + c] = if r == 0 || r == nr { w } else { inv_mix_col_word(w) };
            c = c + 1;
        }
        r = r + 1;
    }
    true
}

pub fn chacha_xor_stream(state: &mut [u32; 16], dst: &mut [u8], src: &[u8], nrounds: i32)
    requires dst.len() == src.len(),
{
    let n = src.len();
    let mut pos: usize = 0;
    while pos < n
        invariant pos <= n, n == src@.len(), n == dst@.len(),
        decreases n - pos,
    {
        let mut x = *state;
        chacha_permute_v(&mut x, nrounds);
        let mut k: usize = 0;
        while k < 16
            invariant k <= 16,
            decreases 16 - k,
        {
            x[k] = x[k].wrapping_add(state[k]);
            k = k + 1;
        }
        state[12] = state[12].wrapping_add(1);
        if state[12] == 0 {
            state[13] = state[13].wrapping_add(1);
        }
        let rem = n - pos;
        let take: usize = if rem < 64 { rem } else { 64 };
        let mut j: usize = 0;
        while j < take
            invariant j <= take, take <= 64, pos + take <= n, n == src@.len(), n == dst@.len(),
            decreases take - j,
        {
            let w = x[j / 4];
            let sh = ((j % 4) * 8) as u32;
            let kb = ((w >> sh) & 0xff) as u8;
            dst[pos + j] = src[pos + j] ^ kb;
            j = j + 1;
        }
        pos = pos + take;
    }
}

} // verus!
