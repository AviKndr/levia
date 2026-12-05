// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified ELF64 header, program-header, interpreter, and stack-layout checks (`fs/binfmt_elf.c`).
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

global size_of usize == 8;

pub const PT_LOAD: u32 = 1;
pub const PT_DYNAMIC: u32 = 2;
pub const PT_INTERP: u32 = 3;
pub const PT_NOTE: u32 = 4;
pub const PT_PHDR: u32 = 6;
pub const PT_GNU_EH_FRAME: u32 = 0x6474_e550;
pub const PT_GNU_STACK: u32 = 0x6474_e551;
pub const PT_GNU_RELRO: u32 = 0x6474_e552;
pub const PT_GNU_PROPERTY: u32 = 0x6474_e553;
pub const ET_EXEC: u16 = 2;
pub const ET_DYN: u16 = 3;
pub const EM_AARCH64: u16 = 183;
pub const ELFCLASS64: u8 = 2;
pub const ELFDATA2LSB: u8 = 1;
pub const EHDR64_SIZE: usize = 64;
pub const PHDR64_SIZE: usize = 56;
pub const MAX_PHNUM: u16 = 64;

pub const ELF_PAGE: u64 = 4096;
pub const ELF_PROT_READ: u32 = 1;
pub const ELF_PROT_WRITE: u32 = 2;
pub const ELF_PROT_EXEC: u32 = 4;
pub const ENOEXEC_: i32 = 8;

pub const _STK_LIM: usize = 8 * 1024 * 1024;
pub const ARG_MAX: usize = 32 * 4096;
pub const MAX_ARG_STRINGS: i32 = 0x7FFF_FFFF;

pub const AT_NULL: u64 = 0;
pub const AT_PHDR: u64 = 3;
pub const AT_PHENT: u64 = 4;
pub const AT_PHNUM: u64 = 5;
pub const AT_PAGESZ: u64 = 6;
pub const AT_BASE: u64 = 7;
pub const AT_FLAGS: u64 = 8;
pub const AT_ENTRY: u64 = 9;
pub const AT_UID: u64 = 11;
pub const AT_EUID: u64 = 12;
pub const AT_GID: u64 = 13;
pub const AT_EGID: u64 = 14;
pub const AT_PLATFORM: u64 = 15;
pub const AT_HWCAP: u64 = 16;
pub const AT_CLKTCK: u64 = 17;
pub const AT_SECURE: u64 = 23;
pub const AT_RANDOM: u64 = 25;
pub const AT_HWCAP2: u64 = 26;
pub const AT_EXECFN: u64 = 31;
pub const AT_SYSINFO_EHDR: u64 = 33;
pub const AT_MINSIGSTKSZ: u64 = 51;
pub const ELF_AUXV_LEN: usize = 21;

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Elf64Phdr {
    pub p_type: u32,
    pub p_flags: u32,
    pub p_offset: u64,
    pub p_vaddr: u64,
    pub p_paddr: u64,
    pub p_filesz: u64,
    pub p_memsz: u64,
    pub p_align: u64,
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub struct Elf32Phdr {
    pub p_type: u32,
    pub p_offset: u32,
    pub p_vaddr: u32,
    pub p_paddr: u32,
    pub p_filesz: u32,
    pub p_memsz: u32,
    pub p_flags: u32,
    pub p_align: u32,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Elf64Hdr {
    pub e_type: u16,
    pub e_machine: u16,
    pub e_entry: u64,
    pub e_phoff: u64,
    pub e_phentsize: u16,
    pub e_phnum: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PtLoadPlan {
    pub va: u64,
    pub start: u64,
    pub file_top: u64,
    pub mem_top: u64,
    pub file_off_down: u64,
    pub file_end: u64,
    pub bss_start: u64,
    pub prot: u32,
    pub has_file_vma: bool,
    pub has_bss_vma: bool,
}

pub open spec fn spec_le16(b: Seq<u8>, o: int) -> u16 {
    (b[o] as u16) | ((b[o + 1] as u16) << 8u16)
}

pub open spec fn spec_le32(b: Seq<u8>, o: int) -> u32 {
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

pub open spec fn spec_le64(b: Seq<u8>, o: int) -> u64 {
    (spec_le32(b, o) as u64) | ((spec_le32(b, o + 4) as u64) << 32u64)
}

pub fn le16(b: &[u8], o: usize) -> (v: u16)
    requires
        o + 2 <= b@.len(),
    ensures
        v == spec_le16(b@, o as int),
{
    let _len = b.len();
    (b[o] as u16) | ((b[o + 1] as u16) << 8u16)
}

fn le32(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4 <= b@.len(),
    ensures
        v == spec_le32(b@, o as int),
{
    let _len = b.len();
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8u32)
        | ((b[o + 2] as u32) << 16u32)
        | ((b[o + 3] as u32) << 24u32)
}

fn le64(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8 <= b@.len(),
    ensures
        v == spec_le64(b@, o as int),
{
    let _len = b.len();
    (le32(b, o) as u64) | ((le32(b, o + 4) as u64) << 32u64)
}

pub open spec fn spec_page_down(x: u64) -> u64 {
    x & !(4095u64)
}

pub open spec fn spec_page_down32(x: u32) -> u32 {
    x & !(4095u32)
}

fn page_down(x: u64) -> (r: u64)
    ensures
        r == spec_page_down(x),
        r <= x,
        (r % ELF_PAGE) == 0u64,
        x - r < ELF_PAGE,
{
    let r = x & !(ELF_PAGE - 1u64);
    proof {
        assert(r <= x && (r % 4096u64) == 0u64 && x - r < 4096u64) by (bit_vector)
            requires r == (x & !(4095u64));
    }
    r
}

fn page_down32(x: u32) -> (r: u32)
    ensures
        r == spec_page_down32(x),
        r <= x,
        (r % 4096u32) == 0u32,
        x - r < 4096u32,
{
    let r = x & !((ELF_PAGE as u32) - 1u32);
    proof {
        assert(r <= x && (r % 4096u32) == 0u32 && x - r < 4096u32) by (bit_vector)
            requires r == (x & !(4095u32));
    }
    r
}

pub fn checked_page_up(x: u64) -> (res: Option<u64>)
    ensures
        (x <= u64::MAX - (ELF_PAGE - 1u64)) <==> res.is_some(),
        res.is_some() ==> ({
            let r = res.unwrap();
            r >= x && (r % ELF_PAGE) == 0u64 && r - x < ELF_PAGE
        }),
{
    let sum = match x.checked_add(ELF_PAGE - 1u64) {
        Some(v) => v,
        None => return None,
    };
    let r = sum & !(ELF_PAGE - 1u64);
    proof {
        assert(r >= x && (r % 4096u64) == 0u64 && r - x < 4096u64) by (bit_vector)
            requires
                x <= u64::MAX - 4095u64,
                sum == (x + 4095u64) as u64,
                r == (sum & !(4095u64));
    }
    Some(r)
}

pub fn page_up_sat(x: u64) -> (r: u64)
    ensures
        (r % ELF_PAGE) == 0u64,
        x <= u64::MAX - (ELF_PAGE - 1u64) ==> (r >= x && r - x < ELF_PAGE),
{
    match checked_page_up(x) {
        Some(v) => v,
        None => page_down(x),
    }
}

pub open spec fn spec_sat_add64(a: u64, b: u64) -> u64 {
    if a <= u64::MAX - b { (a + b) as u64 } else { u64::MAX }
}

pub open spec fn spec_sat_add32(a: u32, b: u32) -> u32 {
    if a <= u32::MAX - b { (a + b) as u32 } else { u32::MAX }
}

pub open spec fn spec_min_u64(a: u64, b: u64) -> u64 {
    if a <= b { a } else { b }
}

pub open spec fn spec_max_u64(a: u64, b: u64) -> u64 {
    if a >= b { a } else { b }
}

pub open spec fn spec_min_u32(a: u32, b: u32) -> u32 {
    if a <= b { a } else { b }
}

pub open spec fn spec_max_u32(a: u32, b: u32) -> u32 {
    if a >= b { a } else { b }
}

pub open spec fn spec_has_pt_load64(s: Seq<Elf64Phdr>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        false
    } else {
        spec_has_pt_load64(s.drop_last()) || s.last().p_type == PT_LOAD
    }
}

pub open spec fn spec_min_load_vaddr64(s: Seq<Elf64Phdr>) -> u64
    decreases s.len(),
{
    if s.len() == 0 {
        u64::MAX
    } else {
        let prev = spec_min_load_vaddr64(s.drop_last());
        if s.last().p_type == PT_LOAD {
            spec_min_u64(prev, spec_page_down(s.last().p_vaddr))
        } else {
            prev
        }
    }
}

pub open spec fn spec_max_load_end64(s: Seq<Elf64Phdr>) -> u64
    decreases s.len(),
{
    if s.len() == 0 {
        0u64
    } else {
        let prev = spec_max_load_end64(s.drop_last());
        if s.last().p_type == PT_LOAD {
            spec_max_u64(prev, spec_sat_add64(s.last().p_vaddr, s.last().p_memsz))
        } else {
            prev
        }
    }
}

pub open spec fn spec_has_pt_load32(s: Seq<Elf32Phdr>) -> bool
    decreases s.len(),
{
    if s.len() == 0 {
        false
    } else {
        spec_has_pt_load32(s.drop_last()) || s.last().p_type == PT_LOAD
    }
}

pub open spec fn spec_min_load_vaddr32(s: Seq<Elf32Phdr>) -> u32
    decreases s.len(),
{
    if s.len() == 0 {
        u32::MAX
    } else {
        let prev = spec_min_load_vaddr32(s.drop_last());
        if s.last().p_type == PT_LOAD {
            spec_min_u32(prev, spec_page_down32(s.last().p_vaddr))
        } else {
            prev
        }
    }
}

pub open spec fn spec_max_load_end32(s: Seq<Elf32Phdr>) -> u32
    decreases s.len(),
{
    if s.len() == 0 {
        0u32
    } else {
        let prev = spec_max_load_end32(s.drop_last());
        if s.last().p_type == PT_LOAD {
            spec_max_u32(prev, spec_sat_add32(s.last().p_vaddr, s.last().p_memsz))
        } else {
            prev
        }
    }
}

proof fn lemma_load_bounds64(s: Seq<Elf64Phdr>)
    ensures
        spec_has_pt_load64(s) ==> spec_min_load_vaddr64(s) <= spec_max_load_end64(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_load_bounds64(s.drop_last());
        let p = s.last();
        if p.p_type == PT_LOAD {
            let va = p.p_vaddr;
            let pd = spec_page_down(va);
            assert(pd <= va) by (bit_vector)
                requires pd == (va & !(4095u64));
            assert(pd <= spec_sat_add64(va, p.p_memsz));
        }
    }
}

proof fn lemma_load_bounds32(s: Seq<Elf32Phdr>)
    ensures
        spec_has_pt_load32(s) ==> spec_min_load_vaddr32(s) <= spec_max_load_end32(s),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_load_bounds32(s.drop_last());
        let p = s.last();
        if p.p_type == PT_LOAD {
            let va = p.p_vaddr;
            let pd = spec_page_down32(va);
            assert(pd <= va) by (bit_vector)
                requires pd == (va & !(4095u32));
            assert(pd <= spec_sat_add32(va, p.p_memsz));
        }
    }
}

/// `fs/binfmt_elf.c::total_mapping_size()`: virtual span covering all `PT_LOAD`
/// segments (rounded down to page boundary at the base), or 0 if none.
pub fn total_mapping_size(phdrs: &[Elf64Phdr]) -> (sz: usize)
    ensures
        !spec_has_pt_load64(phdrs@) ==> sz == 0usize,
        spec_has_pt_load64(phdrs@) ==> (
            spec_min_load_vaddr64(phdrs@) <= spec_max_load_end64(phdrs@)
                && sz as u64 == spec_max_load_end64(phdrs@) - spec_min_load_vaddr64(phdrs@)
        ),
{
    let mut min_addr = u64::MAX;
    let mut max_addr = 0u64;
    let mut pt_load = false;
    let mut i: usize = 0;
    while i < phdrs.len()
        invariant
            0 <= i <= phdrs@.len(),
            pt_load == spec_has_pt_load64(phdrs@.take(i as int)),
            min_addr == spec_min_load_vaddr64(phdrs@.take(i as int)),
            max_addr == spec_max_load_end64(phdrs@.take(i as int)),
            pt_load ==> min_addr <= max_addr,
        decreases phdrs@.len() - i,
    {
        let p = &phdrs[i];
        if p.p_type == PT_LOAD {
            let pd = page_down(p.p_vaddr);
            let end = p.p_vaddr.saturating_add(p.p_memsz);
            min_addr = if pd < min_addr { pd } else { min_addr };
            max_addr = if end > max_addr { end } else { max_addr };
            pt_load = true;
        }
        proof {
            let next_pref = phdrs@.take((i + 1) as int);
            assert(next_pref.drop_last() =~= phdrs@.take(i as int));
            assert(next_pref.last() == phdrs@[i as int]);
            lemma_load_bounds64(next_pref);
        }
        i += 1;
    }
    proof {
        assert(phdrs@.take(phdrs@.len() as int) =~= phdrs@);
        lemma_load_bounds64(phdrs@);
    }
    if pt_load {
        max_addr.saturating_sub(min_addr) as usize
    } else {
        0
    }
}

/// 32-bit compat equivalent of `total_mapping_size()`.
pub fn total_mapping_size_compat(phdrs: &[Elf32Phdr]) -> (sz: usize)
    ensures
        !spec_has_pt_load32(phdrs@) ==> sz == 0usize,
        spec_has_pt_load32(phdrs@) ==> (
            spec_min_load_vaddr32(phdrs@) <= spec_max_load_end32(phdrs@)
                && sz as u32 == spec_max_load_end32(phdrs@) - spec_min_load_vaddr32(phdrs@)
        ),
{
    let mut min_addr = u32::MAX;
    let mut max_addr = 0u32;
    let mut pt_load = false;
    let mut i: usize = 0;
    while i < phdrs.len()
        invariant
            0 <= i <= phdrs@.len(),
            pt_load == spec_has_pt_load32(phdrs@.take(i as int)),
            min_addr == spec_min_load_vaddr32(phdrs@.take(i as int)),
            max_addr == spec_max_load_end32(phdrs@.take(i as int)),
            pt_load ==> min_addr <= max_addr,
        decreases phdrs@.len() - i,
    {
        let p = &phdrs[i];
        if p.p_type == PT_LOAD {
            let pd = page_down32(p.p_vaddr);
            let end = p.p_vaddr.saturating_add(p.p_memsz);
            min_addr = if pd < min_addr { pd } else { min_addr };
            max_addr = if end > max_addr { end } else { max_addr };
            pt_load = true;
        }
        proof {
            let next_pref = phdrs@.take((i + 1) as int);
            assert(next_pref.drop_last() =~= phdrs@.take(i as int));
            assert(next_pref.last() == phdrs@[i as int]);
            lemma_load_bounds32(next_pref);
        }
        i += 1;
    }
    proof {
        assert(phdrs@.take(phdrs@.len() as int) =~= phdrs@);
        lemma_load_bounds32(phdrs@);
    }
    if pt_load {
        max_addr.saturating_sub(min_addr) as usize
    } else {
        0
    }
}

/// Subset of `struct linux_binprm` relevant to stack limit calculation.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct BprmLimits {
    pub p: usize,
    pub rlim_stack_cur: usize,
    pub argc: i32,
    pub envc: i32,
    pub argmin: usize,
}

pub open spec fn spec_bprm_limit(rlim_stack_cur: usize) -> int {
    let base = ((_STK_LIM / 4usize) * 3usize) as int;
    let q = (rlim_stack_cur / 4usize) as int;
    let lim = if base <= q { base } else { q };
    if lim >= ARG_MAX as int { lim } else { ARG_MAX as int }
}

/// `fs/exec.c::bprm_stack_limits()`: compute minimum allowed stack pointer for
/// `argv` + `envp` strings, returning `0` on success or `-E2BIG` on overflow /
/// insufficient stack.
pub fn bprm_stack_limits(bprm: &mut BprmLimits) -> (rc: i32)
    ensures
        rc == 0i32 || rc == -E2BIG,
        (old(bprm).argc < 0i32 || old(bprm).envc < 0i32
            || old(bprm).argc >= MAX_ARG_STRINGS || old(bprm).envc >= MAX_ARG_STRINGS)
            ==> rc == -E2BIG,
        rc != 0i32 ==> *final(bprm) == *old(bprm),
        rc == 0i32 ==> ({
            let lim = spec_bprm_limit(old(bprm).rlim_stack_cur);
            let argc_eff = if old(bprm).argc >= 1i32 { old(bprm).argc as int } else { 1int };
            let ptr_bytes = (argc_eff + (old(bprm).envc as int)) * 8int;
            ARG_MAX as int <= lim && lim <= ((_STK_LIM / 4usize) * 3usize) as int
                && ptr_bytes < lim
                && (old(bprm).p as int) >= lim - ptr_bytes
                && final(bprm).argmin == old(bprm).p - ((lim - ptr_bytes) as usize)
                && final(bprm).p == old(bprm).p
                && final(bprm).rlim_stack_cur == old(bprm).rlim_stack_cur
                && final(bprm).argc == old(bprm).argc
                && final(bprm).envc == old(bprm).envc
        }),
{
    if bprm.argc < 0 || bprm.envc < 0 || bprm.argc >= MAX_ARG_STRINGS || bprm.envc >= MAX_ARG_STRINGS {
        return -E2BIG;
    }
    let three_quarters = (_STK_LIM / 4) * 3;
    let rlim_quarter = bprm.rlim_stack_cur / 4;
    let lim0 = if three_quarters <= rlim_quarter { three_quarters } else { rlim_quarter };
    let limit = if lim0 >= ARG_MAX { lim0 } else { ARG_MAX };
    let argc_eff = if bprm.argc >= 1 { bprm.argc } else { 1 } as u64;
    let envc_u = bprm.envc as u64;
    let count = match argc_eff.checked_add(envc_u) {
        Some(c) => c,
        None => return -E2BIG,
    };
    let ptr_sz = core::mem::size_of::<usize>() as u64;
    let ptr_bytes_u64 = match count.checked_mul(ptr_sz) {
        Some(pb) => pb,
        None => return -E2BIG,
    };
    if ptr_bytes_u64 >= limit as u64 {
        return -E2BIG;
    }
    let avail = limit - (ptr_bytes_u64 as usize);
    if bprm.p < avail {
        return -E2BIG;
    }
    bprm.argmin = bprm.p - avail;
    0
}

pub open spec fn spec_valid_elf64_hdr(h: Seq<u8>) -> bool {
    h.len() >= 64
        && h[0] == 0x7fu8
        && h[1] == b'E'
        && h[2] == b'L'
        && h[3] == b'F'
        && h[4] == ELFCLASS64
        && h[5] == ELFDATA2LSB
        && spec_le16(h, 18) == EM_AARCH64
        && (spec_le16(h, 16) == ET_EXEC || spec_le16(h, 16) == ET_DYN)
}

/// Validate an ELF64 AArch64 executable or shared-object (`ET_EXEC` / `ET_DYN`) header.
pub fn parse_elf64_header(h: &[u8]) -> (res: Result<Elf64Hdr, i32>)
    ensures
        res.is_ok() <==> spec_valid_elf64_hdr(h@),
        res.is_err() ==> res.unwrap_err() == ENOEXEC_,
        res.is_ok() ==> ({
            let hdr = res.unwrap();
            hdr.e_type == spec_le16(h@, 16)
                && (hdr.e_type == ET_EXEC || hdr.e_type == ET_DYN)
                && hdr.e_machine == EM_AARCH64
                && hdr.e_entry == spec_le64(h@, 24)
                && hdr.e_phoff == spec_le64(h@, 32)
                && hdr.e_phentsize == spec_le16(h@, 54)
                && hdr.e_phnum == spec_le16(h@, 56)
        }),
{
    if h.len() < EHDR64_SIZE
        || h[0] != 0x7f
        || h[1] != b'E'
        || h[2] != b'L'
        || h[3] != b'F'
        || h[4] != ELFCLASS64
        || h[5] != ELFDATA2LSB
        || le16(h, 18) != EM_AARCH64
    {
        return Err(ENOEXEC_);
    }
    let e_type = le16(h, 16);
    if e_type != ET_EXEC && e_type != ET_DYN {
        return Err(ENOEXEC_);
    }
    Ok(Elf64Hdr {
        e_type,
        e_machine: EM_AARCH64,
        e_entry: le64(h, 24),
        e_phoff: le64(h, 32),
        e_phentsize: le16(h, 54),
        e_phnum: le16(h, 56),
    })
}

/// Validate ELF64 program header table dimensions and overflow-free byte span.
pub fn validate_phdr_table(e_phoff: u64, e_phentsize: u16, e_phnum: u16) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (
            e_phentsize as usize == PHDR64_SIZE
                && 1u16 <= e_phnum
                && e_phnum <= MAX_PHNUM
                && (e_phoff as int) + 56 * (e_phnum as int) <= u64::MAX as int
        ),
        res.is_ok() ==> ({
            let bytes = res.unwrap();
            bytes == (e_phnum as usize) * PHDR64_SIZE
                && PHDR64_SIZE <= bytes
                && bytes <= (MAX_PHNUM as usize) * PHDR64_SIZE
                && e_phoff + (bytes as u64) <= u64::MAX
        }),
        res.is_err() ==> res.unwrap_err() == ENOEXEC_,
{
    if e_phentsize != PHDR64_SIZE as u16 || e_phnum == 0 || e_phnum > MAX_PHNUM {
        return Err(ENOEXEC_);
    }
    let bytes = (e_phnum as usize) * PHDR64_SIZE;
    if e_phoff.checked_add(bytes as u64).is_none() {
        return Err(ENOEXEC_);
    }
    Ok(bytes)
}

/// Decode one 56-byte `Elf64_Phdr` entry at index `idx` from `ph`.
pub fn parse_elf64_phdr(ph: &[u8], idx: usize) -> (p: Elf64Phdr)
    requires
        idx < usize::MAX / PHDR64_SIZE,
        (idx + 1) * PHDR64_SIZE <= ph@.len(),
{
    let base = idx * PHDR64_SIZE;
    Elf64Phdr {
        p_type: le32(ph, base),
        p_flags: le32(ph, base + 4),
        p_offset: le64(ph, base + 8),
        p_vaddr: le64(ph, base + 16),
        p_paddr: le64(ph, base + 24),
        p_filesz: le64(ph, base + 32),
        p_memsz: le64(ph, base + 40),
        p_align: le64(ph, base + 48),
    }
}

/// Validate and compute page-aligned VMA boundaries for one `PT_LOAD` segment.
pub fn plan_pt_load(p: &Elf64Phdr, bias: u64) -> (res: Result<PtLoadPlan, i32>)
    ensures
        res.is_ok() ==> ({
            let plan = res.unwrap();
            (plan.va % ELF_PAGE) == (p.p_offset % ELF_PAGE)
                && (plan.start % ELF_PAGE) == 0u64
                && (plan.file_top % ELF_PAGE) == 0u64
                && (plan.mem_top % ELF_PAGE) == 0u64
                && (plan.file_off_down % ELF_PAGE) == 0u64
                && plan.start <= plan.va
                && (plan.va - plan.start) == (p.p_offset - plan.file_off_down)
                && plan.start <= plan.file_top
                && plan.bss_start == (if plan.file_top >= plan.start { plan.file_top } else { plan.start })
                && (plan.has_file_vma <==> p.p_filesz > 0u64)
                && (plan.has_file_vma ==> plan.start < plan.file_top)
                && (plan.has_bss_vma <==> plan.mem_top > plan.bss_start)
                && plan.file_end == p.p_offset + p.p_filesz
                && plan.prot <= 7u32
        }),
        res.is_err() ==> res.unwrap_err() == ENOEXEC_,
{
    let r = if (p.p_flags & 4) != 0 { ELF_PROT_READ } else { 0 };
    let w = if (p.p_flags & 2) != 0 { ELF_PROT_WRITE } else { 0 };
    let x = if (p.p_flags & 1) != 0 { ELF_PROT_EXEC } else { 0 };
    let prot = r | w | x;
    proof {
        assert((r | w | x) <= 7u32) by (bit_vector)
            requires
                r == 0u32 || r == 1u32,
                w == 0u32 || w == 2u32,
                x == 0u32 || x == 4u32;
    }
    let va = match bias.checked_add(p.p_vaddr) {
        Some(v) => v,
        None => return Err(ENOEXEC_),
    };
    if (va % ELF_PAGE) != (p.p_offset % ELF_PAGE) {
        return Err(ENOEXEC_);
    }
    let va_filesz = match va.checked_add(p.p_filesz) {
        Some(v) => v,
        None => return Err(ENOEXEC_),
    };
    let va_memsz = match va.checked_add(p.p_memsz) {
        Some(v) => v,
        None => return Err(ENOEXEC_),
    };
    let file_end = match p.p_offset.checked_add(p.p_filesz) {
        Some(v) => v,
        None => return Err(ENOEXEC_),
    };
    let start = page_down(va);
    let file_off_down = page_down(p.p_offset);
    let file_top = match checked_page_up(va_filesz) {
        Some(v) => v,
        None => return Err(ENOEXEC_),
    };
    let mem_top = match checked_page_up(va_memsz) {
        Some(v) => v,
        None => return Err(ENOEXEC_),
    };
    proof {
        let p_off = p.p_offset;
        assert(
            (va - start) == (va % 4096u64)
                && (p_off - file_off_down) == (p_off % 4096u64)
        ) by (bit_vector)
            requires
                start == (va & !4095u64),
                file_off_down == (p_off & !4095u64);
        if p.p_filesz > 0u64 {
            assert(start <= va && va < va_filesz && va_filesz <= file_top);
        }
    }
    let bss_start = if file_top >= start { file_top } else { start };
    let has_file_vma = p.p_filesz > 0;
    let has_bss_vma = mem_top > bss_start;
    Ok(PtLoadPlan {
        va,
        start,
        file_top,
        mem_top,
        file_off_down,
        file_end,
        bss_start,
        prot,
        has_file_vma,
        has_bss_vma,
    })
}

/// Compute overflow-free virtual span for an interpreter ELF image.
pub fn compute_interp_span(ph: &[u8], phnum: u16) -> (res: Result<u64, i32>)
    requires
        phnum <= MAX_PHNUM,
        (phnum as usize) * PHDR64_SIZE <= ph@.len(),
    ensures
        res.is_ok() ==> (res.unwrap() % ELF_PAGE) == 0u64,
        res.is_err() ==> res.unwrap_err() == ENOEXEC_,
{
    let mut top = 0u64;
    let mut i: usize = 0;
    let n = phnum as usize;
    while i < n
        invariant
            0 <= i <= n <= MAX_PHNUM as usize,
            n * PHDR64_SIZE <= ph@.len(),
            (top % ELF_PAGE) == 0u64,
        decreases n - i,
    {
        let p = parse_elf64_phdr(ph, i);
        if p.p_type == PT_LOAD {
            let va_end = match p.p_vaddr.checked_add(p.p_memsz) {
                Some(v) => v,
                None => return Err(ENOEXEC_),
            };
            let pg_top = match checked_page_up(va_end) {
                Some(v) => v,
                None => return Err(ENOEXEC_),
            };
            if pg_top > top {
                top = pg_top;
            }
        }
        i += 1;
    }
    Ok(top)
}

/// Construct the AArch64 auxiliary vector (`AT_*` pairs terminated by `AT_NULL`).
pub fn build_auxv(
    vdso: u64,
    phdr: u64,
    phnum: u64,
    interp_base: u64,
    entry: u64,
    platform: u64,
    random: u64,
    execfn: u64,
) -> (auxv: [(u64, u64); ELF_AUXV_LEN])
    ensures
        auxv[0] == (AT_SYSINFO_EHDR, vdso),
        auxv[1] == (AT_PHDR, phdr),
        auxv[2] == (AT_PHENT, 56u64),
        auxv[3] == (AT_PHNUM, phnum),
        auxv[4] == (AT_PAGESZ, ELF_PAGE),
        auxv[5] == (AT_BASE, interp_base),
        auxv[7] == (AT_ENTRY, entry),
        auxv[12] == (AT_PLATFORM, platform),
        auxv[13] == (AT_HWCAP, 0x3u64),
        auxv[16] == (AT_RANDOM, random),
        auxv[18] == (AT_EXECFN, execfn),
        auxv[ELF_AUXV_LEN - 1] == (AT_NULL, 0u64),
{
    [
        (AT_SYSINFO_EHDR, vdso),
        (AT_PHDR, phdr),
        (AT_PHENT, 56),
        (AT_PHNUM, phnum),
        (AT_PAGESZ, ELF_PAGE),
        (AT_BASE, interp_base),
        (AT_FLAGS, 0),
        (AT_ENTRY, entry),
        (AT_UID, 0),
        (AT_EUID, 0),
        (AT_GID, 0),
        (AT_EGID, 0),
        (AT_PLATFORM, platform),
        (AT_HWCAP, 0x3),
        (AT_CLKTCK, 100),
        (AT_SECURE, 0),
        (AT_RANDOM, random),
        (AT_HWCAP2, 0),
        (AT_EXECFN, execfn),
        (AT_MINSIGSTKSZ, 5120),
        (AT_NULL, 0),
    ]
}

/// Compute total `u64` words for `[argc, argv..., 0, envp..., 0, auxv...]` without overflow.
pub fn elf_stack_table_words(argc: usize, envc: usize, auxv_pairs: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> (
            auxv_pairs <= usize::MAX / 2usize
                && (argc as int) + (envc as int) + 3 + 2 * (auxv_pairs as int) <= usize::MAX as int
        ),
        res.is_some() ==> res.unwrap() as int == 1 + (argc as int) + 1 + (envc as int) + 1 + 2 * (auxv_pairs as int),
{
    let auxv_words = auxv_pairs.checked_mul(2)?;
    let w1 = 1usize.checked_add(argc)?;
    let w2 = w1.checked_add(1)?;
    let w3 = w2.checked_add(envc)?;
    let w4 = w3.checked_add(1)?;
    w4.checked_add(auxv_words)
}

/// Align `sp` down past `words` 64-bit stack slots to a 16-byte AArch64 ABI boundary.
pub fn elf_stack_table_sp(sp: u64, words: usize) -> (res: Option<u64>)
    ensures
        (words <= (u64::MAX / 8u64) as usize && (words as u64) * 8u64 <= sp) <==> res.is_some(),
        res.is_some() ==> ({
            let new_sp = res.unwrap();
            (new_sp % 16u64) == 0u64
                && new_sp <= sp - (words as u64) * 8u64
                && sp - new_sp < (words as u64) * 8u64 + 16u64
                && new_sp + (words as u64) * 8u64 <= sp
        }),
{
    let bytes = (words as u64).checked_mul(8)?;
    let raw = sp.checked_sub(bytes)?;
    let aligned = raw & !15u64;
    proof {
        assert(
            (aligned % 16u64) == 0u64
                && aligned <= raw
                && raw - aligned < 16u64
        ) by (bit_vector)
            requires aligned == (raw & !15u64);
    }
    Some(aligned)
}

/// Serialize `[argc, argv_ptrs..., NULL, envp_ptrs..., NULL, auxv...]` into a flat `u64` table.
pub fn encode_elf_stack_table(
    argc: u64,
    argv_ptrs: &[u64],
    envp_ptrs: &[u64],
    auxv: &[(u64, u64)],
) -> (res: Option<Vec<u64>>)
    ensures
        res.is_some() ==> ({
            let t = res.unwrap();
            let a_len = argv_ptrs@.len() as int;
            let e_len = envp_ptrs@.len() as int;
            t@.len() == 3int + a_len + e_len + 2int * (auxv@.len() as int)
                && t@[0int] == argc
                && t@[1int + a_len] == 0u64
                && t@[2int + a_len + e_len] == 0u64
                && (forall|k: int| 0 <= k < a_len ==> t@[1int + k] == argv_ptrs@[k])
                && (forall|k: int| 0 <= k < e_len ==> t@[2int + a_len + k] == envp_ptrs@[k])
                && (forall|k: int| 0 <= k < auxv@.len() ==> (
                    t@[3int + a_len + e_len + 2int * k] == auxv@[k].0
                        && t@[3int + a_len + e_len + 2int * k + 1int] == auxv@[k].1
                ))
        }),
{
    let words = elf_stack_table_words(argv_ptrs.len(), envp_ptrs.len(), auxv.len())?;
    let mut table: Vec<u64> = Vec::with_capacity(words);
    table.push(argc);
    let mut i: usize = 0;
    while i < argv_ptrs.len()
        invariant
            0 <= i <= argv_ptrs@.len(),
            table@.len() == 1int + (i as int),
            table@[0int] == argc,
            forall|k: int| 0 <= k < i ==> table@[1int + k] == argv_ptrs@[k],
        decreases argv_ptrs@.len() - i,
    {
        table.push(argv_ptrs[i]);
        i += 1;
    }
    table.push(0);
    let mut j: usize = 0;
    while j < envp_ptrs.len()
        invariant
            0 <= j <= envp_ptrs@.len(),
            table@.len() == 2int + (argv_ptrs@.len() as int) + (j as int),
            table@[0int] == argc,
            table@[1int + (argv_ptrs@.len() as int)] == 0u64,
            forall|k: int| 0 <= k < argv_ptrs@.len() ==> table@[1int + k] == argv_ptrs@[k],
            forall|k: int| 0 <= k < j ==> table@[2int + (argv_ptrs@.len() as int) + k] == envp_ptrs@[k],
        decreases envp_ptrs@.len() - j,
    {
        table.push(envp_ptrs[j]);
        j += 1;
    }
    table.push(0);
    let mut m: usize = 0;
    while m < auxv.len()
        invariant
            0 <= m <= auxv@.len(),
            table@.len() == 3int + (argv_ptrs@.len() as int) + (envp_ptrs@.len() as int) + 2int * (m as int),
            table@[0int] == argc,
            table@[1int + (argv_ptrs@.len() as int)] == 0u64,
            table@[2int + (argv_ptrs@.len() as int) + (envp_ptrs@.len() as int)] == 0u64,
            forall|k: int| 0 <= k < argv_ptrs@.len() ==> table@[1int + k] == argv_ptrs@[k],
            forall|k: int| 0 <= k < envp_ptrs@.len() ==> table@[2int + (argv_ptrs@.len() as int) + k] == envp_ptrs@[k],
            forall|k: int| 0 <= k < m ==> (
                table@[3int + (argv_ptrs@.len() as int) + (envp_ptrs@.len() as int) + 2int * k] == auxv@[k].0
                    && table@[3int + (argv_ptrs@.len() as int) + (envp_ptrs@.len() as int) + 2int * k + 1int] == auxv@[k].1
            ),
        decreases auxv@.len() - m,
    {
        let pair = &auxv[m];
        table.push(pair.0);
        table.push(pair.1);
        m += 1;
    }
    Some(table)
}

} // verus!
