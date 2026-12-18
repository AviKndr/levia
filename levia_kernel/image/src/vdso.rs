// SPDX-License-Identifier: Apache-2.0
//! The vDSO: arch/arm64/kernel/vdso.c and kernel/time/vsyscall.c.
//!
//! Every process maps the pure-Rust `vdso.so` built from `//levia_kernel/vdso`
//! with its four data pages just below it (`vdso_u_data = text -
//! __VDSO_PAGES * PAGE_SIZE`). This module's job is what update_vsyscall() does:
//! keep `struct vdso_time_data` in the layout that code reads, under its sequence
//! count.
//!
//! The kernel's own clock is defined with the same mult and shift the vDSO
//! applies (time.rs), so a time read in user space and one read by a system
//! call agree to the nanosecond.
extern crate alloc;
use crate::usermm::Frame;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use vfs::vops;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

exec static VDSO_SO: &[u8] = include_bytes!(env!("AVOS_VDSO_SO"));

/// __VDSO_PAGES: time data, time-namespace data, rng data, arch data.
pub const DATA_PAGES: usize = 4;
pub const VDSO_PAGE_SIZE: usize = 4096;

// struct vdso_time_data and struct vdso_clock (include/vdso/datapage.h) in
// this configuration, as the kernel's compiler lays them out.
pub const CLOCK_SIZE: usize = 224;
#[allow(dead_code)]
pub const VDSO_NUM_CS: usize = 2;
#[allow(dead_code)]
pub const VDSO_MAX_CLOCK_ID: usize = 11;
pub const CS_HRES_COARSE: usize = 0;
pub const CS_RAW: usize = 1;
pub const OFF_SEQ: usize = 0;
pub const OFF_MODE: usize = 4;
pub const OFF_CYCLE_LAST: usize = 8;
pub const OFF_MASK: usize = 16;
pub const OFF_MULT: usize = 24;
pub const OFF_SHIFT: usize = 28;
pub const OFF_BASETIME: usize = 32;
pub const OFF_TZ: usize = 2240;
pub const OFF_HRTIMER_RES: usize = 2248;
pub const VDSO_CLOCKMODE_ARCHTIMER: u32 = 1;
/// ARMv8.6 `FEAT_ECV` self-synchronized virtual counter (`CNTVCTSS_EL0`, zero `ISB`).
pub const VDSO_CLOCKMODE_ARCHTIMER_ECV: u32 = 2;
pub const VDSO_CLOCKMODE_TIMENS: u32 = i32::MAX as u32;
pub const CLOCK_REALTIME: usize = 0;
pub const CLOCK_MONOTONIC: usize = 1;
pub const CLOCK_MONOTONIC_RAW: usize = 4;
pub const CLOCK_REALTIME_COARSE: usize = 5;
pub const CLOCK_MONOTONIC_COARSE: usize = 6;
pub const CLOCK_BOOTTIME: usize = 7;
pub const CLOCK_BOOTTIME_ALARM: usize = 9;
pub const CLOCK_TAI: usize = 11;
pub const NSEC_PER_SEC: u64 = 1_000_000_000;

pub const ELF64_EHDR_SIZE: usize = 64;
pub const ELF64_SHDR_SIZE: usize = 64;
pub const ELF64_SYM_SIZE: usize = 24;
pub const SHT_DYNSYM: u32 = 11;

pub open spec fn spec_vvar_clock_off(cs: usize) -> int {
    (cs as int) * (CLOCK_SIZE as int)
}

pub open spec fn spec_vvar_basetime_off(cs: usize, id: usize) -> int {
    spec_vvar_clock_off(cs) + (OFF_BASETIME as int) + 16int * (id as int)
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

pub open spec fn spec_pack_sys_tz(z0: i32, z1: i32) -> u64 {
    ((z0 as u32) as u64) | (((z1 as u32) as u64) << 32u64)
}

pub proof fn lemma_vvar_layout()
    ensures
        DATA_PAGES == 4usize,
        OFF_SEQ + 4usize <= OFF_MODE,
        OFF_MODE + 4usize <= OFF_CYCLE_LAST,
        OFF_CYCLE_LAST + 8usize <= OFF_MASK,
        OFF_MASK + 8usize <= OFF_MULT,
        OFF_MULT + 4usize <= OFF_SHIFT,
        OFF_SHIFT + 4usize <= OFF_BASETIME,
        OFF_BASETIME + 16usize * (VDSO_MAX_CLOCK_ID + 1usize) == CLOCK_SIZE,
        VDSO_NUM_CS * CLOCK_SIZE <= OFF_TZ,
        OFF_TZ + 8usize <= OFF_HRTIMER_RES,
        OFF_HRTIMER_RES + 4usize <= VDSO_PAGE_SIZE,
        forall|cs: usize, id: usize| cs < VDSO_NUM_CS && id <= VDSO_MAX_CLOCK_ID ==> (
            spec_vvar_clock_off(cs) + (OFF_BASETIME as int) <= #[trigger] spec_vvar_basetime_off(cs, id)
            && spec_vvar_basetime_off(cs, id) + 16int <= spec_vvar_clock_off(cs) + (CLOCK_SIZE as int)
            && spec_vvar_basetime_off(cs, id) + 16int <= (OFF_TZ as int)
            && spec_vvar_basetime_off(cs, id) + 16int <= (VDSO_PAGE_SIZE as int)
        ),
{
}

pub const fn clock_struct_offset(cs: usize) -> (off: usize)
    requires
        cs < VDSO_NUM_CS,
    ensures
        (off as int) == spec_vvar_clock_off(cs),
        off + CLOCK_SIZE <= OFF_TZ,
        off + CLOCK_SIZE <= VDSO_PAGE_SIZE,
{
    cs * CLOCK_SIZE
}

pub const fn basetime_field_offset(cs: usize, id: usize) -> (off: usize)
    requires
        cs < VDSO_NUM_CS,
        id <= VDSO_MAX_CLOCK_ID,
    ensures
        (off as int) == spec_vvar_basetime_off(cs, id),
        off >= cs * CLOCK_SIZE + OFF_BASETIME,
        off + 16 <= (cs + 1) * CLOCK_SIZE,
        off + 16 <= OFF_TZ,
        off + 16 <= VDSO_PAGE_SIZE,
{
    cs * CLOCK_SIZE + OFF_BASETIME + 16 * id
}

pub open spec fn spec_vdso_text_pages(elf_len: usize) -> usize {
    if elf_len == 0usize {
        0usize
    } else {
        ((((elf_len as int - 1int) / (VDSO_PAGE_SIZE as int)) + 1int) as usize)
    }
}

pub const fn vdso_text_pages(elf_len: usize) -> (pages: usize)
    ensures
        pages == spec_vdso_text_pages(elf_len),
        elf_len == 0usize ==> pages == 0usize,
        elf_len > 0usize ==> (
            pages >= 1usize
            && (pages - 1usize) * VDSO_PAGE_SIZE < elf_len
            && (pages as int) * (VDSO_PAGE_SIZE as int) >= (elf_len as int)
        ),
{
    if elf_len == 0 {
        0
    } else {
        ((elf_len - 1) / VDSO_PAGE_SIZE) + 1
    }
}

pub const fn vdso_page_chunk_bounds(elf_len: usize, page_idx: usize) -> (bounds: (usize, usize))
    requires
        page_idx < spec_vdso_text_pages(elf_len),
    ensures
        bounds.0 == page_idx * VDSO_PAGE_SIZE,
        bounds.0 < bounds.1,
        bounds.1 <= elf_len,
        bounds.1 - bounds.0 <= VDSO_PAGE_SIZE,
{
    let start = page_idx * VDSO_PAGE_SIZE;
    let next = if elf_len >= VDSO_PAGE_SIZE && start <= elf_len - VDSO_PAGE_SIZE {
        start + VDSO_PAGE_SIZE
    } else {
        elf_len
    };
    (start, next)
}

fn le16(b: &[u8], o: usize) -> (v: u16)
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

fn cstr_eq_at(elf: &[u8], off: usize, name: &[u8]) -> (eq: bool)
    requires
        off <= elf@.len(),
    ensures
        eq ==> (off + name@.len() < elf@.len()),
{
    let elen = elf.len();
    let nlen = name.len();
    if nlen > elen - off {
        return false;
    }
    let mut j: usize = 0;
    while j < nlen
        invariant
            0 <= j <= nlen,
            nlen == name@.len(),
            elen == elf@.len(),
            off + nlen <= elen,
        decreases nlen - j,
    {
        if elf[off + j] == 0 || elf[off + j] != name[j] {
            return false;
        }
        j += 1;
    }
    off + nlen < elen && elf[off + nlen] == 0
}

pub fn find_dynsym_symbol(elf: &[u8], name: &[u8]) -> (val: Option<u64>)
    ensures
        elf@.len() < ELF64_EHDR_SIZE ==> val.is_none(),
{
    let elen = elf.len();
    if elen < ELF64_EHDR_SIZE {
        return None;
    }
    if elf[0] != 0x7f || elf[1] != b'E' || elf[2] != b'L' || elf[3] != b'F' {
        return None;
    }
    let shoff_u64 = le64(elf, 0x28);
    let shentsize = le16(elf, 0x3a) as usize;
    let shnum = le16(elf, 0x3c) as usize;
    if shentsize < ELF64_SHDR_SIZE || shoff_u64 > elen as u64 {
        return None;
    }
    let shoff = shoff_u64 as usize;
    let mut i: usize = 0;
    while i < shnum
        invariant
            elen == elf@.len(),
            elen >= ELF64_EHDR_SIZE,
            shentsize >= ELF64_SHDR_SIZE,
            shoff <= elen,
        decreases shnum - i,
    {
        if i > (elen - shoff) / shentsize {
            return None;
        }
        proof {
            assert(i * shentsize <= elen - shoff) by (nonlinear_arith)
                requires i <= (elen - shoff) / (shentsize as int), shentsize >= ELF64_SHDR_SIZE, shoff <= elen;
        }
        let sh = shoff + i * shentsize;
        if ELF64_SHDR_SIZE > elen - sh {
            return None;
        }
        if le32(elf, sh + 4) == SHT_DYNSYM {
            let off_u64 = le64(elf, sh + 0x18);
            let size_u64 = le64(elf, sh + 0x20);
            let link = le32(elf, sh + 0x28) as usize;
            let entsize_u64 = le64(elf, sh + 0x38);
            if entsize_u64 < ELF64_SYM_SIZE as u64 || entsize_u64 > usize::MAX as u64 {
                i += 1;
                continue;
            }
            if off_u64 > elen as u64 || size_u64 > (elen as u64) - off_u64 {
                i += 1;
                continue;
            }
            if link >= shnum || link > (elen - shoff) / shentsize {
                i += 1;
                continue;
            }
            proof {
                assert(link * shentsize <= elen - shoff) by (nonlinear_arith)
                    requires link <= (elen - shoff) / (shentsize as int), shentsize >= ELF64_SHDR_SIZE, shoff <= elen;
            }
            let str_sh = shoff + link * shentsize;
            if ELF64_SHDR_SIZE > elen - str_sh {
                i += 1;
                continue;
            }
            let stroff_u64 = le64(elf, str_sh + 0x18);
            if stroff_u64 > elen as u64 {
                i += 1;
                continue;
            }
            let off = off_u64 as usize;
            let size = size_u64 as usize;
            let entsize = entsize_u64 as usize;
            let stroff = stroff_u64 as usize;
            let nsyms = size / entsize;
            let mut k: usize = 0;
            while k < nsyms
                invariant
                    elen == elf@.len(),
                    elen >= ELF64_EHDR_SIZE,
                    off + size <= elen,
                    entsize >= ELF64_SYM_SIZE,
                    nsyms == size / entsize,
                    stroff <= elen,
                    k <= nsyms,
                decreases nsyms - k,
            {
                proof {
                    assert(k * entsize + entsize <= size) by (nonlinear_arith)
                        requires k < nsyms, nsyms == size / entsize, entsize >= ELF64_SYM_SIZE;
                }
                let s = off + k * entsize;
                let sym_name_off = le32(elf, s) as usize;
                if sym_name_off <= elen - stroff {
                    let n = stroff + sym_name_off;
                    if cstr_eq_at(elf, n, name) {
                        return Some(le64(elf, s + 8));
                    }
                }
                k += 1;
            }
        }
        i += 1;
    }
    None
}

pub const fn pack_sys_tz(z: [i32; 2]) -> (v: u64)
    ensures
        v == spec_pack_sys_tz(z[0], z[1]),
        (v as u32) as i32 == z[0],
        ((v >> 32u64) as u32) as i32 == z[1],
{
    let z0 = z[0];
    let z1 = z[1];
    let lo = (z0 as u32) as u64;
    let hi = ((z1 as u32) as u64) << 32;
    let v = lo | hi;
    proof {
        assert(((v as u32) as i32) == z0 && (((v >> 32u64) as u32) as i32) == z1) by (bit_vector)
            requires
                lo == ((z0 as u32) as u64),
                hi == (((z1 as u32) as u64) << 32u64),
                v == (lo | hi);
    }
    v
}

pub const fn unpack_sys_tz(v: u64) -> (z: [i32; 2])
    ensures
        spec_pack_sys_tz(z[0], z[1]) == v,
{
    let z0 = (v as u32) as i32;
    let z1 = ((v >> 32) as u32) as i32;
    proof {
        assert((((z0 as u32) as u64) | (((z1 as u32) as u64) << 32u64)) == v) by (bit_vector)
            requires
                z0 == ((v as u32) as i32),
                z1 == (((v >> 32u64) as u32) as i32);
    }
    [z0, z1]
}

pub open spec fn spec_i64_to_u64_bits(x: i64) -> u64 {
    if x >= 0i64 {
        x as u64
    } else {
        ((u64::MAX as int) - (-1int - (x as int))) as u64
    }
}

pub open spec fn spec_u64_to_i64_bits(w: u64) -> i64 {
    if w <= (i64::MAX as u64) {
        w as i64
    } else {
        (-1int - ((u64::MAX as int) - (w as int))) as i64
    }
}

pub const fn pack_timens_basetime(sec: i64, nsec: i64) -> (words: [u64; 2])
    requires
        0 <= nsec,
        nsec < (NSEC_PER_SEC as i64),
    ensures
        words[0] == spec_i64_to_u64_bits(sec),
        spec_u64_to_i64_bits(words[0]) == sec,
        (words[1] as i64) == nsec,
        words[1] < NSEC_PER_SEC,
{
    let w0: u64 = if sec >= 0 {
        sec as u64
    } else {
        u64::MAX - ((-1 - sec) as u64)
    };
    let w1: u64 = nsec as u64;
    [w0, w1]
}

#[allow(dead_code)]
pub const fn unpack_timens_sec(w0: u64) -> (sec: i64)
    ensures
        sec == spec_u64_to_i64_bits(w0),
        spec_i64_to_u64_bits(sec) == w0,
{
    if w0 <= i64::MAX as u64 {
        w0 as i64
    } else {
        -1 - ((u64::MAX - w0) as i64)
    }
}

pub proof fn lemma_u128_shl_mono(a: u128, b: u128, shift: u32)
    requires
        shift <= 32u32,
        a <= b,
        b <= (u128::MAX >> 32u128),
    ensures
        (a << (shift as u128)) <= (b << (shift as u128)),
{
    assert((a << (shift as u128)) <= (b << (shift as u128))) by (bit_vector)
        requires shift <= 32u32, a <= b, b <= (u128::MAX >> 32u128);
}

pub proof fn lemma_u128_shl_add(a: u128, b: u128, shift: u32)
    requires
        shift <= 32u32,
        a <= (u128::MAX >> 33u128),
        b <= (u128::MAX >> 33u128),
    ensures
        (a << (shift as u128)) + (b << (shift as u128)) == (((a + b) as u128) << (shift as u128)),
{
    assert((a << (shift as u128)) + (b << (shift as u128)) == (((a + b) as u128) << (shift as u128))) by (bit_vector)
        requires shift <= 32u32, a <= (u128::MAX >> 33u128), b <= (u128::MAX >> 33u128);
}

pub const fn split_shifted_ns(s: u128, shift: u32) -> (res: (u64, u64))
    requires
        shift <= 32u32,
        ((s >> (shift as u128)) / (NSEC_PER_SEC as u128)) <= (u64::MAX as u128),
    ensures
        (res.0 as u128) == ((s >> (shift as u128)) / (NSEC_PER_SEC as u128)),
        (res.1 as u128) < ((NSEC_PER_SEC as u128) << (shift as u128)),
        ((((((res.0 as u128) * (NSEC_PER_SEC as u128)) as u128) << (shift as u128)) as int) + (res.1 as int)) == (s as int),
{
    let shifted = s >> (shift as u128);
    let nsec_128 = NSEC_PER_SEC as u128;
    let sec_128 = if shifted <= (u64::MAX as u128) {
        ((shifted as u64) / NSEC_PER_SEC) as u128
    } else {
        shifted / nsec_128
    };
    let ghost _r_ns: u128 = shifted % nsec_128;
    let base_shifted = sec_128 * nsec_128;
    proof {
        assert((s >> (shift as u128)) <= (u128::MAX >> (shift as u128))) by (bit_vector)
            requires shift <= 32u32;
        assert((u128::MAX >> (shift as u128)) <= u128::MAX);
        assert((u128::MAX >> 32u128) == 0xffff_ffff_ffff_ffff_ffff_ffffu128) by (bit_vector);
        assert(shifted == sec_128 * nsec_128 + _r_ns);
        assert(base_shifted <= shifted);
        let low_mask: u128 = ((1u128 << (shift as u128)) - 1u128) as u128;
        let low_bits: u128 = s & low_mask;
        assert(s == ((shifted << (shift as u128)) | low_bits)) by (bit_vector)
            requires shift <= 32u32, shifted == (s >> (shift as u128)), low_mask == (((1u128 << (shift as u128)) - 1u128) as u128), low_bits == (s & low_mask);
        assert(((shifted << (shift as u128)) | low_bits) == (shifted << (shift as u128)) + low_bits) by (bit_vector)
            requires shift <= 32u32, shifted == (s >> (shift as u128)), low_mask == (((1u128 << (shift as u128)) - 1u128) as u128), low_bits == (s & low_mask);
        assert(low_bits < (1u128 << (shift as u128))) by (bit_vector)
            requires shift <= 32u32, low_mask == (((1u128 << (shift as u128)) - 1u128) as u128), low_bits == (s & low_mask);
        assert((shifted << (shift as u128)) <= s) by (bit_vector)
            requires shift <= 32u32, shifted == (s >> (shift as u128));
        assert((base_shifted << (shift as u128)) <= (shifted << (shift as u128))) by (bit_vector)
            requires shift <= 32u32, base_shifted <= shifted, shifted == (s >> (shift as u128));
        assert(_r_ns < 1_000_000_000u128);
        assert(base_shifted <= (u128::MAX >> 33u128) || (shifted == base_shifted + _r_ns));
        // Prove (shifted << shift) == (base_shifted << shift) + (_r_ns << shift)
        let b_lo = base_shifted & 0xffff_ffff_ffff_ffffu128;
        assert(shifted <= (u128::MAX >> 32u128) ==> (shifted <= (u128::MAX >> (shift as u128)))) by (bit_vector)
            requires shift <= 32u32;
        assert(((1u128 << (shift as u128)) + (_r_ns << (shift as u128))) <= (1_000_000_000u128 << (shift as u128))) by (bit_vector)
            requires shift <= 32u32, _r_ns < 1_000_000_000u128;
        assert((1_000_000_000u128 << (shift as u128)) <= (u64::MAX as u128)) by (bit_vector)
            requires shift <= 32u32;
        // Shift distributes over addition when no 128-bit overflow occurs:
        assert(
            ((base_shifted << (shift as u128)) + (_r_ns << (shift as u128)))
                == (((base_shifted + _r_ns) as u128) << (shift as u128))
        ) by (bit_vector)
            requires
                shift <= 32u32,
                base_shifted <= shifted,
                _r_ns < 1_000_000_000u128,
                shifted == ((base_shifted + _r_ns) as u128),
                shifted == (s >> (shift as u128));
    }
    let base_s = base_shifted << (shift as u128);
    let rem_128 = s - base_s;
    (sec_128 as u64, rem_128 as u64)
}

pub const fn vvar_page_slots(has_timens: bool) -> (slots: [usize; 4])
    ensures
        slots.len() == DATA_PAGES,
        has_timens ==> (slots[0] == 1usize && slots[1] == 0usize && slots[2] == 2usize && slots[3] == 3usize),
        !has_timens ==> (slots[0] == 0usize && slots[1] == 1usize && slots[2] == 2usize && slots[3] == 3usize),
{
    if has_timens {
        [1, 0, 2, 3]
    } else {
        [0, 1, 2, 3]
    }
}

pub struct Vdso {
    pub data: Arc<Vec<Shared<Frame>>>,
    pub text: Arc<Vec<Shared<Frame>>>,
    /// __kernel_rt_sigreturn's offset in the text: the return address of a
    /// signal handler registered without SA_RESTORER.
    pub sigtramp: u64,
}

impl Clone for Vdso {
    fn clone(&self) -> Self {
        Vdso {
            data: self.data.clone(),
            text: self.text.clone(),
            sigtramp: self.sigtramp,
        }
    }
}

exec static VDSO_CLASS: LockClass = LockClass::new("vdso_state");
exec static VDSO: SpinLock<Option<Vdso>> = SpinLock::new(&VDSO_CLASS, None);
exec static TIME_FRAME_CLASS: LockClass = LockClass::new("vdso_time_frame");
/// The time data page frame (None until init).
exec static TIME_FRAME: SpinLock<Option<Shared<Frame>>> = SpinLock::new(&TIME_FRAME_CLASS, None);
exec static VDSO_STATIC_INIT: AtomicBoolCell = AtomicBoolCell::new(false);
exec static SYS_TZ: AtomicU64Cell = AtomicU64Cell::new(0);
/// The counter at the last update: the coarse clocks' time.
exec static LAST_UPDATE: AtomicU64Cell = AtomicU64Cell::new(0);

/// A symbol of the image's .dynsym, by name.
fn dynsym(elf: &[u8], name: &str) -> Option<u64> {
    find_dynsym_symbol(elf, name.as_bytes())
}

fn write_u32_frame(frame: &Frame, off: usize, v: u32) {
    let b = vops::u32_to_le(v);
    frame.write_bytes(off, &b);
}

fn write_u64_frame(frame: &Frame, off: usize, v: u64) {
    let b = vops::u64_to_le(v);
    frame.write_bytes(off, &b);
}

fn write_pair_u64_frame(frame: &Frame, off: usize, a: u64, b: u64) {
    let ba = vops::u64_to_le(a);
    let bb = vops::u64_to_le(b);
    let buf = [
        ba[0], ba[1], ba[2], ba[3], ba[4], ba[5], ba[6], ba[7],
        bb[0], bb[1], bb[2], bb[3], bb[4], bb[5], bb[6], bb[7],
    ];
    frame.write_bytes(off, &buf);
}

fn write_pair_i32_frame(frame: &Frame, off: usize, z: [i32; 2]) {
    let ba = vops::i32_to_le(z[0]);
    let bb = vops::i32_to_le(z[1]);
    let buf = [ba[0], ba[1], ba[2], ba[3], bb[0], bb[1], bb[2], bb[3]];
    frame.write_bytes(off, &buf);
}

fn init_with_elf(elf: &[u8]) {
    let nbytes = elf.len();
    let pages = vdso_text_pages(nbytes);
    let mut text: Vec<Shared<Frame>> = Vec::new();
    let mut k: usize = 0;
    while k < pages
        invariant
            k <= pages,
            nbytes == elf@.len(),
            pages == spec_vdso_text_pages(nbytes),
        decreases pages - k,
    {
        let f = match Frame::new_zeroed() {
            Some(fr) => fr,
            None => crate::memory::fatal_halt("vdso: no memory"),
        };
        let (start, end) = vdso_page_chunk_bounds(nbytes, k);
        let chunk = &elf[start..end];
        f.write_bytes(0, chunk);
        text.push(Shared::new(f));
        k += 1;
    }
    let mut data: Vec<Shared<Frame>> = Vec::new();
    let mut di: usize = 0;
    while di < DATA_PAGES
        invariant
            di <= DATA_PAGES,
            data@.len() == di,
        decreases DATA_PAGES - di,
    {
        let f = match Frame::new_zeroed() {
            Some(fr) => fr,
            None => crate::memory::fatal_halt("vdso: no memory"),
        };
        data.push(Shared::new(f));
        di += 1;
    }
    let data0 = data[0].clone();
    write_u32_frame(&*data0, OFF_HRTIMER_RES, 1);
    write_pair_i32_frame(&*data0, OFF_TZ, [0, 0]);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DmbIshst, 0);
    {
        let mut tf = TIME_FRAME.lock_irqsave();
        *tf = Some(data0);
    }
    let sigtramp = match dynsym(elf, "__kernel_rt_sigreturn") {
        Some(v) => v,
        None => crate::memory::fatal_halt("vdso: no __kernel_rt_sigreturn"),
    };
    {
        let mut vg = VDSO.lock_irqsave();
        *vg = Some(Vdso {
            data: Arc::new(data),
            text: Arc::new(text),
            sigtramp,
        });
    }
    update(0);
}

/// Copy the image into frames of its own and make the data pages; before
/// the first exec.
pub fn init() {
    init_with_elf(VDSO_SO);
}

/// ktime_get_coarse(): CLOCK_MONOTONIC as of the last tick's update.
pub fn coarse_mono_ns() -> u64 {
    let c = LAST_UPDATE.load();
    if c == 0 {
        return crate::time::now_ns();
    }
    let b = crate::time::boot_cnt();
    crate::time::cnt_to_ns(c.saturating_sub(b))
}

/// sys_tz: (minutes west, dst type), as settimeofday() left it.
pub fn sys_tz() -> [i32; 2] {
    unpack_sys_tz(SYS_TZ.load())
}

/// update_vsyscall_tz().
pub fn set_sys_tz(z: [i32; 2]) {
    SYS_TZ.store(pack_sys_tz(z));
    let tf_g = TIME_FRAME.lock_irqsave();
    if let Some(ref tf) = *tf_g {
        write_pair_i32_frame(&**tf, OFF_TZ, z);
    }
}

pub fn get() -> Option<Vdso> {
    let g = VDSO.lock_irqsave();
    g.clone()
}

/// Populate a time-namespace VVAR page (kernel/time/namespace_vdso.c).
pub fn setup_timens_page(frame: &Frame, mono_sec: i64, mono_nsec: i64, boot_sec: i64, boot_nsec: i64) {
    let mono_pair = if 0i64 <= mono_nsec && mono_nsec < (NSEC_PER_SEC as i64) {
        pack_timens_basetime(mono_sec, mono_nsec)
    } else {
        #[verifier::truncate] let ms = mono_sec as u64;
        #[verifier::truncate] let mn = mono_nsec as u64;
        [ms, mn]
    };
    let boot_pair = if 0i64 <= boot_nsec && boot_nsec < (NSEC_PER_SEC as i64) {
        pack_timens_basetime(boot_sec, boot_nsec)
    } else {
        #[verifier::truncate] let bs = boot_sec as u64;
        #[verifier::truncate] let bn = boot_nsec as u64;
        [bs, bn]
    };
    frame.zero_all();
    let mut ci: usize = 0;
    while ci < 2
        invariant
            ci <= 2,
        decreases 2 - ci,
    {
        let cs = if ci == 0 { CS_HRES_COARSE } else { CS_RAW };
        let base_off = clock_struct_offset(cs);
        write_u32_frame(frame, base_off + OFF_SEQ, 1);
        write_u32_frame(frame, base_off + OFF_MODE, VDSO_CLOCKMODE_TIMENS);
        let mut mi: usize = 0;
        while mi < 3
            invariant
                mi <= 3,
                cs < VDSO_NUM_CS,
            decreases 3 - mi,
        {
            let id = if mi == 0 {
                CLOCK_MONOTONIC
            } else if mi == 1 {
                CLOCK_MONOTONIC_RAW
            } else {
                CLOCK_MONOTONIC_COARSE
            };
            let off = basetime_field_offset(cs, id);
            write_pair_u64_frame(frame, off, mono_pair[0], mono_pair[1]);
            mi += 1;
        }
        let mut bi: usize = 0;
        while bi < 2
            invariant
                bi <= 2,
                cs < VDSO_NUM_CS,
            decreases 2 - bi,
        {
            let id = if bi == 0 { CLOCK_BOOTTIME } else { CLOCK_BOOTTIME_ALARM };
            let off = basetime_field_offset(cs, id);
            write_pair_u64_frame(frame, off, boot_pair[0], boot_pair[1]);
            bi += 1;
        }
        ci += 1;
    }
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DmbIshst, 0);
}

/// Choose `[vvar]` backing frames for a root (`None`) or non-root (`Some`) time namespace.
pub fn vvar_frames(timens_page: Option<Shared<Frame>>) -> Option<Arc<Vec<Shared<Frame>>>> {
    let v = match get() {
        Some(v) => v,
        None => return None,
    };
    let _slots = vvar_page_slots(timens_page.is_some());
    match timens_page {
        Some(tp) => {
            if v.data.len() < 4 {
                return None;
            }
            let mut frames: Vec<Shared<Frame>> = Vec::new();
            frames.push(tp);
            frames.push(v.data[0].clone());
            frames.push(v.data[2].clone());
            frames.push(v.data[3].clone());
            Some(Arc::new(frames))
        }
        None => Some(v.data.clone()),
    }
}

fn split_vdso_time(s: u128, shift: u32) -> (u64, u64) {
    if shift <= 32 {
        let shifted = s >> (shift as u128);
        if shifted / (NSEC_PER_SEC as u128) <= (u64::MAX as u128) {
            return split_shifted_ns(s, shift);
        }
    }
    let sh = if shift < 128 { shift as u128 } else { 127u128 };
    let sec = (s >> sh) / 1_000_000_000u128;
    #[verifier::truncate] let sec64 = sec as u64;
    let rem = s.wrapping_sub(sec.wrapping_mul(1_000_000_000u128) << sh);
    #[verifier::truncate] let rem64 = rem as u64;
    (sec64, rem64)
}

/// update_vsyscall(): the clocks as of now, each under its sequence count
/// (vdso_write_begin/end). Called at every tick by the timekeeper CPU, or by
/// a ticking CPU while the timekeeper's tick is stopped, and when the wall
/// clock is set; serialised by TIME_FRAME. A tick's update older than the
/// page's is dropped, so the coarse clocks never go backwards.
pub fn update(now_cnt: u64) {
    let tf_g = TIME_FRAME.lock_irqsave();
    let tf: &Frame = match *tf_g {
        Some(ref f) => &**f,
        None => return,
    };
    if now_cnt != 0 && now_cnt < LAST_UPDATE.load() {
        return;
    }
    let init_static = !VDSO_STATIC_INIT.load_relaxed();
    let (c0, mult, shift) = if now_cnt != 0 {
        #[verifier::truncate]
        let m = crate::time::MULT.load_relaxed() as u32;
        (now_cnt, m, crate::clock::SHIFT)
    } else {
        crate::time::vdso_base()
    };
    LAST_UPDATE.store(c0);
    let b = crate::time::boot_cnt();
    let delta = c0.saturating_sub(b) as u128;
    let mono = delta.wrapping_mul(mult as u128); // ns << shift
    let sh = if shift < 128 { shift as u128 } else { 127u128 };
    let rt_base = (crate::time::realtime_base() as u128) << sh;
    let realtime = rt_base.wrapping_add(mono);
    let vdso_mode = if init_static {
        if crate::mmu::has_ecv() {
            VDSO_CLOCKMODE_ARCHTIMER_ECV
        } else {
            VDSO_CLOCKMODE_ARCHTIMER
        }
    } else {
        0
    };
    let (rs, rn) = split_vdso_time(realtime, shift);
    let (ms, mn) = split_vdso_time(mono, shift);
    let sh64 = if shift < 64 { shift as u64 } else { 63u64 };
    let mut ci: usize = 0;
    while ci < 2
        invariant
            ci <= 2,
            sh64 < 64,
        decreases 2 - ci,
    {
        let cs = if ci == 0 { CS_HRES_COARSE } else { CS_RAW };
        let base_off = clock_struct_offset(cs);
        let s0 = tf.load_u32_acquire(base_off + OFF_SEQ);
        tf.store_u32_release(base_off + OFF_SEQ, s0.wrapping_add(1));
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DmbIshst, 0);
        if init_static {
            write_u32_frame(tf, base_off + OFF_MODE, vdso_mode);
            write_u64_frame(tf, base_off + OFF_MASK, u64::MAX);
            write_u32_frame(tf, base_off + OFF_MULT, mult);
            write_u32_frame(tf, base_off + OFF_SHIFT, shift);
        }
        write_u64_frame(tf, base_off + OFF_CYCLE_LAST, c0);
        if cs == CS_RAW {
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_MONOTONIC_RAW), ms, mn);
        } else {
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_REALTIME), rs, rn);
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_MONOTONIC), ms, mn);
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_BOOTTIME), ms, mn);
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_TAI), rs, rn);
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_REALTIME_COARSE), rs, rn >> sh64);
            write_pair_u64_frame(tf, basetime_field_offset(cs, CLOCK_MONOTONIC_COARSE), ms, mn >> sh64);
        }
        tf.store_u32_release(base_off + OFF_SEQ, s0.wrapping_add(2));
        ci += 1;
    }
    if init_static {
        VDSO_STATIC_INIT.store_relaxed(true);
    }
}

} // verus!
