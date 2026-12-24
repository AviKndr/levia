// SPDX-License-Identifier: Apache-2.0
//! Loadable kernel modules (.ko): AArch64 ET_REL ELF loader, PLT veneers for
//! branch reach, in-kernel symbol table, init_module (105), finit_module (273),
//! delete_module (106), and /proc/modules.
extern crate alloc;

use crate::uaccess::{copy_from_user, read_cstr};
use alloc::string::String;
use alloc::vec::Vec;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{
    bytes_eq, bytes_starts_with, bytes_slice_to_utf8_string, bytes_to_utf8_string, bytes_trim,
    i16_from_le, i16_to_le, i32_from_le, i32_to_le, is_valid_utf8, push_dec_i64, push_dec_u64,
    push_hex_u64_padded, str_eq, str_trim, u16_from_le, u16_to_le, u32_from_le, u32_to_le,
    u64_from_le, u64_to_le, vec_set, vec_zeroed,
};

pub use image_fs::module::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub trait CryptoAfAlgHook: Send + Sync {
    fn call(&self, name: &str, up: bool);
}

pub trait NetlinkCryptoHook: Send + Sync {
    #[allow(dead_code)]
    fn call(&self, msg: &[u8]) -> Result<Vec<u8>, i32>;
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ParamKind {
    Int,
    Uint,
    Bool,
    Ulong,
    Ullong,
    Charp,
    Byte,
    Short,
}

struct ModParam {
    name: String,
    kind: ParamKind,
    mode: u16,
    #[allow(dead_code)]
    arg_off: usize,
    value: String,
}

struct LoadedModule {
    name: String,
    base: u64,
    order: usize,
    size: usize,
    #[allow(dead_code)]
    rx_end: usize,
    ro_end: usize,
    d3_builtin: bool,
    deps: Vec<String>,
    version: Option<String>,
    srcversion: Option<String>,
    params: Vec<ModParam>,
    cleanup_fn: Option<u64>,
    exports: Vec<(String, u64)>,
    lifecycle: ModuleLifecycle,
}

struct DepGuard {
    deps: Vec<String>,
    disarmed: bool,
}

impl DepGuard {
    fn drop_inner(&mut self) {
        if !self.disarmed {
            let mut mods = MODULES.lock_irqsave();
            let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
            let mut di: usize = 0;
            while di < self.deps.len()
                invariant
                    di <= self.deps@.len(),
                decreases self.deps@.len() - di,
            {
                let d = self.deps[di].as_str();
                let mut mi: usize = 0;
                while mi < mods_mut.len()
                    invariant
                        mi <= mods_mut@.len(),
                    decreases mods_mut@.len() - mi,
                {
                    if str_eq(mods_mut[mi].name.as_str(), d) {
                        let _ = mods_mut[mi].lifecycle.try_put();
                    }
                    mi += 1;
                }
                di += 1;
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for DepGuard {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

struct PageGuard {
    base: u64,
    order: usize,
    ro_end: usize,
    wx_applied: bool,
    disarmed: bool,
}

impl PageGuard {
    fn drop_inner(&mut self) {
        if !self.disarmed {
            if self.wx_applied {
                protect_mod_wx(self.base, 0, self.ro_end, true);
            }
            crate::memory::free_pages(self.base, self.order);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for PageGuard {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

exec static MOD_CLASS: LockClass = LockClass::new("modules");
exec static MODULES: SpinLock<Vec<LoadedModule>> = SpinLock::new(&MOD_CLASS, Vec::new());

exec static HOOK_CLASS: LockClass = LockClass::new("mod_hooks");
exec static CRYPTO_AF_ALG_HOOK: SpinLock<Option<&'static dyn CryptoAfAlgHook>> = SpinLock::new(&HOOK_CLASS, None);
exec static NETLINK_CRYPTO_HOOK: SpinLock<Option<&'static dyn NetlinkCryptoHook>> = SpinLock::new(&HOOK_CLASS, None);

pub fn set_crypto_af_alg_hook(h: &'static dyn CryptoAfAlgHook) {
    *CRYPTO_AF_ALG_HOOK.lock_irqsave() = Some(h);
}

pub fn set_netlink_crypto_hook(h: &'static dyn NetlinkCryptoHook) {
    *NETLINK_CRYPTO_HOOK.lock_irqsave() = Some(h);
}

#[allow(dead_code)]
pub fn dispatch_netlink_crypto(msg: &[u8]) -> Option<Result<Vec<u8>, i32>> {
    let h = {
        let g = NETLINK_CRYPTO_HOOK.lock_irqsave();
        *g
    };
    match h {
        Some(f) => Some(f.call(msg)),
        None => None,
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ArchExecOp<'a> {
    KunitFaultProbeAddrs,
    KunitFaultProbe,
    KunitCallStubAdd,
    KunitFnAddr,
    TraceKsymAddr,
    TraceReadFpPair,
    BpfJitCall,
    BpfTrampolineAddr,
    BpfSlicePtr,
    BpfMemReadBytes,
    BpfMemWriteBytes,
    BpfMemCas,
    BpfCellAddr(&'a sync::hooks::AtomicU64Cell),
    KexecTrampolineCopy,
}

/// Consolidated dynamic-execution / hardware fault-probe TCB boundary.
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn arch_exec_op(
    op: ArchExecOp,
    a: u64,
    b: u64,
    c: u64,
    rw: &mut [u8],
    ro: &[u8],
) -> (res: (u64, u64))
    ensures
        final(rw)@.len() == old(rw)@.len(),
{
    // SAFETY: Caller has validated W^X/I-cache/bounds or kunit/trace/bpf invariants.
    unsafe {
        match op {
            ArchExecOp::KunitFaultProbeAddrs => {
                extern "C" {
                    fn __kunit_fault_probe(p: *const u64) -> u64;
                    fn __kunit_fault_fixup();
                }
                (
                    __kunit_fault_probe as usize as u64,
                    __kunit_fault_fixup as usize as u64,
                )
            }
            ArchExecOp::KunitFaultProbe => {
                extern "C" {
                    fn __kunit_fault_probe(p: *const u64) -> u64;
                }
                (__kunit_fault_probe(a as *const u64), 0)
            }
            ArchExecOp::KunitCallStubAdd => {
                let f: fn(i32, i32) -> i32 = core::mem::transmute(a as usize);
                (f(b as i64 as i32, c as i64 as i32) as i64 as u64, 0)
            }
            ArchExecOp::KunitFnAddr => {
                let addr = match a {
                    0 => crate::kunit::add_real as usize as u64,
                    1 => crate::kunit::add_stub as usize as u64,
                    2 => crate::kunit::run_case as usize as u64,
                    3 => crate::kunit::emit_test_warn as usize as u64,
                    _ => 0,
                };
                (addr, 0)
            }
            ArchExecOp::TraceKsymAddr => {
                let addr = match a {
                    0 => crate::syscall::dispatch as usize as u64,
                    1 => crate::syscall_fs::sys_openat2 as usize as u64,
                    2 => crate::syscall_fs::sys_openat as usize as u64,
                    3 => crate::syscall_fs::sys_read as usize as u64,
                    4 => crate::syscall_fs::sys_write as usize as u64,
                    5 => crate::syscall_fs::stat_of_file as usize as u64,
                    6 => crate::syscall_fs::lookup_at as usize as u64,
                    7 => crate::syscall_fs::sys_getdents64 as usize as u64,
                    8 => crate::sched::schedule as usize as u64,
                    9 => crate::sched::tick as usize as u64,
                    10 => crate::signal::do_signal as usize as u64,
                    11 => crate::signal::send_process_info as usize as u64,
                    12 => crate::time::timer_interrupt as usize as u64,
                    13 => crate::time::sleep_ns as usize as u64,
                    14 => crate::bpf::sys_bpf as usize as u64,
                    15 => crate::bpf::run_prog as usize as u64,
                    16 => crate::anon::sys_perf_event_open as usize as u64,
                    17 => crate::anon::sys_epoll_pwait as usize as u64,
                    18 => crate::trace::emit_trace_event as usize as u64,
                    19 => crate::trace::on_func as usize as u64,
                    20 => crate::usermm::process_oom_score as usize as u64,
                    _ => 0,
                };
                (addr, 0)
            }
            ArchExecOp::TraceReadFpPair => {
                let p = a as *const u64;
                (p.read(), p.add(1).read())
            }
            ArchExecOp::BpfJitCall => {
                let f: extern "C" fn(*mut u8, usize, usize) -> u64 =
                    core::mem::transmute(a as usize);
                (f(rw.as_mut_ptr(), b as usize, c as usize), 0)
            }
            ArchExecOp::BpfTrampolineAddr => {
                (crate::bpf::jit_helper_trampoline as usize as u64, 0)
            }
            ArchExecOp::BpfSlicePtr => {
                (ro.as_ptr() as usize as u64, rw.as_mut_ptr() as usize as u64)
            }
            ArchExecOp::BpfMemReadBytes => {
                if !rw.is_empty() && a != 0 {
                    core::ptr::copy_nonoverlapping(a as *const u8, rw.as_mut_ptr(), rw.len());
                }
                (0, 0)
            }
            ArchExecOp::BpfMemWriteBytes => {
                if !ro.is_empty() && a != 0 {
                    core::ptr::copy_nonoverlapping(ro.as_ptr(), a as *mut u8, ro.len());
                }
                (0, 0)
            }
            ArchExecOp::BpfCellAddr(cell) => (cell as *const _ as usize as u64, 0),
            // b: old value; c: new value; rw.len(): the width
            ArchExecOp::BpfMemCas => {
                use core::sync::atomic::{AtomicU32, AtomicU64, Ordering::{AcqRel, Acquire}};
                if rw.len() == 4 {
                    let r = (*(a as *const AtomicU32)).compare_exchange(b as u32, c as u32, AcqRel, Acquire);
                    (match r { Ok(v) | Err(v) => v as u64 }, 0)
                } else {
                    let r = (*(a as *const AtomicU64)).compare_exchange(b, c, AcqRel, Acquire);
                    (match r { Ok(v) | Err(v) => v }, 0)
                }
            }
            ArchExecOp::KexecTrampolineCopy => {
                extern "C" {
                    static kexec_trampoline_start: u8;
                    static kexec_trampoline_end: u8;
                }
                let start = &kexec_trampoline_start as *const u8 as usize;
                let end = &kexec_trampoline_end as *const u8 as usize;
                let len = end.saturating_sub(start);
                let take = if len < rw.len() { len } else { rw.len() };
                if take > 0 {
                    core::ptr::copy_nonoverlapping(start as *const u8, rw.as_mut_ptr(), take);
                }
                (len as u64, take as u64)
            }
        }
    }
}

fn ksym_lookup(name: &str) -> Option<u64> {
    let mods = MODULES.lock_irqsave();
    let mods_ref: &Vec<LoadedModule> = &*mods;
    let mut mi: usize = 0;
    while mi < mods_ref.len()
        invariant
            mi <= mods_ref@.len(),
        decreases mods_ref@.len() - mi,
    {
        let exports = &mods_ref[mi].exports;
        let mut ei: usize = 0;
        while ei < exports.len()
            invariant
                ei <= exports@.len(),
            decreases exports@.len() - ei,
        {
            if str_eq(exports[ei].0.as_str(), name) {
                return Some(exports[ei].1);
            }
            ei += 1;
        }
        mi += 1;
    }
    None
}

// ---- ELF64 Loader & Relocator ----------------------------------------------------------

fn protect_mod_wx_zone(
    z: &mut mm::buddy::Zone,
    base: u64,
    rx_end: usize,
    ro_end: usize,
    restore: bool,
)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut pt = crate::highmap::kernel_tables();
    if restore {
        let _ = pt.protect(z, base, ro_end as u64, crate::highmap::kernel_data_attrs());
    } else {
        if rx_end > 0 {
            let _ = pt.protect(z, base, rx_end as u64, crate::highmap::kernel_text_attrs());
        }
        if ro_end > rx_end {
            let _ = pt.protect(
                z,
                base.wrapping_add(rx_end as u64),
                (ro_end - rx_end) as u64,
                crate::highmap::kernel_rodata_attrs(),
            );
        }
    }
}

fn protect_mod_wx(base: u64, rx_end: usize, ro_end: usize, restore: bool) {
    if base == 0 || ro_end == 0 {
        return;
    }
    crate::memory::with_zone!(|z| protect_mod_wx_zone(z, base, rx_end, ro_end, restore));
    crate::highmap::tlbi_vmalle1is();
}

fn clone_string_vec(v: &Vec<String>) -> (res: Vec<String>) {
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
        decreases v@.len() - i,
    {
        out.push(String::from(v[i].as_str()));
        i += 1;
    }
    out
}

fn normalize_mod_name(b: &[u8]) -> (res: String) {
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
        decreases b@.len() - i,
    {
        out.push(if b[i] == b'-' { b'_' } else { b[i] });
        i += 1;
    }
    match bytes_to_utf8_string(out) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

fn find_byte(b: &[u8], ch: u8) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < b@.len(),
{
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == ch {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn mod_find_by_name(mods: &Vec<LoadedModule>, name: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < mods@.len(),
{
    let mut i: usize = 0;
    while i < mods.len()
        invariant
            i <= mods@.len(),
        decreases mods@.len() - i,
    {
        if str_eq(mods[i].name.as_str(), name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn mod_param_find(params: &Vec<ModParam>, name: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < params@.len(),
{
    let mut i: usize = 0;
    while i < params.len()
        invariant
            i <= params@.len(),
        decreases params@.len() - i,
    {
        if str_eq(params[i].name.as_str(), name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn vec_has_str(v: &Vec<String>, s: &str) -> (ok: bool) {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
        decreases v@.len() - i,
    {
        if str_eq(v[i].as_str(), s) {
            return true;
        }
        i += 1;
    }
    false
}

fn read_u16_le_slice(b: &[u8], off: usize) -> (res: Result<u16, i32>) {
    if off > b.len() || b.len() - off < 2 {
        return Err(ENOEXEC);
    }
    Ok(u16_from_le([b[off], b[off + 1]]))
}

fn read_u32_le_vec(mem: &Vec<u8>, off: usize) -> (res: Result<u32, i32>) {
    if off > mem.len() || mem.len() - off < 4 {
        return Err(ENOEXEC);
    }
    Ok(u32_from_le([mem[off], mem[off + 1], mem[off + 2], mem[off + 3]]))
}

fn read_u64_le_slice(b: &[u8], off: usize) -> (res: Result<u64, i32>) {
    if off > b.len() || b.len() - off < 8 {
        return Err(ENOEXEC);
    }
    Ok(u64_from_le([
        b[off],
        b[off + 1],
        b[off + 2],
        b[off + 3],
        b[off + 4],
        b[off + 5],
        b[off + 6],
        b[off + 7],
    ]))
}

fn write_bytes_vec(mem: &mut Vec<u8>, off: usize, src: &[u8]) -> (res: Result<(), i32>)
    ensures
        final(mem)@.len() == old(mem)@.len(),
{
    let mlen = mem.len();
    if off > mlen || mlen - off < src.len() {
        return Err(ENOEXEC);
    }
    let mut i: usize = 0;
    while i < src.len()
        invariant
            i <= src@.len(),
            off <= mlen,
            mlen == mem@.len(),
            mlen == old(mem)@.len(),
            mlen - off >= src@.len(),
        decreases src@.len() - i,
    {
        vec_set(mem, off + i, src[i]);
        i += 1;
    }
    Ok(())
}

fn write_u16_le_vec(mem: &mut Vec<u8>, off: usize, v: u16) -> (res: Result<(), i32>)
    ensures
        final(mem)@.len() == old(mem)@.len(),
{
    let b = u16_to_le(v);
    write_bytes_vec(mem, off, &b)
}

fn write_u32_le_vec(mem: &mut Vec<u8>, off: usize, v: u32) -> (res: Result<(), i32>)
    ensures
        final(mem)@.len() == old(mem)@.len(),
{
    let b = u32_to_le(v);
    write_bytes_vec(mem, off, &b)
}

fn write_u64_le_vec(mem: &mut Vec<u8>, off: usize, v: u64) -> (res: Result<(), i32>)
    ensures
        final(mem)@.len() == old(mem)@.len(),
{
    let b = u64_to_le(v);
    write_bytes_vec(mem, off, &b)
}

fn resolve_mod_sym(
    syms: &Vec<Sym>,
    common_off: &Vec<Option<usize>>,
    sec_va: &Vec<u64>,
    strtab: &[u8],
    shnum: usize,
    base: u64,
    common_base_off: usize,
    idx: usize,
    resolved_undefs: &mut Vec<Option<u64>>,
) -> (res: Result<u64, i32>) {
    if idx >= syms.len() || idx >= common_off.len() || idx >= resolved_undefs.len() || sec_va.len() != shnum {
        return Err(ENOEXEC);
    }
    let sym = &syms[idx];
    if sym.shndx == SHN_ABS {
        return Ok(sym.value);
    }
    if sym.shndx == SHN_COMMON {
        match common_off[idx] {
            Some(off) => return Ok(base.wrapping_add(common_base_off as u64).wrapping_add(off as u64)),
            None => return Err(ENOEXEC),
        }
    }
    if sym.shndx == SHN_UNDEF {
        if let Some(a) = resolved_undefs[idx] {
            return Ok(a);
        }
        let (ns, ne) = cstr_byte_span(strtab, sym.name_off as usize);
        if ns > ne || ne > strtab.len() {
            return Err(ENOEXEC);
        }
        let name_s = match bytes_slice_to_utf8_string(&strtab[ns..ne]) {
            Ok(s) => s,
            Err(_) => String::new(),
        };
        if name_s.is_empty() {
            return Ok(0);
        }
        let a = match ksym_lookup(name_s.as_str()) {
            Some(addr) => addr,
            None => return Err(ENOENT),
        };
        vec_set(resolved_undefs, idx, Some(a));
        return Ok(a);
    }
    match resolve_section_sym_va(sec_va.as_slice(), shnum, sym.shndx, sym.value) {
        Some(va) => Ok(va),
        None => Err(ENOEXEC),
    }
}

fn emit_mod_plt(
    base: u64,
    target: u64,
    plt_off: &mut usize,
    plt_end_off: usize,
    plt_cache: &mut Vec<(u64, u64)>,
    mem: &mut Vec<u8>,
) -> (res: Result<u64, i32>)
    ensures
        final(mem)@.len() == old(mem)@.len(),
{
    let mut ci: usize = 0;
    while ci < plt_cache.len()
        invariant
            ci <= plt_cache@.len(),
        decreases plt_cache@.len() - ci,
    {
        if plt_cache[ci].0 == target {
            return Ok(plt_cache[ci].1);
        }
        ci += 1;
    }
    let next_off_u64 = match can_alloc_plt_slot(*plt_off as u64, plt_end_off as u64) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let next_off = next_off_u64 as usize;
    if next_off > mem.len() || *plt_off > mem.len() || mem.len() - *plt_off < 16 {
        return Err(ENOMEM);
    }
    let v = base.wrapping_add(*plt_off as u64);
    let (w0, w1, w2) = plt_veneer_words(target);
    let cur = *plt_off;
    write_u32_le_vec(mem, cur, w0)?;
    write_u32_le_vec(mem, cur + 4, w1)?;
    write_u64_le_vec(mem, cur + 8, w2)?;
    *plt_off = next_off;
    plt_cache.push((target, v));
    Ok(v)
}

fn push_with_nl(s: &str) -> (res: String) {
    let mut out = String::from(s);
    out.push('\n');
    out
}

fn fmt_mod_entry_path(mname: &str, leaf: &str) -> (res: String) {
    let mut out = String::from("module/");
    out.push_str(mname);
    out.push('/');
    out.push_str(leaf);
    out
}

fn fmt_mod_param_path(mname: &str, pname: &str) -> (res: String) {
    let mut out = String::from("module/");
    out.push_str(mname);
    out.push_str("/parameters/");
    out.push_str(pname);
    out
}

fn fmt_u64_nl(v: u64) -> (res: String) {
    let mut out = String::new();
    push_dec_u64(&mut out, v);
    out.push('\n');
    out
}

fn load_module(blob: &[u8], uargs: &str) -> (res: Result<(), i32>) {
    let ehdr = match validate_ehdr(blob) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    let shnum = ehdr.shnum;
    proof {
        assert(is_pow2(8usize)) by (bit_vector);
        assert(is_pow2(16usize)) by (bit_vector);
        assert(is_pow2(4096usize)) by (bit_vector);
        assert(is_pow2(65536usize)) by (bit_vector);
    }

    let mut shs: Vec<Shdr> = Vec::new();
    let mut si: usize = 0;
    while si < shnum
        invariant
            si <= shnum,
            shnum == ehdr.shnum,
            ehdr.wf(blob@.len()),
            shs@.len() == si,
            forall|k: int| 0 <= k < shs@.len() ==> is_pow2((#[trigger] shs@[k]).align),
        decreases shnum - si,
    {
        let sh = match parse_shdr(blob, &ehdr, si) {
            Some(v) => v,
            None => return Err(ENOEXEC),
        };
        shs.push(sh);
        si += 1;
    }

    if ehdr.shstrndx >= shs.len() {
        return Err(ENOEXEC);
    }
    let (shstr_s, shstr_e) = match shdr_file_span(&shs[ehdr.shstrndx], blob.len()) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    if shstr_s > shstr_e || shstr_e > blob.len() {
        return Err(ENOEXEC);
    }
    let shstr = &blob[shstr_s..shstr_e];
    let mut mod_name: Option<String> = None;
    let mut vm_str = String::new();
    let mut mod_version: Option<String> = None;
    let mut mod_srcversion: Option<String> = None;
    let mut deps: Vec<String> = Vec::new();

    let mut shi: usize = 0;
    while shi < shs.len()
        invariant
            shi <= shs@.len(),
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        let (ns, ne) = cstr_byte_span(shstr, sh.name_off as usize);
        if ns <= ne && ne <= shstr.len() && bytes_eq(&shstr[ns..ne], b".modinfo") {
            if let Some((s, e)) = shdr_file_span(sh, blob.len()) {
                if s <= e && e <= blob.len() {
                    let mi = &blob[s..e];
                    if mod_name.is_none() {
                        if let Some((vs, ve)) = modinfo_find_tag_value(mi, b"name=") {
                            if vs <= ve && ve <= mi.len() && is_valid_utf8(&mi[vs..ve]) && vs < ve {
                                mod_name = Some(normalize_mod_name(&mi[vs..ve]));
                            }
                        }
                    }
                    if vm_str.is_empty() {
                        if let Some((vs, ve)) = modinfo_find_tag_value(mi, b"vermagic=") {
                            if vs <= ve && ve <= mi.len() {
                                if let Ok(st) = bytes_slice_to_utf8_string(&mi[vs..ve]) {
                                    let mut tmp = String::from("vermagic=");
                                    tmp.push_str(st.as_str());
                                    vm_str = tmp;
                                }
                            }
                        }
                    }
                    if mod_version.is_none() {
                        if let Some((vs, ve)) = modinfo_find_tag_value(mi, b"version=") {
                            if vs < ve && ve <= mi.len() {
                                if let Ok(st) = bytes_slice_to_utf8_string(&mi[vs..ve]) {
                                    mod_version = Some(st);
                                }
                            }
                        }
                    }
                    if mod_srcversion.is_none() {
                        if let Some((vs, ve)) = modinfo_find_tag_value(mi, b"srcversion=") {
                            if vs < ve && ve <= mi.len() {
                                if let Ok(st) = bytes_slice_to_utf8_string(&mi[vs..ve]) {
                                    mod_srcversion = Some(st);
                                }
                            }
                        }
                    }
                    if deps.is_empty() {
                        if let Some((vs, ve)) = modinfo_find_tag_value(mi, b"depends=") {
                            if vs <= ve && ve <= mi.len() && is_valid_utf8(&mi[vs..ve]) {
                                let db = &mi[vs..ve];
                                let mut start: usize = 0;
                                while start <= db.len()
                                    invariant
                                        start <= db@.len() + 1,
                                    decreases db@.len() + 1 - start,
                                {
                                    let mut end = start;
                                    while end < db.len() && db[end] != b','
                                        invariant
                                            start <= end <= db@.len(),
                                        decreases db@.len() - end,
                                    {
                                        end += 1;
                                    }
                                    let part = bytes_trim(&db[start..end]);
                                    if !part.is_empty() {
                                        deps.push(normalize_mod_name(part));
                                    }
                                    if end >= db.len() {
                                        break;
                                    }
                                    start = end + 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        shi += 1;
    }

    let mod_name = match mod_name {
        Some(n) => n,
        None => String::from("mod"),
    };
    if !vermagic_matches(vm_str.as_str().as_bytes(), crate::BASE_UTS_RELEASE.as_bytes(), crate::UTS_RELEASE.as_bytes()) {
        let vb = vm_str.as_str().as_bytes();
        let got_b = if bytes_starts_with(vb, b"vermagic=") && vb.len() >= 9 {
            &vb[9..]
        } else {
            vb
        };
        let mut kl = crate::console::KLine::new();
        kl.push_str(mod_name.as_str());
        kl.push_str(": version magic '");
        if let Ok(gs) = bytes_slice_to_utf8_string(got_b) {
            kl.push_str(gs.as_str());
        }
        kl.push_str("' should be '");
        kl.push_str(crate::UTS_RELEASE);
        kl.push_str("'");
        kl.print_line();
        return Err(ENOEXEC);
    }

    let mut sym_idx_opt: Option<usize> = None;
    shi = 0;
    while shi < shs.len()
        invariant
            shi <= shs@.len(),
            sym_idx_opt.is_some() ==> sym_idx_opt.unwrap() < shs@.len(),
        decreases shs@.len() - shi,
    {
        if shs[shi].sh_type == SHT_SYMTAB {
            sym_idx_opt = Some(shi);
            break;
        }
        shi += 1;
    }
    let sym_idx = match sym_idx_opt {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    let str_idx = shs[sym_idx].link;
    if str_idx >= shnum || str_idx >= shs.len() || shs[str_idx].sh_type != SHT_STRTAB {
        return Err(ENOEXEC);
    }
    let (sym_s, sym_e) = match shdr_file_span(&shs[sym_idx], blob.len()) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    let (str_s, str_e) = match shdr_file_span(&shs[str_idx], blob.len()) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    if sym_s > sym_e || sym_e > blob.len() || str_s > str_e || str_e > blob.len() {
        return Err(ENOEXEC);
    }
    let symtab_bytes = &blob[sym_s..sym_e];
    let strtab = &blob[str_s..str_e];
    let nsyms = symtab_count(symtab_bytes.len());
    let mut syms: Vec<Sym> = Vec::new();
    let mut common_off: Vec<Option<usize>> = Vec::new();
    let mut common_size: usize = 0;
    let mut symi: usize = 0;
    while symi < nsyms
        invariant
            symi <= nsyms,
            nsyms * 24 <= symtab_bytes@.len(),
            is_pow2(8usize),
            is_pow2(65536usize),
        decreases nsyms - symi,
    {
        proof {
            assert((symi + 1) * 24 <= symtab_bytes@.len()) by (nonlinear_arith)
                requires
                    symi < nsyms,
                    nsyms * 24 <= symtab_bytes@.len();
        }
        let (sym, sz) = parse_sym(symtab_bytes, symi);
        if sym.shndx == SHN_COMMON {
            let align = match norm_align(sym.value, 8, 65536) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            common_size = match align_up_checked(common_size, align) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            common_off.push(Some(common_size));
            let add_sz = if sz > 8 { sz } else { 8 };
            common_size = match common_size.checked_add(add_sz) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
        } else {
            common_off.push(None);
        }
        syms.push(sym);
        symi += 1;
    }

    shi = 0;
    while shi < shs.len()
        invariant
            shi <= shs@.len(),
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.sh_type == SHT_RELA && sh.info < shnum && sh.info < shs.len() && (shs[sh.info].flags & SHF_ALLOC != 0) {
            let tgt_size = shs[sh.info].size;
            let (rs, re) = match shdr_file_span(sh, blob.len()) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            if rs > re || re > blob.len() {
                return Err(ENOEXEC);
            }
            let mut roff = rs;
            while re - roff >= 24
                invariant
                    rs <= roff <= re <= blob@.len(),
                decreases re - roff,
            {
                let re_ent = parse_rela_entry(&blob[roff..roff + 24]);
                if !reloc_in_bounds(re_ent.r_off, tgt_size, re_ent.r_type) {
                    return Err(ENOEXEC);
                }
                roff += 24;
            }
        }
        shi += 1;
    }

    // Acquire dependency refcounts cleanly; roll back on error.
    let mut held_deps: Vec<String> = Vec::new();
    {
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        if mod_find_by_name(mods_mut, mod_name.as_str()).is_some() {
            return Err(EEXIST);
        }
        let mut di: usize = 0;
        while di < deps.len()
            invariant
                di <= deps@.len(),
            decreases deps@.len() - di,
        {
            let dep_s = deps[di].as_str();
            let mut got = false;
            if let Some(d_idx) = mod_find_by_name(mods_mut, dep_s) {
                if mods_mut[d_idx].lifecycle.try_get() {
                    held_deps.push(String::from(dep_s));
                    got = true;
                }
            }
            if !got {
                let mut hi: usize = 0;
                while hi < held_deps.len()
                    invariant
                        hi <= held_deps@.len(),
                    decreases held_deps@.len() - hi,
                {
                    if let Some(h_idx) = mod_find_by_name(mods_mut, held_deps[hi].as_str()) {
                        let _ = mods_mut[h_idx].lifecycle.try_put();
                    }
                    hi += 1;
                }
                return Err(ENOENT);
            }
            di += 1;
        }
    }
    let mut dep_guard = DepGuard { deps: clone_string_vec(&held_deps), disarmed: false };

    let is_d3 = is_d3_builtin_mod_name(mod_name.as_str().as_bytes());
    if is_d3 {
        let mut total_sz: usize = 0;
        shi = 0;
        while shi < shs.len()
            invariant
                shi <= shs@.len(),
                forall|k: int| 0 <= k < shs@.len() ==> is_pow2((#[trigger] shs@[k]).align),
            decreases shs@.len() - shi,
        {
            let sh = &shs[shi];
            if sh.flags & SHF_ALLOC != 0 {
                total_sz = match align_up_checked(total_sz, sh.align) {
                    Some(v) => v,
                    None => return Err(ENOEXEC),
                };
                total_sz = match total_sz.checked_add(sh.size) {
                    Some(v) => v,
                    None => return Err(ENOEXEC),
                };
            }
            shi += 1;
        }
        let mut params: Vec<ModParam> = Vec::new();
        let mut u_pos: usize = 0;
        let ub = uargs.as_bytes();
        while u_pos < ub.len()
            invariant
                u_pos <= ub@.len(),
            decreases ub@.len() - u_pos,
        {
            match parse_uargs_next(ub, u_pos) {
                Some(((ks, ke), vo, np)) => {
                    if ks <= ke && ke <= ub.len() {
                        let k_s = match bytes_slice_to_utf8_string(&ub[ks..ke]) {
                            Ok(s) => s,
                            Err(_) => String::new(),
                        };
                        let v_s = match vo {
                            Some((vs, ve)) => {
                                if vs <= ve && ve <= ub.len() {
                                    match bytes_slice_to_utf8_string(&ub[vs..ve]) {
                                        Ok(s) => s,
                                        Err(_) => String::new(),
                                    }
                                } else {
                                    String::new()
                                }
                            }
                            None => String::from("Y"),
                        };
                        if !k_s.is_empty() {
                            params.push(ModParam {
                                name: k_s,
                                kind: ParamKind::Charp,
                                mode: 0o644,
                                arg_off: 0,
                                value: v_s,
                            });
                        }
                    }
                    if np <= u_pos {
                        break;
                    }
                    u_pos = np;
                }
                None => break,
            }
        }
        if mod_find_by_name(&*MODULES.lock_irqsave(), mod_name.as_str()).is_some() {
            return Err(EEXIST);
        }
        let mn = mod_name.as_str();
        if str_eq(mn, "tunnel4") {
            crate::net::ip::set_tunnel_handler_active(4, true);
        } else if str_eq(mn, "sit") {
            crate::net::ip::set_tunnel_handler_active(41, true);
        } else if str_eq(mn, "af_alg") || str_eq(mn, "algif_rng") {
            let h = {
                let g = CRYPTO_AF_ALG_HOOK.lock_irqsave();
                *g
            };
            if let Some(h) = h {
                h.call(mn, true);
            }
        }
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        if mod_find_by_name(mods_mut, mod_name.as_str()).is_some() {
            return Err(EEXIST);
        }
        let mut lm = LoadedModule {
            name: mod_name,
            base: 0,
            order: 0,
            size: if total_sz > 4096 { total_sz } else { 4096 },
            rx_end: 0,
            ro_end: 0,
            d3_builtin: true,
            deps: held_deps,
            version: mod_version,
            srcversion: mod_srcversion,
            params,
            cleanup_fn: None,
            exports: Vec::new(),
            lifecycle: ModuleLifecycle::new_coming(),
        };
        let _ = lm.lifecycle.transition_live();
        mods_mut.push(lm);
        dep_guard.disarmed = true;
        return Ok(());
    }

    // Group SHF_ALLOC sections into 4K-aligned W^X bands:
    // Band 1: Text (SHF_EXECINSTR) + PLT -> rx_end (RX)
    // Band 2: Rodata (!(WRITE|EXECINSTR)) -> ro_end (RO-NX)
    // Band 3: Data (SHF_WRITE) + SHN_COMMON -> total_bytes (RW-NX)
    let mut sec_off: Vec<usize> = Vec::new();
    let mut sec_va: Vec<u64> = Vec::new();
    let mut zi: usize = 0;
    while zi < shnum
        invariant
            zi <= shnum,
            sec_off@.len() == zi,
            sec_va@.len() == zi,
        decreases shnum - zi,
    {
        sec_off.push(0usize);
        sec_va.push(0u64);
        zi += 1;
    }

    let mut cursor: usize = 0;
    let mut max_plt_entries: usize = 8;
    shi = 0;
    while shi < shs.len()
        invariant
            shi <= shs@.len(),
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.sh_type == SHT_RELA && sh.info < shnum && sh.info < shs.len() && (shs[sh.info].flags & SHF_ALLOC != 0) {
            max_plt_entries = match max_plt_entries.checked_add(sh.size / 24) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
        }
        shi += 1;
    }

    shi = 0;
    while shi < shs.len() && shi < sec_off.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            forall|k: int| 0 <= k < shs@.len() ==> is_pow2((#[trigger] shs@[k]).align),
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.flags & SHF_ALLOC != 0 && matches!(classify_mod_section(sh.flags), ModSecKind::Text) {
            cursor = match align_up_checked(cursor, sh.align) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            vec_set(&mut sec_off, shi, cursor);
            cursor = match cursor.checked_add(sh.size) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
        }
        shi += 1;
    }

    let plt_start_off = match align_up_checked(cursor, 16) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    let plt_bytes = match max_plt_entries.checked_mul(16) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    cursor = match plt_start_off.checked_add(plt_bytes) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let rx_end = match align_up_checked(cursor, 4096) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    cursor = rx_end;
    let mut has_ro = false;
    shi = 0;
    while shi < shs.len() && shi < sec_off.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            forall|k: int| 0 <= k < shs@.len() ==> is_pow2((#[trigger] shs@[k]).align),
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.flags & SHF_ALLOC != 0 && matches!(classify_mod_section(sh.flags), ModSecKind::Rodata) {
            has_ro = true;
            cursor = match align_up_checked(cursor, sh.align) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            vec_set(&mut sec_off, shi, cursor);
            cursor = match cursor.checked_add(sh.size) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
        }
        shi += 1;
    }
    let ro_end = if has_ro {
        match align_up_checked(cursor, 4096) {
            Some(v) => v,
            None => return Err(ENOMEM),
        }
    } else {
        rx_end
    };
    cursor = ro_end;
    shi = 0;
    while shi < shs.len() && shi < sec_off.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            forall|k: int| 0 <= k < shs@.len() ==> is_pow2((#[trigger] shs@[k]).align),
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.flags & SHF_ALLOC != 0 && matches!(classify_mod_section(sh.flags), ModSecKind::Data) {
            cursor = match align_up_checked(cursor, sh.align) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            vec_set(&mut sec_off, shi, cursor);
            cursor = match cursor.checked_add(sh.size) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
        }
        shi += 1;
    }
    let common_base_off = match align_up_checked(cursor, 16) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    cursor = match common_base_off.checked_add(common_size) {
        Some(v) => v,
        None => return Err(ENOEXEC),
    };
    let min_cursor = if cursor > 4096 { cursor } else { 4096 };
    let total_bytes = match align_up_checked(min_cursor, 4096) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let (order, blk_bytes) = match compute_mod_order(total_bytes) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let base = match crate::memory::alloc_pages(order) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };

    let mut guard = PageGuard { base, order, ro_end, wx_applied: false, disarmed: false };

    shi = 0;
    while shi < shs.len() && shi < sec_off.len() && shi < sec_va.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            sec_va@.len() == shnum,
        decreases shs@.len() - shi,
    {
        if shs[shi].flags & SHF_ALLOC != 0 {
            let va = match base.checked_add(sec_off[shi] as u64) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            vec_set(&mut sec_va, shi, va);
        }
        shi += 1;
    }

    let mut plt_off = plt_start_off;
    let plt_end_off = plt_start_off.saturating_add(plt_bytes);
    let mut plt_cache: Vec<(u64, u64)> = Vec::new();
    let mut resolved_undefs: Vec<Option<u64>> = Vec::new();
    let mut ri: usize = 0;
    while ri < nsyms
        invariant
            ri <= nsyms,
        decreases nsyms - ri,
    {
        resolved_undefs.push(None);
        ri += 1;
    }

    let mut parsed_params: Vec<ModParam> = Vec::new();
    let mut image_mem = vec_zeroed(blk_bytes);
    let _image_mem_len = image_mem.len();

    shi = 0;
    while shi < shs.len() && shi < sec_off.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            image_mem@.len() == _image_mem_len,
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.flags & SHF_ALLOC != 0 && sh.sh_type != SHT_NOBITS && sh.size > 0 {
            let (s, e) = match shdr_file_span(sh, blob.len()) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            let dst = sec_off[shi];
            let end_dst = match dst.checked_add(sh.size) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            if end_dst > image_mem.len() || s > e || e > blob.len() || e - s != sh.size {
                return Err(ENOEXEC);
            }
            write_bytes_vec(&mut image_mem, dst, &blob[s..e])?;
        }
        shi += 1;
    }

    shi = 0;
    while shi < shs.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            sec_va@.len() == shnum,
            image_mem@.len() == _image_mem_len,
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        if sh.sh_type == SHT_RELA && sh.info < shnum && sh.info < shs.len()
            && sh.info < sec_va.len() && sh.info < sec_off.len()
            && (shs[sh.info].flags & SHF_ALLOC != 0)
        {
            let tgt_sec = sh.info;
            let tgt_va = sec_va[tgt_sec];
            let tgt_off_base = sec_off[tgt_sec];
            let tgt_size = shs[tgt_sec].size;
            let (rs, re) = match shdr_file_span(sh, blob.len()) {
                Some(v) => v,
                None => return Err(ENOEXEC),
            };
            if rs > re || re > blob.len() {
                return Err(ENOEXEC);
            }
            let mut roff = rs;
            while re - roff >= 24
                invariant
                    rs <= roff <= re <= blob@.len(),
                    image_mem@.len() == _image_mem_len,
                decreases re - roff,
            {
                let re_ent = parse_rela_entry(&blob[roff..roff + 24]);
                if !reloc_in_bounds(re_ent.r_off, tgt_size, re_ent.r_type) {
                    return Err(ENOEXEC);
                }
                if re_ent.r_type == R_AARCH64_NONE || re_ent.r_type == R_AARCH64_NULL {
                    roff += 24;
                    continue;
                }
                let off = match tgt_off_base.checked_add(re_ent.r_off) {
                    Some(v) => v,
                    None => return Err(ENOEXEC),
                };
                let p = tgt_va.wrapping_add(re_ent.r_off as u64);
                let s = resolve_mod_sym(
                    &syms,
                    &common_off,
                    &sec_va,
                    strtab,
                    shnum,
                    base,
                    common_base_off,
                    re_ent.sym_i,
                    &mut resolved_undefs,
                )?;
                let sa = add_signed_u64(s, re_ent.r_add);
                if re_ent.r_type == R_AARCH64_ABS64 {
                    write_u64_le_vec(&mut image_mem, off, encode_abs64(sa))?;
                } else if re_ent.r_type == R_AARCH64_ABS32 {
                    write_u32_le_vec(&mut image_mem, off, encode_abs32(sa))?;
                } else if re_ent.r_type == R_AARCH64_ABS16 {
                    let v = match encode_abs16(sa) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u16_le_vec(&mut image_mem, off, v)?;
                } else if re_ent.r_type == R_AARCH64_PREL64 {
                    write_u64_le_vec(&mut image_mem, off, encode_prel64(sa, p))?;
                } else if re_ent.r_type == R_AARCH64_PREL32 {
                    let val = match encode_prel32(sa, p) {
                        Some(v) => v,
                        None => {
                            let v = emit_mod_plt(base, sa, &mut plt_off, plt_end_off, &mut plt_cache, &mut image_mem)?;
                            match encode_prel32(v, p) {
                                Some(w) => w,
                                None => return Err(ENOEXEC),
                            }
                        }
                    };
                    write_bytes_vec(&mut image_mem, off, &i32_to_le(val))?;
                } else if re_ent.r_type == R_AARCH64_PREL16 {
                    let v = match encode_prel16(sa, p) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u16_le_vec(&mut image_mem, off, v)?;
                } else if re_ent.r_type == R_AARCH64_MOVW_UABS_G0
                    || re_ent.r_type == R_AARCH64_MOVW_UABS_G0_NC
                    || re_ent.r_type == R_AARCH64_MOVW_UABS_G1
                    || re_ent.r_type == R_AARCH64_MOVW_UABS_G1_NC
                    || re_ent.r_type == R_AARCH64_MOVW_UABS_G2
                    || re_ent.r_type == R_AARCH64_MOVW_UABS_G2_NC
                    || re_ent.r_type == R_AARCH64_MOVW_UABS_G3
                {
                    let (shft, chk) = if re_ent.r_type == R_AARCH64_MOVW_UABS_G0 {
                        (0u32, true)
                    } else if re_ent.r_type == R_AARCH64_MOVW_UABS_G0_NC {
                        (0u32, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_UABS_G1 {
                        (16u32, true)
                    } else if re_ent.r_type == R_AARCH64_MOVW_UABS_G1_NC {
                        (16u32, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_UABS_G2 {
                        (32u32, true)
                    } else if re_ent.r_type == R_AARCH64_MOVW_UABS_G2_NC {
                        (32u32, false)
                    } else {
                        (48u32, false)
                    };
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_movw_uabs(old, sa, shft, chk) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_MOVW_SABS_G0
                    || re_ent.r_type == R_AARCH64_MOVW_SABS_G1
                    || re_ent.r_type == R_AARCH64_MOVW_SABS_G2
                {
                    let shft = if re_ent.r_type == R_AARCH64_MOVW_SABS_G0 {
                        0u32
                    } else if re_ent.r_type == R_AARCH64_MOVW_SABS_G1 {
                        16u32
                    } else {
                        32u32
                    };
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_movw_sabs(old, sa, shft) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_MOVW_PREL_G0
                    || re_ent.r_type == R_AARCH64_MOVW_PREL_G0_NC
                    || re_ent.r_type == R_AARCH64_MOVW_PREL_G1
                    || re_ent.r_type == R_AARCH64_MOVW_PREL_G1_NC
                    || re_ent.r_type == R_AARCH64_MOVW_PREL_G2
                    || re_ent.r_type == R_AARCH64_MOVW_PREL_G2_NC
                    || re_ent.r_type == R_AARCH64_MOVW_PREL_G3
                {
                    let (shft, movnz, chk) = if re_ent.r_type == R_AARCH64_MOVW_PREL_G0 {
                        (0u32, true, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_PREL_G0_NC {
                        (0u32, false, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_PREL_G1 {
                        (16u32, true, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_PREL_G1_NC {
                        (16u32, false, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_PREL_G2 {
                        (32u32, true, false)
                    } else if re_ent.r_type == R_AARCH64_MOVW_PREL_G2_NC {
                        (32u32, false, false)
                    } else {
                        (48u32, true, false)
                    };
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_movw_prel(old, sa, p, shft, movnz, chk) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_ADR_PREL_PG_HI21 {
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_adrp_pg_hi21(old, sa, p) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_ADR_PREL_PG_HI21_NC {
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = encode_adrp_pg_hi21_nc(old, sa, p);
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_ADR_PREL_LO21 {
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_adr_prel_lo21(old, sa, p) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_ADD_ABS_LO12_NC
                    || re_ent.r_type == R_AARCH64_LDST8_ABS_LO12_NC
                    || re_ent.r_type == R_AARCH64_LDST16_ABS_LO12_NC
                    || re_ent.r_type == R_AARCH64_LDST32_ABS_LO12_NC
                    || re_ent.r_type == R_AARCH64_LDST64_ABS_LO12_NC
                    || re_ent.r_type == R_AARCH64_LDST128_ABS_LO12_NC
                {
                    let shift = match lo12_shift(re_ent.r_type) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    let old = read_u32_le_vec(&image_mem, off)?;
                    write_u32_le_vec(&mut image_mem, off, encode_lo12_nc(old, sa, shift))?;
                } else if re_ent.r_type == R_AARCH64_TSTBR14 {
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_tstbr14(old, sa, p) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_CONDBR19 || re_ent.r_type == R_AARCH64_LD_PREL_LO19 {
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_condbr19(old, sa, p) {
                        Some(v) => v,
                        None => return Err(ENOEXEC),
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else if re_ent.r_type == R_AARCH64_JUMP26 || re_ent.r_type == R_AARCH64_CALL26 {
                    let old = read_u32_le_vec(&image_mem, off)?;
                    let nw = match encode_branch26(old, sa, p) {
                        Some(w) => w,
                        None => {
                            let v = emit_mod_plt(base, sa, &mut plt_off, plt_end_off, &mut plt_cache, &mut image_mem)?;
                            match encode_branch26(old, v, p) {
                                Some(w) => w,
                                None => return Err(ENOEXEC),
                            }
                        }
                    };
                    write_u32_le_vec(&mut image_mem, off, nw)?;
                } else {
                    return Err(ENOEXEC);
                }
                roff += 24;
            }
        }
        shi += 1;
    }

    // Parse __param 40-byte entries and apply uargs before sealing W^X.
    let ops_base: u64 = 0;
    shi = 0;
    while shi < shs.len() && shi < sec_off.len()
        invariant
            shi <= shs@.len(),
            sec_off@.len() == shnum,
            sec_va@.len() == shnum,
            image_mem@.len() == _image_mem_len,
        decreases shs@.len() - shi,
    {
        let sh = &shs[shi];
        let (ns, ne) = cstr_byte_span(shstr, sh.name_off as usize);
        if ns <= ne && ne <= shstr.len() && bytes_eq(&shstr[ns..ne], b"__param") && sh.flags & SHF_ALLOC != 0 {
            let po = sec_off[shi];
            let im_len = image_mem.len();
            if po <= im_len {
                let avail_mem = im_len - po;
                let avail = if sh.size < avail_mem { sh.size } else { avail_mem };
                let mut o: usize = 0;
                while avail - o >= 40
                    invariant
                        o <= avail,
                        avail <= sh.size,
                        avail <= im_len - po,
                        po <= im_len,
                        im_len == image_mem@.len(),
                        im_len == _image_mem_len,
                    decreases avail - o,
                {
                    let ent = &image_mem.as_slice()[po + o..po + o + 40];
                    let n_va = read_u64_le_slice(ent, 0)?;
                    let op_va = read_u64_le_slice(ent, 16)?;
                    let mode = read_u16_le_slice(ent, 24)? & 0o777;
                    let a_va = read_u64_le_slice(ent, 32)?;
                    if n_va >= base && n_va - base < blk_bytes as u64 {
                        let noff = (n_va - base) as usize;
                        let (ps, pe) = cstr_byte_span(image_mem.as_slice(), noff);
                        let pname = if ps <= pe && pe <= image_mem.len() {
                            match bytes_slice_to_utf8_string(&image_mem.as_slice()[ps..pe]) {
                                Ok(s) => s,
                                Err(_) => String::new(),
                            }
                        } else {
                            String::new()
                        };
                        let kind = match op_va.wrapping_sub(ops_base) {
                            0 => ParamKind::Int,
                            1 => ParamKind::Uint,
                            2 => ParamKind::Bool,
                            3 => ParamKind::Ulong,
                            4 => ParamKind::Ullong,
                            5 => ParamKind::Charp,
                            6 => ParamKind::Byte,
                            7 => ParamKind::Short,
                            _ => ParamKind::Int,
                        };
                        let aoff = if a_va >= base && a_va - base < blk_bytes as u64 { (a_va - base) as usize } else { 0 };
                        let ub = uargs.as_bytes();
                        let mut upos: usize = 0;
                        let mut ov_span: Option<(usize, usize, bool)> = None;
                        while upos < ub.len()
                            invariant
                                upos <= ub@.len(),
                                ov_span.is_some() ==> (
                                    ov_span.unwrap().2
                                    || (ov_span.unwrap().0 <= ov_span.unwrap().1 && ov_span.unwrap().1 <= ub@.len())
                                ),
                            decreases ub@.len() - upos,
                        {
                            match parse_uargs_next(ub, upos) {
                                Some(((ks, ke), vo, np)) => {
                                    if ks <= ke && ke <= ub.len() && bytes_eq(&ub[ks..ke], pname.as_str().as_bytes()) {
                                        ov_span = match vo {
                                            Some((vs, ve)) => {
                                                if vs <= ve && ve <= ub.len() {
                                                    Some((vs, ve, false))
                                                } else {
                                                    Some((0, 0, true))
                                                }
                                            }
                                            None => Some((0, 0, true)),
                                        };
                                    }
                                    if np <= upos {
                                        break;
                                    }
                                    upos = np;
                                }
                                None => break,
                            }
                        }
                        if let Some((vs, ve, is_bare)) = ov_span {
                            let ov: &[u8] = if is_bare { b"1" } else { &ub[vs..ve] };
                            if aoff > 0 && aoff <= image_mem.len() && image_mem.len() - aoff >= 8 {
                                if matches!(kind, ParamKind::Int) {
                                    let v = match parse_param_i64(ov) { Some(x) => x, None => return Err(EINVAL) };
                                    #[verifier::truncate]
                                    let v32 = v as i32;
                                    write_bytes_vec(&mut image_mem, aoff, &i32_to_le(v32))?;
                                } else if matches!(kind, ParamKind::Uint) {
                                    let v = match parse_param_u64(ov) { Some(x) => x, None => return Err(EINVAL) };
                                    #[verifier::truncate]
                                    let v32 = v as u32;
                                    write_bytes_vec(&mut image_mem, aoff, &u32_to_le(v32))?;
                                } else if matches!(kind, ParamKind::Bool) {
                                    let v = match parse_param_bool(ov) { Some(x) => x, None => return Err(EINVAL) };
                                    vec_set(&mut image_mem, aoff, if v { 1 } else { 0 });
                                } else if matches!(kind, ParamKind::Ulong | ParamKind::Ullong) {
                                    let v = match parse_param_u64(ov) { Some(x) => x, None => return Err(EINVAL) };
                                    write_bytes_vec(&mut image_mem, aoff, &u64_to_le(v))?;
                                } else if matches!(kind, ParamKind::Byte) {
                                    let v = match parse_param_u64(ov) { Some(x) => x, None => return Err(EINVAL) };
                                    #[verifier::truncate]
                                    let v8 = v as u8;
                                    vec_set(&mut image_mem, aoff, v8);
                                } else if matches!(kind, ParamKind::Short) {
                                    let v = match parse_param_i64(ov) { Some(x) => x, None => return Err(EINVAL) };
                                    #[verifier::truncate]
                                    let v16 = v as i16;
                                    write_bytes_vec(&mut image_mem, aoff, &i16_to_le(v16))?;
                                }
                            }
                        }
                        let mut cur_val = String::new();
                        if aoff > 0 && aoff <= image_mem.len() && image_mem.len() - aoff >= 8 {
                            if matches!(kind, ParamKind::Int) {
                                let v = i32_from_le([image_mem[aoff], image_mem[aoff + 1], image_mem[aoff + 2], image_mem[aoff + 3]]);
                                push_dec_i64(&mut cur_val, v as i64);
                            } else if matches!(kind, ParamKind::Uint) {
                                let v = u32_from_le([image_mem[aoff], image_mem[aoff + 1], image_mem[aoff + 2], image_mem[aoff + 3]]);
                                push_dec_u64(&mut cur_val, v as u64);
                            } else if matches!(kind, ParamKind::Bool) {
                                cur_val = String::from(if image_mem[aoff] != 0 { "Y" } else { "N" });
                            } else if matches!(kind, ParamKind::Ulong | ParamKind::Ullong) {
                                let v = u64_from_le([
                                    image_mem[aoff], image_mem[aoff + 1], image_mem[aoff + 2], image_mem[aoff + 3],
                                    image_mem[aoff + 4], image_mem[aoff + 5], image_mem[aoff + 6], image_mem[aoff + 7],
                                ]);
                                push_dec_u64(&mut cur_val, v);
                            } else if matches!(kind, ParamKind::Byte) {
                                push_dec_u64(&mut cur_val, image_mem[aoff] as u64);
                            } else if matches!(kind, ParamKind::Short) {
                                let v = i16_from_le([image_mem[aoff], image_mem[aoff + 1]]);
                                push_dec_i64(&mut cur_val, v as i64);
                            }
                        }
                        if !pname.is_empty() && mode != 0 {
                            parsed_params.push(ModParam { name: pname, kind, mode, arg_off: aoff, value: cur_val });
                        }
                    }
                    o += 40;
                }
            }
        }
        shi += 1;
    }

    // Foreign binary C `.ko` image execution is disabled in pure-Rust Levia;
    // ELF/relocation/modinfo validation still runs up to this point.
    if base != 0 || rx_end != 0 {
        let _ = ro_end;
        let _ = total_bytes;
        return Err(ENOSYS);
    }
    guard.wx_applied = false;

    let mut init_fn: Option<u64> = None;
    let mut cleanup_fn: Option<u64> = None;
    let mut exports: Vec<(String, u64)> = Vec::new();
    symi = 0;
    while symi < syms.len()
        invariant
            symi <= syms@.len(),
        decreases syms@.len() - symi,
    {
        let sym_shndx = syms[symi].shndx;
        let sym_name_off = syms[symi].name_off;
        let bind = syms[symi].info >> 4;
        if sym_shndx != SHN_UNDEF && (bind == 1 || bind == 2) {
            let (ns, ne) = cstr_byte_span(strtab, sym_name_off as usize);
            if ns <= ne && ne <= strtab.len() {
                if let Ok(name_s) = bytes_slice_to_utf8_string(&strtab[ns..ne]) {
                    if !name_s.is_empty() {
                        if let Ok(addr) = resolve_mod_sym(
                            &syms,
                            &common_off,
                            &sec_va,
                            strtab,
                            shnum,
                            base,
                            common_base_off,
                            symi,
                            &mut resolved_undefs,
                        ) {
                            let nstr = name_s.as_str();
                            if str_eq(nstr, "init_module") {
                                init_fn = Some(addr);
                            } else if str_eq(nstr, "cleanup_module") {
                                cleanup_fn = Some(addr);
                            } else if !str_eq(nstr, "__this_module") && !bytes_starts_with(nstr.as_bytes(), b"__") {
                                exports.push((name_s, addr));
                            }
                        }
                    }
                }
            }
        }
        symi += 1;
    }

    let () = {
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        if mod_find_by_name(mods_mut, mod_name.as_str()).is_some() {
            return Err(EEXIST);
        }
        mods_mut.push(LoadedModule {
            name: String::from(mod_name.as_str()),
            base,
            order,
            size: total_bytes,
            rx_end,
            ro_end,
            d3_builtin: false,
            deps: held_deps,
            version: mod_version,
            srcversion: mod_srcversion,
            params: parsed_params,
            cleanup_fn,
            exports,
            lifecycle: ModuleLifecycle::new_coming(),
        });
    };

    if let Some(_entry) = init_fn {
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        if let Some(pos) = mod_find_by_name(mods_mut, mod_name.as_str()) {
            let _ = mods_mut.remove(pos);
        }
        return Err(ENOSYS);
    }

    guard.disarmed = true;
    dep_guard.disarmed = true;
    {
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        if let Some(pos) = mod_find_by_name(mods_mut, mod_name.as_str()) {
            let _ = mods_mut[pos].lifecycle.transition_live();
        }
    }
    Ok(())
}

// ---- Syscalls, /proc/modules & /sys/module ---------------------------------------------

exec static LOADABLE_MODULES_SUPPORTED: sync::hooks::AtomicBoolCell =
    sync::hooks::AtomicBoolCell::new(false);

pub fn sys_init_module(umod: u64, len: usize, uargs: u64) -> (res: Result<i64, i32>) {
    if !crate::perm::has(crate::perm::CAP_SYS_MODULE) {
        return Err(EPERM);
    }
    if !LOADABLE_MODULES_SUPPORTED.load_relaxed() {
        return Err(ENOSYS);
    }
    if len < 64 || len > MAX_MOD_BYTES {
        return Err(EINVAL);
    }
    let mut buf = vec_zeroed(len);
    if copy_from_user(buf.as_mut_slice(), umod).is_err() {
        return Err(EFAULT);
    }
    let args = if uargs != 0 { read_cstr(uargs, 4096)? } else { String::new() };
    load_module(buf.as_slice(), args.as_str())?;
    Ok(0)
}

pub fn sys_finit_module(fd: i32, uargs: u64, flags: u32) -> (res: Result<i64, i32>) {
    if !crate::perm::has(crate::perm::CAP_SYS_MODULE) {
        return Err(EPERM);
    }
    if !LOADABLE_MODULES_SUPPORTED.load_relaxed() {
        return Err(ENOSYS);
    }
    if flags & !7 != 0 {
        return Err(EINVAL);
    }
    let args = if uargs != 0 { read_cstr(uargs, 4096)? } else { String::new() };
    let buf = crate::syscall::read_file_all(fd, MAX_MOD_BYTES)?;
    load_module(buf.as_slice(), args.as_str())?;
    Ok(0)
}

pub fn sys_delete_module(name_ptr: u64, _flags: u32) -> (res: Result<i64, i32>) {
    if !crate::perm::has(crate::perm::CAP_SYS_MODULE) {
        return Err(EPERM);
    }
    if !LOADABLE_MODULES_SUPPORTED.load_relaxed() {
        return Err(ENOSYS);
    }
    let raw = read_cstr(name_ptr, 128)?;
    if raw.is_empty() {
        return Err(ENOENT);
    }
    let norm = normalize_mod_name(raw.as_str().as_bytes());
    let (_cleanup_fn, d3) = {
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        let pos = match mod_find_by_name(mods_mut, norm.as_str()) {
            Some(p) => p,
            None => return Err(ENOENT),
        };
        if !mods_mut[pos].lifecycle.try_unload() {
            return Err(EBUSY);
        }
        (mods_mut[pos].cleanup_fn, mods_mut[pos].d3_builtin)
    };
    if d3 {
        let ns = norm.as_str();
        if str_eq(ns, "tunnel4") {
            crate::net::ip::set_tunnel_handler_active(4, false);
        } else if str_eq(ns, "sit") {
            crate::net::ip::set_tunnel_handler_active(41, false);
        } else if str_eq(ns, "af_alg") || str_eq(ns, "algif_rng") {
            let h = {
                let g = CRYPTO_AF_ALG_HOOK.lock_irqsave();
                *g
            };
            if let Some(h) = h {
                h.call(ns, false);
            }
        }
    }
    let removed = {
        let mut mods = MODULES.lock_irqsave();
        let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
        let pos = match mod_find_by_name(mods_mut, norm.as_str()) {
            Some(p) => p,
            None => return Err(ENOENT),
        };
        let rm = mods_mut.remove(pos);
        let mut di: usize = 0;
        while di < rm.deps.len()
            invariant
                di <= rm.deps@.len(),
            decreases rm.deps@.len() - di,
        {
            if let Some(dm_pos) = mod_find_by_name(mods_mut, rm.deps[di].as_str()) {
                let _ = mods_mut[dm_pos].lifecycle.try_put();
            }
            di += 1;
        }
        rm
    };
    if !removed.d3_builtin && removed.base != 0 {
        protect_mod_wx(removed.base, 0, removed.ro_end, true);
        crate::memory::free_pages(removed.base, removed.order);
    }
    Ok(0)
}

pub fn proc_modules() -> (res: String) {
    let mods = MODULES.lock_irqsave();
    let mods_ref: &Vec<LoadedModule> = &*mods;
    let mut s = String::new();
    let mut mi: usize = mods_ref.len();
    while mi > 0
        invariant
            mi <= mods_ref@.len(),
        decreases mi,
    {
        mi -= 1;
        let m = &mods_ref[mi];
        let mut used_by = String::new();
        let mut oi: usize = mods_ref.len();
        while oi > 0
            invariant
                oi <= mods_ref@.len(),
            decreases oi,
        {
            oi -= 1;
            let other = &mods_ref[oi];
            if vec_has_str(&other.deps, m.name.as_str()) {
                used_by.push_str(other.name.as_str());
                used_by.push(',');
            }
        }
        s.push_str(m.name.as_str());
        s.push(' ');
        push_dec_u64(&mut s, m.size as u64);
        s.push(' ');
        push_dec_u64(&mut s, m.lifecycle.refcnt as u64);
        s.push(' ');
        if used_by.is_empty() {
            s.push('-');
        } else {
            s.push_str(used_by.as_str());
        }
        s.push(' ');
        s.push_str(m.lifecycle.state_name());
        s.push_str(" 0x");
        push_hex_u64_padded(&mut s, m.base, 16, false);
        s.push('\n');
    }
    s
}

pub fn kallsyms_entries() -> (res: Vec<(u64, String, String)>) {
    let mods = MODULES.lock_irqsave();
    let mods_ref: &Vec<LoadedModule> = &*mods;
    let mut out: Vec<(u64, String, String)> = Vec::new();
    let mut mi: usize = 0;
    while mi < mods_ref.len()
        invariant
            mi <= mods_ref@.len(),
        decreases mods_ref@.len() - mi,
    {
        let m = &mods_ref[mi];
        let mut ei: usize = 0;
        while ei < m.exports.len()
            invariant
                ei <= m.exports@.len(),
            decreases m.exports@.len() - ei,
        {
            out.push((
                m.exports[ei].1,
                String::from(m.exports[ei].0.as_str()),
                String::from(m.name.as_str()),
            ));
            ei += 1;
        }
        mi += 1;
    }
    out
}

pub fn sysfs_module_entries() -> (res: Vec<(String, String, bool)>) {
    let mut out: Vec<(String, String, bool)> = Vec::new();
    out.push((String::from("module/tcp_cubic/version"), String::from("2.3\n"), false));
    let cubic_params: [&str; 9] = [
        "fast_convergence",
        "beta",
        "initial_ssthresh",
        "bic_scale",
        "tcp_friendliness",
        "hystart",
        "hystart_detect",
        "hystart_low_window",
        "hystart_ack_delta_us",
    ];
    let mut pi: usize = 0;
    while pi < 9
        invariant
            pi <= 9,
        decreases 9 - pi,
    {
        let p = cubic_params[pi];
        let writable = !str_eq(p, "bic_scale");
        let val = match crate::net::tcp::cubic_param_read(p) {
            Some(v) => v,
            None => String::from("0\n"),
        };
        let mut path = String::from("module/tcp_cubic/parameters/");
        path.push_str(p);
        out.push((path, val, writable));
        pi += 1;
    }
    out.push((String::from("module/ipv6/parameters/disable"), String::from("0\n"), false));
    out.push((String::from("module/ipv6/parameters/disable_ipv6"), String::from("0\n"), false));
    out.push((String::from("module/ipv6/parameters/autoconf"), String::from("1\n"), false));

    let mods = MODULES.lock_irqsave();
    let mods_ref: &Vec<LoadedModule> = &*mods;
    let mut mi: usize = 0;
    while mi < mods_ref.len()
        invariant
            mi <= mods_ref@.len(),
        decreases mods_ref@.len() - mi,
    {
        let m = &mods_ref[mi];
        let mn = m.name.as_str();
        out.push((fmt_mod_entry_path(mn, "initstate"), push_with_nl(m.lifecycle.state_name()), false));
        out.push((fmt_mod_entry_path(mn, "refcnt"), fmt_u64_nl(m.lifecycle.refcnt as u64), false));
        out.push((fmt_mod_entry_path(mn, "coresize"), fmt_u64_nl(m.size as u64), false));
        out.push((fmt_mod_entry_path(mn, "initsize"), String::from("0\n"), false));
        out.push((fmt_mod_entry_path(mn, "taint"), String::from("\n"), false));
        out.push((fmt_mod_entry_path(mn, "import_ns"), String::new(), false));
        if let Some(ref sv) = m.srcversion {
            out.push((fmt_mod_entry_path(mn, "srcversion"), push_with_nl(sv.as_str()), false));
        }
        if let Some(ref v) = m.version {
            out.push((fmt_mod_entry_path(mn, "version"), push_with_nl(v.as_str()), false));
        }
        let mut mpi: usize = 0;
        while mpi < m.params.len()
            invariant
                mpi <= m.params@.len(),
            decreases m.params@.len() - mpi,
        {
            let p = &m.params[mpi];
            out.push((
                fmt_mod_param_path(mn, p.name.as_str()),
                push_with_nl(p.value.as_str()),
                (p.mode & 0o222) != 0,
            ));
            mpi += 1;
        }
        mi += 1;
    }
    out
}

pub fn sysfs_module_read(rel_path: &str) -> (res: Option<(String, bool)>) {
    let rb = rel_path.as_bytes();
    let sub_b = if bytes_starts_with(rb, b"module/") && rb.len() >= 7 {
        &rb[7..]
    } else {
        rb
    };
    if bytes_eq(sub_b, b"tcp_cubic/version") {
        return Some((String::from("2.3\n"), false));
    }
    if bytes_starts_with(sub_b, b"tcp_cubic/parameters/") && sub_b.len() >= 21 {
        let p_s = match bytes_slice_to_utf8_string(&sub_b[21..]) {
            Ok(s) => s,
            Err(_) => return None,
        };
        let p = p_s.as_str();
        return match crate::net::tcp::cubic_param_read(p) {
            Some(v) => Some((v, !str_eq(p, "bic_scale"))),
            None => None,
        };
    }
    if bytes_eq(sub_b, b"ipv6/parameters/disable") || bytes_eq(sub_b, b"ipv6/parameters/disable_ipv6") {
        return Some((String::from("0\n"), false));
    }
    if bytes_eq(sub_b, b"ipv6/parameters/autoconf") {
        return Some((String::from("1\n"), false));
    }
    let slash = match find_byte(sub_b, b'/') {
        Some(idx) => idx,
        None => return None,
    };
    let mname = match bytes_slice_to_utf8_string(&sub_b[..slash]) {
        Ok(s) => s,
        Err(_) => return None,
    };
    let rest_b = &sub_b[slash + 1..];
    let mods = MODULES.lock_irqsave();
    let mods_ref: &Vec<LoadedModule> = &*mods;
    let midx = match mod_find_by_name(mods_ref, mname.as_str()) {
        Some(i) => i,
        None => return None,
    };
    let m = &mods_ref[midx];
    if bytes_eq(rest_b, b"initstate") {
        Some((push_with_nl(m.lifecycle.state_name()), false))
    } else if bytes_eq(rest_b, b"refcnt") {
        Some((fmt_u64_nl(m.lifecycle.refcnt as u64), false))
    } else if bytes_eq(rest_b, b"coresize") {
        Some((fmt_u64_nl(m.size as u64), false))
    } else if bytes_eq(rest_b, b"initsize") {
        Some((String::from("0\n"), false))
    } else if bytes_eq(rest_b, b"taint") {
        Some((String::from("\n"), false))
    } else if bytes_eq(rest_b, b"import_ns") {
        Some((String::new(), false))
    } else if bytes_eq(rest_b, b"srcversion") {
        match m.srcversion {
            Some(ref sv) => Some((push_with_nl(sv.as_str()), false)),
            None => None,
        }
    } else if bytes_eq(rest_b, b"version") {
        match m.version {
            Some(ref v) => Some((push_with_nl(v.as_str()), false)),
            None => None,
        }
    } else if bytes_starts_with(rest_b, b"parameters/") && rest_b.len() >= 11 {
        let pn = match bytes_slice_to_utf8_string(&rest_b[11..]) {
            Ok(s) => s,
            Err(_) => return None,
        };
        match mod_param_find(&m.params, pn.as_str()) {
            Some(pi) => Some((push_with_nl(m.params[pi].value.as_str()), (m.params[pi].mode & 0o222) != 0)),
            None => None,
        }
    } else {
        None
    }
}

pub fn sysfs_module_write(rel_path: &str, data: &[u8]) -> (res: Result<usize, i32>) {
    let rb = rel_path.as_bytes();
    let sub_b = if bytes_starts_with(rb, b"module/") && rb.len() >= 7 {
        &rb[7..]
    } else {
        rb
    };
    if bytes_eq(sub_b, b"tcp_cubic/version") || bytes_starts_with(sub_b, b"ipv6/") {
        return Err(EACCES);
    }
    if bytes_starts_with(sub_b, b"tcp_cubic/parameters/") && sub_b.len() >= 21 {
        let p_s = match bytes_slice_to_utf8_string(&sub_b[21..]) {
            Ok(s) => s,
            Err(_) => return Err(ENOENT),
        };
        if str_eq(p_s.as_str(), "bic_scale") {
            return Err(EACCES);
        }
        return crate::net::tcp::cubic_param_write(p_s.as_str(), data);
    }
    let slash = match find_byte(sub_b, b'/') {
        Some(idx) => idx,
        None => return Err(ENOENT),
    };
    let mname = match bytes_slice_to_utf8_string(&sub_b[..slash]) {
        Ok(s) => s,
        Err(_) => return Err(ENOENT),
    };
    let rest_b = &sub_b[slash + 1..];
    if !bytes_starts_with(rest_b, b"parameters/") || rest_b.len() < 11 {
        return Err(EACCES);
    }
    let pn = match bytes_slice_to_utf8_string(&rest_b[11..]) {
        Ok(s) => s,
        Err(_) => return Err(EACCES),
    };
    let mut mods = MODULES.lock_irqsave();
    let mods_mut: &mut Vec<LoadedModule> = &mut *mods;
    let midx = match mod_find_by_name(mods_mut, mname.as_str()) {
        Some(i) => i,
        None => return Err(ENOENT),
    };
    let pi = match mod_param_find(&mods_mut[midx].params, pn.as_str()) {
        Some(i) => i,
        None => return Err(ENOENT),
    };
    if (mods_mut[midx].params[pi].mode & 0o222) == 0 {
        return Err(EACCES);
    }
    let trimmed_s = match bytes_slice_to_utf8_string(data) {
        Ok(s) => s,
        Err(_) => return Err(EINVAL),
    };
    let trimmed = str_trim(trimmed_s.as_str());
    let tb = trimmed.as_bytes();
    let kind = mods_mut[midx].params[pi].kind;
    if matches!(kind, ParamKind::Int | ParamKind::Short) {
        if parse_param_i64(tb).is_none() {
            return Err(EINVAL);
        }
    } else if matches!(kind, ParamKind::Uint | ParamKind::Ulong | ParamKind::Ullong | ParamKind::Byte) {
        if parse_param_u64(tb).is_none() {
            return Err(EINVAL);
        }
    } else if matches!(kind, ParamKind::Bool) {
        if parse_param_bool(tb).is_none() {
            return Err(EINVAL);
        }
    }
    mods_mut[midx].params[pi].value = String::from(trimmed);
    Ok(data.len())
}

} // verus!
