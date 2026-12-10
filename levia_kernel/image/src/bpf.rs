// SPDX-License-Identifier: Apache-2.0
//! eBPF subsystem: bpf(2) syscall 280, full maps (per-CPU, LRU, LPM trie, ringbuf,
//! sockmap/sockhash, prog_array, perf_event_array), BTF, live attachments & hooks,
//! verified bytecode interpreter, W^X RO+RX AArch64 JIT, and hierarchical bpffs (/sys/fs/bpf).
extern crate alloc;

use crate::anon::{install_anon, AnonFile, AnonHandle, PollHub, POLLIN, POLLOUT};
use crate::module::{arch_exec_op, ArchExecOp};
use crate::process;
use crate::syscall::file;
use crate::uaccess::{copy_from_user, copy_to_user, read_cstr};
use crate::usermm::Frame;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{
    bytes_eq, bytes_slice_to_utf8_string, bytes_starts_with, str_eq, u16_from_be, u16_from_le,
    u16_to_le, u32_from_be, u32_from_le, u32_to_le, u64_from_be, u64_from_le, u64_to_le,
    vec_extend_from_slice, vec_from_slice, vec_zeroed,
};
use vfs::{Attr, DirEntry, FileSystem, Ino, SetAttr, StatFs, S_IFDIR, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_sec::bpf::{
    branch_target, compute_prog_tag, eval_alu32_word, eval_alu64_word, eval_jmp_cond_word,
    in_mem_region, insn_mem_bytes, jit_calc_order, lpm_prefix_matches, validate_btf_bytes,
    validate_map_create, BpfInsn, BpfMapMeta, BPF_ABS, BPF_ADD, BPF_ALU, BPF_ALU64, BPF_ANY,
    BPF_ATOMIC, BPF_ATOMIC_CMPXCHG, BPF_ATOMIC_FETCH, BPF_ATOMIC_XCHG, BPF_BTF_GET_FD_BY_ID,
    BPF_BTF_LOAD, BPF_CALL, BPF_CGROUP_DEVICE, BPF_CGROUP_GETSOCKOPT, BPF_CGROUP_INET4_BIND,
    BPF_CGROUP_INET4_CONNECT, BPF_CGROUP_INET6_BIND, BPF_CGROUP_INET6_CONNECT,
    BPF_CGROUP_INET_EGRESS, BPF_CGROUP_INET_INGRESS, BPF_CGROUP_INET_SOCK_CREATE,
    BPF_CGROUP_INET_SOCK_RELEASE, BPF_CGROUP_SETSOCKOPT, BPF_CGROUP_SOCK_OPS,
    BPF_CGROUP_UDP4_RECVMSG, BPF_CGROUP_UDP4_SENDMSG, BPF_CGROUP_UDP6_RECVMSG,
    BPF_CGROUP_UDP6_SENDMSG, BPF_ENABLE_STATS, BPF_END, BPF_EXIST, BPF_EXIT, BPF_FS_MAGIC,
    BPF_FUNC_FOR_EACH_MAP_ELEM, BPF_FUNC_GET_CURRENT_CGROUP_ID, BPF_FUNC_GET_CURRENT_COMM,
    BPF_FUNC_GET_CURRENT_PID_TGID, BPF_FUNC_GET_CURRENT_TASK, BPF_FUNC_GET_CURRENT_UID_GID,
    BPF_FUNC_GET_NUMA_NODE_ID, BPF_FUNC_GET_PRANDOM_U32, BPF_FUNC_GET_RETVAL,
    BPF_FUNC_GET_SMP_PROCESSOR_ID, BPF_FUNC_GET_SOCKET_COOKIE, BPF_FUNC_GET_SOCKET_UID,
    BPF_FUNC_JIFFIES64, BPF_FUNC_KTIME_GET_BOOT_NS,
    BPF_FUNC_KTIME_GET_COARSE_NS, BPF_FUNC_KTIME_GET_NS,
    BPF_FUNC_MAP_DELETE_ELEM, BPF_FUNC_MAP_LOOKUP_ELEM, BPF_FUNC_MAP_UPDATE_ELEM,
    BPF_FUNC_MSG_APPLY_BYTES, BPF_FUNC_MSG_CORK_BYTES, BPF_FUNC_MSG_REDIRECT_HASH,
    BPF_FUNC_MSG_REDIRECT_MAP, BPF_FUNC_PERF_EVENT_OUTPUT, BPF_FUNC_PROBE_READ,
    BPF_FUNC_PROBE_READ_KERNEL, BPF_FUNC_PROBE_READ_KERNEL_STR, BPF_FUNC_PROBE_READ_STR,
    BPF_FUNC_PROBE_READ_USER, BPF_FUNC_PROBE_READ_USER_STR, BPF_FUNC_RINGBUF_DISCARD,
    BPF_FUNC_RINGBUF_OUTPUT, BPF_FUNC_RINGBUF_QUERY, BPF_FUNC_RINGBUF_RESERVE,
    BPF_FUNC_RINGBUF_SUBMIT, BPF_FUNC_SEND_SIGNAL, BPF_FUNC_SEND_SIGNAL_THREAD,
    BPF_FUNC_SET_RETVAL, BPF_FUNC_SKB_LOAD_BYTES, BPF_FUNC_SKB_LOAD_BYTES_RELATIVE,
    BPF_FUNC_SKB_STORE_BYTES, BPF_FUNC_SK_FULLSOCK,
    BPF_FUNC_SK_REDIRECT_HASH, BPF_FUNC_SK_REDIRECT_MAP,
    BPF_FUNC_SK_STORAGE_GET, BPF_FUNC_TAIL_CALL,
    BPF_FUNC_TRACE_PRINTK, BPF_IND, BPF_JA, BPF_JEQ, BPF_JMP, BPF_JMP32, BPF_JNE, BPF_LD,
    BPF_LDX, BPF_LINK_CREATE, BPF_LINK_UPDATE, BPF_MAP_CREATE, BPF_MAP_DELETE_ELEM,
    BPF_MAP_FREEZE, BPF_MAP_GET_FD_BY_ID, BPF_MAP_GET_NEXT_ID, BPF_MAP_GET_NEXT_KEY,
    BPF_MAP_LOOKUP_ELEM, BPF_MAP_TYPE_ARRAY, BPF_MAP_TYPE_DEVMAP, BPF_MAP_TYPE_DEVMAP_HASH,
    BPF_MAP_TYPE_HASH, BPF_MAP_TYPE_LPM_TRIE, BPF_MAP_TYPE_LRU_HASH, BPF_MAP_TYPE_LRU_PERCPU_HASH,
    BPF_MAP_TYPE_PERCPU_ARRAY, BPF_MAP_TYPE_PERCPU_HASH, BPF_MAP_TYPE_PERF_EVENT_ARRAY,
    BPF_MAP_TYPE_PROG_ARRAY, BPF_MAP_TYPE_RINGBUF, BPF_MAP_TYPE_SK_STORAGE, BPF_MAP_TYPE_SOCKHASH,
    BPF_MAP_TYPE_SOCKMAP, BPF_MAP_UPDATE_ELEM, BPF_MEM, BPF_MEMSX, BPF_MOV, BPF_NOEXIST,
    BPF_OBJ_GET, BPF_OBJ_GET_INFO_BY_FD, BPF_OBJ_PIN, BPF_PERF_EVENT, BPF_PROG_ATTACH,
    BPF_PROG_DETACH, BPF_PROG_GET_FD_BY_ID, BPF_PROG_GET_NEXT_ID, BPF_PROG_LOAD, BPF_PROG_QUERY,
    BPF_PROG_TEST_RUN, BPF_PROG_TYPE_CGROUP_DEVICE, BPF_PROG_TYPE_CGROUP_SKB,
    BPF_PROG_TYPE_CGROUP_SOCK, BPF_PROG_TYPE_CGROUP_SOCKOPT, BPF_PROG_TYPE_CGROUP_SOCK_ADDR,
    BPF_PROG_TYPE_KPROBE, BPF_PROG_TYPE_LWT_IN, BPF_PROG_TYPE_PERF_EVENT,
    BPF_PROG_TYPE_RAW_TRACEPOINT, BPF_PROG_TYPE_SCHED_ACT, BPF_PROG_TYPE_SCHED_CLS,
    BPF_PROG_TYPE_SK_MSG, BPF_PROG_TYPE_SK_SKB, BPF_PROG_TYPE_SOCKET_FILTER,
    BPF_PROG_TYPE_SOCK_OPS, BPF_PROG_TYPE_TRACEPOINT, BPF_PROG_TYPE_XDP, BPF_PSEUDO_CALL,
    BPF_PSEUDO_FUNC, BPF_PSEUDO_MAP_FD, BPF_PSEUDO_MAP_VALUE, BPF_SK_MSG_VERDICT,
    BPF_SK_SKB_STREAM_PARSER, BPF_SK_SKB_STREAM_VERDICT, BPF_ST, BPF_STX, BPF_SUB,
    MAX_BPF_ARRAY_BYTES, MAX_BPF_ENTRIES, MAX_BPF_INSNS, MAX_BPF_KEY_SIZE, MAX_BPF_STACK,
    MAX_BPF_VALUE_SIZE,
};
#[cfg(verus_keep_ghost)]
pub use image_sec::bpf::{lemma_max_bpf_stack_aligned, MAX_BPF_REGS};


pub use image_bpf::bpf::*;

verus! {

/// Controlled via `/proc/sys/kernel/unprivileged_bpf_disabled`.
pub exec static UNPRIVILEGED_BPF_DISABLED: AtomicU32Cell = AtomicU32Cell::new(2);
pub exec static BPF_JIT_ENABLE: AtomicU32Cell = AtomicU32Cell::new(1);
pub exec static BPF_JIT_HARDEN: AtomicU32Cell = AtomicU32Cell::new(0);
pub exec static BPF_JIT_KALLSYMS: AtomicU32Cell = AtomicU32Cell::new(1);
pub exec static BPF_JIT_LIMIT: AtomicU32Cell = AtomicU32Cell::new(268_435_456);

#[allow(dead_code)]

pub const BPF_JIT_VA_BASE: u64 = 0xffff_0c00_0000_0000;
pub const BPF_JIT_VA_LIMIT: u64 = 0xffff_0d00_0000_0000;
exec static BPF_JIT_VA_NEXT: sync::hooks::AtomicU64Cell =
    sync::hooks::AtomicU64Cell::new(BPF_JIT_VA_BASE);
exec static BPF_JIT_LIVE_BYTES: sync::hooks::AtomicU64Cell =
    sync::hooks::AtomicU64Cell::new(0);
exec static BPF_JIT_LAST_LIVE_VA: sync::hooks::AtomicU64Cell =
    sync::hooks::AtomicU64Cell::new(0);
exec static BPF_JIT_FREE_CLASS: sync::lockdep::LockClass = sync::lockdep::LockClass::new("bpf_jit_va");
exec static BPF_JIT_FREE_VA: sync::spin::SpinLock<Vec<(u64, u64)>> =
    sync::spin::SpinLock::new(&BPF_JIT_FREE_CLASS, Vec::new());

pub fn sample_live_jit_va() -> u64 {
    BPF_JIT_LAST_LIVE_VA.load()
}

pub struct JitImage {
    pub base: u64,
    pub rw_base: u64,
    pub order: usize,
    pub len: usize,
    pub map_bytes: u64,
}

pub open spec fn spec_jit_image_sound(img: JitImage) -> bool {
    &&& 4 <= img.len && img.len <= 262_144
    &&& (img.len % 4) == 0
    &&& img.order <= 6
    &&& (img.len as u64) <= img.map_bytes
    &&& img.map_bytes <= (4096usize << img.order) as u64
    &&& (img.map_bytes % 4096u64) == 0u64
    &&& img.rw_base <= u64::MAX - (img.len as u64)
    &&& img.base + img.map_bytes + 4096u64 <= BPF_JIT_VA_LIMIT
}

fn alloc_jit_va_range(span: u64) -> (res: Option<u64>)
    requires
        span >= 8192u64,
        span <= 266_240u64,
    ensures
        res.is_some() ==> ({
            let va = res.unwrap();
            va >= BPF_JIT_VA_BASE
                && va <= u64::MAX - span
                && va + span <= BPF_JIT_VA_LIMIT
        }),
{
    {
        let mut fv_g = BPF_JIT_FREE_VA.lock_irqsave();
        let fv = fv_g.borrow_mut();
        let mut fi: usize = 0;
        while fi < fv.len()
            invariant 0 <= fi <= fv@.len(),
            decreases fv@.len() - fi,
        {
            let (fva, fspan) = fv[fi];
            if fspan == span
                && fva >= BPF_JIT_VA_BASE
                && fva <= u64::MAX - span
                && fva + span <= BPF_JIT_VA_LIMIT
            {
                let _ = fv.remove(fi);
                return Some(fva);
            }
            fi += 1;
        }
    }
    let rx_va = BPF_JIT_VA_NEXT.fetch_add(span);
    if rx_va < BPF_JIT_VA_BASE || rx_va > u64::MAX - span || rx_va + span > BPF_JIT_VA_LIMIT {
        return None;
    }
    Some(rx_va)
}

fn free_jit_va_range(va: u64, span: u64) {
    let mut fv = BPF_JIT_FREE_VA.lock_irqsave();
    if fv.len() < 1024 && fv.try_reserve(1).is_ok() {
        fv.push((va, span));
    }
}

fn map_jit_rx_zone(z: &mut mm::buddy::Zone, rx_va: u64, pa: u64, map_bytes: u64) -> (ok: bool)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut pt = crate::highmap::kernel_tables();
    pt.map(z, rx_va, pa, map_bytes, crate::highmap::kernel_bti_text_attrs())
}

fn zero_jit_rw_pages(rw_base: u64, map_bytes: u64) {
    let mut off: u64 = 0;
    while off <= map_bytes && map_bytes - off >= 8u64
        invariant off <= map_bytes,
        decreases map_bytes - off,
    {
        if let Some(addr) = rw_base.checked_add(off) {
            crate::sysreg::mmio_write64(addr, 0);
        }
        off += 8u64;
    }
}

fn jit_emit_buffer(code: &[u32]) -> (res: Option<JitImage>)
    requires
        spec_aarch64_jit_code_valid(code@),
    ensures
        res.is_some() ==> ({
            let img = res.unwrap();
            spec_jit_image_sound(img)
                && img.len == code@.len() * 4
                && img.map_bytes >= img.len as u64
                && (img.map_bytes % 4096u64) == 0u64
                && img.base + img.map_bytes + 4096u64 <= BPF_JIT_VA_LIMIT
        }),
{
    let n = code.len();
    let bytes = n * 4;
    let map_bytes = (((bytes + 4095) / 4096) * 4096) as u64;
    let limit_bytes = (BPF_JIT_LIMIT.load_relaxed() as u64).max(4096u64);
    let prev_live = BPF_JIT_LIVE_BYTES.fetch_add(map_bytes);
    if prev_live.saturating_add(map_bytes) > limit_bytes {
        let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
        return None;
    }
    let order = match jit_calc_order(bytes) {
        Some(o) => o,
        None => {
            let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
            return None;
        }
    };
    let rw_base = match crate::memory::alloc_pages(order) {
        Some(b) => b,
        None => {
            let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
            return None;
        }
    };
    if rw_base > u64::MAX - (bytes as u64) || rw_base > u64::MAX - map_bytes {
        crate::memory::free_pages(rw_base, order);
        let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
        return None;
    }
    let mut idx: usize = 0;
    while idx < n
        invariant
            0 <= idx <= n,
            n == code@.len(),
            bytes == n * 4,
            1 <= n <= 65536,
            order <= 6,
            (4096usize << order) >= bytes,
            rw_base <= u64::MAX - (bytes as u64),
            spec_aarch64_jit_code_valid(code@),
        decreases n - idx,
    {
        let w = code[idx];
        assert(spec_aarch64_insn_valid(w));
        assert((idx as u64) * 4u64 + 4u64 <= (bytes as u64));
        crate::sysreg::mmio_write(rw_base + (idx as u64) * 4u64, w);
        idx += 1;
    }
    let pa = match crate::highmap::linear_v2p(rw_base) {
        Some(p) => p,
        None => {
            zero_jit_rw_pages(rw_base, map_bytes);
            crate::memory::free_pages(rw_base, order);
            let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
            return None;
        }
    };
    let _cap_bytes = (4096usize << order) as u64;
    proof {
        assert(
            map_bytes >= bytes as u64
            && map_bytes <= 262_144u64
            && (map_bytes % 4096u64) == 0u64
        ) by (nonlinear_arith)
            requires
                bytes >= 4usize,
                bytes <= 262_144usize,
                map_bytes == ((((bytes + 4095) / 4096) * 4096) as u64);
        assert(_cap_bytes <= 262_144u64 && (_cap_bytes % 4096u64) == 0u64) by (bit_vector)
            requires
                order <= 6usize,
                _cap_bytes == ((4096usize << order) as u64);
        assert(map_bytes <= _cap_bytes) by (nonlinear_arith)
            requires
                bytes as u64 <= _cap_bytes,
                _cap_bytes <= 262_144u64,
                (_cap_bytes % 4096u64) == 0u64,
                map_bytes == ((((bytes + 4095) / 4096) * 4096) as u64);
    }
    let span = map_bytes + 4096u64;
    // Reserve map_bytes + 4KB unmapped guard page from dedicated W^X JIT VA slice.
    let rx_va = match alloc_jit_va_range(span) {
        Some(v) => v,
        None => {
            zero_jit_rw_pages(rw_base, map_bytes);
            crate::memory::free_pages(rw_base, order);
            let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
            return None;
        }
    };
    crate::highmap::flush_icache_range(rw_base, bytes);
    let mapped = crate::memory::with_zone!(|z| map_jit_rx_zone(z, rx_va, pa, map_bytes));
    if !mapped {
        let mut l3s = Vec::new();
        crate::memory::with_zone!(|z| unmap_jit_rx_zone(z, rx_va, map_bytes, &mut l3s));
        crate::highmap::tlbi_vmalle1is();
        free_detached_l3_pfns(&l3s);
        free_jit_va_range(rx_va, span);
        zero_jit_rw_pages(rw_base, map_bytes);
        crate::memory::free_pages(rw_base, order);
        let _ = BPF_JIT_LIVE_BYTES.fetch_sub(map_bytes);
        return None;
    }
    crate::sysreg::dsb_ish();
    crate::sysreg::isb();
    crate::highmap::flush_icache_range(rx_va, bytes);
    BPF_JIT_LAST_LIVE_VA.store(rx_va);
    Some(JitImage { base: rx_va, rw_base, order, len: bytes, map_bytes })
}

fn free_detached_l3_pfns(pfns: &Vec<usize>) {
    let mut i: usize = 0;
    while i < pfns.len()
        invariant 0 <= i <= pfns@.len(),
        decreases pfns@.len() - i,
    {
        let va = crate::memory::p2v((pfns[i] as u64).saturating_mul(mm::PAGE_SIZE as u64));
        crate::memory::free_pages(va, 0);
        i += 1;
    }
}

fn unmap_jit_rx_zone(
    z: &mut mm::buddy::Zone,
    base: u64,
    map_bytes: u64,
    detached_l3s: &mut Vec<usize>,
)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut pt = crate::highmap::kernel_tables();
    let mut off: u64 = 0;
    while off < map_bytes
        invariant
            0u64 <= off <= map_bytes,
            z.spec_wf(),
        decreases map_bytes - off,
    {
        let va = base.wrapping_add(off);
        let _ = pt.unmap_page(z, va);
        if (va & 0x1f_ffffu64) == 0u64 || (map_bytes - off <= 4096u64) {
            if let Some(pfn) = pt.detach_empty_l3_at(z, va) {
                if detached_l3s.try_reserve(1).is_ok() {
                    detached_l3s.push(pfn);
                }
            }
        }
        off = if map_bytes - off >= 4096u64 { off + 4096u64 } else { map_bytes };
    }
    if map_bytes > 0u64 {
        if let Some(pfn) = pt.detach_empty_l3_at(z, base.wrapping_add(map_bytes.saturating_sub(4096u64))) {
            if detached_l3s.try_reserve(1).is_ok() {
                detached_l3s.push(pfn);
            }
        }
    }
}

impl JitImage {
    fn cleanup(&mut self) {
        if self.rw_base != 0 {
            let _ = BPF_JIT_LAST_LIVE_VA.compare_exchange(self.base, 0);
            let mut l3s = Vec::new();
            crate::memory::with_zone!(|z| unmap_jit_rx_zone(z, self.base, self.map_bytes, &mut l3s));
            crate::highmap::tlbi_vmalle1is();
            free_detached_l3_pfns(&l3s);
            zero_jit_rw_pages(self.rw_base, self.map_bytes);
            crate::memory::free_pages(self.rw_base, self.order);
            free_jit_va_range(self.base, self.map_bytes.saturating_add(4096u64));
            let _ = BPF_JIT_LIVE_BYTES.fetch_sub(self.map_bytes);
            self.rw_base = 0;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for JitImage {
    fn drop(&mut self) {
        self.cleanup();
    }
}

pub fn jit_emit_with_maps(insns: &[BpfInsn], map_tokens: &[u64]) -> (res: Option<JitImage>)
    ensures
        res.is_some() ==> spec_jit_image_sound(res.unwrap()),
{
    let code = jit_encode_with_maps(insns, map_tokens)?;
    jit_emit_buffer(&code)
}

pub proof fn theorem_jit_emit_soundness(code: Seq<u32>, img: JitImage)
    requires
        spec_aarch64_jit_code_valid(code),
        spec_jit_image_sound(img),
        img.len == code.len() * 4,
    ensures
        4 <= img.len && img.len <= 262_144,
        (img.len % 4) == 0,
        (img.len as u64) <= img.map_bytes,
        img.map_bytes <= (4096usize << img.order) as u64,
        img.base + img.map_bytes + 4096u64 <= BPF_JIT_VA_LIMIT,
        forall|i: int| 0 <= i < code.len() ==> (
            spec_aarch64_insn_valid(#[trigger] code[i])
            && (i * 4 + 4) <= img.len
        ),
{
}

fn jit_compile_with_maps(insns: &[BpfInsn], map_tokens: &[u64]) -> (res: Option<JitImage>)
    ensures
        res.is_some() ==> spec_jit_image_sound(res.unwrap()),
{
    if BPF_JIT_ENABLE.load() == 0 {
        return None;
    }
    jit_emit_with_maps(insns, map_tokens)
}

fn g32(b: &[u8], off: usize) -> (r: u32) {
    if off > b.len() || b.len() - off < 4 {
        return 0;
    }
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn g64(b: &[u8], off: usize) -> (r: u64) {
    if off > b.len() || b.len() - off < 8 {
        return 0;
    }
    (g32(b, off) as u64) | ((g32(b, off + 4) as u64) << 32)
}

fn push_u32_le(out: &mut Vec<u8>, v: u32)
    ensures final(out)@.len() == old(out)@.len() + 4,
{
    out.push((v % 256) as u8);
    out.push(((v / 256) % 256) as u8);
    out.push(((v / 65536) % 256) as u8);
    out.push(((v / 16777216) % 256) as u8);
}

fn push_u64_le(out: &mut Vec<u8>, v: u64)
    ensures final(out)@.len() == old(out)@.len() + 8,
{
    #[verifier::truncate]
    let lo = v as u32;
    let hi = (v >> 32) as u32;
    push_u32_le(out, lo);
    push_u32_le(out, hi);
}

fn push_fixed16(out: &mut Vec<u8>, name: &[u8])
    ensures final(out)@.len() == old(out)@.len() + 16,
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0 <= i <= 16,
            out@.len() == old(out)@.len() + i,
        decreases 16 - i,
    {
        if i < name.len() {
            out.push(name[i]);
        } else {
            out.push(0);
        }
        i += 1;
    }
}

fn align8_usize(n: usize) -> (r: usize)
    ensures
        r >= n,
        n <= usize::MAX - 7 ==> (r <= n + 7 && r % 8 == 0),
{
    if n > usize::MAX - 7 {
        return n;
    }
    let r = ((n + 7) / 8) * 8;
    proof {
        assert(r >= n && r <= n + 7 && r % 8 == 0) by (nonlinear_arith)
            requires
                n <= usize::MAX - 7,
                r == ((n + 7) / 8) * 8;
    }
    r
}

fn encode_bpf_prog_info(
    prog_type: u32,
    id: u32,
    tag: &[u8; 8],
    jited_len: u32,
    xlated_len: u32,
    jited_ptr: u64,
    xlated_ptr: u64,
    load_time: u64,
    uid: u32,
    nr_maps: u32,
    map_ids_ptr: u64,
    name: &[u8; 16],
    btf_id: u32,
    run_time_ns: u64,
    run_cnt: u64,
    verified_insns: u32,
) -> (out: Vec<u8>)
    ensures
        out@.len() == 232,
{
    let mut out: Vec<u8> = Vec::with_capacity(232);
    push_u32_le(&mut out, prog_type);    // 0: type
    push_u32_le(&mut out, id);           // 4: id
    let mut i: usize = 0;
    while i < 8
        invariant
            0 <= i <= 8,
            out@.len() == 8 + i,
        decreases 8 - i,
    {
        out.push(tag[i]);                // 8..16: tag
        i += 1;
    }
    push_u32_le(&mut out, jited_len);    // 16: jited_prog_len
    push_u32_le(&mut out, xlated_len);   // 20: xlated_prog_len
    push_u64_le(&mut out, jited_ptr);    // 24: jited_prog_insns
    push_u64_le(&mut out, xlated_ptr);   // 32: xlated_prog_insns
    push_u64_le(&mut out, load_time);    // 40: load_time
    push_u32_le(&mut out, uid);          // 48: created_by_uid
    push_u32_le(&mut out, nr_maps);      // 52: nr_map_ids
    push_u64_le(&mut out, map_ids_ptr);  // 56: map_ids
    push_fixed16(&mut out, name);        // 64..80: name
    push_u32_le(&mut out, 0);            // 80: ifindex
    push_u32_le(&mut out, 1);            // 84: gpl_compatible
    push_u64_le(&mut out, 0);            // 88: netns_dev
    push_u64_le(&mut out, 0);            // 96: netns_ino
    push_u32_le(&mut out, 0);            // 104: nr_jited_ksyms
    push_u32_le(&mut out, 0);            // 108: nr_jited_func_lens
    push_u64_le(&mut out, 0);            // 112: jited_ksyms
    push_u64_le(&mut out, 0);            // 120: jited_func_lens
    push_u32_le(&mut out, btf_id);       // 128: btf_id
    push_u32_le(&mut out, 0);            // 132: func_info_rec_size
    push_u64_le(&mut out, 0);            // 136: func_info
    push_u32_le(&mut out, 0);            // 144: nr_func_info
    push_u32_le(&mut out, 0);            // 148: nr_line_info
    push_u64_le(&mut out, 0);            // 152: line_info
    push_u64_le(&mut out, 0);            // 160: jited_line_info
    push_u32_le(&mut out, 0);            // 168: nr_jited_line_info
    push_u32_le(&mut out, 0);            // 172: line_info_rec_size
    push_u32_le(&mut out, 0);            // 176: jited_line_info_rec_size
    push_u32_le(&mut out, 0);            // 180: nr_prog_tags
    push_u64_le(&mut out, 0);            // 184: prog_tags
    push_u64_le(&mut out, run_time_ns);  // 192: run_time_ns
    push_u64_le(&mut out, run_cnt);      // 200: run_cnt
    push_u64_le(&mut out, 0);            // 208: recursion_misses
    push_u32_le(&mut out, verified_insns); // 216: verified_insns
    push_u32_le(&mut out, 0);            // 220: attach_btf_obj_id
    push_u32_le(&mut out, 0);            // 224: attach_btf_id
    push_u32_le(&mut out, 0);            // 228: tail pad (aligned 8)
    out
}

fn encode_bpf_map_info(
    map_type: u32,
    id: u32,
    key_size: u32,
    value_size: u32,
    max_entries: u32,
    map_flags: u32,
    name: &[u8; 16],
    btf_id: u32,
) -> (out: Vec<u8>)
    ensures
        out@.len() == 96,
{
    let mut out: Vec<u8> = Vec::with_capacity(96);
    push_u32_le(&mut out, map_type);
    push_u32_le(&mut out, id);
    push_u32_le(&mut out, key_size);
    push_u32_le(&mut out, value_size);
    push_u32_le(&mut out, max_entries);
    push_u32_le(&mut out, map_flags);
    push_fixed16(&mut out, name); // 24..40
    push_u32_le(&mut out, 0);     // 40: ifindex
    push_u32_le(&mut out, 0);     // 44: btf_vmlinux_value_type_id
    push_u64_le(&mut out, 0);     // 48: netns_dev
    push_u64_le(&mut out, 0);     // 56: netns_ino
    push_u32_le(&mut out, btf_id);// 64: btf_id
    push_u32_le(&mut out, 0);     // 68: btf_key_type_id
    push_u32_le(&mut out, 0);     // 72: btf_value_type_id
    push_u32_le(&mut out, 0);     // 76: btf_vmlinux_id
    push_u64_le(&mut out, 0);     // 80: map_extra
    push_u64_le(&mut out, 0);     // 88: hash
    out
}

fn encode_bpf_btf_info(btf_ptr: u64, btf_size: u32, id: u32) -> (out: Vec<u8>)
    ensures
        out@.len() == 32,
{
    let mut out: Vec<u8> = Vec::with_capacity(32);
    push_u64_le(&mut out, btf_ptr);
    push_u32_le(&mut out, btf_size);
    push_u32_le(&mut out, id);
    push_u64_le(&mut out, 0);
    push_u32_le(&mut out, 0);
    push_u32_le(&mut out, 0);
    out
}

fn p32(b: &mut [u8], off: usize, v: u32)
    ensures final(b).len() == old(b).len(),
{
    if off <= b.len() && b.len() - off >= 4 {
        b[off] = (v & 0xff) as u8;
        b[off + 1] = ((v >> 8) & 0xff) as u8;
        b[off + 2] = ((v >> 16) & 0xff) as u8;
        b[off + 3] = ((v >> 24) & 0xff) as u8;
    }
}

fn p64(b: &mut [u8], off: usize, v: u64)
    ensures final(b).len() == old(b).len(),
{
    if off <= b.len() && b.len() - off >= 8 {
        #[verifier::truncate]
        let lo = v as u32;
        let hi = (v >> 32) as u32;
        p32(b, off, lo);
        p32(b, off + 4, hi);
    }
}

fn percpu_stride(vsz: u32) -> (r: usize)
    ensures
        r >= vsz as usize,
        (vsz as usize) <= usize::MAX - 7 ==> (r <= (vsz as usize) + 7 && r % 8 == 0),
{
    align8_usize(vsz as usize)
}

fn slice_copy(dst: &mut [u8], doff: usize, src: &[u8], soff: usize, n: usize)
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    if doff <= dst.len() && dst.len() - doff >= n && soff <= src.len() && src.len() - soff >= n {
        vfs::vops::slice_copy(&mut dst[doff..doff + n], &src[soff..soff + n]);
    }
}

// ---- Verus-safe collection, byte & arithmetic helpers ----------------------------------

fn min_usize(a: usize, b: usize) -> (r: usize)
    ensures
        r <= a && r <= b,
        r == a || r == b,
        a <= b ==> r == a,
        b < a ==> r == b,
{
    if a < b { a } else { b }
}

fn max_usize(a: usize, b: usize) -> (r: usize)
    ensures
        r >= a && r >= b,
        r == a || r == b,
        a >= b ==> r == a,
        b > a ==> r == b,
{
    if a > b { a } else { b }
}

fn sat_add_u64(a: u64, b: u64) -> (r: u64)
    ensures
        r >= a && r >= b,
        (a as int) + (b as int) <= (u64::MAX as int) ==> r == a + b,
{
    if a > u64::MAX - b { u64::MAX } else { a + b }
}

fn sat_sub_u64(a: u64, b: u64) -> (r: u64)
    ensures
        r <= a,
        a >= b ==> r == a - b,
        a < b ==> r == 0u64,
{
    if a < b { 0 } else { a - b }
}

fn sat_add_u32(a: u32, b: u32) -> (r: u32)
    ensures
        r >= a && r >= b,
        (a as int) + (b as int) <= (u32::MAX as int) ==> r == a + b,
{
    if a > u32::MAX - b { u32::MAX } else { a + b }
}

fn mul_checked_usize(a: usize, b: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() as int == (a as int) * (b as int),
{
    if a == 0 {
        return Some(0);
    }
    if b <= usize::MAX / a {
        proof {
            assert((a as int) * (b as int) <= usize::MAX as int) by (nonlinear_arith)
                requires
                    a > 0usize,
                    b <= usize::MAX / a;
        }
        Some(a * b)
    } else {
        None
    }
}

fn mul_u32_to_u64(a: u32, b: u32) -> (res: u64)
    ensures
        res as int == (a as int) * (b as int),
{
    proof {
        assert((a as int) * (b as int) <= u64::MAX as int) by (nonlinear_arith)
            requires
                a <= u32::MAX,
                b <= u32::MAX;
    }
    (a as u64) * (b as u64)
}

fn u32_is_power_of_two(x: u32) -> bool {
    x != 0 && (x & (x - 1)) == 0
}

fn swap_u16(x: u16) -> u16 {
    u16_from_be(u16_to_le(x))
}

fn swap_u32(x: u32) -> u32 {
    u32_from_be(u32_to_le(x))
}

fn swap_u64(x: u64) -> u64 {
    u64_from_be(u64_to_le(x))
}

fn push_u16_le(out: &mut Vec<u8>, v: u16) {
    let b = u16_to_le(v);
    vec_extend_from_slice(out, &b);
}

fn bytes_lt(a: &[u8], b: &[u8]) -> bool {
    let n = min_usize(a.len(), b.len());
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n <= a@.len(),
            n <= b@.len(),
        decreases n - i,
    {
        if a[i] != b[i] {
            return a[i] < b[i];
        }
        i += 1;
    }
    a.len() < b.len()
}

fn bytes_find_zero(b: &[u8]) -> (pos: usize)
    ensures
        pos <= b@.len(),
{
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == 0 {
            return i;
        }
        i += 1;
    }
    b.len()
}

fn slice_any_nonzero(b: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] != 0 {
            return true;
        }
        i += 1;
    }
    false
}

fn str_contains_slash(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == b'/' {
            return true;
        }
        i += 1;
    }
    false
}

fn bpf_bytes_lossy_string(b: &[u8]) -> String {
    if let Ok(s) = bytes_slice_to_utf8_string(b) {
        return s;
    }
    let mut out = String::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        let c = b[i];
        if c < 0x80u8 {
            out.push(c as char);
        } else {
            out.push('?');
        }
        i += 1;
    }
    out
}

fn vec_contains_u32(v: &[u32], x: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_remove_u32(v: &mut Vec<u32>, x: u32) {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == x {
            v.remove(i);
        } else {
            i += 1;
        }
    }
}

fn vec_remove_pair_u32(v: &mut Vec<(u32, u32)>, x: u32) {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].0 == x {
            v.remove(i);
        } else {
            i += 1;
        }
    }
}

fn reg_get_arc<T>(reg: &[(u32, Arc<T>)], id: u32) -> Option<Arc<T>> {
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            0 <= i <= reg@.len(),
        decreases reg@.len() - i,
    {
        if reg[i].0 == id {
            return Some(Arc::clone(&reg[i].1));
        }
        i += 1;
    }
    None
}

fn reg_insert_u32<T>(reg: &mut Vec<(u32, T)>, id: u32, val: T) {
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            0 <= i <= reg@.len(),
        decreases reg@.len() - i,
    {
        if reg[i].0 == id {
            reg[i].1 = val;
            return;
        }
        i += 1;
    }
    reg.push((id, val));
}

fn reg_remove_u32<T>(reg: &mut Vec<(u32, T)>, id: u32) {
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            0 <= i <= reg@.len(),
        decreases reg@.len() - i,
    {
        if reg[i].0 == id {
            reg.remove(i);
            return;
        }
        i += 1;
    }
}

fn reg_next_id<T>(reg: &[(u32, T)], start: u32) -> Option<u32> {
    let mut best: Option<u32> = None;
    let mut i: usize = 0;
    while i < reg.len()
        invariant
            0 <= i <= reg@.len(),
        decreases reg@.len() - i,
    {
        let k = reg[i].0;
        if k > start {
            match best {
                None => best = Some(k),
                Some(b) => {
                    if k < b {
                        best = Some(k);
                    }
                }
            }
        }
        i += 1;
    }
    best
}

fn kv_find<V>(entries: &[(Vec<u8>, V)], key: &[u8]) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < entries@.len(),
{
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
        decreases entries@.len() - i,
    {
        if bytes_eq(entries[i].0.as_slice(), key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn kv_next_key<V>(entries: &[(Vec<u8>, V)], cur: Option<&[u8]>) -> Option<Vec<u8>> {
    let mut best_idx: Option<usize> = None;
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
            best_idx.is_some() ==> best_idx.unwrap() < entries@.len(),
        decreases entries@.len() - i,
    {
        let cand = entries[i].0.as_slice();
        let after = match cur {
            None => true,
            Some(ck) => bytes_lt(ck, cand),
        };
        if after {
            let take = match best_idx {
                None => true,
                Some(bi) => bytes_lt(cand, entries[bi].0.as_slice()),
            };
            if take {
                best_idx = Some(i);
            }
        }
        i += 1;
    }
    match best_idx {
        Some(bi) => Some(vec_from_slice(entries[bi].0.as_slice())),
        None => None,
    }
}

fn kv_lru_evict<T>(entries: &mut Vec<(Vec<u8>, (u64, T))>) {
    if entries.is_empty() {
        return;
    }
    let mut min_idx: usize = 0;
    let mut min_seq: u64 = entries[0].1.0;
    let mut i: usize = 1;
    while i < entries.len()
        invariant
            1 <= i <= entries@.len(),
            min_idx < entries@.len(),
        decreases entries@.len() - i,
    {
        if entries[i].1.0 < min_seq {
            min_seq = entries[i].1.0;
            min_idx = i;
        }
        i += 1;
    }
    entries.remove(min_idx);
}

fn make_zero_percpu(ncpus: usize, vsz: usize) -> (out: Vec<Vec<u8>>)
    ensures
        out@.len() == ncpus,
        forall|k: int| 0 <= k < out@.len() ==> out@[k]@.len() == vsz,
{
    let mut per: Vec<Vec<u8>> = Vec::with_capacity(ncpus);
    let mut c: usize = 0;
    while c < ncpus
        invariant
            0 <= c <= ncpus,
            per@.len() == c,
            forall|k: int| 0 <= k < c ==> per@[k]@.len() == vsz,
        decreases ncpus - c,
    {
        per.push(vec_zeroed(vsz));
        c += 1;
    }
    per
}

fn gather_percpu_slices(slices: &[Vec<u8>], stride: usize, vsz: usize, ncpus: usize) -> Vec<u8> {
    if ncpus == 0 {
        return Vec::new();
    }
    let Some(total) = mul_checked_usize(stride, ncpus) else {
        return Vec::new();
    };
    let mut out = vec_zeroed(total);
    let mut c: usize = 0;
    while c < ncpus && c < slices.len()
        invariant
            0 <= c <= ncpus,
            c <= slices@.len(),
            out@.len() == total,
        decreases ncpus - c,
    {
        let n = min_usize(vsz, slices[c].len());
        if let Some(off) = mul_checked_usize(c, stride) {
            if off <= out.len() && out.len() - off >= n {
                slice_copy(&mut out, off, slices[c].as_slice(), 0, n);
            }
        }
        c += 1;
    }
    out
}

fn split_percpu_val(val: &[u8], stride: usize, vsz: usize, ncpus: usize) -> (out: Vec<Vec<u8>>)
    ensures
        out@.len() == ncpus,
        forall|k: int| 0 <= k < out@.len() ==> out@[k]@.len() == vsz,
{
    let mut per: Vec<Vec<u8>> = Vec::with_capacity(ncpus);
    let mut c: usize = 0;
    while c < ncpus
        invariant
            0 <= c <= ncpus,
            per@.len() == c,
            forall|k: int| 0 <= k < c ==> per@[k]@.len() == vsz,
        decreases ncpus - c,
    {
        if let Some(off) = mul_checked_usize(c, stride) {
            if off <= val.len() && val.len() - off >= vsz {
                per.push(vec_from_slice(&val[off..off + vsz]));
            } else {
                per.push(vec_zeroed(vsz));
            }
        } else {
            per.push(vec_zeroed(vsz));
        }
        c += 1;
    }
    per
}

fn write_percpu_cpu(slices: &mut Vec<Vec<u8>>, cpu: usize, val: &[u8], vsz: usize) {
    if cpu < slices.len() && val.len() >= vsz && slices[cpu].len() >= vsz {
        slice_copy(&mut slices[cpu], 0, val, 0, vsz);
    }
}

fn write_percpu_all(slices: &mut Vec<Vec<u8>>, val: &[u8], stride: usize, vsz: usize, ncpus: usize) {
    let mut c: usize = 0;
    while c < ncpus && c < slices.len()
        invariant
            0 <= c <= ncpus,
            c <= slices@.len(),
        decreases ncpus - c,
    {
        if let Some(off) = mul_checked_usize(c, stride) {
            if off <= val.len() && val.len() - off >= vsz && slices[c].len() >= vsz {
                slice_copy(&mut slices[c], 0, &val[off..off + vsz], 0, vsz);
            }
        }
        c += 1;
    }
}

fn cg_remove_prog(list: &mut Vec<(u64, u32, Vec<(u32, u32)>)>, target_id: u64, attach_type: u32, pid: u32) {
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if list[i].0 == target_id && list[i].1 == attach_type {
            vec_remove_pair_u32(&mut list[i].2, pid);
            return;
        }
        i += 1;
    }
}

fn cg_insert_prog(list: &mut Vec<(u64, u32, Vec<(u32, u32)>)>, target_id: u64, attach_type: u32, pid: u32, flags: u32) {
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if list[i].0 == target_id && list[i].1 == attach_type {
            vec_remove_pair_u32(&mut list[i].2, pid);
            list[i].2.push((pid, flags));
            return;
        }
        i += 1;
    }
    let mut v = Vec::new();
    v.push((pid, flags));
    list.push((target_id, attach_type, v));
}

fn cg_get_progs(list: &[(u64, u32, Vec<(u32, u32)>)], target_id: u64, attach_type: u32) -> Vec<u32> {
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if list[i].0 == target_id && list[i].1 == attach_type {
            let mut out = Vec::with_capacity(list[i].2.len());
            let mut j: usize = 0;
            while j < list[i].2.len()
                invariant
                    i < list@.len(),
                    0 <= j <= list@[i as int].2@.len(),
                decreases list@[i as int].2@.len() - j,
            {
                out.push(list[i].2[j].0);
                j += 1;
            }
            return out;
        }
        i += 1;
    }
    Vec::new()
}

fn trace_remove_prog(list: &mut Vec<(u32, u64, Vec<u32>)>, attach_type: u32, target_id: u64, pid: u32) {
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if list[i].0 == attach_type && list[i].1 == target_id {
            vec_remove_u32(&mut list[i].2, pid);
            return;
        }
        i += 1;
    }
}

fn trace_insert_prog(list: &mut Vec<(u32, u64, Vec<u32>)>, attach_type: u32, target_id: u64, pid: u32) {
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if list[i].0 == attach_type && list[i].1 == target_id {
            if !vec_contains_u32(&list[i].2, pid) {
                list[i].2.push(pid);
            }
            return;
        }
        i += 1;
    }
    let mut v = Vec::new();
    v.push(pid);
    list.push((attach_type, target_id, v));
}

fn trace_get_progs(list: &[(u32, u64, Vec<u32>)], attach_kind: u32, target_id: u64) -> Vec<u32> {
    let mut i: usize = 0;
    while i < list.len()
        invariant
            0 <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if list[i].0 == attach_kind && list[i].1 == target_id {
            let mut out = Vec::with_capacity(list[i].2.len());
            let mut j: usize = 0;
            while j < list[i].2.len()
                invariant
                    i < list@.len(),
                    0 <= j <= list@[i as int].2@.len(),
                decreases list@[i as int].2@.len() - j,
            {
                out.push(list[i].2[j]);
                j += 1;
            }
            return out;
        }
        i += 1;
    }
    Vec::new()
}

// ---- Registries ------------------------------------------------------------------------

exec static NEXT_ID: AtomicU32Cell = AtomicU32Cell::new(1);
exec static MAPS_CLASS: LockClass = LockClass::new("bpf_maps");
exec static PROGS_CLASS: LockClass = LockClass::new("bpf_progs");
exec static BTFS_CLASS: LockClass = LockClass::new("bpf_btfs");
exec static LINKS_CLASS: LockClass = LockClass::new("bpf_links");
exec static ATTACH_CLASS: LockClass = LockClass::new("bpf_attach");
exec static BPFFS_CLASS: LockClass = LockClass::new("bpffs");
exec static MAP_DATA_CLASS: LockClass = LockClass::new("bpf_map_data");
exec static RT_CLASS: LockClass = LockClass::new("bpf_rt");

exec static BPF_STATS_REFCNT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static NEXT_RT_ID: AtomicU64Cell = AtomicU64Cell::new(1);

exec static BPF_MAPS: SpinLock<Vec<(u32, Arc<BpfMap>)>> = SpinLock::new(&MAPS_CLASS, Vec::new());
exec static BPF_PROGS: SpinLock<Vec<(u32, Arc<BpfProg>)>> = SpinLock::new(&PROGS_CLASS, Vec::new());
exec static BPF_BTFS: SpinLock<Vec<(u32, Arc<BpfBtf>)>> = SpinLock::new(&BTFS_CLASS, Vec::new());
exec static BPF_LINKS: SpinLock<Vec<(u32, WeakShared<BpfLink>)>> = SpinLock::new(&LINKS_CLASS, Vec::new());

/// Attached cgroup programs: `(cgroup_id, attach_type, Vec<(prog_id, flags)>)`.
exec static CGROUP_ATTACH: SpinLock<Vec<(u64, u32, Vec<(u32, u32)>)>> =
    SpinLock::new(&ATTACH_CLASS, Vec::new());
pub exec static CGROUP_BPF_MASK: AtomicU64Cell = AtomicU64Cell::new(0);
pub exec static SK_STORAGE_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static CGROUP_BPF_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
exec static CG_BPF_CACHE_CLASS: LockClass = LockClass::new("bpf_cg_cache");
/// Cached resolved cgroup program list: `(cgroup_id, attach_type, gen, all_fast_array, all_fast_acct, Arc<Vec<Arc<BpfProg>>>)`.
exec static CGROUP_BPF_CACHE: crate::percpu::PerCpu<SpinLock<Vec<(u64, u32, u64, bool, bool, Arc<Vec<Arc<BpfProg>>>)>>> =
    crate::percpu::PerCpu::new(
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
        SpinLock::new(&CG_BPF_CACHE_CLASS, Vec::new()),
    );
/// Attached kprobe/uprobe/tracepoint/perf programs: `(attach_kind, target_id, Vec<prog_id>)`.
exec static TRACE_ATTACH: SpinLock<Vec<(u32, u64, Vec<u32>)>> =
    SpinLock::new(&ATTACH_CLASS, Vec::new());
exec static TRACE_ATTACH_COUNT: AtomicUsizeCell = AtomicUsizeCell::new(0);

fn trace_count_progs(list: &Vec<(u32, u64, Vec<u32>)>) -> usize {
    let mut total: usize = 0;
    let mut i: usize = 0;
    while i < list.len()
        invariant 0usize <= i <= list@.len(),
        decreases list@.len() - i,
    {
        total = total.saturating_add(list[i].2.len());
        i += 1;
    }
    total
}

pub(crate) fn has_trace_bpf_hooks() -> bool {
    TRACE_ATTACH_COUNT.load_relaxed() != 0
}

pub enum BpfAnon {
    Map(Arc<BpfMap>),
    Prog(Arc<BpfProg>),
    Btf(Arc<BpfBtf>),
    Link(Shared<BpfLink>),
    Stats,
}

fn clone_bpf_anon(a: &BpfAnon) -> BpfAnon {
    match a {
        BpfAnon::Map(m) => BpfAnon::Map(Arc::clone(m)),
        BpfAnon::Prog(p) => BpfAnon::Prog(Arc::clone(p)),
        BpfAnon::Btf(b) => BpfAnon::Btf(Arc::clone(b)),
        BpfAnon::Link(l) => BpfAnon::Link(l.clone()),
        BpfAnon::Stats => BpfAnon::Stats,
    }
}

impl Clone for BpfAnon {
    fn clone(&self) -> Self {
        clone_bpf_anon(self)
    }
}

enum BpfFsNode {
    Dir { parent: Ino, children: Vec<(String, Ino)>, mode: u32, uid: u32, gid: u32 },
    Pin { obj: BpfAnon, mode: u32, uid: u32, gid: u32 },
}

struct BpfFsTree {
    next_ino: Ino,
    nodes: Vec<(Ino, BpfFsNode)>,
}

exec static BPFFS: SpinLock<BpfFsTree> = SpinLock::new(&BPFFS_CLASS, BpfFsTree { next_ino: 2, nodes: Vec::new() });

pub struct BpfBtf {
    pub id: u32,
    pub nr_types: u32,
    pub data: Vec<u8>,
}

pub struct BpfLink {
    pub id: u32,
    pub link_type: u32,
    pub target_id: u64,
    pub attach_type: u32,
    pub is_map: bool,
    pub prog_id: AtomicU32Cell,
}

impl AnonFile for BpfAnon {
    fn name(&self) -> &'static str {
        match self {
            BpfAnon::Map(_) => "bpf-map",
            BpfAnon::Prog(_) => "bpf-prog",
            BpfAnon::Btf(_) => "bpf-btf",
            BpfAnon::Link(_) => "bpf-link",
            BpfAnon::Stats => "bpf-stats",
        }
    }
    fn anon_id(&self) -> u64 {
        match self {
            BpfAnon::Map(m) => (1u64 << 60) | (m.id as u64),
            BpfAnon::Prog(p) => (2u64 << 60) | (p.id as u64),
            BpfAnon::Btf(b) => (3u64 << 60) | (b.id as u64),
            BpfAnon::Link(l) => (4u64 << 60) | (Shared::get(l).id as u64),
            BpfAnon::Stats => 5u64 << 60,
        }
    }
    fn poll(&self) -> u16 {
        if let BpfAnon::Map(m) = self {
            if m.map_type == BPF_MAP_TYPE_RINGBUF {
                let g = m.storage.lock_irqsave();
                let st: &MapStorage = &*g;
                if let MapStorage::Ringbuf(rb) = st {
                    if !rb.frames.is_empty() {
                        let mut buf = [0u8; 8];
                        rb.frames[0].get().read_bytes(0, &mut buf);
                        if rb.producer_pos != u64_from_le(buf) {
                            return POLLIN;
                        } else {
                            return 0;
                        }
                    }
                }
            }
            return POLLIN | POLLOUT;
        }
        POLLIN
    }
}

impl BpfAnon {
    fn drop_inner(&mut self) {
        match self {
            BpfAnon::Link(l) => {
                if Shared::strong_count(l) == 1 {
                    let lr = l.get();
                    {
                        let mut gl = BPF_LINKS.lock_irqsave();
                        reg_remove_u32(&mut gl, lr.id);
                    }
                    let pid = lr.prog_id.load();
                    #[verifier::truncate]
                    let map_id = lr.target_id as u32;
                    let m_opt = {
                        let gm = BPF_MAPS.lock_irqsave();
                        reg_get_arc(&gm, map_id)
                    };
                    if let Some(m) = m_opt {
                        if m.map_type == BPF_MAP_TYPE_SOCKMAP || m.map_type == BPF_MAP_TYPE_SOCKHASH {
                            let mut sp = m.sock_progs.lock_irqsave();
                            match lr.attach_type {
                                BPF_SK_MSG_VERDICT => sp[0] = None,
                                BPF_SK_SKB_STREAM_PARSER => sp[1] = None,
                                BPF_SK_SKB_STREAM_VERDICT => sp[2] = None,
                                _ => {}
                            }
                        }
                    }
                    let cg_active = {
                        let mut cg = CGROUP_ATTACH.lock_irqsave();
                        cg_remove_prog(&mut cg, lr.target_id, lr.attach_type, pid);
                        recompute_cgroup_bpf_mask(&cg)
                    };
                    crate::cgroup::rebuild_bpf_type_buckets(cg_active.as_slice());
                    {
                        let mut tg = TRACE_ATTACH.lock_irqsave();
                        trace_remove_prog(&mut tg, lr.attach_type, lr.target_id, pid);
                        TRACE_ATTACH_COUNT.store(trace_count_progs(&tg));
                    }
                }
            }
            BpfAnon::Stats => {
                let _ = BPF_STATS_REFCNT.fetch_sub(1);
            }
            _ => {}
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for BpfAnon {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

// ---- BPF Maps & Ringbuf & Sockmap ------------------------------------------------------

#[derive(Clone, Copy)]
pub(crate) struct SockSlot {
    cookie: u64,
    _meta: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SockMapDecision {
    pub verdict: i32,
    pub target_cookie: u64,
    pub flags: u64,
    pub apply_bytes: u32,
    pub cork_bytes: u32,
}

const SOCKMAP_PASS: SockMapDecision = SockMapDecision {
    verdict: 1,
    target_cookie: 0,
    flags: 0,
    apply_bytes: 0,
    cork_bytes: 0,
};

pub(crate) struct RingbufState {
    max_entries: usize,
    frames: Arc<Vec<Shared<Frame>>>,
    producer_pos: u64,
}

pub(crate) enum MapStorage {
    Hash(Vec<(Vec<u8>, Vec<u8>)>),
    LruHash { map: Vec<(Vec<u8>, (u64, Vec<u8>))>, seq: u64 },
    PerCpuHash(Vec<(Vec<u8>, Vec<Vec<u8>>)>),
    LruPerCpuHash { map: Vec<(Vec<u8>, (u64, Vec<Vec<u8>>))>, seq: u64 },
    Array(Vec<Vec<u8>>),
    PerCpuArray(Vec<Vec<Vec<u8>>>),
    LpmTrie(Vec<(u32, Vec<u8>, Vec<u8>)>),
    SockMap(Vec<Option<SockSlot>>),
    SockHash(Vec<(Vec<u8>, SockSlot)>),
    Ringbuf(RingbufState),
}

pub struct BpfMap {
    pub id: u32,
    pub map_type: u32,
    pub key_size: u32,
    pub value_size: u32,
    pub max_entries: u32,
    pub map_flags: u32,
    pub name: [u8; 16],
    pub(crate) btf_id: AtomicU32Cell,
    pub(crate) frozen: AtomicBoolCell,
    pub(crate) entry_count: AtomicU32Cell,
    pub(crate) fast_array_u64: Option<Vec<AtomicU64Cell>>,
    pub(crate) mmap_frames: Option<Arc<Vec<Shared<Frame>>>>,
    pub(crate) rb_hub: Option<PollHub>,
    pub(crate) sock_progs: SpinLock<[Option<u32>; 3]>,
    pub(crate) storage: SpinLock<MapStorage>,
}

fn mmap_frames_rw(frames: &[Shared<Frame>], byte_off: usize, write: bool, ro: &[u8], rw: &mut [u8])
    ensures
        final(rw)@.len() == old(rw)@.len(),
{
    let len = if write { ro.len() } else { rw.len() };
    let mut pos = byte_off;
    let mut idx: usize = 0;
    while idx < len
        invariant
            0 <= idx <= len,
            rw@.len() == old(rw)@.len(),
            write ==> ro@.len() == len,
            !write ==> rw@.len() == len,
        decreases len - idx,
    {
        let pg = pos / 4096;
        let pgoff = pos % 4096;
        if pg >= frames.len() {
            break;
        }
        let chunk = min_usize(len - idx, 4096 - pgoff);
        proof {
            assert(pgoff < 4096usize);
            assert(chunk >= 1usize);
        }
        if write {
            frames[pg].get().write_bytes(pgoff, &ro[idx..idx + chunk]);
        } else {
            frames[pg].get().read_bytes(pgoff, &mut rw[idx..idx + chunk]);
        }
        idx += chunk;
        pos = pos.saturating_add(chunk);
    }
}

impl BpfMap {
    /// Unified map operation: `op = 0` lookup, `1` update, `2` delete.
    fn op(&self, kind: u8, key: &[u8], val: &[u8], flags: u64, cpu_opt: Option<usize>) -> Result<Vec<u8>, i32> {
        let p_cpus = crate::smp::possible();
        let ncpus = max_usize(p_cpus, 1);
        let stride = percpu_stride(self.value_size);
        let vsz = self.value_size as usize;
        let max_e = if self.map_type == BPF_MAP_TYPE_SK_STORAGE && self.max_entries == 0 {
            4096usize
        } else {
            self.max_entries as usize
        };

        if kind == 0 {
            if let Some(ref cells) = self.fast_array_u64 {
                if (self.map_type == BPF_MAP_TYPE_ARRAY || self.map_type == BPF_MAP_TYPE_PERCPU_ARRAY)
                    && vsz >= 8 && (vsz % 8) == 0
                {
                    let words = vsz / 8;
                    let idx = g32(key, 0) as usize;
                    if idx >= max_e {
                        return Err(ENOENT);
                    }
                    if self.map_type == BPF_MAP_TYPE_ARRAY {
                        let base = idx.saturating_mul(words);
                        if base <= cells.len() && words <= cells.len() - base {
                            let mut out = vec_zeroed(vsz);
                            let mut wi: usize = 0;
                            while wi < words
                                invariant
                                    0 <= wi <= words,
                                    base + words <= cells@.len(),
                                    base + words <= usize::MAX,
                                    out@.len() == vsz,
                                decreases words - wi,
                            {
                                p64(&mut out, wi.saturating_mul(8), cells[base + wi].load_relaxed());
                                wi += 1;
                            }
                            return Ok(out);
                        }
                    } else if let Some(c) = cpu_opt {
                        let ci = if c < ncpus { c } else { 0 };
                        let base = idx.saturating_mul(ncpus).saturating_add(ci).saturating_mul(words);
                        if base <= cells.len() && words <= cells.len() - base {
                            let mut out = vec_zeroed(vsz);
                            let mut wi: usize = 0;
                            while wi < words
                                invariant
                                    0 <= wi <= words,
                                    base + words <= cells@.len(),
                                    base + words <= usize::MAX,
                                    out@.len() == vsz,
                                decreases words - wi,
                            {
                                p64(&mut out, wi.saturating_mul(8), cells[base + wi].load_relaxed());
                                wi += 1;
                            }
                            return Ok(out);
                        }
                    } else if let Some(total) = mul_checked_usize(stride, ncpus) {
                        let mut out = vec_zeroed(total);
                        let mut c: usize = 0;
                        let mut row_off: usize = 0;
                        while c < ncpus
                            invariant
                                0 <= c <= ncpus,
                                out@.len() == total,
                            decreases ncpus - c,
                        {
                            let base = idx.saturating_mul(ncpus).saturating_add(c).saturating_mul(words);
                            if base <= cells.len() && words <= cells.len() - base {
                                let mut wi: usize = 0;
                                while wi < words
                                    invariant
                                        0 <= wi <= words,
                                        base + words <= cells@.len(),
                                        base + words <= usize::MAX,
                                        out@.len() == total,
                                    decreases words - wi,
                                {
                                    p64(&mut out, row_off.saturating_add(wi.saturating_mul(8)), cells[base + wi].load_relaxed());
                                    wi += 1;
                                }
                            }
                            c += 1;
                            row_off = row_off.saturating_add(stride);
                        }
                        return Ok(out);
                    }
                }
            }
        }

        if kind == 0 && flags != 0 && flags != 4 {
            return Err(EINVAL);
        }
        let base_flags = if kind == 1 {
            if (flags & !4u64) > BPF_EXIST || (flags & !7u64) != 0 {
                return Err(EINVAL);
            }
            flags & !4u64
        } else {
            0
        };
        let mut special_val: Option<Vec<u8>> = None;
        let mut sock_cookie_opt: Option<u64> = None;
        if kind == 1 {
            if self.map_type == BPF_MAP_TYPE_PROG_ARRAY {
                #[verifier::truncate]
                let pfd = g32(val, 0) as i32;
                let p = prog_from_fd(pfd)?;
                special_val = Some(vec_from_slice(&u32_to_le(p.id)));
            } else if self.map_type == BPF_MAP_TYPE_PERF_EVENT_ARRAY {
                #[verifier::truncate]
                let pe_fd = g32(val, 0) as i32;
                let f = file(pe_fd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(pe) = a.as_perf_event() else { return Err(EBADF); };
                #[verifier::truncate]
                let pe_id32 = pe.id as u32;
                special_val = Some(vec_from_slice(&u32_to_le(pe_id32)));
            } else if self.map_type == BPF_MAP_TYPE_SOCKMAP || self.map_type == BPF_MAP_TYPE_SOCKHASH {
                #[verifier::truncate]
                let sfd = if self.value_size == 4 { g32(val, 0) as i32 } else { g64(val, 0) as i32 };
                let f = file(sfd)?;
                let process::Kind::Socket(sk) = &f.kind else { return Err(EBADF); };
                sock_cookie_opt = Some(sk.0.common().cookie);
                crate::net::BPF_SOCKMAP_ACTIVE.store(true);
            }
        }

        let mut g = self.storage.lock_irqsave();
        let st: &mut MapStorage = &mut *g;
        match (kind, st) {
            (0, MapStorage::Hash(m)) => {
                match kv_find(m.as_slice(), key) {
                    Some(i) => Ok(vec_from_slice(m[i].1.as_slice())),
                    None => Err(ENOENT),
                }
            }
            (0, MapStorage::LruHash { map, seq }) => {
                *seq = seq.wrapping_add(1);
                match kv_find(map.as_slice(), key) {
                    Some(i) => {
                        map[i].1.0 = *seq;
                        Ok(vec_from_slice(map[i].1.1.as_slice()))
                    }
                    None => Err(ENOENT),
                }
            }
            (0, MapStorage::PerCpuHash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                let slices = &m[i].1;
                if let Some(c) = cpu_opt {
                    let idx = if c < slices.len() { c } else { 0 };
                    if idx >= slices.len() { return Err(ENOENT); }
                    return Ok(vec_from_slice(slices[idx].as_slice()));
                }
                Ok(gather_percpu_slices(slices.as_slice(), stride, vsz, ncpus))
            }
            (0, MapStorage::LruPerCpuHash { map, seq }) => {
                *seq = seq.wrapping_add(1);
                let Some(i) = kv_find(map.as_slice(), key) else { return Err(ENOENT); };
                map[i].1.0 = *seq;
                let slices = &map[i].1.1;
                if let Some(c) = cpu_opt {
                    let idx = if c < slices.len() { c } else { 0 };
                    if idx >= slices.len() { return Err(ENOENT); }
                    return Ok(vec_from_slice(slices[idx].as_slice()));
                }
                Ok(gather_percpu_slices(slices.as_slice(), stride, vsz, ncpus))
            }
            (0, MapStorage::Array(a)) => {
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(ENOENT); }
                if let Some(ref mf) = self.mmap_frames {
                    let mut out = vec_zeroed(vsz);
                    let elem_sz = align8_usize(vsz);
                    mmap_frames_rw(mf.as_slice(), idx.saturating_mul(elem_sz), false, &[], &mut out);
                    Ok(out)
                } else {
                    Ok(vec_from_slice(a[idx].as_slice()))
                }
            }
            (0, MapStorage::PerCpuArray(a)) => {
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(ENOENT); }
                let slices = &a[idx];
                if let Some(c) = cpu_opt {
                    let ci = if c < slices.len() { c } else { 0 };
                    if ci >= slices.len() { return Err(ENOENT); }
                    return Ok(vec_from_slice(slices[ci].as_slice()));
                }
                Ok(gather_percpu_slices(slices.as_slice(), stride, vsz, ncpus))
            }
            (0, MapStorage::LpmTrie(entries)) => {
                let mut best_idx: Option<usize> = None;
                let mut best_plen: u32 = 0;
                let mut i: usize = 0;
                while i < entries.len()
                    invariant
                        0 <= i <= entries@.len(),
                        best_idx.is_some() ==> best_idx.unwrap() < entries@.len(),
                    decreases entries@.len() - i,
                {
                    let plen = entries[i].0;
                    if lpm_prefix_matches(key, entries[i].1.as_slice(), plen) {
                        if best_idx.is_none() || plen >= best_plen {
                            best_idx = Some(i);
                            best_plen = plen;
                        }
                    }
                    i += 1;
                }
                match best_idx {
                    Some(bi) => Ok(vec_from_slice(entries[bi].2.as_slice())),
                    None => Err(ENOENT),
                }
            }
            (0, MapStorage::SockMap(a)) => {
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(ENOENT); }
                let Some(sl) = a[idx] else { return Err(ENOENT); };
                let mut out = vec_zeroed(vsz);
                if vsz == 4 {
                    #[verifier::truncate]
                    let c32 = sl.cookie as u32;
                    p32(&mut out, 0, c32);
                } else {
                    p64(&mut out, 0, sl.cookie);
                }
                Ok(out)
            }
            (0, MapStorage::SockHash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                let sl = m[i].1;
                let mut out = vec_zeroed(vsz);
                if vsz == 4 {
                    #[verifier::truncate]
                    let c32 = sl.cookie as u32;
                    p32(&mut out, 0, c32);
                } else {
                    p64(&mut out, 0, sl.cookie);
                }
                Ok(out)
            }

            (1, MapStorage::Hash(m)) => {
                if val.len() < vsz { return Err(EINVAL); }
                let ex = kv_find(m.as_slice(), key);
                if (base_flags == BPF_NOEXIST && ex.is_some()) || (base_flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                match ex {
                    Some(i) => {
                        m[i].1 = vec_from_slice(&val[..vsz]);
                    }
                    None => {
                        let eff_max = if self.map_type == BPF_MAP_TYPE_SK_STORAGE && max_e == 0 {
                            MAX_BPF_ENTRIES as usize
                        } else {
                            max_e
                        };
                        if m.len() >= eff_max { return Err(E2BIG); }
                        m.push((vec_from_slice(key), vec_from_slice(&val[..vsz])));
                        #[verifier::truncate]
                        let ec = m.len() as u32;
                        self.entry_count.store(ec);
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::LruHash { map, seq }) => {
                if val.len() < vsz { return Err(EINVAL); }
                *seq = seq.wrapping_add(1);
                let ex = kv_find(map.as_slice(), key);
                if (base_flags == BPF_NOEXIST && ex.is_some()) || (base_flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                match ex {
                    Some(i) => {
                        map[i].1 = (*seq, vec_from_slice(&val[..vsz]));
                    }
                    None => {
                        if map.len() >= max_e {
                            kv_lru_evict(map);
                        }
                        map.push((vec_from_slice(key), (*seq, vec_from_slice(&val[..vsz]))));
                        #[verifier::truncate]
                        let ec = map.len() as u32;
                        self.entry_count.store(ec);
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::PerCpuHash(m)) => {
                let ex = kv_find(m.as_slice(), key);
                if (base_flags == BPF_NOEXIST && ex.is_some()) || (base_flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                if let Some(c) = cpu_opt {
                    if val.len() < vsz { return Err(EINVAL); }
                    match ex {
                        Some(i) => write_percpu_cpu(&mut m[i].1, c, val, vsz),
                        None => {
                            if m.len() >= max_e { return Err(E2BIG); }
                            let mut per = make_zero_percpu(ncpus, vsz);
                            write_percpu_cpu(&mut per, c, val, vsz);
                            m.push((vec_from_slice(key), per));
                            #[verifier::truncate]
                            let ec = m.len() as u32;
                            self.entry_count.store(ec);
                        }
                    }
                } else {
                    if ex.is_none() && m.len() >= max_e { return Err(E2BIG); }
                    let per = split_percpu_val(val, stride, vsz, ncpus);
                    match ex {
                        Some(i) => m[i].1 = per,
                        None => {
                            m.push((vec_from_slice(key), per));
                            #[verifier::truncate]
                            let ec = m.len() as u32;
                            self.entry_count.store(ec);
                        }
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::LruPerCpuHash { map, seq }) => {
                *seq = seq.wrapping_add(1);
                let ex = kv_find(map.as_slice(), key);
                if (base_flags == BPF_NOEXIST && ex.is_some()) || (base_flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                if ex.is_none() && map.len() >= max_e {
                    kv_lru_evict(map);
                }
                if let Some(c) = cpu_opt {
                    if val.len() < vsz { return Err(EINVAL); }
                    let idx_after = kv_find(map.as_slice(), key);
                    match idx_after {
                        Some(i) => {
                            map[i].1.0 = *seq;
                            write_percpu_cpu(&mut map[i].1.1, c, val, vsz);
                        }
                        None => {
                            let mut per = make_zero_percpu(ncpus, vsz);
                            write_percpu_cpu(&mut per, c, val, vsz);
                            map.push((vec_from_slice(key), (*seq, per)));
                        }
                    }
                } else {
                    let per = split_percpu_val(val, stride, vsz, ncpus);
                    let idx_after = kv_find(map.as_slice(), key);
                    match idx_after {
                        Some(i) => map[i].1 = (*seq, per),
                        None => map.push((vec_from_slice(key), (*seq, per))),
                    }
                }
                #[verifier::truncate]
                let ec = map.len() as u32;
                self.entry_count.store(ec);
                Ok(Vec::new())
            }
            (1, MapStorage::Array(a)) => {
                if base_flags == BPF_NOEXIST { return Err(EEXIST); }
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(E2BIG); }
                let src = match special_val {
                    Some(ref sv) => sv.as_slice(),
                    None => val,
                };
                if src.len() < vsz || a[idx].len() < vsz { return Err(EINVAL); }
                slice_copy(&mut a[idx], 0, src, 0, vsz);
                if let Some(ref mf) = self.mmap_frames {
                    let elem_sz = align8_usize(vsz);
                    mmap_frames_rw(mf.as_slice(), idx.saturating_mul(elem_sz), true, &src[..vsz], &mut []);
                }
                if let Some(ref cells) = self.fast_array_u64 {
                    if vsz >= 8 && (vsz % 8) == 0 {
                        let words = vsz / 8;
                        let base = idx.saturating_mul(words);
                        if base <= cells.len() && words <= cells.len() - base {
                            let mut wi: usize = 0;
                            while wi < words
                                invariant 0 <= wi <= words, base + words <= cells@.len(), base + words <= usize::MAX,
                                decreases words - wi,
                            {
                                cells[base + wi].store(g64(src, wi.saturating_mul(8)));
                                wi += 1;
                            }
                        }
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::PerCpuArray(a)) => {
                if base_flags == BPF_NOEXIST { return Err(EEXIST); }
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(E2BIG); }
                if let Some(c) = cpu_opt {
                    if val.len() < vsz { return Err(EINVAL); }
                    write_percpu_cpu(&mut a[idx], c, val, vsz);
                    if let Some(ref cells) = self.fast_array_u64 {
                        if vsz >= 8 && (vsz % 8) == 0 {
                            let words = vsz / 8;
                            let ci = if c < ncpus { c } else { 0 };
                            let base = idx.saturating_mul(ncpus).saturating_add(ci).saturating_mul(words);
                            if base <= cells.len() && words <= cells.len() - base {
                                let mut wi: usize = 0;
                                while wi < words
                                    invariant 0 <= wi <= words, base + words <= cells@.len(), base + words <= usize::MAX,
                                    decreases words - wi,
                                {
                                    cells[base + wi].store(g64(val, wi.saturating_mul(8)));
                                    wi += 1;
                                }
                            }
                        }
                    }
                } else {
                    write_percpu_all(&mut a[idx], val, stride, vsz, ncpus);
                    if let Some(ref cells) = self.fast_array_u64 {
                        if vsz >= 8 && (vsz % 8) == 0 {
                            let words = vsz / 8;
                            let mut c: usize = 0;
                            let mut row_off: usize = 0;
                            while c < ncpus
                                invariant 0 <= c <= ncpus,
                                decreases ncpus - c,
                            {
                                let base = idx.saturating_mul(ncpus).saturating_add(c).saturating_mul(words);
                                if base <= cells.len() && words <= cells.len() - base {
                                    let mut wi: usize = 0;
                                    while wi < words
                                        invariant 0 <= wi <= words, base + words <= cells@.len(), base + words <= usize::MAX,
                                        decreases words - wi,
                                    {
                                        cells[base + wi].store(g64(val, row_off.saturating_add(wi.saturating_mul(8))));
                                        wi += 1;
                                    }
                                }
                                c += 1;
                                row_off = row_off.saturating_add(stride);
                            }
                        }
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::LpmTrie(entries)) => {
                if key.len() < 4 || val.len() < vsz || self.key_size < 4 { return Err(EINVAL); }
                let plen = g32(key, 0);
                if (plen as u64) > ((self.key_size - 4) as u64) * 8u64 { return Err(EINVAL); }
                let mut found: Option<usize> = None;
                let mut i: usize = 0;
                while i < entries.len()
                    invariant
                        0 <= i <= entries@.len(),
                        found.is_some() ==> found.unwrap() < entries@.len(),
                    decreases entries@.len() - i,
                {
                    if entries[i].0 == plen && lpm_prefix_matches(key, entries[i].1.as_slice(), plen) {
                        found = Some(i);
                        break;
                    }
                    i += 1;
                }
                match found {
                    Some(fi) => {
                        if base_flags == BPF_NOEXIST { return Err(EEXIST); }
                        entries[fi].2 = vec_from_slice(&val[..vsz]);
                    }
                    None => {
                        if base_flags == BPF_EXIST { return Err(ENOENT); }
                        if entries.len() >= max_e { return Err(E2BIG); }
                        entries.push((plen, vec_from_slice(key), vec_from_slice(&val[..vsz])));
                        #[verifier::truncate]
                        let ec = entries.len() as u32;
                        self.entry_count.store(ec);
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::SockMap(a)) => {
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(E2BIG); }
                let occ = a[idx].is_some();
                if (base_flags == BPF_NOEXIST && occ) || (base_flags == BPF_EXIST && !occ) {
                    return Err(if occ { EEXIST } else { ENOENT });
                }
                let Some(cookie) = sock_cookie_opt else { return Err(EBADF); };
                a[idx] = Some(SockSlot { cookie, _meta: 0 });
                Ok(Vec::new())
            }
            (1, MapStorage::SockHash(m)) => {
                let ex = kv_find(m.as_slice(), key);
                if (base_flags == BPF_NOEXIST && ex.is_some()) || (base_flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                let Some(cookie) = sock_cookie_opt else { return Err(EBADF); };
                match ex {
                    Some(i) => m[i].1 = SockSlot { cookie, _meta: 0 },
                    None => {
                        if m.len() >= max_e { return Err(E2BIG); }
                        m.push((vec_from_slice(key), SockSlot { cookie, _meta: 0 }));
                        #[verifier::truncate]
                        let ec = m.len() as u32;
                        self.entry_count.store(ec);
                    }
                }
                Ok(Vec::new())
            }

            (2, MapStorage::Hash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                m.remove(i);
                #[verifier::truncate]
                let ec = m.len() as u32;
                self.entry_count.store(ec);
                Ok(Vec::new())
            }
            (2, MapStorage::LruHash { map, .. }) => {
                let Some(i) = kv_find(map.as_slice(), key) else { return Err(ENOENT); };
                map.remove(i);
                #[verifier::truncate]
                let ec = map.len() as u32;
                self.entry_count.store(ec);
                Ok(Vec::new())
            }
            (2, MapStorage::PerCpuHash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                m.remove(i);
                #[verifier::truncate]
                let ec = m.len() as u32;
                self.entry_count.store(ec);
                Ok(Vec::new())
            }
            (2, MapStorage::LruPerCpuHash { map, .. }) => {
                let Some(i) = kv_find(map.as_slice(), key) else { return Err(ENOENT); };
                map.remove(i);
                #[verifier::truncate]
                let ec = map.len() as u32;
                self.entry_count.store(ec);
                Ok(Vec::new())
            }
            (2, MapStorage::LpmTrie(entries)) => {
                if key.len() < 4 { return Err(EINVAL); }
                let plen = g32(key, 0);
                let mut i: usize = 0;
                while i < entries.len()
                    invariant
                        0 <= i <= entries@.len(),
                    decreases entries@.len() - i,
                {
                    if entries[i].0 == plen && bytes_eq(entries[i].1.as_slice(), key) {
                        entries.remove(i);
                        #[verifier::truncate]
                        let ec = entries.len() as u32;
                        self.entry_count.store(ec);
                        return Ok(Vec::new());
                    }
                    i += 1;
                }
                Err(ENOENT)
            }
            (2, MapStorage::SockMap(a)) => {
                let idx = g32(key, 0) as usize;
                if idx >= a.len() || a[idx].is_none() {
                    return Err(ENOENT);
                }
                a[idx] = None;
                Ok(Vec::new())
            }
            (2, MapStorage::SockHash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                m.remove(i);
                #[verifier::truncate]
                let ec = m.len() as u32;
                self.entry_count.store(ec);
                Ok(Vec::new())
            }
            _ => Err(EINVAL),
        }
    }
}

pub fn mmap_ringbuf(map: &BpfMap, off: u64, len: u64) -> Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize), i32> {
    if (off % 4096) != 0 || len == 0 || (len % 4096) != 0 {
        return Err(EINVAL);
    }
    let start_pg = (off / 4096) as usize;
    let nr_pg = (len / 4096) as usize;
    if let Some(ref mf) = map.mmap_frames {
        let total = mf.len();
        if start_pg > total || nr_pg > total - start_pg {
            return Err(EINVAL);
        }
        return Ok(("[bpf-array]", Arc::clone(mf), start_pg));
    }
    let g = map.storage.lock_irqsave();
    let st: &MapStorage = &*g;
    let MapStorage::Ringbuf(rb) = st else { return Err(ENODEV); };
    let total = rb.frames.len();
    if start_pg > total || nr_pg > total - start_pg {
        return Err(EINVAL);
    }
    Ok(("[bpf-ringbuf]", Arc::clone(&rb.frames), start_pg))
}

// ---- eBPF Program Registry, Verifier Driver, Interpreter & JIT Runtime -----------------

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct FastAcctOp {
    pub map_idx: usize,
    pub key: usize,
    pub word_off: usize,
    pub add_skb_len: bool,
    pub const_imm: u64,
}

#[derive(Clone)]
pub(crate) struct FastCgroupAcct {
    pub ops: Vec<FastAcctOp>,
    pub require_empty_maps: Vec<usize>,
    pub ret_val: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum AcctAbs {
    Unknown,
    Ctx,
    SkbLen,
    Const(u64),
    StackPtr(i16),
    MapFd(usize),
    MapVal { map_idx: usize, key: usize },
    AlwaysNull,
}

fn compile_fast_cgroup_acct(
    prog_type: u32,
    insns: &[BpfInsn],
    maps: &[(usize, Arc<BpfMap>)],
    fast_array_only: bool,
) -> Option<FastCgroupAcct> {
    if prog_type != BPF_PROG_TYPE_CGROUP_SKB || !fast_array_only || insns.is_empty() || insns.len() > MAX_BPF_INSNS {
        return None;
    }
    let mut regs = [AcctAbs::Unknown; 11];
    regs[1] = AcctAbs::Ctx;
    regs[10] = AcctAbs::StackPtr(0);
    let mut stk_off = [0i16; 8];
    let mut stk_sz = [0u8; 8];
    let mut stk_val = [AcctAbs::Unknown; 8];
    let mut ops: Vec<FastAcctOp> = Vec::new();
    let mut require_empty_maps: Vec<usize> = Vec::new();

    let mut pc: usize = 0;
    let mut budget: usize = MAX_BPF_INSNS;
    while pc < insns.len() && budget > 0
        invariant
            0 <= budget <= MAX_BPF_INSNS,
            insns@.len() <= MAX_BPF_INSNS,
        decreases budget,
    {
        budget -= 1;
        let ins = insns[pc];
        if !ins.regs_valid() {
            return None;
        }
        if ins.code == 0x18 {
            if pc + 1 >= insns.len() {
                return None;
            }
            if ins.src() == 0 {
                #[verifier::truncate]
                let lo32 = ins.imm as u32;
                let lo = lo32 as u64;
                #[verifier::truncate]
                let hi32 = insns[pc + 1].imm as u32;
                let hi = hi32 as u64;
                regs[ins.dst()] = AcctAbs::Const(lo | (hi << 32));
            } else if ins.src() == BPF_PSEUDO_MAP_FD {
                let mut found_fi: Option<usize> = None;
                let mut fi: usize = 0;
                while fi < maps.len()
                    invariant
                        0 <= fi <= maps@.len(),
                        found_fi.is_some() ==> found_fi.unwrap() < maps@.len(),
                    decreases maps@.len() - fi,
                {
                    if maps[fi].0 == pc {
                        found_fi = Some(fi);
                        break;
                    }
                    fi += 1;
                }
                let fidx = found_fi?;
                regs[ins.dst()] = AcctAbs::MapFd(fidx);
            } else {
                return None;
            }
            pc += 2;
            continue;
        }
        match ins.class() {
            BPF_ALU64 | BPF_ALU => {
                let is64 = ins.class() == BPF_ALU64;
                let op = ins.op();
                if op == BPF_MOV {
                    if ins.off != 0 {
                        return None;
                    }
                    let src_v = if ins.is_src_reg() {
                        regs[ins.src()]
                    } else if is64 {
                        AcctAbs::Const((ins.imm as i64) as u64)
                    } else {
                        #[verifier::truncate]
                        let imm32 = ins.imm as u32;
                        AcctAbs::Const(imm32 as u64)
                    };
                    regs[ins.dst()] = if is64 {
                        src_v
                    } else {
                        match src_v {
                            AcctAbs::Const(c) => {
                                #[verifier::truncate]
                                let c32 = c as u32;
                                AcctAbs::Const(c32 as u64)
                            }
                            AcctAbs::SkbLen => AcctAbs::SkbLen,
                            _ => AcctAbs::Unknown,
                        }
                    };
                } else if is64 && (op == BPF_ADD || op == BPF_SUB) && matches!(regs[ins.dst()], AcctAbs::StackPtr(_)) {
                    let cur_off = match regs[ins.dst()] {
                        AcctAbs::StackPtr(o) => o,
                        _ => 0,
                    };
                    let delta_opt: Option<i64> = if ins.is_src_reg() {
                        match regs[ins.src()] {
                            AcctAbs::Const(c) => Some(c as i64),
                            _ => None,
                        }
                    } else {
                        Some(ins.imm as i64)
                    };
                    regs[ins.dst()] = match delta_opt {
                        Some(d) => {
                            let noff = if op == BPF_ADD { (cur_off as i64).checked_add(d) } else { (cur_off as i64).checked_sub(d) };
                            match noff {
                                Some(v) if v >= (i16::MIN as i64) && v <= (i16::MAX as i64) => AcctAbs::StackPtr(v as i16),
                                _ => AcctAbs::Unknown,
                            }
                        }
                        None => AcctAbs::Unknown,
                    };
                } else {
                    let a_opt = match regs[ins.dst()] {
                        AcctAbs::Const(c) => Some(c),
                        _ => None,
                    };
                    let b_opt = if ins.is_src_reg() {
                        match regs[ins.src()] {
                            AcctAbs::Const(c) => Some(c),
                            _ => None,
                        }
                    } else {
                        Some((ins.imm as i64) as u64)
                    };
                    regs[ins.dst()] = match (a_opt, b_opt) {
                        (Some(a), Some(b)) => {
                            if is64 {
                                match eval_alu64_word(op, a, b) {
                                    Ok(v) => AcctAbs::Const(v),
                                    Err(_) => return None,
                                }
                            } else {
                                #[verifier::truncate]
                                let a32 = a as u32;
                                #[verifier::truncate]
                                let b32 = b as u32;
                                match eval_alu32_word(op, a32, b32) {
                                    Ok(v) => AcctAbs::Const(v as u64),
                                    Err(_) => return None,
                                }
                            }
                        }
                        _ => AcctAbs::Unknown,
                    };
                }
                pc += 1;
            }
            BPF_LDX => {
                if ins.mode() != BPF_MEM {
                    return None;
                }
                let Ok(sz) = insn_mem_bytes(ins.size()) else { return None; };
                match regs[ins.src()] {
                    AcctAbs::Ctx => {
                        if ins.off == 0 && sz == 4 {
                            regs[ins.dst()] = AcctAbs::SkbLen;
                        } else if ins.off >= 0 && sz > 0 && (ins.off as i64) + sz <= 24 {
                            regs[ins.dst()] = AcctAbs::Unknown;
                        } else {
                            return None;
                        }
                    }
                    AcctAbs::StackPtr(so) => {
                        let Some(eff) = so.checked_add(ins.off) else { return None; };
                        let mut loaded = AcctAbs::Unknown;
                        let mut si: usize = 0;
                        while si < 8
                            invariant 0 <= si <= 8,
                            decreases 8 - si,
                        {
                            if (stk_sz[si] as i64) == sz && stk_off[si] == eff {
                                loaded = stk_val[si];
                                break;
                            }
                            si += 1;
                        }
                        regs[ins.dst()] = loaded;
                    }
                    _ => return None,
                }
                pc += 1;
            }
            BPF_ST | BPF_STX => {
                let Ok(sz_u) = insn_mem_bytes(ins.size()) else { return None; };
                if ins.mode() == BPF_ATOMIC {
                    if ins.class() != BPF_STX || sz_u != 8 || ins.imm != 0 {
                        return None;
                    }
                    let AcctAbs::MapVal { map_idx, key } = regs[ins.dst()] else {
                        return None;
                    };
                    if map_idx >= maps.len() || ins.off < 0 || (ins.off as usize & 7usize) != 0 {
                        return None;
                    }
                    let boff = ins.off as usize;
                    let m = &maps[map_idx].1;
                    let vsz = m.value_size as usize;
                    if boff > vsz || vsz - boff < 8usize || m.fast_array_u64.is_none() {
                        return None;
                    }
                    let word_off = boff >> 3usize;
                    match regs[ins.src()] {
                        AcctAbs::SkbLen => ops.push(FastAcctOp {
                            map_idx,
                            key,
                            word_off,
                            add_skb_len: true,
                            const_imm: 0,
                        }),
                        AcctAbs::Const(c) => ops.push(FastAcctOp {
                            map_idx,
                            key,
                            word_off,
                            add_skb_len: false,
                            const_imm: c,
                        }),
                        _ => return None,
                    }
                } else if ins.mode() == BPF_MEM {
                    let AcctAbs::StackPtr(so) = regs[ins.dst()] else {
                        return None;
                    };
                    let Some(eff) = so.checked_add(ins.off) else { return None; };
                    if sz_u != 4 && sz_u != 8 {
                        return None;
                    }
                    let sz_u8: u8 = if sz_u == 4 { 4u8 } else { 8u8 };
                    let raw_v = if ins.class() == BPF_STX {
                        regs[ins.src()]
                    } else {
                        AcctAbs::Const((ins.imm as i64) as u64)
                    };
                    let stored_v = if sz_u == 4 {
                        match raw_v {
                            AcctAbs::Const(c) => {
                                #[verifier::truncate]
                                let c32 = c as u32;
                                AcctAbs::Const(c32 as u64)
                            }
                            AcctAbs::SkbLen => AcctAbs::SkbLen,
                            _ => AcctAbs::Unknown,
                        }
                    } else {
                        raw_v
                    };
                    let mut placed = false;
                    let mut empty_idx: Option<usize> = None;
                    let mut si: usize = 0;
                    while si < 8
                        invariant
                            0 <= si <= 8,
                            empty_idx.is_some() ==> empty_idx.unwrap() < 8usize,
                        decreases 8 - si,
                    {
                        if stk_sz[si] != 0 && stk_off[si] == eff {
                            stk_sz[si] = sz_u8;
                            stk_val[si] = stored_v;
                            placed = true;
                            break;
                        }
                        if stk_sz[si] == 0 && empty_idx.is_none() {
                            empty_idx = Some(si);
                        }
                        si += 1;
                    }
                    if !placed {
                        let slot = match empty_idx {
                            Some(idx) => idx,
                            None => 0usize,
                        };
                        stk_off[slot] = eff;
                        stk_sz[slot] = sz_u8;
                        stk_val[slot] = stored_v;
                    }
                } else {
                    return None;
                }
                pc += 1;
            }
            BPF_JMP | BPF_JMP32 => {
                let op = ins.op();
                if op == BPF_EXIT {
                    let AcctAbs::Const(rv) = regs[0] else {
                        return None;
                    };
                    if ops.is_empty() {
                        return None;
                    }
                    #[verifier::truncate]
                    let ret_val = rv as u32;
                    return Some(FastCgroupAcct { ops, require_empty_maps, ret_val });
                } else if op == BPF_CALL {
                    if ins.src() != 0 || ins.imm != BPF_FUNC_MAP_LOOKUP_ELEM {
                        return None;
                    }
                    let AcctAbs::MapFd(fi) = regs[1] else {
                        return None;
                    };
                    let AcctAbs::StackPtr(koff) = regs[2] else {
                        return None;
                    };
                    if fi >= maps.len() {
                        return None;
                    }
                    let m = &maps[fi].1;
                    let ksz = m.key_size as usize;
                    if let Some(ref cells) = m.fast_array_u64 {
                        let _ = cells;
                        if ksz == 0 || ksz > 8 {
                            return None;
                        }
                        let mut found_k: Option<u64> = None;
                        let mut si: usize = 0;
                        while si < 8
                            invariant 0 <= si <= 8,
                            decreases 8 - si,
                        {
                            if stk_sz[si] != 0 && stk_off[si] == koff {
                                if let AcctAbs::Const(kc) = stk_val[si] {
                                    found_k = Some(kc);
                                }
                                break;
                            }
                            si += 1;
                        }
                        let kc = found_k?;
                        let idx: usize = if ksz <= 4 {
                            #[verifier::truncate]
                            let k32 = kc as u32;
                            k32 as usize
                        } else {
                            kc as usize
                        };
                        let vsz = m.value_size as usize;
                        if idx >= (m.max_entries as usize) || vsz < 8 || (vsz & 7) != 0 {
                            return None;
                        }
                        regs[0] = AcctAbs::MapVal { map_idx: fi, key: idx };
                    } else if m.map_type == BPF_MAP_TYPE_HASH
                        || m.map_type == BPF_MAP_TYPE_LRU_HASH
                        || m.map_type == BPF_MAP_TYPE_PERCPU_HASH
                        || m.map_type == BPF_MAP_TYPE_LRU_PERCPU_HASH
                        || m.map_type == BPF_MAP_TYPE_LPM_TRIE
                    {
                        let mut seen = false;
                        let mut ri: usize = 0;
                        while ri < require_empty_maps.len()
                            invariant 0 <= ri <= require_empty_maps@.len(),
                            decreases require_empty_maps@.len() - ri,
                        {
                            if require_empty_maps[ri] == fi {
                                seen = true;
                                break;
                            }
                            ri += 1;
                        }
                        if !seen {
                            require_empty_maps.push(fi);
                        }
                        regs[0] = AcctAbs::AlwaysNull;
                    } else {
                        return None;
                    }
                    regs[1] = AcctAbs::Unknown;
                    regs[2] = AcctAbs::Unknown;
                    regs[3] = AcctAbs::Unknown;
                    regs[4] = AcctAbs::Unknown;
                    regs[5] = AcctAbs::Unknown;
                    pc += 1;
                } else if op == BPF_JA {
                    let tgt_opt = if ins.class() == BPF_JMP {
                        branch_target(pc, ins.off, insns.len())
                    } else {
                        let t = (pc as i64) + 1 + (ins.imm as i64);
                        if t >= 0 && (t as usize) < insns.len() { Some(t as usize) } else { None }
                    };
                    let Some(tgt) = tgt_opt else { return None; };
                    if tgt <= pc {
                        return None;
                    }
                    pc = tgt;
                } else if op == BPF_JEQ || op == BPF_JNE {
                    let is32 = ins.class() == BPF_JMP32;
                    let taken_opt: Option<bool> = if ins.is_src_reg() {
                        match (regs[ins.dst()], regs[ins.src()]) {
                            (AcctAbs::Const(a), AcctAbs::Const(b)) => {
                                let eq = if is32 {
                                    #[verifier::truncate]
                                    let a32 = a as u32;
                                    #[verifier::truncate]
                                    let b32 = b as u32;
                                    a32 == b32
                                } else {
                                    a == b
                                };
                                Some(if op == BPF_JEQ { eq } else { !eq })
                            }
                            _ => None,
                        }
                    } else if ins.imm == 0 {
                        match regs[ins.dst()] {
                            AcctAbs::MapVal { .. } => Some(op == BPF_JNE),
                            AcctAbs::AlwaysNull => Some(op == BPF_JEQ),
                            AcctAbs::Const(c) => {
                                let eq0 = if is32 {
                                    #[verifier::truncate]
                                    let c32 = c as u32;
                                    c32 == 0u32
                                } else {
                                    c == 0u64
                                };
                                Some(if op == BPF_JEQ { eq0 } else { !eq0 })
                            }
                            _ => None,
                        }
                    } else if !is32 {
                        match regs[ins.dst()] {
                            AcctAbs::Const(c) => {
                                let eq = c == ((ins.imm as i64) as u64);
                                Some(if op == BPF_JEQ { eq } else { !eq })
                            }
                            _ => None,
                        }
                    } else {
                        None
                    };
                    let Some(taken) = taken_opt else { return None; };
                    if taken {
                        let Some(tgt) = branch_target(pc, ins.off, insns.len()) else { return None; };
                        if tgt <= pc {
                            return None;
                        }
                        pc = tgt;
                    } else {
                        pc += 1;
                    }
                } else {
                    return None;
                }
            }
            _ => return None,
        }
    }
    None
}

pub struct BpfProg {
    pub id: u32,
    pub prog_type: u32,
    pub expected_attach_type: u32,
    pub name: [u8; 16],
    pub tag: [u8; 8],
    pub btf_id: u32,
    pub verified_insns: u32,
    pub load_time_ns: u64,
    pub created_by_uid: u32,
    pub run_cnt: AtomicU64Cell,
    pub run_time_ns: AtomicU64Cell,
    pub(crate) insns: Vec<BpfInsn>,
    pub(crate) maps: Vec<(usize, Arc<BpfMap>)>,
    pub(crate) bound_maps: Vec<u32>,
    pub(crate) uses_helpers: bool,
    pub(crate) fast_interp_ok: bool,
    pub(crate) fast_array_only: bool,
    pub(crate) fast_cg_acct: Option<FastCgroupAcct>,
    pub(crate) jit: Option<JitImage>,
}

pub fn prog_from_fd(fd: i32) -> Result<Arc<BpfProg>, i32> {
    let f = file(fd)?;
    let process::Kind::Anon(a) = &f.kind else { return Err(EINVAL); };
    let Some(p) = a.as_bpf_prog() else { return Err(EINVAL); };
    let pid = p.id;
    let gp = BPF_PROGS.lock_irqsave();
    match reg_get_arc(&gp, pid) {
        Some(arc) => Ok(arc),
        None => Err(ENOENT),
    }
}

fn run_skb_prog_with_uid(prog: &BpfProg, data: &[u8], sk_uid: u32) -> u64 {
    if prog.prog_type == BPF_PROG_TYPE_SOCKET_FILTER
        || prog.prog_type == BPF_PROG_TYPE_SCHED_CLS
        || prog.prog_type == BPF_PROG_TYPE_SCHED_ACT
        || prog.prog_type == BPF_PROG_TYPE_CGROUP_SKB
        || prog.prog_type == BPF_PROG_TYPE_SK_SKB
        || prog.prog_type == BPF_PROG_TYPE_LWT_IN
    {
        let mut skb = vec_zeroed(256);
        let mut pkt = vec_from_slice(data);
        #[verifier::truncate]
        let plen32 = pkt.len() as u32;
        p32(&mut skb, 0, plen32);
        if !pkt.is_empty() {
            let ver = pkt[0] >> 4u8;
            if ver == 4 {
                p32(&mut skb, 16, 0x0008u32);
            } else if ver == 6 {
                p32(&mut skb, 16, 0xdd86u32);
            }
        }
        let (_, dbase) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut pkt, &[]);
        p64(&mut skb, 200, dbase);
        p64(&mut skb, 208, sat_add_u64(dbase, pkt.len() as u64));
        let res = match eval_prog_with_sock(prog, &mut skb, &mut pkt, 0, 0, sk_uid, 0) {
            (Ok(v), _, _, _) => v,
            (Err(_), _, _, _) => 0,
        };
        vfs::vops::drop_val(pkt);
        res
    } else {
        0
    }
}

pub fn run_pinned_xt_bpf(path: &str, data: &[u8], sk_uid: u32) -> bool {
    let parts = split_bpffs_rel_path(path);
    if parts.is_empty() {
        return false;
    }
    let mut found_prog: Option<Arc<BpfProg>> = None;
    {
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let mut cur: Ino = 1;
        let mut si: usize = 0;
        let mut ok = true;
        while si < parts.len()
            invariant
                0 <= si <= parts@.len(),
            decreases parts@.len() - si,
        {
            if let Some(ni) = bpffs_find_node(g.nodes.as_slice(), cur) {
                match &g.nodes[ni].1 {
                    BpfFsNode::Dir { children, .. } => {
                        if let Some(next_ino) = bpffs_find_child(children.as_slice(), parts[si].as_str()) {
                            cur = next_ino;
                            si += 1;
                        } else {
                            ok = false;
                            break;
                        }
                    }
                    BpfFsNode::Pin { .. } => {
                        ok = false;
                        break;
                    }
                }
            } else {
                ok = false;
                break;
            }
        }
        if ok {
            if let Some(ni) = bpffs_find_node(g.nodes.as_slice(), cur) {
                if let BpfFsNode::Pin { obj: BpfAnon::Prog(p), .. } = &g.nodes[ni].1 {
                    found_prog = Some(Arc::clone(p));
                }
            }
        }
    }
    if let Some(prog) = found_prog {
        run_skb_prog_with_uid(&*prog, data, sk_uid) != 0
    } else {
        false
    }
}

pub fn run_prog(prog: &BpfProg, data: &[u8]) -> u64 {
    if prog.prog_type == BPF_PROG_TYPE_SOCKET_FILTER
        || prog.prog_type == BPF_PROG_TYPE_SCHED_CLS
        || prog.prog_type == BPF_PROG_TYPE_SCHED_ACT
        || prog.prog_type == BPF_PROG_TYPE_CGROUP_SKB
        || prog.prog_type == BPF_PROG_TYPE_SK_SKB
        || prog.prog_type == BPF_PROG_TYPE_LWT_IN
    {
        run_skb_prog_with_uid(prog, data, 0)
    } else if prog.prog_type == BPF_PROG_TYPE_XDP {
        let mut xdp = vec_zeroed(40);
        let mut pkt = vec_from_slice(data);
        let (_, dbase) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut pkt, &[]);
        p64(&mut xdp, 24, dbase);
        p64(&mut xdp, 32, sat_add_u64(dbase, pkt.len() as u64));
        let res = match eval_prog_with_pkt(prog, &mut xdp, &mut pkt, 0) {
            (Ok(v), _) => v,
            (Err(_), _) => 0,
        };
        vfs::vops::drop_val(pkt);
        res
    } else if prog.prog_type == BPF_PROG_TYPE_SK_MSG {
        let mut msg = vec_zeroed(72);
        let mut pkt = vec_from_slice(data);
        #[verifier::truncate]
        let plen32 = pkt.len() as u32;
        let (_, dbase) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut pkt, &[]);
        p64(&mut msg, 0, dbase);
        p64(&mut msg, 8, sat_add_u64(dbase, pkt.len() as u64));
        p32(&mut msg, 52, plen32);
        let res = match eval_prog_with_pkt(prog, &mut msg, &mut pkt, 0) {
            (Ok(v), _) => v,
            (Err(_), _) => 0,
        };
        vfs::vops::drop_val(pkt);
        res
    } else {
        0
    }
}

const BPF_MAP_PTR_TAG: u64 = 0x4000_0000_0000_0000;

fn encode_map_token(map_id: u32) -> u64 {
    BPF_MAP_PTR_TAG | (map_id as u64)
}

fn bpf_neg_err(e: i32) -> u64 {
    (-(e as i64)) as u64
}

struct JitRtState {
    prog_id: u32,
    prog_maps: Vec<(usize, Arc<BpfMap>)>,
    stack_base: u64,
    stack_top: u64,
    ctx_base: u64,
    ctx_end: u64,
    pkt_base: u64,
    pkt_end: u64,
    sk_cookie: u64,
    sk_uid: u32,
    retval: i32,
    retval_set: bool,
    map_bufs: Vec<(Arc<BpfMap>, Vec<u8>, Vec<u8>, u64)>,
    rb_resvs: Vec<(Arc<BpfMap>, Vec<u8>, u64)>,
    cb_bufs: Vec<(Vec<u8>, u64)>,
    retired_bufs: Vec<Vec<u8>>,
    decision: SockMapDecision,
}

exec static BPF_RTS: [SpinLock<Vec<(u64, JitRtState)>>; 16] = [
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
    SpinLock::new(&RT_CLASS, Vec::new()), SpinLock::new(&RT_CLASS, Vec::new()),
];

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn bpf_rt_bucket(rt_id: u64) -> (idx: usize)
    ensures idx < 16usize,
{
    #[verifier::truncate]
    let idx = (rt_id as usize) & 15usize;
    proof {
        assert((((rt_id as usize) & 15usize) < 16usize)) by (bit_vector);
    }
    idx
}

struct RtGuard {
    rt_id: u64,
}

impl RtGuard {
    fn cleanup(&mut self) {
        if self.rt_id != 0 {
            let mut g_lock = BPF_RTS[bpf_rt_bucket(self.rt_id)].lock_irqsave();
            let g = &mut *g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant
                    0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == self.rt_id {
                    g.remove(i);
                    break;
                }
                i += 1;
            }
            self.rt_id = 0;
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for RtGuard {
    fn drop(&mut self) {
        self.cleanup();
    }
}

fn rt_find_map(rt_id: u64, ptr: u64) -> Option<Arc<BpfMap>> {
    if (ptr >> 32) != 0x4000_0000 {
        return None;
    }
    #[verifier::truncate]
    let target_id = ptr as u32;
    let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
    let g = &*g_lock;
    let mut i: usize = 0;
    while i < g.len()
        invariant
            0 <= i <= g@.len(),
        decreases g@.len() - i,
    {
        if g[i].0 == rt_id {
            let maps = &g[i].1.prog_maps;
            let mut j: usize = 0;
            while j < maps.len()
                invariant
                    i < g@.len(),
                    0 <= j <= maps@.len(),
                decreases maps@.len() - j,
            {
                if maps[j].1.id == target_id {
                    return Some(Arc::clone(&maps[j].1));
                }
                j += 1;
            }
            return None;
        }
        i += 1;
    }
    None
}

fn rt_map_by_pc(rt_id: u64, pc: usize) -> Option<u64> {
    let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
    let g = &*g_lock;
    let mut i: usize = 0;
    while i < g.len()
        invariant
            0 <= i <= g@.len(),
        decreases g@.len() - i,
    {
        if g[i].0 == rt_id {
            let maps = &g[i].1.prog_maps;
            let mut j: usize = 0;
            while j < maps.len()
                invariant
                    i < g@.len(),
                    0 <= j <= maps@.len(),
                decreases maps@.len() - j,
            {
                if maps[j].0 == pc {
                    return Some(encode_map_token(maps[j].1.id));
                }
                j += 1;
            }
            return None;
        }
        i += 1;
    }
    None
}

fn rt_entry_addr_in_bounds(rt: &JitRtState, addr: u64, sz: usize) -> bool {
    if in_mem_region(addr, sz, rt.stack_base, rt.stack_top)
        || in_mem_region(addr, sz, rt.ctx_base, rt.ctx_end)
        || (rt.pkt_base != 0 && in_mem_region(addr, sz, rt.pkt_base, rt.pkt_end))
    {
        return true;
    }
    let mut j: usize = 0;
    while j < rt.map_bufs.len()
        invariant
            0 <= j <= rt.map_bufs@.len(),
        decreases rt.map_bufs@.len() - j,
    {
        let s = rt.map_bufs[j].3;
        let e = sat_add_u64(s, rt.map_bufs[j].2.len() as u64);
        if in_mem_region(addr, sz, s, e) {
            return true;
        }
        j += 1;
    }
    let mut k: usize = 0;
    while k < rt.rb_resvs.len()
        invariant
            0 <= k <= rt.rb_resvs@.len(),
        decreases rt.rb_resvs@.len() - k,
    {
        let s = rt.rb_resvs[k].2;
        let e = sat_add_u64(s, rt.rb_resvs[k].1.len() as u64);
        if in_mem_region(addr, sz, s, e) {
            return true;
        }
        k += 1;
    }
    let mut cbi: usize = 0;
    while cbi < rt.cb_bufs.len()
        invariant
            0 <= cbi <= rt.cb_bufs@.len(),
        decreases rt.cb_bufs@.len() - cbi,
    {
        let s = rt.cb_bufs[cbi].1;
        let e = sat_add_u64(s, rt.cb_bufs[cbi].0.len() as u64);
        if in_mem_region(addr, sz, s, e) {
            return true;
        }
        cbi += 1;
    }
    false
}

fn rt_pkt_in_bounds(addr: u64, sz: usize, rt_id: u64) -> bool {
    let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
    let g = &*g_lock;
    let mut i: usize = 0;
    while i < g.len()
        invariant
            0 <= i <= g@.len(),
        decreases g@.len() - i,
    {
        if g[i].0 == rt_id {
            let rt = &g[i].1;
            return rt.pkt_base != 0 && in_mem_region(addr, sz, rt.pkt_base, rt.pkt_end);
        }
        i += 1;
    }
    false
}

fn rt_addr_in_bounds(addr: u64, sz: usize, rt_id: u64) -> bool {
    let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
    let g = &*g_lock;
    let mut i: usize = 0;
    while i < g.len()
        invariant
            0 <= i <= g@.len(),
        decreases g@.len() - i,
    {
        if g[i].0 == rt_id {
            return rt_entry_addr_in_bounds(&g[i].1, addr, sz);
        }
        i += 1;
    }
    false
}

fn rt_pkt_base(rt_id: u64) -> u64 {
    let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
    let g = &*g_lock;
    let mut i: usize = 0;
    while i < g.len()
        invariant
            0 <= i <= g@.len(),
        decreases g@.len() - i,
    {
        if g[i].0 == rt_id {
            return g[i].1.pkt_base;
        }
        i += 1;
    }
    0
}

fn rt_ctx_bounds(rt_id: u64) -> (u64, u64) {
    let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
    let g = &*g_lock;
    let mut i: usize = 0;
    while i < g.len()
        invariant
            0 <= i <= g@.len(),
        decreases g@.len() - i,
    {
        if g[i].0 == rt_id {
            return (g[i].1.ctx_base, g[i].1.ctx_end);
        }
        i += 1;
    }
    (0, 0)
}

/// Consolidated safe-checked memory read/write helper (backed by `arch_exec_op` TCB boundary).
fn verified_mem_rw(
    addr: u64,
    sz: usize,
    rt_id: u64,
    write_val: Option<u64>,
    write_bytes: Option<&[u8]>,
) -> Result<Vec<u8>, i32> {
    if !rt_addr_in_bounds(addr, sz, rt_id) {
        return Err(EFAULT);
    }
    if let Some(wb) = write_bytes {
        let n = min_usize(sz, wb.len());
        let _ = arch_exec_op(ArchExecOp::BpfMemWriteBytes, addr, 0, 0, &mut [], &wb[..n]);
        Ok(Vec::new())
    } else if let Some(v) = write_val {
        let (err, _) = arch_exec_op(ArchExecOp::BpfMemWriteVal, addr, v, sz as u64, &mut [], &[]);
        if err != 0 {
            return Err(EINVAL);
        }
        Ok(Vec::new())
    } else {
        let mut dst = vec_zeroed(sz);
        let _ = arch_exec_op(ArchExecOp::BpfMemReadBytes, addr, 0, 0, &mut dst, &[]);
        Ok(dst)
    }
}

fn ringbuf_write_bytes(rb: &RingbufState, start_off: usize, bytes: &[u8]) {
    if rb.max_entries == 0 || rb.max_entries > usize::MAX - 4096 || rb.frames.len() <= 2 {
        return;
    }
    let npg = rb.max_entries / 4096;
    if npg == 0 {
        return;
    }
    let fcnt = rb.frames.len();
    let mut pos = start_off % rb.max_entries;
    let mut idx: usize = 0;
    while idx < bytes.len()
        invariant
            0 <= idx <= bytes@.len(),
            npg > 0,
            fcnt == rb.frames@.len(),
            fcnt > 2,
            rb.max_entries > 0,
            rb.max_entries <= usize::MAX - 4096,
            pos < rb.max_entries,
        decreases bytes@.len() - idx,
    {
        let pg = (pos / 4096) % npg;
        let pgoff = pos % 4096;
        let chunk = min_usize(bytes.len() - idx, 4096 - pgoff);
        proof {
            assert(pgoff < 4096usize);
            assert(chunk >= 1usize);
        }
        if pg < fcnt - 2 {
            rb.frames[2 + pg].get().write_bytes(pgoff, &bytes[idx..idx + chunk]);
        }
        idx += chunk;
        pos = (pos + chunk) % rb.max_entries;
    }
}

fn ringbuf_emit(m: &BpfMap, data: &[u8], discard: bool) -> Result<(), i32> {
    if data.len() > (MAX_BPF_VALUE_SIZE as usize) {
        return Err(E2BIG);
    }
    let rec_len = align8_usize(BPF_RINGBUF_HDR_SZ + data.len());
    {
        let mut g = m.storage.lock_irqsave();
        let st: &mut MapStorage = &mut *g;
        let MapStorage::Ringbuf(rb) = st else { return Err(EINVAL); };
        if rb.frames.len() < 2 || rb.max_entries < 4096 || rb.max_entries > usize::MAX - 16 {
            return Err(EINVAL);
        }
        let mut cb = [0u8; 8];
        rb.frames[0].get().read_bytes(0, &mut cb);
        let cpos = u64_from_le(cb);
        let used = rb.producer_pos.wrapping_sub(cpos) as usize;
        if used > rb.max_entries || rec_len > rb.max_entries - used {
            return Err(E2BIG);
        }
        let off_in_ring = (rb.producer_pos as usize) % rb.max_entries;
        #[verifier::truncate]
        let dlen32 = data.len() as u32;
        let hdr_len = dlen32 | if discard { BPF_RINGBUF_DISCARD_BIT } else { 0 };
        #[verifier::truncate]
        let hdr_pgoff = (off_in_ring / 4096) as u32;
        let l_bytes = u32_to_le(hdr_len);
        let p_bytes = u32_to_le(hdr_pgoff);
        let mut hdr = [0u8; 8];
        slice_copy(&mut hdr, 0, &l_bytes, 0, 4);
        slice_copy(&mut hdr, 4, &p_bytes, 0, 4);
        ringbuf_write_bytes(rb, off_in_ring, &hdr);
        ringbuf_write_bytes(rb, off_in_ring + BPF_RINGBUF_HDR_SZ, data);
        rb.producer_pos = rb.producer_pos.wrapping_add(rec_len as u64);
        let ppos_le = u64_to_le(rb.producer_pos);
        rb.frames[1].get().write_bytes(0, &ppos_le);
    }
    if !discard {
        if let Some(ref hub) = m.rb_hub {
            hub.notify();
        }
    }
    Ok(())
}

fn bpf_collect_map_entries(m: &BpfMap) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut entries: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    let g = m.storage.lock_irqsave();
    match &*g {
        MapStorage::Array(a) => {
            let mut ai: usize = 0;
            while ai < a.len() && entries.len() < 1024
                invariant 0 <= ai <= a@.len(),
                decreases a@.len() - ai,
            {
                #[verifier::truncate]
                let k32 = ai as u32;
                entries.push((vec_from_slice(&u32_to_le(k32)), a[ai].clone()));
                ai += 1;
            }
        }
        MapStorage::Hash(h) => {
            let mut hi: usize = 0;
            while hi < h.len() && entries.len() < 1024
                invariant 0 <= hi <= h@.len(),
                decreases h@.len() - hi,
            {
                entries.push((h[hi].0.clone(), h[hi].1.clone()));
                hi += 1;
            }
        }
        MapStorage::LruHash { map, .. } => {
            let mut hi: usize = 0;
            while hi < map.len() && entries.len() < 1024
                invariant 0 <= hi <= map@.len(),
                decreases map@.len() - hi,
            {
                entries.push((map[hi].0.clone(), map[hi].1.1.clone()));
                hi += 1;
            }
        }
        _ => {}
    }
    entries
}

fn bpf_stage_foreach_kv(rt_id: u64, m: &Arc<BpfMap>, k_bytes: Vec<u8>, v_bytes: Vec<u8>) -> (u64, u64) {
    let mut k_keep = k_bytes.clone();
    let k_map = k_bytes;
    let mut v_keep = v_bytes;
    let (kptr, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &k_keep);
    let mut hit_vptr: Option<u64> = None;
    let bucket = bpf_rt_bucket(rt_id);
    {
        let mut g_lock = BPF_RTS[bucket].lock_irqsave();
        let g = &mut *g_lock;
        let mut i: usize = 0;
        while i < g.len()
            invariant 0 <= i <= g@.len(),
            decreases g@.len() - i,
        {
            if g[i].0 == rt_id {
                let mbufs = &g[i].1.map_bufs;
                let mut j: usize = 0;
                while j < mbufs.len()
                    invariant i < g@.len(), 0 <= j <= mbufs@.len(),
                    decreases mbufs@.len() - j,
                {
                    if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), k_keep.as_slice()) {
                        hit_vptr = Some(mbufs[j].3);
                        break;
                    }
                    j += 1;
                }
                g[i].1.cb_bufs.push((k_keep, kptr));
                if let Some(vp) = hit_vptr {
                    return (kptr, vp);
                }
                let (vp, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &v_keep);
                let _ = &k_map;
                g[i].1.map_bufs.push((Arc::clone(m), k_map, v_keep, vp));
                return (kptr, vp);
            }
            i += 1;
        }
    }
    let _ = &mut k_keep;
    let _ = &mut v_keep;
    (0, 0)
}

#[verifier::exec_allows_no_decreases_clause]
pub(crate) extern "C" fn jit_helper_trampoline(
    id: u64,
    r1: u64,
    r2: u64,
    r3: u64,
    r4: u64,
    r5: u64,
    rt_id: u64,
) -> u64 {
    let _ = r5;
    if (id & 0xffff_ff00u64) == 0x9000_0000u64 {
        #[verifier::truncate]
        let sz = (id & 0x0fu64) as usize;
        let is_ind = (id & 0x10u64) != 0u64;
        let off = if is_ind {
            (r1 as i64).wrapping_add(r2 as i64) as u64
        } else {
            r2
        };
        let pbase = rt_pkt_base(rt_id);
        let addr = sat_add_u64(pbase, off);
        if pbase == 0 || (sz != 1 && sz != 2 && sz != 4) || !rt_pkt_in_bounds(addr, sz, rt_id) {
            return 0;
        }
        let Ok(bytes) = verified_mem_rw(addr, sz, rt_id, None, None) else {
            return 0;
        };
        if bytes.len() < sz {
            return 0;
        }
        return match sz {
            1 => bytes[0] as u64,
            2 => u16_from_be([bytes[0], bytes[1]]) as u64,
            4 => u32_from_be([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64,
            _ => 0,
        };
    }
    if id >= 0x8000_0000 {
        let pc = (id & 0x7fff_ffff) as usize;
        return match rt_map_by_pc(rt_id, pc) {
            Some(tok) => tok,
            None => 0,
        };
    }

    let cpu = crate::percpu::this_cpu();
    #[verifier::truncate]
    let fid = id as i32;
    match fid {
        BPF_FUNC_MAP_LOOKUP_ELEM => {
            if (r1 >> 32) != 0x4000_0000 {
                return 0;
            }
            #[verifier::truncate]
            let target_id = r1 as u32;
            let bucket = bpf_rt_bucket(rt_id);
            let mut m_opt: Option<Arc<BpfMap>> = None;
            let mut key_small = [0u8; 64];
            let mut key_vec: Vec<u8> = Vec::new();
            let mut key_len: usize = 0;
            let mut hit_ptr: Option<u64> = None;
            {
                let g_lock = BPF_RTS[bucket].lock_irqsave();
                let g = &*g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant
                        0 <= i <= g@.len(),
                        key_small@.len() == 64,
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        let rt = &g[i].1;
                        let mut mi: usize = 0;
                        while mi < rt.prog_maps.len()
                            invariant
                                i < g@.len(),
                                0 <= mi <= rt.prog_maps@.len(),
                            decreases rt.prog_maps@.len() - mi,
                        {
                            if rt.prog_maps[mi].1.id == target_id {
                                m_opt = Some(Arc::clone(&rt.prog_maps[mi].1));
                                break;
                            }
                            mi += 1;
                        }
                        if let Some(ref m) = m_opt {
                            let sz = m.key_size as usize;
                            key_len = sz;
                            if rt_entry_addr_in_bounds(rt, r2, sz) {
                                if sz <= 64 {
                                    if sz > 0 {
                                        let _ = arch_exec_op(ArchExecOp::BpfMemReadBytes, r2, 0, 0, &mut key_small[..sz], &[]);
                                    }
                                    let mbufs = &rt.map_bufs;
                                    let mut j: usize = 0;
                                    while j < mbufs.len()
                                        invariant
                                            i < g@.len(),
                                            sz <= 64usize,
                                            key_small@.len() == 64usize,
                                            0 <= j <= mbufs@.len(),
                                        decreases mbufs@.len() - j,
                                    {
                                        if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), &key_small[..sz]) {
                                            hit_ptr = Some(mbufs[j].3);
                                            break;
                                        }
                                        j += 1;
                                    }
                                } else {
                                    let mut kv = vec_zeroed(sz);
                                    let _ = arch_exec_op(ArchExecOp::BpfMemReadBytes, r2, 0, 0, &mut kv, &[]);
                                    let mbufs = &rt.map_bufs;
                                    let mut j: usize = 0;
                                    while j < mbufs.len()
                                        invariant
                                            i < g@.len(),
                                            0 <= j <= mbufs@.len(),
                                        decreases mbufs@.len() - j,
                                    {
                                        if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), kv.as_slice()) {
                                            hit_ptr = Some(mbufs[j].3);
                                            break;
                                        }
                                        j += 1;
                                    }
                                    key_vec = kv;
                                }
                            } else {
                                m_opt = None;
                            }
                        }
                        break;
                    }
                    i += 1;
                }
            }
            if let Some(hp) = hit_ptr {
                return hp;
            }
            let Some(m) = m_opt else { return 0; };
            let key = if key_len <= 64 {
                vec_from_slice(&key_small[..key_len])
            } else {
                key_vec
            };
            let Ok(v) = m.op(0, &key, &[], 0, Some(cpu)) else { return 0; };
            if v.is_empty() {
                return 0;
            }
            let (ptr, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &v);
            {
                let mut g_lock = BPF_RTS[bucket].lock_irqsave();
                let g = &mut *g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant
                        0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        g[i].1.map_bufs.push((m, key, v, ptr));
                        break;
                    }
                    i += 1;
                }
            }
            ptr
        }
        BPF_FUNC_MAP_UPDATE_ELEM => {
            let Some(m) = rt_find_map(rt_id, r1) else { return bpf_neg_err(EINVAL); };
            let Ok(key) = verified_mem_rw(r2, m.key_size as usize, rt_id, None, None) else {
                return bpf_neg_err(EFAULT);
            };
            let Ok(val) = verified_mem_rw(r3, m.value_size as usize, rt_id, None, None) else {
                return bpf_neg_err(EFAULT);
            };
            let r = m.op(1, &key, &val, r4, Some(cpu));
            if r.is_ok() {
                let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &mut *g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant
                        0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        let mbufs = &mut g[i].1.map_bufs;
                        let mut j: usize = 0;
                        while j < mbufs.len()
                            invariant
                                0 <= j <= mbufs@.len(),
                            decreases mbufs@.len() - j,
                        {
                            if mbufs[j].0.id == m.id
                                && bytes_eq(mbufs[j].1.as_slice(), key.as_slice())
                                && mbufs[j].2.len() == val.len()
                            {
                                slice_copy(&mut mbufs[j].2, 0, val.as_slice(), 0, val.len());
                                break;
                            }
                            j += 1;
                        }
                        break;
                    }
                    i += 1;
                }
            }
            match r {
                Ok(_) => 0,
                Err(e) => bpf_neg_err(e),
            }
        }
        BPF_FUNC_MAP_DELETE_ELEM => {
            let Some(m) = rt_find_map(rt_id, r1) else { return bpf_neg_err(EINVAL); };
            let Ok(key) = verified_mem_rw(r2, m.key_size as usize, rt_id, None, None) else {
                return bpf_neg_err(EFAULT);
            };
            {
                let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &mut *g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant
                        0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        let rt = &mut g[i].1;
                        let mbufs = &mut rt.map_bufs;
                        let mut j: usize = 0;
                        while j < mbufs.len()
                            invariant
                                0 <= j <= mbufs@.len(),
                            decreases mbufs@.len() - j,
                        {
                            if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), key.as_slice()) {
                                let (_, _, vb, _) = mbufs.remove(j);
                                rt.retired_bufs.push(vb);
                            } else {
                                j += 1;
                            }
                        }
                        break;
                    }
                    i += 1;
                }
            }
            match m.op(2, &key, &[], 0, None) {
                Ok(_) => 0,
                Err(e) => bpf_neg_err(e),
            }
        }
        BPF_FUNC_KTIME_GET_NS | BPF_FUNC_KTIME_GET_BOOT_NS | BPF_FUNC_KTIME_GET_COARSE_NS => crate::time::now_ns(),
        BPF_FUNC_JIFFIES64 => crate::time::now_ns() / 4_000_000,
        BPF_FUNC_TRACE_PRINTK => {
            let len = min_usize(r2 as usize, 256);
            if let Ok(msg) = verified_mem_rw(r1, len, rt_id, None, None) {
                let end = bytes_find_zero(&msg);
                let s = bpf_bytes_lossy_string(&msg.as_slice()[..end]);
                crate::trace::emit_trace_event("bpf", "bpf_trace_printk", &s);
            }
            0
        }
        BPF_FUNC_GET_PRANDOM_U32 => {
            #[verifier::truncate]
            let r = (crate::time::now_ns() ^ ((cpu as u64) << 17)) as u32;
            r as u64
        }
        BPF_FUNC_GET_SMP_PROCESSOR_ID => cpu as u64,
        BPF_FUNC_GET_NUMA_NODE_ID => 0,
        BPF_FUNC_GET_CURRENT_PID_TGID => {
            let pid = match crate::process::current_process() {
                Some(p) => p.pid as u64,
                None => 0,
            };
            #[verifier::truncate]
            let pid32 = pid as u32;
            let tid = match crate::process::current_thread() {
                Some(t) => t.tid as u64,
                None => pid32 as u64,
            };
            (pid << 32) | tid
        }
        BPF_FUNC_GET_CURRENT_UID_GID => {
            let c = crate::perm::current();
            (c.uid as u64) | ((c.gid as u64) << 32)
        }
        BPF_FUNC_GET_CURRENT_COMM => {
            let sz = min_usize(r2 as usize, 16);
            let mut buf = vec_zeroed(sz);
            if let Some(p) = crate::process::current_process() {
                let nm = {
                    let g = p.comm.lock_irqsave();
                    let s: &String = &*g;
                    s.clone()
                };
                let nb = nm.as_str().as_bytes();
                let cap = if sz > 0 { sz - 1 } else { 0 };
                let cp = min_usize(nb.len(), cap);
                slice_copy(&mut buf, 0, nb, 0, cp);
            }
            let _ = verified_mem_rw(r1, sz, rt_id, None, Some(&buf));
            0
        }
        BPF_FUNC_GET_CURRENT_TASK => match crate::process::current_thread() {
            Some(t) => t.tid as u64,
            None => 0,
        },
        BPF_FUNC_GET_CURRENT_CGROUP_ID => {
            let pid = match crate::process::current_process() {
                Some(p) => p.pid,
                None => 0,
            };
            crate::cgroup::cgroup_id_of_pid(pid)
        }
        BPF_FUNC_PERF_EVENT_OUTPUT => {
            let Some(m) = rt_find_map(rt_id, r2) else { return bpf_neg_err(EINVAL); };
            #[verifier::truncate]
            let idx = (r3 & 0xffff_ffff) as u32;
            #[verifier::truncate]
            let cpu32 = cpu as u32;
            let key = u32_to_le(if idx == 0xffff_ffff { cpu32 } else { idx });
            let sz = min_usize(r5 as usize, 4096);
            let Ok(data) = verified_mem_rw(r4, sz, rt_id, None, None) else { return bpf_neg_err(EFAULT); };
            if let Ok(v) = m.op(0, &key, &[], 0, None) {
                let pe_id = g32(&v, 0) as u64;
                let pid = match crate::process::current_process() {
                    Some(p) => p.pid,
                    None => 0,
                };
                crate::anon::perf_record_event(u32::MAX, pe_id, cpu, pid, &data);
                0
            } else {
                bpf_neg_err(ENOENT)
            }
        }
        BPF_FUNC_RINGBUF_OUTPUT => {
            let Some(m) = rt_find_map(rt_id, r1) else { return bpf_neg_err(EINVAL); };
            let sz = min_usize(r3 as usize, 4096);
            let Ok(data) = verified_mem_rw(r2, sz, rt_id, None, None) else { return bpf_neg_err(EFAULT); };
            match ringbuf_emit(&m, &data, false) {
                Ok(()) => 0,
                Err(e) => bpf_neg_err(e),
            }
        }
        BPF_FUNC_RINGBUF_RESERVE => {
            let Some(m) = rt_find_map(rt_id, r1) else { return 0; };
            let sz = r2 as usize;
            if sz == 0 || sz > (MAX_BPF_VALUE_SIZE as usize) {
                return 0;
            }
            let buf = vec_zeroed(sz);
            let (ptr, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &buf);
            let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &mut *g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant
                    0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    g[i].1.rb_resvs.push((m, buf, ptr));
                    break;
                }
                i += 1;
            }
            ptr
        }
        BPF_FUNC_RINGBUF_SUBMIT | BPF_FUNC_RINGBUF_DISCARD => {
            let discard = fid == BPF_FUNC_RINGBUF_DISCARD;
            let removed = {
                let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &mut *g_lock;
                let mut found: Option<(Arc<BpfMap>, Vec<u8>)> = None;
                let mut i: usize = 0;
                while i < g.len()
                    invariant
                        0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        let rbufs = &mut g[i].1.rb_resvs;
                        let mut j: usize = 0;
                        while j < rbufs.len()
                            invariant
                                0 <= j <= rbufs@.len(),
                            decreases rbufs@.len() - j,
                        {
                            if rbufs[j].2 == r1 {
                                let (m, b, _) = rbufs.remove(j);
                                found = Some((m, b));
                                break;
                            }
                            j += 1;
                        }
                        break;
                    }
                    i += 1;
                }
                found
            };
            if let Some((m, b)) = removed {
                let _ = ringbuf_emit(&m, &b, discard);
                let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &mut *g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant 0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        g[i].1.retired_bufs.push(b);
                        break;
                    }
                    i += 1;
                }
            }
            0
        }
        BPF_FUNC_RINGBUF_QUERY => {
            let Some(m) = rt_find_map(rt_id, r1) else { return 0; };
            let g = m.storage.lock_irqsave();
            let st: &MapStorage = &*g;
            if let MapStorage::Ringbuf(rb) = st {
                if rb.frames.is_empty() {
                    return 0;
                }
                let mut cb = [0u8; 8];
                rb.frames[0].get().read_bytes(0, &mut cb);
                let cpos = u64_from_le(cb);
                match r2 {
                    0 => rb.producer_pos.wrapping_sub(cpos),
                    1 => rb.max_entries as u64,
                    2 => cpos,
                    3 => rb.producer_pos,
                    _ => 0,
                }
            } else {
                0
            }
        }
        BPF_FUNC_PROBE_READ | BPF_FUNC_PROBE_READ_STR | BPF_FUNC_PROBE_READ_USER
        | BPF_FUNC_PROBE_READ_KERNEL | BPF_FUNC_PROBE_READ_USER_STR | BPF_FUNC_PROBE_READ_KERNEL_STR => {
            let sz = min_usize(r2 as usize, MAX_BPF_STACK as usize);
            let data = match verified_mem_rw(r3, sz, rt_id, None, None) {
                Ok(d) => d,
                Err(_) => vec_zeroed(sz),
            };
            let _ = verified_mem_rw(r1, sz, rt_id, None, Some(&data));
            if fid == BPF_FUNC_PROBE_READ_STR
                || fid == BPF_FUNC_PROBE_READ_USER_STR
                || fid == BPF_FUNC_PROBE_READ_KERNEL_STR
            {
                let pos = bytes_find_zero(&data);
                if pos < data.len() { (pos + 1) as u64 } else { sz as u64 }
            } else {
                0
            }
        }
        BPF_FUNC_SKB_LOAD_BYTES | BPF_FUNC_SKB_LOAD_BYTES_RELATIVE => {
            let pbase = rt_pkt_base(rt_id);
            if pbase == 0 || r2 > (u32::MAX as u64) || r4 > (MAX_BPF_STACK as u64) {
                return bpf_neg_err(EFAULT);
            }
            let off = r2 as usize;
            let len = r4 as usize;
            let src = sat_add_u64(pbase, off as u64);
            if !rt_pkt_in_bounds(src, len, rt_id) {
                return bpf_neg_err(EFAULT);
            }
            let Ok(data) = verified_mem_rw(src, len, rt_id, None, None) else { return bpf_neg_err(EFAULT); };
            let _ = verified_mem_rw(r3, len, rt_id, None, Some(&data));
            0
        }
        BPF_FUNC_SKB_STORE_BYTES => {
            let pbase = rt_pkt_base(rt_id);
            if pbase == 0 || r2 > (u32::MAX as u64) || r4 > (MAX_BPF_VALUE_SIZE as u64) {
                return bpf_neg_err(EFAULT);
            }
            let off = r2 as usize;
            let len = r4 as usize;
            let dst = sat_add_u64(pbase, off as u64);
            if !rt_pkt_in_bounds(dst, len, rt_id) {
                return bpf_neg_err(EFAULT);
            }
            let Ok(data) = verified_mem_rw(r3, len, rt_id, None, None) else { return bpf_neg_err(EFAULT); };
            match verified_mem_rw(dst, len, rt_id, None, Some(&data)) {
                Ok(_) => 0,
                Err(e) => bpf_neg_err(e),
            }
        }
        BPF_FUNC_SK_REDIRECT_MAP | BPF_FUNC_MSG_REDIRECT_MAP
        | BPF_FUNC_SK_REDIRECT_HASH | BPF_FUNC_MSG_REDIRECT_HASH => {
            let Some(m) = rt_find_map(rt_id, r2) else { return 0; };
            let is_hash = fid == BPF_FUNC_SK_REDIRECT_HASH || fid == BPF_FUNC_MSG_REDIRECT_HASH;
            let key_res = if is_hash {
                verified_mem_rw(r3, m.key_size as usize, rt_id, None, None)
            } else {
                #[verifier::truncate]
                let k32 = r3 as u32;
                Ok(vec_from_slice(&u32_to_le(k32)))
            };
            if let Ok(key) = key_res {
                if let Ok(v) = m.op(0, &key, &[], 0, None) {
                    let cookie = if m.value_size == 4 { g32(&v, 0) as u64 } else { g64(&v, 0) };
                    let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                    let g = &mut *g_lock;
                    let mut i: usize = 0;
                    while i < g.len()
                        invariant
                            0 <= i <= g@.len(),
                        decreases g@.len() - i,
                    {
                        if g[i].0 == rt_id {
                            g[i].1.decision.verdict = 2;
                            g[i].1.decision.target_cookie = cookie;
                            g[i].1.decision.flags = r4;
                            break;
                        }
                        i += 1;
                    }
                    return 1; // SK_PASS
                }
            }
            0 // SK_DROP
        }
        BPF_FUNC_MSG_APPLY_BYTES => {
            let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &mut *g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant
                    0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    #[verifier::truncate]
                    let v32 = r2 as u32;
                    g[i].1.decision.apply_bytes = v32;
                    break;
                }
                i += 1;
            }
            0
        }
        BPF_FUNC_MSG_CORK_BYTES => {
            let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &mut *g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant
                    0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    #[verifier::truncate]
                    let v32 = r2 as u32;
                    g[i].1.decision.cork_bytes = v32;
                    break;
                }
                i += 1;
            }
            0
        }
        BPF_FUNC_SK_STORAGE_GET => {
            if r2 == 0 {
                return 0;
            }
            let Some(m) = rt_find_map(rt_id, r1) else { return 0; };
            let bucket = bpf_rt_bucket(rt_id);
            let mut sk_cookie: u64 = 0;
            {
                let g_lock = BPF_RTS[bucket].lock_irqsave();
                let g = &*g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant 0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        sk_cookie = g[i].1.sk_cookie;
                        break;
                    }
                    i += 1;
                }
            }
            let key = if sk_cookie != 0 {
                if m.key_size == 8 {
                    vec_from_slice(&u64_to_le(sk_cookie))
                } else {
                    #[verifier::truncate]
                    let k32 = sk_cookie as u32;
                    vec_from_slice(&u32_to_le(k32))
                }
            } else {
                #[verifier::truncate]
                let sk_k = r2 as u32;
                vec_from_slice(&u32_to_le(sk_k))
            };
            let mut hit_ptr: Option<u64> = None;
            {
                let g_lock = BPF_RTS[bucket].lock_irqsave();
                let g = &*g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant 0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        let mbufs = &g[i].1.map_bufs;
                        let mut j: usize = 0;
                        while j < mbufs.len()
                            invariant i < g@.len(), 0 <= j <= mbufs@.len(),
                            decreases mbufs@.len() - j,
                        {
                            if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), key.as_slice()) {
                                hit_ptr = Some(mbufs[j].3);
                                break;
                            }
                            j += 1;
                        }
                        break;
                    }
                    i += 1;
                }
            }
            if let Some(hp) = hit_ptr {
                return hp;
            }
            let val_vec = match m.op(0, &key, &[], 0, None) {
                Ok(v) if !v.is_empty() => v,
                _ => {
                    if (r4 & 1) == 0 {
                        return 0;
                    }
                    let vsz = m.value_size as usize;
                    let init_val = if r3 != 0 {
                        match verified_mem_rw(r3, vsz, rt_id, None, None) {
                            Ok(iv) => iv,
                            Err(_) => return 0,
                        }
                    } else {
                        vec_zeroed(vsz)
                    };
                    if m.op(1, &key, &init_val, BPF_ANY, None).is_err() {
                        return 0;
                    }
                    match m.op(0, &key, &[], 0, None) {
                        Ok(v) if !v.is_empty() => v,
                        _ => return 0,
                    }
                }
            };
            let (ptr, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &val_vec);
            {
                let mut g_lock = BPF_RTS[bucket].lock_irqsave();
                let g = &mut *g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant 0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        g[i].1.map_bufs.push((m, key, val_vec, ptr));
                        break;
                    }
                    i += 1;
                }
            }
            ptr
        }
        BPF_FUNC_SK_FULLSOCK => r1,
        BPF_FUNC_GET_SOCKET_COOKIE => {
            let mut c: u64 = 0;
            let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &*g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant 0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    c = g[i].1.sk_cookie;
                    break;
                }
                i += 1;
            }
            if c != 0 { c } else { 1 }
        }
        BPF_FUNC_GET_SOCKET_UID => {
            let mut u: u32 = 0;
            let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &*g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant 0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    u = g[i].1.sk_uid;
                    break;
                }
                i += 1;
            }
            u as u64
        }
        BPF_FUNC_GET_RETVAL => {
            let mut rv: i32 = 0;
            let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &*g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant 0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    rv = g[i].1.retval;
                    break;
                }
                i += 1;
            }
            (rv as i64) as u64
        }
        BPF_FUNC_SET_RETVAL => {
            #[verifier::truncate]
            let v = r1 as i32;
            if v > 0 {
                return bpf_neg_err(EINVAL);
            }
            let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
            let g = &mut *g_lock;
            let mut i: usize = 0;
            while i < g.len()
                invariant 0 <= i <= g@.len(),
                decreases g@.len() - i,
            {
                if g[i].0 == rt_id {
                    g[i].1.retval = v;
                    g[i].1.retval_set = true;
                    break;
                }
                i += 1;
            }
            0
        }
        BPF_FUNC_FOR_EACH_MAP_ELEM => {
            if r4 != 0 || (r2 >> 32) != 0x5000_0000u64 {
                return bpf_neg_err(EINVAL);
            }
            let cb_pc = (r2 & 0xffff_ffffu64) as usize;
            let Some(m) = rt_find_map(rt_id, r1) else { return bpf_neg_err(EINVAL); };
            let mut rt_prog_id: u32 = 0;
            let mut pkt_base: u64 = 0;
            {
                let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &*g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant 0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        rt_prog_id = g[i].1.prog_id;
                        pkt_base = g[i].1.pkt_base;
                        break;
                    }
                    i += 1;
                }
            }
            if rt_prog_id == 0 {
                return bpf_neg_err(EINVAL);
            }
            let prog_opt = {
                let gp = BPF_PROGS.lock_irqsave();
                reg_get_arc(&gp, rt_prog_id)
            };
            let Some(prog) = prog_opt else { return bpf_neg_err(EINVAL); };
            if cb_pc >= prog.insns.len() {
                return bpf_neg_err(EINVAL);
            }
            let entries = bpf_collect_map_entries(&m);
            if entries.is_empty() {
                return 0;
            }
            let mut cb_stk = vec_zeroed(4096);
            let (_, cb_stk_base) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut cb_stk, &[]);
            {
                let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &mut *g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant 0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        g[i].1.cb_bufs.push((cb_stk, cb_stk_base));
                        break;
                    }
                    i += 1;
                }
            }
            let mut iters: u64 = 0;
            let mut ei: usize = 0;
            while ei < entries.len()
                invariant 0 <= ei <= entries@.len(),
                decreases entries@.len() - ei,
            {
                let k_cur = entries[ei].0.clone();
                let v_cur = entries[ei].1.clone();
                let (kptr, vptr) = bpf_stage_foreach_kv(rt_id, &m, k_cur, v_cur);
                if kptr == 0 || vptr == 0 {
                    break;
                }
                let mut cb_regs = [0u64; 11];
                cb_regs[1] = r1;
                cb_regs[2] = kptr;
                cb_regs[3] = vptr;
                cb_regs[4] = r3;
                cb_regs[10] = sat_add_u64(cb_stk_base, 512);
                let cb_res = eval_bpf_interp_at(&prog, cb_regs, cb_pc, pkt_base, rt_id, 33, 100_000, false);
                iters = sat_add_u64(iters, 1);
                match cb_res {
                    Ok(v) if v == 0 => {}
                    _ => break,
                }
                ei += 1;
            }
            iters
        }
        BPF_FUNC_SEND_SIGNAL => {
            if let Some(p) = crate::process::current_process() {
                #[verifier::truncate]
                let sig = r1 as u32;
                crate::signal::send_process(&p, sig);
            }
            0
        }
        BPF_FUNC_SEND_SIGNAL_THREAD => {
            #[verifier::truncate]
            let sig = r1 as u32;
            crate::signal::send_current_thread(sig);
            0
        }
        _ => 0,
    }
}

fn fast_read_buf(slice: &[u8], off: usize, sz: usize) -> Result<u64, i32> {
    if off > slice.len() || slice.len() - off < sz {
        return Err(EFAULT);
    }
    match sz {
        1 => Ok(slice[off] as u64),
        2 => Ok(u16_from_le([slice[off], slice[off + 1]]) as u64),
        4 => Ok(u32_from_le([slice[off], slice[off + 1], slice[off + 2], slice[off + 3]]) as u64),
        8 => Ok(u64_from_le([
            slice[off], slice[off + 1], slice[off + 2], slice[off + 3],
            slice[off + 4], slice[off + 5], slice[off + 6], slice[off + 7],
        ])),
        _ => Err(EINVAL),
    }
}

fn fast_write_buf(slice: &mut [u8], off: usize, sz: usize, val: u64) -> Result<(), i32>
    ensures final(slice)@.len() == old(slice)@.len(),
{
    if off > slice.len() || slice.len() - off < sz {
        return Err(EFAULT);
    }
    match sz {
        1 => {
            #[verifier::truncate]
            let b0 = val as u8;
            slice[off] = b0;
            Ok(())
        }
        2 => {
            #[verifier::truncate]
            let v16 = val as u16;
            slice[off] = (v16 & 0xffu16) as u8;
            slice[off + 1] = ((v16 >> 8u16) & 0xffu16) as u8;
            Ok(())
        }
        4 => {
            #[verifier::truncate]
            let v32 = val as u32;
            p32(slice, off, v32);
            Ok(())
        }
        8 => {
            p64(slice, off, val);
            Ok(())
        }
        _ => Err(EINVAL),
    }
}

fn eval_fast_array_interp(prog: &BpfProg, ctx: &[u8]) -> Option<Result<u64, i32>> {
    const TAG_MASK: u64 = 0xf000_0000_0000_0000;
    const CTX_TAG: u64 = 0x1000_0000_0000_0000;
    const STK_TAG: u64 = 0x2000_0000_0000_0000;
    const MAP_TAG: u64 = 0x4000_0000_0000_0000;
    const FA_TAG: u64 = 0x5000_0000_0000_0000;

    let cpu = crate::percpu::this_cpu();
    let ncpus = max_usize(crate::smp::possible(), 1);
    let mut stack = [0u8; 64];
    let mut touched_fa = false;
    let mut regs = [0u64; 11];
    regs[1] = CTX_TAG;
    regs[10] = STK_TAG + 64u64;
    let mut pc: usize = 0;
    let mut budget: usize = 100_000;
    if prog.insns.len() > MAX_BPF_INSNS {
        return None;
    }
    let mut res: Option<Result<u64, i32>> = None;
    while pc < prog.insns.len() && budget > 0
        invariant
            0 <= budget <= 100_000,
            prog.insns@.len() <= MAX_BPF_INSNS,
            stack@.len() == 64,
        decreases budget,
    {
        budget -= 1;
        let ins = prog.insns[pc];
        if !ins.regs_valid() {
            res = Some(Err(EINVAL));
            break;
        }
        if ins.code == 0x18 {
            if pc + 1 >= prog.insns.len() {
                res = Some(Err(EINVAL));
                break;
            }
            if ins.src() == 0 {
                #[verifier::truncate]
                let lo32 = ins.imm as u32;
                let lo = lo32 as u64;
                #[verifier::truncate]
                let hi32 = prog.insns[pc + 1].imm as u32;
                let hi = hi32 as u64;
                regs[ins.dst()] = lo | (hi << 32);
            } else if ins.src() == BPF_PSEUDO_MAP_FD {
                let mut found_fi: Option<usize> = None;
                let mut fi: usize = 0;
                while fi < prog.maps.len()
                    invariant
                        0 <= fi <= prog.maps@.len(),
                        found_fi.is_some() ==> found_fi.unwrap() < prog.maps@.len(),
                    decreases prog.maps@.len() - fi,
                {
                    if prog.maps[fi].0 == pc {
                        found_fi = Some(fi);
                        break;
                    }
                    fi += 1;
                }
                let Some(fidx) = found_fi else {
                    res = Some(Err(EINVAL));
                    break;
                };
                regs[ins.dst()] = MAP_TAG | (fidx as u64);
            } else {
                if !touched_fa { return None; }
                res = Some(Err(EINVAL));
                break;
            }
            pc += 2;
            continue;
        }
        match ins.class() {
            BPF_ALU64 | BPF_ALU => {
                let is64 = ins.class() == BPF_ALU64;
                if ins.op() == BPF_END {
                    let v = regs[ins.dst()];
                    regs[ins.dst()] = match (ins.is_src_reg(), ins.imm) {
                        (false, 16) => {
                            #[verifier::truncate]
                            let v16 = v as u16;
                            v16 as u64
                        }
                        (false, 32) => {
                            #[verifier::truncate]
                            let v32 = v as u32;
                            v32 as u64
                        }
                        (false, 64) => v,
                        (true, 16) => {
                            #[verifier::truncate]
                            let v16 = v as u16;
                            swap_u16(v16) as u64
                        }
                        (true, 32) => {
                            #[verifier::truncate]
                            let v32 = v as u32;
                            swap_u32(v32) as u64
                        }
                        (true, 64) => swap_u64(v),
                        _ => {
                            res = Some(Err(EINVAL));
                            break;
                        }
                    };
                } else if ins.op() == BPF_MOV && ins.off != 0 {
                    if !touched_fa { return None; }
                    res = Some(Err(EINVAL));
                    break;
                } else if is64 {
                    let a = regs[ins.dst()];
                    let b = if ins.is_src_reg() { regs[ins.src()] } else { (ins.imm as i64) as u64 };
                    match eval_alu64_word(ins.op(), a, b) {
                        Ok(v) => regs[ins.dst()] = v,
                        Err(e) => { res = Some(Err(e)); break; }
                    }
                } else {
                    #[verifier::truncate]
                    let a = regs[ins.dst()] as u32;
                    #[verifier::truncate]
                    let b = (if ins.is_src_reg() { regs[ins.src()] } else { ins.imm as u64 }) as u32;
                    match eval_alu32_word(ins.op(), a, b) {
                        Ok(v) => regs[ins.dst()] = v as u64,
                        Err(e) => { res = Some(Err(e)); break; }
                    }
                }
            }
            BPF_LDX => {
                if ins.mode() != BPF_MEM {
                    if !touched_fa { return None; }
                    res = Some(Err(EINVAL));
                    break;
                }
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => { res = Some(Err(e)); break; }
                };
                let addr = (regs[ins.src()] as i64).wrapping_add(ins.off as i64) as u64;
                let tag = addr & TAG_MASK;
                let raw_r: Result<u64, i32> = if tag == CTX_TAG && addr >= CTX_TAG && (addr - CTX_TAG) < 0x1000_0000u64 {
                    let co = (addr - CTX_TAG) as usize;
                    if co <= ctx.len() && ctx.len() - co >= sz {
                        fast_read_buf(ctx, co, sz)
                    } else if co >= ctx.len() && co <= 256usize && 256usize - co >= sz {
                        Ok(0u64)
                    } else {
                        if !touched_fa { return None; }
                        Err(EFAULT)
                    }
                } else if tag == STK_TAG && addr >= STK_TAG && (addr - STK_TAG) < 64u64 {
                    fast_read_buf(&stack, (addr - STK_TAG) as usize, sz)
                } else if tag == FA_TAG {
                    let fi = ((addr >> 36) & 0xffffu64) as usize;
                    let base_cell = ((addr >> 16) & 0xfffu64) as usize;
                    let boff = (addr & 0xffffu64) as usize;
                    if fi < prog.maps.len() {
                        let m = &prog.maps[fi].1;
                        let vsz = m.value_size as usize;
                        if boff <= vsz && vsz - boff >= sz {
                            if let Some(ref cells) = m.fast_array_u64 {
                                let ci = base_cell.saturating_add(boff >> 3);
                                let sub = (boff & 7usize) as u64;
                                if ci < cells.len() && sub < 8u64 && sub.saturating_add(sz as u64) <= 8u64 {
                                    let w = cells[ci].load_relaxed();
                                    let sh = sub * 8u64;
                                    Ok(if sz == 8 { w } else if sz == 4 { (w >> sh) & 0xffff_ffffu64 } else if sz == 2 { (w >> sh) & 0xffffu64 } else { (w >> sh) & 0xffu64 })
                                } else {
                                    if !touched_fa { return None; }
                                    Err(EFAULT)
                                }
                            } else {
                                Err(EFAULT)
                            }
                        } else {
                            Err(EFAULT)
                        }
                    } else {
                        Err(EFAULT)
                    }
                } else {
                    if !touched_fa { return None; }
                    Err(EFAULT)
                };
                match raw_r {
                    Ok(v) => regs[ins.dst()] = v,
                    Err(e) => { res = Some(Err(e)); break; }
                }
            }
            BPF_ST | BPF_STX => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => { res = Some(Err(e)); break; }
                };
                let addr = (regs[ins.dst()] as i64).wrapping_add(ins.off as i64) as u64;
                let tag = addr & TAG_MASK;
                if ins.mode() == BPF_ATOMIC {
                    if sz != 4 && sz != 8 { res = Some(Err(EINVAL)); break; }
                    let src_val = regs[ins.src()];
                    let base_op = ins.imm & !BPF_ATOMIC_FETCH;
                    let is_fetch = (ins.imm & BPF_ATOMIC_FETCH) != 0 || ins.imm == BPF_ATOMIC_XCHG;
                    if tag == FA_TAG {
                        let fi = ((addr >> 36) & 0xffffu64) as usize;
                        let base_cell = ((addr >> 16) & 0xfffu64) as usize;
                        let boff = (addr & 0xffffu64) as usize;
                        let mut done_fa = false;
                        if fi < prog.maps.len() {
                            let m = &prog.maps[fi].1;
                            let vsz = m.value_size as usize;
                            if boff <= vsz && vsz - boff >= sz {
                                if let Some(ref cells) = m.fast_array_u64 {
                                    let ci = base_cell.saturating_add(boff >> 3);
                                    if ci < cells.len() && sz == 8 && (boff & 7usize) == 0usize {
                                        touched_fa = true;
                                        let cell = &cells[ci];
                                        if ins.imm == BPF_ATOMIC_XCHG {
                                            regs[ins.src()] = cell.swap(src_val);
                                            done_fa = true;
                                        } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                                            regs[0] = match cell.compare_exchange(regs[0], src_val) { Ok(o) => o, Err(a) => a };
                                            done_fa = true;
                                        } else if base_op == 0x00 {
                                            let old = cell.fetch_add(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else if base_op == 0x40 {
                                            let old = cell.fetch_or(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else if base_op == 0x50 {
                                            let old = cell.fetch_and(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else if base_op == 0xa0 {
                                            let old = cell.fetch_xor(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else {
                                            res = Some(Err(EINVAL));
                                            break;
                                        }
                                    } else if ci < cells.len() && sz == 4 && (boff & 3usize) == 0usize {
                                        let sh = if (boff & 4usize) != 0 { 32u64 } else { 0u64 };
                                        let fmask = 0xffff_ffffu64 << sh;
                                        let cell = &cells[ci];
                                        let mut tries: u32 = 0;
                                        let mut cas_ok = false;
                                        let mut old32_out = 0u64;
                                        let mut bad_op = false;
                                        while tries < 64u32
                                            invariant 0 <= tries <= 64u32, sh == 0u64 || sh == 32u64,
                                            decreases 64u32 - tries,
                                        {
                                            let full_cur = cell.load_relaxed();
                                            let cur = (full_cur >> sh) & 0xffff_ffffu64;
                                            let v32 = src_val & 0xffff_ffffu64;
                                            let next32 = if ins.imm == BPF_ATOMIC_XCHG {
                                                v32
                                            } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                                                if cur == (regs[0] & 0xffff_ffffu64) { v32 } else { cur }
                                            } else {
                                                match base_op {
                                                    0x00 => cur.wrapping_add(v32) & 0xffff_ffffu64,
                                                    0x40 => cur | v32,
                                                    0x50 => cur & v32,
                                                    0xa0 => cur ^ v32,
                                                    _ => { bad_op = true; break; }
                                                }
                                            };
                                            let full_next = (full_cur & !fmask) | (next32 << sh);
                                            if cell.compare_exchange(full_cur, full_next).is_ok() {
                                                old32_out = cur;
                                                cas_ok = true;
                                                break;
                                            }
                                            tries += 1;
                                        }
                                        if bad_op { res = Some(Err(EINVAL)); break; }
                                        if cas_ok {
                                            touched_fa = true;
                                            if ins.imm == BPF_ATOMIC_CMPXCHG {
                                                regs[0] = old32_out;
                                            } else if is_fetch {
                                                regs[ins.src()] = old32_out;
                                            }
                                            done_fa = true;
                                        }
                                    }
                                }
                            }
                        }
                        if !done_fa {
                            if !touched_fa { return None; }
                            res = Some(Err(EFAULT));
                            break;
                        }
                    } else {
                        if !touched_fa { return None; }
                        res = Some(Err(EFAULT));
                        break;
                    }
                } else {
                    let val = if ins.class() == BPF_STX { regs[ins.src()] } else { (ins.imm as i64) as u64 };
                    if tag == STK_TAG && addr >= STK_TAG && (addr - STK_TAG) < 64u64 {
                        if let Err(e) = fast_write_buf(&mut stack, (addr - STK_TAG) as usize, sz, val) {
                            res = Some(Err(e));
                            break;
                        }
                    } else if tag == FA_TAG {
                        let fi = ((addr >> 36) & 0xffffu64) as usize;
                        let base_cell = ((addr >> 16) & 0xfffu64) as usize;
                        let boff = (addr & 0xffffu64) as usize;
                        let mut wr_ok = false;
                        if fi < prog.maps.len() {
                            let m = &prog.maps[fi].1;
                            let vsz = m.value_size as usize;
                            if boff <= vsz && vsz - boff >= sz {
                                if let Some(ref cells) = m.fast_array_u64 {
                                    let ci = base_cell.saturating_add(boff >> 3);
                                    let sub = (boff & 7usize) as u64;
                                    if ci < cells.len() && sz == 8 && sub == 0u64 {
                                        touched_fa = true;
                                        cells[ci].store(val);
                                        wr_ok = true;
                                    }
                                }
                            }
                        }
                        if !wr_ok {
                            if !touched_fa { return None; }
                            res = Some(Err(EFAULT));
                            break;
                        }
                    } else {
                        if !touched_fa { return None; }
                        res = Some(Err(EFAULT));
                        break;
                    }
                }
            }
            BPF_JMP | BPF_JMP32 => {
                let op = ins.op();
                if op == BPF_EXIT {
                    res = Some(Ok(regs[0]));
                    break;
                } else if op == BPF_CALL {
                    if ins.src() != 0 {
                        if !touched_fa { return None; }
                        res = Some(Err(EINVAL));
                        break;
                    }
                    let fid = ins.imm;
                    if fid == BPF_FUNC_MAP_LOOKUP_ELEM {
                        if (regs[1] & TAG_MASK) != MAP_TAG {
                            if !touched_fa { return None; }
                            res = Some(Err(EINVAL));
                            break;
                        }
                        let fi = (regs[1] & 0xffff_ffffu64) as usize;
                        if fi >= prog.maps.len() {
                            res = Some(Err(EINVAL));
                            break;
                        }
                        let m = &prog.maps[fi].1;
                        let ksz = m.key_size as usize;
                        if let Some(ref cells) = m.fast_array_u64 {
                            if ksz == 0 || ksz > 64 {
                                if !touched_fa { return None; }
                                res = Some(Err(EINVAL));
                                break;
                            }
                            let kaddr = regs[2];
                            let ktag = kaddr & TAG_MASK;
                            let idx_opt: Option<usize> = if ktag == STK_TAG && kaddr >= STK_TAG && (kaddr - STK_TAG) < 64u64 {
                                let off = (kaddr - STK_TAG) as usize;
                                if off <= 64usize && 64usize - off >= ksz && ksz >= 4usize {
                                    Some(u32_from_le([stack[off], stack[off + 1usize], stack[off + 2usize], stack[off + 3usize]]) as usize)
                                } else if off < 64usize && ksz < 4usize {
                                    let b0 = stack[off] as usize;
                                    let b1 = if ksz > 1usize && off + 1usize < 64usize { stack[off + 1usize] as usize } else { 0usize };
                                    Some(b0 | (b1 << 8usize))
                                } else {
                                    None
                                }
                            } else {
                                None
                            };
                            let Some(idx) = idx_opt else {
                                if !touched_fa { return None; }
                                res = Some(Err(EFAULT));
                                break;
                            };
                            let vsz = m.value_size as usize;
                            let words = vsz / 8usize;
                            if idx >= (m.max_entries as usize) || words == 0 {
                                regs[0] = 0;
                            } else {
                                let base_cell = if m.map_type == BPF_MAP_TYPE_PERCPU_ARRAY {
                                    idx.saturating_mul(ncpus).saturating_add(cpu).saturating_mul(words)
                                } else {
                                    idx.saturating_mul(words)
                                };
                                if base_cell <= cells.len() && words <= cells.len() - base_cell && base_cell < 4096 {
                                    regs[0] = FA_TAG | ((fi as u64) << 36) | ((base_cell as u64) << 16);
                                } else {
                                    regs[0] = 0;
                                }
                            }
                        } else if m.entry_count.load_relaxed() == 0
                            && (m.map_type == BPF_MAP_TYPE_HASH
                                || m.map_type == BPF_MAP_TYPE_LRU_HASH
                                || m.map_type == BPF_MAP_TYPE_PERCPU_HASH
                                || m.map_type == BPF_MAP_TYPE_LRU_PERCPU_HASH
                                || m.map_type == BPF_MAP_TYPE_LPM_TRIE)
                        {
                            regs[0] = 0;
                        } else {
                            if !touched_fa { return None; }
                            return None;
                        }
                    } else if fid == BPF_FUNC_KTIME_GET_NS || fid == BPF_FUNC_KTIME_GET_BOOT_NS || fid == BPF_FUNC_KTIME_GET_COARSE_NS {
                        regs[0] = crate::time::now_ns();
                    } else if fid == BPF_FUNC_JIFFIES64 {
                        regs[0] = crate::time::now_ns() / 4_000_000;
                    } else if fid == BPF_FUNC_GET_PRANDOM_U32 {
                        #[verifier::truncate]
                        let r = (crate::time::now_ns() ^ ((cpu as u64) << 17)) as u32;
                        regs[0] = r as u64;
                    } else if fid == BPF_FUNC_GET_SMP_PROCESSOR_ID {
                        regs[0] = cpu as u64;
                    } else if fid == BPF_FUNC_GET_NUMA_NODE_ID {
                        regs[0] = 0;
                    } else if fid == BPF_FUNC_GET_CURRENT_CGROUP_ID {
                        regs[0] = crate::cgroup::enc_dir_pub(crate::sched::current_cg_v2_raw());
                    } else {
                        if !touched_fa { return None; }
                        res = Some(Err(EINVAL));
                        break;
                    }
                } else if op == BPF_JA {
                    let tgt_opt = if ins.class() == BPF_JMP {
                        branch_target(pc, ins.off, prog.insns.len())
                    } else {
                        let t = (pc as i64) + 1 + (ins.imm as i64);
                        if t >= 0 && (t as usize) < prog.insns.len() { Some(t as usize) } else { None }
                    };
                    let Some(tgt) = tgt_opt else {
                        res = Some(Err(EINVAL));
                        break;
                    };
                    pc = tgt;
                    continue;
                } else {
                    let is32 = ins.class() == BPF_JMP32;
                    let (a, b) = if is32 {
                        #[verifier::truncate]
                        let a32 = regs[ins.dst()] as u32;
                        #[verifier::truncate]
                        let b32 = (if ins.is_src_reg() { regs[ins.src()] } else { ins.imm as u64 }) as u32;
                        (a32 as u64, b32 as u64)
                    } else {
                        (
                            regs[ins.dst()],
                            if ins.is_src_reg() { regs[ins.src()] } else { (ins.imm as i64) as u64 },
                        )
                    };
                    match eval_jmp_cond_word(is32, op, a, b) {
                        Ok(true) => {
                            let Some(tgt) = branch_target(pc, ins.off, prog.insns.len()) else {
                                res = Some(Err(EINVAL));
                                break;
                            };
                            pc = tgt;
                            continue;
                        }
                        Ok(false) => {}
                        Err(e) => { res = Some(Err(e)); break; }
                    }
                }
            }
            _ => {
                res = Some(Err(EINVAL));
                break;
            }
        }
        pc += 1;
        if pc == prog.insns.len() {
            res = Some(Ok(regs[0]));
        }
    }
    Some(match res {
        Some(r) => r,
        None => Ok(regs[0]),
    })
}

fn eval_fast_interp(prog: &BpfProg, ctx: &mut [u8], pkt: &mut [u8]) -> Option<Result<u64, i32>> {
    const TAG_MASK: u64 = 0xf000_0000_0000_0000;
    const CTX_TAG: u64 = 0x1000_0000_0000_0000;
    const STK_TAG: u64 = 0x2000_0000_0000_0000;
    const PKT_TAG: u64 = 0x3000_0000_0000_0000;
    const MAP_TAG: u64 = 0x4000_0000_0000_0000;
    const FA_TAG: u64 = 0x5000_0000_0000_0000;
    const MV_TAG: u64 = 0x6000_0000_0000_0000;

    let cpu = crate::percpu::this_cpu();
    let ncpus = max_usize(crate::smp::possible(), 1);
    let mut stack = [0u8; 512];
    let mut mv_bufs = [[0u8; 64]; 8];
    let mut mv_keys = [[0u8; 64]; 8];
    let mut mv_meta: [(usize, usize, usize, bool); 8] = [(0usize, 0usize, 0usize, false); 8];
    let mut mv_cnt: usize = 0;
    let mut touched_fa = false;
    let mut regs = [0u64; 11];
    regs[1] = CTX_TAG;
    regs[10] = STK_TAG + 512u64;
    let mut pc: usize = 0;
    let mut budget: usize = 1_000_000;
    if prog.insns.len() > MAX_BPF_INSNS {
        return Some(Err(EINVAL));
    }
    let mut res: Option<Result<u64, i32>> = None;
    while pc < prog.insns.len() && budget > 0
        invariant
            0 <= budget <= 1_000_000,
            prog.insns@.len() <= MAX_BPF_INSNS,
            stack@.len() == 512,
            mv_bufs@.len() == 8,
            mv_keys@.len() == 8,
            mv_meta@.len() == 8,
            mv_cnt <= 8usize,
            forall|k: int| 0 <= k < 8 ==> mv_bufs@[k]@.len() == 64 && mv_keys@[k]@.len() == 64,
        decreases budget,
    {
        budget -= 1;
        let ins = prog.insns[pc];
        if !ins.regs_valid() {
            res = Some(Err(EINVAL));
            break;
        }
        if ins.code == 0x18 {
            if pc + 1 >= prog.insns.len() {
                res = Some(Err(EINVAL));
                break;
            }
            if ins.src() == 0 {
                #[verifier::truncate]
                let lo32 = ins.imm as u32;
                let lo = lo32 as u64;
                #[verifier::truncate]
                let hi32 = prog.insns[pc + 1].imm as u32;
                let hi = hi32 as u64;
                regs[ins.dst()] = lo | (hi << 32);
            } else if ins.src() == BPF_PSEUDO_MAP_FD {
                let mut found_fi: Option<usize> = None;
                let mut fi: usize = 0;
                while fi < prog.maps.len()
                    invariant
                        0 <= fi <= prog.maps@.len(),
                        found_fi.is_some() ==> found_fi.unwrap() < prog.maps@.len(),
                    decreases prog.maps@.len() - fi,
                {
                    if prog.maps[fi].0 == pc {
                        found_fi = Some(fi);
                        break;
                    }
                    fi += 1;
                }
                let Some(fidx) = found_fi else {
                    res = Some(Err(EINVAL));
                    break;
                };
                regs[ins.dst()] = MAP_TAG | (fidx as u64);
            } else {
                if !touched_fa {
                    return None;
                }
                res = Some(Err(EINVAL));
                break;
            }
            pc += 2;
            continue;
        }
        match ins.class() {
            BPF_ALU64 | BPF_ALU => {
                let is64 = ins.class() == BPF_ALU64;
                if ins.op() == BPF_END {
                    let v = regs[ins.dst()];
                    regs[ins.dst()] = match (ins.is_src_reg(), ins.imm) {
                        (false, 16) => {
                            #[verifier::truncate]
                            let v16 = v as u16;
                            v16 as u64
                        }
                        (false, 32) => {
                            #[verifier::truncate]
                            let v32 = v as u32;
                            v32 as u64
                        }
                        (false, 64) => v,
                        (true, 16) => {
                            #[verifier::truncate]
                            let v16 = v as u16;
                            swap_u16(v16) as u64
                        }
                        (true, 32) => {
                            #[verifier::truncate]
                            let v32 = v as u32;
                            swap_u32(v32) as u64
                        }
                        (true, 64) => swap_u64(v),
                        _ => {
                            res = Some(Err(EINVAL));
                            break;
                        }
                    };
                } else if ins.op() == BPF_MOV && ins.off != 0 {
                    let v = regs[ins.src()];
                    regs[ins.dst()] = match ins.off {
                        8 => {
                            #[verifier::truncate]
                            let s8 = v as i8;
                            (s8 as i64) as u64
                        }
                        16 => {
                            #[verifier::truncate]
                            let s16 = v as i16;
                            (s16 as i64) as u64
                        }
                        32 => {
                            #[verifier::truncate]
                            let s32 = v as i32;
                            (s32 as i64) as u64
                        }
                        _ => {
                            res = Some(Err(EINVAL));
                            break;
                        }
                    };
                    if !is64 {
                        #[verifier::truncate]
                        let d32 = regs[ins.dst()] as u32;
                        regs[ins.dst()] = d32 as u64;
                    }
                } else if is64 {
                    let a = regs[ins.dst()];
                    let b = if ins.is_src_reg() { regs[ins.src()] } else { (ins.imm as i64) as u64 };
                    match eval_alu64_word(ins.op(), a, b) {
                        Ok(v) => regs[ins.dst()] = v,
                        Err(e) => {
                            res = Some(Err(e));
                            break;
                        }
                    }
                } else {
                    #[verifier::truncate]
                    let a = regs[ins.dst()] as u32;
                    #[verifier::truncate]
                    let b = (if ins.is_src_reg() { regs[ins.src()] } else { ins.imm as u64 }) as u32;
                    match eval_alu32_word(ins.op(), a, b) {
                        Ok(v) => regs[ins.dst()] = v as u64,
                        Err(e) => {
                            res = Some(Err(e));
                            break;
                        }
                    }
                }
            }
            BPF_LDX => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => {
                        res = Some(Err(e));
                        break;
                    }
                };
                let addr = (regs[ins.src()] as i64).wrapping_add(ins.off as i64) as u64;
                let tag = addr & TAG_MASK;
                let raw_r: Result<u64, i32> = if tag == CTX_TAG && addr >= CTX_TAG && (addr - CTX_TAG) < 0x1000_0000u64 {
                    let coff = (addr - CTX_TAG) as usize;
                    if is_net_skb_prog(prog.prog_type) && (coff == 76 || coff == 80) && (sz == 4 || sz == 8) {
                        Ok(if coff == 76 { PKT_TAG } else { sat_add_u64(PKT_TAG, pkt.len() as u64) })
                    } else if prog.prog_type == BPF_PROG_TYPE_XDP && (coff == 0 || coff == 8) && (sz == 4 || sz == 8) {
                        Ok(if coff == 0 { PKT_TAG } else { sat_add_u64(PKT_TAG, pkt.len() as u64) })
                    } else {
                        fast_read_buf(ctx, coff, sz)
                    }
                } else if tag == STK_TAG && addr >= STK_TAG && (addr - STK_TAG) < 512u64 {
                    fast_read_buf(&stack, (addr - STK_TAG) as usize, sz)
                } else if tag == PKT_TAG && addr >= PKT_TAG && (addr - PKT_TAG) < 0x1000_0000u64 {
                    fast_read_buf(pkt, (addr - PKT_TAG) as usize, sz)
                } else if tag == MV_TAG {
                    let slot = ((addr >> 16) & 0xfu64) as usize;
                    let boff = (addr & 0xffffu64) as usize;
                    if slot < mv_cnt && boff <= mv_meta[slot].2 && mv_meta[slot].2 - boff >= sz {
                        fast_read_buf(&mv_bufs[slot], boff, sz)
                    } else {
                        Err(EFAULT)
                    }
                } else if tag == FA_TAG {
                    let fi = ((addr >> 36) & 0xffffu64) as usize;
                    let base_cell = ((addr >> 16) & 0xfffu64) as usize;
                    let boff = (addr & 0xffffu64) as usize;
                    if fi < prog.maps.len() {
                        let m = &prog.maps[fi].1;
                        let vsz = m.value_size as usize;
                        if boff <= vsz && vsz - boff >= sz {
                            if let Some(ref cells) = m.fast_array_u64 {
                                let ci = base_cell.saturating_add(boff >> 3);
                                let sub = (boff & 7usize) as u64;
                                if ci < cells.len() && sub < 8u64 && sub.saturating_add(sz as u64) <= 8u64 {
                                    let w = cells[ci].load_relaxed();
                                    let sh = sub * 8u64;
                                    let masked = if sz == 8 {
                                        w
                                    } else if sz == 4 {
                                        (w >> sh) & 0xffff_ffffu64
                                    } else if sz == 2 {
                                        (w >> sh) & 0xffffu64
                                    } else {
                                        (w >> sh) & 0xffu64
                                    };
                                    Ok(masked)
                                } else if cells.len() >= 2 && ci < cells.len() - 1usize && sub >= 1u64 && sub < 8u64 && sz <= 8usize {
                                    let lo = cells[ci].load_relaxed();
                                    let hi = cells[ci + 1usize].load_relaxed();
                                    let sh = sub * 8u64;
                                    let inv_sh = (8u64 - sub) * 8u64;
                                    let comb = (lo >> sh) | (hi << inv_sh);
                                    let masked = if sz == 8 {
                                        comb
                                    } else if sz == 4 {
                                        comb & 0xffff_ffffu64
                                    } else if sz == 2 {
                                        comb & 0xffffu64
                                    } else {
                                        comb & 0xffu64
                                    };
                                    Ok(masked)
                                } else {
                                    Err(EFAULT)
                                }
                            } else {
                                Err(EFAULT)
                            }
                        } else {
                            Err(EFAULT)
                        }
                    } else {
                        Err(EFAULT)
                    }
                } else {
                    Err(EFAULT)
                };
                let raw = match raw_r {
                    Ok(v) => v,
                    Err(e) => {
                        res = Some(Err(e));
                        break;
                    }
                };
                regs[ins.dst()] = if ins.mode() == BPF_MEMSX {
                    match sz {
                        1 => {
                            #[verifier::truncate]
                            let s8 = raw as u8 as i8;
                            (s8 as i64) as u64
                        }
                        2 => {
                            #[verifier::truncate]
                            let s16 = raw as u16 as i16;
                            (s16 as i64) as u64
                        }
                        4 => {
                            #[verifier::truncate]
                            let s32 = raw as u32 as i32;
                            (s32 as i64) as u64
                        }
                        _ => raw,
                    }
                } else {
                    raw
                };
            }
            BPF_ST | BPF_STX => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => {
                        res = Some(Err(e));
                        break;
                    }
                };
                let addr = (regs[ins.dst()] as i64).wrapping_add(ins.off as i64) as u64;
                let tag = addr & TAG_MASK;
                if ins.mode() == BPF_ATOMIC {
                    if sz != 4 && sz != 8 {
                        res = Some(Err(EINVAL));
                        break;
                    }
                    let src_val = regs[ins.src()];
                    let base_op = ins.imm & !BPF_ATOMIC_FETCH;
                    let is_fetch = (ins.imm & BPF_ATOMIC_FETCH) != 0 || ins.imm == BPF_ATOMIC_XCHG;
                    if tag == FA_TAG {
                        let fi = ((addr >> 36) & 0xffffu64) as usize;
                        let base_cell = ((addr >> 16) & 0xfffu64) as usize;
                        let boff = (addr & 0xffffu64) as usize;
                        let mut done_fa = false;
                        if fi < prog.maps.len() {
                            let m = &prog.maps[fi].1;
                            let vsz = m.value_size as usize;
                            if boff <= vsz && vsz - boff >= sz {
                                if let Some(ref cells) = m.fast_array_u64 {
                                    let ci = base_cell.saturating_add(boff >> 3);
                                    if ci < cells.len() && sz == 8 && (boff & 7usize) == 0usize {
                                        touched_fa = true;
                                        let cell = &cells[ci];
                                        if ins.imm == BPF_ATOMIC_XCHG {
                                            regs[ins.src()] = cell.swap(src_val);
                                            done_fa = true;
                                        } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                                            regs[0] = match cell.compare_exchange(regs[0], src_val) {
                                                Ok(old) => old,
                                                Err(act) => act,
                                            };
                                            done_fa = true;
                                        } else if base_op == 0x00 {
                                            let old = cell.fetch_add(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else if base_op == 0x40 {
                                            let old = cell.fetch_or(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else if base_op == 0x50 {
                                            let old = cell.fetch_and(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else if base_op == 0xa0 {
                                            let old = cell.fetch_xor(src_val);
                                            if is_fetch { regs[ins.src()] = old; }
                                            done_fa = true;
                                        } else {
                                            res = Some(Err(EINVAL));
                                            break;
                                        }
                                    } else if ci < cells.len() && sz == 4 && (boff & 3usize) == 0usize {
                                        let sh = if (boff & 4usize) != 0 { 32u64 } else { 0u64 };
                                        let fmask = 0xffff_ffffu64 << sh;
                                        let cell = &cells[ci];
                                        let mut tries: u32 = 0;
                                        let mut cas_ok = false;
                                        let mut old32_out = 0u64;
                                        let mut bad_op = false;
                                        while tries < 64u32
                                            invariant 0 <= tries <= 64u32, sh == 0u64 || sh == 32u64,
                                            decreases 64u32 - tries,
                                        {
                                            let full_cur = cell.load_relaxed();
                                            let cur = (full_cur >> sh) & 0xffff_ffffu64;
                                            let v32 = src_val & 0xffff_ffffu64;
                                            let next32 = if ins.imm == BPF_ATOMIC_XCHG {
                                                v32
                                            } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                                                if cur == (regs[0] & 0xffff_ffffu64) { v32 } else { cur }
                                            } else {
                                                match base_op {
                                                    0x00 => cur.wrapping_add(v32) & 0xffff_ffffu64,
                                                    0x40 => cur | v32,
                                                    0x50 => cur & v32,
                                                    0xa0 => cur ^ v32,
                                                    _ => {
                                                        bad_op = true;
                                                        break;
                                                    }
                                                }
                                            };
                                            let full_next = (full_cur & !fmask) | (next32 << sh);
                                            if cell.compare_exchange(full_cur, full_next).is_ok() {
                                                old32_out = cur;
                                                cas_ok = true;
                                                break;
                                            }
                                            tries += 1;
                                        }
                                        if bad_op {
                                            res = Some(Err(EINVAL));
                                            break;
                                        }
                                        if cas_ok {
                                            touched_fa = true;
                                            if ins.imm == BPF_ATOMIC_CMPXCHG {
                                                regs[0] = old32_out;
                                            } else if is_fetch {
                                                regs[ins.src()] = old32_out;
                                            }
                                            done_fa = true;
                                        }
                                    }
                                }
                            }
                        }
                        if !done_fa {
                            if !touched_fa {
                                return None;
                            }
                            res = Some(Err(EFAULT));
                            break;
                        }
                    } else if tag == MV_TAG {
                        let slot = ((addr >> 16) & 0xfu64) as usize;
                        let boff = (addr & 0xffffu64) as usize;
                        if slot >= mv_cnt || boff > mv_meta[slot].2 || mv_meta[slot].2 - boff < sz {
                            res = Some(Err(EFAULT));
                            break;
                        }
                        let cur = match fast_read_buf(&mv_bufs[slot], boff, sz) {
                            Ok(v) => v,
                            Err(e) => {
                                res = Some(Err(e));
                                break;
                            }
                        };
                        let next = if ins.imm == BPF_ATOMIC_XCHG {
                            src_val
                        } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                            if cur == regs[0] { src_val } else { cur }
                        } else {
                            match base_op {
                                0x00 => cur.wrapping_add(src_val),
                                0x40 => cur | src_val,
                                0x50 => cur & src_val,
                                0xa0 => cur ^ src_val,
                                _ => {
                                    res = Some(Err(EINVAL));
                                    break;
                                }
                            }
                        };
                        if let Err(e) = fast_write_buf(&mut mv_bufs[slot], boff, sz, next) {
                            res = Some(Err(e));
                            break;
                        }
                        mv_meta[slot].3 = true;
                        #[verifier::truncate]
                        let cur32 = cur as u32;
                        if ins.imm == BPF_ATOMIC_CMPXCHG {
                            regs[0] = if sz == 4 { cur32 as u64 } else { cur };
                        } else if is_fetch {
                            regs[ins.src()] = if sz == 4 { cur32 as u64 } else { cur };
                        }
                    } else if tag == STK_TAG && addr >= STK_TAG && (addr - STK_TAG) < 512u64 {
                        let soff = (addr - STK_TAG) as usize;
                        let cur = match fast_read_buf(&stack, soff, sz) {
                            Ok(v) => v,
                            Err(e) => {
                                res = Some(Err(e));
                                break;
                            }
                        };
                        let next = if ins.imm == BPF_ATOMIC_XCHG {
                            src_val
                        } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                            if cur == regs[0] { src_val } else { cur }
                        } else {
                            match base_op {
                                0x00 => cur.wrapping_add(src_val),
                                0x40 => cur | src_val,
                                0x50 => cur & src_val,
                                0xa0 => cur ^ src_val,
                                _ => {
                                    res = Some(Err(EINVAL));
                                    break;
                                }
                            }
                        };
                        if let Err(e) = fast_write_buf(&mut stack, soff, sz, next) {
                            res = Some(Err(e));
                            break;
                        }
                        #[verifier::truncate]
                        let cur32 = cur as u32;
                        if ins.imm == BPF_ATOMIC_CMPXCHG {
                            regs[0] = if sz == 4 { cur32 as u64 } else { cur };
                        } else if is_fetch {
                            regs[ins.src()] = if sz == 4 { cur32 as u64 } else { cur };
                        }
                    } else {
                        if !touched_fa {
                            return None;
                        }
                        res = Some(Err(EFAULT));
                        break;
                    }
                } else {
                    let val = if ins.class() == BPF_STX { regs[ins.src()] } else { (ins.imm as i64) as u64 };
                    let w_res: Result<(), i32> = if tag == CTX_TAG && addr >= CTX_TAG && (addr - CTX_TAG) < 0x1000_0000u64 {
                        fast_write_buf(ctx, (addr - CTX_TAG) as usize, sz, val)
                    } else if tag == STK_TAG && addr >= STK_TAG && (addr - STK_TAG) < 512u64 {
                        fast_write_buf(&mut stack, (addr - STK_TAG) as usize, sz, val)
                    } else if tag == MV_TAG {
                        let slot = ((addr >> 16) & 0xfu64) as usize;
                        let boff = (addr & 0xffffu64) as usize;
                        if slot < mv_cnt && boff <= mv_meta[slot].2 && mv_meta[slot].2 - boff >= sz {
                            let wr = fast_write_buf(&mut mv_bufs[slot], boff, sz, val);
                            if wr.is_ok() {
                                mv_meta[slot].3 = true;
                            }
                            wr
                        } else {
                            Err(EFAULT)
                        }
                    } else if tag == FA_TAG {
                        let fi = ((addr >> 36) & 0xffffu64) as usize;
                        let base_cell = ((addr >> 16) & 0xfffu64) as usize;
                        let boff = (addr & 0xffffu64) as usize;
                        if fi < prog.maps.len() {
                            let m = &prog.maps[fi].1;
                            let vsz = m.value_size as usize;
                            if boff <= vsz && vsz - boff >= sz {
                                if let Some(ref cells) = m.fast_array_u64 {
                                    let ci = base_cell.saturating_add(boff >> 3);
                                    let sub = (boff & 7usize) as u64;
                                    if ci < cells.len() && sz == 8 && sub == 0u64 {
                                        touched_fa = true;
                                        cells[ci].store(val);
                                        Ok(())
                                    } else if ci < cells.len() && sub < 8u64 && sub.saturating_add(sz as u64) <= 8u64 {
                                        let sh = sub * 8u64;
                                        let cell = &cells[ci];
                                        let lmask = if sz == 4 {
                                            0xffff_ffffu64
                                        } else if sz == 2 {
                                            0xffffu64
                                        } else if sz == 1 {
                                            0xffu64
                                        } else {
                                            u64::MAX
                                        };
                                        let fmask = lmask << sh;
                                        let mut tries: u32 = 0;
                                        let mut ok_cas = false;
                                        while tries < 64u32
                                            invariant 0 <= tries <= 64u32, sh < 64u64,
                                            decreases 64u32 - tries,
                                        {
                                            let cur = cell.load_relaxed();
                                            let nxt = (cur & !fmask) | ((val & lmask) << sh);
                                            if cell.compare_exchange(cur, nxt).is_ok() {
                                                ok_cas = true;
                                                break;
                                            }
                                            tries += 1;
                                        }
                                        if ok_cas {
                                            touched_fa = true;
                                            Ok(())
                                        } else {
                                            Err(EFAULT)
                                        }
                                    } else {
                                        Err(EFAULT)
                                    }
                                } else {
                                    Err(EFAULT)
                                }
                            } else {
                                Err(EFAULT)
                            }
                        } else {
                            Err(EFAULT)
                        }
                    } else {
                        Err(EFAULT)
                    };
                    if let Err(e) = w_res {
                        res = Some(Err(e));
                        break;
                    }
                }
            }
            BPF_LD => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => {
                        res = Some(Err(e));
                        break;
                    }
                };
                if pkt.is_empty() {
                    res = Some(Err(EFAULT));
                    break;
                }
                let off_u64 = if ins.mode() == BPF_IND {
                    (regs[ins.src()] as i64).wrapping_add(ins.imm as i64) as u64
                } else {
                    #[verifier::truncate]
                    let uimm = ins.imm as u32;
                    uimm as u64
                };
                if off_u64 > (usize::MAX as u64) {
                    res = Some(Err(EFAULT));
                    break;
                }
                let off = off_u64 as usize;
                if off > pkt.len() || pkt.len() - off < sz {
                    res = Some(Err(EFAULT));
                    break;
                }
                regs[0] = match sz {
                    1 => pkt[off] as u64,
                    2 => u16_from_be([pkt[off], pkt[off + 1]]) as u64,
                    4 => u32_from_be([pkt[off], pkt[off + 1], pkt[off + 2], pkt[off + 3]]) as u64,
                    _ => {
                        res = Some(Err(EINVAL));
                        break;
                    }
                };
            }
            BPF_JMP | BPF_JMP32 => {
                let op = ins.op();
                if op == BPF_EXIT {
                    res = Some(Ok(regs[0]));
                    break;
                } else if op == BPF_CALL {
                    if ins.src() != 0 {
                        if !touched_fa {
                            return None;
                        }
                        res = Some(Err(EINVAL));
                        break;
                    }
                    let fid = ins.imm;
                    if fid == BPF_FUNC_MAP_LOOKUP_ELEM {
                        if (regs[1] & TAG_MASK) != MAP_TAG {
                            if !touched_fa { return None; }
                            res = Some(Err(EINVAL));
                            break;
                        }
                        let fi = (regs[1] & 0xffff_ffffu64) as usize;
                        if fi >= prog.maps.len() {
                            res = Some(Err(EINVAL));
                            break;
                        }
                        let m = &prog.maps[fi].1;
                        let ksz = m.key_size as usize;
                        if ksz == 0 || ksz > 64 {
                            if !touched_fa { return None; }
                            res = Some(Err(EINVAL));
                            break;
                        }
                        let kaddr = regs[2];
                        let ktag = kaddr & TAG_MASK;
                        let mut key_buf = [0u8; 64];
                        let ksrc_ok = if ktag == STK_TAG && kaddr >= STK_TAG && (kaddr - STK_TAG) < 512u64 {
                            let off = (kaddr - STK_TAG) as usize;
                            if off <= 512usize && 512usize - off >= ksz {
                                let mut ki: usize = 0;
                                while ki < ksz
                                    invariant 0 <= ki <= ksz, ksz <= 64usize, off + ksz <= 512usize, key_buf@.len() == 64usize, stack@.len() == 512usize,
                                    decreases ksz - ki,
                                {
                                    key_buf[ki] = stack[off + ki];
                                    ki += 1;
                                }
                                true
                            } else {
                                false
                            }
                        } else if ktag == CTX_TAG && kaddr >= CTX_TAG && (kaddr - CTX_TAG) < 0x1000_0000u64 {
                            let off = (kaddr - CTX_TAG) as usize;
                            if off <= ctx.len() && ctx.len() - off >= ksz {
                                let mut ki: usize = 0;
                                while ki < ksz
                                    invariant 0 <= ki <= ksz, ksz <= 64usize, off + ksz <= ctx@.len(), key_buf@.len() == 64usize,
                                    decreases ksz - ki,
                                {
                                    key_buf[ki] = ctx[off + ki];
                                    ki += 1;
                                }
                                true
                            } else {
                                false
                            }
                        } else {
                            false
                        };
                        if !ksrc_ok {
                            if !touched_fa { return None; }
                            res = Some(Err(EFAULT));
                            break;
                        }
                        if let Some(ref cells) = m.fast_array_u64 {
                            let vsz = m.value_size as usize;
                            let words = vsz / 8usize;
                            let idx = g32(&key_buf[..ksz], 0) as usize;
                            if idx >= (m.max_entries as usize) || words == 0 {
                                regs[0] = 0;
                            } else {
                                let base_cell = if m.map_type == BPF_MAP_TYPE_PERCPU_ARRAY {
                                    idx.saturating_mul(ncpus).saturating_add(cpu).saturating_mul(words)
                                } else {
                                    idx.saturating_mul(words)
                                };
                                if base_cell <= cells.len() && words <= cells.len() - base_cell && base_cell < 4096 {
                                    regs[0] = FA_TAG | ((fi as u64) << 36) | ((base_cell as u64) << 16);
                                } else {
                                    regs[0] = 0;
                                }
                            }
                        } else if m.entry_count.load_relaxed() == 0
                            && (m.map_type == BPF_MAP_TYPE_HASH
                                || m.map_type == BPF_MAP_TYPE_LRU_HASH
                                || m.map_type == BPF_MAP_TYPE_PERCPU_HASH
                                || m.map_type == BPF_MAP_TYPE_LRU_PERCPU_HASH
                                || m.map_type == BPF_MAP_TYPE_LPM_TRIE)
                        {
                            regs[0] = 0;
                        } else {
                            let mut hit_slot: Option<usize> = None;
                            let mut si: usize = 0;
                            while si < mv_cnt
                                invariant 0 <= si <= mv_cnt, mv_cnt <= 8usize,
                                    ksz <= 64usize, key_buf@.len() == 64usize,
                                    mv_keys@.len() == 8usize,
                                    forall|x: int| 0 <= x < 8 ==> mv_keys@[x]@.len() == 64usize,
                                    hit_slot.is_some() ==> hit_slot.unwrap() < mv_cnt,
                                decreases mv_cnt - si,
                            {
                                if mv_meta[si].0 == fi && mv_meta[si].1 == ksz && bytes_eq(&mv_keys[si][..ksz], &key_buf[..ksz]) {
                                    hit_slot = Some(si);
                                    break;
                                }
                                si += 1;
                            }
                            if let Some(hs) = hit_slot {
                                regs[0] = MV_TAG | ((hs as u64) << 16);
                            } else if mv_cnt >= 8usize {
                                if !touched_fa { return None; }
                                res = Some(Err(ENOMEM));
                                break;
                            } else if let Ok(v) = m.op(0, &key_buf[..ksz], &[], 0, Some(cpu)) {
                                if v.is_empty() || v.len() > 64 {
                                    regs[0] = 0;
                                } else {
                                    let slot = mv_cnt;
                                    let vlen = v.len();
                                    let mut ki: usize = 0;
                                    while ki < ksz
                                        invariant 0 <= ki <= ksz, ksz <= 64usize, slot < 8usize, mv_keys@.len() == 8,
                                            forall|x: int| 0 <= x < 8 ==> mv_keys@[x]@.len() == 64,
                                        decreases ksz - ki,
                                    {
                                        mv_keys[slot][ki] = key_buf[ki];
                                        ki += 1;
                                    }
                                    let mut vi: usize = 0;
                                    while vi < vlen
                                        invariant 0 <= vi <= vlen, vlen <= 64usize, vlen == v@.len(), slot < 8usize, mv_bufs@.len() == 8,
                                            forall|x: int| 0 <= x < 8 ==> mv_bufs@[x]@.len() == 64,
                                        decreases vlen - vi,
                                    {
                                        mv_bufs[slot][vi] = v[vi];
                                        vi += 1;
                                    }
                                    mv_meta[slot] = (fi, ksz, vlen, false);
                                    mv_cnt += 1;
                                    regs[0] = MV_TAG | ((slot as u64) << 16);
                                }
                            } else {
                                regs[0] = 0;
                            }
                        }
                    } else if fid == BPF_FUNC_KTIME_GET_NS || fid == BPF_FUNC_KTIME_GET_BOOT_NS || fid == BPF_FUNC_KTIME_GET_COARSE_NS {
                        regs[0] = crate::time::now_ns();
                    } else if fid == BPF_FUNC_JIFFIES64 {
                        regs[0] = crate::time::now_ns() / 4_000_000;
                    } else if fid == BPF_FUNC_GET_PRANDOM_U32 {
                        #[verifier::truncate]
                        let r = (crate::time::now_ns() ^ ((cpu as u64) << 17)) as u32;
                        regs[0] = r as u64;
                    } else if fid == BPF_FUNC_GET_SMP_PROCESSOR_ID {
                        regs[0] = cpu as u64;
                    } else if fid == BPF_FUNC_GET_NUMA_NODE_ID {
                        regs[0] = 0;
                    } else if fid == BPF_FUNC_GET_CURRENT_PID_TGID {
                        let pid = match crate::process::current_process() {
                            Some(p) => p.pid as u64,
                            None => 0,
                        };
                        #[verifier::truncate]
                        let pid32 = pid as u32;
                        let tid = match crate::process::current_thread() {
                            Some(t) => t.tid as u64,
                            None => pid32 as u64,
                        };
                        regs[0] = (pid << 32) | tid;
                    } else if fid == BPF_FUNC_GET_CURRENT_UID_GID {
                        let c = crate::perm::current();
                        regs[0] = (c.uid as u64) | ((c.gid as u64) << 32);
                    } else if fid == BPF_FUNC_GET_CURRENT_CGROUP_ID {
                        let pid = match crate::process::current_process() {
                            Some(p) => p.pid,
                            None => 0,
                        };
                        regs[0] = crate::cgroup::cgroup_id_of_pid(pid);
                    } else {
                        if !touched_fa {
                            return None;
                        }
                        res = Some(Err(EINVAL));
                        break;
                    }
                } else if op == BPF_JA {
                    let tgt_opt = if ins.class() == BPF_JMP {
                        branch_target(pc, ins.off, prog.insns.len())
                    } else {
                        let t = (pc as i64) + 1 + (ins.imm as i64);
                        if t >= 0 && (t as usize) < prog.insns.len() { Some(t as usize) } else { None }
                    };
                    let Some(tgt) = tgt_opt else {
                        res = Some(Err(EINVAL));
                        break;
                    };
                    pc = tgt;
                    continue;
                } else {
                    let is32 = ins.class() == BPF_JMP32;
                    let (a, b) = if is32 {
                        #[verifier::truncate]
                        let a32 = regs[ins.dst()] as u32;
                        #[verifier::truncate]
                        let b32 = (if ins.is_src_reg() { regs[ins.src()] } else { ins.imm as u64 }) as u32;
                        (a32 as u64, b32 as u64)
                    } else {
                        (
                            regs[ins.dst()],
                            if ins.is_src_reg() { regs[ins.src()] } else { (ins.imm as i64) as u64 },
                        )
                    };
                    match eval_jmp_cond_word(is32, op, a, b) {
                        Ok(true) => {
                            let Some(tgt) = branch_target(pc, ins.off, prog.insns.len()) else {
                                res = Some(Err(EINVAL));
                                break;
                            };
                            pc = tgt;
                            continue;
                        }
                        Ok(false) => {}
                        Err(e) => {
                            res = Some(Err(e));
                            break;
                        }
                    }
                }
            }
            _ => {
                res = Some(Err(EINVAL));
                break;
            }
        }
        pc += 1;
        if pc == prog.insns.len() {
            res = Some(Ok(regs[0]));
        }
    }
    let final_res = match res {
        Some(r) => r,
        None => Ok(regs[0]),
    };
    let mut fi_s: usize = 0;
    while fi_s < mv_cnt
        invariant 0 <= fi_s <= mv_cnt, mv_cnt <= 8usize,
        decreases mv_cnt - fi_s,
    {
        if mv_meta[fi_s].3 {
            let map_idx = mv_meta[fi_s].0;
            let klen = mv_meta[fi_s].1;
            let vlen = mv_meta[fi_s].2;
            if map_idx < prog.maps.len() && klen <= 64 && vlen <= 64 {
                let _ = prog.maps[map_idx].1.op(1, &mv_keys[fi_s][..klen], &mv_bufs[fi_s][..vlen], 0, Some(cpu));
            }
        }
        fi_s += 1;
    }
    Some(final_res)
}

#[verifier::exec_allows_no_decreases_clause]
fn eval_bpf_interp_at(
    prog: &BpfProg,
    init_regs: [u64; 11],
    start_pc: usize,
    pkt_base: u64,
    rt_id: u64,
    tail_depth: u32,
    max_budget: usize,
    allow_foreach: bool,
) -> Result<u64, i32> {
    let mut regs = init_regs;
    let mut call_frames: Vec<(usize, [u64; 5])> = Vec::new();
    let mut foreach_iter: Vec<(usize, usize, u64, u64, u64, Arc<BpfMap>, Vec<(Vec<u8>, Vec<u8>)>, usize)> = Vec::new();
    let mut pc: usize = start_pc;
    let mut budget: usize = max_budget;
    let mut ires: Result<u64, i32> = Ok(0);

    if prog.insns.len() > MAX_BPF_INSNS || pc >= prog.insns.len() {
        return Err(EINVAL);
    }
    'vm: while pc < prog.insns.len() && budget > 0
        invariant
            0 <= budget <= max_budget,
            prog.insns@.len() <= MAX_BPF_INSNS,
            call_frames@.len() <= 7,
        decreases budget,
    {
        budget -= 1;
        let ins = prog.insns[pc];
        if !ins.regs_valid() {
            ires = Err(EINVAL);
            break 'vm;
        }
        if ins.code == 0x18 {
            if pc + 1 >= prog.insns.len() {
                ires = Err(EINVAL);
                break 'vm;
            }
            #[verifier::truncate]
            let lo32 = ins.imm as u32;
            let lo = lo32 as u64;
            #[verifier::truncate]
            let hi32 = prog.insns[pc + 1].imm as u32;
            let hi = hi32 as u64;
            if ins.src() == BPF_PSEUDO_MAP_FD {
                let mut found_tok: Option<u64> = None;
                let mut fi: usize = 0;
                while fi < prog.maps.len()
                    invariant
                        0 <= fi <= prog.maps@.len(),
                    decreases prog.maps@.len() - fi,
                {
                    if prog.maps[fi].0 == pc {
                        found_tok = Some(encode_map_token(prog.maps[fi].1.id));
                        break;
                    }
                    fi += 1;
                }
                let Some(tok) = found_tok else { ires = Err(EINVAL); break 'vm; };
                regs[ins.dst()] = tok;
            } else if ins.src() == BPF_PSEUDO_FUNC {
                let tgt = (pc as i64) + 1 + (ins.imm as i64);
                if tgt < 0 || (tgt as usize) >= prog.insns.len() {
                    ires = Err(EINVAL);
                    break 'vm;
                }
                regs[ins.dst()] = 0x5000_0000_0000_0000u64 | (tgt as u64);
            } else {
                regs[ins.dst()] = lo | (hi << 32);
            }
            pc += 2;
            continue;
        }
        match ins.class() {
            BPF_ALU64 | BPF_ALU => {
                let is64 = ins.class() == BPF_ALU64;
                if ins.op() == BPF_END {
                    let v = regs[ins.dst()];
                    regs[ins.dst()] = match (ins.is_src_reg(), ins.imm) {
                        (false, 16) => {
                            #[verifier::truncate]
                            let v16 = v as u16;
                            v16 as u64
                        }
                        (false, 32) => {
                            #[verifier::truncate]
                            let v32 = v as u32;
                            v32 as u64
                        }
                        (false, 64) => v,
                        (true, 16) => {
                            #[verifier::truncate]
                            let v16 = v as u16;
                            swap_u16(v16) as u64
                        }
                        (true, 32) => {
                            #[verifier::truncate]
                            let v32 = v as u32;
                            swap_u32(v32) as u64
                        }
                        (true, 64) => swap_u64(v),
                        _ => {
                            ires = Err(EINVAL);
                            break 'vm;
                        }
                    };
                } else if ins.op() == BPF_MOV && ins.off != 0 {
                    let v = regs[ins.src()];
                    regs[ins.dst()] = match ins.off {
                        8 => {
                            #[verifier::truncate]
                            let s8 = v as i8;
                            (s8 as i64) as u64
                        }
                        16 => {
                            #[verifier::truncate]
                            let s16 = v as i16;
                            (s16 as i64) as u64
                        }
                        32 => {
                            #[verifier::truncate]
                            let s32 = v as i32;
                            (s32 as i64) as u64
                        }
                        _ => {
                            ires = Err(EINVAL);
                            break 'vm;
                        }
                    };
                    if !is64 {
                        #[verifier::truncate]
                        let d32 = regs[ins.dst()] as u32;
                        regs[ins.dst()] = d32 as u64;
                    }
                } else if is64 {
                    let a = regs[ins.dst()];
                    let b = if ins.is_src_reg() { regs[ins.src()] } else { (ins.imm as i64) as u64 };
                    match eval_alu64_word(ins.op(), a, b) {
                        Ok(v) => regs[ins.dst()] = v,
                        Err(e) => {
                            ires = Err(e);
                            break 'vm;
                        }
                    }
                } else {
                    #[verifier::truncate]
                    let a = regs[ins.dst()] as u32;
                    #[verifier::truncate]
                    let b = (if ins.is_src_reg() { regs[ins.src()] } else { ins.imm as u64 }) as u32;
                    match eval_alu32_word(ins.op(), a, b) {
                        Ok(v) => regs[ins.dst()] = v as u64,
                        Err(e) => {
                            ires = Err(e);
                            break 'vm;
                        }
                    }
                }
            }
            BPF_LDX => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => {
                        ires = Err(e);
                        break 'vm;
                    }
                };
                let addr = (regs[ins.src()] as i64).wrapping_add(ins.off as i64) as u64;
                let (cbase, cend) = rt_ctx_bounds(rt_id);
                let (eff_addr, eff_sz) = if cbase != 0 && addr >= cbase && addr < cend {
                    let coff = addr - cbase;
                    if is_net_skb_prog(prog.prog_type) && (sz == 4 || sz == 8) && coff == 76 {
                        (sat_add_u64(cbase, 200), 8usize)
                    } else if is_net_skb_prog(prog.prog_type) && (sz == 4 || sz == 8) && coff == 80 {
                        (sat_add_u64(cbase, 208), 8usize)
                    } else if prog.prog_type == BPF_PROG_TYPE_XDP && (sz == 4 || sz == 8) && coff == 0 {
                        (sat_add_u64(cbase, 24), 8usize)
                    } else if prog.prog_type == BPF_PROG_TYPE_XDP && (sz == 4 || sz == 8) && coff == 8 {
                        (sat_add_u64(cbase, 32), 8usize)
                    } else {
                        (addr, sz)
                    }
                } else {
                    (addr, sz)
                };
                let bytes = match verified_mem_rw(eff_addr, eff_sz, rt_id, None, None) {
                    Ok(b) => b,
                    Err(e) => {
                        ires = Err(e);
                        break 'vm;
                    }
                };
                if bytes.len() < eff_sz {
                    ires = Err(EFAULT);
                    break 'vm;
                }
                let raw = match eff_sz {
                    1 => bytes[0] as u64,
                    2 => u16_from_le([bytes[0], bytes[1]]) as u64,
                    4 => u32_from_le([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64,
                    8 => u64_from_le([bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]]),
                    _ => 0,
                };
                regs[ins.dst()] = if ins.mode() == BPF_MEMSX {
                    match sz {
                        1 => {
                            #[verifier::truncate]
                            let s8 = raw as u8 as i8;
                            (s8 as i64) as u64
                        }
                        2 => {
                            #[verifier::truncate]
                            let s16 = raw as u16 as i16;
                            (s16 as i64) as u64
                        }
                        4 => {
                            #[verifier::truncate]
                            let s32 = raw as u32 as i32;
                            (s32 as i64) as u64
                        }
                        _ => raw,
                    }
                } else {
                    raw
                };
            }
            BPF_ST | BPF_STX => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => {
                        ires = Err(e);
                        break 'vm;
                    }
                };
                let addr = (regs[ins.dst()] as i64).wrapping_add(ins.off as i64) as u64;
                if ins.mode() == BPF_ATOMIC {
                    if sz != 4 && sz != 8 {
                        ires = Err(EINVAL);
                        break 'vm;
                    }
                    let old_b = match verified_mem_rw(addr, sz, rt_id, None, None) {
                        Ok(b) => b,
                        Err(e) => {
                            ires = Err(e);
                            break 'vm;
                        }
                    };
                    let cur = if sz == 4 { g32(&old_b, 0) as u64 } else { g64(&old_b, 0) };
                    let val = regs[ins.src()];
                    let base_op = ins.imm & !BPF_ATOMIC_FETCH;
                    let next = if ins.imm == BPF_ATOMIC_XCHG {
                        val
                    } else if ins.imm == BPF_ATOMIC_CMPXCHG {
                        if cur == regs[0] { val } else { cur }
                    } else {
                        match base_op {
                            0x00 => cur.wrapping_add(val),
                            0x40 => cur | val,
                            0x50 => cur & val,
                            0xa0 => cur ^ val,
                            _ => {
                                ires = Err(EINVAL);
                                break 'vm;
                            }
                        }
                    };
                    if let Err(e) = verified_mem_rw(addr, sz, rt_id, Some(next), None) {
                        ires = Err(e);
                        break 'vm;
                    }
                    #[verifier::truncate]
                    let cur32 = cur as u32;
                    if ins.imm == BPF_ATOMIC_CMPXCHG {
                        regs[0] = if sz == 4 { cur32 as u64 } else { cur };
                    } else if (ins.imm & BPF_ATOMIC_FETCH) != 0 || ins.imm == BPF_ATOMIC_XCHG {
                        regs[ins.src()] = if sz == 4 { cur32 as u64 } else { cur };
                    }
                } else {
                    let val = if ins.class() == BPF_STX { regs[ins.src()] } else { (ins.imm as i64) as u64 };
                    if let Err(e) = verified_mem_rw(addr, sz, rt_id, Some(val), None) {
                        ires = Err(e);
                        break 'vm;
                    }
                }
            }
            BPF_LD => {
                let sz = match insn_mem_bytes(ins.size()) {
                    Ok(s) => s as usize,
                    Err(e) => {
                        ires = Err(e);
                        break 'vm;
                    }
                };
                let off = if ins.mode() == BPF_IND {
                    (regs[ins.src()] as i64).wrapping_add(ins.imm as i64) as u64
                } else {
                    #[verifier::truncate]
                    let uimm = ins.imm as u32;
                    uimm as u64
                };
                let paddr = sat_add_u64(pkt_base, off);
                if pkt_base == 0 || !rt_pkt_in_bounds(paddr, sz, rt_id) {
                    ires = Err(EFAULT);
                    break 'vm;
                }
                let bytes = match verified_mem_rw(paddr, sz, rt_id, None, None) {
                    Ok(b) => b,
                    Err(e) => {
                        ires = Err(e);
                        break 'vm;
                    }
                };
                if bytes.len() < sz {
                    ires = Err(EFAULT);
                    break 'vm;
                }
                regs[0] = match sz {
                    1 => bytes[0] as u64,
                    2 => u16_from_be([bytes[0], bytes[1]]) as u64,
                    4 => u32_from_be([bytes[0], bytes[1], bytes[2], bytes[3]]) as u64,
                    _ => {
                        ires = Err(EINVAL);
                        break 'vm;
                    }
                };
            }
            BPF_JMP | BPF_JMP32 => {
                let op = ins.op();
                if op == BPF_EXIT {
                    let fdepth = call_frames.len();
                    let cont_fe = if let Some(fe) = foreach_iter.last() {
                        fe.0 == fdepth
                    } else {
                        false
                    };
                    if cont_fe {
                        if let Some(mut fe) = foreach_iter.pop() {
                            if regs[0] == 0 && fe.7 < fe.6.len() {
                                let idx = fe.7;
                                fe.7 = idx + 1;
                                fe.4 = sat_add_u64(fe.4, 1);
                                let cb_pc = fe.1;
                                let map_tok = fe.2;
                                let cb_ctx = fe.3;
                                let m_arc = Arc::clone(&fe.5);
                                let k_next = fe.6[idx].0.clone();
                                let v_next = fe.6[idx].1.clone();
                                foreach_iter.push(fe);
                                let (kptr, vptr) = bpf_stage_foreach_kv(rt_id, &m_arc, k_next, v_next);
                                regs[1] = map_tok;
                                regs[2] = kptr;
                                regs[3] = vptr;
                                regs[4] = cb_ctx;
                                regs[5] = 0;
                                pc = cb_pc;
                                continue;
                            } else {
                                let ret_cnt = fe.4;
                                if let Some((ret_pc, saved)) = call_frames.pop() {
                                    regs[6] = saved[0];
                                    regs[7] = saved[1];
                                    regs[8] = saved[2];
                                    regs[9] = saved[3];
                                    regs[10] = saved[4];
                                    regs[0] = ret_cnt;
                                    pc = ret_pc;
                                    continue;
                                }
                                ires = Ok(ret_cnt);
                                break 'vm;
                            }
                        }
                    }
                    if let Some((ret_pc, saved)) = call_frames.pop() {
                        regs[6] = saved[0];
                        regs[7] = saved[1];
                        regs[8] = saved[2];
                        regs[9] = saved[3];
                        regs[10] = saved[4];
                        pc = ret_pc;
                        continue;
                    }
                    ires = Ok(regs[0]);
                    break 'vm;
                } else if op == BPF_CALL {
                    if ins.src() == BPF_PSEUDO_CALL {
                        if call_frames.len() >= 7 {
                            ires = Err(E2BIG);
                            break 'vm;
                        }
                        let tgt = (pc as i64) + 1 + (ins.imm as i64);
                        if tgt < 0 || (tgt as usize) >= prog.insns.len() {
                            ires = Err(EINVAL);
                            break 'vm;
                        }
                        call_frames.push((pc + 1, [regs[6], regs[7], regs[8], regs[9], regs[10]]));
                        regs[10] = sat_add_u64(regs[10], 512);
                        pc = tgt as usize;
                        continue;
                    } else if ins.imm == BPF_FUNC_FOR_EACH_MAP_ELEM {
                        if !allow_foreach || regs[4] != 0 || call_frames.len() >= 7 || (regs[2] >> 32) != 0x5000_0000u64 {
                            regs[0] = bpf_neg_err(if call_frames.len() >= 7 { E2BIG } else { EINVAL });
                        } else if let Some(m) = rt_find_map(rt_id, regs[1]) {
                            let cb_pc = (regs[2] & 0xffff_ffffu64) as usize;
                            if cb_pc < prog.insns.len() {
                                let entries = bpf_collect_map_entries(&m);
                                if entries.is_empty() {
                                    regs[0] = 0;
                                } else {
                                    let k0 = entries[0].0.clone();
                                    let v0 = entries[0].1.clone();
                                    let (kptr, vptr) = bpf_stage_foreach_kv(rt_id, &m, k0, v0);
                                    call_frames.push((pc + 1, [regs[6], regs[7], regs[8], regs[9], regs[10]]));
                                    let fdepth = call_frames.len();
                                    foreach_iter.push((fdepth, cb_pc, regs[1], regs[3], 1, m, entries, 1));
                                    regs[2] = kptr;
                                    regs[4] = regs[3];
                                    regs[3] = vptr;
                                    regs[5] = 0;
                                    regs[10] = sat_add_u64(regs[10], 512);
                                    pc = cb_pc;
                                    continue;
                                }
                            } else {
                                regs[0] = bpf_neg_err(EINVAL);
                            }
                        } else {
                            regs[0] = bpf_neg_err(EINVAL);
                        }
                    } else if ins.imm == BPF_FUNC_TAIL_CALL {
                        let mut tailed = false;
                        if tail_depth < 33 {
                            if let Some(m) = rt_find_map(rt_id, regs[2]) {
                                #[verifier::truncate]
                                let key32 = regs[3] as u32;
                                let key = u32_to_le(key32);
                                if let Ok(v) = m.op(0, &key, &[], 0, None) {
                                    let tid = g32(&v, 0);
                                    let tp_opt = {
                                        let gp = BPF_PROGS.lock_irqsave();
                                        reg_get_arc(&gp, tid)
                                    };
                                    if let Some(tp) = tp_opt {
                                        if tp.prog_type == prog.prog_type {
                                            let (cbase, cend) = rt_ctx_bounds(rt_id);
                                            let clen = sat_sub_u64(cend, cbase) as usize;
                                            if let Ok(mut ccopy) = verified_mem_rw(cbase, clen, rt_id, None, None) {
                                                let mut empty_pkt: [u8; 0] = [];
                                                let (tr, _, _, _) = eval_prog_with_sock(&tp, &mut ccopy, &mut empty_pkt, tail_depth + 1, 0, 0, 0);
                                                ires = tr;
                                                tailed = true;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if tailed {
                            break 'vm;
                        }
                        regs[0] = bpf_neg_err(ENOENT);
                    } else {
                        #[verifier::truncate]
                        let fid32 = ins.imm as u32;
                        regs[0] = jit_helper_trampoline(
                            fid32 as u64,
                            regs[1],
                            regs[2],
                            regs[3],
                            regs[4],
                            regs[5],
                            rt_id,
                        );
                    }
                } else if op == BPF_JA {
                    let tgt_opt = if ins.class() == BPF_JMP {
                        branch_target(pc, ins.off, prog.insns.len())
                    } else {
                        let t = (pc as i64) + 1 + (ins.imm as i64);
                        if t >= 0 && (t as usize) < prog.insns.len() {
                            Some(t as usize)
                        } else {
                            None
                        }
                    };
                    let Some(tgt) = tgt_opt else { ires = Err(EINVAL); break 'vm; };
                    pc = tgt;
                    continue;
                } else {
                    let is32 = ins.class() == BPF_JMP32;
                    let (a, b) = if is32 {
                        #[verifier::truncate]
                        let a32 = regs[ins.dst()] as u32;
                        #[verifier::truncate]
                        let b32 = (if ins.is_src_reg() { regs[ins.src()] } else { ins.imm as u64 }) as u32;
                        (a32 as u64, b32 as u64)
                    } else {
                        (
                            regs[ins.dst()],
                            if ins.is_src_reg() { regs[ins.src()] } else { (ins.imm as i64) as u64 },
                        )
                    };
                    match eval_jmp_cond_word(is32, op, a, b) {
                        Ok(true) => {
                            let Some(tgt) = branch_target(pc, ins.off, prog.insns.len()) else {
                                ires = Err(EINVAL);
                                break 'vm;
                            };
                            pc = tgt;
                            continue;
                        }
                        Ok(false) => {}
                        Err(e) => {
                            ires = Err(e);
                            break 'vm;
                        }
                    }
                }
            }
            _ => {
                ires = Err(EINVAL);
                break 'vm;
            }
        }
        pc += 1;
        if pc == prog.insns.len() {
            ires = Ok(regs[0]);
        }
    }
    ires
}

fn eval_prog_with_pkt(
    prog: &BpfProg,
    ctx: &mut [u8],
    pkt: &mut [u8],
    tail_depth: u32,
) -> (Result<u64, i32>, SockMapDecision) {
    let (r, d, _, _) = eval_prog_with_sock(prog, ctx, pkt, tail_depth, 0, 0, 0);
    (r, d)
}

#[verifier::exec_allows_no_decreases_clause]
fn eval_prog_with_sock(
    prog: &BpfProg,
    ctx: &mut [u8],
    pkt: &mut [u8],
    tail_depth: u32,
    sk_cookie: u64,
    sk_uid: u32,
    init_retval: i32,
) -> (Result<u64, i32>, SockMapDecision, i32, bool) {
    let t0 = if BPF_STATS_REFCNT.load() > 0 {
        Some(crate::time::now_ns())
    } else {
        None
    };

    if !prog.uses_helpers && prog.maps.is_empty() {
        if let Some(ref jit) = prog.jit {
            let (tramp_addr, _) = arch_exec_op(ArchExecOp::BpfTrampolineAddr, 0, 0, 0, &mut [], &[]);
            let (ret, _) = arch_exec_op(ArchExecOp::BpfJitCall, jit.base, tramp_addr, 0, ctx, &[]);
            let mut d = SOCKMAP_PASS;
            #[verifier::truncate]
            let iv = ret as i32;
            d.verdict = if iv == 0 { 0 } else { 1 };
            if let Some(start) = t0 {
                let dt = sat_sub_u64(crate::time::now_ns(), start);
                let _ = prog.run_cnt.fetch_add(1);
                let _ = prog.run_time_ns.fetch_add(dt);
            }
            return (Ok(ret), d, init_retval, false);
        }
    }
    if prog.fast_interp_ok {
        if let Some(res) = eval_fast_interp(prog, ctx, pkt) {
            let mut d = SOCKMAP_PASS;
            let r_i32 = match &res {
                Ok(v) => {
                    #[verifier::truncate]
                    let iv = *v as i32;
                    iv
                }
                Err(_) => 0,
            };
            d.verdict = if r_i32 == 0 { 0 } else { 1 };
            if let Some(start) = t0 {
                let dt = sat_sub_u64(crate::time::now_ns(), start);
                let _ = prog.run_cnt.fetch_add(1);
                let _ = prog.run_time_ns.fetch_add(dt);
            }
            return (res, d, init_retval, false);
        }
    }

    let mut interp_stack = if prog.jit.is_some() { Vec::new() } else { vec_zeroed(4096) };
    let anchor_arr = [0u8; 8];
    let (stack_base, stack_top) = if prog.jit.is_some() {
        let (anchor, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &anchor_arr);
        (sat_sub_u64(anchor, 8192), sat_add_u64(anchor, 256))
    } else {
        let (_, b) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut interp_stack, &[]);
        (b, sat_add_u64(b, 4096))
    };
    let (_, ctx_base) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, ctx, &[]);
    let ctx_end = sat_add_u64(ctx_base, ctx.len() as u64);
    let (pkt_base, pkt_end) = if !pkt.is_empty() {
        let (_, pb) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, pkt, &[]);
        (pb, sat_add_u64(pb, pkt.len() as u64))
    } else {
        (0, 0)
    };

    let rt_maps = if prog.maps.is_empty() {
        Vec::new()
    } else {
        let mut rm = Vec::with_capacity(prog.maps.len());
        let mut mi: usize = 0;
        while mi < prog.maps.len()
            invariant
                0 <= mi <= prog.maps@.len(),
            decreases prog.maps@.len() - mi,
        {
            rm.push((prog.maps[mi].0, Arc::clone(&prog.maps[mi].1)));
            mi += 1;
        }
        rm
    };

    let rt_id = NEXT_RT_ID.fetch_add(1);
    {
        let mut g = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
        g.push((
            rt_id,
            JitRtState {
                prog_id: prog.id,
                prog_maps: rt_maps,
                stack_base,
                stack_top,
                ctx_base,
                ctx_end,
                pkt_base,
                pkt_end,
                sk_cookie,
                sk_uid,
                retval: init_retval,
                retval_set: false,
                map_bufs: Vec::new(),
                rb_resvs: Vec::new(),
                cb_bufs: Vec::new(),
                retired_bufs: Vec::new(),
                decision: SOCKMAP_PASS,
            },
        ));
    }
    let mut rt_guard = RtGuard { rt_id };

    let res = if let Some(ref jit) = prog.jit {
        let (tramp_addr, _) = arch_exec_op(ArchExecOp::BpfTrampolineAddr, 0, 0, 0, &mut [], &[]);
        let (ret, _) = arch_exec_op(ArchExecOp::BpfJitCall, jit.base, tramp_addr, rt_id, ctx, &[]);
        Ok(ret)
    } else {
        let mut regs = [0u64; 11];
        regs[1] = ctx_base;
        regs[10] = sat_add_u64(stack_base, 512);
        let ires = eval_bpf_interp_at(prog, regs, 0, pkt_base, rt_id, tail_depth, 1_000_000, true);
        let _ = interp_stack.len();
        ires
    };

    let (mut d, drained_bufs, out_retval, out_retval_set) = {
        let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
        let g = &mut *g_lock;
        let mut dec = SOCKMAP_PASS;
        let mut rv = init_retval;
        let mut rv_set = false;
        let mut bufs: Vec<(Arc<BpfMap>, Vec<u8>, Vec<u8>)> = Vec::new();
        let mut i: usize = 0;
        while i < g.len()
            invariant
                0 <= i <= g@.len(),
            decreases g@.len() - i,
        {
            if g[i].0 == rt_id {
                dec = g[i].1.decision;
                rv = g[i].1.retval;
                rv_set = g[i].1.retval_set;
                while !g[i].1.map_bufs.is_empty()
                    invariant
                        i < g@.len(),
                    decreases g@[i as int].1.map_bufs@.len(),
                {
                    let (m, key, val_buf, _) = g[i].1.map_bufs.remove(0);
                    bufs.push((m, key, val_buf));
                }
                g.remove(i);
                break;
            }
            i += 1;
        }
        (dec, bufs, rv, rv_set)
    };
    rt_guard.rt_id = 0;
    let _ = &rt_guard;

    if d.verdict != 2 {
        let r_i32 = match &res {
            Ok(v) => {
                #[verifier::truncate]
                let iv = *v as i32;
                iv
            }
            Err(_) => 0,
        };
        d.verdict = if r_i32 == 0 { 0 } else { 1 };
    }

    let cpu = crate::percpu::this_cpu();
    let mut bi: usize = 0;
    while bi < drained_bufs.len()
        invariant
            0 <= bi <= drained_bufs@.len(),
        decreases drained_bufs@.len() - bi,
    {
        let _ = drained_bufs[bi].0.op(1, drained_bufs[bi].1.as_slice(), drained_bufs[bi].2.as_slice(), BPF_ANY, Some(cpu));
        bi += 1;
    }
    if let Some(start) = t0 {
        let dt = sat_sub_u64(crate::time::now_ns(), start);
        let _ = prog.run_cnt.fetch_add(1);
        let _ = prog.run_time_ns.fetch_add(dt);
    }
    (res, d, out_retval, out_retval_set)
}

// ---- Live BPF Hook Entrypoints (Cgroup, Sockmap, Trace/Kprobe/Uprobe) ------------------

fn ensure_bpffs_root_fn(g: &mut BpfFsTree) {
    let mut i: usize = 0;
    while i < g.nodes.len()
        invariant
            0 <= i <= g.nodes@.len(),
        decreases g.nodes@.len() - i,
    {
        if g.nodes[i].0 == 1 {
            return;
        }
        i += 1;
    }
    g.nodes.push((1, BpfFsNode::Dir { parent: 1, children: Vec::new(), mode: 0o1777, uid: 0, gid: 0 }));
}

pub fn bpffs_rel_path(ino: Ino) -> Option<String> {
    let mut g_guard = BPFFS.lock_irqsave();
    let g: &mut BpfFsTree = &mut *g_guard;
    ensure_bpffs_root_fn(g);
    if ino == 1 {
        return Some(String::from("/"));
    }
    if bpffs_find_node(g.nodes.as_slice(), ino).is_none() {
        return None;
    }
    let mut rev_parts: Vec<String> = Vec::new();
    let mut cur: Ino = ino;
    let mut step: usize = 0;
    while cur != 1 && step < 32usize
        invariant 0usize <= step <= 32usize,
        decreases 32usize - step,
    {
        let mut found_parent: Option<(Ino, String)> = None;
        let mut ni: usize = 0;
        while ni < g.nodes.len()
            invariant 0usize <= ni <= g.nodes@.len(),
            decreases g.nodes@.len() - ni,
        {
            let node_ino = g.nodes[ni].0;
            if let BpfFsNode::Dir { ref children, .. } = g.nodes[ni].1 {
                let mut ci: usize = 0;
                while ci < children.len()
                    invariant 0usize <= ci <= children@.len(),
                    decreases children@.len() - ci,
                {
                    if children[ci].1 == cur {
                        found_parent = Some((node_ino, children[ci].0.clone()));
                        break;
                    }
                    ci += 1;
                }
            }
            if found_parent.is_some() {
                break;
            }
            ni += 1;
        }
        let Some((p_ino, nm)) = found_parent else { return None; };
        if p_ino == cur {
            return None;
        }
        rev_parts.push(nm);
        cur = p_ino;
        step += 1;
    }
    if cur != 1 || rev_parts.is_empty() {
        return Some(String::from("/"));
    }
    let mut out = String::new();
    let mut ri = rev_parts.len();
    while ri > 0
        invariant 0usize <= ri <= rev_parts@.len(),
        decreases ri,
    {
        ri -= 1;
        out.push('/');
        out.push_str(rev_parts[ri].as_str());
    }
    Some(out)
}

fn recompute_cgroup_bpf_mask(cg: &Vec<(u64, u32, Vec<(u32, u32)>)>) -> Vec<(u64, u32)> {
    let mut mask: u64 = 0;
    let mut active: Vec<(u64, u32)> = Vec::new();
    let mut i: usize = 0;
    while i < cg.len()
        invariant 0 <= i <= cg@.len(),
        decreases cg@.len() - i,
    {
        let at = cg[i].1;
        if at < 64 && !cg[i].2.is_empty() {
            mask |= 1u64 << (at as u64);
            active.push((cg[i].0, at));
        }
        i += 1;
    }
    CGROUP_BPF_MASK.store(mask);
    let _ = CGROUP_BPF_GEN.fetch_add(1);
    active
}

fn is_cgroup_attach_type(at: u32) -> bool {
    at == BPF_CGROUP_INET_INGRESS
        || at == BPF_CGROUP_INET_EGRESS
        || at == BPF_CGROUP_INET_SOCK_CREATE
        || at == BPF_CGROUP_SOCK_OPS
        || at == BPF_CGROUP_DEVICE
        || at == BPF_CGROUP_INET4_BIND
        || at == BPF_CGROUP_INET6_BIND
        || at == BPF_CGROUP_INET4_CONNECT
        || at == BPF_CGROUP_INET6_CONNECT
        || at == BPF_CGROUP_UDP4_SENDMSG
        || at == BPF_CGROUP_UDP6_SENDMSG
        || at == BPF_CGROUP_UDP4_RECVMSG
        || at == BPF_CGROUP_UDP6_RECVMSG
        || at == BPF_CGROUP_GETSOCKOPT
        || at == BPF_CGROUP_SETSOCKOPT
        || at == BPF_CGROUP_INET_SOCK_RELEASE
}

fn bpf_set_attach(
    attach: bool,
    link_type: u32,
    target_id: u64,
    is_map: bool,
    attach_type: u32,
    prog_id: u32,
    flags: u32,
) -> Result<(), i32> {
    if is_map {
        #[verifier::truncate]
        let map_id = target_id as u32;
        let m_opt = {
            let gm = BPF_MAPS.lock_irqsave();
            reg_get_arc(&gm, map_id)
        };
        let Some(m) = m_opt else { return Err(EBADF); };
        if m.map_type == BPF_MAP_TYPE_SOCKMAP || m.map_type == BPF_MAP_TYPE_SOCKHASH {
            let mut sp = m.sock_progs.lock_irqsave();
            let val = if attach { Some(prog_id) } else { None };
            match attach_type {
                BPF_SK_MSG_VERDICT => {
                    sp[0] = val;
                    return Ok(());
                }
                BPF_SK_SKB_STREAM_PARSER => {
                    sp[1] = val;
                    return Ok(());
                }
                BPF_SK_SKB_STREAM_VERDICT => {
                    sp[2] = val;
                    return Ok(());
                }
                _ => return Err(EINVAL),
            }
        } else {
            return Err(EINVAL);
        }
    }
    if !attach {
        let cg_active = {
            let mut cg = CGROUP_ATTACH.lock_irqsave();
            cg_remove_prog(&mut cg, target_id, attach_type, prog_id);
            recompute_cgroup_bpf_mask(&cg)
        };
        crate::cgroup::rebuild_bpf_type_buckets(cg_active.as_slice());
        {
            let mut tg = TRACE_ATTACH.lock_irqsave();
            trace_remove_prog(&mut tg, attach_type, target_id, prog_id);
            TRACE_ATTACH_COUNT.store(trace_count_progs(&tg));
        }
        Ok(())
    } else if link_type == BPF_LINK_TYPE_CGROUP || is_cgroup_attach_type(attach_type) {
        let cg_active = {
            let mut cg = CGROUP_ATTACH.lock_irqsave();
            cg_insert_prog(&mut cg, target_id, attach_type, prog_id, flags);
            recompute_cgroup_bpf_mask(&cg)
        };
        crate::cgroup::rebuild_bpf_type_buckets(cg_active.as_slice());
        Ok(())
    } else {
        let mut tg = TRACE_ATTACH.lock_irqsave();
        trace_insert_prog(&mut tg, attach_type, target_id, prog_id);
        TRACE_ATTACH_COUNT.store(trace_count_progs(&tg));
        Ok(())
    }
}

fn resolve_cgroup_progs(cgroup_id: u64, attach_type: u32) -> Arc<Vec<Arc<BpfProg>>> {
    let cur_gen = CGROUP_BPF_GEN.load_relaxed();
    let cached: Option<Arc<Vec<Arc<BpfProg>>>> = {
        let g = CGROUP_BPF_CACHE.this().lock_irqsave();
        let gv = &*g;
        let mut found: Option<Arc<Vec<Arc<BpfProg>>>> = None;
        let mut ci: usize = 0;
        while ci < gv.len()
            invariant 0 <= ci <= gv@.len(),
            decreases gv@.len() - ci,
        {
            if gv[ci].2 == cur_gen && gv[ci].0 == cgroup_id && gv[ci].1 == attach_type {
                found = Some(Arc::clone(&gv[ci].5));
                break;
            }
            ci += 1;
        }
        found
    };
    match cached {
        Some(p) => p,
        None => {
            let anc = crate::cgroup::v2_ancestor_ids(cgroup_id);
            let mut prog_ids: Vec<u32> = Vec::new();
            {
                let g = CGROUP_ATTACH.lock_irqsave();
                let mut ai: usize = 0;
                while ai < anc.len()
                    invariant 0 <= ai <= anc@.len(),
                    decreases anc@.len() - ai,
                {
                    let pids = cg_get_progs(&g, anc[ai], attach_type);
                    let mut pi: usize = 0;
                    while pi < pids.len()
                        invariant 0 <= pi <= pids@.len(),
                        decreases pids@.len() - pi,
                    {
                        let id = pids[pi];
                        if !vec_contains_u32(&prog_ids, id) {
                            prog_ids.push(id);
                        }
                        pi += 1;
                    }
                    ai += 1;
                }
            }
            let mut resolved: Vec<Arc<BpfProg>> = Vec::with_capacity(prog_ids.len());
            if !prog_ids.is_empty() {
                let gp = BPF_PROGS.lock_irqsave();
                let mut pi: usize = 0;
                while pi < prog_ids.len()
                    invariant 0 <= pi <= prog_ids@.len(),
                    decreases prog_ids@.len() - pi,
                {
                    if let Some(p) = reg_get_arc(&gp, prog_ids[pi]) {
                        resolved.push(p);
                    }
                    pi += 1;
                }
            }
            let mut all_fa = true;
            let mut all_fast_acct = true;
            let mut ai_fa: usize = 0;
            while ai_fa < resolved.len()
                invariant 0 <= ai_fa <= resolved@.len(),
                decreases resolved@.len() - ai_fa,
            {
                if !resolved[ai_fa].fast_array_only {
                    all_fa = false;
                }
                if resolved[ai_fa].fast_cg_acct.is_none() {
                    all_fast_acct = false;
                }
                ai_fa += 1;
            }
            let arc_progs = Arc::new(resolved);
            {
                let mut g = CGROUP_BPF_CACHE.this().lock_irqsave();
                let gv = &mut *g;
                let mut wi: usize = 0;
                let mut replaced = false;
                while wi < gv.len()
                    invariant 0 <= wi <= gv@.len(),
                    decreases gv@.len() - wi,
                {
                    if gv[wi].2 != cur_gen || (gv[wi].0 == cgroup_id && gv[wi].1 == attach_type) {
                        gv[wi] = (cgroup_id, attach_type, cur_gen, all_fa, all_fast_acct, Arc::clone(&arc_progs));
                        replaced = true;
                        break;
                    }
                    wi += 1;
                }
                if !replaced {
                    if gv.len() >= 16 {
                        let _ = gv.remove(0);
                    }
                    gv.push((cgroup_id, attach_type, cur_gen, all_fa, all_fast_acct, Arc::clone(&arc_progs)));
                }
            }
            arc_progs
        }
    }
}

pub fn run_cgroup_bpf_hook(cgroup_id: u64, attach_type: u32, ctx: &mut [u8]) -> Result<u32, i32> {
    run_cgroup_bpf_sock_hook(cgroup_id, attach_type, ctx, 0, 0)
}

pub fn run_cgroup_device(raw_cg: u64, dev_type: u32, perm_mask: u32, major: u32, minor: u32) -> Result<(), i32> {
    if (CGROUP_BPF_MASK.load_relaxed() & (1u64 << (BPF_CGROUP_DEVICE as u64))) == 0 {
        return Ok(());
    }
    let cg_id = crate::cgroup::enc_dir_pub(raw_cg);
    let mut ctx = [0u8; 12];
    p32(&mut ctx, 0, ((perm_mask & 0xffffu32) << 16u32) | (dev_type & 0xffffu32));
    p32(&mut ctx, 4, major);
    p32(&mut ctx, 8, minor);
    match run_cgroup_bpf_hook(cg_id, BPF_CGROUP_DEVICE, &mut ctx) {
        Ok(v) if (v & 1) == 0 => Err(EPERM),
        Ok(_) => Ok(()),
        Err(e) => Err(e),
    }
}

pub fn run_cgroup_bpf_sock_hook(
    cgroup_id: u64,
    attach_type: u32,
    ctx: &mut [u8],
    sk_cookie: u64,
    sk_uid: u32,
) -> Result<u32, i32> {
    if attach_type < 64 && (CGROUP_BPF_MASK.load_relaxed() & (1u64 << (attach_type as u64))) == 0 {
        return Ok(1);
    }
    let progs = resolve_cgroup_progs(cgroup_id, attach_type);
    if progs.is_empty() {
        return Ok(1);
    }
    let mut final_allow: u32 = 1;
    let mut i: usize = 0;
    while i < progs.len()
        invariant
            0 <= i <= progs@.len(),
        decreases progs@.len() - i,
    {
        let mut empty_pkt: [u8; 0] = [];
        let (r, _, _, _) = eval_prog_with_sock(&progs[i], ctx, &mut empty_pkt, 0, sk_cookie, sk_uid, 0);
        let raw_v = r?;
        #[verifier::truncate]
        let v = raw_v as u32;
        if (v & 1) == 0 {
            final_allow = 0;
            break;
        }
        i += 1;
    }
    Ok(final_allow)
}

pub fn run_cgroup_getsockopt(
    cgroup_id: u64,
    family: u32,
    sock_type: u32,
    proto: u32,
    sk_cookie: u64,
    sk_uid: u32,
    level: u32,
    optname: u32,
    user_optlen: usize,
    kernel_res: Result<Vec<u8>, i32>,
) -> Result<Vec<u8>, i32> {
    if (CGROUP_BPF_MASK.load_relaxed() & (1u64 << (BPF_CGROUP_GETSOCKOPT as u64))) == 0 {
        return kernel_res;
    }
    let progs = resolve_cgroup_progs(cgroup_id, BPF_CGROUP_GETSOCKOPT);
    if progs.is_empty() {
        return kernel_res;
    }
    let k_len = match &kernel_res {
        Ok(v) => v.len(),
        Err(_) => 0usize,
    };
    let max_optlen = min_usize(max_usize(user_optlen, k_len), 4096);
    let mut opt_buf = vec_zeroed(max_optlen);
    if let Ok(ref kv) = kernel_res {
        let cp = min_usize(kv.len(), max_optlen);
        if cp > 0 {
            slice_copy(&mut opt_buf, 0, kv.as_slice(), 0, cp);
        }
    }
    let mut ctx = [0u8; 128];
    p32(&mut ctx, 52, family);
    p32(&mut ctx, 56, sock_type);
    p32(&mut ctx, 60, proto);
    let (_, ctx_base) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut ctx, &[]);
    let (opt_base, opt_end) = if !opt_buf.is_empty() {
        let (_, b) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut opt_buf, &[]);
        (b, sat_add_u64(b, max_optlen as u64))
    } else {
        (ctx_base, ctx_base)
    };
    p64(&mut ctx, 0, sat_add_u64(ctx_base, 48));
    p64(&mut ctx, 8, opt_base);
    p64(&mut ctx, 16, opt_end);
    p32(&mut ctx, 24, level);
    p32(&mut ctx, 28, optname);
    #[verifier::truncate]
    let init_optlen = if kernel_res.is_ok() {
        min_usize(k_len, max_optlen) as u32
    } else {
        min_usize(user_optlen, max_optlen) as u32
    };
    p32(&mut ctx, 32, init_optlen);
    let mut cur_retval: i32 = match &kernel_res {
        Ok(_) => 0i32,
        Err(e) => {
            if *e > i32::MIN { -(*e) } else { -EINVAL }
        }
    };
    #[verifier::truncate]
    let cur_rv_u32 = cur_retval as u32;
    p32(&mut ctx, 36, cur_rv_u32);

    let mut i: usize = 0;
    while i < progs.len()
        invariant
            0 <= i <= progs@.len(),
        decreases progs@.len() - i,
    {
        let (r, _, rt_rv, rv_set) = eval_prog_with_sock(&progs[i], &mut ctx, &mut opt_buf, 0, sk_cookie, sk_uid, cur_retval);
        let raw_v = r?;
        if rv_set {
            cur_retval = rt_rv;
            #[verifier::truncate]
            let rvu = cur_retval as u32;
            p32(&mut ctx, 36, rvu);
        } else {
            #[verifier::truncate]
            let rvi = g32(&ctx, 36) as i32;
            cur_retval = rvi;
        }
        #[verifier::truncate]
        let v = raw_v as u32;
        if (v & 1) == 0 {
            let err = if cur_retval < 0 && cur_retval > i32::MIN { -cur_retval } else { EPERM };
            return Err(err);
        }
        i += 1;
    }
    #[verifier::truncate]
    let final_optlen = g32(&ctx, 32) as i32;
    #[verifier::truncate]
    let final_retval = g32(&ctx, 36) as i32;
    if final_retval < 0 {
        let err = if final_retval > i32::MIN { -final_retval } else { EPERM };
        return Err(err);
    }
    if final_optlen == 0 {
        return match kernel_res {
            Ok(v) => Ok(v),
            Err(_) => Ok(Vec::new()),
        };
    }
    if final_optlen < 0 || (final_optlen as usize) > max_optlen {
        return Err(EFAULT);
    }
    opt_buf.truncate(final_optlen as usize);
    Ok(opt_buf)
}

pub fn run_cgroup_setsockopt(
    cgroup_id: u64,
    family: u32,
    sock_type: u32,
    proto: u32,
    sk_cookie: u64,
    sk_uid: u32,
    level: u32,
    optname: u32,
    val: Vec<u8>,
) -> Result<Option<(u32, u32, Vec<u8>)>, i32> {
    if (CGROUP_BPF_MASK.load_relaxed() & (1u64 << (BPF_CGROUP_SETSOCKOPT as u64))) == 0 {
        return Ok(Some((level, optname, val)));
    }
    let progs = resolve_cgroup_progs(cgroup_id, BPF_CGROUP_SETSOCKOPT);
    if progs.is_empty() {
        return Ok(Some((level, optname, val)));
    }
    let mut opt_buf = val.clone();
    let max_optlen = opt_buf.len();
    let mut ctx = [0u8; 128];
    p32(&mut ctx, 52, family);
    p32(&mut ctx, 56, sock_type);
    p32(&mut ctx, 60, proto);
    let (_, ctx_base) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut ctx, &[]);
    let (opt_base, opt_end) = if !opt_buf.is_empty() {
        let (_, b) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut opt_buf, &[]);
        (b, sat_add_u64(b, max_optlen as u64))
    } else {
        (ctx_base, ctx_base)
    };
    p64(&mut ctx, 0, sat_add_u64(ctx_base, 48));
    p64(&mut ctx, 8, opt_base);
    p64(&mut ctx, 16, opt_end);
    p32(&mut ctx, 24, level);
    p32(&mut ctx, 28, optname);
    #[verifier::truncate]
    let init_len32 = max_optlen as u32;
    p32(&mut ctx, 32, init_len32);
    p32(&mut ctx, 36, 0);

    let mut cur_retval: i32 = 0;
    let mut i: usize = 0;
    while i < progs.len()
        invariant
            0 <= i <= progs@.len(),
        decreases progs@.len() - i,
    {
        let (r, _, rt_rv, rv_set) = eval_prog_with_sock(&progs[i], &mut ctx, &mut opt_buf, 0, sk_cookie, sk_uid, cur_retval);
        let raw_v = r?;
        if rv_set {
            cur_retval = rt_rv;
            #[verifier::truncate]
            let rvu = cur_retval as u32;
            p32(&mut ctx, 36, rvu);
        }
        #[verifier::truncate]
        let v = raw_v as u32;
        if (v & 1) == 0 {
            let err = if cur_retval < 0 && cur_retval > i32::MIN { -cur_retval } else { EPERM };
            return Err(err);
        }
        i += 1;
    }
    #[verifier::truncate]
    let final_optlen = g32(&ctx, 32) as i32;
    let final_level = g32(&ctx, 24);
    let final_name = g32(&ctx, 28);
    if final_optlen == -1 {
        return Ok(None);
    }
    if final_optlen == 0 {
        return Ok(Some((final_level, final_name, val)));
    }
    if final_optlen < -1 || (final_optlen as usize) > max_optlen {
        return Err(EFAULT);
    }
    opt_buf.truncate(final_optlen as usize);
    Ok(Some((final_level, final_name, opt_buf)))
}

pub fn on_sock_release(cookie: u64) {
    if cookie == 0 || !SK_STORAGE_ACTIVE.load_relaxed() {
        return;
    }
    let sk_maps: Vec<Arc<BpfMap>> = {
        let gm = BPF_MAPS.lock_irqsave();
        let gv = &*gm;
        let mut out = Vec::new();
        let mut i: usize = 0;
        while i < gv.len()
            invariant 0 <= i <= gv@.len(),
            decreases gv@.len() - i,
        {
            if gv[i].1.map_type == BPF_MAP_TYPE_SK_STORAGE {
                out.push(Arc::clone(&gv[i].1));
            }
            i += 1;
        }
        out
    };
    let mut mi: usize = 0;
    while mi < sk_maps.len()
        invariant 0 <= mi <= sk_maps@.len(),
        decreases sk_maps@.len() - mi,
    {
        let m = &sk_maps[mi];
        let key = if m.key_size == 8 {
            vec_from_slice(&u64_to_le(cookie))
        } else {
            #[verifier::truncate]
            let c32 = cookie as u32;
            vec_from_slice(&u32_to_le(c32))
        };
        let _ = m.op(2, &key, &[], 0, None);
        mi += 1;
    }
}

pub fn run_cgroup_skb_fast(cgroup_id: u64, attach_type: u32, payload_len: u32, family: u32) -> Result<u32, i32> {
    if attach_type < 64 && (CGROUP_BPF_MASK.load_relaxed() & (1u64 << (attach_type as u64))) == 0 {
        return Ok(1);
    }
    let stats_on = BPF_STATS_REFCNT.load_relaxed() > 0;
    let cur_gen = CGROUP_BPF_GEN.load_relaxed();
    let cpu = crate::percpu::this_cpu();
    let ncpus = max_usize(crate::smp::possible(), 1);
    let mut acct_done: Option<u32> = None;
    let mut cached_fa: Option<(bool, Arc<Vec<Arc<BpfProg>>>)> = None;
    {
        let g = CGROUP_BPF_CACHE.this().lock_irqsave();
        let gv = &*g;
        let mut ci: usize = 0;
        while ci < gv.len()
            invariant 0 <= ci <= gv@.len(),
            decreases gv@.len() - ci,
        {
            if gv[ci].2 == cur_gen && gv[ci].0 == cgroup_id && gv[ci].1 == attach_type {
                if gv[ci].4 && !stats_on {
                    let progs = &*gv[ci].5;
                    if progs.is_empty() {
                        acct_done = Some(1);
                    } else {
                        let mut empty_ok = true;
                        let mut pei: usize = 0;
                        while pei < progs.len() && empty_ok
                            invariant 0 <= pei <= progs@.len(),
                            decreases progs@.len() - pei,
                        {
                            if let Some(ref acct) = progs[pei].fast_cg_acct {
                                let mut ri: usize = 0;
                                while ri < acct.require_empty_maps.len()
                                    invariant
                                        pei < progs@.len(),
                                        0 <= ri <= acct.require_empty_maps@.len(),
                                    decreases acct.require_empty_maps@.len() - ri,
                                {
                                    let mi = acct.require_empty_maps[ri];
                                    if mi >= progs[pei].maps.len()
                                        || progs[pei].maps[mi].1.entry_count.load_relaxed() != 0
                                    {
                                        empty_ok = false;
                                        break;
                                    }
                                    ri += 1;
                                }
                            } else {
                                empty_ok = false;
                            }
                            pei += 1;
                        }
                        if empty_ok {
                            let mut final_allow: u32 = 1;
                            let mut pi: usize = 0;
                            while pi < progs.len()
                                invariant 0 <= pi <= progs@.len(),
                                decreases progs@.len() - pi,
                            {
                                if let Some(ref acct) = progs[pi].fast_cg_acct {
                                    let mut oi: usize = 0;
                                    while oi < acct.ops.len()
                                        invariant
                                            pi < progs@.len(),
                                            0 <= oi <= acct.ops@.len(),
                                        decreases acct.ops@.len() - oi,
                                    {
                                        let op = acct.ops[oi];
                                        if op.map_idx < progs[pi].maps.len() {
                                            let m = &progs[pi].maps[op.map_idx].1;
                                            if let Some(ref cells) = m.fast_array_u64 {
                                                let words = (m.value_size as usize) >> 3usize;
                                                let base_cell = if m.map_type == BPF_MAP_TYPE_PERCPU_ARRAY {
                                                    op.key.saturating_mul(ncpus).saturating_add(cpu).saturating_mul(words)
                                                } else {
                                                    op.key.saturating_mul(words)
                                                };
                                                let cell_idx = base_cell.saturating_add(op.word_off);
                                                if cell_idx < cells.len() {
                                                    let delta = if op.add_skb_len {
                                                        payload_len as u64
                                                    } else {
                                                        op.const_imm
                                                    };
                                                    let _ = cells[cell_idx].fetch_add_relaxed(delta);
                                                }
                                            }
                                        }
                                        oi += 1;
                                    }
                                    if (acct.ret_val & 1) == 0 {
                                        final_allow = 0;
                                        break;
                                    }
                                }
                                pi += 1;
                            }
                            acct_done = Some(final_allow);
                        }
                    }
                }
                if acct_done.is_none() && gv[ci].3 {
                    cached_fa = Some((true, Arc::clone(&gv[ci].5)));
                }
                break;
            }
            ci += 1;
        }
    }
    if let Some(v) = acct_done {
        return Ok(v);
    }
    let mut ctx24 = [0u8; 24];
    let le_len = vfs::vops::u32_to_le(payload_len);
    vfs::vops::slice_copy(&mut ctx24[0..4], &le_len);
    let le_fam = vfs::vops::u32_to_le(family);
    vfs::vops::slice_copy(&mut ctx24[16..20], &le_fam);

    let mut fast_done: Option<Result<u32, i32>> = None;
    if let Some((_, arc_progs)) = cached_fa {
        let progs = &*arc_progs;
        if progs.is_empty() {
            fast_done = Some(Ok(1));
        } else {
            let mut final_allow: u32 = 1;
            let mut pi: usize = 0;
            let mut all_ran = true;
            while pi < progs.len()
                invariant 0 <= pi <= progs@.len(),
                decreases progs@.len() - pi,
            {
                let t0 = if stats_on { Some(crate::time::now_ns()) } else { None };
                let Some(r) = eval_fast_array_interp(&progs[pi], &ctx24) else {
                    all_ran = false;
                    break;
                };
                if let Some(start) = t0 {
                    let dt = sat_sub_u64(crate::time::now_ns(), start);
                    let _ = progs[pi].run_cnt.fetch_add(1);
                    let _ = progs[pi].run_time_ns.fetch_add(dt);
                }
                match r {
                    Ok(raw_v) => {
                        #[verifier::truncate]
                        let v = raw_v as u32;
                        if (v & 1) == 0 {
                            final_allow = 0;
                            break;
                        }
                    }
                    Err(e) => {
                        fast_done = Some(Err(e));
                        all_ran = true;
                        break;
                    }
                }
                pi += 1;
            }
            if all_ran && fast_done.is_none() {
                fast_done = Some(Ok(final_allow));
            }
        }
    }
    if let Some(res) = fast_done {
        return res;
    }
    let mut ctx256 = [0u8; 256];
    vfs::vops::slice_copy(&mut ctx256[0..24], &ctx24);
    run_cgroup_bpf_hook(cgroup_id, attach_type, &mut ctx256)
}

fn trace_kind_matches_prog(prog_type: u32, attach_kind: u32) -> bool {
    match attach_kind {
        BPF_PERF_EVENT => {
            prog_type == BPF_PROG_TYPE_PERF_EVENT
                || prog_type == BPF_PROG_TYPE_KPROBE
                || prog_type == BPF_PROG_TYPE_TRACEPOINT
                || prog_type == BPF_PROG_TYPE_RAW_TRACEPOINT
        }
        BPF_PROG_TYPE_KPROBE => prog_type == BPF_PROG_TYPE_KPROBE,
        BPF_PROG_TYPE_TRACEPOINT => prog_type == BPF_PROG_TYPE_TRACEPOINT,
        BPF_PROG_TYPE_RAW_TRACEPOINT => prog_type == BPF_PROG_TYPE_RAW_TRACEPOINT,
        _ => false,
    }
}

fn prog_type_matches_attach(prog_type: u32, is_map: bool, attach_type: u32) -> bool {
    if is_map {
        match attach_type {
            BPF_SK_MSG_VERDICT => prog_type == BPF_PROG_TYPE_SK_MSG,
            BPF_SK_SKB_STREAM_PARSER | BPF_SK_SKB_STREAM_VERDICT => prog_type == BPF_PROG_TYPE_SK_SKB,
            _ => false,
        }
    } else {
        match attach_type {
            BPF_CGROUP_INET_INGRESS | BPF_CGROUP_INET_EGRESS => prog_type == BPF_PROG_TYPE_CGROUP_SKB,
            BPF_CGROUP_INET_SOCK_CREATE | BPF_CGROUP_INET_SOCK_RELEASE => prog_type == BPF_PROG_TYPE_CGROUP_SOCK,
            BPF_CGROUP_SOCK_OPS => prog_type == BPF_PROG_TYPE_SOCK_OPS,
            BPF_CGROUP_DEVICE => prog_type == BPF_PROG_TYPE_CGROUP_DEVICE,
            BPF_CGROUP_INET4_BIND
            | BPF_CGROUP_INET6_BIND
            | BPF_CGROUP_INET4_CONNECT
            | BPF_CGROUP_INET6_CONNECT
            | BPF_CGROUP_UDP4_SENDMSG
            | BPF_CGROUP_UDP6_SENDMSG
            | BPF_CGROUP_UDP4_RECVMSG
            | BPF_CGROUP_UDP6_RECVMSG => prog_type == BPF_PROG_TYPE_CGROUP_SOCK_ADDR,
            BPF_CGROUP_GETSOCKOPT | BPF_CGROUP_SETSOCKOPT => prog_type == BPF_PROG_TYPE_CGROUP_SOCKOPT,
            BPF_PERF_EVENT => {
                prog_type == BPF_PROG_TYPE_PERF_EVENT
                    || prog_type == BPF_PROG_TYPE_KPROBE
                    || prog_type == BPF_PROG_TYPE_TRACEPOINT
                    || prog_type == BPF_PROG_TYPE_RAW_TRACEPOINT
            }
            _ => false,
        }
    }
}

pub fn attach_trace_prog(attach_kind: u32, target_id: u64, prog_id: u32) -> Result<(), i32> {
    let p_opt = {
        let gp = BPF_PROGS.lock_irqsave();
        reg_get_arc(&gp, prog_id)
    };
    let Some(p) = p_opt else { return Err(ENOENT); };
    if p.prog_type == BPF_PROG_TYPE_KPROBE || attach_kind == BPF_PROG_TYPE_KPROBE {
        return Err(EOPNOTSUPP);
    }
    if !trace_kind_matches_prog(p.prog_type, attach_kind) {
        return Err(EINVAL);
    }
    bpf_set_attach(true, BPF_LINK_TYPE_TRACING, target_id, false, attach_kind, prog_id, 0)
}

pub fn run_trace_bpf_hooks(attach_kind: u32, target_id: u64, ctx: &mut [u8]) {
    if TRACE_ATTACH_COUNT.load_relaxed() == 0 {
        return;
    }
    let prog_ids = {
        let g = TRACE_ATTACH.lock_irqsave();
        trace_get_progs(&g, attach_kind, target_id)
    };
    let mut i: usize = 0;
    while i < prog_ids.len()
        invariant
            0 <= i <= prog_ids@.len(),
        decreases prog_ids@.len() - i,
    {
        let p_opt = {
            let gp = BPF_PROGS.lock_irqsave();
            reg_get_arc(&gp, prog_ids[i])
        };
        if let Some(p) = p_opt {
            let mut empty_pkt: [u8; 0] = [];
            let _ = eval_prog_with_pkt(&p, ctx, &mut empty_pkt, 0);
        }
        i += 1;
    }
}

fn all_sock_maps() -> Vec<Arc<BpfMap>> {
    let gm_lock = BPF_MAPS.lock_irqsave();
    let gm = &*gm_lock;
    let mut maps = Vec::new();
    let mut i: usize = 0;
    while i < gm.len()
        invariant
            0 <= i <= gm@.len(),
        decreases gm@.len() - i,
    {
        let mt = gm[i].1.map_type;
        if mt == BPF_MAP_TYPE_SOCKMAP || mt == BPF_MAP_TYPE_SOCKHASH {
            maps.push(Arc::clone(&gm[i].1));
        }
        i += 1;
    }
    maps
}

fn sockmap_contains_cookie(m: &BpfMap, sock_cookie: u64) -> bool {
    let g = m.storage.lock_irqsave();
    let st: &MapStorage = &*g;
    match st {
        MapStorage::SockMap(a) => {
            let mut i: usize = 0;
            while i < a.len()
                invariant
                    0 <= i <= a@.len(),
                decreases a@.len() - i,
            {
                if let Some(s) = a[i] {
                    if s.cookie == sock_cookie {
                        return true;
                    }
                }
                i += 1;
            }
            false
        }
        MapStorage::SockHash(h) => {
            let mut i: usize = 0;
            while i < h.len()
                invariant
                    0 <= i <= h@.len(),
                decreases h@.len() - i,
            {
                if h[i].1.cookie == sock_cookie {
                    return true;
                }
                i += 1;
            }
            false
        }
        _ => false,
    }
}

fn find_sockmap_for_cookie(sock_cookie: u64, slot_idx: usize) -> Option<Arc<BpfMap>>
    requires
        slot_idx < 3,
{
    let maps = all_sock_maps();
    let mut i: usize = 0;
    while i < maps.len()
        invariant
            0 <= i <= maps@.len(),
        decreases maps@.len() - i,
    {
        let m = &maps[i];
        let has_prog = {
            let sp = m.sock_progs.lock_irqsave();
            let sp_arr: &[Option<u32>; 3] = &*sp;
            match slot_idx {
                0 => sp_arr[0].is_some(),
                1 => sp_arr[1].is_some(),
                2 => sp_arr[2].is_some(),
                _ => false,
            }
        };
        if has_prog && sockmap_contains_cookie(m, sock_cookie) {
            return Some(Arc::clone(m));
        }
        i += 1;
    }
    None
}

pub fn bpf_sockmap_on_close(sock_cookie: u64) {
    let maps = all_sock_maps();
    let mut mi: usize = 0;
    while mi < maps.len()
        invariant
            0 <= mi <= maps@.len(),
        decreases maps@.len() - mi,
    {
        let mut g = maps[mi].storage.lock_irqsave();
        let st: &mut MapStorage = &mut *g;
        match st {
            MapStorage::SockMap(a) => {
                let mut i: usize = 0;
                while i < a.len()
                    invariant
                        0 <= i <= a@.len(),
                    decreases a@.len() - i,
                {
                    if let Some(s) = a[i] {
                        if s.cookie == sock_cookie {
                            a[i] = None;
                        }
                    }
                    i += 1;
                }
            }
            MapStorage::SockHash(h) => {
                let mut i: usize = 0;
                while i < h.len()
                    invariant
                        0 <= i <= h@.len(),
                    decreases h@.len() - i,
                {
                    if h[i].1.cookie == sock_cookie {
                        h.remove(i);
                    } else {
                        i += 1;
                    }
                }
            }
            _ => {}
        }
        mi += 1;
    }
}

pub fn bpf_sockmap_eval_msg(sock_cookie: u64, payload: &[u8]) -> SockMapDecision {
    let Some(m) = find_sockmap_for_cookie(sock_cookie, 0) else { return SOCKMAP_PASS; };
    let pid_opt = {
        let sp = m.sock_progs.lock_irqsave();
        sp[0]
    };
    let Some(pid) = pid_opt else { return SOCKMAP_PASS; };
    let prog_opt = {
        let gp = BPF_PROGS.lock_irqsave();
        reg_get_arc(&gp, pid)
    };
    let Some(prog) = prog_opt else { return SOCKMAP_PASS; };
    let mut pkt = vec_from_slice(payload);
    let mut msg_md = vec_zeroed(72);
    let (_, pbase) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut pkt, &[]);
    p64(&mut msg_md, 0, pbase);
    p64(&mut msg_md, 8, sat_add_u64(pbase, pkt.len() as u64));
    #[verifier::truncate]
    let plen32 = pkt.len() as u32;
    p32(&mut msg_md, 52, plen32);
    let (_, d) = eval_prog_with_pkt(&prog, &mut msg_md, &mut pkt, 0);
    vfs::vops::drop_val(pkt);
    d
}

pub fn bpf_sockmap_eval_skb(sock_cookie: u64, payload: &[u8]) -> SockMapDecision {
    let Some(m) = find_sockmap_for_cookie(sock_cookie, 2) else { return SOCKMAP_PASS; };
    let (parser_opt, verdict_opt) = {
        let sp = m.sock_progs.lock_irqsave();
        (sp[1], sp[2])
    };
    let mut pkt = vec_from_slice(payload);
    let mut skb = vec_zeroed(256);
    let (_, pbase) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut pkt, &[]);
    #[verifier::truncate]
    let plen32 = pkt.len() as u32;
    p32(&mut skb, 0, plen32);
    p64(&mut skb, 200, pbase);
    p64(&mut skb, 208, sat_add_u64(pbase, pkt.len() as u64));
    let mut d = SOCKMAP_PASS;
    if let Some(ppid) = parser_opt {
        let p_opt = {
            let gp = BPF_PROGS.lock_irqsave();
            reg_get_arc(&gp, ppid)
        };
        if let Some(p) = p_opt {
            let (_, nd) = eval_prog_with_pkt(&p, &mut skb, &mut pkt, 0);
            d = nd;
        }
    }
    if let Some(vpid) = verdict_opt {
        let p_opt = {
            let gp = BPF_PROGS.lock_irqsave();
            reg_get_arc(&gp, vpid)
        };
        if let Some(p) = p_opt {
            let (_, nd) = eval_prog_with_pkt(&p, &mut skb, &mut pkt, 0);
            d = nd;
        }
    }
    vfs::vops::drop_val(pkt);
    d
}

// ---- Syscall entry point (sys_bpf) -----------------------------------------------------

fn btf_id_from_fd(btf_fd: i32) -> u32 {
    if btf_fd <= 0 {
        return 0;
    }
    let Ok(f) = file(btf_fd) else { return 0; };
    match &f.kind {
        process::Kind::Anon(a) => match a.as_bpf_aux() {
            Some(BpfAnon::Btf(b)) => b.id,
            _ => 0,
        },
        _ => 0,
    }
}

fn resolve_bpf_target(tfd: i32, atype: u32) -> Result<(u64, bool), i32> {
    if atype == BPF_PERF_EVENT {
        let f = file(tfd)?;
        let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
        let Some(pe) = a.as_perf_event() else { return Err(EBADF); };
        return Ok((pe.id, false));
    }
    if tfd <= 0 {
        if atype == BPF_SK_MSG_VERDICT {
            return Err(EBADF);
        }
        let pid = match crate::process::current_process() {
            Some(p) => p.pid,
            None => 1,
        };
        return Ok((crate::cgroup::cgroup_id_of_pid(pid), false));
    }
    let f = file(tfd)?;
    if let process::Kind::Anon(a) = &f.kind {
        if let Some(m) = a.as_bpf_map() {
            if atype == BPF_SK_MSG_VERDICT
                || atype == BPF_SK_SKB_STREAM_PARSER
                || atype == BPF_SK_SKB_STREAM_VERDICT
            {
                return Ok((m.id as u64, true));
            }
        }
    }
    if atype == BPF_SK_MSG_VERDICT {
        return Err(EBADF);
    }
    if let process::Kind::Inode { loc, .. } = &f.kind {
        Ok((loc.ino, false))
    } else {
        Ok((tfd as u64, false))
    }
}

fn write_bpf_log_buf(log_buf: u64, log_size: usize, log_bytes: &mut Vec<u8>) -> Result<(), i32> {
    if log_buf == 0 || log_size == 0 {
        return Ok(());
    }
    log_bytes.push(0);
    let n = min_usize(log_bytes.len(), log_size);
    if n > 0 {
        log_bytes[n - 1] = 0;
        if copy_to_user(log_buf, &log_bytes.as_slice()[..n]).is_err() {
            return Err(EFAULT);
        }
    }
    Ok(())
}

fn split_bpffs_rel_path(path: &str) -> Vec<String> {
    let pb = path.as_bytes();
    let start: usize = if bytes_starts_with(pb, b"/sys/fs/bpf") && pb.len() >= 11 { 11 } else { 0 };
    let mut parts: Vec<String> = Vec::new();
    let mut i = start;
    while i < pb.len()
        invariant
            start <= i <= pb@.len(),
        decreases pb@.len() - i,
    {
        let _iter_start = i;
        while i < pb.len() && pb[i] == b'/'
            invariant
                _iter_start <= i <= pb@.len(),
            decreases pb@.len() - i,
        {
            i += 1;
        }
        let seg_start = i;
        while i < pb.len() && pb[i] != b'/'
            invariant
                _iter_start <= seg_start <= i <= pb@.len(),
                (i > _iter_start) || (seg_start == _iter_start && _iter_start < pb@.len() && pb@[_iter_start as int] != b'/'),
            decreases pb@.len() - i,
        {
            i += 1;
        }
        if i > seg_start {
            let seg = &pb[seg_start..i];
            if !(seg.len() == 1 && seg[0] == b'.') {
                parts.push(bpf_bytes_lossy_string(seg));
            }
        }
    }
    parts
}

fn bpffs_find_node(nodes: &[(Ino, BpfFsNode)], ino: Ino) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < nodes@.len(),
{
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            0 <= i <= nodes@.len(),
        decreases nodes@.len() - i,
    {
        if nodes[i].0 == ino {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn bpffs_find_child(children: &[(String, Ino)], name: &str) -> Option<Ino> {
    let mut i: usize = 0;
    while i < children.len()
        invariant
            0 <= i <= children@.len(),
        decreases children@.len() - i,
    {
        if str_eq(children[i].0.as_str(), name) {
            return Some(children[i].1);
        }
        i += 1;
    }
    None
}

fn bpffs_remove_child(children: &mut Vec<(String, Ino)>, name: &str) {
    let mut i: usize = 0;
    while i < children.len()
        invariant
            0 <= i <= children@.len(),
        decreases children@.len() - i,
    {
        if str_eq(children[i].0.as_str(), name) {
            children.remove(i);
            return;
        }
        i += 1;
    }
}

fn bpffs_remove_node(nodes: &mut Vec<(Ino, BpfFsNode)>, ino: Ino) {
    let mut i: usize = 0;
    while i < nodes.len()
        invariant
            0 <= i <= nodes@.len(),
        decreases nodes@.len() - i,
    {
        if nodes[i].0 == ino {
            nodes.remove(i);
            return;
        }
        i += 1;
    }
}

pub fn sys_bpf(cmd: u32, uattr: u64, size: u32) -> Result<i64, i32> {
    if UNPRIVILEGED_BPF_DISABLED.load() != 0
        && !crate::perm::has(crate::perm::CAP_BPF)
        && !crate::perm::has(crate::perm::CAP_SYS_ADMIN)
    {
        return Err(EPERM);
    }
    if size < 4 || size > 4096 {
        return Err(EINVAL);
    }
    let mut attr = [0u8; 168];
    let copy_len = min_usize(size as usize, attr.len());
    if copy_from_user(&mut attr[..copy_len], uattr).is_err() {
        return Err(EFAULT);
    }
    if (size as usize) > attr.len() {
        if uattr > u64::MAX - (attr.len() as u64) {
            return Err(EFAULT);
        }
        let mut tail = vec_zeroed((size as usize) - attr.len());
        if copy_from_user(&mut tail, uattr + (attr.len() as u64)).is_err() {
            return Err(EFAULT);
        }
        if slice_any_nonzero(&tail) {
            return Err(E2BIG);
        }
    }

    match cmd {
        BPF_MAP_CREATE => {
            let map_type = g32(&attr, 0);
            let key_size = g32(&attr, 4);
            let value_size = g32(&attr, 8);
            let max_entries = g32(&attr, 12);
            let mut map_flags = g32(&attr, 16);
            if map_type == BPF_MAP_TYPE_DEVMAP || map_type == BPF_MAP_TYPE_DEVMAP_HASH {
                map_flags |= 0x80u32; // BPF_F_RDONLY_PROG
            }
            #[verifier::truncate]
            let btf_fd = g32(&attr, 48) as i32;
            let btf_id = btf_id_from_fd(btf_fd);
            let mut name = [0u8; 16];
            slice_copy(&mut name, 0, &attr, 28, 16);

            if map_type != BPF_MAP_TYPE_RINGBUF {
                validate_map_create(map_type, key_size, value_size, max_entries)?;
            }
            let p_cpus = crate::smp::possible();
            let ncpus = max_usize(p_cpus, 1);
            let mut rb_hub: Option<PollHub> = None;
            let storage = match map_type {
                BPF_MAP_TYPE_HASH | BPF_MAP_TYPE_LRU_HASH | BPF_MAP_TYPE_PERCPU_HASH | BPF_MAP_TYPE_LRU_PERCPU_HASH
                | BPF_MAP_TYPE_DEVMAP_HASH | BPF_MAP_TYPE_SK_STORAGE => {
                    if key_size == 0 || key_size > MAX_BPF_KEY_SIZE || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
                        return Err(EINVAL);
                    }
                    match map_type {
                        BPF_MAP_TYPE_HASH | BPF_MAP_TYPE_DEVMAP_HASH | BPF_MAP_TYPE_SK_STORAGE => MapStorage::Hash(Vec::new()),
                        BPF_MAP_TYPE_LRU_HASH => MapStorage::LruHash { map: Vec::new(), seq: 0 },
                        BPF_MAP_TYPE_PERCPU_HASH => MapStorage::PerCpuHash(Vec::new()),
                        _ => MapStorage::LruPerCpuHash { map: Vec::new(), seq: 0 },
                    }
                }
                BPF_MAP_TYPE_ARRAY | BPF_MAP_TYPE_PERCPU_ARRAY | BPF_MAP_TYPE_PROG_ARRAY | BPF_MAP_TYPE_PERF_EVENT_ARRAY
                | BPF_MAP_TYPE_DEVMAP => {
                    if key_size != 4 || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
                        return Err(EINVAL);
                    }
                    if (map_type == BPF_MAP_TYPE_PROG_ARRAY || map_type == BPF_MAP_TYPE_PERF_EVENT_ARRAY) && value_size != 4 {
                        return Err(EINVAL);
                    }
                    if map_type == BPF_MAP_TYPE_DEVMAP && value_size != 4 && value_size != 8 {
                        return Err(EINVAL);
                    }
                    if mul_u32_to_u64(max_entries, value_size) > (MAX_BPF_ARRAY_BYTES as u64) {
                        return Err(E2BIG);
                    }
                    let vsz = value_size as usize;
                    let me = max_entries as usize;
                    if map_type == BPF_MAP_TYPE_PERCPU_ARRAY {
                        let mut outer: Vec<Vec<Vec<u8>>> = Vec::with_capacity(me);
                        let mut ei: usize = 0;
                        while ei < me
                            invariant
                                0 <= ei <= me,
                            decreases me - ei,
                        {
                            outer.push(make_zero_percpu(ncpus, vsz));
                            ei += 1;
                        }
                        MapStorage::PerCpuArray(outer)
                    } else {
                        let mut outer: Vec<Vec<u8>> = Vec::with_capacity(me);
                        let mut ei: usize = 0;
                        while ei < me
                            invariant
                                0 <= ei <= me,
                            decreases me - ei,
                        {
                            outer.push(vec_zeroed(vsz));
                            ei += 1;
                        }
                        MapStorage::Array(outer)
                    }
                }
                BPF_MAP_TYPE_LPM_TRIE => {
                    if key_size < 4 || key_size > MAX_BPF_KEY_SIZE || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
                        return Err(EINVAL);
                    }
                    MapStorage::LpmTrie(Vec::new())
                }
                BPF_MAP_TYPE_SOCKMAP => {
                    if key_size != 4 || (value_size != 4 && value_size != 8) {
                        return Err(EINVAL);
                    }
                    let me = max_entries as usize;
                    let mut slots: Vec<Option<SockSlot>> = Vec::with_capacity(me);
                    let mut ei: usize = 0;
                    while ei < me
                        invariant
                            0 <= ei <= me,
                        decreases me - ei,
                    {
                        slots.push(None);
                        ei += 1;
                    }
                    MapStorage::SockMap(slots)
                }
                BPF_MAP_TYPE_SOCKHASH => {
                    if key_size == 0 || key_size > MAX_BPF_KEY_SIZE || (value_size != 4 && value_size != 8) {
                        return Err(EINVAL);
                    }
                    MapStorage::SockHash(Vec::new())
                }
                BPF_MAP_TYPE_RINGBUF => {
                    if key_size != 0 || value_size != 0 || max_entries < 4096 || (max_entries as usize) > (4usize << 20) || !u32_is_power_of_two(max_entries) {
                        return Err(EINVAL);
                    }
                    let npg = (max_entries as usize) / 4096;
                    let mut frames: Vec<Shared<Frame>> = Vec::with_capacity(2 + 2 * npg);
                    let Some(c_pg) = Frame::new_zeroed() else { return Err(ENOMEM); };
                    frames.push(Shared::new(c_pg));
                    let Some(p_pg) = Frame::new_zeroed() else { return Err(ENOMEM); };
                    frames.push(Shared::new(p_pg));
                    let mut data_pgs: Vec<Shared<Frame>> = Vec::with_capacity(npg);
                    let mut di: usize = 0;
                    while di < npg
                        invariant
                            0 <= di <= npg,
                            data_pgs@.len() == di,
                        decreases npg - di,
                    {
                        let Some(df) = Frame::new_zeroed() else { return Err(ENOMEM); };
                        data_pgs.push(Shared::new(df));
                        di += 1;
                    }
                    let mut ci: usize = 0;
                    while ci < npg
                        invariant
                            0 <= ci <= npg,
                            data_pgs@.len() == npg,
                        decreases npg - ci,
                    {
                        frames.push(Shared::clone(&data_pgs[ci]));
                        ci += 1;
                    }
                    ci = 0;
                    while ci < npg
                        invariant
                            0 <= ci <= npg,
                            data_pgs@.len() == npg,
                        decreases npg - ci,
                    {
                        frames.push(Shared::clone(&data_pgs[ci]));
                        ci += 1;
                    }
                    rb_hub = Some(PollHub::new());
                    MapStorage::Ringbuf(RingbufState {
                        max_entries: max_entries as usize,
                        frames: Arc::new(frames),
                        producer_pos: 0,
                    })
                }
                _ => return Err(EINVAL),
            };

            let mut mmap_frames: Option<Arc<Vec<Shared<Frame>>>> = None;
            if map_type == BPF_MAP_TYPE_ARRAY && (map_flags & 0x400u32) != 0 {
                let vsz = value_size as usize;
                let me = max_entries as usize;
                let elem_sz = align8_usize(vsz);
                let Some(tot_bytes) = mul_checked_usize(me, elem_sz) else { return Err(E2BIG); };
                if tot_bytes > (MAX_BPF_ARRAY_BYTES as usize) { return Err(E2BIG); }
                let npg = max_usize((tot_bytes.saturating_add(4095)) / 4096, 1);
                let mut frames: Vec<Shared<Frame>> = Vec::with_capacity(npg);
                let mut fi: usize = 0;
                while fi < npg
                    invariant 0 <= fi <= npg, frames@.len() == fi,
                    decreases npg - fi,
                {
                    let Some(df) = Frame::new_zeroed() else { return Err(ENOMEM); };
                    frames.push(Shared::new(df));
                    fi += 1;
                }
                mmap_frames = Some(Arc::new(frames));
            }
            let fast_array_u64 = if mmap_frames.is_none()
                && (map_type == BPF_MAP_TYPE_ARRAY || map_type == BPF_MAP_TYPE_PERCPU_ARRAY)
                && value_size >= 8
                && value_size <= 64
                && (value_size % 8) == 0
            {
                let words = (value_size / 8) as usize;
                let mult = if map_type == BPF_MAP_TYPE_PERCPU_ARRAY { ncpus } else { 1usize };
                let total_cells = (max_entries as usize).saturating_mul(mult).saturating_mul(words);
                if total_cells > 0 && total_cells <= 4096 {
                    let mut cells: Vec<AtomicU64Cell> = Vec::with_capacity(total_cells);
                    let mut ci: usize = 0;
                    while ci < total_cells
                        invariant
                            0 <= ci <= total_cells,
                            cells@.len() == ci,
                        decreases total_cells - ci,
                    {
                        cells.push(AtomicU64Cell::new(0));
                        ci += 1;
                    }
                    Some(cells)
                } else {
                    None
                }
            } else {
                None
            };

            let id = NEXT_ID.fetch_add(1);
            let map = Arc::new(BpfMap {
                id,
                map_type,
                key_size,
                value_size,
                max_entries,
                map_flags,
                name,
                btf_id: AtomicU32Cell::new(btf_id),
                frozen: AtomicBoolCell::new(false),
                entry_count: AtomicU32Cell::new(0),
                fast_array_u64,
                mmap_frames,
                rb_hub,
                sock_progs: SpinLock::new(&MAP_DATA_CLASS, [None, None, None]),
                storage: SpinLock::new(&MAP_DATA_CLASS, storage),
            });
            if map_type == BPF_MAP_TYPE_SK_STORAGE {
                SK_STORAGE_ACTIVE.store(true);
            }
            {
                let mut gm = BPF_MAPS.lock_irqsave();
                reg_insert_u32(&mut gm, id, Arc::clone(&map));
            }
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Map(map))), process::O_CLOEXEC)
        }
        BPF_MAP_LOOKUP_ELEM | BPF_MAP_UPDATE_ELEM | BPF_MAP_DELETE_ELEM | BPF_MAP_GET_NEXT_KEY => {
            #[verifier::truncate]
            let fd = g32(&attr, 0) as i32;
            let (m_id, m_type, m_ksz, m_vsz, m_max, m_frozen) = {
                let f = file(fd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(m) = a.as_bpf_map() else { return Err(EBADF); };
                (m.id, m.map_type, m.key_size, m.value_size, m.max_entries, m.frozen.load_relaxed())
            };
            if (cmd == BPF_MAP_UPDATE_ELEM || cmd == BPF_MAP_DELETE_ELEM) && m_frozen {
                return Err(EPERM);
            }
            let m_arc_opt = {
                let gm = BPF_MAPS.lock_irqsave();
                reg_get_arc(&gm, m_id)
            };
            let Some(m_arc) = m_arc_opt else { return Err(EBADF); };
            let key_ptr = g64(&attr, 8);
            let val_ptr = g64(&attr, 16);
            let flags = g64(&attr, 24);
            let mut key = vec_zeroed(m_ksz as usize);
            if cmd != BPF_MAP_GET_NEXT_KEY || key_ptr != 0 {
                if copy_from_user(&mut key, key_ptr).is_err() {
                    return Err(EFAULT);
                }
            }
            if cmd != BPF_MAP_GET_NEXT_KEY && m_type == BPF_MAP_TYPE_SK_STORAGE && key.len() == 4 {
                #[verifier::truncate]
                let sfd = g32(&key, 0) as i32;
                let sf = file(sfd)?;
                if sf.is_path() {
                    return Err(EBADF);
                }
                let process::Kind::Socket(sk) = &sf.kind else { return Err(EBADF); };
                #[verifier::truncate]
                let c32 = sk.0.common().cookie as u32;
                key = vec_from_slice(&u32_to_le(c32));
            }
            match cmd {
                BPF_MAP_LOOKUP_ELEM => {
                    let v = m_arc.op(0, &key, &[], flags, None)?;
                    if copy_to_user(val_ptr, &v).is_err() {
                        return Err(EFAULT);
                    }
                    Ok(0)
                }
                BPF_MAP_UPDATE_ELEM => {
                    let p_cpus = crate::smp::possible();
                    let ncpus = max_usize(p_cpus, 1);
                    let vsz = if m_type == BPF_MAP_TYPE_PERCPU_ARRAY
                        || m_type == BPF_MAP_TYPE_PERCPU_HASH
                        || m_type == BPF_MAP_TYPE_LRU_PERCPU_HASH
                    {
                        let stride = percpu_stride(m_vsz);
                        let Some(tot) = mul_checked_usize(stride, ncpus) else {
                            return Err(E2BIG);
                        };
                        tot
                    } else {
                        m_vsz as usize
                    };
                    let mut v = vec_zeroed(vsz);
                    if copy_from_user(&mut v, val_ptr).is_err() {
                        return Err(EFAULT);
                    }
                    let _ = m_arc.op(1, &key, &v, flags, None)?;
                    Ok(0)
                }
                BPF_MAP_DELETE_ELEM => {
                    let _ = m_arc.op(2, &key, &[], 0, None)?;
                    Ok(0)
                }
                BPF_MAP_GET_NEXT_KEY => {
                    let cur: Option<&[u8]> = if key_ptr == 0 { None } else { Some(key.as_slice()) };
                    let next_opt: Option<Vec<u8>> = {
                        let g = m_arc.storage.lock_irqsave();
                        let st: &MapStorage = &*g;
                        match st {
                            MapStorage::Hash(h) => kv_next_key(h.as_slice(), cur),
                            MapStorage::LruHash { map, .. } => kv_next_key(map.as_slice(), cur),
                            MapStorage::PerCpuHash(h) => kv_next_key(h.as_slice(), cur),
                            MapStorage::LruPerCpuHash { map, .. } => kv_next_key(map.as_slice(), cur),
                            MapStorage::Array(_) | MapStorage::PerCpuArray(_) => {
                                let idx = match cur {
                                    None => 0u32,
                                    Some(k) => sat_add_u32(g32(k, 0), 1),
                                };
                                if idx < m_max {
                                    Some(vec_from_slice(&u32_to_le(idx)))
                                } else {
                                    None
                                }
                            }
                            MapStorage::LpmTrie(entries) => {
                                let pos = match cur {
                                    None => None,
                                    Some(k) => {
                                        let p = g32(k, 0);
                                        let mut found: Option<usize> = None;
                                        let mut i: usize = 0;
                                        while i < entries.len()
                                            invariant
                                                0 <= i <= entries@.len(),
                                                found.is_some() ==> found.unwrap() < entries@.len(),
                                            decreases entries@.len() - i,
                                        {
                                            if entries[i].0 == p && bytes_eq(entries[i].1.as_slice(), k) {
                                                found = Some(i);
                                                break;
                                            }
                                            i += 1;
                                        }
                                        found
                                    }
                                };
                                let nidx_opt = match pos {
                                    Some(p) => if p < usize::MAX { Some(p + 1) } else { None },
                                    None => Some(0),
                                };
                                match nidx_opt {
                                    Some(nidx) if nidx < entries.len() => {
                                        Some(vec_from_slice(entries[nidx].1.as_slice()))
                                    }
                                    _ => None,
                                }
                            }
                            MapStorage::SockMap(a) => {
                                let start = match cur {
                                    None => 0usize,
                                    Some(k) => (g32(k, 0) as usize).saturating_add(1),
                                };
                                let mut found: Option<Vec<u8>> = None;
                                if start < a.len() {
                                    let mut i = start;
                                    while i < a.len()
                                        invariant
                                            start <= i <= a@.len(),
                                        decreases a@.len() - i,
                                    {
                                        if a[i].is_some() {
                                            #[verifier::truncate]
                                            let idx32 = i as u32;
                                            found = Some(vec_from_slice(&u32_to_le(idx32)));
                                            break;
                                        }
                                        i += 1;
                                    }
                                }
                                found
                            }
                            MapStorage::SockHash(h) => kv_next_key(h.as_slice(), cur),
                            MapStorage::Ringbuf(_) => return Err(EINVAL),
                        }
                    };
                    let Some(nk) = next_opt else { return Err(ENOENT); };
                    if copy_to_user(val_ptr, &nk).is_err() {
                        return Err(EFAULT);
                    }
                    Ok(0)
                }
                _ => Err(EINVAL),
            }
        }
        BPF_PROG_LOAD => {
            let prog_type = g32(&attr, 0);
            let insn_cnt = g32(&attr, 4) as usize;
            let insns_ptr = g64(&attr, 8);
            let license_ptr = g64(&attr, 16);
            let log_level = g32(&attr, 24);
            let log_size = g32(&attr, 28) as usize;
            let log_buf = g64(&attr, 32);
            let expected_attach_type = g32(&attr, 68);
            #[verifier::truncate]
            let prog_btf_fd = g32(&attr, 72) as i32;
            let btf_id = btf_id_from_fd(prog_btf_fd);
            if insn_cnt == 0 || insn_cnt > MAX_BPF_INSNS || insns_ptr == 0 {
                return Err(EINVAL);
            }
            if license_ptr != 0 {
                let _ = read_cstr(license_ptr, 128)?;
            }
            let mut raw = vec_zeroed(insn_cnt * 8);
            if copy_from_user(&mut raw, insns_ptr).is_err() {
                return Err(EFAULT);
            }
            let mut insns = Vec::with_capacity(insn_cnt);
            let mut ri: usize = 0;
            while ri <= raw.len() && raw.len() - ri >= 8
                invariant
                    0 <= ri <= raw@.len(),
                decreases raw@.len() - ri,
            {
                insns.push(BpfInsn::decode_le(&raw.as_slice()[ri..ri + 8]));
                ri += 8;
            }
            if insns.len() > MAX_BPF_INSNS {
                return Err(E2BIG);
            }

            let mut is_ld_imm_hi: Vec<bool> = Vec::with_capacity(insns.len());
            let mut pc_to_map: Vec<usize> = Vec::with_capacity(insns.len());
            let mut zi: usize = 0;
            while zi < insns.len()
                invariant
                    0 <= zi <= insns@.len(),
                    is_ld_imm_hi@.len() == zi,
                    pc_to_map@.len() == zi,
                decreases insns@.len() - zi,
            {
                is_ld_imm_hi.push(false);
                pc_to_map.push(usize::MAX);
                zi += 1;
            }
            let mut maps: Vec<(usize, Arc<BpfMap>)> = Vec::new();
            let mut bound_maps: Vec<u32> = Vec::new();
            let mut map_metas: Vec<BpfMapMeta> = Vec::new();
            let mut map_id_to_meta: Vec<(u32, usize)> = Vec::new();
            let mut map_tokens: Vec<u64> = Vec::with_capacity(insns.len());
            let mut mti_init: usize = 0;
            while mti_init < insns.len()
                invariant
                    0 <= mti_init <= insns@.len(),
                    map_tokens@.len() == mti_init,
                decreases insns@.len() - mti_init,
            {
                map_tokens.push(0u64);
                mti_init += 1;
            }
            let mut idx_i: usize = 0;
            while idx_i < insns.len()
                invariant
                    0 <= idx_i <= insns@.len(),
                    insns@.len() <= MAX_BPF_INSNS,
                    is_ld_imm_hi@.len() == insns@.len(),
                    pc_to_map@.len() == insns@.len(),
                    map_tokens@.len() == insns@.len(),
                    map_id_to_meta@.len() == map_metas@.len(),
                    forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
                decreases insns@.len() - idx_i,
            {
                let ins = insns[idx_i];
                if !ins.regs_valid() {
                    return Err(EINVAL);
                }
                if ins.code == 0x18 {
                    if idx_i + 1 >= insns.len() || ins.dst() == 10 {
                        return Err(EACCES);
                    }
                    if ins.src() == BPF_PSEUDO_MAP_FD || ins.src() == BPF_PSEUDO_MAP_VALUE {
                        let map_id = {
                            let Ok(f) = file(ins.imm) else { return Err(EBADF); };
                            let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                            let Some(m) = a.as_bpf_map() else { return Err(EBADF); };
                            m.id
                        };
                        let arc_opt = {
                            let gm = BPF_MAPS.lock_irqsave();
                            reg_get_arc(&gm, map_id)
                        };
                        let Some(arc) = arc_opt else { return Err(EBADF); };
                        let meta_me = if arc.map_type == BPF_MAP_TYPE_RINGBUF && arc.max_entries > MAX_BPF_ENTRIES {
                            MAX_BPF_ENTRIES
                        } else if arc.map_type == BPF_MAP_TYPE_SK_STORAGE && arc.max_entries == 0 {
                            1
                        } else {
                            arc.max_entries
                        };
                        if arc.key_size > MAX_BPF_KEY_SIZE
                            || arc.value_size > MAX_BPF_VALUE_SIZE
                            || meta_me == 0
                            || meta_me > MAX_BPF_ENTRIES
                        {
                            return Err(EINVAL);
                        }
                        let mut existing_idx: Option<usize> = None;
                        let mut mii: usize = 0;
                        while mii < map_id_to_meta.len() && existing_idx.is_none()
                            invariant
                                0 <= mii <= map_id_to_meta@.len(),
                                map_id_to_meta@.len() == map_metas@.len(),
                                existing_idx.is_some() ==> existing_idx.unwrap() < map_metas@.len(),
                            decreases map_id_to_meta@.len() - mii,
                        {
                            if map_id_to_meta[mii].0 == arc.id && map_id_to_meta[mii].1 < map_metas.len() {
                                existing_idx = Some(map_id_to_meta[mii].1);
                            }
                            mii += 1;
                        }
                        let idx = match existing_idx {
                            Some(ei) => ei,
                            None => {
                                let ni = map_metas.len();
                                map_metas.push(BpfMapMeta {
                                    map_type: arc.map_type,
                                    key_size: arc.key_size,
                                    value_size: arc.value_size,
                                    max_entries: meta_me,
                                });
                                map_id_to_meta.push((arc.id, ni));
                                ni
                            }
                        };
                        if !vec_contains_u32(&bound_maps, arc.id) {
                            bound_maps.push(arc.id);
                        }
                        map_tokens[idx_i] = encode_map_token(arc.id);
                        maps.push((idx_i, arc));
                        pc_to_map[idx_i] = idx;
                    } else if ins.src() == BPF_PSEUDO_FUNC {
                        let cb_tgt = (idx_i as i64) + 1 + (ins.imm as i64);
                        if cb_tgt < 0 || (cb_tgt as usize) >= insns.len() {
                            return Err(EINVAL);
                        }
                    } else if ins.src() != 0 {
                        return Err(EINVAL);
                    }
                    is_ld_imm_hi[idx_i + 1] = true;
                    idx_i += 2;
                    continue;
                }
                idx_i += 1;
            }
            let mut log_bytes = Vec::new();
            let mut ctx_pkt_ldx: Vec<u8> = Vec::new();
            let verified_insns = match verify_program_core_ex(&insns, &is_ld_imm_hi, &pc_to_map, &map_metas, prog_type, &mut log_bytes, &mut ctx_pkt_ldx) {
                Ok(v) => v,
                Err(e) => {
                    if log_buf != 0 && log_size > 0 {
                        if log_bytes.is_empty() {
                            vec_extend_from_slice(&mut log_bytes, b"verification failed\n");
                        }
                        let _ = write_bpf_log_buf(log_buf, log_size, &mut log_bytes);
                    }
                    return Err(e);
                }
            };
            if log_level > 0 && log_buf != 0 && log_size > 0 {
                write_bpf_log_buf(log_buf, log_size, &mut log_bytes)?;
            }

            let mut name = [0u8; 16];
            slice_copy(&mut name, 0, &attr, 48, 16);
            let tag = compute_prog_tag(&insns);
            let mut uses_helpers = !maps.is_empty();
            let mut hi: usize = 0;
            while hi < insns.len() && !uses_helpers
                invariant 0 <= hi <= insns@.len(),
                decreases insns@.len() - hi,
            {
                let c = insns[hi].code;
                if c == 0x85 || (c == 0x18 && insns[hi].src() != 0) {
                    uses_helpers = true;
                    break;
                }
                hi += 1;
            }
            let mut maps_ok_fast = maps.len() <= 65535;
            let mut maps_array_only = maps_ok_fast;
            let mut mci: usize = 0;
            while mci < maps.len() && maps_ok_fast
                invariant 0 <= mci <= maps@.len(),
                decreases maps@.len() - mci,
            {
                let mm = &maps[mci].1;
                let mt = mm.map_type;
                if mm.key_size > 64 || mm.value_size > 64
                    || mt == BPF_MAP_TYPE_RINGBUF
                    || mt == BPF_MAP_TYPE_SOCKMAP
                    || mt == BPF_MAP_TYPE_SOCKHASH
                    || mt == BPF_MAP_TYPE_PROG_ARRAY
                    || mt == BPF_MAP_TYPE_PERF_EVENT_ARRAY
                {
                    maps_ok_fast = false;
                    maps_array_only = false;
                } else if mm.fast_array_u64.is_none()
                    && mt != BPF_MAP_TYPE_HASH
                    && mt != BPF_MAP_TYPE_LRU_HASH
                    && mt != BPF_MAP_TYPE_PERCPU_HASH
                    && mt != BPF_MAP_TYPE_LRU_PERCPU_HASH
                    && mt != BPF_MAP_TYPE_LPM_TRIE
                {
                    maps_array_only = false;
                }
                mci += 1;
            }
            let mut fast_interp_ok = maps_ok_fast;
            let mut fast_array_only = maps_array_only;
            let mut fii: usize = 0;
            while fii < insns.len() && fast_interp_ok
                invariant 0 <= fii <= insns@.len(),
                decreases insns@.len() - fii,
            {
                let ins = insns[fii];
                if ins.code == 0x18 {
                    if (ins.src() != 0 && ins.src() != BPF_PSEUDO_MAP_FD) || fii + 1 >= insns.len() {
                        fast_interp_ok = false;
                        fast_array_only = false;
                        break;
                    }
                    fii += 2;
                    continue;
                }
                let cls = ins.class();
                let ok_i = match cls {
                    BPF_ALU | BPF_ALU64 => true,
                    BPF_JMP | BPF_JMP32 => {
                        if ins.op() != BPF_CALL {
                            true
                        } else if ins.src() != 0 {
                            false
                        } else {
                            let fid = ins.imm;
                            if fid == BPF_FUNC_GET_CURRENT_PID_TGID || fid == BPF_FUNC_GET_CURRENT_UID_GID {
                                fast_array_only = false;
                            }
                            fid == BPF_FUNC_MAP_LOOKUP_ELEM
                                || fid == BPF_FUNC_KTIME_GET_NS
                                || fid == BPF_FUNC_KTIME_GET_BOOT_NS
                                || fid == BPF_FUNC_KTIME_GET_COARSE_NS
                                || fid == BPF_FUNC_JIFFIES64
                                || fid == BPF_FUNC_GET_SMP_PROCESSOR_ID
                                || fid == BPF_FUNC_GET_NUMA_NODE_ID
                                || fid == BPF_FUNC_GET_CURRENT_PID_TGID
                                || fid == BPF_FUNC_GET_CURRENT_UID_GID
                                || fid == BPF_FUNC_GET_CURRENT_CGROUP_ID
                                || fid == BPF_FUNC_GET_PRANDOM_U32
                        }
                    }
                    BPF_LDX => {
                        if ins.mode() == BPF_MEMSX {
                            fast_array_only = false;
                        }
                        ins.mode() == BPF_MEM || ins.mode() == BPF_MEMSX
                    }
                    BPF_ST | BPF_STX => ins.mode() == BPF_MEM || ins.mode() == BPF_ATOMIC,
                    BPF_LD => {
                        fast_array_only = false;
                        ins.mode() == BPF_ABS || ins.mode() == BPF_IND
                    }
                    _ => false,
                };
                if !ok_i {
                    fast_interp_ok = false;
                    fast_array_only = false;
                    break;
                }
                fii += 1;
            }
            let fast_cg_acct = compile_fast_cgroup_acct(prog_type, &insns, &maps, fast_array_only);
            let mut jit_ok_ctx = true;
            let mut jit_insns: Vec<BpfInsn> = Vec::with_capacity(insns.len());
            let mut ji: usize = 0;
            while ji < insns.len()
                invariant
                    0 <= ji <= insns@.len(),
                decreases insns@.len() - ji,
            {
                let mut ins = insns[ji];
                let k = if ji < ctx_pkt_ldx.len() { ctx_pkt_ldx[ji] } else { 0u8 };
                if k == 0xffu8 {
                    jit_ok_ctx = false;
                } else if k == 1u8 {
                    ins.code = BPF_LDX | BPF_MEM | 0x18;
                    ins.off = 200;
                } else if k == 2u8 {
                    ins.code = BPF_LDX | BPF_MEM | 0x18;
                    ins.off = 208;
                } else if k == 3u8 {
                    ins.code = BPF_LDX | BPF_MEM | 0x18;
                    ins.off = 24;
                } else if k == 4u8 {
                    ins.code = BPF_LDX | BPF_MEM | 0x18;
                    ins.off = 32;
                }
                jit_insns.push(ins);
                ji += 1;
            }
            let jit = if jit_ok_ctx {
                jit_compile_with_maps(&jit_insns, &map_tokens)
            } else {
                None
            };
            let id = NEXT_ID.fetch_add(1);
            let prog = Arc::new(BpfProg {
                id,
                prog_type,
                expected_attach_type,
                name,
                tag,
                btf_id,
                verified_insns,
                load_time_ns: crate::time::now_ns(),
                created_by_uid: crate::perm::current().uid,
                run_cnt: AtomicU64Cell::new(0),
                run_time_ns: AtomicU64Cell::new(0),
                insns,
                maps,
                bound_maps,
                uses_helpers,
                fast_interp_ok,
                fast_array_only,
                fast_cg_acct,
                jit,
            });
            {
                let mut gp = BPF_PROGS.lock_irqsave();
                reg_insert_u32(&mut gp, id, Arc::clone(&prog));
            }
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Prog(prog))), process::O_CLOEXEC)
        }
        BPF_OBJ_PIN | BPF_OBJ_GET => {
            let path = read_cstr(g64(&attr, 0), 4096)?;
            let parts = split_bpffs_rel_path(&path);
            if parts.is_empty() {
                return Err(EINVAL);
            }
            let pin_obj = if cmd == BPF_OBJ_PIN {
                #[verifier::truncate]
                let pfd = g32(&attr, 8) as i32;
                let f = file(pfd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(aux) = a.as_bpf_aux() else { return Err(EBADF); };
                if matches!(aux, BpfAnon::Stats) {
                    return Err(EBADF);
                }
                Some(clone_bpf_anon(aux))
            } else {
                None
            };
            let mut res_obj: Option<BpfAnon> = None;
            {
                let mut g_guard = BPFFS.lock_irqsave();
                let g: &mut BpfFsTree = &mut *g_guard;
                ensure_bpffs_root_fn(g);
                let mut cur: Ino = 1;
                let walk = if pin_obj.is_some() { parts.len() - 1 } else { parts.len() };
                let mut si: usize = 0;
                while si < walk
                    invariant
                        0 <= si <= walk,
                        walk <= parts@.len(),
                    decreases walk - si,
                {
                    let Some(ni) = bpffs_find_node(g.nodes.as_slice(), cur) else { return Err(ENOENT); };
                    let BpfFsNode::Dir { children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
                    let Some(next_ino) = bpffs_find_child(children.as_slice(), parts[si].as_str()) else { return Err(ENOENT); };
                    cur = next_ino;
                    si += 1;
                }
                if let Some(obj) = pin_obj {
                    let leaf = parts[parts.len() - 1].clone();
                    let Some(ni) = bpffs_find_node(g.nodes.as_slice(), cur) else { return Err(ENOENT); };
                    {
                        let BpfFsNode::Dir { children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
                        if bpffs_find_child(children.as_slice(), leaf.as_str()).is_some() {
                            return Err(EEXIST);
                        }
                    }
                    if g.next_ino == u64::MAX {
                        return Err(ENOSPC);
                    }
                    let ino = g.next_ino;
                    g.next_ino += 1;
                    g.nodes.push((ino, BpfFsNode::Pin { obj, mode: 0o600, uid: 0, gid: 0 }));
                    if let Some(parent_ni) = bpffs_find_node(g.nodes.as_slice(), cur) {
                        if let BpfFsNode::Dir { children, .. } = &mut g.nodes[parent_ni].1 {
                            children.push((leaf, ino));
                        }
                    }
                } else {
                    let Some(ni) = bpffs_find_node(g.nodes.as_slice(), cur) else { return Err(ENOENT); };
                    match &g.nodes[ni].1 {
                        BpfFsNode::Pin { obj, .. } => res_obj = Some(clone_bpf_anon(obj)),
                        BpfFsNode::Dir { .. } => return Err(EISDIR),
                    }
                }
            }
            match res_obj {
                Some(obj) => install_anon(AnonHandle::Bpf(Arc::new(obj)), process::O_CLOEXEC),
                None => Ok(0),
            }
        }
        BPF_PROG_ATTACH | BPF_PROG_DETACH => {
            #[verifier::truncate]
            let tfd = g32(&attr, 0) as i32;
            #[verifier::truncate]
            let pfd = g32(&attr, 4) as i32;
            let attach_type = g32(&attr, 8);
            let flags = g32(&attr, 12);
            let prog = prog_from_fd(pfd)?;
            if prog.prog_type == BPF_PROG_TYPE_KPROBE && (cmd == BPF_PROG_ATTACH || attach_type == BPF_PERF_EVENT) {
                return Err(EOPNOTSUPP);
            }
            let (target_id, is_map) = resolve_bpf_target(tfd, attach_type)?;
            if cmd == BPF_PROG_ATTACH && !prog_type_matches_attach(prog.prog_type, is_map, attach_type) {
                return Err(EINVAL);
            }
            bpf_set_attach(cmd == BPF_PROG_ATTACH, 0, target_id, is_map, attach_type, prog.id, flags)?;
            Ok(0)
        }
        BPF_PROG_QUERY => {
            #[verifier::truncate]
            let target_fd = g32(&attr, 0) as i32;
            let attach_type = g32(&attr, 4);
            let ids_ptr = g64(&attr, 16);
            let in_cnt = g32(&attr, 24) as usize;
            let (target_id, is_map) = resolve_bpf_target(target_fd, attach_type)?;
            let ids: Vec<u32> = if is_map {
                #[verifier::truncate]
                let map_id = target_id as u32;
                let m_opt = {
                    let gm = BPF_MAPS.lock_irqsave();
                    reg_get_arc(&gm, map_id)
                };
                let Some(m) = m_opt else { return Err(EBADF); };
                let sp = m.sock_progs.lock_irqsave();
                let mut v = Vec::new();
                let slot = match attach_type {
                    BPF_SK_MSG_VERDICT => sp[0],
                    BPF_SK_SKB_STREAM_PARSER => sp[1],
                    BPF_SK_SKB_STREAM_VERDICT => sp[2],
                    _ => None,
                };
                if let Some(id) = slot {
                    v.push(id);
                }
                v
            } else {
                let cg = CGROUP_ATTACH.lock_irqsave();
                cg_get_progs(&cg, target_id, attach_type)
            };
            let n = min_usize(ids.len(), in_cnt);
            if n > 0 && ids_ptr != 0 {
                let cap = match mul_checked_usize(n, 4) {
                    Some(c) => c,
                    None => 0,
                };
                let mut buf = Vec::with_capacity(cap);
                let mut i: usize = 0;
                while i < n
                    invariant
                        0 <= i <= n,
                        n <= ids@.len(),
                    decreases n - i,
                {
                    push_u32_le(&mut buf, ids[i]);
                    i += 1;
                }
                if copy_to_user(ids_ptr, &buf).is_err() {
                    return Err(EFAULT);
                }
            }
            #[verifier::truncate]
            let total32 = ids.len() as u32;
            p32(&mut attr, 24, total32);
            if copy_to_user(uattr, &attr[..copy_len]).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        BPF_PROG_TEST_RUN => {
            #[verifier::truncate]
            let fd = g32(&attr, 0) as i32;
            let size_in = g32(&attr, 8) as usize;
            let size_out = g32(&attr, 12) as usize;
            let data_in = g64(&attr, 16);
            let data_out = g64(&attr, 24);
            let raw_rep = g32(&attr, 32);
            let repeat = if raw_rep < 1 { 1 } else if raw_rep > 1024 { 1024 } else { raw_rep };
            let prog_id = {
                let f = file(fd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(prog) = a.as_bpf_prog() else { return Err(EBADF); };
                prog.id
            };
            let prog_opt = {
                let gp = BPF_PROGS.lock_irqsave();
                reg_get_arc(&gp, prog_id)
            };
            let Some(prog) = prog_opt else { return Err(EBADF); };
            if !(is_net_skb_prog(prog.prog_type)
                || prog.prog_type == BPF_PROG_TYPE_XDP
                || prog.prog_type == BPF_PROG_TYPE_SK_MSG)
            {
                return Err(EOPNOTSUPP);
            }
            let mut pkt = vec_zeroed(min_usize(size_in, 65536));
            if !pkt.is_empty() && data_in != 0 {
                if copy_from_user(&mut pkt, data_in).is_err() {
                    return Err(EFAULT);
                }
            }
            let t0 = crate::time::now_ns();
            let mut retval: u64 = 0;
            let mut ri: u32 = 0;
            while ri < repeat
                invariant
                    0 <= ri <= repeat,
                    1 <= repeat <= 1024,
                decreases repeat - ri,
            {
                retval = run_prog(&prog, &pkt);
                ri += 1;
            }
            let diff = sat_sub_u64(crate::time::now_ns(), t0) / (repeat as u64);
            #[verifier::truncate]
            let elapsed = if diff < 1 { 1 } else { diff as u32 };
            if !pkt.is_empty() && data_out != 0 && size_out > 0 {
                let cp = min_usize(pkt.len(), size_out);
                if copy_to_user(data_out, &pkt.as_slice()[..cp]).is_err() {
                    return Err(EFAULT);
                }
            }
            #[verifier::truncate]
            let retval32 = retval as u32;
            #[verifier::truncate]
            let plen32 = pkt.len() as u32;
            p32(&mut attr, 4, retval32);
            p32(&mut attr, 12, plen32);
            p32(&mut attr, 36, elapsed);
            if copy_to_user(uattr, &attr[..copy_len]).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        BPF_PROG_GET_NEXT_ID | BPF_MAP_GET_NEXT_ID => {
            let start = g32(&attr, 0);
            let next_opt = if cmd == BPF_PROG_GET_NEXT_ID {
                let gp = BPF_PROGS.lock_irqsave();
                reg_next_id(&gp, start)
            } else {
                let gm = BPF_MAPS.lock_irqsave();
                reg_next_id(&gm, start)
            };
            let Some(next) = next_opt else { return Err(ENOENT); };
            p32(&mut attr, 4, next);
            if copy_to_user(uattr, &attr[..copy_len]).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        BPF_PROG_GET_FD_BY_ID => {
            let id = g32(&attr, 0);
            let p_opt = {
                let gp = BPF_PROGS.lock_irqsave();
                reg_get_arc(&gp, id)
            };
            let Some(p) = p_opt else { return Err(ENOENT); };
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Prog(p))), process::O_CLOEXEC)
        }
        BPF_MAP_GET_FD_BY_ID => {
            let id = g32(&attr, 0);
            let m_opt = {
                let gm = BPF_MAPS.lock_irqsave();
                reg_get_arc(&gm, id)
            };
            let Some(m) = m_opt else { return Err(ENOENT); };
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Map(m))), process::O_CLOEXEC)
        }
        BPF_BTF_LOAD => {
            let btf_ptr = g64(&attr, 0);
            let btf_size = g32(&attr, 16) as usize;
            if btf_ptr == 0 || btf_size < 24 || btf_size > (2usize << 20) {
                return Err(EINVAL);
            }
            let mut data = vec_zeroed(btf_size);
            if copy_from_user(&mut data, btf_ptr).is_err() {
                return Err(EFAULT);
            }
            let nr_types = validate_btf_bytes(&data)?;
            let id = NEXT_ID.fetch_add(1);
            let btf = Arc::new(BpfBtf { id, nr_types, data });
            {
                let mut gb = BPF_BTFS.lock_irqsave();
                reg_insert_u32(&mut gb, id, Arc::clone(&btf));
            }
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Btf(btf))), process::O_CLOEXEC)
        }
        BPF_BTF_GET_FD_BY_ID => {
            let id = g32(&attr, 0);
            let b_opt = {
                let gb = BPF_BTFS.lock_irqsave();
                reg_get_arc(&gb, id)
            };
            let Some(b) = b_opt else { return Err(ENOENT); };
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Btf(b))), process::O_CLOEXEC)
        }
        BPF_OBJ_GET_INFO_BY_FD => {
            #[verifier::truncate]
            let fd = g32(&attr, 0) as i32;
            let info_len = g32(&attr, 4) as usize;
            let info_ptr = g64(&attr, 8);
            let f = file(fd)?;
            let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
            let mut info_in = vec_zeroed(min_usize(info_len, 256));
            if !info_in.is_empty() && info_ptr != 0 {
                if copy_from_user(&mut info_in, info_ptr).is_err() {
                    return Err(EFAULT);
                }
            }
            let info = if let Some(p) = a.as_bpf_prog() {
                let want_jited_len = g32(&info_in, 16) as usize;
                let want_xlated_len = g32(&info_in, 20) as usize;
                let jited_ptr = g64(&info_in, 24);
                let xlated_ptr = g64(&info_in, 32);
                let want_maps = g32(&info_in, 52) as usize;
                let maps_ptr = g64(&info_in, 56);
                let jlen = match &p.jit {
                    Some(j) => j.len,
                    None => 0,
                };
                let xlen = match mul_checked_usize(p.insns.len(), 8) {
                    Some(x) => x,
                    None => usize::MAX,
                };
                if jited_ptr != 0 && want_jited_len > 0 && jlen > 0 {
                    let mut info_toks: Vec<u64> = Vec::with_capacity(p.insns.len());
                    let mut iz: usize = 0;
                    while iz < p.insns.len()
                        invariant
                            0 <= iz <= p.insns@.len(),
                            info_toks@.len() == iz,
                        decreases p.insns@.len() - iz,
                    {
                        info_toks.push(0u64);
                        iz += 1;
                    }
                    let mut mti: usize = 0;
                    while mti < p.maps.len()
                        invariant
                            0 <= mti <= p.maps@.len(),
                            info_toks@.len() == p.insns@.len(),
                        decreases p.maps@.len() - mti,
                    {
                        let mpc = p.maps[mti].0;
                        if mpc < info_toks.len() {
                            info_toks[mpc] = encode_map_token(p.maps[mti].1.id);
                        }
                        mti += 1;
                    }
                    if let Some(words) = jit_encode_with_maps(&p.insns, &info_toks) {
                        let jcap = match mul_checked_usize(words.len(), 4) {
                            Some(c) => c,
                            None => 0,
                        };
                        let mut jb = Vec::with_capacity(jcap);
                        let mut wi: usize = 0;
                        while wi < words.len()
                            invariant
                                0 <= wi <= words@.len(),
                            decreases words@.len() - wi,
                        {
                            push_u32_le(&mut jb, words[wi]);
                            wi += 1;
                        }
                        let cp = min_usize(want_jited_len, jb.len());
                        if copy_to_user(jited_ptr, &jb.as_slice()[..cp]).is_err() {
                            return Err(EFAULT);
                        }
                    }
                }
                if xlated_ptr != 0 && want_xlated_len > 0 {
                    let mut xb = Vec::with_capacity(xlen);
                    let mut ii: usize = 0;
                    while ii < p.insns.len()
                        invariant
                            0 <= ii <= p.insns@.len(),
                        decreases p.insns@.len() - ii,
                    {
                        let ins = p.insns[ii];
                        xb.push(ins.code);
                        xb.push(ins.regs);
                        #[verifier::truncate]
                        let off_u = ins.off as u16;
                        push_u16_le(&mut xb, off_u);
                        #[verifier::truncate]
                        let imm_u = ins.imm as u32;
                        push_u32_le(&mut xb, imm_u);
                        ii += 1;
                    }
                    let cp = min_usize(want_xlated_len, xb.len());
                    if copy_to_user(xlated_ptr, &xb.as_slice()[..cp]).is_err() {
                        return Err(EFAULT);
                    }
                }
                if maps_ptr != 0 && want_maps > 0 && !p.bound_maps.is_empty() {
                    let n = min_usize(want_maps, p.bound_maps.len());
                    let mcap = match mul_checked_usize(n, 4) {
                        Some(c) => c,
                        None => 0,
                    };
                    let mut mb = Vec::with_capacity(mcap);
                    let mut mi: usize = 0;
                    while mi < n
                        invariant
                            0 <= mi <= n,
                            n <= p.bound_maps@.len(),
                        decreases n - mi,
                    {
                        push_u32_le(&mut mb, p.bound_maps[mi]);
                        mi += 1;
                    }
                    if copy_to_user(maps_ptr, &mb).is_err() {
                        return Err(EFAULT);
                    }
                }
                #[verifier::truncate]
                let jlen32 = jlen as u32;
                #[verifier::truncate]
                let xlen32 = xlen as u32;
                #[verifier::truncate]
                let nmaps32 = p.bound_maps.len() as u32;
                encode_bpf_prog_info(
                    p.prog_type,
                    p.id,
                    &p.tag,
                    jlen32,
                    xlen32,
                    jited_ptr,
                    xlated_ptr,
                    p.load_time_ns,
                    p.created_by_uid,
                    nmaps32,
                    maps_ptr,
                    &p.name,
                    p.btf_id,
                    p.run_time_ns.load(),
                    p.run_cnt.load(),
                    p.verified_insns,
                )
            } else if let Some(m) = a.as_bpf_map() {
                encode_bpf_map_info(
                    m.map_type,
                    m.id,
                    m.key_size,
                    m.value_size,
                    m.max_entries,
                    m.map_flags,
                    &m.name,
                    m.btf_id.load(),
                )
            } else if let Some(BpfAnon::Btf(b)) = a.as_bpf_aux() {
                let want_sz = g32(&info_in, 8) as usize;
                let u_btf = g64(&info_in, 0);
                if u_btf != 0 && want_sz > 0 {
                    let cp = min_usize(want_sz, b.data.len());
                    if copy_to_user(u_btf, &b.data.as_slice()[..cp]).is_err() {
                        return Err(EFAULT);
                    }
                }
                #[verifier::truncate]
                let blen32 = b.data.len() as u32;
                encode_bpf_btf_info(u_btf, blen32, b.id)
            } else {
                return Err(EBADF);
            };
            let n = min_usize(info_len, info.len());
            if n > 0 && info_ptr != 0 {
                if copy_to_user(info_ptr, &info.as_slice()[..n]).is_err() {
                    return Err(EFAULT);
                }
            }
            #[verifier::truncate]
            let ilen32 = info.len() as u32;
            p32(&mut attr, 4, ilen32);
            if copy_to_user(uattr, &attr[..copy_len]).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        }
        BPF_LINK_CREATE => {
            #[verifier::truncate]
            let pfd = g32(&attr, 0) as i32;
            #[verifier::truncate]
            let target_fd = g32(&attr, 4) as i32;
            let prog = prog_from_fd(pfd)?;
            let attach_type = g32(&attr, 8);
            if prog.prog_type == BPF_PROG_TYPE_KPROBE {
                return Err(EOPNOTSUPP);
            }
            let (target_id, is_map) = resolve_bpf_target(target_fd, attach_type)?;
            if !prog_type_matches_attach(prog.prog_type, is_map, attach_type) {
                return Err(EINVAL);
            }
            let link_type = if !is_map && is_cgroup_attach_type(attach_type) {
                BPF_LINK_TYPE_CGROUP
            } else if attach_type == BPF_PERF_EVENT {
                BPF_LINK_TYPE_PERF_EVENT
            } else {
                BPF_LINK_TYPE_TRACING
            };
            bpf_set_attach(true, link_type, target_id, is_map, attach_type, prog.id, 0)?;
            let id = NEXT_ID.fetch_add(1);
            let link = Shared::new(BpfLink {
                id,
                link_type,
                target_id,
                attach_type,
                is_map,
                prog_id: AtomicU32Cell::new(prog.id),
            });
            {
                let mut gl = BPF_LINKS.lock_irqsave();
                reg_insert_u32(&mut gl, id, Shared::downgrade(&link));
            }
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Link(link))), process::O_CLOEXEC)
        }
        BPF_LINK_UPDATE => {
            #[verifier::truncate]
            let lfd = g32(&attr, 0) as i32;
            #[verifier::truncate]
            let pfd = g32(&attr, 4) as i32;
            let new_prog = prog_from_fd(pfd)?;
            let (old_pid, lt, tid, at, is_map) = {
                let f = file(lfd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(BpfAnon::Link(link)) = a.as_bpf_aux() else { return Err(EBADF); };
                let lr = link.get();
                if new_prog.prog_type == BPF_PROG_TYPE_KPROBE {
                    return Err(EOPNOTSUPP);
                }
                if !prog_type_matches_attach(new_prog.prog_type, lr.is_map, lr.attach_type) {
                    return Err(EINVAL);
                }
                let old = lr.prog_id.swap(new_prog.id);
                (old, lr.link_type, lr.target_id, lr.attach_type, lr.is_map)
            };
            let _ = bpf_set_attach(false, lt, tid, is_map, at, old_pid, 0);
            bpf_set_attach(true, lt, tid, is_map, at, new_prog.id, 0)?;
            Ok(0)
        }
        BPF_MAP_FREEZE => {
            #[verifier::truncate]
            let fd = g32(&attr, 0) as i32;
            let f = file(fd)?;
            let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
            let Some(m) = a.as_bpf_map() else { return Err(EBADF); };
            m.frozen.store(true);
            Ok(0)
        }
        BPF_ENABLE_STATS => {
            let _ = BPF_STATS_REFCNT.fetch_add(1);
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Stats)), process::O_CLOEXEC)
        }
        _ => Err(EINVAL),
    }
}

// ---- Hierarchical bpffs filesystem -----------------------------------------------------

pub struct BpfFs {
    sb_id: usize,
}

pub fn new_bpffs() -> vfs::FsHandle {
    vfs::FsHandle::new(Arc::new(BpfFs { sb_id: vfs::alloc_sb_id() }))
}

impl FileSystem for BpfFs {
    fn name(&self) -> &'static str { "bpf" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { 1 }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let Some(ni) = bpffs_find_node(g.nodes.as_slice(), dir) else { return Err(ENOTDIR); };
        let BpfFsNode::Dir { parent, children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
        if str_eq(name, ".") {
            return Ok(dir);
        }
        if str_eq(name, "..") {
            return Ok(*parent);
        }
        match bpffs_find_child(children.as_slice(), name) {
            Some(cino) => Ok(cino),
            None => Err(ENOENT),
        }
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let Some(ni) = bpffs_find_node(g.nodes.as_slice(), ino) else { return Err(ENOENT); };
        match &g.nodes[ni].1 {
            BpfFsNode::Dir { children, mode, uid, gid, .. } => {
                #[verifier::truncate]
                let nl = (2usize.saturating_add(children.len())) as u32;
                Ok(Attr {
                    ino,
                    mode: S_IFDIR | (*mode & 0o7777),
                    nlink: nl,
                    uid: *uid,
                    gid: *gid,
                    rdev: 0,
                    size: 0,
                    blocks: 0,
                    blksize: 4096,
                    atime: 0,
                    mtime: 0,
                    ctime: 0,
                })
            }
            BpfFsNode::Pin { mode, uid, gid, .. } => Ok(Attr {
                ino,
                mode: S_IFREG | (*mode & 0o7777),
                nlink: 1,
                uid: *uid,
                gid: *gid,
                rdev: 0,
                size: 0,
                blocks: 0,
                blksize: 4096,
                atime: 0,
                mtime: 0,
                ctime: 0,
            }),
        }
    }

    fn read(&self, _: Ino, _: u64, _: &mut [u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: Ino, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let Some(ni) = bpffs_find_node(g.nodes.as_slice(), dir) else { return Err(ENOTDIR); };
        let BpfFsNode::Dir { parent, children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
        let mut v: Vec<DirEntry> = Vec::with_capacity(2usize.saturating_add(children.len()));
        v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        v.push(DirEntry { ino: *parent, name: String::from(".."), dtype: 4 });
        let mut ci: usize = 0;
        while ci < children.len()
            invariant
                0 <= ci <= children@.len(),
            decreases children@.len() - ci,
        {
            let cname = children[ci].0.clone();
            let cino = children[ci].1;
            let dtype: u8 = match bpffs_find_node(g.nodes.as_slice(), cino) {
                Some(cni) => match &g.nodes[cni].1 {
                    BpfFsNode::Dir { .. } => 4,
                    BpfFsNode::Pin { .. } => 8,
                },
                None => 8,
            };
            v.push(DirEntry { ino: cino, name: cname, dtype });
            ci += 1;
        }
        Ok(v)
    }

    fn create(&self, _: Ino, _: &str, _: u32, _: u32) -> vfs::Result<Ino> { Err(EACCES) }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> vfs::Result<Ino> {
        if name.is_empty() || str_eq(name, ".") || str_eq(name, "..") || str_contains_slash(name) {
            return Err(EINVAL);
        }
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let Some(ni) = bpffs_find_node(g.nodes.as_slice(), dir) else { return Err(ENOTDIR); };
        {
            let BpfFsNode::Dir { children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
            if bpffs_find_child(children.as_slice(), name).is_some() {
                return Err(EEXIST);
            }
        }
        if g.next_ino == u64::MAX {
            return Err(ENOSPC);
        }
        let ino = g.next_ino;
        g.next_ino += 1;
        g.nodes.push((ino, BpfFsNode::Dir { parent: dir, children: Vec::new(), mode: mode & 0o7777, uid: 0, gid: 0 }));
        if let Some(pni) = bpffs_find_node(g.nodes.as_slice(), dir) {
            if let BpfFsNode::Dir { children, .. } = &mut g.nodes[pni].1 {
                children.push((String::from(name), ino));
            }
        }
        Ok(ino)
    }

    fn unlink(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let cino = {
            let Some(ni) = bpffs_find_node(g.nodes.as_slice(), dir) else { return Err(ENOTDIR); };
            let BpfFsNode::Dir { children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
            let Some(id) = bpffs_find_child(children.as_slice(), name) else { return Err(ENOENT); };
            id
        };
        if let Some(cni) = bpffs_find_node(g.nodes.as_slice(), cino) {
            if matches!(&g.nodes[cni].1, BpfFsNode::Dir { .. }) {
                return Err(EISDIR);
            }
        }
        if let Some(pni) = bpffs_find_node(g.nodes.as_slice(), dir) {
            if let BpfFsNode::Dir { children, .. } = &mut g.nodes[pni].1 {
                bpffs_remove_child(children, name);
            }
        }
        bpffs_remove_node(&mut g.nodes, cino);
        Ok(())
    }

    fn rmdir(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        if str_eq(name, ".") || str_eq(name, "..") {
            return Err(EINVAL);
        }
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let cino = {
            let Some(ni) = bpffs_find_node(g.nodes.as_slice(), dir) else { return Err(ENOTDIR); };
            let BpfFsNode::Dir { children, .. } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
            let Some(id) = bpffs_find_child(children.as_slice(), name) else { return Err(ENOENT); };
            id
        };
        match bpffs_find_node(g.nodes.as_slice(), cino) {
            Some(cni) => match &g.nodes[cni].1 {
                BpfFsNode::Dir { children, .. } => {
                    if !children.is_empty() {
                        return Err(ENOTEMPTY);
                    }
                }
                BpfFsNode::Pin { .. } => return Err(ENOTDIR),
            },
            None => return Err(ENOENT),
        }
        if let Some(pni) = bpffs_find_node(g.nodes.as_slice(), dir) {
            if let BpfFsNode::Dir { children, .. } = &mut g.nodes[pni].1 {
                bpffs_remove_child(children, name);
            }
        }
        bpffs_remove_node(&mut g.nodes, cino);
        Ok(())
    }

    fn rename(&self, old_dir: Ino, old_name: &str, new_dir: Ino, new_name: &str) -> vfs::Result<()> {
        if old_name.is_empty()
            || str_eq(old_name, ".")
            || str_eq(old_name, "..")
            || str_contains_slash(old_name)
            || new_name.is_empty()
            || str_eq(new_name, ".")
            || str_eq(new_name, "..")
            || str_contains_slash(new_name)
        {
            return Err(EINVAL);
        }
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let src_ino = {
            let Some(oni) = bpffs_find_node(g.nodes.as_slice(), old_dir) else { return Err(ENOTDIR); };
            let BpfFsNode::Dir { children, .. } = &g.nodes[oni].1 else { return Err(ENOTDIR); };
            let Some(id) = bpffs_find_child(children.as_slice(), old_name) else { return Err(ENOENT); };
            id
        };
        let dst_ino_opt = {
            let Some(nni) = bpffs_find_node(g.nodes.as_slice(), new_dir) else { return Err(ENOTDIR); };
            let BpfFsNode::Dir { children, .. } = &g.nodes[nni].1 else { return Err(ENOTDIR); };
            bpffs_find_child(children.as_slice(), new_name)
        };
        if old_dir == new_dir && str_eq(old_name, new_name) {
            return Ok(());
        }
        let src_is_dir = match bpffs_find_node(g.nodes.as_slice(), src_ino) {
            Some(sni) => matches!(&g.nodes[sni].1, BpfFsNode::Dir { .. }),
            None => return Err(ENOENT),
        };
        if src_is_dir {
            let mut cur = new_dir;
            let mut steps: usize = 0;
            let limit = g.nodes.len();
            while cur != 1 && steps < limit
                invariant
                    0 <= steps <= limit,
                    limit <= g.nodes@.len(),
                decreases limit - steps,
            {
                if cur == src_ino {
                    return Err(EINVAL);
                }
                let Some(cni) = bpffs_find_node(g.nodes.as_slice(), cur) else { break; };
                let BpfFsNode::Dir { parent, .. } = &g.nodes[cni].1 else { break; };
                cur = *parent;
                steps += 1;
            }
            if cur == src_ino {
                return Err(EINVAL);
            }
        }
        if let Some(dst_ino) = dst_ino_opt {
            if dst_ino == src_ino {
                return Ok(());
            }
            match bpffs_find_node(g.nodes.as_slice(), dst_ino) {
                Some(dni) => match &g.nodes[dni].1 {
                    BpfFsNode::Dir { children, .. } => {
                        if !src_is_dir {
                            return Err(EISDIR);
                        }
                        if !children.is_empty() {
                            return Err(ENOTEMPTY);
                        }
                    }
                    BpfFsNode::Pin { .. } => {
                        if src_is_dir {
                            return Err(ENOTDIR);
                        }
                    }
                },
                None => return Err(ENOENT),
            }
            if let Some(nni) = bpffs_find_node(g.nodes.as_slice(), new_dir) {
                if let BpfFsNode::Dir { children, .. } = &mut g.nodes[nni].1 {
                    bpffs_remove_child(children, new_name);
                }
            }
            bpffs_remove_node(&mut g.nodes, dst_ino);
        }
        if let Some(oni) = bpffs_find_node(g.nodes.as_slice(), old_dir) {
            if let BpfFsNode::Dir { children, .. } = &mut g.nodes[oni].1 {
                bpffs_remove_child(children, old_name);
            }
        }
        if let Some(nni) = bpffs_find_node(g.nodes.as_slice(), new_dir) {
            if let BpfFsNode::Dir { children, .. } = &mut g.nodes[nni].1 {
                children.push((String::from(new_name), src_ino));
            }
        }
        if src_is_dir {
            if let Some(sni) = bpffs_find_node(g.nodes.as_slice(), src_ino) {
                if let BpfFsNode::Dir { parent, .. } = &mut g.nodes[sni].1 {
                    *parent = new_dir;
                }
            }
        }
        Ok(())
    }
    fn symlink(&self, _: Ino, _: &str, _: &str) -> vfs::Result<Ino> { Err(EACCES) }
    fn readlink(&self, _: Ino) -> vfs::Result<String> { Err(EINVAL) }
    fn link(&self, _: Ino, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        let mut g_guard = BPFFS.lock_irqsave();
        let g: &mut BpfFsTree = &mut *g_guard;
        ensure_bpffs_root_fn(g);
        let Some(ni) = bpffs_find_node(g.nodes.as_slice(), ino) else { return Err(ENOENT); };
        match &mut g.nodes[ni].1 {
            BpfFsNode::Dir { mode, uid, gid, .. } => {
                if let Some(m) = a.mode { *mode = m & 0o7777; }
                if let Some(u) = a.uid { *uid = u; }
                if let Some(gr) = a.gid { *gid = gr; }
            }
            BpfFsNode::Pin { mode, uid, gid, .. } => {
                if let Some(m) = a.mode { *mode = m & 0o7777; }
                if let Some(u) = a.uid { *uid = u; }
                if let Some(gr) = a.gid { *gid = gr; }
            }
        }
        Ok(())
    }
    fn statfs(&self) -> StatFs {
        StatFs {
            fs_type: BPF_FS_MAGIC,
            bsize: 4096,
            blocks: 0,
            bfree: 0,
            files: 0,
            ffree: 0,
            namelen: 255,
        }
    }
}

} // verus!
