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
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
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
    validate_map_create, BpfInsn, BpfMapMeta, BPF_ALU, BPF_ALU64, BPF_ANY, BPF_ATOMIC,
    BPF_ATOMIC_CMPXCHG, BPF_ATOMIC_FETCH, BPF_ATOMIC_XCHG, BPF_BTF_GET_FD_BY_ID, BPF_BTF_LOAD,
    BPF_CALL, BPF_CGROUP_DEVICE, BPF_CGROUP_INET4_BIND, BPF_CGROUP_INET4_CONNECT,
    BPF_CGROUP_INET6_BIND, BPF_CGROUP_INET6_CONNECT, BPF_CGROUP_INET_EGRESS,
    BPF_CGROUP_INET_INGRESS, BPF_CGROUP_INET_SOCK_CREATE, BPF_CGROUP_SOCK_OPS,
    BPF_CGROUP_UDP4_RECVMSG, BPF_CGROUP_UDP4_SENDMSG, BPF_CGROUP_UDP6_RECVMSG,
    BPF_CGROUP_UDP6_SENDMSG, BPF_ENABLE_STATS, BPF_END, BPF_EXIST,
    BPF_EXIT, BPF_FS_MAGIC, BPF_FUNC_GET_CURRENT_CGROUP_ID, BPF_FUNC_GET_CURRENT_COMM,
    BPF_FUNC_GET_CURRENT_PID_TGID, BPF_FUNC_GET_CURRENT_TASK, BPF_FUNC_GET_CURRENT_UID_GID,
    BPF_FUNC_GET_NUMA_NODE_ID, BPF_FUNC_GET_PRANDOM_U32, BPF_FUNC_GET_SMP_PROCESSOR_ID,
    BPF_FUNC_JIFFIES64, BPF_FUNC_KTIME_GET_BOOT_NS, BPF_FUNC_KTIME_GET_COARSE_NS,
    BPF_FUNC_KTIME_GET_NS, BPF_FUNC_MAP_DELETE_ELEM, BPF_FUNC_MAP_LOOKUP_ELEM,
    BPF_FUNC_MAP_UPDATE_ELEM, BPF_FUNC_MSG_APPLY_BYTES, BPF_FUNC_MSG_CORK_BYTES,
    BPF_FUNC_MSG_REDIRECT_HASH, BPF_FUNC_MSG_REDIRECT_MAP, BPF_FUNC_PERF_EVENT_OUTPUT,
    BPF_FUNC_PROBE_READ, BPF_FUNC_PROBE_READ_KERNEL, BPF_FUNC_PROBE_READ_KERNEL_STR,
    BPF_FUNC_PROBE_READ_STR, BPF_FUNC_PROBE_READ_USER, BPF_FUNC_PROBE_READ_USER_STR,
    BPF_FUNC_RINGBUF_DISCARD, BPF_FUNC_RINGBUF_OUTPUT, BPF_FUNC_RINGBUF_QUERY,
    BPF_FUNC_RINGBUF_RESERVE, BPF_FUNC_RINGBUF_SUBMIT, BPF_FUNC_SEND_SIGNAL,
    BPF_FUNC_SEND_SIGNAL_THREAD, BPF_FUNC_SKB_LOAD_BYTES, BPF_FUNC_SKB_LOAD_BYTES_RELATIVE,
    BPF_FUNC_SKB_STORE_BYTES, BPF_FUNC_SK_REDIRECT_HASH, BPF_FUNC_SK_REDIRECT_MAP,
    BPF_FUNC_TAIL_CALL, BPF_FUNC_TRACE_PRINTK, BPF_IND, BPF_JA, BPF_JMP, BPF_JMP32, BPF_LD,
    BPF_LDX, BPF_LINK_CREATE, BPF_LINK_UPDATE, BPF_MAP_CREATE, BPF_MAP_DELETE_ELEM,
    BPF_MAP_GET_FD_BY_ID, BPF_MAP_GET_NEXT_ID, BPF_MAP_GET_NEXT_KEY, BPF_MAP_LOOKUP_ELEM,
    BPF_MAP_TYPE_ARRAY, BPF_MAP_TYPE_HASH, BPF_MAP_TYPE_LPM_TRIE, BPF_MAP_TYPE_LRU_HASH,
    BPF_MAP_TYPE_LRU_PERCPU_HASH, BPF_MAP_TYPE_PERCPU_ARRAY, BPF_MAP_TYPE_PERCPU_HASH,
    BPF_MAP_TYPE_PERF_EVENT_ARRAY, BPF_MAP_TYPE_PROG_ARRAY, BPF_MAP_TYPE_RINGBUF,
    BPF_MAP_TYPE_SOCKHASH, BPF_MAP_TYPE_SOCKMAP, BPF_MAP_UPDATE_ELEM, BPF_MEMSX, BPF_MOV,
    BPF_NOEXIST, BPF_OBJ_GET, BPF_OBJ_GET_INFO_BY_FD, BPF_OBJ_PIN, BPF_PERF_EVENT,
    BPF_PROG_ATTACH, BPF_PROG_DETACH, BPF_PROG_GET_FD_BY_ID, BPF_PROG_GET_NEXT_ID, BPF_PROG_LOAD,
    BPF_PROG_QUERY, BPF_PROG_TEST_RUN, BPF_PROG_TYPE_CGROUP_SKB, BPF_PROG_TYPE_KPROBE,
    BPF_PROG_TYPE_SK_SKB, BPF_PROG_TYPE_SOCKET_FILTER, BPF_PROG_TYPE_TRACEPOINT, BPF_PSEUDO_CALL,
    BPF_PSEUDO_MAP_FD, BPF_PSEUDO_MAP_VALUE, BPF_SK_MSG_VERDICT, BPF_SK_SKB_STREAM_PARSER,
    BPF_SK_SKB_STREAM_VERDICT, BPF_ST, BPF_STX, MAX_BPF_ARRAY_BYTES, MAX_BPF_ENTRIES,
    MAX_BPF_INSNS, MAX_BPF_KEY_SIZE, MAX_BPF_STACK, MAX_BPF_VALUE_SIZE,
};
#[cfg(verus_keep_ghost)]
pub use image_sec::bpf::{lemma_max_bpf_stack_aligned, MAX_BPF_REGS};


pub use image_bpf::bpf::*;

verus! {

/// Controlled via `/proc/sys/kernel/unprivileged_bpf_disabled`.
pub exec static UNPRIVILEGED_BPF_DISABLED: AtomicU32Cell = AtomicU32Cell::new(2);

#[allow(dead_code)]

pub const BPF_JIT_VA_BASE: u64 = 0xffff_0600_0000_0000;
pub const BPF_JIT_VA_LIMIT: u64 = 0xffff_0700_0000_0000;
exec static BPF_JIT_VA_NEXT: sync::hooks::AtomicU64Cell =
    sync::hooks::AtomicU64Cell::new(BPF_JIT_VA_BASE);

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

fn map_jit_rx_zone(z: &mut mm::buddy::Zone, rx_va: u64, pa: u64, map_bytes: u64) -> (ok: bool)
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let mut pt = crate::highmap::kernel_tables();
    pt.map(z, rx_va, pa, map_bytes, crate::highmap::kernel_bti_text_attrs())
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
    let order = jit_calc_order(bytes)?;
    let rw_base = crate::memory::alloc_pages(order)?;
    if rw_base > u64::MAX - (bytes as u64) {
        crate::memory::free_pages(rw_base, order);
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
            crate::memory::free_pages(rw_base, order);
            return None;
        }
    };
    let map_bytes = (((bytes + 4095) / 4096) * 4096) as u64;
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
    // Reserve map_bytes + 4KB unmapped guard page from dedicated W^X JIT VA slice.
    let rx_va = BPF_JIT_VA_NEXT.fetch_add(map_bytes + 4096u64);
    if rx_va > u64::MAX - (map_bytes + 4096u64) || rx_va + map_bytes + 4096u64 > BPF_JIT_VA_LIMIT {
        crate::memory::free_pages(rw_base, order);
        return None;
    }
    crate::highmap::flush_icache_range(rw_base, bytes);
    let mapped = crate::memory::with_zone!(|z| map_jit_rx_zone(z, rx_va, pa, map_bytes));
    if !mapped {
        crate::memory::free_pages(rw_base, order);
        return None;
    }
    crate::sysreg::dsb_ish();
    crate::sysreg::isb();
    crate::highmap::flush_icache_range(rx_va, bytes);
    Some(JitImage { base: rx_va, rw_base, order, len: bytes, map_bytes })
}

fn unmap_jit_rx_zone(z: &mut mm::buddy::Zone, base: u64, map_bytes: u64)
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
        let _ = pt.unmap_page(z, base.wrapping_add(off));
        off = if map_bytes - off >= 4096u64 { off + 4096u64 } else { map_bytes };
    }
}

impl JitImage {
    fn cleanup(&mut self) {
        if self.rw_base != 0 {
            crate::memory::with_zone!(|z| unmap_jit_rx_zone(z, self.base, self.map_bytes));
            crate::highmap::tlbi_vmalle1is();
            crate::memory::free_pages(self.rw_base, self.order);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for JitImage {
    fn drop(&mut self) {
        self.cleanup();
    }
}

pub fn jit_emit(insns: &[BpfInsn]) -> (res: Option<JitImage>)
    ensures
        res.is_some() ==> spec_jit_image_sound(res.unwrap()),
{
    let code = jit_encode(insns)?;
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

fn jit_compile(insns: &[BpfInsn]) -> (res: Option<JitImage>)
    ensures
        res.is_some() ==> spec_jit_image_sound(res.unwrap()),
{
    jit_emit(insns)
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
/// Attached kprobe/uprobe/tracepoint/perf programs: `(attach_kind, target_id, Vec<prog_id>)`.
exec static TRACE_ATTACH: SpinLock<Vec<(u32, u64, Vec<u32>)>> =
    SpinLock::new(&ATTACH_CLASS, Vec::new());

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
    Dir { parent: Ino, children: Vec<(String, Ino)> },
    Pin { obj: BpfAnon },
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
    pub(crate) rb_hub: Option<PollHub>,
    pub(crate) sock_progs: SpinLock<[Option<u32>; 3]>,
    pub(crate) storage: SpinLock<MapStorage>,
}

impl BpfMap {
    /// Unified map operation: `op = 0` lookup, `1` update, `2` delete.
    fn op(&self, kind: u8, key: &[u8], val: &[u8], flags: u64, cpu_opt: Option<usize>) -> Result<Vec<u8>, i32> {
        let p_cpus = crate::smp::possible();
        let ncpus = max_usize(p_cpus, 1);
        let stride = percpu_stride(self.value_size);
        let vsz = self.value_size as usize;
        let max_e = self.max_entries as usize;

        if kind == 1 {
            if flags > BPF_EXIST {
                return Err(EINVAL);
            }
        }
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
                if idx < a.len() { Ok(vec_from_slice(a[idx].as_slice())) } else { Err(ENOENT) }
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
                if (flags == BPF_NOEXIST && ex.is_some()) || (flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                match ex {
                    Some(i) => {
                        m[i].1 = vec_from_slice(&val[..vsz]);
                    }
                    None => {
                        if m.len() >= max_e { return Err(E2BIG); }
                        m.push((vec_from_slice(key), vec_from_slice(&val[..vsz])));
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::LruHash { map, seq }) => {
                if val.len() < vsz { return Err(EINVAL); }
                *seq = seq.wrapping_add(1);
                let ex = kv_find(map.as_slice(), key);
                if (flags == BPF_NOEXIST && ex.is_some()) || (flags == BPF_EXIST && ex.is_none()) {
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
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::PerCpuHash(m)) => {
                let ex = kv_find(m.as_slice(), key);
                if (flags == BPF_NOEXIST && ex.is_some()) || (flags == BPF_EXIST && ex.is_none()) {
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
                        }
                    }
                } else {
                    if ex.is_none() && m.len() >= max_e { return Err(E2BIG); }
                    let per = split_percpu_val(val, stride, vsz, ncpus);
                    match ex {
                        Some(i) => m[i].1 = per,
                        None => m.push((vec_from_slice(key), per)),
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::LruPerCpuHash { map, seq }) => {
                *seq = seq.wrapping_add(1);
                let ex = kv_find(map.as_slice(), key);
                if (flags == BPF_NOEXIST && ex.is_some()) || (flags == BPF_EXIST && ex.is_none()) {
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
                Ok(Vec::new())
            }
            (1, MapStorage::Array(a)) => {
                if flags == BPF_NOEXIST { return Err(EEXIST); }
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(E2BIG); }
                let src = match special_val {
                    Some(ref sv) => sv.as_slice(),
                    None => val,
                };
                if src.len() < vsz || a[idx].len() < vsz { return Err(EINVAL); }
                slice_copy(&mut a[idx], 0, src, 0, vsz);
                Ok(Vec::new())
            }
            (1, MapStorage::PerCpuArray(a)) => {
                if flags == BPF_NOEXIST { return Err(EEXIST); }
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(E2BIG); }
                if let Some(c) = cpu_opt {
                    if val.len() < vsz { return Err(EINVAL); }
                    write_percpu_cpu(&mut a[idx], c, val, vsz);
                } else {
                    write_percpu_all(&mut a[idx], val, stride, vsz, ncpus);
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
                        if flags == BPF_NOEXIST { return Err(EEXIST); }
                        entries[fi].2 = vec_from_slice(&val[..vsz]);
                    }
                    None => {
                        if flags == BPF_EXIST { return Err(ENOENT); }
                        if entries.len() >= max_e { return Err(E2BIG); }
                        entries.push((plen, vec_from_slice(key), vec_from_slice(&val[..vsz])));
                    }
                }
                Ok(Vec::new())
            }
            (1, MapStorage::SockMap(a)) => {
                let idx = g32(key, 0) as usize;
                if idx >= a.len() { return Err(E2BIG); }
                let occ = a[idx].is_some();
                if (flags == BPF_NOEXIST && occ) || (flags == BPF_EXIST && !occ) {
                    return Err(if occ { EEXIST } else { ENOENT });
                }
                let Some(cookie) = sock_cookie_opt else { return Err(EBADF); };
                a[idx] = Some(SockSlot { cookie, _meta: 0 });
                Ok(Vec::new())
            }
            (1, MapStorage::SockHash(m)) => {
                let ex = kv_find(m.as_slice(), key);
                if (flags == BPF_NOEXIST && ex.is_some()) || (flags == BPF_EXIST && ex.is_none()) {
                    return Err(if ex.is_some() { EEXIST } else { ENOENT });
                }
                let Some(cookie) = sock_cookie_opt else { return Err(EBADF); };
                match ex {
                    Some(i) => m[i].1 = SockSlot { cookie, _meta: 0 },
                    None => {
                        if m.len() >= max_e { return Err(E2BIG); }
                        m.push((vec_from_slice(key), SockSlot { cookie, _meta: 0 }));
                    }
                }
                Ok(Vec::new())
            }

            (2, MapStorage::Hash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                m.remove(i);
                Ok(Vec::new())
            }
            (2, MapStorage::LruHash { map, .. }) => {
                let Some(i) = kv_find(map.as_slice(), key) else { return Err(ENOENT); };
                map.remove(i);
                Ok(Vec::new())
            }
            (2, MapStorage::PerCpuHash(m)) => {
                let Some(i) = kv_find(m.as_slice(), key) else { return Err(ENOENT); };
                m.remove(i);
                Ok(Vec::new())
            }
            (2, MapStorage::LruPerCpuHash { map, .. }) => {
                let Some(i) = kv_find(map.as_slice(), key) else { return Err(ENOENT); };
                map.remove(i);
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
    let g = map.storage.lock_irqsave();
    let st: &MapStorage = &*g;
    let MapStorage::Ringbuf(rb) = st else { return Err(ENODEV); };
    let start_pg = (off / 4096) as usize;
    let nr_pg = (len / 4096) as usize;
    let total = rb.frames.len();
    if start_pg > total || nr_pg > total - start_pg {
        return Err(EINVAL);
    }
    Ok(("[bpf-ringbuf]", Arc::clone(&rb.frames), start_pg))
}

// ---- eBPF Program Registry, Verifier Driver, Interpreter & JIT Runtime -----------------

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

pub fn run_prog(prog: &BpfProg, data: &[u8]) -> u64 {
    if prog.prog_type == BPF_PROG_TYPE_SOCKET_FILTER
        || prog.prog_type == BPF_PROG_TYPE_SK_SKB
        || prog.prog_type == BPF_PROG_TYPE_CGROUP_SKB
    {
        let mut skb = vec_zeroed(256);
        let mut pkt = vec_from_slice(data);
        #[verifier::truncate]
        let plen32 = pkt.len() as u32;
        p32(&mut skb, 0, plen32);
        let (_, dbase) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut pkt, &[]);
        p64(&mut skb, 76, dbase);
        p64(&mut skb, 80, sat_add_u64(dbase, pkt.len() as u64));
        let res = match eval_prog_with_pkt(prog, &mut skb, &mut pkt, 0) {
            (Ok(v), _) => v,
            (Err(_), _) => 0,
        };
        vfs::vops::drop_val(pkt);
        res
    } else {
        let mut scratch = vec_from_slice(data);
        let mut empty_pkt: [u8; 0] = [];
        match eval_prog_with_pkt(prog, &mut scratch, &mut empty_pkt, 0) {
            (Ok(v), _) => v,
            (Err(_), _) => 0,
        }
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
    prog_maps: Vec<(usize, Arc<BpfMap>)>,
    stack_base: u64,
    stack_top: u64,
    ctx_base: u64,
    ctx_end: u64,
    pkt_base: u64,
    pkt_end: u64,
    map_bufs: Vec<(Arc<BpfMap>, Vec<u8>, Vec<u8>, u64)>,
    rb_resvs: Vec<(Arc<BpfMap>, Vec<u8>, u64)>,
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
            let rt = &g[i].1;
            if in_mem_region(addr, sz, rt.stack_base, rt.stack_top)
                || in_mem_region(addr, sz, rt.ctx_base, rt.ctx_end)
                || (rt.pkt_base != 0 && in_mem_region(addr, sz, rt.pkt_base, rt.pkt_end))
            {
                return true;
            }
            let mut j: usize = 0;
            while j < rt.map_bufs.len()
                invariant
                    i < g@.len(),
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
                    i < g@.len(),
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
            return false;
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
            let Some(m) = rt_find_map(rt_id, r1) else { return 0; };
            let Ok(key) = verified_mem_rw(r2, m.key_size as usize, rt_id, None, None) else { return 0; };
            {
                let g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
                let g = &*g_lock;
                let mut i: usize = 0;
                while i < g.len()
                    invariant
                        0 <= i <= g@.len(),
                    decreases g@.len() - i,
                {
                    if g[i].0 == rt_id {
                        let mbufs = &g[i].1.map_bufs;
                        let mut j: usize = 0;
                        while j < mbufs.len()
                            invariant
                                i < g@.len(),
                                0 <= j <= mbufs@.len(),
                            decreases mbufs@.len() - j,
                        {
                            if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), key.as_slice()) {
                                return mbufs[j].3;
                            }
                            j += 1;
                        }
                        break;
                    }
                    i += 1;
                }
            }
            let Ok(v) = m.op(0, &key, &[], 0, Some(cpu)) else { return 0; };
            if v.is_empty() {
                return 0;
            }
            let (ptr, _) = arch_exec_op(ArchExecOp::BpfSlicePtr, 0, 0, 0, &mut [], &v);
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
                        let mbufs = &mut g[i].1.map_bufs;
                        let mut j: usize = 0;
                        while j < mbufs.len()
                            invariant
                                0 <= j <= mbufs@.len(),
                            decreases mbufs@.len() - j,
                        {
                            if mbufs[j].0.id == m.id && bytes_eq(mbufs[j].1.as_slice(), key.as_slice()) {
                                mbufs.remove(j);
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
            if pbase == 0 { return bpf_neg_err(EFAULT); }
            let off = r2 as usize;
            let len = r4 as usize;
            let src = sat_add_u64(pbase, off as u64);
            let Ok(data) = verified_mem_rw(src, len, rt_id, None, None) else { return bpf_neg_err(EFAULT); };
            let _ = verified_mem_rw(r3, len, rt_id, None, Some(&data));
            0
        }
        BPF_FUNC_SKB_STORE_BYTES => {
            let pbase = rt_pkt_base(rt_id);
            if pbase == 0 { return bpf_neg_err(EFAULT); }
            let off = r2 as usize;
            let len = r4 as usize;
            let Ok(data) = verified_mem_rw(r3, len, rt_id, None, None) else { return bpf_neg_err(EFAULT); };
            let dst = sat_add_u64(pbase, off as u64);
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

#[verifier::exec_allows_no_decreases_clause]
fn eval_prog_with_pkt(
    prog: &BpfProg,
    ctx: &mut [u8],
    pkt: &mut [u8],
    tail_depth: u32,
) -> (Result<u64, i32>, SockMapDecision) {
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
            return (Ok(ret), d);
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

    let mut rt_maps = Vec::with_capacity(prog.maps.len());
    let mut mi: usize = 0;
    while mi < prog.maps.len()
        invariant
            0 <= mi <= prog.maps@.len(),
        decreases prog.maps@.len() - mi,
    {
        rt_maps.push((prog.maps[mi].0, Arc::clone(&prog.maps[mi].1)));
        mi += 1;
    }

    let rt_id = NEXT_RT_ID.fetch_add(1);
    {
        let mut g = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
        g.push((
            rt_id,
            JitRtState {
                prog_maps: rt_maps,
                stack_base,
                stack_top,
                ctx_base,
                ctx_end,
                pkt_base,
                pkt_end,
                map_bufs: Vec::new(),
                rb_resvs: Vec::new(),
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
        let mut call_frames: Vec<(usize, [u64; 5])> = Vec::new();
        let mut pc: usize = 0;
        let mut budget: usize = 1_000_000;
        let mut ires: Result<u64, i32> = Ok(0);

        if prog.insns.len() > MAX_BPF_INSNS {
            ires = Err(EINVAL);
        } else {
            'vm: while pc < prog.insns.len() && budget > 0
                invariant
                    0 <= budget <= 1_000_000,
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
                        let bytes = match verified_mem_rw(addr, sz, rt_id, None, None) {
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
                        let raw = match sz {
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
                        if pkt_base == 0 {
                            ires = Err(EFAULT);
                            break 'vm;
                        }
                        let bytes = match verified_mem_rw(sat_add_u64(pkt_base, off), sz, rt_id, None, None) {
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
                                                let (cbase, cend) = rt_ctx_bounds(rt_id);
                                                let clen = sat_sub_u64(cend, cbase) as usize;
                                                if let Ok(mut ccopy) = verified_mem_rw(cbase, clen, rt_id, None, None) {
                                                    let mut empty_pkt: [u8; 0] = [];
                                                    let (tr, _) = eval_prog_with_pkt(&tp, &mut ccopy, &mut empty_pkt, tail_depth + 1);
                                                    ires = tr;
                                                    tailed = true;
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
        }
        let _ = interp_stack.len();
        ires
    };

    let (mut d, drained_bufs) = {
        let mut g_lock = BPF_RTS[bpf_rt_bucket(rt_id)].lock_irqsave();
        let g = &mut *g_lock;
        let mut dec = SOCKMAP_PASS;
        let mut bufs: Vec<(Arc<BpfMap>, Vec<u8>, Vec<u8>)> = Vec::new();
        let mut i: usize = 0;
        while i < g.len()
            invariant
                0 <= i <= g@.len(),
            decreases g@.len() - i,
        {
            if g[i].0 == rt_id {
                dec = g[i].1.decision;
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
        (dec, bufs)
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
    (res, d)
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
    g.nodes.push((1, BpfFsNode::Dir { parent: 1, children: Vec::new() }));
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
        Ok(())
    }
}

pub fn run_cgroup_bpf_hook(cgroup_id: u64, attach_type: u32, ctx: &mut [u8]) -> Result<u32, i32> {
    if attach_type < 64 && (CGROUP_BPF_MASK.load_relaxed() & (1u64 << (attach_type as u64))) == 0 {
        return Ok(1);
    }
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
    if prog_ids.is_empty() {
        return Ok(1);
    }
    let mut final_allow: u32 = 1;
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
            let (r, _) = eval_prog_with_pkt(&p, ctx, &mut empty_pkt, 0);
            let raw_v = r?;
            #[verifier::truncate]
            let v = raw_v as u32;
            if (v & 1) == 0 {
                final_allow = 0;
                break;
            }
        }
        i += 1;
    }
    Ok(final_allow)
}

pub fn attach_trace_prog(attach_kind: u32, target_id: u64, prog_id: u32) -> Result<(), i32> {
    bpf_set_attach(true, BPF_LINK_TYPE_TRACING, target_id, false, attach_kind, prog_id, 0)
}

pub fn run_trace_bpf_hooks(attach_kind: u32, target_id: u64, ctx: &mut [u8]) {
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
    p64(&mut skb, 76, pbase);
    p64(&mut skb, 80, sat_add_u64(pbase, pkt.len() as u64));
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
            let map_flags = g32(&attr, 16);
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
                BPF_MAP_TYPE_HASH | BPF_MAP_TYPE_LRU_HASH | BPF_MAP_TYPE_PERCPU_HASH | BPF_MAP_TYPE_LRU_PERCPU_HASH => {
                    if key_size == 0 || key_size > MAX_BPF_KEY_SIZE || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
                        return Err(EINVAL);
                    }
                    match map_type {
                        BPF_MAP_TYPE_HASH => MapStorage::Hash(Vec::new()),
                        BPF_MAP_TYPE_LRU_HASH => MapStorage::LruHash { map: Vec::new(), seq: 0 },
                        BPF_MAP_TYPE_PERCPU_HASH => MapStorage::PerCpuHash(Vec::new()),
                        _ => MapStorage::LruPerCpuHash { map: Vec::new(), seq: 0 },
                    }
                }
                BPF_MAP_TYPE_ARRAY | BPF_MAP_TYPE_PERCPU_ARRAY | BPF_MAP_TYPE_PROG_ARRAY | BPF_MAP_TYPE_PERF_EVENT_ARRAY => {
                    if key_size != 4 || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
                        return Err(EINVAL);
                    }
                    if (map_type == BPF_MAP_TYPE_PROG_ARRAY || map_type == BPF_MAP_TYPE_PERF_EVENT_ARRAY) && value_size != 4 {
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
                rb_hub,
                sock_progs: SpinLock::new(&MAP_DATA_CLASS, [None, None, None]),
                storage: SpinLock::new(&MAP_DATA_CLASS, storage),
            });
            {
                let mut gm = BPF_MAPS.lock_irqsave();
                reg_insert_u32(&mut gm, id, Arc::clone(&map));
            }
            install_anon(AnonHandle::Bpf(Arc::new(BpfAnon::Map(map))), process::O_CLOEXEC)
        }
        BPF_MAP_LOOKUP_ELEM | BPF_MAP_UPDATE_ELEM | BPF_MAP_DELETE_ELEM | BPF_MAP_GET_NEXT_KEY => {
            #[verifier::truncate]
            let fd = g32(&attr, 0) as i32;
            let (m_id, m_type, m_ksz, m_vsz, m_max) = {
                let f = file(fd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(m) = a.as_bpf_map() else { return Err(EBADF); };
                (m.id, m.map_type, m.key_size, m.value_size, m.max_entries)
            };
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
            match cmd {
                BPF_MAP_LOOKUP_ELEM => {
                    let v = m_arc.op(0, &key, &[], 0, None)?;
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
            let mut idx_i: usize = 0;
            while idx_i < insns.len()
                invariant
                    0 <= idx_i <= insns@.len(),
                    insns@.len() <= MAX_BPF_INSNS,
                    is_ld_imm_hi@.len() == insns@.len(),
                    pc_to_map@.len() == insns@.len(),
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
                        let idx = maps.len();
                        map_metas.push(BpfMapMeta {
                            map_type: arc.map_type,
                            key_size: arc.key_size,
                            value_size: arc.value_size,
                            max_entries: meta_me,
                        });
                        if !vec_contains_u32(&bound_maps, arc.id) {
                            bound_maps.push(arc.id);
                        }
                        maps.push((idx_i, arc));
                        pc_to_map[idx_i] = idx;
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
            let verified_insns = match verify_program_core(&insns, &is_ld_imm_hi, &pc_to_map, &map_metas, prog_type, &mut log_bytes) {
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
            let mut uses_helpers = false;
            let mut hi: usize = 0;
            while hi < insns.len()
                invariant 0 <= hi <= insns@.len(),
                decreases insns@.len() - hi,
            {
                let c = insns[hi].code;
                if c == 0x85 || c == 0x18 {
                    uses_helpers = true;
                    break;
                }
                hi += 1;
            }
            let jit = jit_compile(&insns);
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
                    g.nodes.push((ino, BpfFsNode::Pin { obj }));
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
            let (target_id, is_map) = resolve_bpf_target(tfd, attach_type)?;
            let prog = prog_from_fd(pfd)?;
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
                    if let Some(words) = jit_encode(&p.insns) {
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
            let (target_id, is_map) = resolve_bpf_target(target_fd, attach_type)?;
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
            let (old_pid, lt, tid, at) = {
                let f = file(lfd)?;
                let process::Kind::Anon(a) = &f.kind else { return Err(EBADF); };
                let Some(BpfAnon::Link(link)) = a.as_bpf_aux() else { return Err(EBADF); };
                let lr = link.get();
                let old = lr.prog_id.swap(new_prog.id);
                (old, lr.link_type, lr.target_id, lr.attach_type)
            };
            let _ = bpf_set_attach(false, lt, tid, false, at, old_pid, 0);
            bpf_set_attach(true, lt, tid, false, at, new_prog.id, 0)?;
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
        let BpfFsNode::Dir { parent, children } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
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
            BpfFsNode::Dir { children, .. } => {
                #[verifier::truncate]
                let nl = (2usize.saturating_add(children.len())) as u32;
                Ok(Attr {
                    ino,
                    mode: S_IFDIR | 0o755,
                    nlink: nl,
                    uid: 0,
                    gid: 0,
                    rdev: 0,
                    size: 0,
                    blocks: 0,
                    blksize: 4096,
                    atime: 0,
                    mtime: 0,
                    ctime: 0,
                })
            }
            BpfFsNode::Pin { .. } => Ok(Attr {
                ino,
                mode: S_IFREG | 0o600,
                nlink: 1,
                uid: 0,
                gid: 0,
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
        let BpfFsNode::Dir { parent, children } = &g.nodes[ni].1 else { return Err(ENOTDIR); };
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

    fn mkdir(&self, dir: Ino, name: &str, _mode: u32) -> vfs::Result<Ino> {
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
        g.nodes.push((ino, BpfFsNode::Dir { parent: dir, children: Vec::new() }));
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

    fn rename(&self, _: Ino, _: &str, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    fn symlink(&self, _: Ino, _: &str, _: &str) -> vfs::Result<Ino> { Err(EACCES) }
    fn readlink(&self, _: Ino) -> vfs::Result<String> { Err(EINVAL) }
    fn link(&self, _: Ino, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    fn setattr(&self, _: Ino, _: &SetAttr) -> vfs::Result<()> { Err(EACCES) }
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
