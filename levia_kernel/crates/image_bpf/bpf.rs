// SPDX-License-Identifier: Apache-2.0
//! Verified eBPF verifier path analyzer, BTF/map validators, bytecode interpreter, and AArch64 JIT core.
extern crate alloc;
use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_sec::bpf::{
    BPF_ABS,
    BPF_ADD,
    BPF_ALU,
    BPF_ALU64,
    BPF_AND,
    BPF_ARSH,
    BPF_ATOMIC,
    BPF_ATOMIC_CMPXCHG,
    BPF_ATOMIC_FETCH,
    BPF_ATOMIC_XCHG,
    BPF_CALL,
    BPF_DIV,
    BPF_END,
    BPF_EXIT,
    BPF_FUNC_CLONE_REDIRECT,
    BPF_FUNC_CSUM_DIFF,
    BPF_FUNC_CSUM_UPDATE,
    BPF_FUNC_CURRENT_TASK_UNDER_CGROUP,
    BPF_FUNC_FIB_LOOKUP,
    BPF_FUNC_FOR_EACH_MAP_ELEM,
    BPF_FUNC_GETSOCKOPT,
    BPF_FUNC_GET_ATTACH_COOKIE,
    BPF_FUNC_GET_CGROUP_CLASSID,
    BPF_FUNC_GET_CURRENT_CGROUP_ID,
    BPF_FUNC_GET_CURRENT_COMM,
    BPF_FUNC_GET_CURRENT_PID_TGID,
    BPF_FUNC_GET_CURRENT_TASK,
    BPF_FUNC_GET_CURRENT_UID_GID,
    BPF_FUNC_GET_FUNC_IP,
    BPF_FUNC_GET_HASH_RECALC,
    BPF_FUNC_GET_NUMA_NODE_ID,
    BPF_FUNC_GET_PRANDOM_U32,
    BPF_FUNC_GET_RETVAL,
    BPF_FUNC_GET_SMP_PROCESSOR_ID,
    BPF_FUNC_GET_SOCKET_COOKIE,
    BPF_FUNC_GET_SOCKET_UID,
    BPF_FUNC_GET_STACK,
    BPF_FUNC_GET_STACKID,
    BPF_FUNC_JIFFIES64,
    BPF_FUNC_KTIME_GET_BOOT_NS,
    BPF_FUNC_KTIME_GET_COARSE_NS,
    BPF_FUNC_KTIME_GET_NS,
    BPF_FUNC_L3_CSUM_REPLACE,
    BPF_FUNC_L4_CSUM_REPLACE,
    BPF_FUNC_LOAD_HDR_OPT,
    BPF_FUNC_MAP_DELETE_ELEM,
    BPF_FUNC_MAP_LOOKUP_ELEM,
    BPF_FUNC_MAP_UPDATE_ELEM,
    BPF_FUNC_MSG_APPLY_BYTES,
    BPF_FUNC_MSG_CORK_BYTES,
    BPF_FUNC_MSG_PULL_DATA,
    BPF_FUNC_MSG_REDIRECT_HASH,
    BPF_FUNC_MSG_REDIRECT_MAP,
    BPF_FUNC_PERF_EVENT_OUTPUT,
    BPF_FUNC_PERF_EVENT_READ,
    BPF_FUNC_PROBE_READ,
    BPF_FUNC_PROBE_READ_KERNEL,
    BPF_FUNC_PROBE_READ_KERNEL_STR,
    BPF_FUNC_PROBE_READ_STR,
    BPF_FUNC_PROBE_READ_USER,
    BPF_FUNC_PROBE_READ_USER_STR,
    BPF_FUNC_REDIRECT,
    BPF_FUNC_REDIRECT_MAP,
    BPF_FUNC_RINGBUF_DISCARD,
    BPF_FUNC_RINGBUF_OUTPUT,
    BPF_FUNC_RINGBUF_QUERY,
    BPF_FUNC_RINGBUF_RESERVE,
    BPF_FUNC_RINGBUF_SUBMIT,
    BPF_FUNC_SEND_SIGNAL,
    BPF_FUNC_SEND_SIGNAL_THREAD,
    BPF_FUNC_SETSOCKOPT,
    BPF_FUNC_SET_RETVAL,
    BPF_FUNC_SKB_ADJUST_ROOM,
    BPF_FUNC_SKB_ANCESTOR_CGROUP_ID,
    BPF_FUNC_SKB_CGROUP_ID,
    BPF_FUNC_SKB_CHANGE_HEAD,
    BPF_FUNC_SKB_CHANGE_PROTO,
    BPF_FUNC_SKB_LOAD_BYTES,
    BPF_FUNC_SKB_LOAD_BYTES_RELATIVE,
    BPF_FUNC_SKB_PULL_DATA,
    BPF_FUNC_SKB_STORE_BYTES,
    BPF_FUNC_SKB_UNDER_CGROUP,
    BPF_FUNC_SKB_VLAN_POP,
    BPF_FUNC_SKB_VLAN_PUSH,
    BPF_FUNC_SOCK_OPS_CB_FLAGS_SET,
    BPF_FUNC_SOCK_HASH_UPDATE,
    BPF_FUNC_SOCK_MAP_UPDATE,
    BPF_FUNC_SK_FULLSOCK,
    BPF_FUNC_SK_LOOKUP_TCP,
    BPF_FUNC_SK_LOOKUP_UDP,
    BPF_FUNC_SK_REDIRECT_HASH,
    BPF_FUNC_SK_REDIRECT_MAP,
    BPF_FUNC_SK_RELEASE,
    BPF_FUNC_SK_STORAGE_GET,
    BPF_FUNC_SNPRINTF,
    BPF_FUNC_STORE_HDR_OPT,
    BPF_FUNC_TAIL_CALL,
    BPF_FUNC_TRACE_PRINTK,
    BPF_FUNC_XDP_ADJUST_HEAD,
    BPF_FUNC_XDP_ADJUST_META,
    BPF_FUNC_XDP_ADJUST_TAIL,
    BPF_IND,
    BPF_JA,
    BPF_JEQ,
    BPF_JGE,
    BPF_JGT,
    BPF_JLE,
    BPF_JLT,
    BPF_JMP,
    BPF_JMP32,
    BPF_JNE,
    BPF_JSET,
    BPF_JSGE,
    BPF_JSGT,
    BPF_JSLE,
    BPF_JSLT,
    BPF_LD,
    BPF_LDX,
    BPF_LSH,
    BPF_MAP_TYPE_PERF_EVENT_ARRAY,
    BPF_MAP_TYPE_PROG_ARRAY,
    BPF_MAP_TYPE_RINGBUF,
    BPF_MAP_TYPE_SOCKHASH,
    BPF_MAP_TYPE_SOCKMAP,
    BPF_MEM,
    BPF_MEMSX,
    BPF_MOD,
    BPF_MOV,
    BPF_MUL,
    BPF_NEG,
    BPF_OR,
    BPF_PROG_TYPE_CGROUP_DEVICE,
    BPF_PROG_TYPE_CGROUP_SKB,
    BPF_PROG_TYPE_CGROUP_SOCK,
    BPF_PROG_TYPE_CGROUP_SOCKOPT,
    BPF_PROG_TYPE_CGROUP_SOCK_ADDR,
    BPF_PROG_TYPE_KPROBE,
    BPF_PROG_TYPE_LWT_IN,
    BPF_PROG_TYPE_PERF_EVENT,
    BPF_PROG_TYPE_RAW_TRACEPOINT,
    BPF_PROG_TYPE_SCHED_ACT,
    BPF_PROG_TYPE_SCHED_CLS,
    BPF_PROG_TYPE_SK_MSG,
    BPF_PROG_TYPE_SK_SKB,
    BPF_PROG_TYPE_SOCKET_FILTER,
    BPF_PROG_TYPE_SOCK_OPS,
    BPF_PROG_TYPE_TRACEPOINT,
    BPF_PROG_TYPE_XDP,
    BPF_PSEUDO_CALL,
    BPF_PSEUDO_FUNC,
    BPF_PSEUDO_MAP_FD,
    BPF_PSEUDO_MAP_VALUE,
    BPF_RSH,
    BPF_ST,
    BPF_STX,
    BPF_SUB,
    BPF_XOR,
    BpfInsn,
    BpfMapMeta,
    MAX_BPF_INSNS,
    MAX_BPF_STACK,
    MAX_BPF_VALUE_SIZE,
    ScalarBounds,
    Tnum,
    alu_scalar_op,
    branch_target,
    check_stack_access,
    check_stack_align,
    check_stack_range,
    ctx_max_bytes,
    insn_mem_bytes
};
#[cfg(verus_keep_ghost)]
use image_sec::bpf::{lemma_s64, lemma_s64_of, spec_alu32_word, spec_alu64_word, spec_end_word, spec_jmp_taken, spec_movsx_word, spec_s64, MAX_BPF_REGS};
use vfs::errno::*;

/// The `verus!` macro, for this crate's modules.
pub(crate) mod prelude {
    #[cfg(verus_keep_ghost)]
    pub use vstd::prelude::*;
    #[cfg(not(verus_keep_ghost))]
    pub use verus_erase::verus;
}
use prelude::*;

verus! {

pub const BPF_RINGBUF_BUSY_BIT: u32 = 1 << 31;
pub const BPF_RINGBUF_DISCARD_BIT: u32 = 1 << 30;
pub const BPF_RINGBUF_HDR_SZ: usize = 8;

pub const BPF_LINK_TYPE_CGROUP: u32 = 3;
#[allow(dead_code)]
pub const BPF_LINK_TYPE_RAW_TRACEPOINT: u32 = 1;
pub const BPF_LINK_TYPE_TRACING: u32 = 2;
pub const BPF_LINK_TYPE_PERF_EVENT: u32 = 7;

// ---- eBPF Verifier Soundness Core & Named Theorems -------------------------------------

pub open spec fn spec_scalar_wf(b: ScalarBounds) -> bool {
    b.umin <= b.umax && b.smin <= b.smax
}

/// The value `x` is one the bounds `b` allow: inside both ranges, and equal
/// to the tnum in every bit the tnum knows.
pub open spec fn spec_scalar_has(b: ScalarBounds, x: u64) -> bool {
    &&& b.umin <= x <= b.umax
    &&& b.smin <= spec_s64(x) <= b.smax
    &&& x & !b.tnum.mask == b.tnum.value & !b.tnum.mask
}

/// What an ALU instruction leaves in dst: `x` is dst before it and `y` the
/// source operand (for BPF_END the width). None if there is no such
/// instruction, which the interpreters refuse.
pub open spec fn spec_alu_step_word(is64: bool, op: u8, off: i16, x: u64, y: u64) -> Option<u64> {
    if op == BPF_END {
        spec_end_word(off != 0, spec_s64(y) as i32, x)
    } else if op == BPF_MOV && off != 0 {
        spec_movsx_word(is64, off, y)
    } else if is64 {
        spec_alu64_word(op, x, y)
    } else {
        match spec_alu32_word(op, x as u32, y as u32) {
            Some(w) => Some(w as u64),
            None => None,
        }
    }
}

proof fn lemma_tnum_any(x: u64)
    ensures
        x & !u64::MAX == 0u64 & !u64::MAX,
        x & !0u64 == x,
{
    assert(x & !0xffff_ffff_ffff_ffffu64 == 0u64 & !0xffff_ffff_ffff_ffffu64) by (bit_vector);
    assert(x & !0u64 == x) by (bit_vector);
}

fn scalar_unknown() -> (res: ScalarBounds)
    ensures
        spec_scalar_wf(res),
        forall|x: u64| #[trigger] spec_scalar_has(res, x),
{
    proof {
        assert forall|x: u64| #[trigger] (x & !u64::MAX) == 0u64 & !u64::MAX by { lemma_tnum_any(x); };
    }
    ScalarBounds {
        tnum: Tnum { value: 0, mask: u64::MAX },
        umin: 0,
        umax: u64::MAX,
        smin: i64::MIN,
        smax: i64::MAX,
    }
}

fn scalar_const(v: i64) -> (res: ScalarBounds)
    ensures
        spec_scalar_wf(res),
        res.smin == v && res.smax == v,
        spec_scalar_has(res, v as u64),
{
    proof { lemma_s64_of(v); }
    #[verifier::truncate]
    let uv = v as u64;
    ScalarBounds {
        tnum: Tnum { value: uv, mask: 0 },
        umin: uv,
        umax: uv,
        smin: v,
        smax: v,
    }
}

fn scalar_uconst(uv: u64) -> (res: ScalarBounds)
    ensures
        spec_scalar_wf(res),
        res.umin == uv && res.umax == uv,
        spec_scalar_has(res, uv),
{
    proof { lemma_s64(uv); }
    #[verifier::truncate]
    let sv = uv as i64;
    ScalarBounds {
        tnum: Tnum { value: uv, mask: 0 },
        umin: uv,
        umax: uv,
        smin: sv,
        smax: sv,
    }
}

fn scalar_range_nonneg(lo: u64, hi: u64) -> (res: ScalarBounds)
    requires
        lo <= hi,
        hi <= i64::MAX as u64,
    ensures
        spec_scalar_wf(res),
        res.umin == lo && res.umax == hi,
        res.smin == lo as i64 && res.smax == hi as i64,
        forall|x: u64| lo <= x <= hi ==> #[trigger] spec_scalar_has(res, x),
{
    proof {
        assert forall|x: u64| #[trigger] (x & !u64::MAX) == 0u64 & !u64::MAX && x & !0u64 == x by { lemma_tnum_any(x); };
    }
    ScalarBounds {
        tnum: if lo == hi { Tnum { value: lo, mask: 0 } } else { Tnum { value: 0, mask: u64::MAX } },
        umin: lo,
        umax: hi,
        smin: lo as i64,
        smax: hi as i64,
    }
}

fn normalize_scalar(b0: ScalarBounds) -> (res: Option<ScalarBounds>)
    ensures
        res.is_some() ==> spec_scalar_wf(res.unwrap()),
        // None only when no value fits: the branch cannot be taken
        forall|x: u64| #[trigger] spec_scalar_has(b0, x) ==> res.is_some() && spec_scalar_has(res.unwrap(), x),
{
    let mut b = b0;
    proof {
        lemma_s64_of(b0.smin);
        lemma_s64_of(b0.smax);
        assert forall|x: u64| #[trigger] (x & !0u64) == x by { lemma_tnum_any(x); };
    }
    if b.umin > b.umax || b.smin > b.smax {
        return None;
    }
    // Signed bounds say something about unsigned bounds only when the sign
    // bit is known: all values non-negative (smin >= 0) or all negative
    // (smax < 0). For a range such as [-1, 5], -1 is u64::MAX unsigned, so
    // smax must not cap umax (Linux __reg64_deduce_bounds has the same rule).
    if b.smin >= 0 || b.smax < 0 {
        let lo = b.smin as u64;
        let hi = b.smax as u64;
        if lo > b.umin {
            b.umin = lo;
        }
        if hi < b.umax {
            b.umax = hi;
        }
    }
    if b.umax <= (i64::MAX as u64) {
        let umin_i = b.umin as i64;
        let umax_i = b.umax as i64;
        if umin_i > b.smin {
            b.smin = umin_i;
        }
        if umax_i < b.smax {
            b.smax = umax_i;
        }
    }
    if b.umin > b.umax || b.smin > b.smax {
        return None;
    }
    if b.umin == b.umax {
        b.tnum = Tnum { value: b.umin, mask: 0 };
        #[verifier::truncate]
        let sv = b.umin as i64;
        proof { lemma_s64(b.umin); }
        if sv < b.smin || sv > b.smax {
            return None;
        }
        b.smin = sv;
        b.smax = sv;
    }
    Some(b)
}

fn scalar_join(a: ScalarBounds, b: ScalarBounds) -> (res: ScalarBounds)
    requires
        spec_scalar_wf(a),
        spec_scalar_wf(b),
    ensures
        spec_scalar_wf(res),
        forall|x: u64| #[trigger] spec_scalar_has(a, x) ==> spec_scalar_has(res, x),
        forall|x: u64| #[trigger] spec_scalar_has(b, x) ==> spec_scalar_has(res, x),
{
    proof {
        assert forall|x: u64| #[trigger] (x & !u64::MAX) == 0u64 & !u64::MAX by { lemma_tnum_any(x); };
    }
    ScalarBounds {
        tnum: Tnum { value: 0, mask: u64::MAX },
        umin: if a.umin < b.umin { a.umin } else { b.umin },
        umax: if a.umax > b.umax { a.umax } else { b.umax },
        smin: if a.smin < b.smin { a.smin } else { b.smin },
        smax: if a.smax > b.smax { a.smax } else { b.smax },
    }
}

fn scalar_subsumes(gen: ScalarBounds, spec_b: ScalarBounds) -> (res: bool)
    ensures
        // what the pruned state allowed, the kept one does too
        res ==> forall|x: u64| #[trigger] spec_scalar_has(spec_b, x) ==> spec_scalar_has(gen, x),
{
    proof {
        let (gm, gv, sm, sv) = (gen.tnum.mask, gen.tnum.value, spec_b.tnum.mask, spec_b.tnum.value);
        assert forall|x: u64| (gm & sm) == sm && (gv & !gm) == (sv & !gm) && #[trigger] (x & !sm) == sv & !sm
            implies x & !gm == gv & !gm by {
            assert((gm & sm) == sm && (gv & !gm) == (sv & !gm) && (x & !sm) == (sv & !sm)
                ==> x & !gm == gv & !gm) by (bit_vector);
        };
    }
    gen.umin <= spec_b.umin
        && gen.umax >= spec_b.umax
        && gen.smin <= spec_b.smin
        && gen.smax >= spec_b.smax
        && (gen.tnum.mask & spec_b.tnum.mask) == spec_b.tnum.mask
        && ((gen.tnum.value & !gen.tnum.mask) == (spec_b.tnum.value & !gen.tnum.mask))
}

#[derive(Clone, Copy)]
pub enum RegVal {
    NotInit,
    Scalar(ScalarBounds),
    Ctx(i64),
    Stack(i64),
    CallerStack { frame: u8, off: i64 },
    MapPtr(usize),
    MapValOrNull(usize, u32),
    MapVal { map_idx: usize, off_min: i64, off_max: i64 },
    Packet { off_min: i64, off_max: i64, range: i64 },
    PacketEnd,
    RingbufOrNull { size: u32 },
    Ringbuf { size: u32, off: i64 },
    SockOrNull(usize, u32),
    SockPtr(usize),
    SockObjOrNull(u32),
    SockObj,
    FuncPtr(usize),
}

pub open spec fn spec_reg_wf(v: RegVal, nmaps: nat) -> bool {
    match v {
        RegVal::Scalar(s) => spec_scalar_wf(s),
        RegVal::Ctx(off) => 0 <= off && off <= 4096,
        RegVal::Stack(off) => -MAX_BPF_STACK <= off && off <= 0,
        RegVal::CallerStack { frame, off } => (frame as nat) < 8 && -MAX_BPF_STACK <= off && off <= 0,
        RegVal::MapPtr(m) => m < nmaps,
        RegVal::MapValOrNull(m, _) => m < nmaps,
        RegVal::MapVal { map_idx, off_min, off_max } => (
            map_idx < nmaps
            && 0 <= off_min
            && off_min <= off_max
            && off_max <= MAX_BPF_VALUE_SIZE as i64
        ),
        RegVal::Packet { off_min, off_max, range } => (
            0 <= off_min
            && off_min <= off_max
            && off_max <= 65536
            && 0 <= range
            && range <= 65536
        ),
        RegVal::PacketEnd => true,
        RegVal::RingbufOrNull { size } => 1 <= size && size <= MAX_BPF_VALUE_SIZE,
        RegVal::Ringbuf { size, off } => (
            1 <= size && size <= MAX_BPF_VALUE_SIZE
            && 0 <= off && off <= size as i64
        ),
        RegVal::SockOrNull(m, _) => m < nmaps,
        RegVal::SockPtr(m) => m < nmaps,
        RegVal::FuncPtr(p) => p < MAX_BPF_INSNS,
        _ => true,
    }
}

pub open spec fn spec_regs_wf(regs: [RegVal; 11], nmaps: nat) -> bool {
    forall|r: int| 0 <= r < 11 ==> spec_reg_wf(#[trigger] regs[r], nmaps)
}

pub open spec fn spec_r10_frame_ptr(regs: [RegVal; 11]) -> bool {
    match regs[10] {
        RegVal::Stack(off) => -MAX_BPF_STACK <= off && off <= 0,
        _ => false,
    }
}

fn reg_eq(a: RegVal, b: RegVal) -> bool {
    match (a, b) {
        (RegVal::NotInit, RegVal::NotInit) => true,
        (RegVal::Scalar(x), RegVal::Scalar(y)) => x.umin == y.umin && x.umax == y.umax
            && x.smin == y.smin && x.smax == y.smax
            && x.tnum.value == y.tnum.value && x.tnum.mask == y.tnum.mask,
        (RegVal::Ctx(o1), RegVal::Ctx(o2)) => o1 == o2,
        (RegVal::Stack(o1), RegVal::Stack(o2)) => o1 == o2,
        (RegVal::CallerStack { frame: f1, off: o1 }, RegVal::CallerStack { frame: f2, off: o2 }) => f1 == f2 && o1 == o2,
        (RegVal::MapPtr(m1), RegVal::MapPtr(m2)) => m1 == m2,
        (RegVal::MapValOrNull(m1, t1), RegVal::MapValOrNull(m2, t2)) => m1 == m2 && t1 == t2,
        (
            RegVal::MapVal { map_idx: m1, off_min: l1, off_max: h1 },
            RegVal::MapVal { map_idx: m2, off_min: l2, off_max: h2 },
        ) => m1 == m2 && l1 == l2 && h1 == h2,
        (
            RegVal::Packet { off_min: l1, off_max: h1, range: r1 },
            RegVal::Packet { off_min: l2, off_max: h2, range: r2 },
        ) => l1 == l2 && h1 == h2 && r1 == r2,
        (RegVal::PacketEnd, RegVal::PacketEnd) => true,
        (RegVal::RingbufOrNull { size: s1 }, RegVal::RingbufOrNull { size: s2 }) => s1 == s2,
        (RegVal::Ringbuf { size: s1, off: o1 }, RegVal::Ringbuf { size: s2, off: o2 }) => s1 == s2 && o1 == o2,
        (RegVal::SockOrNull(m1, t1), RegVal::SockOrNull(m2, t2)) => m1 == m2 && t1 == t2,
        (RegVal::SockPtr(m1), RegVal::SockPtr(m2)) => m1 == m2,
        (RegVal::SockObjOrNull(t1), RegVal::SockObjOrNull(t2)) => t1 == t2,
        (RegVal::SockObj, RegVal::SockObj) => true,
        (RegVal::FuncPtr(p1), RegVal::FuncPtr(p2)) => p1 == p2,
        _ => false,
    }
}

fn reg_subsumes(gen: RegVal, spec_r: RegVal) -> bool {
    match (gen, spec_r) {
        (RegVal::NotInit, _) => true,
        (RegVal::Scalar(gb), RegVal::Scalar(sb)) => scalar_subsumes(gb, sb),
        (RegVal::Ctx(o1), RegVal::Ctx(o2)) => o1 == o2,
        (RegVal::Stack(o1), RegVal::Stack(o2)) => o1 == o2,
        (RegVal::CallerStack { frame: f1, off: o1 }, RegVal::CallerStack { frame: f2, off: o2 }) => f1 == f2 && o1 == o2,
        (RegVal::MapPtr(m1), RegVal::MapPtr(m2)) => m1 == m2,
        (RegVal::MapValOrNull(m1, t1), RegVal::MapValOrNull(m2, t2)) => m1 == m2 && (t1 == t2 || t1 == 0),
        (
            RegVal::MapVal { map_idx: m1, off_min: l1, off_max: h1 },
            RegVal::MapVal { map_idx: m2, off_min: l2, off_max: h2 },
        ) => m1 == m2 && l1 <= l2 && h1 >= h2,
        (
            RegVal::Packet { off_min: l1, off_max: h1, range: r1 },
            RegVal::Packet { off_min: l2, off_max: h2, range: r2 },
        ) => l1 <= l2 && h1 >= h2 && r1 <= r2,
        (RegVal::PacketEnd, RegVal::PacketEnd) => true,
        (RegVal::RingbufOrNull { size: s1 }, RegVal::RingbufOrNull { size: s2 }) => s1 == s2,
        (RegVal::Ringbuf { size: s1, off: o1 }, RegVal::Ringbuf { size: s2, off: o2 }) => s1 == s2 && o1 == o2,
        (RegVal::SockOrNull(m1, t1), RegVal::SockOrNull(m2, t2)) => m1 == m2 && (t1 == t2 || t1 == 0),
        (RegVal::SockPtr(m1), RegVal::SockPtr(m2)) => m1 == m2,
        (RegVal::SockObjOrNull(t1), RegVal::SockObjOrNull(t2)) => t1 == t2 || t1 == 0,
        (RegVal::SockObj, RegVal::SockObj) => true,
        (RegVal::FuncPtr(p1), RegVal::FuncPtr(p2)) => p1 == p2,
        _ => false,
    }
}

#[derive(Clone, Copy)]
struct StackSpills {
    n: usize,
    slot: [u8; 32],
    val: [RegVal; 32],
}

impl StackSpills {
    spec fn spec_wf(self, nmaps: nat) -> bool {
        self.n <= 32
            && (forall|i: int| 0 <= i < 32 ==> (
                (#[trigger] self.slot[i]) < 64u8
                && spec_reg_wf(self.val[i], nmaps)
            ))
    }
}

fn empty_spills() -> (res: StackSpills)
    ensures
        forall|nmaps: nat| res.spec_wf(nmaps),
{
    StackSpills {
        n: 0,
        slot: [0u8; 32],
        val: [RegVal::NotInit; 32],
    }
}

#[inline(never)]
fn spills_set(sp: &mut StackSpills, sl: u8, reg: RegVal, _nmaps: usize)
    requires
        sl < 64u8,
        old(sp).spec_wf(_nmaps as nat),
        spec_reg_wf(reg, _nmaps as nat),
    ensures
        final(sp).spec_wf(_nmaps as nat),
{
    let mut i: usize = 0;
    let mut free_idx: usize = 32;
    while i < sp.n
        invariant
            0 <= i <= sp.n,
            free_idx == 32 || free_idx < i,
            sp.spec_wf(_nmaps as nat),
            sl < 64u8,
            spec_reg_wf(reg, _nmaps as nat),
        decreases sp.n - i,
    {
        if sp.slot[i] == sl {
            sp.val[i] = reg;
            return;
        }
        if free_idx == 32 && matches!(sp.val[i], RegVal::NotInit) {
            free_idx = i;
        }
        i += 1;
    }
    if sp.n < 32 {
        let idx = sp.n;
        sp.slot[idx] = sl;
        sp.val[idx] = reg;
        sp.n = idx + 1;
    } else if free_idx < 32 {
        sp.slot[free_idx] = sl;
        sp.val[free_idx] = reg;
    } else {
        sp.slot[0] = sl;
        sp.val[0] = reg;
    }
}

#[inline(never)]
fn spills_clear(sp: &mut StackSpills, sl: u8, _nmaps: usize)
    requires
        old(sp).spec_wf(_nmaps as nat),
    ensures
        final(sp).spec_wf(_nmaps as nat),
{
    let mut i: usize = 0;
    while i < sp.n
        invariant
            0 <= i <= sp.n,
            sp.spec_wf(_nmaps as nat),
        decreases sp.n - i,
    {
        if sp.slot[i] == sl {
            sp.val[i] = RegVal::NotInit;
        }
        i += 1;
    }
}

#[inline(never)]
fn spills_get(sp: &StackSpills, sl: u8, _nmaps: usize) -> (res: Option<RegVal>)
    requires
        sp.spec_wf(_nmaps as nat),
    ensures
        res.is_some() ==> spec_reg_wf(res.unwrap(), _nmaps as nat),
{
    let mut i: usize = 0;
    while i < sp.n
        invariant
            0 <= i <= sp.n,
            sp.spec_wf(_nmaps as nat),
        decreases sp.n - i,
    {
        if sp.slot[i] == sl {
            if !matches!(sp.val[i], RegVal::NotInit) {
                return Some(sp.val[i]);
            }
        }
        i += 1;
    }
    None
}

fn spills_subsumes(gen: &StackSpills, spec_s: &StackSpills) -> bool {
    let mut i: usize = 0;
    while i < gen.n && i < 32
        invariant
            0 <= i <= 32,
        decreases 32 - i,
    {
        let mut found = false;
        let gval = gen.val[i];
        if !matches!(gval, RegVal::NotInit) {
            let sl = gen.slot[i];
            let mut j: usize = 0;
            while j < spec_s.n && j < 32
                invariant
                    0 <= j <= 32,
                decreases 32 - j,
            {
                if spec_s.slot[j] == sl && !matches!(spec_s.val[j], RegVal::NotInit) {
                    if reg_subsumes(gval, spec_s.val[j]) {
                        found = true;
                    }
                    break;
                }
                j += 1;
            }
            if !found {
                return false;
            }
        }
        i += 1;
    }
    true
}

#[derive(Clone, Copy)]
struct CallFrame {
    ret_pc: usize,
    /// The callee is a bpf_for_each_map_elem() callback: its r0 only says
    /// whether to go on, and the caller's r0 is the helper's count.
    is_cb: bool,
    r6: RegVal,
    r7: RegVal,
    r8: RegVal,
    r9: RegVal,
    stack_init: u64,
    spills: StackSpills,
}

impl CallFrame {
    spec fn spec_wf(self, n: nat, nmaps: nat) -> bool {
        self.ret_pc < n
            && spec_reg_wf(self.r6, nmaps)
            && spec_reg_wf(self.r7, nmaps)
            && spec_reg_wf(self.r8, nmaps)
            && spec_reg_wf(self.r9, nmaps)
            && self.spills.spec_wf(nmaps)
    }
}

#[derive(Clone)]
struct PathSnap {
    regs: [RegVal; 11],
    stack_init: u64,
    active_rb: u32,
    call_depth: u8,
    spills: StackSpills,
    frames: Vec<CallFrame>,
}

impl PathSnap {
    spec fn spec_wf(self, nmaps: nat) -> bool {
        spec_regs_wf(self.regs, nmaps)
            && spec_r10_frame_ptr(self.regs)
            && self.spills.spec_wf(nmaps)
            && self.active_rb <= 8
    }
}

struct PathState {
    pc: usize,
    regs: [RegVal; 11],
    stack_init: u64,
    spills: StackSpills,
    active_rb: u32,
    frames: Vec<CallFrame>,
    ancestors: Vec<(usize, Arc<PathSnap>)>,
}

impl PathState {
    spec fn spec_wf(&self, n: nat, nmaps: nat) -> bool {
        self.pc < n
            && spec_regs_wf(self.regs, nmaps)
            && spec_r10_frame_ptr(self.regs)
            && self.spills.spec_wf(nmaps)
            && self.active_rb <= 8
            && self.frames@.len() <= 8
            && (forall|f: int| 0 <= f < self.frames@.len() ==> (#[trigger] self.frames@[f]).spec_wf(n, nmaps))
            && (forall|a: int| 0 <= a < self.ancestors@.len() ==> (#[trigger] self.ancestors@[a]).1.spec_wf(nmaps))
    }
}

#[inline(never)]
fn make_init_state_box(_n: usize, _nmaps: usize) -> (out: Box<PathState>)
    requires
        _n >= 1,
    ensures
        out.spec_wf(_n as nat, _nmaps as nat),
{
    let mut init_regs = [RegVal::NotInit; 11];
    init_regs[1] = RegVal::Ctx(0);
    init_regs[10] = RegVal::Stack(0);
    Box::new(PathState {
        pc: 0,
        regs: init_regs,
        stack_init: 0,
        spills: empty_spills(),
        active_rb: 0,
        frames: Vec::new(),
        ancestors: Vec::new(),
    })
}

#[inline(never)]
fn state_snap_arc(s: &PathState, _nmaps: usize) -> (out: Arc<PathSnap>)
    requires
        spec_regs_wf(s.regs, _nmaps as nat),
        spec_r10_frame_ptr(s.regs),
        s.spills.spec_wf(_nmaps as nat),
        s.active_rb <= 8,
    ensures
        out.spec_wf(_nmaps as nat),
{
    #[verifier::truncate]
    let d = s.frames.len() as u8;
    let mut frames_c: Vec<CallFrame> = Vec::with_capacity(s.frames.len());
    let mut fi: usize = 0;
    let flen = s.frames.len();
    while fi < flen
        invariant
            0 <= fi <= flen,
            flen == s.frames@.len(),
        decreases flen - fi,
    {
        frames_c.push(s.frames[fi]);
        fi += 1;
    }
    Arc::new(PathSnap {
        regs: s.regs,
        stack_init: s.stack_init,
        active_rb: s.active_rb,
        call_depth: d,
        spills: s.spills,
        frames: frames_c,
    })
}

#[inline(never)]
fn clone_state_with_update(
    s: &PathState,
    new_pc: usize,
    dst: usize,
    new_reg: RegVal,
    new_rb: u32,
    push_anc: Option<(usize, Arc<PathSnap>)>,
    _n: usize,
    _nmaps: usize,
) -> (out: Box<PathState>)
    requires
        s.spec_wf(_n as nat, _nmaps as nat),
        new_pc < _n,
        dst < 11,
        spec_reg_wf(new_reg, _nmaps as nat),
        new_rb <= 8,
        push_anc matches Some(p) ==> p.1.spec_wf(_nmaps as nat),
    ensures
        out.spec_wf(_n as nat, _nmaps as nat),
{
    let mut frames_c: Vec<CallFrame> = Vec::with_capacity(s.frames.len());
    let mut i: usize = 0;
    let flen = s.frames.len();
    while i < flen
        invariant
            0 <= i <= flen,
            flen == s.frames@.len(),
            flen <= 8,
            frames_c@.len() == i,
            forall|f: int| 0 <= f < flen ==> (#[trigger] s.frames@[f]).spec_wf(_n as nat, _nmaps as nat),
            forall|f: int| 0 <= f < i ==> (#[trigger] frames_c@[f]).spec_wf(_n as nat, _nmaps as nat),
        decreases flen - i,
    {
        frames_c.push(s.frames[i]);
        i += 1;
    }
    let alen = s.ancestors.len();
    let anc_cap = if push_anc.is_some() && alen < usize::MAX { alen + 1 } else { alen };
    let mut anc_c: Vec<(usize, Arc<PathSnap>)> = Vec::with_capacity(anc_cap);
    let mut j: usize = 0;
    while j < alen
        invariant
            0 <= j <= alen,
            alen == s.ancestors@.len(),
            anc_c@.len() == j,
            forall|a: int| 0 <= a < alen ==> (#[trigger] s.ancestors@[a]).1.spec_wf(_nmaps as nat),
            forall|a: int| 0 <= a < j ==> (#[trigger] anc_c@[a]).1.spec_wf(_nmaps as nat),
        decreases alen - j,
    {
        let entry = &s.ancestors[j];
        anc_c.push((entry.0, Arc::clone(&entry.1)));
        j += 1;
    }
    if let Some((apc, bsn)) = push_anc {
        anc_c.push((apc, bsn));
    }
    let mut regs_c = s.regs;
    if dst < 10 {
        regs_c[dst] = new_reg;
    }
    Box::new(PathState {
        pc: new_pc,
        regs: regs_c,
        stack_init: s.stack_init,
        spills: s.spills,
        active_rb: new_rb,
        frames: frames_c,
        ancestors: anc_c,
    })
}

fn snap_eq_state(a: &PathSnap, s: &PathState) -> bool {
    #[verifier::truncate]
    let d = s.frames.len() as u8;
    if a.stack_init != s.stack_init || a.active_rb != s.active_rb || a.call_depth != d {
        return false;
    }
    let mut r: usize = 0;
    while r < 11
        invariant
            0 <= r <= 11,
        decreases 11 - r,
    {
        if !reg_eq(a.regs[r], s.regs[r]) {
            return false;
        }
        r += 1;
    }
    spills_subsumes(&a.spills, &s.spills) && spills_subsumes(&s.spills, &a.spills)
}

fn snap_subsumes_state(gen: &PathSnap, spec_s: &PathState) -> bool {
    #[verifier::truncate]
    let d = spec_s.frames.len() as u8;
    if gen.call_depth != d || gen.active_rb != spec_s.active_rb || gen.frames.len() != spec_s.frames.len() {
        return false;
    }
    if (gen.stack_init & !spec_s.stack_init) != 0 {
        return false;
    }
    let mut r: usize = 0;
    while r < 11
        invariant
            0 <= r <= 11,
        decreases 11 - r,
    {
        if !reg_subsumes(gen.regs[r], spec_s.regs[r]) {
            return false;
        }
        r += 1;
    }
    let mut fi: usize = 0;
    let flen = gen.frames.len();
    while fi < flen
        invariant
            0 <= fi <= flen,
            flen == gen.frames@.len(),
            flen == spec_s.frames@.len(),
        decreases flen - fi,
    {
        let gf = &gen.frames[fi];
        let sf = &spec_s.frames[fi];
        if gf.ret_pc != sf.ret_pc
            || gf.is_cb != sf.is_cb
            || (gf.stack_init & !sf.stack_init) != 0
            || !reg_subsumes(gf.r6, sf.r6)
            || !reg_subsumes(gf.r7, sf.r7)
            || !reg_subsumes(gf.r8, sf.r8)
            || !reg_subsumes(gf.r9, sf.r9)
            || !spills_subsumes(&gf.spills, &sf.spills)
        {
            return false;
        }
        fi += 1;
    }
    spills_subsumes(&gen.spills, &spec_s.spills)
}

enum WorkItem {
    Visit(Box<PathState>),
    Finish(usize, Arc<PathSnap>),
}

spec fn spec_work_wf(w: WorkItem, n: nat, nmaps: nat) -> bool {
    match w {
        WorkItem::Visit(st) => st.spec_wf(n, nmaps),
        WorkItem::Finish(fpc, sn) => fpc < n && sn.spec_wf(nmaps),
    }
}

fn make_vec_bool(n: usize, v: bool) -> (out: Vec<bool>)
    requires
        n <= 65536,
    ensures
        out@.len() == n,
        forall|i: int| 0 <= i < n ==> out@[i] == v,
{
    let mut out: Vec<bool> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == v,
        decreases n - i,
    {
        out.push(v);
        i += 1;
    }
    out
}

fn make_vec_u32(n: usize, v: u32) -> (out: Vec<u32>)
    requires
        n <= 65536,
    ensures
        out@.len() == n,
        forall|i: int| 0 <= i < n ==> out@[i] == v,
{
    let mut out: Vec<u32> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == v,
        decreases n - i,
    {
        out.push(v);
        i += 1;
    }
    out
}

fn make_vec_usize(n: usize, v: usize) -> (out: Vec<usize>)
    requires
        n <= 65536,
    ensures
        out@.len() == n,
        forall|i: int| 0 <= i < n ==> out@[i] == v,
{
    let mut out: Vec<usize> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == v,
        decreases n - i,
    {
        out.push(v);
        i += 1;
    }
    out
}

fn log_str(log: &mut Vec<u8>, s: &[u8]) {
    if log.len() >= 8192 {
        return;
    }
    let mut i: usize = 0;
    let slen = s.len();
    while i < slen && log.len() < 8192
        invariant
            0 <= i <= slen,
            slen == s@.len(),
        decreases slen - i,
    {
        log.push(s[i]);
        i += 1;
    }
}

fn log_u64(log: &mut Vec<u8>, mut v: u64) {
    if v == 0 {
        log_str(log, b"0");
        return;
    }
    let mut buf: [u8; 20] = [0u8; 20];
    let mut k: usize = 0;
    while v > 0 && k < 20
        invariant
            0 <= k <= 20,
        decreases 20 - k,
    {
        buf[k] = b'0' + ((v % 10) as u8);
        v /= 10;
        k += 1;
    }
    while k > 0 && log.len() < 8192
        invariant
            0 <= k <= 20,
        decreases k,
    {
        k -= 1;
        log.push(buf[k]);
    }
}

pub open spec fn spec_branch_target_i32(pc: int, imm: i32, n: int) -> Option<int> {
    let tgt = pc + 1 + (imm as int);
    if 0 <= tgt && tgt < n {
        Some(tgt)
    } else {
        None
    }
}

fn branch_target_i32(pc: usize, imm: i32, n: usize) -> (res: Option<usize>)
    requires
        pc < n,
        n <= MAX_BPF_INSNS,
    ensures
        res.is_some() <==> (0 <= (pc as int) + 1 + (imm as int) && (pc as int) + 1 + (imm as int) < (n as int)),
        res.is_some() ==> (
            res.unwrap() < n
            && (res.unwrap() as int) == (pc as int) + 1 + (imm as int)
        ),
{
    let tgt = (pc as i64) + 1 + (imm as i64);
    if tgt >= 0 && tgt < (n as i64) {
        Some(tgt as usize)
    } else {
        None
    }
}

pub open spec fn spec_bpf_ctx_max_bytes(prog_type: u32) -> i64 {
    if prog_type == BPF_PROG_TYPE_SOCKET_FILTER
        || prog_type == BPF_PROG_TYPE_SCHED_CLS
        || prog_type == BPF_PROG_TYPE_SCHED_ACT
        || prog_type == BPF_PROG_TYPE_CGROUP_SKB
        || prog_type == BPF_PROG_TYPE_LWT_IN
        || prog_type == BPF_PROG_TYPE_SK_SKB
    {
        256
    } else if prog_type == BPF_PROG_TYPE_KPROBE {
        272
    } else if prog_type == BPF_PROG_TYPE_TRACEPOINT
        || prog_type == BPF_PROG_TYPE_PERF_EVENT
        || prog_type == BPF_PROG_TYPE_RAW_TRACEPOINT
    {
        256
    } else if prog_type == BPF_PROG_TYPE_XDP {
        24
    } else if prog_type == BPF_PROG_TYPE_CGROUP_SOCK {
        80
    } else if prog_type == BPF_PROG_TYPE_SOCK_OPS {
        224
    } else if prog_type == BPF_PROG_TYPE_CGROUP_DEVICE {
        12
    } else if prog_type == BPF_PROG_TYPE_SK_MSG {
        72
    } else if prog_type == BPF_PROG_TYPE_CGROUP_SOCK_ADDR || prog_type == BPF_PROG_TYPE_CGROUP_SOCKOPT {
        64
    } else {
        0
    }
}

fn verified_ctx_max_bytes(prog_type: u32) -> (sz: i64)
    ensures
        sz == spec_bpf_ctx_max_bytes(prog_type),
        0 <= sz && sz <= 4096,
{
    let sz = ctx_max_bytes(prog_type);
    match prog_type {
        BPF_PROG_TYPE_SOCKET_FILTER
        | BPF_PROG_TYPE_SCHED_CLS
        | BPF_PROG_TYPE_SCHED_ACT
        | BPF_PROG_TYPE_CGROUP_SKB
        | BPF_PROG_TYPE_LWT_IN
        | BPF_PROG_TYPE_SK_SKB => 256,
        BPF_PROG_TYPE_KPROBE => 272,
        BPF_PROG_TYPE_TRACEPOINT | BPF_PROG_TYPE_PERF_EVENT | BPF_PROG_TYPE_RAW_TRACEPOINT => 256,
        BPF_PROG_TYPE_XDP => 24,
        BPF_PROG_TYPE_CGROUP_SOCK => 80,
        BPF_PROG_TYPE_SOCK_OPS => 224,
        BPF_PROG_TYPE_CGROUP_DEVICE => 12,
        BPF_PROG_TYPE_SK_MSG => 72,
        BPF_PROG_TYPE_CGROUP_SOCK_ADDR | BPF_PROG_TYPE_CGROUP_SOCKOPT => 64,
        _ => {
            let _ = sz;
            0
        }
    }
}

pub open spec fn spec_net_skb_prog(prog_type: u32) -> bool {
    prog_type == BPF_PROG_TYPE_SOCKET_FILTER
        || prog_type == BPF_PROG_TYPE_SCHED_CLS
        || prog_type == BPF_PROG_TYPE_SCHED_ACT
        || prog_type == BPF_PROG_TYPE_CGROUP_SKB
        || prog_type == BPF_PROG_TYPE_LWT_IN
        || prog_type == BPF_PROG_TYPE_SK_SKB
}

pub fn is_net_skb_prog(prog_type: u32) -> (ok: bool)
    ensures
        ok == spec_net_skb_prog(prog_type),
{
    matches!(
        prog_type,
        BPF_PROG_TYPE_SOCKET_FILTER
            | BPF_PROG_TYPE_SCHED_CLS
            | BPF_PROG_TYPE_SCHED_ACT
            | BPF_PROG_TYPE_CGROUP_SKB
            | BPF_PROG_TYPE_LWT_IN
            | BPF_PROG_TYPE_SK_SKB
    )
}

pub open spec fn spec_ctx_field_writable(prog_type: u32, off: int, sz: int) -> bool {
    sz == 4 && (
        if prog_type == BPF_PROG_TYPE_SCHED_CLS
            || prog_type == BPF_PROG_TYPE_SCHED_ACT
            || prog_type == BPF_PROG_TYPE_CGROUP_SKB
            || prog_type == BPF_PROG_TYPE_LWT_IN
        {
            off == 8 || off == 12 || off == 32
                || off == 48 || off == 52 || off == 56 || off == 60 || off == 64 || off == 84
        } else if prog_type == BPF_PROG_TYPE_SOCK_OPS {
            off == 0 || off == 4 || off == 8 || off == 12 || off == 16 || off == 176
        } else if prog_type == BPF_PROG_TYPE_CGROUP_SOCK_ADDR {
            off == 4 || off == 8 || off == 12 || off == 16 || off == 20
                || off == 24 || off == 28 || off == 32 || off == 36 || off == 40 || off == 44
        } else if prog_type == BPF_PROG_TYPE_CGROUP_SOCKOPT {
            off == 24 || off == 28 || off == 32 || off == 36
        } else {
            false
        }
    )
}

fn ctx_field_writable(prog_type: u32, off: i64, sz: i64) -> (ok: bool)
    ensures
        ok == spec_ctx_field_writable(prog_type, off as int, sz as int),
{
    if sz != 4 {
        return false;
    }
    match prog_type {
        BPF_PROG_TYPE_SCHED_CLS
        | BPF_PROG_TYPE_SCHED_ACT
        | BPF_PROG_TYPE_CGROUP_SKB
        | BPF_PROG_TYPE_LWT_IN => {
            off == 8 || off == 12 || off == 32
                || off == 48 || off == 52 || off == 56 || off == 60 || off == 64 || off == 84
        }
        BPF_PROG_TYPE_SOCK_OPS => {
            off == 0 || off == 4 || off == 8 || off == 12 || off == 16 || off == 176
        }
        BPF_PROG_TYPE_CGROUP_SOCK_ADDR => {
            off == 4 || off == 8 || off == 12 || off == 16 || off == 20
                || off == 24 || off == 28 || off == 32 || off == 36 || off == 40 || off == 44
        }
        BPF_PROG_TYPE_CGROUP_SOCKOPT => {
            off == 24 || off == 28 || off == 32 || off == 36
        }
        _ => false,
    }
}

/// One pair of operand words `x` and `y` that `a` and `b` allow, for each
/// operation scalar_alu_bounds tracks: the bit-level facts its result rests on.
pub open spec fn spec_alu_pair_ok(a: ScalarBounds, b: ScalarBounds, x: u64, y: u64) -> bool {
    &&& (a.umin == a.umax ==> (a.umin as i64) as u64 == x && (a.umin as i64) as u32 == x as u32)
    &&& (b.umin == b.umax ==> (b.umin as i64) as u64 == y && (b.umin as i64) as u32 == y as u32)
    &&& (x & y <= x && x & y <= y)
    &&& ((x as u32) & (y as u32) <= x as u32 && (x as u32) & (y as u32) <= y as u32)
    &&& (({
            let m = (a.tnum.mask & b.tnum.mask) | (a.tnum.mask & b.tnum.value) | (b.tnum.mask & a.tnum.value);
            (x & y) & !m == (a.tnum.value & b.tnum.value) & !m
        }))
    &&& (y < 64 ==> y & 63 == y && a.umin >> y <= x >> y && x >> y <= a.umax >> y
            && (x >> y) & !(a.tnum.mask >> y) == (a.tnum.value >> y) & !(a.tnum.mask >> y))
    &&& (y < 64 && a.umax <= u64::MAX >> y ==> a.umin << y <= x << y && x << y <= a.umax << y
            && (x << y) & !(a.tnum.mask << y) == (a.tnum.value << y) & !(a.tnum.mask << y))
    &&& (spec_s64((y as i8) as i64 as u64) == (y as i8) as int)
    &&& (spec_s64((y as i16) as i64 as u64) == (y as i16) as int)
    &&& (spec_s64((y as i32) as i64 as u64) == (y as i32) as int)
}

proof fn lemma_alu_pair(is64: bool, op: u8, off: i16, a: ScalarBounds, b: ScalarBounds, x: u64, y: u64)
    requires
        spec_scalar_wf(a),
        spec_scalar_wf(b),
        spec_scalar_has(a, x),
        spec_scalar_has(b, y),
    ensures
        spec_alu_pair_ok(a, b, x, y),
{
    lemma_s64(x);
    lemma_s64(y);
    assert((x as i64) as u32 == x as u32) by (bit_vector);
    assert((y as i64) as u32 == y as u32) by (bit_vector);
    assert(x & y <= x && x & y <= y) by (bit_vector);
    let (p, q) = (x as u32, y as u32);
    assert(p & q <= p && p & q <= q) by (bit_vector);
    let (am, av, bm, bv) = (a.tnum.mask, a.tnum.value, b.tnum.mask, b.tnum.value);
    let m = (am & bm) | (am & bv) | (bm & av);
    assert((x & y) & !m == (av & bv) & !m) by (bit_vector)
        requires
            x & !am == av & !am,
            y & !bm == bv & !bm,
            m == (am & bm) | (am & bv) | (bm & av);
    let (lo, hi) = (a.umin, a.umax);
    if y < 64 {
        assert(y & 63 == y) by (bit_vector) requires y < 64;
        assert(lo >> y <= x >> y && x >> y <= hi >> y) by (bit_vector) requires lo <= x, x <= hi;
        assert((x >> y) & !(am >> y) == (av >> y) & !(am >> y)) by (bit_vector) requires x & !am == av & !am, y < 64;
        if hi <= u64::MAX >> y {
            assert(lo << y <= x << y && x << y <= hi << y) by (bit_vector)
                requires lo <= x, x <= hi, y < 64, hi <= 0xffff_ffff_ffff_ffffu64 >> y;
            assert((x << y) & !(am << y) == (av << y) & !(am << y)) by (bit_vector) requires x & !am == av & !am, y < 64;
        }
    }
    lemma_s64_of((y as i8) as i64);
    lemma_s64_of((y as i16) as i64);
    lemma_s64_of((y as i32) as i64);
}

fn scalar_alu_bounds(is64: bool, op: u8, off: i16, a: ScalarBounds, b: ScalarBounds) -> (res: ScalarBounds)
    requires
        spec_scalar_wf(a),
        spec_scalar_wf(b),
        op == BPF_END ==> b.smin == b.smax,
    ensures
        spec_scalar_wf(res),
        // whatever values the operands hold, the bounds allow the result
        forall|x: u64, y: u64| #[trigger] spec_scalar_has(a, x) && #[trigger] spec_scalar_has(b, y) ==>
            (spec_alu_step_word(is64, op, off, x, y) matches Some(v) ==> spec_scalar_has(res, v)),
{
    proof {
        assert forall|x: u64, y: u64| #[trigger] spec_scalar_has(a, x) && #[trigger] spec_scalar_has(b, y) implies
            spec_alu_pair_ok(a, b, x, y) by { lemma_alu_pair(is64, op, off, a, b, x, y); };
        assert forall|x: u64| #[trigger] (x & !u64::MAX) == 0u64 & !u64::MAX by { lemma_tnum_any(x); };
    }
    if op == BPF_END {
        let bw = b.smin;
        if off != 0 {
            if bw == 16 {
                return scalar_range_nonneg(0, 0xffff);
            } else if bw == 32 {
                return scalar_range_nonneg(0, 0xffff_ffff);
            }
            return scalar_unknown();
        }
        if bw == 16 {
            return scalar_range_nonneg(0, 0xffff);
        } else if bw == 32 {
            return scalar_range_nonneg(0, 0xffff_ffff);
        } else if bw == 64 {
            return a;
        }
        return scalar_unknown();
    }
    if op == BPF_MOV && off != 0 {
        if !is64 {
            return scalar_range_nonneg(0, 0xffff_ffff);
        }
        if off == 8 {
            return ScalarBounds {
                tnum: Tnum { value: 0, mask: u64::MAX },
                umin: 0,
                umax: u64::MAX,
                smin: -128,
                smax: 127,
            };
        } else if off == 16 {
            return ScalarBounds {
                tnum: Tnum { value: 0, mask: u64::MAX },
                umin: 0,
                umax: u64::MAX,
                smin: -32768,
                smax: 32767,
            };
        } else if off == 32 && is64 {
            return ScalarBounds {
                tnum: Tnum { value: 0, mask: u64::MAX },
                umin: 0,
                umax: u64::MAX,
                smin: i32::MIN as i64,
                smax: i32::MAX as i64,
            };
        }
        return scalar_unknown();
    }
    if op == BPF_MOV {
        if is64 {
            return b;
        }
        if b.umin == b.umax {
            #[verifier::truncate]
            let u32v = (b.umin as u32) as u64;
            return scalar_range_nonneg(u32v, u32v);
        }
        return scalar_range_nonneg(0, 0xffff_ffff);
    }
    if off == 0 && a.umin == a.umax && b.umin == b.umax {
        #[verifier::truncate]
        let sa = a.umin as i64;
        #[verifier::truncate]
        let sb = b.umin as i64;
        if let Some(v) = alu_scalar_op(is64, op, sa, sb) {
            return scalar_const(v);
        }
    }
    if off != 0 {
        return if is64 { scalar_unknown() } else { scalar_range_nonneg(0, 0xffff_ffff) };
    }
    if is64 {
        match op {
            BPF_AND => {
                let um = if a.umax < b.umax { a.umax } else { b.umax };
                let tn = Tnum {
                    value: a.tnum.value & b.tnum.value,
                    mask: (a.tnum.mask & b.tnum.mask)
                        | (a.tnum.mask & b.tnum.value)
                        | (b.tnum.mask & a.tnum.value),
                };
                let res = ScalarBounds {
                    tnum: tn,
                    umin: 0,
                    umax: um,
                    smin: if um <= (i64::MAX as u64) { 0 } else { i64::MIN },
                    smax: if um <= (i64::MAX as u64) { um as i64 } else { i64::MAX },
                };
                proof {
                    assert forall|x: u64, y: u64| #[trigger] spec_scalar_has(a, x) && #[trigger] spec_scalar_has(b, y)
                        implies spec_scalar_has(res, x & y) by {
                        assert(spec_alu_pair_ok(a, b, x, y));
                    };
                }
                if let Some(n) = normalize_scalar(res) {
                    return n;
                }
                res
            }
            BPF_RSH => {
                if b.umin == b.umax && b.umin < 64 {
                    let sh = b.umin;
                    let lo = a.umin >> sh;
                    let hi = a.umax >> sh;
                    let res = ScalarBounds {
                        tnum: Tnum { value: a.tnum.value >> sh, mask: a.tnum.mask >> sh },
                        umin: lo,
                        umax: hi,
                        smin: if hi <= (i64::MAX as u64) { lo as i64 } else { i64::MIN },
                        smax: if hi <= (i64::MAX as u64) { hi as i64 } else { i64::MAX },
                    };
                    if res.umin <= res.umax && res.smin <= res.smax {
                        return res;
                    }
                }
                scalar_unknown()
            }
            BPF_LSH => {
                if b.umin == b.umax && b.umin < 64 {
                    let sh = b.umin;
                    let max_pre = u64::MAX >> sh;
                    if a.umax <= max_pre {
                        let lo = a.umin << sh;
                        let hi = a.umax << sh;
                        if lo <= hi {
                            let res = ScalarBounds {
                                tnum: Tnum { value: a.tnum.value << sh, mask: a.tnum.mask << sh },
                                umin: lo,
                                umax: hi,
                                smin: if hi <= (i64::MAX as u64) { lo as i64 } else { i64::MIN },
                                smax: if hi <= (i64::MAX as u64) { hi as i64 } else { i64::MAX },
                            };
                            if res.umin <= res.umax && res.smin <= res.smax {
                                return res;
                            }
                        }
                    }
                }
                scalar_unknown()
            }
            BPF_ADD => {
                let (umin, umax) = match (a.umin.checked_add(b.umin), a.umax.checked_add(b.umax)) {
                    (Some(l), Some(h)) if l <= h => (l, h),
                    _ => (0u64, u64::MAX),
                };
                let (smin, smax) = match (a.smin.checked_add(b.smin), a.smax.checked_add(b.smax)) {
                    (Some(l), Some(h)) if l <= h => (l, h),
                    _ => (i64::MIN, i64::MAX),
                };
                ScalarBounds { tnum: Tnum { value: 0, mask: u64::MAX }, umin, umax, smin, smax }
            }
            BPF_SUB => {
                let (umin, umax) = if a.umin >= b.umax && (a.umax - b.umin) >= (a.umin - b.umax) {
                    (a.umin - b.umax, a.umax - b.umin)
                } else {
                    (0u64, u64::MAX)
                };
                let (smin, smax) = match (a.smin.checked_sub(b.smax), a.smax.checked_sub(b.smin)) {
                    (Some(l), Some(h)) if l <= h => (l, h),
                    _ => (i64::MIN, i64::MAX),
                };
                ScalarBounds { tnum: Tnum { value: 0, mask: u64::MAX }, umin, umax, smin, smax }
            }
            _ => scalar_unknown(),
        }
    } else {
        if op == BPF_AND {
            let bu = if b.umax <= 0xffff_ffff { b.umax } else { 0xffff_ffff };
            let au = if a.umax <= 0xffff_ffff { a.umax } else { 0xffff_ffff };
            let um = if au < bu { au } else { bu };
            return scalar_range_nonneg(0, um);
        }
        scalar_range_nonneg(0, 0xffff_ffff)
    }
}

fn refine_scalar_const(op: u8, b: ScalarBounds, val: i64, taken: bool, is32: bool) -> (res: Option<ScalarBounds>)
    requires
        spec_scalar_wf(b),
    ensures
        res.is_some() ==> spec_scalar_wf(res.unwrap()),
        is32 ==> res == Some(b),
        // A value that goes this way is kept, so None (the way is dropped)
        // means no value goes it.
        !is32 ==> forall|x: u64| #[trigger] spec_scalar_has(b, x)
            && spec_jmp_taken(false, op, x, val as u64) == Some(taken) ==>
            res.is_some() && spec_scalar_has(res.unwrap(), x),
{
    proof { lemma_s64_of(val); }
    if is32 {
        return Some(b);
    }
    #[verifier::truncate]
    let uval = val as u64;
    let mut r = b;
    match op {
        BPF_JEQ => {
            if taken {
                if uval < r.umin || uval > r.umax || val < r.smin || val > r.smax {
                    return None;
                }
                return Some(scalar_const(val));
            } else if r.umin == r.umax && r.umin == uval {
                return None;
            }
        }
        BPF_JNE => {
            if !taken {
                if uval < r.umin || uval > r.umax || val < r.smin || val > r.smax {
                    return None;
                }
                return Some(scalar_const(val));
            } else if r.umin == r.umax && r.umin == uval {
                return None;
            }
        }
        BPF_JGT => {
            if taken {
                if uval == u64::MAX { return None; }
                if uval + 1 > r.umin { r.umin = uval + 1; }
            } else if uval < r.umax {
                r.umax = uval;
            }
        }
        BPF_JGE => {
            if taken {
                if uval > r.umin { r.umin = uval; }
            } else {
                if uval == 0 { return None; }
                if uval - 1 < r.umax { r.umax = uval - 1; }
            }
        }
        BPF_JLT => {
            if taken {
                if uval == 0 { return None; }
                if uval - 1 < r.umax { r.umax = uval - 1; }
            } else if uval > r.umin {
                r.umin = uval;
            }
        }
        BPF_JLE => {
            if taken {
                if uval < r.umax { r.umax = uval; }
            } else {
                if uval == u64::MAX { return None; }
                if uval + 1 > r.umin { r.umin = uval + 1; }
            }
        }
        BPF_JSGT => {
            if taken {
                if val == i64::MAX { return None; }
                if val + 1 > r.smin { r.smin = val + 1; }
            } else if val < r.smax {
                r.smax = val;
            }
        }
        BPF_JSGE => {
            if taken {
                if val > r.smin { r.smin = val; }
            } else {
                if val == i64::MIN { return None; }
                if val - 1 < r.smax { r.smax = val - 1; }
            }
        }
        BPF_JSLT => {
            if taken {
                if val == i64::MIN { return None; }
                if val - 1 < r.smax { r.smax = val - 1; }
            } else if val > r.smin {
                r.smin = val;
            }
        }
        BPF_JSLE => {
            if taken {
                if val < r.smax { r.smax = val; }
            } else {
                if val == i64::MAX { return None; }
                if val + 1 > r.smin { r.smin = val + 1; }
            }
        }
        _ => {}
    }
    proof {
        assert(uval == val as u64);
        assert forall|x: u64| #[trigger] spec_scalar_has(b, x) && spec_jmp_taken(false, op, x, uval) == Some(taken)
            implies spec_scalar_has(r, x) by {
            assert(spec_s64(uval) == val);
        };
    }
    normalize_scalar(r)
}

fn check_stack_range_init(stack_init: u64, off: i64, len: u32) -> (ok: bool)
    requires
        -MAX_BPF_STACK <= off && off <= 0,
        len <= MAX_BPF_VALUE_SIZE,
    ensures
        ok ==> (
            (len as i64) <= MAX_BPF_STACK
            && -MAX_BPF_STACK <= off
            && off + (len as i64) <= 0
        ),
{
    if check_stack_range(off, len).is_err() {
        return false;
    }
    if len == 0 {
        return true;
    }
    let start_b = off + MAX_BPF_STACK;
    let end_b = start_b + (len as i64) - 1;
    let lo_slot = (start_b / 8) as u64;
    let hi_slot = (end_b / 8) as u64;
    let mut sl = lo_slot;
    while sl <= hi_slot && sl < 64
        invariant
            lo_slot <= sl && hi_slot < 64u64,
        decreases 64u64 - sl,
    {
        if (stack_init & (1u64 << sl)) == 0 {
            return false;
        }
        sl += 1;
    }
    true
}

#[inline(never)]
fn mark_stack_range_init(
    stack_init: &mut u64,
    spills: &mut StackSpills,
    off: i64,
    len: u32,
    _nmaps: usize,
)
    requires
        -MAX_BPF_STACK <= off && off <= 0,
        len <= MAX_BPF_VALUE_SIZE,
        (off + (len as i64)) <= 0,
        old(spills).spec_wf(_nmaps as nat),
    ensures
        final(spills).spec_wf(_nmaps as nat),
{
    if len == 0 {
        return;
    }
    let start_b = off + MAX_BPF_STACK;
    let end_b = start_b + (len as i64) - 1;
    let lo_slot = (start_b / 8) as u64;
    let hi_slot = (end_b / 8) as u64;
    let mut sl = lo_slot;
    while sl <= hi_slot && sl < 64
        invariant
            spills.spec_wf(_nmaps as nat),
            hi_slot < 64u64,
        decreases 64u64 - sl,
    {
        *stack_init |= 1u64 << sl;
        spills_clear(spills, sl as u8, _nmaps);
        sl += 1;
    }
}

pub open spec fn spec_mem_bytes(sz: u8) -> i64 {
    if sz == 0x10u8 { 1 }
    else if sz == 0x08u8 { 2 }
    else if sz == 0x00u8 { 4 }
    else if sz == 0x18u8 { 8 }
    else { 0 }
}

pub open spec fn spec_insn_static_sound(
    insns: Seq<BpfInsn>,
    is_ld_imm_hi: Seq<bool>,
    pc_to_map: Seq<usize>,
    map_metas: Seq<BpfMapMeta>,
    prog_type: u32,
    pc: int,
) -> bool {
    let n = insns.len() as int;
    &&& 0 <= pc < n
    &&& is_ld_imm_hi.len() == n
    &&& pc_to_map.len() == n
    &&& if is_ld_imm_hi[pc] {
        pc > 0 && insns[pc - 1].code == 0x18u8
    } else {
        let ins = insns[pc];
        let cls = ins.spec_class();
        let op = ins.spec_op();
        let dst = ins.spec_dst();
        let src = ins.spec_src();
        &&& dst < MAX_BPF_REGS
        &&& src < MAX_BPF_REGS
        &&& if ins.code == 0x18u8 {
            &&& pc + 1 < n
            &&& dst != 10
            &&& is_ld_imm_hi[pc + 1]
            &&& ((src == BPF_PSEUDO_MAP_FD || src == BPF_PSEUDO_MAP_VALUE) ==> pc_to_map[pc] < map_metas.len())
            &&& (src == BPF_PSEUDO_FUNC ==> match spec_branch_target_i32(pc, ins.imm, n) {
                Some(t) => 0 <= t && t < n && !is_ld_imm_hi[t],
                None => false,
            })
            &&& (src == BPF_PSEUDO_MAP_FD || src == BPF_PSEUDO_MAP_VALUE || src == BPF_PSEUDO_FUNC || src == 0)
        } else {
            &&& ((cls == BPF_ALU || cls == BPF_ALU64 || cls == BPF_LDX) ==> dst != 10)
            &&& if cls == BPF_ALU || cls == BPF_ALU64 {
                if op == BPF_END {
                    (ins.imm == 16 || ins.imm == 32 || ins.imm == 64)
                        && !(ins.spec_is_src_reg() && cls == BPF_ALU64)
                } else {
                    &&& (op == BPF_ADD || op == BPF_SUB || op == BPF_MUL || op == BPF_DIV
                        || op == BPF_OR || op == BPF_AND || op == BPF_LSH || op == BPF_RSH
                        || op == BPF_NEG || op == BPF_MOD || op == BPF_XOR || op == BPF_MOV
                        || op == BPF_ARSH)
                    &&& (op == BPF_MOV && ins.off != 0 ==> (
                        ins.spec_is_src_reg()
                        && (ins.off == 8 || ins.off == 16 || (ins.off == 32 && cls == BPF_ALU64))
                    ))
                    &&& ((op == BPF_DIV || op == BPF_MOD) && !ins.spec_is_src_reg() ==> ins.imm != 0)
                }
            } else if cls == BPF_LDX {
                &&& (ins.spec_mode() == BPF_MEM || ins.spec_mode() == BPF_MEMSX)
                &&& (ins.spec_mode() == BPF_MEMSX ==> ins.spec_size() != 0x18u8)
                &&& spec_mem_bytes(ins.spec_size()) > 0
            } else if cls == BPF_ST {
                ins.spec_mode() == BPF_MEM && spec_mem_bytes(ins.spec_size()) > 0
            } else if cls == BPF_STX {
                if ins.spec_mode() == BPF_MEM {
                    spec_mem_bytes(ins.spec_size()) > 0
                } else if ins.spec_mode() == BPF_ATOMIC {
                    (ins.spec_size() == 0x00u8 || ins.spec_size() == 0x18u8)
                        && (ins.imm == 0x00 || ins.imm == 0x01 || ins.imm == 0x40 || ins.imm == 0x41
                            || ins.imm == 0x50 || ins.imm == 0x51 || ins.imm == 0xa0 || ins.imm == 0xa1
                            || ins.imm == 0xe1 || ins.imm == 0xf1)
                } else {
                    false
                }
            } else if cls == BPF_LD {
                spec_net_skb_prog(prog_type)
                    && (ins.spec_mode() == BPF_ABS || ins.spec_mode() == BPF_IND)
                    && (ins.spec_size() == 0x10u8 || ins.spec_size() == 0x08u8 || ins.spec_size() == 0x00u8)
            } else if cls == BPF_JMP || cls == BPF_JMP32 {
                if op == BPF_EXIT {
                    cls == BPF_JMP
                } else if op == BPF_CALL {
                    cls == BPF_JMP && (
                        if src == BPF_PSEUDO_CALL {
                            match spec_branch_target_i32(pc, ins.imm, n) {
                                Some(t) => 0 <= t < n && !is_ld_imm_hi[t],
                                None => false,
                            }
                        } else {
                            src == 0
                        }
                    )
                } else if op == BPF_JA {
                    let tgt = if cls == BPF_JMP { pc + 1 + (ins.off as int) } else { pc + 1 + (ins.imm as int) };
                    0 <= tgt && tgt < n && !is_ld_imm_hi[tgt]
                } else {
                    (op == BPF_JEQ || op == BPF_JGT || op == BPF_JGE || op == BPF_JSET
                        || op == BPF_JNE || op == BPF_JSGT || op == BPF_JSGE || op == BPF_JLT
                        || op == BPF_JLE || op == BPF_JSLT || op == BPF_JSLE)
                        && 0 <= pc + 1 + (ins.off as int) && pc + 1 + (ins.off as int) < n
                        && !is_ld_imm_hi[pc + 1 + (ins.off as int)]
                }
            } else {
                false
            }
        }
    }
}

fn validate_insn_table(
    insns: &[BpfInsn],
    is_ld_imm_hi: &[bool],
    pc_to_map: &[usize],
    map_metas: &[BpfMapMeta],
    prog_type: u32,
    log: &mut Vec<u8>,
) -> (res: Result<(), i32>)
    requires
        1 <= insns@.len() && insns@.len() <= MAX_BPF_INSNS,
        is_ld_imm_hi@.len() == insns@.len(),
        pc_to_map@.len() == insns@.len(),
    ensures
        res.is_ok() ==> forall|pc: int|
            0 <= pc < insns@.len() ==> spec_insn_static_sound(
                insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, pc
            ),
{
    let n = insns.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == insns@.len(),
            1 <= n <= MAX_BPF_INSNS,
            is_ld_imm_hi@.len() == n,
            pc_to_map@.len() == n,
            forall|k: int| 0 <= k < i ==> spec_insn_static_sound(
                insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, k
            ),
        decreases n - i,
    {
        if is_ld_imm_hi[i] {
            log_str(log, b"unexpected ld_imm64 upper word\n");
            return Err(EINVAL);
        }
        let ins = insns[i];
        if !ins.regs_valid() {
            log_str(log, b"invalid register index at pc ");
            log_u64(log, i as u64);
            log_str(log, b"\n");
            return Err(EINVAL);
        }
        if ins.code == 0x18 {
            if i + 1 >= n || ins.dst() == 10 || !is_ld_imm_hi[i + 1] {
                log_str(log, b"invalid ld_imm64 encoding\n");
                return Err(EACCES);
            }
            if ins.src() == BPF_PSEUDO_MAP_FD || ins.src() == BPF_PSEUDO_MAP_VALUE {
                if pc_to_map[i] >= map_metas.len() {
                    log_str(log, b"bad map fd in ld_imm64\n");
                    return Err(EBADF);
                }
            } else if ins.src() == BPF_PSEUDO_FUNC {
                let Some(tgt) = branch_target_i32(i, ins.imm, n) else {
                    log_str(log, b"bad callback target in ld_imm64\n");
                    return Err(EINVAL);
                };
                if is_ld_imm_hi[tgt] {
                    return Err(EINVAL);
                }
            } else if ins.src() != 0 {
                log_str(log, b"unsupported ld_imm64 src\n");
                return Err(EINVAL);
            }
            assert(spec_insn_static_sound(insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, i as int));
            assert(spec_insn_static_sound(insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, (i + 1) as int));
            i += 2;
            continue;
        }
        if matches!(ins.class(), BPF_ALU | BPF_ALU64 | BPF_LDX) && ins.dst() == 10 {
            log_str(log, b"write to read-only R10 rejected\n");
            return Err(EACCES);
        }
        match ins.class() {
            BPF_ALU | BPF_ALU64 => {
                let op = ins.op();
                if op == BPF_END {
                    if ins.imm != 16 && ins.imm != 32 && ins.imm != 64 {
                        log_str(log, b"invalid BPF_END size\n");
                        return Err(EINVAL);
                    }
                    if ins.is_src_reg() && ins.class() == BPF_ALU64 {
                        return Err(EINVAL);
                    }
                } else {
                    if !matches!(
                        op,
                        BPF_ADD | BPF_SUB | BPF_MUL | BPF_DIV | BPF_OR | BPF_AND | BPF_LSH | BPF_RSH | BPF_NEG | BPF_MOD | BPF_XOR | BPF_MOV | BPF_ARSH
                    ) {
                        log_str(log, b"invalid ALU opcode\n");
                        return Err(EINVAL);
                    }
                    if op == BPF_MOV && ins.off != 0 {
                        if !ins.is_src_reg() || !matches!(ins.off, 8 | 16 | 32) || (ins.off == 32 && ins.class() == BPF_ALU) {
                            log_str(log, b"invalid MOVSX encoding\n");
                            return Err(EINVAL);
                        }
                    } else if ins.off != 0 {
                        log_str(log, b"unsupported non-zero ALU offset\n");
                        return Err(EINVAL);
                    }
                    if matches!(op, BPF_DIV | BPF_MOD) && !ins.is_src_reg() && ins.imm == 0 {
                        log_str(log, b"div by zero\n");
                        return Err(EINVAL);
                    }
                }
            }
            BPF_LDX => {
                if !matches!(ins.mode(), BPF_MEM | BPF_MEMSX) {
                    return Err(EINVAL);
                }
                if ins.mode() == BPF_MEMSX && ins.size() == 0x18 {
                    return Err(EINVAL);
                }
                let _ = insn_mem_bytes(ins.size())?;
            }
            BPF_ST => {
                if ins.mode() != BPF_MEM {
                    return Err(EINVAL);
                }
                let _ = insn_mem_bytes(ins.size())?;
            }
            BPF_STX => {
                if ins.mode() == BPF_MEM {
                    let _ = insn_mem_bytes(ins.size())?;
                } else if ins.mode() == BPF_ATOMIC {
                    if !matches!(ins.size(), 0x00 | 0x18) {
                        return Err(EINVAL);
                    }
                    if !matches!(ins.imm, 0x00 | 0x01 | 0x40 | 0x41 | 0x50 | 0x51 | 0xa0 | 0xa1 | 0xe1 | 0xf1) {
                        return Err(EINVAL);
                    }
                } else {
                    return Err(EINVAL);
                }
            }
            BPF_LD => {
                if !is_net_skb_prog(prog_type) || !matches!(ins.mode(), BPF_ABS | BPF_IND) || !matches!(ins.size(), 0x10 | 0x08 | 0x00) {
                    log_str(log, b"invalid LD_ABS/IND opcode\n");
                    return Err(EINVAL);
                }
            }
            BPF_JMP | BPF_JMP32 => {
                let op = ins.op();
                if op == BPF_EXIT {
                    if ins.class() != BPF_JMP {
                        return Err(EINVAL);
                    }
                } else if op == BPF_CALL {
                    if ins.class() != BPF_JMP {
                        return Err(EINVAL);
                    }
                    if ins.src() == BPF_PSEUDO_CALL {
                        let Some(tgt) = branch_target_i32(i, ins.imm, n) else {
                            log_str(log, b"bad subprog target\n");
                            return Err(EINVAL);
                        };
                        if is_ld_imm_hi[tgt] {
                            return Err(EINVAL);
                        }
                    } else if ins.src() != 0 {
                        return Err(EINVAL);
                    }
                } else if op == BPF_JA {
                    let tgt_opt = if ins.class() == BPF_JMP {
                        branch_target(i, ins.off, n)
                    } else {
                        branch_target_i32(i, ins.imm, n)
                    };
                    let Some(tgt) = tgt_opt else {
                        log_str(log, b"jump out of range\n");
                        return Err(EINVAL);
                    };
                    if is_ld_imm_hi[tgt] {
                        return Err(EINVAL);
                    }
                } else {
                    if !matches!(
                        op,
                        BPF_JEQ | BPF_JGT | BPF_JGE | BPF_JSET | BPF_JNE | BPF_JSGT | BPF_JSGE | BPF_JLT | BPF_JLE | BPF_JSLT | BPF_JSLE
                    ) {
                        return Err(EINVAL);
                    }
                    let Some(tgt) = branch_target(i, ins.off, n) else {
                        log_str(log, b"conditional jump out of range\n");
                        return Err(EINVAL);
                    };
                    if is_ld_imm_hi[tgt] {
                        return Err(EINVAL);
                    }
                }
            }
            _ => return Err(EINVAL),
        }
        assert(spec_insn_static_sound(insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, i as int));
        i += 1;
    }
    Ok(())
}

pub open spec fn spec_mem_readable_safe(
    reg: RegVal,
    off_delta: i16,
    len: u32,
    ctx_sz: i64,
    map_metas: Seq<BpfMapMeta>,
) -> bool {
    len > 0 && len <= MAX_BPF_VALUE_SIZE && match reg {
        RegVal::Stack(off) => {
            let base = off + (off_delta as int);
            (len as int) <= MAX_BPF_STACK && -MAX_BPF_STACK <= base && base + (len as int) <= 0
        }
        RegVal::CallerStack { off, .. } => {
            let base = off + (off_delta as int);
            (len as int) <= MAX_BPF_STACK && -MAX_BPF_STACK <= base && base + (len as int) <= 0
        }
        RegVal::MapVal { map_idx, off_min, off_max } => {
            let lo = off_min + (off_delta as int);
            let hi = off_max + (off_delta as int);
            map_idx < map_metas.len()
                && 0 <= lo
                && hi + (len as int) <= (map_metas[map_idx as int].value_size as int)
        }
        RegVal::Packet { off_min, off_max, range } => {
            let lo = off_min + (off_delta as int);
            let hi = off_max + (off_delta as int);
            0 <= lo && hi + (len as int) <= range && range <= 65536
        }
        RegVal::Ctx(coff) => {
            let lo = coff + (off_delta as int);
            0 <= lo && lo + (len as int) <= ctx_sz && ctx_sz <= 4096
        }
        _ => false,
    }
}

fn check_mem_readable(
    reg: RegVal,
    off_delta: i16,
    len: u32,
    stack_init: u64,
    frames: &[CallFrame],
    ctx_sz: i64,
    map_metas: &[BpfMapMeta],
) -> (res: Result<(), i32>)
    requires
        spec_reg_wf(reg, map_metas@.len()),
        len <= MAX_BPF_VALUE_SIZE,
        0 <= ctx_sz && ctx_sz <= 4096,
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        res.is_ok() ==> spec_mem_readable_safe(reg, off_delta, len, ctx_sz, map_metas@),
{
    match reg {
        RegVal::Stack(off) => {
            if len == 0 || (len as i64) > MAX_BPF_STACK {
                return Err(EACCES);
            }
            let base = off + (off_delta as i64);
            if base < -MAX_BPF_STACK || base > 0 || !check_stack_range_init(stack_init, base, len) {
                return Err(EACCES);
            }
            Ok(())
        }
        RegVal::CallerStack { frame, off } => {
            let fidx = frame as usize;
            if fidx >= frames.len() || len == 0 || (len as i64) > MAX_BPF_STACK {
                return Err(EACCES);
            }
            let base = off + (off_delta as i64);
            if base < -MAX_BPF_STACK || base > 0 || !check_stack_range_init(frames[fidx].stack_init, base, len) {
                return Err(EACCES);
            }
            Ok(())
        }
        RegVal::MapVal { map_idx, off_min, off_max } => {
            if map_idx >= map_metas.len() || len == 0 {
                return Err(EACCES);
            }
            let vsz = map_metas[map_idx].value_size as i64;
            let lo = off_min + (off_delta as i64);
            let hi = off_max + (off_delta as i64);
            if lo < 0 || hi + (len as i64) > vsz {
                return Err(EACCES);
            }
            Ok(())
        }
        RegVal::Packet { off_min, off_max, range } => {
            let lo = off_min + (off_delta as i64);
            let hi = off_max + (off_delta as i64);
            if len == 0 || lo < 0 || hi + (len as i64) > range {
                return Err(EACCES);
            }
            Ok(())
        }
        RegVal::Ctx(coff) => {
            let lo = coff + (off_delta as i64);
            if len == 0 || lo < 0 || lo + (len as i64) > ctx_sz {
                return Err(EACCES);
            }
            Ok(())
        }
        _ => Err(EACCES),
    }
}

pub open spec fn spec_helper_id_valid(helper_id: i32, prog_type: u32) -> bool {
    helper_id == BPF_FUNC_MAP_LOOKUP_ELEM
        || helper_id == BPF_FUNC_MAP_UPDATE_ELEM
        || helper_id == BPF_FUNC_MAP_DELETE_ELEM
        || helper_id == BPF_FUNC_KTIME_GET_NS
        || helper_id == BPF_FUNC_KTIME_GET_BOOT_NS
        || helper_id == BPF_FUNC_KTIME_GET_COARSE_NS
        || helper_id == BPF_FUNC_JIFFIES64
        || helper_id == BPF_FUNC_GET_PRANDOM_U32
        || helper_id == BPF_FUNC_GET_SMP_PROCESSOR_ID
        || helper_id == BPF_FUNC_GET_NUMA_NODE_ID
        || helper_id == BPF_FUNC_GET_CURRENT_PID_TGID
        || helper_id == BPF_FUNC_GET_CURRENT_UID_GID
        || helper_id == BPF_FUNC_GET_CURRENT_TASK
        || helper_id == BPF_FUNC_GET_CURRENT_CGROUP_ID
        || helper_id == BPF_FUNC_GET_FUNC_IP
        || helper_id == BPF_FUNC_GET_ATTACH_COOKIE
        || ((helper_id == BPF_FUNC_PROBE_READ || helper_id == BPF_FUNC_PROBE_READ_STR
            || helper_id == BPF_FUNC_PROBE_READ_USER || helper_id == BPF_FUNC_PROBE_READ_KERNEL
            || helper_id == BPF_FUNC_PROBE_READ_USER_STR || helper_id == BPF_FUNC_PROBE_READ_KERNEL_STR)
            && (prog_type == BPF_PROG_TYPE_KPROBE || prog_type == BPF_PROG_TYPE_TRACEPOINT
                || prog_type == BPF_PROG_TYPE_RAW_TRACEPOINT || prog_type == BPF_PROG_TYPE_PERF_EVENT))
        || helper_id == BPF_FUNC_TRACE_PRINTK
        || helper_id == BPF_FUNC_SNPRINTF
        || helper_id == BPF_FUNC_GET_CURRENT_COMM
        || helper_id == BPF_FUNC_TAIL_CALL
        || helper_id == BPF_FUNC_PERF_EVENT_OUTPUT
        || (helper_id == BPF_FUNC_PERF_EVENT_READ
            && (prog_type == BPF_PROG_TYPE_KPROBE || prog_type == BPF_PROG_TYPE_TRACEPOINT
                || prog_type == BPF_PROG_TYPE_PERF_EVENT))
        || helper_id == BPF_FUNC_GET_STACKID
        || helper_id == BPF_FUNC_CURRENT_TASK_UNDER_CGROUP
        || helper_id == BPF_FUNC_GET_STACK
        || helper_id == BPF_FUNC_RINGBUF_OUTPUT
        || helper_id == BPF_FUNC_RINGBUF_RESERVE
        || helper_id == BPF_FUNC_RINGBUF_SUBMIT
        || helper_id == BPF_FUNC_RINGBUF_DISCARD
        || helper_id == BPF_FUNC_RINGBUF_QUERY
        || ((helper_id == BPF_FUNC_SKB_LOAD_BYTES || helper_id == BPF_FUNC_SKB_LOAD_BYTES_RELATIVE
            || helper_id == BPF_FUNC_SKB_STORE_BYTES) && spec_net_skb_prog(prog_type))
        || helper_id == BPF_FUNC_L3_CSUM_REPLACE
        || helper_id == BPF_FUNC_L4_CSUM_REPLACE
        || helper_id == BPF_FUNC_CLONE_REDIRECT
        || helper_id == BPF_FUNC_GET_CGROUP_CLASSID
        || helper_id == BPF_FUNC_SKB_VLAN_PUSH
        || helper_id == BPF_FUNC_SKB_VLAN_POP
        || helper_id == BPF_FUNC_REDIRECT
        || helper_id == BPF_FUNC_SKB_UNDER_CGROUP
        || helper_id == BPF_FUNC_GET_HASH_RECALC
        || helper_id == BPF_FUNC_SKB_PULL_DATA
        || helper_id == BPF_FUNC_CSUM_UPDATE
        || helper_id == BPF_FUNC_SKB_ADJUST_ROOM
        || helper_id == BPF_FUNC_SKB_CGROUP_ID
        || helper_id == BPF_FUNC_SKB_ANCESTOR_CGROUP_ID
        || helper_id == BPF_FUNC_GET_SOCKET_COOKIE
        || helper_id == BPF_FUNC_GET_SOCKET_UID
        || helper_id == BPF_FUNC_CSUM_DIFF
        || helper_id == BPF_FUNC_REDIRECT_MAP
        || ((helper_id == BPF_FUNC_XDP_ADJUST_HEAD || helper_id == BPF_FUNC_XDP_ADJUST_META
            || helper_id == BPF_FUNC_XDP_ADJUST_TAIL) && prog_type == BPF_PROG_TYPE_XDP)
        || ((helper_id == BPF_FUNC_SK_REDIRECT_MAP || helper_id == BPF_FUNC_SK_REDIRECT_HASH)
            && prog_type == BPF_PROG_TYPE_SK_SKB)
        || ((helper_id == BPF_FUNC_MSG_REDIRECT_MAP || helper_id == BPF_FUNC_MSG_REDIRECT_HASH
            || helper_id == BPF_FUNC_MSG_APPLY_BYTES || helper_id == BPF_FUNC_MSG_CORK_BYTES
            || helper_id == BPF_FUNC_MSG_PULL_DATA) && prog_type == BPF_PROG_TYPE_SK_MSG)
        || ((helper_id == BPF_FUNC_SOCK_MAP_UPDATE || helper_id == BPF_FUNC_SOCK_HASH_UPDATE)
            && prog_type == BPF_PROG_TYPE_SOCK_OPS)
        || ((helper_id == BPF_FUNC_SETSOCKOPT || helper_id == BPF_FUNC_GETSOCKOPT)
            && (prog_type == BPF_PROG_TYPE_CGROUP_SOCK || prog_type == BPF_PROG_TYPE_SOCK_OPS
                || prog_type == BPF_PROG_TYPE_CGROUP_SOCK_ADDR))
        || helper_id == BPF_FUNC_FIB_LOOKUP
        || helper_id == BPF_FUNC_SKB_CHANGE_PROTO
        || helper_id == BPF_FUNC_SKB_CHANGE_HEAD
        || helper_id == BPF_FUNC_SOCK_OPS_CB_FLAGS_SET
        || helper_id == BPF_FUNC_SK_LOOKUP_TCP
        || helper_id == BPF_FUNC_SK_LOOKUP_UDP
        || helper_id == BPF_FUNC_SK_RELEASE
        || helper_id == BPF_FUNC_SK_FULLSOCK
        || helper_id == BPF_FUNC_SK_STORAGE_GET
        || helper_id == BPF_FUNC_LOAD_HDR_OPT
        || helper_id == BPF_FUNC_STORE_HDR_OPT
        || helper_id == BPF_FUNC_FOR_EACH_MAP_ELEM
        || helper_id == BPF_FUNC_GET_RETVAL
        || helper_id == BPF_FUNC_SET_RETVAL
        || ((helper_id == BPF_FUNC_SEND_SIGNAL || helper_id == BPF_FUNC_SEND_SIGNAL_THREAD)
            && (prog_type == BPF_PROG_TYPE_KPROBE || prog_type == BPF_PROG_TYPE_TRACEPOINT
                || prog_type == BPF_PROG_TYPE_PERF_EVENT))
}

pub open spec fn spec_helper_call_typesafe(
    helper_id: i32,
    prog_type: u32,
    regs: [RegVal; 11],
    active_rb: u32,
    map_metas: Seq<BpfMapMeta>,
) -> bool {
    let ctx_sz = spec_bpf_ctx_max_bytes(prog_type);
    &&& spec_helper_id_valid(helper_id, prog_type)
    &&& if helper_id == BPF_FUNC_MAP_LOOKUP_ELEM {
        match regs[1] {
            RegVal::MapPtr(midx) => midx < map_metas.len()
                && spec_mem_readable_safe(regs[2], 0, map_metas[midx as int].key_size, ctx_sz, map_metas),
            _ => false,
        }
    } else if helper_id == BPF_FUNC_MAP_UPDATE_ELEM {
        match regs[1] {
            RegVal::MapPtr(midx) => midx < map_metas.len()
                && spec_mem_readable_safe(regs[2], 0, map_metas[midx as int].key_size, ctx_sz, map_metas)
                && spec_mem_readable_safe(regs[3], 0, map_metas[midx as int].value_size, ctx_sz, map_metas)
                && (match regs[4] { RegVal::Scalar(_) => true, _ => false }),
            _ => false,
        }
    } else if helper_id == BPF_FUNC_MAP_DELETE_ELEM {
        match regs[1] {
            RegVal::MapPtr(midx) => midx < map_metas.len()
                && spec_mem_readable_safe(regs[2], 0, map_metas[midx as int].key_size, ctx_sz, map_metas),
            _ => false,
        }
    } else if helper_id == BPF_FUNC_RINGBUF_RESERVE {
        match (regs[1], regs[2]) {
            (RegVal::MapPtr(midx), RegVal::Scalar(szb)) =>
                midx < map_metas.len()
                && map_metas[midx as int].map_type == BPF_MAP_TYPE_RINGBUF
                && szb.umin > 0 && szb.umin == szb.umax && szb.umax <= MAX_BPF_VALUE_SIZE as u64
                && active_rb < 8,
            _ => false,
        }
    } else if helper_id == BPF_FUNC_RINGBUF_SUBMIT || helper_id == BPF_FUNC_RINGBUF_DISCARD {
        match regs[1] {
            RegVal::Ringbuf { size: _, off } => off == 0 && active_rb > 0,
            _ => false,
        }
    } else if helper_id == BPF_FUNC_TAIL_CALL {
        (match regs[1] { RegVal::Ctx(_) => true, _ => false })
            && (match regs[3] { RegVal::Scalar(_) => true, _ => false })
            && match regs[2] {
            RegVal::MapPtr(midx) => midx < map_metas.len()
                && map_metas[midx as int].map_type == BPF_MAP_TYPE_PROG_ARRAY,
            _ => false,
        }
    } else if helper_id == BPF_FUNC_SK_STORAGE_GET {
        match regs[1] {
            RegVal::MapPtr(midx) => midx < map_metas.len()
                && (match regs[2] {
                    RegVal::SockObj | RegVal::SockPtr(_) | RegVal::Ctx(_) => true,
                    _ => false,
                }),
            _ => false,
        }
    } else if helper_id == BPF_FUNC_SEND_SIGNAL || helper_id == BPF_FUNC_SEND_SIGNAL_THREAD {
        match regs[1] { RegVal::Scalar(_) => true, _ => false }
    } else {
        true
    }
}

#[inline(never)]
fn check_helper_call(
    helper_id: i32,
    prog_type: u32,
    _n: usize,
    regs: &[RegVal; 11],
    stack_init: &mut u64,
    spills: &mut StackSpills,
    frames: &mut Vec<CallFrame>,
    active_rb: &mut u32,
    map_metas: &[BpfMapMeta],
    log: &mut Vec<u8>,
) -> (res: Result<RegVal, i32>)
    requires
        *old(active_rb) <= 8,
        old(spills).spec_wf(map_metas@.len()),
        old(frames)@.len() <= 8,
        forall|f: int| 0 <= f < old(frames)@.len() ==> (#[trigger] old(frames)@[f]).spec_wf(_n as nat, map_metas@.len()),
        spec_regs_wf(*regs, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        final(spills).spec_wf(map_metas@.len()),
        final(frames)@.len() == old(frames)@.len(),
        forall|f: int| 0 <= f < final(frames)@.len() ==> (#[trigger] final(frames)@[f]).spec_wf(_n as nat, map_metas@.len()),
        *final(active_rb) <= 8,
        res.is_ok() ==> (
            spec_reg_wf(res.unwrap(), map_metas@.len())
            && spec_helper_id_valid(helper_id, prog_type)
            && spec_helper_call_typesafe(helper_id, prog_type, *regs, *old(active_rb), map_metas@)
        ),
{
    let nmaps = map_metas.len();
    let ctx_sz = verified_ctx_max_bytes(prog_type);
    match helper_id {
        BPF_FUNC_MAP_LOOKUP_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else {
                log_str(log, b"R1 type!=map_ptr in map_lookup_elem\n");
                return Err(EACCES);
            };
            if midx >= map_metas.len() { return Err(EACCES); }
            check_mem_readable(regs[2], 0, map_metas[midx].key_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            let mt = map_metas[midx].map_type;
            if mt == BPF_MAP_TYPE_SOCKMAP || mt == BPF_MAP_TYPE_SOCKHASH {
                Ok(RegVal::SockOrNull(midx, 0))
            } else {
                Ok(RegVal::MapValOrNull(midx, 0))
            }
        }
        BPF_FUNC_MAP_UPDATE_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); };
            check_mem_readable(regs[2], 0, map_metas[midx].key_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            check_mem_readable(regs[3], 0, map_metas[midx].value_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            if !matches!(regs[4], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_MAP_DELETE_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            check_mem_readable(regs[2], 0, map_metas[midx].key_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_KTIME_GET_NS | BPF_FUNC_KTIME_GET_BOOT_NS | BPF_FUNC_KTIME_GET_COARSE_NS | BPF_FUNC_JIFFIES64 => {
            Ok(RegVal::Scalar(scalar_range_nonneg(0, i64::MAX as u64)))
        }
        BPF_FUNC_GET_PRANDOM_U32 => {
            Ok(RegVal::Scalar(scalar_range_nonneg(0, 0xffff_ffff)))
        }
        BPF_FUNC_GET_SMP_PROCESSOR_ID => {
            Ok(RegVal::Scalar(scalar_range_nonneg(0, 7)))
        }
        BPF_FUNC_GET_NUMA_NODE_ID => {
            Ok(RegVal::Scalar(scalar_const(0)))
        }
        BPF_FUNC_GET_CURRENT_PID_TGID | BPF_FUNC_GET_CURRENT_UID_GID | BPF_FUNC_GET_CURRENT_TASK
        | BPF_FUNC_GET_CURRENT_CGROUP_ID | BPF_FUNC_GET_FUNC_IP | BPF_FUNC_GET_ATTACH_COOKIE => {
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_PROBE_READ | BPF_FUNC_PROBE_READ_STR | BPF_FUNC_PROBE_READ_USER
        | BPF_FUNC_PROBE_READ_KERNEL | BPF_FUNC_PROBE_READ_USER_STR | BPF_FUNC_PROBE_READ_KERNEL_STR => {
            if !matches!(prog_type, BPF_PROG_TYPE_KPROBE | BPF_PROG_TYPE_TRACEPOINT | BPF_PROG_TYPE_RAW_TRACEPOINT | BPF_PROG_TYPE_PERF_EVENT) {
                return Err(EINVAL);
            }
            let RegVal::Scalar(szb) = regs[2] else { return Err(EACCES); };
            if szb.smin < 0 || szb.umax > (MAX_BPF_STACK as u64) || matches!(regs[3], RegVal::NotInit) {
                return Err(EACCES);
            }
            let len_u32 = szb.umax as u32;
            match regs[1] {
                RegVal::Stack(off) => {
                    check_stack_range(off, len_u32)?;
                    mark_stack_range_init(stack_init, spills, off, len_u32, nmaps);
                }
                RegVal::CallerStack { frame, off } => {
                    let fidx = frame as usize;
                    if fidx >= frames.len() { return Err(EACCES); }
                    check_stack_range(off, len_u32)?;
                    let mut fr = frames[fidx];
                    mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, len_u32, nmaps);
                    vfs::vops::vec_set(frames, fidx, fr);
                }
                RegVal::MapVal { map_idx, off_min, off_max } => {
                    if map_idx >= map_metas.len() { return Err(EACCES); }
                    if off_max + (len_u32 as i64) > (map_metas[map_idx].value_size as i64) || off_min < 0 {
                        return Err(EACCES);
                    }
                }
                RegVal::Ringbuf { size, off } => {
                    if off < 0 || off + (len_u32 as i64) > (size as i64) {
                        return Err(EACCES);
                    }
                }
                _ => return Err(EACCES),
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_TRACE_PRINTK | BPF_FUNC_SNPRINTF => {
            let RegVal::Scalar(szb) = regs[2] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umax > MAX_BPF_VALUE_SIZE as u64 {
                return Err(EACCES);
            }
            if helper_id == BPF_FUNC_TRACE_PRINTK {
                check_mem_readable(regs[1], 0, szb.umax as u32, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            } else {
                match regs[1] {
                    RegVal::Stack(off) => {
                        check_stack_range(off, szb.umax as u32)?;
                        mark_stack_range_init(stack_init, spills, off, szb.umax as u32, nmaps);
                    }
                    RegVal::CallerStack { frame, off } => {
                        let fidx = frame as usize;
                        if fidx >= frames.len() { return Err(EACCES); }
                        check_stack_range(off, szb.umax as u32)?;
                        let mut fr = frames[fidx];
                        mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, szb.umax as u32, nmaps);
                        vfs::vops::vec_set(frames, fidx, fr);
                    }
                    _ => return Err(EACCES),
                }
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_GET_CURRENT_COMM => {
            let RegVal::Scalar(szb) = regs[2] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umax > MAX_BPF_STACK as u64 {
                return Err(EACCES);
            }
            match regs[1] {
                RegVal::Stack(off) => {
                    check_stack_range(off, szb.umax as u32)?;
                    mark_stack_range_init(stack_init, spills, off, szb.umax as u32, nmaps);
                }
                RegVal::CallerStack { frame, off } => {
                    let fidx = frame as usize;
                    if fidx >= frames.len() { return Err(EACCES); }
                    check_stack_range(off, szb.umax as u32)?;
                    let mut fr = frames[fidx];
                    mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, szb.umax as u32, nmaps);
                    vfs::vops::vec_set(frames, fidx, fr);
                }
                _ => return Err(EACCES),
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_TAIL_CALL => {
            if !matches!(regs[1], RegVal::Ctx(_)) { return Err(EACCES); }
            let RegVal::MapPtr(midx) = regs[2] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_PROG_ARRAY {
                return Err(EACCES);
            }
            if !matches!(regs[3], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_PERF_EVENT_OUTPUT => {
            if !matches!(regs[1], RegVal::Ctx(_)) { return Err(EACCES); }
            let RegVal::MapPtr(midx) = regs[2] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_PERF_EVENT_ARRAY {
                return Err(EACCES);
            }
            let RegVal::Scalar(_) = regs[3] else { return Err(EACCES); };
            let RegVal::Scalar(szb) = regs[5] else { return Err(EACCES); };
            if szb.umax > MAX_BPF_VALUE_SIZE as u64 { return Err(EACCES); }
            if szb.umax > 0 {
                check_mem_readable(regs[4], 0, szb.umax as u32, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_PERF_EVENT_READ => {
            if !matches!(prog_type, BPF_PROG_TYPE_KPROBE | BPF_PROG_TYPE_TRACEPOINT | BPF_PROG_TYPE_PERF_EVENT) {
                return Err(EINVAL);
            }
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_PERF_EVENT_ARRAY {
                return Err(EACCES);
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_GET_STACKID | BPF_FUNC_CURRENT_TASK_UNDER_CGROUP => {
            let RegVal::MapPtr(midx) = regs[if helper_id == BPF_FUNC_GET_STACKID { 2 } else { 1 }] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_GET_STACK => {
            let RegVal::Scalar(szb) = regs[3] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umax > MAX_BPF_STACK as u64 { return Err(EACCES); }
            match regs[2] {
                RegVal::Stack(off) => {
                    check_stack_range(off, szb.umax as u32)?;
                    mark_stack_range_init(stack_init, spills, off, szb.umax as u32, nmaps);
                }
                RegVal::CallerStack { frame, off } => {
                    let fidx = frame as usize;
                    if fidx >= frames.len() { return Err(EACCES); }
                    check_stack_range(off, szb.umax as u32)?;
                    let mut fr = frames[fidx];
                    mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, szb.umax as u32, nmaps);
                    vfs::vops::vec_set(frames, fidx, fr);
                }
                _ => return Err(EACCES),
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_RINGBUF_OUTPUT => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_RINGBUF { return Err(EACCES); }
            let RegVal::Scalar(szb) = regs[3] else { return Err(EACCES); };
            if szb.umax == 0 || szb.umax > MAX_BPF_VALUE_SIZE as u64 { return Err(EACCES); }
            check_mem_readable(regs[2], 0, szb.umax as u32, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_RINGBUF_RESERVE => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_RINGBUF { return Err(EACCES); }
            let RegVal::Scalar(szb) = regs[2] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umin != szb.umax || szb.umax > MAX_BPF_VALUE_SIZE as u64 {
                log_str(log, b"ringbuf_reserve size must be bounded non-zero\n");
                return Err(EACCES);
            }
            if *active_rb >= 8 { return Err(EACCES); }
            *active_rb += 1;
            Ok(RegVal::RingbufOrNull { size: szb.umax as u32 })
        }
        BPF_FUNC_RINGBUF_SUBMIT | BPF_FUNC_RINGBUF_DISCARD => {
            let RegVal::Ringbuf { size: _, off } = regs[1] else {
                log_str(log, b"ringbuf_submit/discard expects non-null ringbuf ptr\n");
                return Err(EACCES);
            };
            if off != 0 || *active_rb == 0 {
                return Err(EACCES);
            }
            *active_rb -= 1;
            Ok(RegVal::NotInit)
        }
        BPF_FUNC_RINGBUF_QUERY => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_RINGBUF { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SKB_LOAD_BYTES | BPF_FUNC_SKB_LOAD_BYTES_RELATIVE => {
            if !is_net_skb_prog(prog_type) || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            let RegVal::Scalar(szb) = regs[4] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umax > MAX_BPF_STACK as u64 { return Err(EACCES); }
            match regs[3] {
                RegVal::Stack(off) => {
                    check_stack_range(off, szb.umax as u32)?;
                    mark_stack_range_init(stack_init, spills, off, szb.umax as u32, nmaps);
                }
                RegVal::CallerStack { frame, off } => {
                    let fidx = frame as usize;
                    if fidx >= frames.len() { return Err(EACCES); }
                    check_stack_range(off, szb.umax as u32)?;
                    let mut fr = frames[fidx];
                    mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, szb.umax as u32, nmaps);
                    vfs::vops::vec_set(frames, fidx, fr);
                }
                _ => return Err(EACCES),
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SKB_STORE_BYTES => {
            if !is_net_skb_prog(prog_type) || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            let RegVal::Scalar(szb) = regs[4] else { return Err(EACCES); };
            if szb.umax == 0 || szb.umax > MAX_BPF_VALUE_SIZE as u64 { return Err(EACCES); }
            check_mem_readable(regs[3], 0, szb.umax as u32, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_L3_CSUM_REPLACE | BPF_FUNC_L4_CSUM_REPLACE | BPF_FUNC_CLONE_REDIRECT
        | BPF_FUNC_GET_CGROUP_CLASSID | BPF_FUNC_SKB_VLAN_PUSH | BPF_FUNC_SKB_VLAN_POP
        | BPF_FUNC_REDIRECT | BPF_FUNC_SKB_UNDER_CGROUP | BPF_FUNC_GET_HASH_RECALC
        | BPF_FUNC_SKB_PULL_DATA | BPF_FUNC_CSUM_UPDATE | BPF_FUNC_SKB_ADJUST_ROOM
        | BPF_FUNC_SKB_CGROUP_ID | BPF_FUNC_SKB_ANCESTOR_CGROUP_ID | BPF_FUNC_GET_SOCKET_COOKIE
        | BPF_FUNC_GET_SOCKET_UID | BPF_FUNC_CSUM_DIFF | BPF_FUNC_REDIRECT_MAP => {
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_XDP_ADJUST_HEAD | BPF_FUNC_XDP_ADJUST_META | BPF_FUNC_XDP_ADJUST_TAIL => {
            if prog_type != BPF_PROG_TYPE_XDP || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SK_REDIRECT_MAP | BPF_FUNC_SK_REDIRECT_HASH => {
            if prog_type != BPF_PROG_TYPE_SK_SKB || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            let RegVal::MapPtr(midx) = regs[2] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            if helper_id == BPF_FUNC_SK_REDIRECT_MAP {
                if map_metas[midx].map_type != BPF_MAP_TYPE_SOCKMAP || !matches!(regs[3], RegVal::Scalar(_)) {
                    return Err(EACCES);
                }
            } else {
                if map_metas[midx].map_type != BPF_MAP_TYPE_SOCKHASH { return Err(EACCES); }
                check_mem_readable(regs[3], 0, map_metas[midx].key_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            }
            if !matches!(regs[4], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_MSG_REDIRECT_MAP | BPF_FUNC_MSG_REDIRECT_HASH => {
            if prog_type != BPF_PROG_TYPE_SK_MSG || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            let RegVal::MapPtr(midx) = regs[2] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            if helper_id == BPF_FUNC_MSG_REDIRECT_MAP {
                if map_metas[midx].map_type != BPF_MAP_TYPE_SOCKMAP || !matches!(regs[3], RegVal::Scalar(_)) {
                    return Err(EACCES);
                }
            } else {
                if map_metas[midx].map_type != BPF_MAP_TYPE_SOCKHASH { return Err(EACCES); }
                check_mem_readable(regs[3], 0, map_metas[midx].key_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            }
            if !matches!(regs[4], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_MSG_APPLY_BYTES | BPF_FUNC_MSG_CORK_BYTES | BPF_FUNC_MSG_PULL_DATA => {
            if prog_type != BPF_PROG_TYPE_SK_MSG || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SOCK_MAP_UPDATE | BPF_FUNC_SOCK_HASH_UPDATE => {
            if prog_type != BPF_PROG_TYPE_SOCK_OPS || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            let RegVal::MapPtr(midx) = regs[2] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            check_mem_readable(regs[3], 0, map_metas[midx].key_size, *stack_init, frames.as_slice(), ctx_sz, map_metas)?;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SETSOCKOPT | BPF_FUNC_GETSOCKOPT => {
            if !matches!(prog_type, BPF_PROG_TYPE_CGROUP_SOCK | BPF_PROG_TYPE_SOCK_OPS | BPF_PROG_TYPE_CGROUP_SOCK_ADDR) {
                return Err(EINVAL);
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_FIB_LOOKUP => {
            if !matches!(regs[1], RegVal::Ctx(_)) { return Err(EACCES); }
            let RegVal::Scalar(szb) = regs[3] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umax > MAX_BPF_STACK as u64 { return Err(EACCES); }
            match regs[2] {
                RegVal::Stack(off) => {
                    check_stack_range(off, szb.umax as u32)?;
                    mark_stack_range_init(stack_init, spills, off, szb.umax as u32, nmaps);
                }
                RegVal::CallerStack { frame, off } => {
                    let fidx = frame as usize;
                    if fidx >= frames.len() { return Err(EACCES); }
                    check_stack_range(off, szb.umax as u32)?;
                    let mut fr = frames[fidx];
                    mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, szb.umax as u32, nmaps);
                    vfs::vops::vec_set(frames, fidx, fr);
                }
                _ => return Err(EACCES),
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SK_STORAGE_GET => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            if !matches!(regs[2], RegVal::SockObj | RegVal::SockPtr(_) | RegVal::Ctx(_)) {
                return Err(EACCES);
            }
            Ok(RegVal::MapValOrNull(midx, 0))
        }
        BPF_FUNC_SK_LOOKUP_TCP | BPF_FUNC_SK_LOOKUP_UDP | BPF_FUNC_SK_FULLSOCK => {
            Ok(RegVal::SockObjOrNull(0))
        }
        BPF_FUNC_LOAD_HDR_OPT => {
            match (regs[2], regs[3]) {
                (RegVal::Stack(off), RegVal::Scalar(szb)) => {
                    if szb.umax > 0 && szb.umax <= MAX_BPF_STACK as u64 {
                        check_stack_range(off, szb.umax as u32)?;
                        mark_stack_range_init(stack_init, spills, off, szb.umax as u32, nmaps);
                    }
                }
                (RegVal::CallerStack { frame, off }, RegVal::Scalar(szb)) => {
                    let fidx = frame as usize;
                    if fidx >= frames.len() { return Err(EACCES); }
                    if szb.umax > 0 && szb.umax <= MAX_BPF_STACK as u64 {
                        check_stack_range(off, szb.umax as u32)?;
                        let mut fr = frames[fidx];
                        mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, off, szb.umax as u32, nmaps);
                        vfs::vops::vec_set(frames, fidx, fr);
                    }
                }
                _ => {}
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_FOR_EACH_MAP_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            let RegVal::FuncPtr(_) = regs[2] else { return Err(EACCES); };
            if !matches!(regs[3], RegVal::Stack(_) | RegVal::CallerStack { .. } | RegVal::MapVal { .. } | RegVal::Scalar(_)) {
                return Err(EACCES);
            }
            if !matches!(regs[4], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SKB_CHANGE_PROTO | BPF_FUNC_SKB_CHANGE_HEAD | BPF_FUNC_SOCK_OPS_CB_FLAGS_SET
        | BPF_FUNC_SK_RELEASE | BPF_FUNC_STORE_HDR_OPT
        | BPF_FUNC_GET_RETVAL | BPF_FUNC_SET_RETVAL => {
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SEND_SIGNAL | BPF_FUNC_SEND_SIGNAL_THREAD => {
            if !matches!(prog_type, BPF_PROG_TYPE_KPROBE | BPF_PROG_TYPE_TRACEPOINT | BPF_PROG_TYPE_PERF_EVENT) {
                return Err(EINVAL);
            }
            if !matches!(regs[1], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        _ => {
            log_str(log, b"unknown/disallowed helper func id=");
            log_u64(log, helper_id as u64);
            log_str(log, b"\n");
            Err(EINVAL)
        }
    }
}

#[inline(never)]
pub open spec fn spec_reg_is_scalar(v: RegVal) -> bool {
    matches!(v, RegVal::Scalar(_))
}

/// Pointers step_alu_insn does arithmetic on.
pub open spec fn spec_reg_is_ptr(v: RegVal) -> bool {
    matches!(v, RegVal::Stack(_) | RegVal::CallerStack { .. } | RegVal::Ctx(_) | RegVal::MapVal { .. }
        | RegVal::Packet { .. } | RegVal::Ringbuf { .. } | RegVal::PacketEnd)
}

/// What step_alu_insn makes of a 64-bit ADD or SUB whose destination holds the
/// pointer `v` and whose scalar operand the checker bounds by [lo, hi] (signed).
pub open spec fn spec_ptr_scalar_alu(op: u8, v: RegVal, lo: int, hi: int, nv: RegVal) -> bool {
    &&& (op == BPF_ADD || op == BPF_SUB)
    &&& match (v, nv) {
        (RegVal::Stack(off), RegVal::Stack(no)) =>
            lo == hi && no == (if op == BPF_ADD { off + lo } else { off - lo }),
        (RegVal::CallerStack { frame, off }, RegVal::CallerStack { frame: nf, off: no }) =>
            nf == frame && lo == hi && no == (if op == BPF_ADD { off + lo } else { off - lo }),
        (RegVal::Ctx(c), RegVal::Ctx(nc)) =>
            lo == hi && nc == (if op == BPF_ADD { c + lo } else { c - lo }),
        (RegVal::MapVal { map_idx, off_min, off_max }, RegVal::MapVal { map_idx: nm, off_min: nlo, off_max: nhi }) =>
            nm == map_idx && (if op == BPF_ADD {
                nlo == off_min + lo && nhi == off_max + hi
            } else {
                nlo == off_min - hi && nhi == off_max - lo
            }),
        (RegVal::Packet { off_min, off_max, range }, RegVal::Packet { off_min: nlo, off_max: nhi, range: nr }) =>
            op == BPF_ADD && nr == range && nlo == off_min + lo && nhi == off_max + hi,
        (RegVal::Ringbuf { size, off }, RegVal::Ringbuf { size: ns, off: no }) =>
            op == BPF_ADD && ns == size && lo == hi && no == off + lo,
        _ => false,
    }
}

/// The word the interpreters use as source operand: the register, or the
/// immediate, sign-extended for BPF_ALU64 (and as BPF_END's width).
pub open spec fn spec_alu_src_word(ins: BpfInsn, src_val: u64) -> u64 {
    if ins.spec_op() == BPF_END {
        (ins.imm as i64) as u64
    } else if ins.spec_is_src_reg() {
        src_val
    } else if ins.spec_class() == BPF_ALU64 {
        (ins.imm as i64) as u64
    } else {
        (ins.imm as u32) as u64
    }
}

/// An accepted ALU step of the checker follows the interpreters. If the old
/// registers describe the words `x` (dst) and `y` (src), the new dst describes
/// what spec_alu_step_word makes of them: for every step on a scalar and every
/// MOV, a pointer's included. A scalar stays a scalar, so arithmetic never makes
/// a pointer out of a number, and no other register changes. (A pointer plus or
/// minus a scalar is spec_ptr_scalar_alu's, in step_alu_insn's contract.)
pub open spec fn spec_alu_step_sound(ins: BpfInsn, regs: [RegVal; 11], new: [RegVal; 11]) -> bool {
    let dst = ins.spec_dst() as int;
    let src = ins.spec_src() as int;
    let is64 = ins.spec_class() == BPF_ALU64;
    let op = ins.spec_op();
    let off = if op == BPF_END {
        if is64 || ins.spec_is_src_reg() { 1i16 } else { 0i16 }
    } else {
        ins.off
    };
    &&& (op == BPF_MOV || regs[dst] is Scalar) ==> forall|x: u64, y: u64, env: BpfConcEnv|
        #[trigger] spec_reg_concretizes(regs[dst], x as int, env) && #[trigger] spec_reg_concretizes(regs[src], y as int, env)
        && (dst == src ==> x == y) ==>
        (spec_alu_step_word(is64, op, off, x, spec_alu_src_word(ins, y)) matches Some(v) ==>
            spec_reg_concretizes(new[dst], v as int, env))
    &&& (op != BPF_MOV && regs[dst] is Scalar) ==> new[dst] is Scalar
    &&& forall|r: int| 0 <= r < 11 && r != dst ==> #[trigger] new[r] == regs[r]
}

fn step_alu_insn(
    ins: BpfInsn,
    pc: usize,
    _n: usize,
    dst: usize,
    src: usize,
    ctx_sz: i64,
    map_metas: &[BpfMapMeta],
    st: &mut PathState,
    log: &mut Vec<u8>,
) -> (res: Result<(), i32>)
    requires
        dst < 10 && src < 11,
        pc + 1 < _n,
        0 <= ctx_sz && ctx_sz <= 4096,
        dst == ins.spec_dst() && src == ins.spec_src(),
        old(st).spec_wf(_n as nat, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        final(st).spec_wf(_n as nat, map_metas@.len()),
        // An accepted ALU step on a pointer (other than overwriting it with
        // MOV) is 64-bit, and either moves the pointer as spec_ptr_scalar_alu
        // says or, for pointer minus pointer, yields a scalar.
        (res.is_ok() && ins.spec_op() != BPF_MOV && spec_reg_is_ptr(old(st).regs[dst as int])) ==> (
            ins.spec_class() == BPF_ALU64
            && (ins.spec_is_src_reg() ==> match old(st).regs[src as int] {
                RegVal::Scalar(b) => spec_ptr_scalar_alu(ins.spec_op(), old(st).regs[dst as int], b.smin as int,
                    b.smax as int, final(st).regs[dst as int]),
                _ => ins.spec_op() == BPF_SUB && spec_reg_is_scalar(final(st).regs[dst as int]),
            })
            && (!ins.spec_is_src_reg() ==> spec_ptr_scalar_alu(ins.spec_op(), old(st).regs[dst as int],
                ins.imm as int, ins.imm as int, final(st).regs[dst as int]))
        ),
        res.is_ok() ==> spec_alu_step_sound(ins, old(st).regs, final(st).regs),
{
    let is64 = ins.class() == BPF_ALU64;
    let op = ins.op();
    if op == BPF_END {
        let RegVal::Scalar(sb) = st.regs[dst] else {
            log_str(log, b"BPF_END requires scalar\n");
            return Err(EACCES);
        };
        let bw = scalar_const(ins.imm as i64);
        // BPF_ALU64 swaps bytes whatever the source bit says (bswap)
        let end_off: i16 = if is64 || ins.is_src_reg() { 1 } else { 0 };
        st.regs[dst] = RegVal::Scalar(scalar_alu_bounds(is64, BPF_END, end_off, sb, bw));
    } else if op == BPF_MOV {
        let src_v = if ins.is_src_reg() {
            if matches!(st.regs[src], RegVal::NotInit) {
                log_str(log, b"uninitialized src register in MOV\n");
                return Err(EACCES);
            }
            st.regs[src]
        } else if is64 {
            RegVal::Scalar(scalar_const(ins.imm as i64))
        } else {
            #[verifier::truncate]
            let imm32 = ins.imm as u32;
            RegVal::Scalar(scalar_uconst(imm32 as u64))
        };
        if ins.off != 0 {
            let RegVal::Scalar(sb) = src_v else {
                return Err(EACCES);
            };
            st.regs[dst] = RegVal::Scalar(scalar_alu_bounds(is64, BPF_MOV, ins.off, sb, sb));
        } else {
            st.regs[dst] = match (is64, src_v) {
                (false, RegVal::Scalar(sb)) => RegVal::Scalar(scalar_alu_bounds(false, BPF_MOV, 0, sb, sb)),
                (false, _) => RegVal::Scalar(scalar_range_nonneg(0, 0xffff_ffff)),
                (true, v) => v,
            };
        }
    } else if op == BPF_NEG {
        let RegVal::Scalar(sb) = st.regs[dst] else {
            return Err(EACCES);
        };
        st.regs[dst] = RegVal::Scalar(scalar_alu_bounds(is64, BPF_NEG, 0, sb, scalar_const(0)));
    } else {
        let rhs = if ins.is_src_reg() {
            if matches!(st.regs[src], RegVal::NotInit) {
                return Err(EACCES);
            }
            st.regs[src]
        } else if is64 {
            RegVal::Scalar(scalar_const(ins.imm as i64))
        } else {
            #[verifier::truncate]
            let imm32 = ins.imm as u32;
            RegVal::Scalar(scalar_uconst(imm32 as u64))
        };
        match (st.regs[dst], rhs) {
            (RegVal::Scalar(a), RegVal::Scalar(b)) => {
                st.regs[dst] = RegVal::Scalar(scalar_alu_bounds(is64, op, ins.off, a, b));
            }
            (RegVal::Stack(off), RegVal::Scalar(b)) => {
                if !is64 || !matches!(op, BPF_ADD | BPF_SUB) || b.smin != b.smax {
                    return Err(EACCES);
                }
                let Some(no) = (if op == BPF_ADD { off.checked_add(b.smin) } else { off.checked_sub(b.smin) }) else {
                    return Err(EACCES);
                };
                if no < -MAX_BPF_STACK || no > 0 {
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::Stack(no);
            }
            (RegVal::CallerStack { frame, off }, RegVal::Scalar(b)) => {
                if !is64 || !matches!(op, BPF_ADD | BPF_SUB) || b.smin != b.smax {
                    return Err(EACCES);
                }
                let Some(no) = (if op == BPF_ADD { off.checked_add(b.smin) } else { off.checked_sub(b.smin) }) else {
                    return Err(EACCES);
                };
                if no < -MAX_BPF_STACK || no > 0 {
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::CallerStack { frame, off: no };
            }
            (RegVal::Ctx(coff), RegVal::Scalar(b)) => {
                if !is64 || !matches!(op, BPF_ADD | BPF_SUB) || b.smin != b.smax {
                    return Err(EACCES);
                }
                let Some(no) = (if op == BPF_ADD { coff.checked_add(b.smin) } else { coff.checked_sub(b.smin) }) else {
                    return Err(EACCES);
                };
                if no < 0 || no > ctx_sz {
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::Ctx(no);
            }
            (RegVal::MapVal { map_idx, off_min, off_max }, RegVal::Scalar(b)) => {
                if !is64 || !matches!(op, BPF_ADD | BPF_SUB) {
                    return Err(EACCES);
                }
                let vsz = map_metas[map_idx].value_size as i64;
                let (nlo, nhi) = if op == BPF_ADD {
                    match (off_min.checked_add(b.smin), off_max.checked_add(b.smax)) {
                        (Some(l), Some(h)) => (l, h),
                        _ => return Err(EACCES),
                    }
                } else {
                    match (off_min.checked_sub(b.smax), off_max.checked_sub(b.smin)) {
                        (Some(l), Some(h)) => (l, h),
                        _ => return Err(EACCES),
                    }
                };
                if nlo < 0 || nlo > nhi || nhi > vsz {
                    log_str(log, b"map_value pointer arithmetic out of bounds\n");
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::MapVal { map_idx, off_min: nlo, off_max: nhi };
            }
            (RegVal::Packet { off_min, off_max, range }, RegVal::Scalar(b)) => {
                if !is64 || op != BPF_ADD {
                    return Err(EACCES);
                }
                let (Some(nlo), Some(nhi)) = (off_min.checked_add(b.smin), off_max.checked_add(b.smax)) else {
                    return Err(EACCES);
                };
                if nlo < 0 || nlo > nhi || nhi > 65536 {
                    log_str(log, b"packet pointer arithmetic out of bounds\n");
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::Packet { off_min: nlo, off_max: nhi, range };
            }
            (RegVal::Ringbuf { size, off }, RegVal::Scalar(b)) => {
                if !is64 || op != BPF_ADD || b.smin != b.smax {
                    log_str(log, b"disallowed ALU pointer arithmetic\n");
                    return Err(EACCES);
                }
                let Some(no) = off.checked_add(b.smin) else {
                    return Err(EACCES);
                };
                if no < 0 || no > (size as i64) {
                    log_str(log, b"ringbuf pointer arithmetic out of bounds\n");
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::Ringbuf { size, off: no };
            }
            (RegVal::PacketEnd, RegVal::Packet { .. })
            | (RegVal::Packet { .. }, RegVal::Packet { .. })
            | (RegVal::PacketEnd, RegVal::PacketEnd)
            | (RegVal::Stack(_), RegVal::Stack(_))
            | (RegVal::CallerStack { .. }, RegVal::CallerStack { .. }) => {
                if !is64 || op != BPF_SUB {
                    log_str(log, b"disallowed ALU pointer arithmetic\n");
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::Scalar(scalar_unknown());
            }
            _ => {
                log_str(log, b"disallowed ALU pointer arithmetic\n");
                return Err(EACCES);
            }
        }
    }
    st.pc = pc + 1;
    Ok(())
}

pub open spec fn spec_mem_access_safe(
    ins: BpfInsn,
    regs: [RegVal; 11],
    prog_type: u32,
    ctx_sz: i64,
    map_metas: Seq<BpfMapMeta>,
) -> bool {
    let dst = ins.spec_dst();
    let src = ins.spec_src();
    let cls = ins.spec_class();
    let sz = spec_mem_bytes(ins.spec_size());
    let ptr_reg = if cls == BPF_LDX { regs[src as int] } else { regs[dst as int] };
    let src_reg = regs[src as int];
    &&& sz == 1 || sz == 2 || sz == 4 || sz == 8
    &&& dst < 11 && src < 11
    &&& (cls == BPF_STX ==> !matches!(src_reg, RegVal::NotInit))
    &&& if ins.spec_mode() == BPF_ATOMIC {
        match ptr_reg {
            RegVal::Stack(off) => {
                let lo = off + (ins.off as int);
                -MAX_BPF_STACK <= lo && lo + (sz as int) <= 0 && (lo % (sz as int)) == 0
            }
            RegVal::CallerStack { off, .. } => {
                let lo = off + (ins.off as int);
                -MAX_BPF_STACK <= lo && lo + (sz as int) <= 0 && (lo % (sz as int)) == 0
            }
            RegVal::MapVal { map_idx, off_min, off_max } => {
                let lo = off_min + (ins.off as int);
                let hi = off_max + (ins.off as int);
                map_idx < map_metas.len()
                    && 0 <= lo
                    && hi + (sz as int) <= (map_metas[map_idx as int].value_size as int)
                    && (lo % (sz as int)) == 0
            }
            _ => false,
        }
    } else {
        match ptr_reg {
            RegVal::Stack(off) => {
                let lo = off + (ins.off as int);
                -MAX_BPF_STACK <= lo && lo + (sz as int) <= 0
            }
            RegVal::CallerStack { off, .. } => {
                let lo = off + (ins.off as int);
                -MAX_BPF_STACK <= lo && lo + (sz as int) <= 0
            }
            RegVal::Ctx(coff) => {
                let lo = coff + (ins.off as int);
                0 <= lo && lo + (sz as int) <= ctx_sz && ctx_sz <= 4096
                    && (cls != BPF_LDX ==> (
                        spec_ctx_field_writable(prog_type, lo, sz as int)
                        && (cls != BPF_STX || matches!(src_reg, RegVal::Scalar(_)))
                    ))
            }
            RegVal::MapVal { map_idx, off_min, off_max } => {
                let lo = off_min + (ins.off as int);
                let hi = off_max + (ins.off as int);
                map_idx < map_metas.len()
                    && 0 <= lo
                    && hi + (sz as int) <= (map_metas[map_idx as int].value_size as int)
            }
            RegVal::Packet { off_min, off_max, range } => {
                let lo = off_min + (ins.off as int);
                let hi = off_max + (ins.off as int);
                0 <= lo && hi + (sz as int) <= range && range <= 65536
            }
            RegVal::Ringbuf { size, off } => {
                let lo = off + (ins.off as int);
                1 <= size && size <= MAX_BPF_VALUE_SIZE && 0 <= lo && lo + (sz as int) <= (size as int)
            }
            RegVal::SockObj | RegVal::SockPtr(_) => {
                cls == BPF_LDX && 0 <= (ins.off as int) && (ins.off as int) + (sz as int) <= 80
            }
            _ => false,
        }
    }
}

fn verified_mem_bytes(sz: u8) -> (res: Result<i64, i32>)
    ensures
        res.is_ok() ==> (
            res.unwrap() == spec_mem_bytes(sz)
            && (res.unwrap() == 1i64 || res.unwrap() == 2i64 || res.unwrap() == 4i64 || res.unwrap() == 8i64)
        ),
{
    match sz {
        0x10 => Ok(1),
        0x08 => Ok(2),
        0x00 => Ok(4),
        0x18 => Ok(8),
        _ => Err(EINVAL),
    }
}

#[inline(never)]
fn step_mem_insn(
    ins: BpfInsn,
    pc: usize,
    _n: usize,
    dst: usize,
    src: usize,
    prog_type: u32,
    ctx_sz: i64,
    map_metas: &[BpfMapMeta],
    st: &mut PathState,
    log: &mut Vec<u8>,
) -> (res: Result<(), i32>)
    requires
        dst < 11 && src < 11,
        ins.spec_dst() == dst && ins.spec_src() == src,
        ins.spec_class() == BPF_LDX || ins.spec_class() == BPF_ST || ins.spec_class() == BPF_STX,
        ins.spec_class() == BPF_LDX ==> dst != 10,
        pc + 1 < _n,
        0 <= ctx_sz && ctx_sz <= 4096,
        old(st).spec_wf(_n as nat, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        final(st).spec_wf(_n as nat, map_metas@.len()),
        res.is_ok() ==> spec_mem_access_safe(ins, old(st).regs, prog_type, ctx_sz, map_metas@),
{
    let nmaps = map_metas.len();
    let sz = verified_mem_bytes(ins.size())?;
    let ptr_reg = if ins.class() == BPF_LDX { src } else { dst };
    if ins.class() == BPF_STX && matches!(st.regs[src], RegVal::NotInit) {
        return Err(EACCES);
    }
    if ins.mode() == BPF_ATOMIC {
        match st.regs[ptr_reg] {
            RegVal::Stack(off) => {
                let lo = check_stack_access(off, ins.off, sz)?;
                if !check_stack_align(lo, sz) || !check_stack_range_init(st.stack_init, lo, sz as u32) {
                    return Err(EACCES);
                }
                let slot = ((lo + MAX_BPF_STACK) / 8) as u8;
                spills_clear(&mut st.spills, slot, nmaps);
            }
            RegVal::CallerStack { frame, off } => {
                let fidx = frame as usize;
                if fidx >= st.frames.len() { return Err(EACCES); }
                let lo = check_stack_access(off, ins.off, sz)?;
                if !check_stack_align(lo, sz) || !check_stack_range_init(st.frames[fidx].stack_init, lo, sz as u32) {
                    return Err(EACCES);
                }
                let slot = ((lo + MAX_BPF_STACK) / 8) as u8;
                let mut fr = st.frames[fidx];
                spills_clear(&mut fr.spills, slot, nmaps);
                vfs::vops::vec_set(&mut st.frames, fidx, fr);
            }
            RegVal::MapVal { map_idx, off_min, off_max } => {
                if map_idx >= map_metas.len() { return Err(EACCES); }
                let vsz = map_metas[map_idx].value_size as i64;
                let lo = off_min + (ins.off as i64);
                let hi = off_max + (ins.off as i64);
                if lo < 0 || hi + sz > vsz || !check_stack_align(lo, sz) {
                    return Err(EACCES);
                }
            }
            _ => return Err(EACCES),
        }
        if (ins.imm & BPF_ATOMIC_FETCH) != 0 || ins.imm == BPF_ATOMIC_XCHG || ins.imm == BPF_ATOMIC_CMPXCHG {
            if ins.imm == BPF_ATOMIC_CMPXCHG {
                if matches!(st.regs[0], RegVal::NotInit) { return Err(EACCES); }
                st.regs[0] = RegVal::Scalar(scalar_unknown());
            } else {
                if src == 10 { return Err(EACCES); }
                st.regs[src] = RegVal::Scalar(scalar_unknown());
            }
        }
    } else {
        match st.regs[ptr_reg] {
            RegVal::Stack(off) => {
                let lo = check_stack_access(off, ins.off, sz)?;
                let slot = ((lo + MAX_BPF_STACK) / 8) as u8;
                if ins.class() == BPF_LDX {
                    if !check_stack_range_init(st.stack_init, lo, sz as u32) {
                        log_str(log, b"invalid read from uninitialized stack\n");
                        return Err(EACCES);
                    }
                    if sz == 8 && check_stack_align(lo, 8) && ins.mode() == BPF_MEM {
                        if let Some(spv) = spills_get(&st.spills, slot, nmaps) {
                            st.regs[dst] = spv;
                        } else {
                            st.regs[dst] = RegVal::Scalar(scalar_unknown());
                        }
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else {
                    mark_stack_range_init(&mut st.stack_init, &mut st.spills, lo, sz as u32, nmaps);
                    if ins.class() == BPF_STX && sz == 8 && check_stack_align(lo, 8) {
                        let keep_spill = match st.regs[src] {
                            RegVal::NotInit => false,
                            RegVal::Scalar(b) => b.umin != 0 || b.umax != u64::MAX || b.smin != i64::MIN || b.smax != i64::MAX,
                            _ => true,
                        };
                        if keep_spill {
                            spills_set(&mut st.spills, slot, st.regs[src], nmaps);
                        } else {
                            spills_clear(&mut st.spills, slot, nmaps);
                        }
                    }
                }
            }
            RegVal::CallerStack { frame, off } => {
                let fidx = frame as usize;
                if fidx >= st.frames.len() {
                    return Err(EACCES);
                }
                let lo = check_stack_access(off, ins.off, sz)?;
                if ins.class() == BPF_LDX {
                    if !check_stack_range_init(st.frames[fidx].stack_init, lo, sz as u32) {
                        log_str(log, b"invalid read from uninitialized caller stack\n");
                        return Err(EACCES);
                    }
                    st.regs[dst] = RegVal::Scalar(scalar_unknown());
                } else {
                    let mut fr = st.frames[fidx];
                    mark_stack_range_init(&mut fr.stack_init, &mut fr.spills, lo, sz as u32, nmaps);
                    vfs::vops::vec_set(&mut st.frames, fidx, fr);
                }
            }
            RegVal::Ctx(coff) => {
                let lo = coff + (ins.off as i64);
                if lo < 0 || lo + sz > ctx_sz {
                    log_str(log, b"invalid bpf_context access off=");
                    log_u64(log, lo as u64);
                    log_str(log, b"\n");
                    return Err(EACCES);
                }
                if ins.class() != BPF_LDX {
                    if !ctx_field_writable(prog_type, lo, sz)
                        || (ins.class() == BPF_STX && !matches!(st.regs[src], RegVal::Scalar(_)))
                    {
                        return Err(EACCES);
                    }
                } else if prog_type == BPF_PROG_TYPE_XDP || prog_type == BPF_PROG_TYPE_SK_MSG {
                    // sk_msg_md's are 64-bit; XDP's 32-bit loads are rewritten
                    // to load the whole pointer (ctx_pkt_ldx)
                    let whole = sz == 8 || (sz == 4 && prog_type == BPF_PROG_TYPE_XDP);
                    if lo == 0 && whole {
                        st.regs[dst] = RegVal::Packet { off_min: 0, off_max: 0, range: 0 };
                    } else if lo == 8 && whole {
                        st.regs[dst] = RegVal::PacketEnd;
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else if is_net_skb_prog(prog_type) {
                    if lo == 76 && (sz == 4 || sz == 8) {
                        st.regs[dst] = RegVal::Packet { off_min: 0, off_max: 0, range: 0 };
                    } else if lo == 80 && (sz == 4 || sz == 8) {
                        st.regs[dst] = RegVal::PacketEnd;
                    } else if lo == 168 && sz == 8 {
                        let new_tag = (pc + 1) as u32;
                        let mut rk: usize = 0;
                        while rk < 10
                            invariant
                                0 <= rk <= 10,
                                st.spec_wf(_n as nat, nmaps as nat),
                            decreases 10 - rk,
                        {
                            if let RegVal::SockObjOrNull(t) = st.regs[rk] {
                                if t == new_tag { st.regs[rk] = RegVal::SockObjOrNull(0); }
                            }
                            rk += 1;
                        }
                        let mut si: usize = 0;
                        let slen = st.spills.n;
                        while si < slen && si < 32
                            invariant
                                0 <= si <= 32,
                                slen == st.spills.n,
                                st.spills.spec_wf(nmaps as nat),
                            decreases 32 - si,
                        {
                            if let RegVal::SockObjOrNull(t) = st.spills.val[si] {
                                if t == new_tag { st.spills.val[si] = RegVal::SockObjOrNull(0); }
                            }
                            si += 1;
                        }
                        untag_frames(st, new_tag, _n, nmaps);
                        st.regs[dst] = RegVal::SockObjOrNull(new_tag);
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else if prog_type == BPF_PROG_TYPE_SOCK_OPS {
                    if lo == 184 && sz == 8 {
                        let new_tag = (pc + 1) as u32;
                        let mut rk: usize = 0;
                        while rk < 10
                            invariant
                                0 <= rk <= 10,
                                st.spec_wf(_n as nat, nmaps as nat),
                            decreases 10 - rk,
                        {
                            if let RegVal::SockObjOrNull(t) = st.regs[rk] {
                                if t == new_tag { st.regs[rk] = RegVal::SockObjOrNull(0); }
                            }
                            rk += 1;
                        }
                        let mut si: usize = 0;
                        let slen = st.spills.n;
                        while si < slen && si < 32
                            invariant
                                0 <= si <= 32,
                                slen == st.spills.n,
                                st.spills.spec_wf(nmaps as nat),
                            decreases 32 - si,
                        {
                            if let RegVal::SockObjOrNull(t) = st.spills.val[si] {
                                if t == new_tag { st.spills.val[si] = RegVal::SockObjOrNull(0); }
                            }
                            si += 1;
                        }
                        untag_frames(st, new_tag, _n, nmaps);
                        st.regs[dst] = RegVal::SockObjOrNull(new_tag);
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else if prog_type == BPF_PROG_TYPE_CGROUP_SOCKOPT {
                    if lo == 0 && sz == 8 {
                        st.regs[dst] = RegVal::SockObj;
                    } else if lo == 8 && sz == 8 {
                        st.regs[dst] = RegVal::Packet { off_min: 0, off_max: 0, range: 0 };
                    } else if lo == 16 && sz == 8 {
                        st.regs[dst] = RegVal::PacketEnd;
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else {
                    st.regs[dst] = RegVal::Scalar(scalar_unknown());
                }
            }
            RegVal::MapVal { map_idx, off_min, off_max } => {
                if map_idx >= map_metas.len() { return Err(EACCES); }
                let vsz = map_metas[map_idx].value_size as i64;
                let lo = off_min + (ins.off as i64);
                let hi = off_max + (ins.off as i64);
                if lo < 0 || hi + sz > vsz {
                    log_str(log, b"invalid map_value access\n");
                    return Err(EACCES);
                }
                if ins.class() == BPF_LDX {
                    st.regs[dst] = RegVal::Scalar(scalar_unknown());
                }
            }
            RegVal::Packet { off_min, off_max, range } => {
                let lo = off_min + (ins.off as i64);
                let hi = off_max + (ins.off as i64);
                if lo < 0 || hi + sz > range {
                    log_str(log, b"invalid packet access outside data_end check\n");
                    return Err(EACCES);
                }
                if ins.class() == BPF_LDX {
                    st.regs[dst] = RegVal::Scalar(scalar_unknown());
                }
            }
            RegVal::Ringbuf { size, off } => {
                let lo = off + (ins.off as i64);
                if lo < 0 || lo + sz > (size as i64) {
                    return Err(EACCES);
                }
                if ins.class() == BPF_LDX {
                    st.regs[dst] = RegVal::Scalar(scalar_unknown());
                }
            }
            RegVal::SockObj | RegVal::SockPtr(_) => {
                if ins.class() != BPF_LDX {
                    return Err(EACCES);
                }
                let lo = ins.off as i64;
                if lo < 0 || lo + sz > 80 {
                    return Err(EACCES);
                }
                st.regs[dst] = RegVal::Scalar(scalar_unknown());
            }
            _ => {
                log_str(log, b"invalid memory access base ptr\n");
                return Err(EACCES);
            }
        }
    }
    st.pc = pc + 1;
    Ok(())
}

#[inline(never)]
fn widen_state_against_prev(
    st: &mut PathState,
    prev: &PathSnap,
    aggressive: bool,
    _n: usize,
    _nmaps: usize,
)
    requires
        old(st).spec_wf(_n as nat, _nmaps as nat),
        prev.spec_wf(_nmaps as nat),
    ensures
        final(st).spec_wf(_n as nat, _nmaps as nat),
        final(st).pc == old(st).pc,
{
    let mut r: usize = 0;
    while r < 10
        invariant
            0 <= r <= 10,
            st.spec_wf(_n as nat, _nmaps as nat),
            st.pc == old(st).pc,
            prev.spec_wf(_nmaps as nat),
        decreases 10 - r,
    {
        match (prev.regs[r], st.regs[r]) {
            (RegVal::Scalar(pb), RegVal::Scalar(sb)) => {
                if !scalar_subsumes(pb, sb) {
                    st.regs[r] = RegVal::Scalar(if aggressive {
                        scalar_unknown()
                    } else {
                        scalar_join(pb, sb)
                    });
                }
            }
            (RegVal::MapValOrNull(m1, t1), RegVal::MapValOrNull(m2, t2)) => {
                if m1 == m2 && t1 != t2 {
                    st.regs[r] = RegVal::MapValOrNull(m1, 0);
                }
            }
            (RegVal::SockOrNull(m1, t1), RegVal::SockOrNull(m2, t2)) => {
                if m1 == m2 && t1 != t2 {
                    st.regs[r] = RegVal::SockOrNull(m1, 0);
                }
            }
            (RegVal::SockObjOrNull(t1), RegVal::SockObjOrNull(t2)) => {
                if t1 != t2 {
                    st.regs[r] = RegVal::SockObjOrNull(0);
                }
            }
            _ => {}
        }
        r += 1;
    }
    if aggressive {
        let mut si: usize = 0;
        let slen = st.spills.n;
        while si < slen && si < 32
            invariant
                0 <= si <= 32,
                slen == st.spills.n,
                st.spec_wf(_n as nat, _nmaps as nat),
                st.pc == old(st).pc,
            decreases 32 - si,
        {
            match st.spills.val[si] {
                RegVal::Scalar(_) => {
                    st.spills.val[si] = RegVal::NotInit;
                }
                RegVal::MapValOrNull(m, t) => {
                    if t != 0 { st.spills.val[si] = RegVal::MapValOrNull(m, 0); }
                }
                RegVal::SockOrNull(m, t) => {
                    if t != 0 { st.spills.val[si] = RegVal::SockOrNull(m, 0); }
                }
                RegVal::SockObjOrNull(t) => {
                    if t != 0 { st.spills.val[si] = RegVal::SockObjOrNull(0); }
                }
                _ => {}
            }
            si += 1;
        }
    }
}

/// Where each instruction's function begins: 0, a BPF_PSEUDO_CALL target or a
/// callback's first instruction (add_subprog_and_kfunc()). A function is the
/// run of instructions up to the next such start.
#[inline(never)]
fn subprog_starts(insns: &[BpfInsn], is_ld_imm_hi: &[bool]) -> (res: Vec<usize>)
    requires
        1 <= insns@.len() && insns@.len() <= MAX_BPF_INSNS,
        is_ld_imm_hi@.len() == insns@.len(),
    ensures
        res@.len() == insns@.len(),
{
    let n = insns.len();
    let mut entry = make_vec_bool(n, false);
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            n == insns@.len(),
            n <= MAX_BPF_INSNS,
            is_ld_imm_hi@.len() == n,
            entry@.len() == n,
        decreases n - k,
    {
        if !is_ld_imm_hi[k] {
            let ins = insns[k];
            let is_ref = (ins.code == 0x18 && ins.src() == BPF_PSEUDO_FUNC)
                || (ins.class() == BPF_JMP && ins.op() == BPF_CALL && ins.src() == BPF_PSEUDO_CALL);
            if is_ref {
                if let Some(t) = branch_target_i32(k, ins.imm, n) {
                    vfs::vops::vec_set(&mut entry, t, true);
                }
            }
        }
        k += 1;
    }
    let mut starts = make_vec_usize(n, 0);
    let mut cur: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n <= MAX_BPF_INSNS,
            entry@.len() == n,
            starts@.len() == n,
        decreases n - i,
    {
        if entry[i] {
            cur = i;
        }
        vfs::vops::vec_set(&mut starts, i, cur);
        i += 1;
    }
    starts
}

/// check_subprogs(): a jump stays inside its function, and a function's last
/// instruction is an exit or an unconditional jump. The JIT gives each
/// function its own frame, so code shared between two would run with the
/// wrong one.
#[inline(never)]
fn check_subprogs(insns: &[BpfInsn], is_ld_imm_hi: &[bool], log: &mut Vec<u8>) -> (res: Result<(), i32>)
    requires
        1 <= insns@.len() && insns@.len() <= MAX_BPF_INSNS,
        is_ld_imm_hi@.len() == insns@.len(),
    ensures
        res.is_err() ==> res == Err::<(), i32>(EINVAL),
{
    let n = insns.len();
    let starts = subprog_starts(insns, is_ld_imm_hi);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == insns@.len(),
            n <= MAX_BPF_INSNS,
            is_ld_imm_hi@.len() == n,
            starts@.len() == n,
        decreases n - i,
    {
        let ins = insns[i];
        let is_jmp = !is_ld_imm_hi[i] && (ins.class() == BPF_JMP || ins.class() == BPF_JMP32);
        let op = ins.op();
        if is_jmp && op != BPF_CALL && op != BPF_EXIT {
            let tgt = if op == BPF_JA && ins.class() == BPF_JMP32 {
                branch_target_i32(i, ins.imm, n)
            } else {
                branch_target(i, ins.off, n)
            };
            let inside = match tgt {
                Some(t) => starts[t] == starts[i],
                None => false,
            };
            if !inside {
                log_str(log, b"jump out of range from insn ");
                log_u64(log, i as u64);
                log_str(log, b"\n");
                return Err(EINVAL);
            }
        }
        if (i + 1 == n || starts[i + 1] != starts[i]) && !(is_jmp && (op == BPF_EXIT || op == BPF_JA)) {
            log_str(log, b"last insn is not an exit or jmp\n");
            return Err(EINVAL);
        }
        i += 1;
    }
    Ok(())
}

#[inline(never)]
fn compute_cfg_flags(insns: &[BpfInsn], is_ld_imm_hi: &[bool]) -> (res: (Vec<bool>, Vec<bool>))
    requires
        1 <= insns@.len() && insns@.len() <= MAX_BPF_INSNS,
        is_ld_imm_hi@.len() == insns@.len(),
    ensures
        res.0@.len() == insns@.len(),
        res.1@.len() == insns@.len(),
{
    let n = insns.len();
    let mut is_join = make_vec_bool(n, false);
    let mut is_loop_hdr = make_vec_bool(n, false);
    let mut pc: usize = 0;
    while pc < n
        invariant
            0 <= pc <= n,
            n == insns@.len(),
            n <= MAX_BPF_INSNS,
            is_ld_imm_hi@.len() == n,
            is_join@.len() == n,
            is_loop_hdr@.len() == n,
        decreases n - pc,
    {
        if !is_ld_imm_hi[pc] {
            let ins = insns[pc];
            let cls = ins.class();
            if cls == BPF_JMP || cls == BPF_JMP32 {
                let op = ins.op();
                if op == BPF_JA {
                    let tgt_opt = if cls == BPF_JMP {
                        branch_target(pc, ins.off, n)
                    } else {
                        branch_target_i32(pc, ins.imm, n)
                    };
                    if let Some(t) = tgt_opt {
                        vfs::vops::vec_set(&mut is_join, t, true);
                        if t <= pc {
                            vfs::vops::vec_set(&mut is_loop_hdr, t, true);
                        }
                    }
                } else if op == BPF_CALL {
                    if ins.src() == BPF_PSEUDO_CALL {
                        if let Some(t) = branch_target_i32(pc, ins.imm, n) {
                            vfs::vops::vec_set(&mut is_join, t, true);
                            vfs::vops::vec_set(&mut is_loop_hdr, t, true);
                        }
                    }
                } else if op != BPF_EXIT {
                    if let Some(t) = branch_target(pc, ins.off, n) {
                        vfs::vops::vec_set(&mut is_join, t, true);
                        if t <= pc {
                            vfs::vops::vec_set(&mut is_loop_hdr, t, true);
                        }
                    }
                }
            }
        }
        pc += 1;
    }
    (is_join, is_loop_hdr)
}

#[inline(never)]
fn propagate_packet_range(
    regs: &mut [RegVal; 11],
    spills: &mut StackSpills,
    min_r: i64,
    narrow_tag: u32,
    _nmaps: usize,
)
    requires
        0 <= min_r && min_r <= 65536,
        spec_regs_wf(*old(regs), _nmaps as nat),
        spec_r10_frame_ptr(*old(regs)),
        old(spills).spec_wf(_nmaps as nat),
    ensures
        spec_regs_wf(*final(regs), _nmaps as nat),
        spec_r10_frame_ptr(*final(regs)),
        final(spills).spec_wf(_nmaps as nat),
{
    let mut ri: usize = 0;
    while ri < 10
        invariant
            0 <= ri <= 10,
            0 <= min_r && min_r <= 65536,
            spec_regs_wf(*regs, _nmaps as nat),
            spec_r10_frame_ptr(*regs),
        decreases 10 - ri,
    {
        if min_r > 0 {
            if let RegVal::Packet { off_min, off_max, range } = regs[ri] {
                let nr = if range < min_r { min_r } else { range };
                regs[ri] = RegVal::Packet { off_min, off_max, range: nr };
            }
        }
        if narrow_tag > 0 {
            match regs[ri] {
                RegVal::MapValOrNull(midx, t) => {
                    if t == narrow_tag {
                        regs[ri] = RegVal::MapVal { map_idx: midx, off_min: 0, off_max: 0 };
                    }
                }
                RegVal::SockOrNull(midx, t) => {
                    if t == narrow_tag {
                        regs[ri] = RegVal::SockPtr(midx);
                    }
                }
                RegVal::SockObjOrNull(t) => {
                    if t == narrow_tag {
                        regs[ri] = RegVal::SockObj;
                    }
                }
                _ => {}
            }
        }
        ri += 1;
    }
    let slen = spills.n;
    let mut si: usize = 0;
    while si < slen && si < 32
        invariant
            0 <= si <= 32,
            slen == spills.n,
            0 <= min_r && min_r <= 65536,
            spills.spec_wf(_nmaps as nat),
        decreases 32 - si,
    {
        if min_r > 0 {
            if let RegVal::Packet { off_min, off_max, range } = spills.val[si] {
                let nr = if range < min_r { min_r } else { range };
                spills.val[si] = RegVal::Packet { off_min, off_max, range: nr };
            }
        }
        if narrow_tag > 0 {
            match spills.val[si] {
                RegVal::MapValOrNull(midx, t) => {
                    if t == narrow_tag {
                        spills.val[si] = RegVal::MapVal { map_idx: midx, off_min: 0, off_max: 0 };
                    }
                }
                RegVal::SockOrNull(midx, t) => {
                    if t == narrow_tag {
                        spills.val[si] = RegVal::SockPtr(midx);
                    }
                }
                RegVal::SockObjOrNull(t) => {
                    if t == narrow_tag {
                        spills.val[si] = RegVal::SockObj;
                    }
                }
                _ => {}
            }
        }
        si += 1;
    }
}

#[inline(never)]
fn push_call_frame(st: &mut PathState, ret_pc: usize, new_pc: usize, is_cb: bool, _n: usize, _nmaps: usize)
    requires
        old(st).spec_wf(_n as nat, _nmaps as nat),
        old(st).frames@.len() < 8,
        ret_pc < _n,
        new_pc < _n,
    ensures
        final(st).spec_wf(_n as nat, _nmaps as nat),
        final(st).frames@.len() == old(st).frames@.len() + 1,
{
    let fr = CallFrame {
        ret_pc,
        is_cb,
        r6: st.regs[6],
        r7: st.regs[7],
        r8: st.regs[8],
        r9: st.regs[9],
        stack_init: st.stack_init,
        spills: st.spills,
    };
    let caller_frame = st.frames.len() as u8;
    st.frames.push(fr);
    let mut arg: usize = 1;
    while arg <= 5
        invariant
            1 <= arg <= 6,
            caller_frame < 8u8,
            spec_regs_wf(st.regs, _nmaps as nat),
        decreases 6 - arg,
    {
        if let RegVal::Stack(off) = st.regs[arg] {
            st.regs[arg] = RegVal::CallerStack { frame: caller_frame, off };
        }
        arg += 1;
    }
    // Only r1-r5 reach the callee (init_func_state()). A stack pointer left in
    // r0 would be read as one into the callee's own frame.
    st.regs[0] = RegVal::NotInit;
    st.regs[6] = RegVal::NotInit;
    st.regs[7] = RegVal::NotInit;
    st.regs[8] = RegVal::NotInit;
    st.regs[9] = RegVal::NotInit;
    st.regs[10] = RegVal::Stack(0);
    st.stack_init = 0u64;
    st.spills.n = 0;
    st.pc = new_pc;
}

#[inline(never)]
fn pop_call_frame(st: &mut PathState, _n: usize, _nmaps: usize) -> (popped: bool)
    requires
        old(st).spec_wf(_n as nat, _nmaps as nat),
    ensures
        final(st).spec_wf(_n as nat, _nmaps as nat),
        popped <==> old(st).frames@.len() > 0,
{
    if st.frames.len() > 0 {
        let fr = st.frames.pop().unwrap();
        let ret_v = st.regs[0];
        let live_depth = st.frames.len() as u8;
        st.regs[6] = fr.r6;
        st.regs[7] = fr.r7;
        st.regs[8] = fr.r8;
        st.regs[9] = fr.r9;
        st.regs[10] = RegVal::Stack(0);
        st.stack_init = fr.stack_init;
        st.spills = fr.spills;
        let mut r: usize = 1;
        while r <= 5
            invariant
                1 <= r <= 6,
                st.spec_wf(_n as nat, _nmaps as nat),
            decreases 6 - r,
        {
            st.regs[r] = RegVal::NotInit;
            r += 1;
        }
        let scrub_ret = match ret_v {
            RegVal::Stack(_) => true,
            RegVal::CallerStack { frame, .. } => frame >= live_depth,
            _ => false,
        };
        st.regs[0] = if fr.is_cb {
            RegVal::Scalar(scalar_unknown())
        } else if scrub_ret {
            RegVal::NotInit
        } else {
            ret_v
        };
        st.pc = fr.ret_pc;
        true
    } else {
        false
    }
}

/// `v` with its null-check tag dropped if that is `tag`.
fn untag_reg(v: RegVal, tag: u32, _nmaps: usize) -> (res: RegVal)
    requires
        spec_reg_wf(v, _nmaps as nat),
    ensures
        spec_reg_wf(res, _nmaps as nat),
{
    match v {
        RegVal::MapValOrNull(m, t) => if t == tag { RegVal::MapValOrNull(m, 0) } else { v },
        RegVal::SockOrNull(m, t) => if t == tag { RegVal::SockOrNull(m, 0) } else { v },
        RegVal::SockObjOrNull(t) => if t == tag { RegVal::SockObjOrNull(0) } else { v },
        _ => v,
    }
}

/// The instruction that hands out `tag` runs again: pointers its earlier runs
/// left in the callers' saved registers and stacks are other pointers, so a
/// null check of the new one must not cover them.
#[inline(never)]
fn untag_frames(st: &mut PathState, tag: u32, _n: usize, _nmaps: usize)
    requires
        old(st).spec_wf(_n as nat, _nmaps as nat),
    ensures
        final(st).spec_wf(_n as nat, _nmaps as nat),
        final(st).pc == old(st).pc,
        final(st).regs == old(st).regs,
{
    let mut fi: usize = 0;
    let flen = st.frames.len();
    while fi < flen
        invariant
            0 <= fi <= flen,
            flen == st.frames@.len(),
            st.spec_wf(_n as nat, _nmaps as nat),
            st.pc == old(st).pc,
            st.regs == old(st).regs,
        decreases flen - fi,
    {
        let mut fr = st.frames[fi];
        fr.r6 = untag_reg(fr.r6, tag, _nmaps);
        fr.r7 = untag_reg(fr.r7, tag, _nmaps);
        fr.r8 = untag_reg(fr.r8, tag, _nmaps);
        fr.r9 = untag_reg(fr.r9, tag, _nmaps);
        let mut si: usize = 0;
        let slen = fr.spills.n;
        while si < slen && si < 32
            invariant
                0 <= si <= 32,
                slen == fr.spills.n,
                fr.spec_wf(_n as nat, _nmaps as nat),
            decreases 32 - si,
        {
            let cur = fr.spills.val[si];
            assert(fr.spills.slot[si as int] < 64u8);
            fr.spills.val[si] = untag_reg(cur, tag, _nmaps);
            si += 1;
        }
        vfs::vops::vec_set(&mut st.frames, fi, fr);
        fi += 1;
    }
}

#[inline(never)]
fn step_jmp_insn(
    ins: BpfInsn,
    pc: usize,
    n: usize,
    dst: usize,
    src: usize,
    prog_type: u32,
    map_metas: &[BpfMapMeta],
    st: &mut PathState,
    work: &mut Vec<WorkItem>,
    seen_exit: &mut bool,
    log: &mut Vec<u8>,
) -> (res: Result<bool, i32>)
    requires
        dst < 11 && src < 11,
        ins.spec_dst() == dst && ins.spec_src() == src,
        ins.spec_class() == BPF_JMP || ins.spec_class() == BPF_JMP32,
        pc < n && n <= MAX_BPF_INSNS,
        old(st).spec_wf(n as nat, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
        forall|w: int| 0 <= w < old(work)@.len() ==> spec_work_wf(#[trigger] old(work)@[w], n as nat, map_metas@.len()),
    ensures
        forall|w: int| 0 <= w < final(work)@.len() ==> spec_work_wf(#[trigger] final(work)@[w], n as nat, map_metas@.len()),
        (*final(seen_exit) && !*old(seen_exit)) ==> (ins.spec_class() == BPF_JMP && ins.spec_op() == BPF_EXIT),
        res.is_ok() ==> final(st).spec_wf(n as nat, map_metas@.len()),
        res.is_ok() ==> (
            (ins.spec_op() == BPF_CALL && ins.spec_class() == BPF_JMP && src != BPF_PSEUDO_CALL) ==> (
                spec_helper_id_valid(ins.imm, prog_type)
                && spec_helper_call_typesafe(ins.imm, prog_type, old(st).regs, old(st).active_rb, map_metas@)
            )
        ),
{
    let nmaps = map_metas.len();
    let op = ins.op();
    if op == BPF_EXIT {
        if ins.class() != BPF_JMP {
            return Err(EINVAL);
        }
        if st.frames.len() > 0 && st.frames[st.frames.len() - 1].is_cb {
            // retval_range(0, 1) for a callback
            let ok = match st.regs[0] {
                RegVal::Scalar(b) => b.umax <= 1,
                _ => false,
            };
            if !ok {
                log_str(log, b"At callback return the register R0 should have been in [0, 1]\n");
                return Err(EINVAL);
            }
        }
        if pop_call_frame(st, n, nmaps) {
            Ok(true)
        } else {
            if matches!(st.regs[0], RegVal::NotInit) {
                log_str(log, b"R0 !read_ok on BPF_EXIT\n");
                return Err(EACCES);
            }
            if st.active_rb != 0 {
                log_str(log, b"unreleased ringbuf reservation on BPF_EXIT\n");
                return Err(EINVAL);
            }
            *seen_exit = true;
            Ok(false)
        }
    } else if op == BPF_CALL {
        if ins.class() != BPF_JMP || pc + 1 >= n {
            return Err(EINVAL);
        }
        if src == BPF_PSEUDO_CALL {
            if st.frames.len() >= 7 {
                log_str(log, b"bpf subprog call stack depth > 8\n");
                return Err(EACCES);
            }
            let Some(tgt) = branch_target_i32(pc, ins.imm, n) else {
                return Err(EINVAL);
            };
            let call_snap = if st.ancestors.len() < 128 {
                Some(state_snap_arc(st, nmaps))
            } else {
                None
            };
            push_call_frame(st, pc + 1, tgt, false, n, nmaps);
            if tgt <= pc {
                if let Some(csn) = call_snap {
                    st.ancestors.push((pc, csn));
                }
            }
            Ok(true)
        } else if ins.imm == BPF_FUNC_FOR_EACH_MAP_ELEM {
            let _ret_r = check_helper_call(
                ins.imm,
                prog_type,
                n,
                &st.regs,
                &mut st.stack_init,
                &mut st.spills,
                &mut st.frames,
                &mut st.active_rb,
                map_metas,
                log,
            )?;
            if st.frames.len() >= 7 {
                log_str(log, b"bpf callback call stack depth > 8\n");
                return Err(EACCES);
            }
            if let (RegVal::MapPtr(midx), RegVal::FuncPtr(cb_pc), cb_ctx) = (st.regs[1], st.regs[2], st.regs[3]) {
                if cb_pc < n {
                    let call_snap = if st.ancestors.len() < 128 {
                        Some(state_snap_arc(st, nmaps))
                    } else {
                        None
                    };
                    push_call_frame(st, pc + 1, cb_pc, true, n, nmaps);
                    st.regs[1] = RegVal::MapPtr(midx);
                    st.regs[2] = RegVal::Scalar(scalar_unknown());
                    st.regs[3] = RegVal::MapVal { map_idx: midx, off_min: 0, off_max: 0 };
                    let cf = (st.frames.len() - 1) as u8;
                    st.regs[4] = match cb_ctx {
                        RegVal::Stack(off) => RegVal::CallerStack { frame: cf, off },
                        other => other,
                    };
                    st.regs[5] = RegVal::NotInit;
                    if let Some(csn) = call_snap {
                        st.ancestors.push((pc, csn));
                    }
                    return Ok(true);
                }
            }
            st.regs[0] = RegVal::Scalar(scalar_unknown());
            let mut r: usize = 1;
            while r <= 5
                invariant
                    1 <= r <= 6,
                    st.spec_wf(n as nat, nmaps as nat),
                decreases 6 - r,
            {
                st.regs[r] = RegVal::NotInit;
                r += 1;
            }
            st.pc = pc + 1;
            Ok(true)
        } else {
            let del_midx: Option<usize> = if ins.imm == BPF_FUNC_MAP_DELETE_ELEM {
                if let RegVal::MapPtr(midx) = st.regs[1] { Some(midx) } else { None }
            } else {
                None
            };
            let ret_r = check_helper_call(
                ins.imm,
                prog_type,
                n,
                &st.regs,
                &mut st.stack_init,
                &mut st.spills,
                &mut st.frames,
                &mut st.active_rb,
                map_metas,
                log,
            )?;
            let new_tag = (pc + 1) as u32;
            let tagged_ret = match ret_r {
                RegVal::MapValOrNull(midx, _) => RegVal::MapValOrNull(midx, new_tag),
                RegVal::SockOrNull(midx, _) => RegVal::SockOrNull(midx, new_tag),
                RegVal::SockObjOrNull(_) => RegVal::SockObjOrNull(new_tag),
                other => other,
            };
            if matches!(tagged_ret, RegVal::MapValOrNull(_, _) | RegVal::SockOrNull(_, _) | RegVal::SockObjOrNull(_)) {
                let mut rk: usize = 0;
                while rk < 10
                    invariant
                        0 <= rk <= 10,
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases 10 - rk,
                {
                    match st.regs[rk] {
                        RegVal::MapValOrNull(m, t) => {
                            if t == new_tag { st.regs[rk] = RegVal::MapValOrNull(m, 0); }
                        }
                        RegVal::SockOrNull(m, t) => {
                            if t == new_tag { st.regs[rk] = RegVal::SockOrNull(m, 0); }
                        }
                        RegVal::SockObjOrNull(t) => {
                            if t == new_tag { st.regs[rk] = RegVal::SockObjOrNull(0); }
                        }
                        _ => {}
                    }
                    rk += 1;
                }
                let mut si: usize = 0;
                let slen = st.spills.n;
                while si < slen && si < 32
                    invariant
                        0 <= si <= 32,
                        slen == st.spills.n,
                        st.spills.spec_wf(nmaps as nat),
                    decreases 32 - si,
                {
                    match st.spills.val[si] {
                        RegVal::MapValOrNull(m, t) => {
                            if t == new_tag { st.spills.val[si] = RegVal::MapValOrNull(m, 0); }
                        }
                        RegVal::SockOrNull(m, t) => {
                            if t == new_tag { st.spills.val[si] = RegVal::SockOrNull(m, 0); }
                        }
                        RegVal::SockObjOrNull(t) => {
                            if t == new_tag { st.spills.val[si] = RegVal::SockObjOrNull(0); }
                        }
                        _ => {}
                    }
                    si += 1;
                }
            }
            if matches!(tagged_ret, RegVal::MapValOrNull(_, _) | RegVal::SockOrNull(_, _) | RegVal::SockObjOrNull(_)) {
                untag_frames(st, new_tag, n, nmaps);
            }
            st.regs[0] = tagged_ret;
            if matches!(ins.imm, BPF_FUNC_RINGBUF_SUBMIT | BPF_FUNC_RINGBUF_DISCARD) {
                let mut rk: usize = 0;
                while rk < 10
                    invariant
                        0 <= rk <= 10,
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases 10 - rk,
                {
                    if matches!(st.regs[rk], RegVal::Ringbuf { .. }) {
                        st.regs[rk] = RegVal::NotInit;
                    }
                    rk += 1;
                }
                let mut si: usize = 0;
                let slen = st.spills.n;
                while si < slen && si < 32
                    invariant
                        0 <= si <= 32,
                        slen == st.spills.n,
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases 32 - si,
                {
                    if matches!(st.spills.val[si], RegVal::Ringbuf { .. }) {
                        st.spills.val[si] = RegVal::NotInit;
                    }
                    si += 1;
                }
                let mut fi: usize = 0;
                let flen = st.frames.len();
                while fi < flen
                    invariant
                        0 <= fi <= flen,
                        flen == st.frames@.len(),
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases flen - fi,
                {
                    let mut fr = st.frames[fi];
                    if matches!(fr.r6, RegVal::Ringbuf { .. }) { fr.r6 = RegVal::NotInit; }
                    if matches!(fr.r7, RegVal::Ringbuf { .. }) { fr.r7 = RegVal::NotInit; }
                    if matches!(fr.r8, RegVal::Ringbuf { .. }) { fr.r8 = RegVal::NotInit; }
                    if matches!(fr.r9, RegVal::Ringbuf { .. }) { fr.r9 = RegVal::NotInit; }
                    let mut fsi: usize = 0;
                    let fslen = fr.spills.n;
                    while fsi < fslen && fsi < 32
                        invariant
                            0 <= fsi <= 32,
                            fslen == fr.spills.n,
                            fr.spec_wf(n as nat, nmaps as nat),
                        decreases 32 - fsi,
                    {
                        if matches!(fr.spills.val[fsi], RegVal::Ringbuf { .. }) {
                            fr.spills.val[fsi] = RegVal::NotInit;
                        }
                        fsi += 1;
                    }
                    vfs::vops::vec_set(&mut st.frames, fi, fr);
                    fi += 1;
                }
            }
            if let Some(target_midx) = del_midx {
                let mut rk: usize = 0;
                while rk < 10
                    invariant
                        0 <= rk <= 10,
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases 10 - rk,
                {
                    let bad = match st.regs[rk] {
                        RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                        _ => false,
                    };
                    if bad {
                        st.regs[rk] = RegVal::NotInit;
                    }
                    rk += 1;
                }
                let mut si: usize = 0;
                let slen = st.spills.n;
                while si < slen && si < 32
                    invariant
                        0 <= si <= 32,
                        slen == st.spills.n,
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases 32 - si,
                {
                    let bad = match st.spills.val[si] {
                        RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                        _ => false,
                    };
                    if bad {
                        st.spills.val[si] = RegVal::NotInit;
                    }
                    si += 1;
                }
                let mut fi: usize = 0;
                let flen = st.frames.len();
                while fi < flen
                    invariant
                        0 <= fi <= flen,
                        flen == st.frames@.len(),
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases flen - fi,
                {
                    let mut fr = st.frames[fi];
                    if match fr.r6 {
                        RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                        _ => false,
                    } {
                        fr.r6 = RegVal::NotInit;
                    }
                    if match fr.r7 {
                        RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                        _ => false,
                    } {
                        fr.r7 = RegVal::NotInit;
                    }
                    if match fr.r8 {
                        RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                        _ => false,
                    } {
                        fr.r8 = RegVal::NotInit;
                    }
                    if match fr.r9 {
                        RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                        _ => false,
                    } {
                        fr.r9 = RegVal::NotInit;
                    }
                    let mut fsi: usize = 0;
                    let fslen = fr.spills.n;
                    while fsi < fslen && fsi < 32
                        invariant
                            0 <= fsi <= 32,
                            fslen == fr.spills.n,
                            fr.spec_wf(n as nat, nmaps as nat),
                        decreases 32 - fsi,
                    {
                        let bad = match fr.spills.val[fsi] {
                            RegVal::MapVal { map_idx, .. } | RegVal::MapValOrNull(map_idx, _) => map_idx == target_midx,
                            _ => false,
                        };
                        if bad {
                            fr.spills.val[fsi] = RegVal::NotInit;
                        }
                        fsi += 1;
                    }
                    vfs::vops::vec_set(&mut st.frames, fi, fr);
                    fi += 1;
                }
            }
            let mut r: usize = 1;
            while r <= 5
                invariant
                    1 <= r <= 6,
                    st.spec_wf(n as nat, nmaps as nat),
                decreases 6 - r,
            {
                st.regs[r] = RegVal::NotInit;
                r += 1;
            }
            st.pc = pc + 1;
            Ok(true)
        }
    } else if op == BPF_JA {
        let tgt_opt = if ins.class() == BPF_JMP {
            branch_target(pc, ins.off, n)
        } else {
            branch_target_i32(pc, ins.imm, n)
        };
        let Some(tgt) = tgt_opt else { return Err(EINVAL); };
        if tgt <= pc && st.ancestors.len() < 128 {
            let snap = state_snap_arc(st, nmaps);
            st.ancestors.push((pc, snap));
        }
        st.pc = tgt;
        Ok(true)
    } else {
        if pc + 1 >= n {
            return Err(EINVAL);
        }
        let Some(tgt) = branch_target(pc, ins.off, n) else { return Err(EINVAL); };
        let is32 = ins.class() == BPF_JMP32;
        if matches!(st.regs[dst], RegVal::NotInit) || (ins.is_src_reg() && matches!(st.regs[src], RegVal::NotInit)) {
            log_str(log, b"jump comparing uninitialized register\n");
            return Err(EACCES);
        }
        let cur_dst = st.regs[dst];
        let cur_src = st.regs[src];
        let back_snap = if tgt <= pc && st.ancestors.len() < 128 {
            Some(state_snap_arc(st, nmaps))
        } else {
            None
        };

        let mut ft_reg = cur_dst;
        let mut br_reg = cur_dst;
        let mut ft_src_reg = cur_src;
        let mut br_src_reg = cur_src;
        let mut ft_rb = st.active_rb;
        let mut br_rb = st.active_rb;
        let mut ft_ok = true;
        let mut br_ok = true;
        let mut ft_pkt_range: i64 = 0;
        let mut br_pkt_range: i64 = 0;
        let mut ft_narrow_tag: u32 = 0;
        let mut br_narrow_tag: u32 = 0;

        // A pointer is 64 bits: BPF_JMP32 sees half of it and proves nothing
        // (is_ptr null marking and try_match_pkt_pointers() skip it too).
        if !is32 && dst != 10 && !ins.is_src_reg() && ins.imm == 0 {
            match cur_dst {
                RegVal::MapValOrNull(midx, tag) => {
                    let nn = RegVal::MapVal { map_idx: midx, off_min: 0, off_max: 0 };
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_reg = zero;
                        ft_reg = nn;
                        ft_narrow_tag = tag;
                    } else if op == BPF_JNE {
                        br_reg = nn;
                        br_narrow_tag = tag;
                        ft_reg = zero;
                    }
                }
                RegVal::RingbufOrNull { size } => {
                    let nn = RegVal::Ringbuf { size, off: 0 };
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_reg = zero;
                        if br_rb > 0 { br_rb -= 1; }
                        ft_reg = nn;
                    } else if op == BPF_JNE {
                        br_reg = nn;
                        ft_reg = zero;
                        if ft_rb > 0 { ft_rb -= 1; }
                    }
                }
                RegVal::SockOrNull(midx, tag) => {
                    let nn = RegVal::SockPtr(midx);
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_reg = zero;
                        ft_reg = nn;
                        ft_narrow_tag = tag;
                    } else if op == BPF_JNE {
                        br_reg = nn;
                        br_narrow_tag = tag;
                        ft_reg = zero;
                    }
                }
                RegVal::SockObjOrNull(tag) => {
                    let nn = RegVal::SockObj;
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_reg = zero;
                        ft_reg = nn;
                        ft_narrow_tag = tag;
                    } else if op == BPF_JNE {
                        br_reg = nn;
                        br_narrow_tag = tag;
                        ft_reg = zero;
                    }
                }
                _ => {}
            }
        }

        if !is32 && ins.is_src_reg() {
            match (cur_dst, cur_src) {
                (RegVal::Packet { off_min, off_max: _, range }, RegVal::PacketEnd) => {
                    let new_r = if off_min > range { off_min } else { range };
                    if op == BPF_JGT || op == BPF_JGE {
                        ft_pkt_range = new_r;
                    } else if op == BPF_JLE || op == BPF_JLT {
                        br_pkt_range = new_r;
                    }
                }
                (RegVal::PacketEnd, RegVal::Packet { off_min, off_max: _, range }) => {
                    let new_r = if off_min > range { off_min } else { range };
                    if op == BPF_JLT || op == BPF_JLE {
                        ft_pkt_range = new_r;
                    } else if op == BPF_JGT || op == BPF_JGE {
                        br_pkt_range = new_r;
                    }
                }
                _ => {}
            }
        }

        if dst != 10 {
            let cmp_const: Option<i64> = if !ins.is_src_reg() {
                Some(ins.imm as i64)
            } else if let RegVal::Scalar(sb) = cur_src {
                if sb.smin == sb.smax { Some(sb.smin) } else { None }
            } else {
                None
            };
            if let (RegVal::Scalar(db), Some(cval)) = (cur_dst, cmp_const) {
                match refine_scalar_const(op, db, cval, false, is32) {
                    Some(nb) => ft_reg = RegVal::Scalar(nb),
                    None => ft_ok = false,
                }
                match refine_scalar_const(op, db, cval, true, is32) {
                    Some(nb) => br_reg = RegVal::Scalar(nb),
                    None => br_ok = false,
                }
            }
        }
        if ins.is_src_reg() && src < 10 && src != dst {
            if let (RegVal::Scalar(db), RegVal::Scalar(sb)) = (cur_dst, cur_src) {
                if db.smin == db.smax {
                    let swapped_op = match op {
                        BPF_JEQ => BPF_JEQ,
                        BPF_JNE => BPF_JNE,
                        BPF_JGT => BPF_JLT,
                        BPF_JGE => BPF_JLE,
                        BPF_JLT => BPF_JGT,
                        BPF_JLE => BPF_JGE,
                        BPF_JSGT => BPF_JSLT,
                        BPF_JSGE => BPF_JSLE,
                        BPF_JSLT => BPF_JSGT,
                        BPF_JSLE => BPF_JSGE,
                        _ => 0xffu8,
                    };
                    if swapped_op != 0xffu8 {
                        match refine_scalar_const(swapped_op, sb, db.smin, false, is32) {
                            Some(nb) => ft_src_reg = RegVal::Scalar(nb),
                            None => ft_ok = false,
                        }
                        match refine_scalar_const(swapped_op, sb, db.smin, true, is32) {
                            Some(nb) => br_src_reg = RegVal::Scalar(nb),
                            None => br_ok = false,
                        }
                    }
                }
            }
        }

        if ft_ok && br_ok {
            if work.len() >= 4096 {
                log_str(log, b"BPF verifier worklist limit exceeded\n");
                return Err(E2BIG);
            }
            if op == BPF_JNE && tgt > pc {
                let mut ft_st = clone_state_with_update(
                    st, pc + 1, dst, ft_reg, ft_rb, None, n, nmaps,
                );
                if ins.is_src_reg() && src < 10 && src != dst {
                    ft_st.regs[src] = ft_src_reg;
                }
                if ft_pkt_range > 0 || ft_narrow_tag > 0 {
                    propagate_packet_range(&mut ft_st.regs, &mut ft_st.spills, ft_pkt_range, ft_narrow_tag, nmaps);
                }
                work.push(WorkItem::Visit(ft_st));
                st.pc = tgt;
                if dst < 10 {
                    st.regs[dst] = br_reg;
                }
                if ins.is_src_reg() && src < 10 && src != dst {
                    st.regs[src] = br_src_reg;
                }
                if br_pkt_range > 0 || br_narrow_tag > 0 {
                    propagate_packet_range(&mut st.regs, &mut st.spills, br_pkt_range, br_narrow_tag, nmaps);
                }
                st.active_rb = br_rb;
                if let Some(bsn) = back_snap {
                    st.ancestors.push((pc, bsn));
                }
            } else {
                let b_anc = match back_snap {
                    Some(bsn) => Some((pc, bsn)),
                    None => None,
                };
                let mut br_st = clone_state_with_update(
                    st, tgt, dst, br_reg, br_rb, b_anc, n, nmaps,
                );
                if ins.is_src_reg() && src < 10 && src != dst {
                    br_st.regs[src] = br_src_reg;
                }
                if br_pkt_range > 0 || br_narrow_tag > 0 {
                    propagate_packet_range(&mut br_st.regs, &mut br_st.spills, br_pkt_range, br_narrow_tag, nmaps);
                }
                work.push(WorkItem::Visit(br_st));
                st.pc = pc + 1;
                if dst < 10 {
                    st.regs[dst] = ft_reg;
                }
                if ins.is_src_reg() && src < 10 && src != dst {
                    st.regs[src] = ft_src_reg;
                }
                if ft_pkt_range > 0 || ft_narrow_tag > 0 {
                    propagate_packet_range(&mut st.regs, &mut st.spills, ft_pkt_range, ft_narrow_tag, nmaps);
                }
                st.active_rb = ft_rb;
            }
            Ok(true)
        } else if ft_ok {
            st.pc = pc + 1;
            if dst < 10 {
                st.regs[dst] = ft_reg;
            }
            if ins.is_src_reg() && src < 10 && src != dst {
                st.regs[src] = ft_src_reg;
            }
            if ft_pkt_range > 0 || ft_narrow_tag > 0 {
                propagate_packet_range(&mut st.regs, &mut st.spills, ft_pkt_range, ft_narrow_tag, nmaps);
            }
            st.active_rb = ft_rb;
            Ok(true)
        } else if br_ok {
            st.pc = tgt;
            if dst < 10 {
                st.regs[dst] = br_reg;
            }
            if ins.is_src_reg() && src < 10 && src != dst {
                st.regs[src] = br_src_reg;
            }
            if br_pkt_range > 0 || br_narrow_tag > 0 {
                propagate_packet_range(&mut st.regs, &mut st.spills, br_pkt_range, br_narrow_tag, nmaps);
            }
            st.active_rb = br_rb;
            if let Some(bsn) = back_snap {
                st.ancestors.push((pc, bsn));
            }
            Ok(true)
        } else {
            Ok(false)
        }
    }
}

pub open spec fn spec_ebpf_program_sound(
    insns: Seq<BpfInsn>,
    is_ld_imm_hi: Seq<bool>,
    pc_to_map: Seq<usize>,
    map_metas: Seq<BpfMapMeta>,
    prog_type: u32,
    verified_insns: u32,
) -> bool {
    &&& 1 <= insns.len() && insns.len() <= MAX_BPF_INSNS
    &&& is_ld_imm_hi.len() == insns.len()
    &&& pc_to_map.len() == insns.len()
    &&& 0 < spec_bpf_ctx_max_bytes(prog_type) && spec_bpf_ctx_max_bytes(prog_type) <= 4096
    &&& 1 <= verified_insns && verified_insns <= 1_000_000u32
    &&& forall|pc: int| 0 <= pc < insns.len() ==> spec_insn_static_sound(
        insns, is_ld_imm_hi, pc_to_map, map_metas, prog_type, pc
    )
    &&& exists|exit_pc: int| 0 <= exit_pc < insns.len()
        && !is_ld_imm_hi[exit_pc]
        && insns[exit_pc].spec_class() == BPF_JMP
        && insns[exit_pc].spec_op() == BPF_EXIT
}

pub fn verify_program_core_ex(
    insns: &[BpfInsn],
    is_ld_imm_hi: &[bool],
    pc_to_map: &[usize],
    map_metas: &[BpfMapMeta],
    prog_type: u32,
    log: &mut Vec<u8>,
    ctx_pkt_ldx: &mut Vec<u8>,
) -> (res: Result<u32, i32>)
    requires
        is_ld_imm_hi@.len() == insns@.len(),
        pc_to_map@.len() == insns@.len(),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        res.is_ok() ==> spec_ebpf_program_sound(
            insns@,
            is_ld_imm_hi@,
            pc_to_map@,
            map_metas@,
            prog_type,
            res.unwrap(),
        ),
{
    let n = insns.len();
    if n == 0 || n > MAX_BPF_INSNS {
        log_str(log, b"invalid insn count\n");
        return Err(EINVAL);
    }
    let ctx_sz = verified_ctx_max_bytes(prog_type);
    if ctx_sz == 0 {
        log_str(log, b"unsupported prog_type\n");
        return Err(EINVAL);
    }
    validate_insn_table(insns, is_ld_imm_hi, pc_to_map, map_metas, prog_type, log)?;
    check_subprogs(insns, is_ld_imm_hi, log)?;

    ctx_pkt_ldx.clear();
    let mut ci_init: usize = 0;
    while ci_init < n
        invariant
            0 <= ci_init <= n,
            ctx_pkt_ldx@.len() == ci_init,
        decreases n - ci_init,
    {
        ctx_pkt_ldx.push(0u8);
        ci_init += 1;
    }

    let nmaps = map_metas.len();
    let (is_join, is_loop_hdr) = compute_cfg_flags(insns, is_ld_imm_hi);
    let mut pc_visits = make_vec_u32(n, 0);
    let mut completed_head = make_vec_usize(n, usize::MAX);
    let mut completed_nodes: Vec<(Arc<PathSnap>, usize)> = Vec::new();
    let mut work: Vec<WorkItem> = Vec::new();
    work.push(WorkItem::Visit(make_init_state_box(n, nmaps)));

    let mut steps: usize = 0;
    let mut verified_insns: u32 = 0;
    let mut seen_exit = false;
    let ghost mut witness_exit_pc: int = 0;

    while work.len() > 0 && steps < 65536usize
        invariant
            n == insns@.len(),
            1 <= n <= MAX_BPF_INSNS,
            nmaps == map_metas@.len(),
            is_join@.len() == n,
            is_loop_hdr@.len() == n,
            pc_visits@.len() == n,
            completed_head@.len() == n,
            pc_to_map@.len() == n,
            is_ld_imm_hi@.len() == n,
            ctx_pkt_ldx@.len() == n,
            steps <= 65536usize,
            (verified_insns as int) <= (steps as int),
            0 < ctx_sz && ctx_sz <= 4096,
            forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
            forall|pc: int| 0 <= pc < n ==> spec_insn_static_sound(
                insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, pc
            ),
            forall|w: int| 0 <= w < work@.len() ==> spec_work_wf(#[trigger] work@[w], n as nat, nmaps as nat),
            forall|c: int| 0 <= c < completed_nodes@.len() ==> (#[trigger] completed_nodes@[c]).0.spec_wf(nmaps as nat),
            seen_exit ==> (
                1 <= verified_insns
                && 0 <= witness_exit_pc && witness_exit_pc < n
                && !is_ld_imm_hi@[witness_exit_pc]
                && insns@[witness_exit_pc].spec_class() == BPF_JMP
                && insns@[witness_exit_pc].spec_op() == BPF_EXIT
            ),
        decreases 65536usize - steps,
    {
        let item = work.pop().unwrap();
        let mut st = match item {
            WorkItem::Finish(fpc, fsnap) => {
                steps += 1;
                let old_head = completed_head[fpc];
                let new_id = completed_nodes.len();
                completed_nodes.push((fsnap, old_head));
                vfs::vops::vec_set(&mut completed_head, fpc, new_id);
                continue;
            }
            WorkItem::Visit(s) => *s,
        };
        let ghost start_steps = steps;
        let mut keep_going = true;
        while keep_going && steps < 65536usize
            invariant
                n == insns@.len(),
                1 <= n <= MAX_BPF_INSNS,
                nmaps == map_metas@.len(),
                is_join@.len() == n,
                is_loop_hdr@.len() == n,
                pc_visits@.len() == n,
                completed_head@.len() == n,
                pc_to_map@.len() == n,
                is_ld_imm_hi@.len() == n,
                ctx_pkt_ldx@.len() == n,
                start_steps < 65536usize,
                steps >= start_steps,
                steps <= 65536usize,
                !keep_going ==> steps > start_steps,
                (verified_insns as int) <= (steps as int),
                0 < ctx_sz && ctx_sz <= 4096,
                st.spec_wf(n as nat, nmaps as nat),
                forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
                forall|pc: int| 0 <= pc < n ==> spec_insn_static_sound(
                    insns@, is_ld_imm_hi@, pc_to_map@, map_metas@, prog_type, pc
                ),
                forall|w: int| 0 <= w < work@.len() ==> spec_work_wf(#[trigger] work@[w], n as nat, nmaps as nat),
                forall|c: int| 0 <= c < completed_nodes@.len() ==> (#[trigger] completed_nodes@[c]).0.spec_wf(nmaps as nat),
                seen_exit ==> (
                    1 <= verified_insns
                    && 0 <= witness_exit_pc && witness_exit_pc < n
                    && !is_ld_imm_hi@[witness_exit_pc]
                    && insns@[witness_exit_pc].spec_class() == BPF_JMP
                    && insns@[witness_exit_pc].spec_op() == BPF_EXIT
                ),
            decreases 65536usize - steps,
        {
            let pc = st.pc;
            if is_ld_imm_hi[pc] {
                log_str(log, b"jump into middle of ld_imm64\n");
                return Err(EINVAL);
            }
            if !st.ancestors.is_empty() {
                let mut ai: usize = 0;
                let alen = st.ancestors.len();
                while ai < alen
                    invariant
                        0 <= ai <= alen,
                        alen == st.ancestors@.len(),
                    decreases alen - ai,
                {
                    let apc = st.ancestors[ai].0;
                    let asnap = &*st.ancestors[ai].1;
                    if apc == pc && snap_eq_state(asnap, &st) {
                        log_str(log, b"infinite loop detected at pc ");
                        log_u64(log, pc as u64);
                        log_str(log, b"\n");
                        return Err(EINVAL);
                    }
                    ai += 1;
                }
            }

            let mut pruned = false;
            if is_join[pc] {
                let mut cur_node = completed_head[pc];
                let mut csteps: usize = 0;
                while cur_node < completed_nodes.len() && csteps < 64
                    invariant
                        0 <= csteps <= 64,
                    decreases 64 - csteps,
                {
                    if snap_subsumes_state(&*completed_nodes[cur_node].0, &st) {
                        pruned = true;
                        break;
                    }
                    cur_node = completed_nodes[cur_node].1;
                    csteps += 1;
                }
                if !pruned {
                    let vcnt = pc_visits[pc];
                    let next_vcnt = if vcnt < u32::MAX { vcnt + 1 } else { u32::MAX };
                    vfs::vops::vec_set(&mut pc_visits, pc, next_vcnt);
                    if !is_loop_hdr[pc] && st.ancestors.is_empty() && vcnt >= 2u32 {
                        let mut hidx = completed_head[pc];
                        let mut wsteps: usize = 0;
                        let mut widened = false;
                        while hidx < completed_nodes.len() && wsteps < 8
                            invariant
                                0 <= wsteps <= 8,
                                st.spec_wf(n as nat, nmaps as nat),
                                st.pc == pc,
                                forall|c: int| 0 <= c < completed_nodes@.len() ==> (#[trigger] completed_nodes@[c]).0.spec_wf(nmaps as nat),
                            decreases 8 - wsteps,
                        {
                            let cand = &*completed_nodes[hidx].0;
                            if cand.stack_init == st.stack_init && cand.active_rb == st.active_rb {
                                widen_state_against_prev(&mut st, cand, vcnt >= 16u32, n, nmaps);
                                widened = true;
                                break;
                            }
                            hidx = completed_nodes[hidx].1;
                            wsteps += 1;
                        }
                        if !widened && vcnt >= 4u32 {
                            let hidx2 = completed_head[pc];
                            if hidx2 < completed_nodes.len() {
                                let cand2 = &*completed_nodes[hidx2].0;
                                if cand2.active_rb == st.active_rb {
                                    widen_state_against_prev(&mut st, cand2, vcnt >= 16u32, n, nmaps);
                                }
                            }
                        }
                    }
                    work.push(WorkItem::Finish(pc, state_snap_arc(&st, nmaps)));
                }
            }

            if pruned {
                steps += 1;
                keep_going = false;
            } else {
                steps += 1;
                if verified_insns >= 65536u32 {
                    log_str(log, b"BPF program exceeds verifier complexity limit (65536 insns)\n");
                    return Err(E2BIG);
                }
                verified_insns += 1;
                let ins = insns[pc];
                if !ins.regs_valid() {
                    return Err(EINVAL);
                }
                let dst = ins.dst();
                let src = ins.src();

                if ins.code == 0x18 {
                    if pc + 2 >= n || dst == 10 {
                        log_str(log, b"fallthrough out of bounds after ld_imm64\n");
                        return Err(EINVAL);
                    }
                    if src == BPF_PSEUDO_MAP_FD {
                        let midx = pc_to_map[pc];
                        if midx >= map_metas.len() {
                            return Err(EBADF);
                        }
                        st.regs[dst] = RegVal::MapPtr(midx);
                    } else if src == BPF_PSEUDO_MAP_VALUE {
                        let midx = pc_to_map[pc];
                        if midx >= map_metas.len() {
                            return Err(EBADF);
                        }
                        st.regs[dst] = RegVal::MapVal { map_idx: midx, off_min: 0, off_max: 0 };
                    } else if src == BPF_PSEUDO_FUNC {
                        let Some(cb_pc) = branch_target_i32(pc, ins.imm, n) else {
                            return Err(EINVAL);
                        };
                        st.regs[dst] = RegVal::FuncPtr(cb_pc);
                    } else {
                        #[verifier::truncate]
                        let lo_w = ins.imm as u32;
                        #[verifier::truncate]
                        let hi_w = insns[pc + 1].imm as u32;
                        let lo = lo_w as u64;
                        let hi = hi_w as u64;
                        #[verifier::truncate]
                        let imm64 = (lo | (hi << 32)) as i64;
                        st.regs[dst] = RegVal::Scalar(scalar_const(imm64));
                    }
                    st.pc = pc + 2;
                } else {
                    match ins.class() {
                        BPF_ALU | BPF_ALU64 => {
                            if pc + 1 >= n || dst == 10 {
                                return Err(EINVAL);
                            }
                            if let Err(e) = step_alu_insn(ins, pc, n, dst, src, ctx_sz, map_metas, &mut st, log) {
                                log_str(log, b"pc=");
                                log_u64(log, pc as u64);
                                return Err(e);
                            }
                        }
                        BPF_LDX | BPF_ST | BPF_STX => {
                            if pc + 1 >= n || (ins.class() == BPF_LDX && dst == 10) {
                                return Err(EINVAL);
                            }
                            let obs_ldx: u8 = if ins.class() == BPF_LDX {
                                let k = match st.regs[src] {
                                    RegVal::Ctx(coff) => {
                                        let lo = coff + (ins.off as i64);
                                        if coff == 0 && is_net_skb_prog(prog_type) && ins.off == 76 && (ins.size() == 0x00 || ins.size() == 0x18) {
                                            1u8
                                        } else if coff == 0 && is_net_skb_prog(prog_type) && ins.off == 80 && (ins.size() == 0x00 || ins.size() == 0x18) {
                                            2u8
                                        } else if coff == 0 && prog_type == BPF_PROG_TYPE_XDP && ins.off == 0 && (ins.size() == 0x00 || ins.size() == 0x18) {
                                            3u8
                                        } else if coff == 0 && prog_type == BPF_PROG_TYPE_XDP && ins.off == 8 && (ins.size() == 0x00 || ins.size() == 0x18) {
                                            4u8
                                        } else if (is_net_skb_prog(prog_type) && (lo == 76 || lo == 80))
                                            || (prog_type == BPF_PROG_TYPE_XDP && (lo == 0 || lo == 8))
                                        {
                                            0xffu8
                                        } else {
                                            5u8
                                        }
                                    }
                                    _ => 5u8,
                                };
                                let prev = ctx_pkt_ldx[pc];
                                if prev == 0u8 {
                                    vfs::vops::vec_set(ctx_pkt_ldx, pc, k);
                                } else if prev != k {
                                    vfs::vops::vec_set(ctx_pkt_ldx, pc, 0xffu8);
                                }
                                k
                            } else {
                                0u8
                            };
                            let _ = obs_ldx;
                            if let Err(e) = step_mem_insn(ins, pc, n, dst, src, prog_type, ctx_sz, map_metas, &mut st, log) {
                                log_str(log, b"pc=");
                                log_u64(log, pc as u64);
                                return Err(e);
                            }
                        }
                        BPF_LD => {
                            if pc + 1 >= n || !matches!(st.regs[6], RegVal::Ctx(_)) {
                                log_str(log, b"LD_ABS/IND requires R6=ctx\n");
                                return Err(EACCES);
                            }
                            if ins.mode() == BPF_IND && !matches!(st.regs[src], RegVal::Scalar(_)) {
                                return Err(EACCES);
                            }
                            st.regs[0] = RegVal::Scalar(scalar_unknown());
                            let mut r: usize = 1;
                            while r <= 5
                                invariant
                                    1 <= r <= 6,
                                    st.spec_wf(n as nat, nmaps as nat),
                                decreases 6 - r,
                            {
                                st.regs[r] = RegVal::NotInit;
                                r += 1;
                            }
                            st.pc = pc + 1;
                        }
                        BPF_JMP | BPF_JMP32 => {
                            let _prev_seen = seen_exit;
                            let cont = match step_jmp_insn(ins, pc, n, dst, src, prog_type, map_metas, &mut st, &mut work, &mut seen_exit, log) {
                                Ok(v) => v,
                                Err(e) => {
                                    log_str(log, b"pc=");
                                    log_u64(log, pc as u64);
                                    return Err(e);
                                }
                            };
                            proof {
                                if seen_exit && !_prev_seen {
                                    witness_exit_pc = pc as int;
                                }
                            }
                            if !cont {
                                keep_going = false;
                            }
                        }
                        _ => return Err(EINVAL),
                    }
                }
            }
        }
        proof {
            assert(steps > start_steps);
        }
        if keep_going {
            // The budget ran out in the middle of this path. It is not on the
            // worklist, so the check below would not see it.
            log_str(log, b"BPF program exceeds verifier complexity limit (65536 steps)\n");
            return Err(E2BIG);
        }
    }
    if work.len() > 0 {
        log_str(log, b"BPF program exceeds verifier complexity limit (65536 steps)\n");
        return Err(E2BIG);
    }
    if !seen_exit {
        log_str(log, b"no exit reachable\n");
        return Err(EINVAL);
    }
    log_str(log, b"processed ");
    log_u64(log, verified_insns as u64);
    log_str(log, b" insns\n");
    Ok(verified_insns)
}

pub proof fn theorem_verify_program_core_soundness(
    insns: Seq<BpfInsn>,
    is_ld_imm_hi: Seq<bool>,
    pc_to_map: Seq<usize>,
    map_metas: Seq<BpfMapMeta>,
    prog_type: u32,
    verified_insns: u32,
)
    requires
        spec_ebpf_program_sound(insns, is_ld_imm_hi, pc_to_map, map_metas, prog_type, verified_insns),
    ensures
        1 <= insns.len() && insns.len() <= MAX_BPF_INSNS,
        1 <= verified_insns && verified_insns <= 1_000_000u32,
        0 < spec_bpf_ctx_max_bytes(prog_type) && spec_bpf_ctx_max_bytes(prog_type) <= 4096,
        forall|pc: int| 0 <= pc < insns.len() && !is_ld_imm_hi[pc] ==> (
            insns[pc].spec_dst() < MAX_BPF_REGS
            && insns[pc].spec_src() < MAX_BPF_REGS
            && ((insns[pc].spec_class() == BPF_ALU || insns[pc].spec_class() == BPF_ALU64 || insns[pc].spec_class() == BPF_LDX)
                ==> insns[pc].spec_dst() != 10)
        ),
        exists|exit_pc: int| 0 <= exit_pc < insns.len()
            && !is_ld_imm_hi[exit_pc]
            && insns[exit_pc].spec_class() == BPF_JMP
            && insns[exit_pc].spec_op() == BPF_EXIT,
{
    assert forall|pc: int| 0 <= pc < insns.len() && !is_ld_imm_hi[pc] implies (
        insns[pc].spec_dst() < MAX_BPF_REGS
        && insns[pc].spec_src() < MAX_BPF_REGS
        && ((insns[pc].spec_class() == BPF_ALU || insns[pc].spec_class() == BPF_ALU64 || insns[pc].spec_class() == BPF_LDX)
            ==> insns[pc].spec_dst() != 10)
    ) by {
        assert(spec_insn_static_sound(insns, is_ld_imm_hi, pc_to_map, map_metas, prog_type, pc));
    };
}

pub proof fn theorem_mem_access_no_arbitrary_rw(
    ins: BpfInsn,
    regs: [RegVal; 11],
    prog_type: u32,
    ctx_sz: i64,
    map_metas: Seq<BpfMapMeta>,
)
    requires
        spec_mem_access_safe(ins, regs, prog_type, ctx_sz, map_metas),
    ensures
        ({
            let ptr_reg = if ins.spec_class() == BPF_LDX { regs[ins.spec_src() as int] } else { regs[ins.spec_dst() as int] };
            let sz = spec_mem_bytes(ins.spec_size());
            &&& !matches!(ptr_reg, RegVal::NotInit | RegVal::Scalar(_) | RegVal::MapPtr(_) | RegVal::MapValOrNull(_, _) | RegVal::PacketEnd | RegVal::RingbufOrNull { .. } | RegVal::SockOrNull(_, _) | RegVal::SockObjOrNull(_) | RegVal::FuncPtr(_))
            &&& match ptr_reg {
                RegVal::Stack(off) => -MAX_BPF_STACK <= off + (ins.off as int) && off + (ins.off as int) + (sz as int) <= 0,
                RegVal::CallerStack { off, .. } => -MAX_BPF_STACK <= off + (ins.off as int) && off + (ins.off as int) + (sz as int) <= 0,
                RegVal::Ctx(coff) => 0 <= coff + (ins.off as int) && coff + (ins.off as int) + (sz as int) <= ctx_sz && ctx_sz <= 4096
                    && (ins.spec_class() != BPF_LDX ==> spec_ctx_field_writable(prog_type, coff + (ins.off as int), sz as int)),
                RegVal::MapVal { map_idx, off_min, off_max } =>
                    map_idx < map_metas.len()
                    && 0 <= off_min + (ins.off as int)
                    && off_max + (ins.off as int) + (sz as int) <= (map_metas[map_idx as int].value_size as int),
                RegVal::Packet { off_min, off_max, range } =>
                    0 <= off_min + (ins.off as int) && off_max + (ins.off as int) + (sz as int) <= range && range <= 65536,
                RegVal::Ringbuf { size, off } =>
                    0 <= off + (ins.off as int) && off + (ins.off as int) + (sz as int) <= (size as int),
                RegVal::SockObj | RegVal::SockPtr(_) =>
                    ins.spec_class() == BPF_LDX && 0 <= (ins.off as int) && (ins.off as int) + (sz as int) <= 80,
                _ => false,
            }
        }),
{
}

pub proof fn theorem_helper_call_typesafe(
    helper_id: i32,
    prog_type: u32,
    regs: [RegVal; 11],
    active_rb: u32,
    map_metas: Seq<BpfMapMeta>,
)
    requires
        spec_helper_call_typesafe(helper_id, prog_type, regs, active_rb, map_metas),
    ensures
        spec_helper_id_valid(helper_id, prog_type),
        (helper_id == BPF_FUNC_MAP_LOOKUP_ELEM || helper_id == BPF_FUNC_MAP_DELETE_ELEM) ==> (
            match regs[1] {
                RegVal::MapPtr(midx) => midx < map_metas.len()
                    && spec_mem_readable_safe(regs[2], 0, map_metas[midx as int].key_size, spec_bpf_ctx_max_bytes(prog_type), map_metas),
                _ => false,
            }
        ),
        (helper_id == BPF_FUNC_RINGBUF_SUBMIT || helper_id == BPF_FUNC_RINGBUF_DISCARD) ==> (
            active_rb > 0 && match regs[1] {
                RegVal::Ringbuf { size: _, off } => off == 0,
                _ => false,
            }
        ),
        (helper_id == BPF_FUNC_XDP_ADJUST_HEAD || helper_id == BPF_FUNC_XDP_ADJUST_META || helper_id == BPF_FUNC_XDP_ADJUST_TAIL)
            ==> prog_type == BPF_PROG_TYPE_XDP,
{
}

// ---- AArch64 Native JIT Encoding & Buffer Soundness -----------------------------------

pub open spec fn spec_aarch64_insn_valid(w: u32) -> bool {
    w != 0u32 && (
        // Prologue / epilogue / call / return / BTI / PAC fixed instructions
        w == 0xd503_245fu32 || w == 0xd503_233fu32 || w == 0xd503_23bfu32
        || w == 0xd101_43ffu32 || w == 0xa900_7bfdu32 || w == 0x9100_03fdu32
        || w == 0xa901_53f3u32 || w == 0xa902_5bf5u32 || w == 0xa903_6bf9u32
        || w == 0xf900_23fbu32 || w == 0xd108_03ffu32 || w == 0x9108_03f9u32
        || w == 0xd101_03ffu32 || w == 0xa900_7bf9u32 || w == 0xd63f_0340u32
        || w == 0xaa07_03e0u32 || w == 0x9108_03ffu32 || w == 0xf940_23fbu32
        || w == 0xa943_6bf9u32 || w == 0xa942_5bf5u32 || w == 0xa941_53f3u32
        || w == 0xa940_7bfdu32 || w == 0x9101_43ffu32 || w == 0xa940_7bf9u32
        || w == 0x9101_03ffu32 || w == 0xd65f_03c0u32
        // MOVZ / MOVK (64-bit wide immediate moves)
        || (w & 0xffe0_0000u32) == 0xd280_0000u32
        || (w & 0xffe0_0000u32) == 0xf2a0_0000u32
        || (w & 0xffe0_0000u32) == 0xf2c0_0000u32
        || (w & 0xffe0_0000u32) == 0xf2e0_0000u32
        // MOV / MVN (ORR / ORN Rd, RZR, Rm)
        || (w & 0x7fe0_ffe0u32) == 0x2a00_03e0u32
        || (w & 0x7fe0_ffe0u32) == 0x2a20_03e0u32
        // STP XZR, XZR, [SP, #imm] (clears the program's stack)
        || (w & 0xffc0_7fffu32) == 0xa900_7fffu32
        // TST Xn, #3 / #7 (is an atomic's address aligned)
        || (w & 0xffff_f01fu32) == 0xf240_001fu32
        // ADD X10, base, X10
        || (w & 0xffff_fc1fu32) == 0x8b0a_000au32
        // Endian / byte-swap / zero-extend / sign-extend / NEG
        || (w & 0xffff_fc00u32) == 0x5300_3c00u32
        || (w & 0xffff_fc00u32) == 0x5ac0_0400u32
        || (w & 0xffff_fc00u32) == 0x5ac0_0800u32
        || (w & 0xffff_fc00u32) == 0xdac0_0c00u32
        || (w & 0x7fe0_ffe0u32) == 0x4b00_03e0u32
        || (w & 0x7fbf_fc00u32) == 0x1300_1c00u32
        || (w & 0x7fbf_fc00u32) == 0x1300_3c00u32
        || (w & 0xffff_fc00u32) == 0x9340_7c00u32
        // 2-reg ALU (ADD, SUB, MUL, UDIV, MSUB, ORR, AND, EOR, LSLV, LSRV, ASRV)
        || (w & 0x7fe0_fc00u32) == 0x0b00_0000u32
        || (w & 0x7fe0_fc00u32) == 0x4b00_0000u32
        || (w & 0x7fe0_fc00u32) == 0x1b00_7c00u32
        || (w & 0x7fe0_fc00u32) == 0x1ac0_0800u32
        || (w & 0x7fe0_83e0u32) == 0x1b00_8140u32
        || (w & 0x7fe0_fc00u32) == 0x2a00_0000u32
        || (w & 0x7fe0_fc00u32) == 0x0a00_0000u32
        || (w & 0x7fe0_fc00u32) == 0x4a00_0000u32
        || (w & 0x7fe0_fc00u32) == 0x1ac0_2000u32
        || (w & 0x7fe0_fc00u32) == 0x1ac0_2400u32
        || (w & 0x7fe0_fc00u32) == 0x1ac0_2800u32
        // Load / Load-signed / Store (8/16/32/64-bit, unsigned offset #0)
        || (w & 0x3fff_fc00u32) == 0x3940_0000u32
        || (w & 0x3fff_fc00u32) == 0x3980_0000u32
        || (w & 0x3fff_fc00u32) == 0x3900_0000u32
        // ARMv8.1+ FEAT_LSE atomics (LDADDAL/STADDL, LDCLRAL/STCLRL, LDEORAL/STEORL, LDSETAL/STSETL, SWPAL, CASAL)
        || (w & 0xbf60_fc00u32) == 0xb860_0000u32
        || (w & 0xbf60_fc00u32) == 0xb860_1000u32
        || (w & 0xbf60_fc00u32) == 0xb860_2000u32
        || (w & 0xbf60_fc00u32) == 0xb860_3000u32
        || (w & 0xbf60_fc00u32) == 0xb860_8000u32
        || (w & 0xbfe0_fc00u32) == 0x88e0_fc00u32
        // TST / CMP
        || (w & 0x7fe0_fc1fu32) == 0x6a00_001fu32
        || (w & 0x7fe0_fc1fu32) == 0x6b00_001fu32
        // Unconditional B / BL / Conditional B.cond (valid cond <= 13)
        || (w & 0xfc00_0000u32) == 0x1400_0000u32
        || (w & 0xfc00_0000u32) == 0x9400_0000u32
        || ((w & 0xff00_0010u32) == 0x5400_0000u32 && (w & 0x0000_000fu32) <= 13u32)
    )
}

pub open spec fn spec_aarch64_jit_code_valid(code: Seq<u32>) -> bool {
    &&& 1 <= code.len() && code.len() <= 65536
    &&& code[0] == 0xd503_245fu32
    &&& forall|i: int| 0 <= i < code.len() ==> spec_aarch64_insn_valid(#[trigger] code[i])
}

const fn arm_reg(bpf_reg: usize) -> (res: Option<u32>)
    ensures
        res.is_some() ==> res.unwrap() < 32u32,
{
    match bpf_reg {
        0 => Some(7),
        1 => Some(0),
        2 => Some(1),
        3 => Some(2),
        4 => Some(3),
        5 => Some(4),
        6 => Some(19),
        7 => Some(20),
        8 => Some(21),
        9 => Some(22),
        10 => Some(25),
        _ => None,
    }
}

fn a64_push_raw(code: &mut Vec<u32>, w: u32)
    requires
        spec_aarch64_insn_valid(w),
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        final(code)@.len() == old(code)@.len() + 1,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    code.push(w);
}

fn a64_movz(rd: u32, b: u32) -> (w: u32)
    requires rd < 32u32, b <= 0xffffu32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0xd280_0000u32 | (b << 5) | rd;
    proof {
        assert(w != 0u32 && (w & 0xffe0_0000u32) == 0xd280_0000u32) by (bit_vector)
            requires rd < 32u32, b <= 0xffffu32, w == (0xd280_0000u32 | (b << 5u32) | rd);
    }
    w
}

fn a64_movk(base: u32, rd: u32, b: u32) -> (w: u32)
    requires
        base == 0xf2a0_0000u32 || base == 0xf2c0_0000u32 || base == 0xf2e0_0000u32,
        rd < 32u32,
        b <= 0xffffu32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = base | (b << 5) | rd;
    proof {
        assert(w != 0u32 && (w & 0xffe0_0000u32) == base) by (bit_vector)
            requires
                base == 0xf2a0_0000u32 || base == 0xf2c0_0000u32 || base == 0xf2e0_0000u32,
                rd < 32u32, b <= 0xffffu32, w == (base | (b << 5u32) | rd);
    }
    w
}

fn a64_mov_rr_w(sf: u32, rd: u32, rm: u32) -> (w: u32)
    requires sf <= 1u32, rd < 32u32, rm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x2a00_03e0u32 | (sf << 31) | (rm << 16) | rd;
    proof {
        assert(w != 0u32 && (w & 0x7fe0_ffe0u32) == 0x2a00_03e0u32) by (bit_vector)
            requires sf <= 1u32, rd < 32u32, rm < 32u32, w == (0x2a00_03e0u32 | (sf << 31u32) | (rm << 16u32) | rd);
    }
    w
}

fn a64_mvn_rr_w(sf: u32, rd: u32, rm: u32) -> (w: u32)
    requires sf <= 1u32, rd < 32u32, rm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x2a20_03e0u32 | (sf << 31) | (rm << 16) | rd;
    proof {
        assert(w != 0u32 && (w & 0x7fe0_ffe0u32) == 0x2a20_03e0u32) by (bit_vector)
            requires sf <= 1u32, rd < 32u32, rm < 32u32, w == (0x2a20_03e0u32 | (sf << 31u32) | (rm << 16u32) | rd);
    }
    w
}

fn a64_lse_op(opc: u32, sf: u32, acq: u32, rs: u32, rn: u32, rt: u32) -> (w: u32)
    requires
        opc == 0x0000u32 || opc == 0x1000u32 || opc == 0x2000u32 || opc == 0x3000u32 || opc == 0x8000u32,
        sf <= 1u32,
        acq <= 1u32,
        rs < 32u32,
        rn < 32u32,
        rt < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0xb860_0000u32 | (sf << 30) | (acq << 23) | (rs << 16) | opc | (rn << 5) | rt;
    proof {
        assert(
            w != 0u32
                && ((w & 0xbf60_fc00u32) == 0xb860_0000u32
                    || (w & 0xbf60_fc00u32) == 0xb860_1000u32
                    || (w & 0xbf60_fc00u32) == 0xb860_2000u32
                    || (w & 0xbf60_fc00u32) == 0xb860_3000u32
                    || (w & 0xbf60_fc00u32) == 0xb860_8000u32)
        ) by (bit_vector)
            requires
                opc == 0x0000u32 || opc == 0x1000u32 || opc == 0x2000u32 || opc == 0x3000u32 || opc == 0x8000u32,
                sf <= 1u32, acq <= 1u32, rs < 32u32, rn < 32u32, rt < 32u32,
                w == (0xb860_0000u32 | (sf << 30u32) | (acq << 23u32) | (rs << 16u32) | opc | (rn << 5u32) | rt);
    }
    w
}

fn a64_casal_op(sf: u32, rs_cmp: u32, rn: u32, rt_new: u32) -> (w: u32)
    requires sf <= 1u32, rs_cmp < 32u32, rn < 32u32, rt_new < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x88e0_fc00u32 | (sf << 30) | (rs_cmp << 16) | (rn << 5) | rt_new;
    proof {
        assert(w != 0u32 && (w & 0xbfe0_fc00u32) == 0x88e0_fc00u32) by (bit_vector)
            requires sf <= 1u32, rs_cmp < 32u32, rn < 32u32, rt_new < 32u32,
                w == (0x88e0_fc00u32 | (sf << 30u32) | (rs_cmp << 16u32) | (rn << 5u32) | rt_new);
    }
    w
}

fn a64_add_x10_off(base_arm: u32) -> (w: u32)
    requires base_arm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x8b0a_0000u32 | (base_arm << 5) | 10u32;
    proof {
        assert(w != 0u32 && (w & 0xffff_fc1fu32) == 0x8b0a_000au32) by (bit_vector)
            requires base_arm < 32u32, w == (0x8b0a_0000u32 | (base_arm << 5u32) | 10u32);
    }
    w
}

fn a64_alu_rrr(base: u32, sf: u32, rd: u32, rm: u32) -> (w: u32)
    requires
        base == 0x0b00_0000u32 || base == 0x4b00_0000u32 || base == 0x1b00_7c00u32
            || base == 0x1ac0_0800u32 || base == 0x2a00_0000u32 || base == 0x0a00_0000u32
            || base == 0x4a00_0000u32 || base == 0x1ac0_2000u32 || base == 0x1ac0_2400u32
            || base == 0x1ac0_2800u32,
        sf <= 1u32,
        rd < 32u32,
        rm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = base | (sf << 31) | (rm << 16) | (rd << 5) | rd;
    proof {
        assert(w != 0u32 && (w & 0x7fe0_fc00u32) == base) by (bit_vector)
            requires
                base == 0x0b00_0000u32 || base == 0x4b00_0000u32 || base == 0x1b00_7c00u32
                    || base == 0x1ac0_0800u32 || base == 0x2a00_0000u32 || base == 0x0a00_0000u32
                    || base == 0x4a00_0000u32 || base == 0x1ac0_2000u32 || base == 0x1ac0_2400u32
                    || base == 0x1ac0_2800u32,
                sf <= 1u32, rd < 32u32, rm < 32u32,
                w == (base | (sf << 31u32) | (rm << 16u32) | (rd << 5u32) | rd);
    }
    w
}

fn a64_udiv_x10(sf: u32, rd: u32, rm: u32) -> (w: u32)
    requires sf <= 1u32, rd < 32u32, rm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x1ac0_0800u32 | (sf << 31) | (rm << 16) | (rd << 5) | 10u32;
    proof {
        assert(w != 0u32 && (w & 0x7fe0_fc00u32) == 0x1ac0_0800u32) by (bit_vector)
            requires sf <= 1u32, rd < 32u32, rm < 32u32,
                w == (0x1ac0_0800u32 | (sf << 31u32) | (rm << 16u32) | (rd << 5u32) | 10u32);
    }
    w
}

fn a64_msub_x10(sf: u32, rd: u32, rm: u32) -> (w: u32)
    requires sf <= 1u32, rd < 32u32, rm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x1b00_8000u32 | (sf << 31) | (rm << 16) | (rd << 10) | (10u32 << 5) | rd;
    proof {
        assert(w != 0u32 && (w & 0x7fe0_83e0u32) == 0x1b00_8140u32) by (bit_vector)
            requires sf <= 1u32, rd < 32u32, rm < 32u32,
                w == (0x1b00_8000u32 | (sf << 31u32) | (rm << 16u32) | (rd << 10u32) | (10u32 << 5u32) | rd);
    }
    w
}

fn a64_mem_op(op_base: u32, sz_bits: u32, base: u32, rt: u32) -> (w: u32)
    requires
        op_base == 0x3940_0000u32 || op_base == 0x3980_0000u32 || op_base == 0x3900_0000u32,
        sz_bits == 0x0000_0000u32 || sz_bits == 0x4000_0000u32
            || sz_bits == 0x8000_0000u32 || sz_bits == 0xc000_0000u32,
        base < 32u32,
        rt < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = op_base | sz_bits | (base << 5) | rt;
    proof {
        assert(w != 0u32 && (w & 0x3fff_fc00u32) == op_base) by (bit_vector)
            requires
                op_base == 0x3940_0000u32 || op_base == 0x3980_0000u32 || op_base == 0x3900_0000u32,
                sz_bits == 0x0000_0000u32 || sz_bits == 0x4000_0000u32
                    || sz_bits == 0x8000_0000u32 || sz_bits == 0xc000_0000u32,
                base < 32u32, rt < 32u32,
                w == (op_base | sz_bits | (base << 5u32) | rt);
    }
    w
}

fn a64_cmp_tst(base: u32, sf: u32, rd: u32, rm: u32) -> (w: u32)
    requires
        base == 0x6a00_001fu32 || base == 0x6b00_001fu32,
        sf <= 1u32, rd < 32u32, rm < 32u32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = base | (sf << 31) | (rm << 16) | (rd << 5);
    proof {
        assert(w != 0u32 && (w & 0x7fe0_fc1fu32) == base) by (bit_vector)
            requires base == 0x6a00_001fu32 || base == 0x6b00_001fu32,
                sf <= 1u32, rd < 32u32, rm < 32u32,
                w == (base | (sf << 31u32) | (rm << 16u32) | (rd << 5u32));
    }
    w
}

fn a64_bcond_word(imm19: u32, cond: u8) -> (w: u32)
    requires cond <= 13u8, imm19 <= 0x7_ffffu32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = 0x5400_0000u32 | (imm19 << 5) | (cond as u32);
    proof {
        assert(w != 0u32 && (w & 0xff00_0010u32) == 0x5400_0000u32 && (w & 0x0000_000fu32) <= 13u32) by (bit_vector)
            requires cond <= 13u8, imm19 <= 0x7_ffffu32,
                w == (0x5400_0000u32 | (imm19 << 5u32) | (cond as u32));
    }
    w
}

fn a64_branch26_word(op_base: u32, imm26: u32) -> (w: u32)
    requires op_base == 0x1400_0000u32 || op_base == 0x9400_0000u32, imm26 <= 0x03ff_ffffu32,
    ensures spec_aarch64_insn_valid(w),
{
    let w = op_base | imm26;
    proof {
        assert(w != 0u32 && (w & 0xfc00_0000u32) == op_base) by (bit_vector)
            requires op_base == 0x1400_0000u32 || op_base == 0x9400_0000u32, imm26 <= 0x03ff_ffffu32,
                w == (op_base | imm26);
    }
    w
}

fn u32_mask(x: u32, mask: u32) -> (res: u32)
    ensures res <= mask,
{
    let res = x & mask;
    proof {
        assert(res <= mask) by (bit_vector)
            requires res == (x & mask);
    }
    res
}

fn emit_mov64_imm(code: &mut Vec<u32>, rd: u32, imm: u64)
    requires
        rd < 32u32,
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        old(code)@.len() + 1 <= final(code)@.len() && final(code)@.len() <= old(code)@.len() + 4,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    #[verifier::truncate]
    let w0 = imm as u32;
    let b0 = u32_mask(w0, 0xffffu32);
    a64_push_raw(code, a64_movz(rd, b0));
    #[verifier::truncate]
    let w1 = (imm >> 16) as u32;
    let b1 = u32_mask(w1, 0xffffu32);
    #[verifier::truncate]
    let w2 = (imm >> 32) as u32;
    let b2 = u32_mask(w2, 0xffffu32);
    #[verifier::truncate]
    let w3 = (imm >> 48) as u32;
    let b3 = u32_mask(w3, 0xffffu32);
    if b1 != 0 { a64_push_raw(code, a64_movk(0xf2a0_0000u32, rd, b1)); }
    if b2 != 0 { a64_push_raw(code, a64_movk(0xf2c0_0000u32, rd, b2)); }
    if b3 != 0 { a64_push_raw(code, a64_movk(0xf2e0_0000u32, rd, b3)); }
}

fn emit_mov_rr(code: &mut Vec<u32>, sf: u32, rd: u32, rm: u32)
    requires
        sf <= 1u32, rd < 32u32, rm < 32u32,
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        final(code)@.len() == old(code)@.len() + 1,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    a64_push_raw(code, a64_mov_rr_w(sf, rd, rm));
}

fn emit_addr_off(code: &mut Vec<u32>, base_arm: u32, off: i16) -> (res: u32)
    requires
        base_arm < 32u32,
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        res < 32u32,
        old(code)@.len() <= final(code)@.len() && final(code)@.len() <= old(code)@.len() + 5,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    if off == 0 {
        return base_arm;
    }
    emit_mov64_imm(code, 10, off as i64 as u64);
    a64_push_raw(code, a64_add_x10_off(base_arm));
    10u32
}

/// Zero the 512 bytes at sp, as the interpreter's stack starts: a slot counts
/// as written once any byte of it is, so what a program reads there must not
/// be an older kernel frame's.
fn emit_zero_stack(code: &mut Vec<u32>)
    requires
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        final(code)@.len() == old(code)@.len() + 32,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    let mut k: u32 = 0;
    while k < 32
        invariant
            0 <= k <= 32,
            code@.len() == old(code)@.len() + k,
            forall|i: int| 0 <= i < code@.len() ==> spec_aarch64_insn_valid(#[trigger] code@[i]),
            old(code)@.len() > 0 ==> code@[0] == old(code)@[0],
        decreases 32 - k,
    {
        let w = 0xa900_7fffu32 | (k << 16u32); // stp xzr, xzr, [sp, #16 * k]
        proof {
            assert(w != 0u32 && (w & 0xffc0_7fffu32) == 0xa900_7fffu32) by (bit_vector)
                requires k < 32u32, w == (0xa900_7fffu32 | (k << 16u32));
        }
        a64_push_raw(code, w);
        k += 1;
    }
}

/// A function's frame: return address, callee-saved registers, 512 bytes of
/// stack.
fn emit_subprog_prologue(code: &mut Vec<u32>, uses_fp: bool)
    requires
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        old(code)@.len() <= final(code)@.len() && final(code)@.len() <= old(code)@.len() + 40,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    a64_push_raw(code, 0xd503_245fu32); // bti c
    a64_push_raw(code, 0xd503_233fu32); // paciasp
    a64_push_raw(code, 0xd101_03ffu32); // sub sp, sp, #64
    a64_push_raw(code, 0xa900_7bf9u32); // stp x25, x30, [sp, #0]
    a64_push_raw(code, 0xa901_53f3u32); // stp x19, x20, [sp, #16]
    a64_push_raw(code, 0xa902_5bf5u32); // stp x21, x22, [sp, #32]
    a64_push_raw(code, 0xd108_03ffu32); // sub sp, sp, #512
    a64_push_raw(code, 0x9108_03f9u32); // add x25, sp, #512
    if uses_fp {
        emit_zero_stack(code);
    }
}

fn emit_bpf_atomic(code: &mut Vec<u32>, ins: BpfInsn) -> (ok: bool)
    requires
        forall|i: int| 0 <= i < old(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] old(code)@[i]),
    ensures
        old(code)@.len() <= final(code)@.len() && final(code)@.len() <= old(code)@.len() + 10,
        forall|i: int| 0 <= i < final(code)@.len() ==> spec_aarch64_insn_valid(#[trigger] final(code)@[i]),
        old(code)@.len() > 0 ==> final(code)@[0] == old(code)@[0],
{
    let sf = match ins.size() {
        0x00 => 0u32, // BPF_W (32-bit)
        0x18 => 1u32, // BPF_DW (64-bit)
        _ => return false,
    };
    let Some(rn) = arm_reg(ins.dst()) else { return false; };
    let Some(rs) = arm_reg(ins.src()) else { return false; };
    let fetch = (ins.imm & BPF_ATOMIC_FETCH) != 0;
    if fetch && ins.src() == 10 {
        return false;
    }
    let base = emit_addr_off(code, rn, ins.off);
    // An LSE atomic on an address that is not a multiple of its size can
    // fault. The checker bounds a map value's offset but does not track its
    // alignment, so the instruction is stepped over then.
    let imms = if sf == 1 { 0x800u32 } else { 0x400u32 }; // #7 : #3
    let tst = 0xf240_001fu32 | imms | (base << 5u32);
    proof {
        assert(tst != 0u32 && (tst & 0xffff_f01fu32) == 0xf240_001fu32) by (bit_vector)
            requires base < 32u32, imms == 0x800u32 || imms == 0x400u32,
                tst == (0xf240_001fu32 | imms | (base << 5u32));
    }
    a64_push_raw(code, tst);
    let skip = if ins.imm == 0x50 || ins.imm == 0x51 { 3u32 } else { 2u32 };
    a64_push_raw(code, a64_bcond_word(skip, 1u8));
    let rt = if fetch { rs } else { 31u32 };
    let acq = if fetch { 1u32 } else { 0u32 };
    match ins.imm {
        0x00 | 0x01 => a64_push_raw(code, a64_lse_op(0x0000u32, sf, acq, rs, base, rt)),
        0x40 | 0x41 => a64_push_raw(code, a64_lse_op(0x3000u32, sf, acq, rs, base, rt)),
        0x50 | 0x51 => {
            a64_push_raw(code, a64_mvn_rr_w(sf, 9u32, rs));
            a64_push_raw(code, a64_lse_op(0x1000u32, sf, acq, 9u32, base, rt));
        }
        0xa0 | 0xa1 => a64_push_raw(code, a64_lse_op(0x2000u32, sf, acq, rs, base, rt)),
        BPF_ATOMIC_XCHG => a64_push_raw(code, a64_lse_op(0x8000u32, sf, 1u32, rs, base, rs)),
        BPF_ATOMIC_CMPXCHG => a64_push_raw(code, a64_casal_op(sf, 7u32, base, rs)),
        _ => return false,
    }
    true
}

pub fn jit_encode_with_maps(insns: &[BpfInsn], map_tokens: &[u64]) -> (res: Option<Vec<u32>>)
    ensures
        res.is_some() ==> spec_aarch64_jit_code_valid(res.unwrap()@),
{
    let n = insns.len();
    if n == 0 || n > MAX_BPF_INSNS {
        return None;
    }

    let mut is_subprog_entry = make_vec_bool(n, false);
    let mut k: usize = 0;
    while k < n
        invariant
            0 <= k <= n,
            n == insns@.len(),
            n <= MAX_BPF_INSNS,
            is_subprog_entry@.len() == n,
        decreases n - k,
    {
        let ins = insns[k];
        if ins.code == 0x18 {
            if k + 1 >= n { return None; }
            if ins.src() == BPF_PSEUDO_FUNC {
                let Some(tgt) = branch_target_i32(k, ins.imm, n) else { return None; };
                vfs::vops::vec_set(&mut is_subprog_entry, tgt, true);
            }
            k += 2;
            continue;
        }
        if ins.class() == BPF_JMP && ins.op() == BPF_CALL && ins.src() == BPF_PSEUDO_CALL {
            let Some(tgt) = branch_target_i32(k, ins.imm, n) else { return None; };
            vfs::vops::vec_set(&mut is_subprog_entry, tgt, true);
        }
        k += 1;
    }

    if is_subprog_entry[0] {
        // main called as a function: its frame is not a callee's
        return None;
    }
    // The checker keeps each function to its own run of instructions
    // (check_subprogs()), main's being the first.
    let mut is_main_pc = make_vec_bool(n, false);
    let mut mi: usize = 0;
    while mi < n && !is_subprog_entry[mi]
        invariant
            0 <= mi <= n,
            is_subprog_entry@.len() == n,
            is_main_pc@.len() == n,
        decreases n - mi,
    {
        vfs::vops::vec_set(&mut is_main_pc, mi, true);
        mi += 1;
    }
    // A program that never names r10 has no use for its stack.
    let mut uses_fp = false;
    let mut ui: usize = 0;
    while ui < n
        invariant
            0 <= ui <= n,
            n == insns@.len(),
        decreases n - ui,
    {
        if insns[ui].src() == 10 || insns[ui].dst() == 10 {
            uses_fp = true;
            break;
        }
        ui += 1;
    }

    let mut code: Vec<u32> = Vec::with_capacity(n * 8 + 32);
    code.push(0xd503_245fu32); // bti c
    a64_push_raw(&mut code, 0xd503_233fu32); // paciasp
    a64_push_raw(&mut code, 0xd101_43ffu32); // sub sp, sp, #80
    a64_push_raw(&mut code, 0xa900_7bfdu32); // stp x29, x30, [sp, #0]
    a64_push_raw(&mut code, 0x9100_03fdu32); // mov x29, sp
    a64_push_raw(&mut code, 0xa901_53f3u32); // stp x19, x20, [sp, #16]
    a64_push_raw(&mut code, 0xa902_5bf5u32); // stp x21, x22, [sp, #32]
    a64_push_raw(&mut code, 0xa903_6bf9u32); // stp x25, x26, [sp, #48]
    a64_push_raw(&mut code, 0xf900_23fbu32); // str x27, [sp, #64]
    emit_mov_rr(&mut code, 1, 26, 1);
    emit_mov_rr(&mut code, 1, 27, 2);
    a64_push_raw(&mut code, 0xd108_03ffu32); // sub sp, sp, #512
    a64_push_raw(&mut code, 0x9108_03f9u32); // add x25, sp, #512
    if uses_fp {
        emit_zero_stack(&mut code);
    }

    // Where a jump to each instruction lands, and where a call does: a
    // function's first instruction has the prologue in front, which a loop
    // back to it must not run again.
    let mut insn_pos = make_vec_usize(n + 1, 0usize);
    let mut call_pos = make_vec_usize(n + 1, 0usize);
    let mut fixups: Vec<(usize, usize, u8)> = Vec::new();

    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == insns@.len(),
            1 <= n <= MAX_BPF_INSNS,
            insn_pos@.len() == n + 1,
            call_pos@.len() == n + 1,
            is_subprog_entry@.len() == n,
            is_main_pc@.len() == n,
            1 <= code@.len() && code@.len() <= 65536,
            code@[0] == 0xd503_245fu32,
            forall|ci: int| 0 <= ci < code@.len() ==> spec_aarch64_insn_valid(#[trigger] code@[ci]),
            forall|fk: int| 0 <= fk < fixups@.len() ==> (
                (#[trigger] fixups@[fk]).0 < code@.len()
                && fixups@[fk].1 <= n
                && fixups@[fk].2 <= 17u8
            ),
        decreases n - i,
    {
        if code.len() + 80 > 65536 {
            return None;
        }
        vfs::vops::vec_set(&mut call_pos, i, code.len());
        if is_subprog_entry[i] {
            emit_subprog_prologue(&mut code, uses_fp);
        }
        vfs::vops::vec_set(&mut insn_pos, i, code.len());
        let ins = insns[i];
        let cls = ins.class();
        if ins.code == 0x18 {
            if i + 1 >= n || ins.dst() == 10 {
                return None;
            }
            let Some(rd) = arm_reg(ins.dst()) else { return None; };
            if ins.src() == 0 {
                #[verifier::truncate]
                let lo_w = ins.imm as u32;
                #[verifier::truncate]
                let hi_w = insns[i + 1].imm as u32;
                let lo = lo_w as u64;
                let hi = hi_w as u64;
                emit_mov64_imm(&mut code, rd, lo | (hi << 32));
            } else if ins.src() == BPF_PSEUDO_MAP_FD {
                let tok = if !map_tokens.is_empty() {
                    if i >= map_tokens.len() || map_tokens[i] == 0 {
                        return None;
                    }
                    map_tokens[i]
                } else {
                    0x4000_0000_0000_0000u64 | (i as u64)
                };
                emit_mov64_imm(&mut code, rd, tok);
            } else if ins.src() == BPF_PSEUDO_FUNC {
                let Some(tgt) = branch_target_i32(i, ins.imm, n) else { return None; };
                emit_mov64_imm(&mut code, rd, 0x5000_0000_0000_0000u64 | (tgt as u64));
            } else {
                return None;
            }
            i += 2;
            continue;
        }
        match cls {
            BPF_ALU | BPF_ALU64 => {
                let sf = if cls == BPF_ALU64 { 1u32 } else { 0u32 };
                let Some(rd) = arm_reg(ins.dst()) else { return None; };
                if ins.dst() == 10 { return None; }
                let op = ins.op();
                if op == BPF_END {
                    let is_be = cls == BPF_ALU64 || ins.is_src_reg();
                    match (is_be, ins.imm) {
                        (false, 16) => {
                            let w = 0x5300_3c00u32 | (rd << 5) | rd;
                            proof {
                                assert(w != 0u32 && (w & 0xffff_fc00u32) == 0x5300_3c00u32) by (bit_vector)
                                    requires rd < 32u32, w == (0x5300_3c00u32 | (rd << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w);
                        }
                        (false, 32) => emit_mov_rr(&mut code, 0, rd, rd),
                        (false, 64) => {}
                        (true, 16) => {
                            let w1 = 0x5ac0_0400u32 | (rd << 5) | rd;
                            let w2 = 0x5300_3c00u32 | (rd << 5) | rd;
                            proof {
                                assert(w1 != 0u32 && (w1 & 0xffff_fc00u32) == 0x5ac0_0400u32) by (bit_vector)
                                    requires rd < 32u32, w1 == (0x5ac0_0400u32 | (rd << 5u32) | rd);
                                assert(w2 != 0u32 && (w2 & 0xffff_fc00u32) == 0x5300_3c00u32) by (bit_vector)
                                    requires rd < 32u32, w2 == (0x5300_3c00u32 | (rd << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w1);
                            a64_push_raw(&mut code, w2);
                        }
                        (true, 32) => {
                            let w = 0x5ac0_0800u32 | (rd << 5) | rd;
                            proof {
                                assert(w != 0u32 && (w & 0xffff_fc00u32) == 0x5ac0_0800u32) by (bit_vector)
                                    requires rd < 32u32, w == (0x5ac0_0800u32 | (rd << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w);
                        }
                        (true, 64) => {
                            let w = 0xdac0_0c00u32 | (rd << 5) | rd;
                            proof {
                                assert(w != 0u32 && (w & 0xffff_fc00u32) == 0xdac0_0c00u32) by (bit_vector)
                                    requires rd < 32u32, w == (0xdac0_0c00u32 | (rd << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w);
                        }
                        _ => return None,
                    }
                    i += 1;
                    continue;
                }
                if op == BPF_NEG {
                    let w = 0x4b00_03e0u32 | (sf << 31) | (rd << 16) | rd;
                    proof {
                        assert(w != 0u32 && (w & 0x7fe0_ffe0u32) == 0x4b00_03e0u32) by (bit_vector)
                            requires sf <= 1u32, rd < 32u32, w == (0x4b00_03e0u32 | (sf << 31u32) | (rd << 16u32) | rd);
                    }
                    a64_push_raw(&mut code, w);
                    i += 1;
                    continue;
                }
                if op == BPF_MOV && ins.off != 0 {
                    if !ins.is_src_reg() { return None; }
                    let Some(rm) = arm_reg(ins.src()) else { return None; };
                    match ins.off {
                        8 => {
                            let w = 0x1300_1c00u32 | (sf << 31) | (sf << 22) | (rm << 5) | rd;
                            proof {
                                assert(w != 0u32 && (w & 0x7fbf_fc00u32) == 0x1300_1c00u32) by (bit_vector)
                                    requires sf <= 1u32, rd < 32u32, rm < 32u32,
                                        w == (0x1300_1c00u32 | (sf << 31u32) | (sf << 22u32) | (rm << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w);
                        }
                        16 => {
                            let w = 0x1300_3c00u32 | (sf << 31) | (sf << 22) | (rm << 5) | rd;
                            proof {
                                assert(w != 0u32 && (w & 0x7fbf_fc00u32) == 0x1300_3c00u32) by (bit_vector)
                                    requires sf <= 1u32, rd < 32u32, rm < 32u32,
                                        w == (0x1300_3c00u32 | (sf << 31u32) | (sf << 22u32) | (rm << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w);
                        }
                        32 if sf == 1 => {
                            let w = 0x9340_7c00u32 | (rm << 5) | rd;
                            proof {
                                assert(w != 0u32 && (w & 0xffff_fc00u32) == 0x9340_7c00u32) by (bit_vector)
                                    requires rd < 32u32, rm < 32u32,
                                        w == (0x9340_7c00u32 | (rm << 5u32) | rd);
                            }
                            a64_push_raw(&mut code, w);
                        }
                        _ => return None,
                    }
                    i += 1;
                    continue;
                }
                let rm = if ins.is_src_reg() {
                    let Some(r) = arm_reg(ins.src()) else { return None; };
                    r
                } else {
                    emit_mov64_imm(&mut code, 9, ins.imm as i64 as u64);
                    9u32
                };
                match op {
                    BPF_ADD => a64_push_raw(&mut code, a64_alu_rrr(0x0b00_0000u32, sf, rd, rm)),
                    BPF_SUB => a64_push_raw(&mut code, a64_alu_rrr(0x4b00_0000u32, sf, rd, rm)),
                    BPF_MUL => a64_push_raw(&mut code, a64_alu_rrr(0x1b00_7c00u32, sf, rd, rm)),
                    BPF_DIV => a64_push_raw(&mut code, a64_alu_rrr(0x1ac0_0800u32, sf, rd, rm)),
                    BPF_MOD => {
                        a64_push_raw(&mut code, a64_udiv_x10(sf, rd, rm));
                        a64_push_raw(&mut code, a64_msub_x10(sf, rd, rm));
                    }
                    BPF_OR => a64_push_raw(&mut code, a64_alu_rrr(0x2a00_0000u32, sf, rd, rm)),
                    BPF_AND => a64_push_raw(&mut code, a64_alu_rrr(0x0a00_0000u32, sf, rd, rm)),
                    BPF_XOR => a64_push_raw(&mut code, a64_alu_rrr(0x4a00_0000u32, sf, rd, rm)),
                    BPF_LSH => a64_push_raw(&mut code, a64_alu_rrr(0x1ac0_2000u32, sf, rd, rm)),
                    BPF_RSH => a64_push_raw(&mut code, a64_alu_rrr(0x1ac0_2400u32, sf, rd, rm)),
                    BPF_ARSH => a64_push_raw(&mut code, a64_alu_rrr(0x1ac0_2800u32, sf, rd, rm)),
                    BPF_MOV => emit_mov_rr(&mut code, sf, rd, rm),
                    _ => return None,
                }
            }
            BPF_LD => {
                let md = ins.mode();
                if md != BPF_ABS && md != BPF_IND {
                    return None;
                }
                let sz_code: u64 = match ins.size() {
                    0x10 => 1u64, // BPF_B
                    0x08 => 2u64, // BPF_H
                    0x00 => 4u64, // BPF_W
                    _ => return None,
                };
                let is_ind = md == BPF_IND;
                if is_ind {
                    let Some(rs) = arm_reg(ins.src()) else { return None; };
                    emit_mov_rr(&mut code, 1, 9, rs);
                }
                let hid: u64 = 0x9000_0000u64 | sz_code | (if is_ind { 0x10u64 } else { 0u64 });
                emit_mov64_imm(&mut code, 0, hid);
                if is_ind {
                    emit_mov_rr(&mut code, 1, 1, 9);
                    emit_mov64_imm(&mut code, 2, ins.imm as i64 as u64);
                } else {
                    emit_mov64_imm(&mut code, 1, 0u64);
                    #[verifier::truncate]
                    let uimm = ins.imm as u32;
                    emit_mov64_imm(&mut code, 2, uimm as u64);
                }
                emit_mov_rr(&mut code, 1, 6, 27);
                a64_push_raw(&mut code, 0xd63f_0340u32); // blr x26
                emit_mov_rr(&mut code, 1, 7, 0);
            }
            BPF_LDX => {
                if !matches!(ins.mode(), BPF_MEM | BPF_MEMSX) || ins.dst() == 10 {
                    return None;
                }
                let Some(rd) = arm_reg(ins.dst()) else { return None; };
                let Some(rn) = arm_reg(ins.src()) else { return None; };
                let base = emit_addr_off(&mut code, rn, ins.off);
                let sz = ins.size();
                let sz_bits = match sz {
                    0x10 => 0x0000_0000u32,
                    0x08 => 0x4000_0000u32,
                    0x00 => 0x8000_0000u32,
                    0x18 => 0xc000_0000u32,
                    _ => return None,
                };
                if ins.mode() == BPF_MEM {
                    a64_push_raw(&mut code, a64_mem_op(0x3940_0000u32, sz_bits, base, rd));
                } else {
                    if sz == 0x18 { return None; }
                    a64_push_raw(&mut code, a64_mem_op(0x3980_0000u32, sz_bits, base, rd));
                }
            }
            BPF_ST | BPF_STX => {
                if cls == BPF_STX && ins.mode() == BPF_ATOMIC {
                    if !emit_bpf_atomic(&mut code, ins) {
                        return None;
                    }
                } else {
                    if ins.mode() != BPF_MEM {
                        return None;
                    }
                    let Some(rn) = arm_reg(ins.dst()) else { return None; };
                    let rs = if cls == BPF_STX {
                        let Some(r) = arm_reg(ins.src()) else { return None; };
                        r
                    } else {
                        emit_mov64_imm(&mut code, 9, ins.imm as i64 as u64);
                        9u32
                    };
                    let base = emit_addr_off(&mut code, rn, ins.off);
                    let sz_bits = match ins.size() {
                        0x10 => 0x0000_0000u32,
                        0x08 => 0x4000_0000u32,
                        0x00 => 0x8000_0000u32,
                        0x18 => 0xc000_0000u32,
                        _ => return None,
                    };
                    a64_push_raw(&mut code, a64_mem_op(0x3900_0000u32, sz_bits, base, rs));
                }
            }
            BPF_JMP | BPF_JMP32 => {
                let sf = if cls == BPF_JMP { 1u32 } else { 0u32 };
                let op = ins.op();
                if op == BPF_EXIT && cls == BPF_JMP {
                    if is_main_pc[i] {
                        a64_push_raw(&mut code, 0x9108_03ffu32); // add sp, sp, #512
                        a64_push_raw(&mut code, 0xaa07_03e0u32); // mov x0, x7
                        a64_push_raw(&mut code, 0xf940_23fbu32); // ldr x27, [sp, #64]
                        a64_push_raw(&mut code, 0xa943_6bf9u32); // ldp x25, x26, [sp, #48]
                        a64_push_raw(&mut code, 0xa942_5bf5u32); // ldp x21, x22, [sp, #32]
                        a64_push_raw(&mut code, 0xa941_53f3u32); // ldp x19, x20, [sp, #16]
                        a64_push_raw(&mut code, 0xa940_7bfdu32); // ldp x29, x30, [sp, #0]
                        a64_push_raw(&mut code, 0x9101_43ffu32); // add sp, sp, #80
                        a64_push_raw(&mut code, 0xd503_23bfu32); // autiasp
                        a64_push_raw(&mut code, 0xd65f_03c0u32); // ret
                    } else {
                        a64_push_raw(&mut code, 0x9108_03ffu32); // add sp, sp, #512
                        a64_push_raw(&mut code, 0xa942_5bf5u32); // ldp x21, x22, [sp, #32]
                        a64_push_raw(&mut code, 0xa941_53f3u32); // ldp x19, x20, [sp, #16]
                        a64_push_raw(&mut code, 0xa940_7bf9u32); // ldp x25, x30, [sp, #0]
                        a64_push_raw(&mut code, 0x9101_03ffu32); // add sp, sp, #64
                        a64_push_raw(&mut code, 0xd503_23bfu32); // autiasp
                        a64_push_raw(&mut code, 0xd65f_03c0u32); // ret
                    }
                } else if op == BPF_JA {
                    let tgt_opt = if cls == BPF_JMP {
                        branch_target(i, ins.off, n)
                    } else {
                        branch_target_i32(i, ins.imm, n)
                    };
                    let Some(tgt) = tgt_opt else { return None; };
                    fixups.push((code.len(), tgt, 16u8));
                    a64_push_raw(&mut code, a64_branch26_word(0x1400_0000u32, 0u32));
                } else if op == BPF_CALL && cls == BPF_JMP {
                    if ins.src() == BPF_PSEUDO_CALL {
                        let Some(tgt) = branch_target_i32(i, ins.imm, n) else { return None; };
                        fixups.push((code.len(), tgt, 17u8));
                        a64_push_raw(&mut code, a64_branch26_word(0x9400_0000u32, 0u32));
                    } else if ins.src() == 0 {
                        if ins.imm == BPF_FUNC_TAIL_CALL {
                            return None;
                        }
                        emit_mov_rr(&mut code, 1, 5, 4);
                        emit_mov_rr(&mut code, 1, 4, 3);
                        emit_mov_rr(&mut code, 1, 3, 2);
                        emit_mov_rr(&mut code, 1, 2, 1);
                        emit_mov_rr(&mut code, 1, 1, 0);
                        #[verifier::truncate]
                        let fid32 = ins.imm as u32;
                        let fid = fid32 as u64;
                        emit_mov64_imm(&mut code, 0, fid);
                        emit_mov_rr(&mut code, 1, 6, 27);
                        a64_push_raw(&mut code, 0xd63f_0340u32); // blr x26
                        emit_mov_rr(&mut code, 1, 7, 0);
                    } else {
                        return None;
                    }
                } else {
                    let Some(rd) = arm_reg(ins.dst()) else { return None; };
                    let rm = if ins.is_src_reg() {
                        let Some(r) = arm_reg(ins.src()) else { return None; };
                        r
                    } else {
                        emit_mov64_imm(&mut code, 9, ins.imm as i64 as u64);
                        9u32
                    };
                    if op == BPF_JSET {
                        a64_push_raw(&mut code, a64_cmp_tst(0x6a00_001fu32, sf, rd, rm));
                    } else {
                        a64_push_raw(&mut code, a64_cmp_tst(0x6b00_001fu32, sf, rd, rm));
                    }
                    let cond: u8 = match op {
                        BPF_JEQ => 0u8,
                        BPF_JNE | BPF_JSET => 1u8,
                        BPF_JGT => 8u8,
                        BPF_JGE => 2u8,
                        BPF_JLT => 3u8,
                        BPF_JLE => 9u8,
                        BPF_JSGT => 12u8,
                        BPF_JSGE => 10u8,
                        BPF_JSLT => 11u8,
                        BPF_JSLE => 13u8,
                        _ => return None,
                    };
                    let Some(tgt) = branch_target(i, ins.off, n) else { return None; };
                    fixups.push((code.len(), tgt, cond));
                    a64_push_raw(&mut code, a64_bcond_word(0u32, cond));
                }
            }
            _ => return None,
        }
        i += 1;
    }
    vfs::vops::vec_set(&mut insn_pos, n, code.len());
    let code_len = code.len();
    let mut fidx: usize = 0;
    while fidx < fixups.len()
        invariant
            0 <= fidx <= fixups@.len(),
            code@.len() == code_len,
            1 <= code_len && code_len <= 65536,
            code@[0] == 0xd503_245fu32,
            insn_pos@.len() == n + 1,
            call_pos@.len() == n + 1,
            forall|ci: int| 0 <= ci < code_len ==> spec_aarch64_insn_valid(#[trigger] code@[ci]),
            forall|fk: int| 0 <= fk < fixups@.len() ==> (
                (#[trigger] fixups@[fk]).0 < code_len
                && fixups@[fk].1 <= n
                && fixups@[fk].2 <= 17u8
            ),
        decreases fixups@.len() - fidx,
    {
        let (pos, tgt_pc, tag) = fixups[fidx];
        if pos == 0 {
            return None;
        }
        let tgt_idx = if tag == 17 { call_pos[tgt_pc] } else { insn_pos[tgt_pc] };
        if tgt_idx > code_len {
            return None;
        }
        let diff = (tgt_idx as i64) - (pos as i64);
        if tag < 16 {
            if tag > 13 || diff < -0x4_0000 || diff >= 0x4_0000 {
                return None;
            }
            #[verifier::truncate]
            let d32 = diff as i32;
            #[verifier::truncate]
            let u32v = d32 as u32;
            let imm19 = u32_mask(u32v, 0x7_ffffu32);
            let patched = a64_bcond_word(imm19, tag);
            vfs::vops::vec_set(&mut code, pos, patched);
        } else {
            if diff < -0x200_0000 || diff >= 0x200_0000 {
                return None;
            }
            #[verifier::truncate]
            let d32 = diff as i32;
            #[verifier::truncate]
            let u32v = d32 as u32;
            let imm26 = u32_mask(u32v, 0x03ff_ffffu32);
            let op_base = if tag == 17 { 0x9400_0000u32 } else { 0x1400_0000u32 };
            let patched = a64_branch26_word(op_base, imm26);
            vfs::vops::vec_set(&mut code, pos, patched);
        }
        fidx += 1;
    }
    Some(code)
}


} // verus!

#[cfg(verus_keep_ghost)]
verus! {

/// Stage 1 of the A8.2 soundness argument: where the checker's abstract
/// register values point in concrete memory. `fp` is the running frame's stack
/// top and `caller_fp(f)` that of caller frame `f`; `ctx_base` and `pkt_base`
/// are the context and packet starts; `map_val(m, b)` says `b` starts a value
/// of map `m` (value_size bytes), `rb_rec(n, b)` that `b` starts a reserved
/// ring-buffer record of `n` bytes, and `sock_obj(b)` that `b` starts a socket
/// object (80 readable bytes).
pub ghost struct BpfConcEnv {
    pub fp: int,
    pub caller_fp: spec_fn(u8) -> int,
    pub ctx_base: int,
    pub pkt_base: int,
    pub map_val: spec_fn(usize, int) -> bool,
    pub rb_rec: spec_fn(u32, int) -> bool,
    pub sock_obj: spec_fn(int) -> bool,
}

/// The concrete value `x` is one the abstract value `v` describes. Kinds the
/// checker never lets a program dereference (map pointers, maybe-null
/// pointers, the packet end, function pointers) constrain nothing.
pub open spec fn spec_reg_concretizes(v: RegVal, x: int, env: BpfConcEnv) -> bool {
    match v {
        RegVal::Stack(off) => x == env.fp + off,
        RegVal::CallerStack { frame, off } => x == (env.caller_fp)(frame) + off,
        RegVal::Ctx(coff) => x == env.ctx_base + coff,
        RegVal::MapVal { map_idx, off_min, off_max } =>
            exists|vb: int| #[trigger] (env.map_val)(map_idx, vb) && off_min <= x - vb && x - vb <= off_max,
        RegVal::Packet { off_min, off_max, .. } => off_min <= x - env.pkt_base && x - env.pkt_base <= off_max,
        RegVal::Ringbuf { size, off } => exists|rb: int| #[trigger] (env.rb_rec)(size, rb) && x == rb + off,
        RegVal::SockObj | RegVal::SockPtr(_) => (env.sock_obj)(x),
        RegVal::Scalar(b) => 0 <= x <= u64::MAX && spec_scalar_has(b, x as u64),
        _ => true,
    }
}

/// The bytes [addr, addr + sz) lie inside the concrete object the abstract
/// value `v` points into.
pub open spec fn spec_conc_access_in_bounds(
    v: RegVal,
    addr: int,
    sz: int,
    ctx_sz: int,
    map_metas: Seq<BpfMapMeta>,
    env: BpfConcEnv,
) -> bool {
    match v {
        RegVal::Stack(_) => env.fp - MAX_BPF_STACK <= addr && addr + sz <= env.fp,
        RegVal::CallerStack { frame, .. } =>
            (env.caller_fp)(frame) - MAX_BPF_STACK <= addr && addr + sz <= (env.caller_fp)(frame),
        RegVal::Ctx(_) => env.ctx_base <= addr && addr + sz <= env.ctx_base + ctx_sz,
        RegVal::MapVal { map_idx, .. } => map_idx < map_metas.len() && exists|vb: int| #[trigger] (env.map_val)(map_idx, vb)
            && vb <= addr && addr + sz <= vb + (map_metas[map_idx as int].value_size as int),
        RegVal::Packet { range, .. } => env.pkt_base <= addr && addr + sz <= env.pkt_base + range,
        RegVal::Ringbuf { size, .. } =>
            exists|rb: int| #[trigger] (env.rb_rec)(size, rb) && rb <= addr && addr + sz <= rb + (size as int),
        RegVal::SockObj | RegVal::SockPtr(_) =>
            exists|sb: int| #[trigger] (env.sock_obj)(sb) && sb <= addr && addr + sz <= sb + 80,
        _ => false,
    }
}

/// A load, store or atomic the checker accepts (spec_mem_access_safe) touches
/// only bytes inside the object its pointer register points into, whatever
/// concrete values the registers hold, provided each is one its abstract value
/// describes. This is the per-instruction memory step of A8.2; that the
/// relation survives ALU steps and holds on every path are later stages.
/// Stage 2a: pointer arithmetic keeps the register relation. If the pointer
/// value `v` describes `x`, and the operand's concrete value `s` lies in the
/// bounds [lo, hi] the checker had for it, the value step_alu_insn gives the
/// destination (its ensures: spec_ptr_scalar_alu) describes x + s for ADD and
/// x - s for SUB. The sum is taken in integers: a pointer whose offset the
/// checker bounds does not wrap the 64-bit address space. That a scalar's
/// concrete value lies in its bounds after ALU steps (scalar_alu_bounds) is
/// stage 2b.
pub proof fn theorem_ptr_alu_keeps_concretization(
    op: u8,
    v: RegVal,
    lo: int,
    hi: int,
    nv: RegVal,
    x: int,
    s: int,
    env: BpfConcEnv,
)
    requires
        spec_ptr_scalar_alu(op, v, lo, hi, nv),
        spec_reg_concretizes(v, x, env),
        lo <= s <= hi,
    ensures
        spec_reg_concretizes(nv, if op == BPF_ADD { x + s } else { x - s }, env),
{
    let y = if op == BPF_ADD { x + s } else { x - s };
    match v {
        RegVal::MapVal { map_idx, off_min, off_max } => {
            let vb = choose|vb: int| #[trigger] (env.map_val)(map_idx, vb) && off_min <= x - vb && x - vb <= off_max;
            match nv {
                RegVal::MapVal { map_idx: nm, off_min: nlo, off_max: nhi } => {
                    assert((env.map_val)(nm, vb) && nlo <= y - vb && y - vb <= nhi);
                }
                _ => {}
            }
        }
        RegVal::Ringbuf { size, off } => {
            let rb = choose|rb: int| #[trigger] (env.rb_rec)(size, rb) && x == rb + off;
            match nv {
                RegVal::Ringbuf { size: ns, off: no } => {
                    assert((env.rb_rec)(ns, rb) && y == rb + no);
                }
                _ => {}
            }
        }
        _ => {}
    }
}

pub proof fn theorem_mem_access_concrete_in_bounds(
    ins: BpfInsn,
    regs: [RegVal; 11],
    prog_type: u32,
    ctx_sz: i64,
    map_metas: Seq<BpfMapMeta>,
    env: BpfConcEnv,
    conc: Seq<int>,
)
    requires
        spec_mem_access_safe(ins, regs, prog_type, ctx_sz, map_metas),
        conc.len() == 11,
        forall|r: int| 0 <= r < 11 ==> spec_reg_concretizes(#[trigger] regs[r], conc[r], env),
    ensures
        ({
            let p = if ins.spec_class() == BPF_LDX { ins.spec_src() as int } else { ins.spec_dst() as int };
            spec_conc_access_in_bounds(regs[p], conc[p] + (ins.off as int), spec_mem_bytes(ins.spec_size()) as int,
                ctx_sz as int, map_metas, env)
        }),
{
    theorem_mem_access_no_arbitrary_rw(ins, regs, prog_type, ctx_sz, map_metas);
    let p = if ins.spec_class() == BPF_LDX { ins.spec_src() as int } else { ins.spec_dst() as int };
    assert(0 <= p < 11);
    let v = regs[p];
    let x = conc[p];
    let addr = x + (ins.off as int);
    let sz = spec_mem_bytes(ins.spec_size()) as int;
    assert(spec_reg_concretizes(v, x, env));
    match v {
        RegVal::MapVal { map_idx, off_min, off_max } => {
            let vb = choose|vb: int| #[trigger] (env.map_val)(map_idx, vb) && off_min <= x - vb && x - vb <= off_max;
            assert((env.map_val)(map_idx, vb) && vb <= addr
                && addr + sz <= vb + (map_metas[map_idx as int].value_size as int));
        }
        RegVal::Ringbuf { size, off } => {
            let rb = choose|rb: int| #[trigger] (env.rb_rec)(size, rb) && x == rb + off;
            assert((env.rb_rec)(size, rb) && rb <= addr && addr + sz <= rb + (size as int));
        }
        RegVal::SockObj | RegVal::SockPtr(_) => {
            assert((env.sock_obj)(x) && x <= addr && addr + sz <= x + 80);
        }
        _ => {}
    }
}

} // verus!
