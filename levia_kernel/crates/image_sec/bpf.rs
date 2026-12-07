// SPDX-License-Identifier: Apache-2.0
//! Verified eBPF map metadata, bytecode verifier, interpreter, and AArch64 JIT encoder (`kernel/bpf/`).
use crate::crypto;
use alloc::vec;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const BPF_FS_MAGIC: u64 = 0xcafe_4a11;

// ---- Command constants (include/uapi/linux/bpf.h) --------------------------------------

pub const BPF_MAP_CREATE: u32 = 0;
pub const BPF_MAP_LOOKUP_ELEM: u32 = 1;
pub const BPF_MAP_UPDATE_ELEM: u32 = 2;
pub const BPF_MAP_DELETE_ELEM: u32 = 3;
pub const BPF_MAP_GET_NEXT_KEY: u32 = 4;
pub const BPF_PROG_LOAD: u32 = 5;
pub const BPF_OBJ_PIN: u32 = 6;
pub const BPF_OBJ_GET: u32 = 7;
pub const BPF_PROG_ATTACH: u32 = 8;
pub const BPF_PROG_DETACH: u32 = 9;
pub const BPF_PROG_TEST_RUN: u32 = 10;
pub const BPF_PROG_GET_NEXT_ID: u32 = 11;
pub const BPF_MAP_GET_NEXT_ID: u32 = 12;
pub const BPF_PROG_GET_FD_BY_ID: u32 = 13;
pub const BPF_MAP_GET_FD_BY_ID: u32 = 14;
pub const BPF_OBJ_GET_INFO_BY_FD: u32 = 15;
pub const BPF_PROG_QUERY: u32 = 16;
pub const BPF_BTF_LOAD: u32 = 18;
pub const BPF_BTF_GET_FD_BY_ID: u32 = 19;
pub const BPF_MAP_FREEZE: u32 = 22;
pub const BPF_LINK_CREATE: u32 = 28;
pub const BPF_LINK_UPDATE: u32 = 29;
pub const BPF_ENABLE_STATS: u32 = 32;

pub const BPF_MAP_TYPE_HASH: u32 = 1;
pub const BPF_MAP_TYPE_ARRAY: u32 = 2;
pub const BPF_MAP_TYPE_PROG_ARRAY: u32 = 3;
pub const BPF_MAP_TYPE_PERF_EVENT_ARRAY: u32 = 4;
pub const BPF_MAP_TYPE_PERCPU_HASH: u32 = 5;
pub const BPF_MAP_TYPE_PERCPU_ARRAY: u32 = 6;
pub const BPF_MAP_TYPE_STACK_TRACE: u32 = 7;
pub const BPF_MAP_TYPE_CGROUP_ARRAY: u32 = 8;
pub const BPF_MAP_TYPE_LRU_HASH: u32 = 9;
pub const BPF_MAP_TYPE_LRU_PERCPU_HASH: u32 = 10;
pub const BPF_MAP_TYPE_LPM_TRIE: u32 = 11;
pub const BPF_MAP_TYPE_SOCKMAP: u32 = 15;
pub const BPF_MAP_TYPE_SOCKHASH: u32 = 18;
pub const BPF_MAP_TYPE_DEVMAP: u32 = 14;
pub const BPF_MAP_TYPE_SK_STORAGE: u32 = 24;
pub const BPF_MAP_TYPE_DEVMAP_HASH: u32 = 25;
pub const BPF_MAP_TYPE_RINGBUF: u32 = 27;

pub const BPF_PROG_TYPE_UNSPEC: u32 = 0;
pub const BPF_PROG_TYPE_SOCKET_FILTER: u32 = 1;
pub const BPF_PROG_TYPE_KPROBE: u32 = 2;
pub const BPF_PROG_TYPE_SCHED_CLS: u32 = 3;
pub const BPF_PROG_TYPE_SCHED_ACT: u32 = 4;
pub const BPF_PROG_TYPE_TRACEPOINT: u32 = 5;
pub const BPF_PROG_TYPE_XDP: u32 = 6;
pub const BPF_PROG_TYPE_PERF_EVENT: u32 = 7;
pub const BPF_PROG_TYPE_CGROUP_SKB: u32 = 8;
pub const BPF_PROG_TYPE_CGROUP_SOCK: u32 = 9;
pub const BPF_PROG_TYPE_LWT_IN: u32 = 10;
pub const BPF_PROG_TYPE_SOCK_OPS: u32 = 13;
pub const BPF_PROG_TYPE_SK_SKB: u32 = 14;
pub const BPF_PROG_TYPE_CGROUP_DEVICE: u32 = 15;
pub const BPF_PROG_TYPE_SK_MSG: u32 = 16;
pub const BPF_PROG_TYPE_RAW_TRACEPOINT: u32 = 17;
pub const BPF_PROG_TYPE_CGROUP_SOCK_ADDR: u32 = 18;
pub const BPF_PROG_TYPE_CGROUP_SOCKOPT: u32 = 25;

pub const BPF_CGROUP_INET_INGRESS: u32 = 0;
pub const BPF_CGROUP_INET_EGRESS: u32 = 1;
pub const BPF_CGROUP_INET_SOCK_CREATE: u32 = 2;
pub const BPF_CGROUP_SOCK_OPS: u32 = 3;
pub const BPF_CGROUP_DEVICE: u32 = 6;
pub const BPF_SK_MSG_VERDICT: u32 = 7;
pub const BPF_SK_SKB_STREAM_PARSER: u32 = 8;
pub const BPF_SK_SKB_STREAM_VERDICT: u32 = 9;
pub const BPF_CGROUP_INET4_BIND: u32 = 8;
pub const BPF_CGROUP_INET6_BIND: u32 = 9;
pub const BPF_CGROUP_INET4_CONNECT: u32 = 10;
pub const BPF_CGROUP_INET6_CONNECT: u32 = 11;
pub const BPF_CGROUP_UDP4_SENDMSG: u32 = 14;
pub const BPF_CGROUP_UDP6_SENDMSG: u32 = 15;
pub const BPF_CGROUP_UDP4_RECVMSG: u32 = 19;
pub const BPF_CGROUP_UDP6_RECVMSG: u32 = 20;
pub const BPF_CGROUP_GETSOCKOPT: u32 = 21;
pub const BPF_CGROUP_SETSOCKOPT: u32 = 22;
pub const BPF_CGROUP_INET_SOCK_RELEASE: u32 = 34;
pub const BPF_PERF_EVENT: u32 = 41;

pub const BPF_ANY: u64 = 0;
pub const BPF_NOEXIST: u64 = 1;
pub const BPF_EXIST: u64 = 2;
pub const BPF_F_RDONLY: u32 = 1 << 3;
pub const BPF_F_WRONLY: u32 = 1 << 4;

pub const MAX_BPF_INSNS: usize = 4096;
pub const MAX_BPF_REGS: usize = 11;
pub const MAX_BPF_STACK: i64 = 512;
pub const BPF_REG_SIZE: i64 = 8;
pub const MAX_BPF_ENTRIES: u32 = 65536;
pub const MAX_BPF_KEY_SIZE: u32 = 512;
pub const MAX_BPF_VALUE_SIZE: u32 = 4096;
pub const MAX_BPF_ARRAY_BYTES: usize = 4 << 20;

pub const BPF_LD: u8 = 0x00;
pub const BPF_LDX: u8 = 0x01;
pub const BPF_ST: u8 = 0x02;
pub const BPF_STX: u8 = 0x03;
pub const BPF_ALU: u8 = 0x04;
pub const BPF_JMP: u8 = 0x05;
pub const BPF_JMP32: u8 = 0x06;
pub const BPF_ALU64: u8 = 0x07;

pub const BPF_IMM: u8 = 0x00;
pub const BPF_ABS: u8 = 0x20;
pub const BPF_IND: u8 = 0x40;
pub const BPF_MEM: u8 = 0x60;
pub const BPF_MEMSX: u8 = 0x80;
pub const BPF_ATOMIC: u8 = 0xc0;

pub const BPF_ADD: u8 = 0x00;
pub const BPF_SUB: u8 = 0x10;
pub const BPF_MUL: u8 = 0x20;
pub const BPF_DIV: u8 = 0x30;
pub const BPF_OR: u8 = 0x40;
pub const BPF_AND: u8 = 0x50;
pub const BPF_LSH: u8 = 0x60;
pub const BPF_RSH: u8 = 0x70;
pub const BPF_NEG: u8 = 0x80;
pub const BPF_MOD: u8 = 0x90;
pub const BPF_XOR: u8 = 0xa0;
pub const BPF_MOV: u8 = 0xb0;
pub const BPF_ARSH: u8 = 0xc0;
pub const BPF_END: u8 = 0xd0;

pub const BPF_TO_LE: u8 = 0x00;
pub const BPF_TO_BE: u8 = 0x08;

pub const BPF_ATOMIC_FETCH: i32 = 0x01;
pub const BPF_ATOMIC_XCHG: i32 = 0xe1;
pub const BPF_ATOMIC_CMPXCHG: i32 = 0xf1;

pub const BPF_PSEUDO_MAP_FD: usize = 1;
pub const BPF_PSEUDO_MAP_VALUE: usize = 2;
pub const BPF_PSEUDO_CALL: usize = 1;
pub const BPF_PSEUDO_FUNC: usize = 4;

pub const BPF_BTF_MAGIC: u16 = 0xeb9f;
pub const BTF_VERSION: u8 = 1;

pub const BPF_FUNC_MAP_LOOKUP_ELEM: i32 = 1;
pub const BPF_FUNC_MAP_UPDATE_ELEM: i32 = 2;
pub const BPF_FUNC_MAP_DELETE_ELEM: i32 = 3;
pub const BPF_FUNC_PROBE_READ: i32 = 4;
pub const BPF_FUNC_KTIME_GET_NS: i32 = 5;
pub const BPF_FUNC_TRACE_PRINTK: i32 = 6;
pub const BPF_FUNC_GET_PRANDOM_U32: i32 = 7;
pub const BPF_FUNC_GET_SMP_PROCESSOR_ID: i32 = 8;
pub const BPF_FUNC_SKB_STORE_BYTES: i32 = 9;
pub const BPF_FUNC_L3_CSUM_REPLACE: i32 = 10;
pub const BPF_FUNC_L4_CSUM_REPLACE: i32 = 11;
pub const BPF_FUNC_TAIL_CALL: i32 = 12;
pub const BPF_FUNC_CLONE_REDIRECT: i32 = 13;
pub const BPF_FUNC_GET_CURRENT_PID_TGID: i32 = 14;
pub const BPF_FUNC_GET_CURRENT_UID_GID: i32 = 15;
pub const BPF_FUNC_GET_CURRENT_COMM: i32 = 16;
pub const BPF_FUNC_GET_CGROUP_CLASSID: i32 = 17;
pub const BPF_FUNC_SKB_VLAN_PUSH: i32 = 18;
pub const BPF_FUNC_SKB_VLAN_POP: i32 = 19;
pub const BPF_FUNC_PERF_EVENT_READ: i32 = 22;
pub const BPF_FUNC_REDIRECT: i32 = 23;
pub const BPF_FUNC_PERF_EVENT_OUTPUT: i32 = 25;
pub const BPF_FUNC_SKB_LOAD_BYTES: i32 = 26;
pub const BPF_FUNC_GET_STACKID: i32 = 27;
pub const BPF_FUNC_CSUM_DIFF: i32 = 28;
pub const BPF_FUNC_SKB_CHANGE_PROTO: i32 = 31;
pub const BPF_FUNC_SKB_UNDER_CGROUP: i32 = 33;
pub const BPF_FUNC_GET_HASH_RECALC: i32 = 34;
pub const BPF_FUNC_GET_CURRENT_TASK: i32 = 35;
pub const BPF_FUNC_CURRENT_TASK_UNDER_CGROUP: i32 = 37;
pub const BPF_FUNC_SKB_PULL_DATA: i32 = 39;
pub const BPF_FUNC_CSUM_UPDATE: i32 = 40;
pub const BPF_FUNC_GET_NUMA_NODE_ID: i32 = 42;
pub const BPF_FUNC_SKB_CHANGE_HEAD: i32 = 43;
pub const BPF_FUNC_XDP_ADJUST_HEAD: i32 = 44;
pub const BPF_FUNC_PROBE_READ_STR: i32 = 45;
pub const BPF_FUNC_GET_SOCKET_COOKIE: i32 = 46;
pub const BPF_FUNC_GET_SOCKET_UID: i32 = 47;
pub const BPF_FUNC_SETSOCKOPT: i32 = 49;
pub const BPF_FUNC_SKB_ADJUST_ROOM: i32 = 50;
pub const BPF_FUNC_REDIRECT_MAP: i32 = 51;
pub const BPF_FUNC_SK_REDIRECT_MAP: i32 = 52;
pub const BPF_FUNC_SOCK_MAP_UPDATE: i32 = 53;
pub const BPF_FUNC_XDP_ADJUST_META: i32 = 54;
pub const BPF_FUNC_GETSOCKOPT: i32 = 57;
pub const BPF_FUNC_SOCK_OPS_CB_FLAGS_SET: i32 = 59;
pub const BPF_FUNC_MSG_REDIRECT_MAP: i32 = 60;
pub const BPF_FUNC_MSG_APPLY_BYTES: i32 = 61;
pub const BPF_FUNC_MSG_CORK_BYTES: i32 = 62;
pub const BPF_FUNC_MSG_PULL_DATA: i32 = 63;
pub const BPF_FUNC_XDP_ADJUST_TAIL: i32 = 65;
pub const BPF_FUNC_GET_STACK: i32 = 67;
pub const BPF_FUNC_SKB_LOAD_BYTES_RELATIVE: i32 = 68;
pub const BPF_FUNC_FIB_LOOKUP: i32 = 69;
pub const BPF_FUNC_SOCK_HASH_UPDATE: i32 = 70;
pub const BPF_FUNC_MSG_REDIRECT_HASH: i32 = 71;
pub const BPF_FUNC_SK_REDIRECT_HASH: i32 = 72;
pub const BPF_FUNC_SKB_CGROUP_ID: i32 = 79;
pub const BPF_FUNC_GET_CURRENT_CGROUP_ID: i32 = 80;
pub const BPF_FUNC_SKB_ANCESTOR_CGROUP_ID: i32 = 83;
pub const BPF_FUNC_SK_LOOKUP_TCP: i32 = 84;
pub const BPF_FUNC_SK_LOOKUP_UDP: i32 = 85;
pub const BPF_FUNC_SK_RELEASE: i32 = 86;
pub const BPF_FUNC_SK_FULLSOCK: i32 = 95;
pub const BPF_FUNC_SK_STORAGE_GET: i32 = 107;
pub const BPF_FUNC_SEND_SIGNAL: i32 = 109;
pub const BPF_FUNC_PROBE_READ_USER: i32 = 112;
pub const BPF_FUNC_PROBE_READ_KERNEL: i32 = 113;
pub const BPF_FUNC_PROBE_READ_USER_STR: i32 = 114;
pub const BPF_FUNC_PROBE_READ_KERNEL_STR: i32 = 115;
pub const BPF_FUNC_SEND_SIGNAL_THREAD: i32 = 117;
pub const BPF_FUNC_JIFFIES64: i32 = 118;
pub const BPF_FUNC_KTIME_GET_BOOT_NS: i32 = 125;
pub const BPF_FUNC_RINGBUF_OUTPUT: i32 = 130;
pub const BPF_FUNC_RINGBUF_RESERVE: i32 = 131;
pub const BPF_FUNC_RINGBUF_SUBMIT: i32 = 132;
pub const BPF_FUNC_RINGBUF_DISCARD: i32 = 133;
pub const BPF_FUNC_RINGBUF_QUERY: i32 = 134;
pub const BPF_FUNC_LOAD_HDR_OPT: i32 = 143;
pub const BPF_FUNC_STORE_HDR_OPT: i32 = 144;
pub const BPF_FUNC_KTIME_GET_COARSE_NS: i32 = 160;
pub const BPF_FUNC_FOR_EACH_MAP_ELEM: i32 = 164;
pub const BPF_FUNC_SNPRINTF: i32 = 165;
pub const BPF_FUNC_GET_FUNC_IP: i32 = 173;
pub const BPF_FUNC_GET_ATTACH_COOKIE: i32 = 174;
pub const BPF_FUNC_GET_RETVAL: i32 = 186;
pub const BPF_FUNC_SET_RETVAL: i32 = 187;

pub const BPF_JA: u8 = 0x00;
pub const BPF_JEQ: u8 = 0x10;
pub const BPF_JGT: u8 = 0x20;
pub const BPF_JGE: u8 = 0x30;
pub const BPF_JSET: u8 = 0x40;
pub const BPF_JNE: u8 = 0x50;
pub const BPF_JSGT: u8 = 0x60;
pub const BPF_JSGE: u8 = 0x70;
pub const BPF_CALL: u8 = 0x80;
pub const BPF_EXIT: u8 = 0x90;
pub const BPF_JLT: u8 = 0xa0;
pub const BPF_JLE: u8 = 0xb0;
pub const BPF_JSLT: u8 = 0xc0;
pub const BPF_JSLE: u8 = 0xd0;

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum MapKind {
    Ringbuf,
    Array,
    Hash,
}

#[derive(Clone, Copy)]
pub struct BpfMapMeta {
    pub map_type: u32,
    pub key_size: u32,
    pub value_size: u32,
    pub max_entries: u32,
}

impl BpfMapMeta {
    pub open spec fn spec_valid(self) -> bool {
        self.key_size <= MAX_BPF_KEY_SIZE
            && self.value_size <= MAX_BPF_VALUE_SIZE
            && 1 <= self.max_entries
            && self.max_entries <= MAX_BPF_ENTRIES
    }
}

pub fn is_array_map_type(map_type: u32) -> (ok: bool)
    ensures
        ok <==> (
            map_type == BPF_MAP_TYPE_ARRAY
            || map_type == BPF_MAP_TYPE_PROG_ARRAY
            || map_type == BPF_MAP_TYPE_PERF_EVENT_ARRAY
            || map_type == BPF_MAP_TYPE_PERCPU_ARRAY
            || map_type == BPF_MAP_TYPE_CGROUP_ARRAY
            || map_type == BPF_MAP_TYPE_DEVMAP
            || map_type == BPF_MAP_TYPE_SOCKMAP
        ),
{
    matches!(
        map_type,
        BPF_MAP_TYPE_ARRAY
            | BPF_MAP_TYPE_PROG_ARRAY
            | BPF_MAP_TYPE_PERF_EVENT_ARRAY
            | BPF_MAP_TYPE_PERCPU_ARRAY
            | BPF_MAP_TYPE_CGROUP_ARRAY
            | BPF_MAP_TYPE_DEVMAP
            | BPF_MAP_TYPE_SOCKMAP
    )
}

pub fn is_hash_map_type(map_type: u32) -> (ok: bool)
    ensures
        ok <==> (
            map_type == BPF_MAP_TYPE_HASH
            || map_type == BPF_MAP_TYPE_PERCPU_HASH
            || map_type == BPF_MAP_TYPE_STACK_TRACE
            || map_type == BPF_MAP_TYPE_LRU_HASH
            || map_type == BPF_MAP_TYPE_LRU_PERCPU_HASH
            || map_type == BPF_MAP_TYPE_LPM_TRIE
            || map_type == BPF_MAP_TYPE_SOCKHASH
            || map_type == BPF_MAP_TYPE_DEVMAP_HASH
        ),
{
    matches!(
        map_type,
        BPF_MAP_TYPE_HASH
            | BPF_MAP_TYPE_PERCPU_HASH
            | BPF_MAP_TYPE_STACK_TRACE
            | BPF_MAP_TYPE_LRU_HASH
            | BPF_MAP_TYPE_LRU_PERCPU_HASH
            | BPF_MAP_TYPE_LPM_TRIE
            | BPF_MAP_TYPE_SOCKHASH
            | BPF_MAP_TYPE_DEVMAP_HASH
    )
}

pub fn validate_map_create(
    map_type: u32,
    key_size: u32,
    value_size: u32,
    max_entries: u32,
) -> (res: Result<MapKind, i32>)
    ensures
        res.is_ok() ==> (
            (map_type == BPF_MAP_TYPE_SK_STORAGE || (1 <= max_entries && max_entries <= MAX_BPF_ENTRIES))
            && (map_type == BPF_MAP_TYPE_SK_STORAGE ==> max_entries == 0u32)
            && key_size <= MAX_BPF_KEY_SIZE
            && value_size <= MAX_BPF_VALUE_SIZE
        ),
        res.is_ok() && matches!(res.unwrap(), MapKind::Array) ==> (
            key_size == 4u32
            && 1 <= value_size && value_size <= MAX_BPF_VALUE_SIZE
            && (max_entries as usize) * (value_size as usize) <= MAX_BPF_ARRAY_BYTES
        ),
        res.is_ok() && matches!(res.unwrap(), MapKind::Hash) ==> (
            1 <= key_size && key_size <= MAX_BPF_KEY_SIZE
            && value_size <= MAX_BPF_VALUE_SIZE
        ),
        res.is_ok() && matches!(res.unwrap(), MapKind::Ringbuf) ==> (
            key_size == 0u32 && value_size == 0u32 && max_entries >= 4096u32
        ),
{
    if map_type == BPF_MAP_TYPE_SK_STORAGE {
        if max_entries != 0 || key_size != 4 || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
            return Err(EINVAL);
        }
        return Ok(MapKind::Hash);
    }
    if max_entries == 0 || max_entries > MAX_BPF_ENTRIES {
        return Err(EINVAL);
    }
    if map_type == BPF_MAP_TYPE_RINGBUF {
        let is_pow2 = max_entries != 0 && (max_entries & (max_entries - 1)) == 0;
        if key_size != 0 || value_size != 0 || !is_pow2 || max_entries < 4096 {
            return Err(EINVAL);
        }
        return Ok(MapKind::Ringbuf);
    }
    if is_array_map_type(map_type) {
        if key_size != 4 || value_size == 0 || value_size > MAX_BPF_VALUE_SIZE {
            return Err(EINVAL);
        }
        if matches!(map_type, BPF_MAP_TYPE_PROG_ARRAY | BPF_MAP_TYPE_PERF_EVENT_ARRAY | BPF_MAP_TYPE_CGROUP_ARRAY) && value_size != 4 {
            return Err(EINVAL);
        }
        if (map_type == BPF_MAP_TYPE_SOCKMAP || map_type == BPF_MAP_TYPE_DEVMAP) && value_size != 4 && value_size != 8 {
            return Err(EINVAL);
        }
        let Some(tot) = (max_entries as u64).checked_mul(value_size as u64) else {
            return Err(ENOMEM);
        };
        if tot > (MAX_BPF_ARRAY_BYTES as u64) {
            return Err(ENOMEM);
        }
        proof {
            assert((max_entries as int) * (value_size as int) <= 65536 * 4096) by (nonlinear_arith)
                requires
                    1 <= max_entries && max_entries <= 65536u32,
                    1 <= value_size && value_size <= 4096u32;
        }
        return Ok(MapKind::Array);
    }
    if is_hash_map_type(map_type) {
        if key_size == 0 || key_size > MAX_BPF_KEY_SIZE || value_size > MAX_BPF_VALUE_SIZE {
            return Err(EINVAL);
        }
        if map_type == BPF_MAP_TYPE_LPM_TRIE && key_size < 4 {
            return Err(EINVAL);
        }
        if (map_type == BPF_MAP_TYPE_SOCKHASH || map_type == BPF_MAP_TYPE_DEVMAP_HASH) && value_size != 4 && value_size != 8 {
            return Err(EINVAL);
        }
        return Ok(MapKind::Hash);
    }
    Err(EINVAL)
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct BpfInsn {
    pub code: u8,
    pub regs: u8,
    pub off: i16,
    pub imm: i32,
}

global size_of BpfInsn == 8;

impl BpfInsn {
    pub open spec fn spec_dst(self) -> usize {
        (self.regs & 0x0fu8) as usize
    }

    pub open spec fn spec_src(self) -> usize {
        (self.regs >> 4u8) as usize
    }

    pub open spec fn spec_class(self) -> u8 {
        self.code & 0x07u8
    }

    pub open spec fn spec_op(self) -> u8 {
        self.code & 0xf0u8
    }

    pub open spec fn spec_size(self) -> u8 {
        self.code & 0x18u8
    }

    pub open spec fn spec_mode(self) -> u8 {
        self.code & 0xe0u8
    }

    pub open spec fn spec_is_src_reg(self) -> bool {
        (self.code & 0x08u8) != 0u8
    }

    pub fn decode_le(c: &[u8]) -> (ins: Self)
        requires
            c@.len() >= 8,
        ensures
            ins.code == c@[0],
            ins.regs == c@[1],
    {
        #[verifier::truncate]
        let off = u16::from_le_bytes([c[2], c[3]]) as i16;
        #[verifier::truncate]
        let imm = u32::from_le_bytes([c[4], c[5], c[6], c[7]]) as i32;
        BpfInsn {
            code: c[0],
            regs: c[1],
            off,
            imm,
        }
    }

    pub const fn dst(self) -> (d: usize)
        ensures
            d == self.spec_dst(),
            d < 16,
    {
        let r = self.regs;
        let d = (r & 0x0f) as usize;
        proof {
            assert((r & 0x0fu8) < 16u8) by (bit_vector);
        }
        d
    }

    pub const fn src(self) -> (s: usize)
        ensures
            s == self.spec_src(),
            s < 16,
    {
        let r = self.regs;
        let s = (r >> 4) as usize;
        proof {
            assert((r >> 4u8) < 16u8) by (bit_vector);
        }
        s
    }

    pub const fn regs_valid(self) -> (ok: bool)
        ensures
            ok <==> (self.spec_dst() < MAX_BPF_REGS && self.spec_src() < MAX_BPF_REGS),
    {
        self.dst() < MAX_BPF_REGS && self.src() < MAX_BPF_REGS
    }

    pub const fn class(self) -> (c: u8)
        ensures
            c == self.spec_class(),
            c < 8u8,
    {
        let code = self.code;
        let c = code & 0x07;
        proof {
            assert((code & 0x07u8) < 8u8) by (bit_vector);
        }
        c
    }

    pub const fn op(self) -> (o: u8)
        ensures
            o == self.spec_op(),
            (o & 0x0fu8) == 0u8,
    {
        let code = self.code;
        let o = code & 0xf0;
        proof {
            assert(((code & 0xf0u8) & 0x0fu8) == 0u8) by (bit_vector);
        }
        o
    }

    pub const fn size(self) -> (s: u8)
        ensures
            s == self.spec_size(),
            s == 0x00u8 || s == 0x08u8 || s == 0x10u8 || s == 0x18u8,
    {
        let code = self.code;
        let s = code & 0x18;
        proof {
            assert((code & 0x18u8) == 0x00u8
                || (code & 0x18u8) == 0x08u8
                || (code & 0x18u8) == 0x10u8
                || (code & 0x18u8) == 0x18u8) by (bit_vector);
        }
        s
    }

    pub const fn mode(self) -> (m: u8)
        ensures
            m == self.spec_mode(),
            (m & 0x1fu8) == 0u8,
    {
        let code = self.code;
        let m = code & 0xe0;
        proof {
            assert(((code & 0xe0u8) & 0x1fu8) == 0u8) by (bit_vector);
        }
        m
    }

    pub const fn is_src_reg(self) -> (ok: bool)
        ensures
            ok == self.spec_is_src_reg(),
    {
        (self.code & 0x08) != 0
    }
}

pub fn insn_mem_bytes(sz: u8) -> (res: Result<i64, i32>)
    ensures
        res.is_ok() <==> (sz == 0x10u8 || sz == 0x08u8 || sz == 0x00u8 || sz == 0x18u8),
        res.is_ok() ==> (
            res.unwrap() == 1i64 || res.unwrap() == 2i64 || res.unwrap() == 4i64 || res.unwrap() == 8i64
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

pub fn branch_target(pc: usize, off: i16, n: usize) -> (res: Option<usize>)
    requires
        pc < n,
        n <= MAX_BPF_INSNS,
    ensures
        res.is_some() <==> (0 <= (pc as int) + 1 + (off as int) && (pc as int) + 1 + (off as int) < (n as int)),
        res.is_some() ==> (
            res.unwrap() < n
            && (res.unwrap() as int) == (pc as int) + 1 + (off as int)
        ),
{
    let tgt = (pc as i64) + 1 + (off as i64);
    if tgt >= 0 && tgt < (n as i64) {
        Some(tgt as usize)
    } else {
        None
    }
}

pub fn check_stack_align(off: i64, sz: i64) -> (ok: bool)
    requires
        sz == 1i64 || sz == 2i64 || sz == 4i64 || sz == 8i64,
    ensures
        ok <==> (off % sz) == 0,
{
    (off % sz) == 0
}

pub proof fn lemma_max_bpf_stack_aligned()
    ensures
        (MAX_BPF_STACK % 8) == 0,
        (MAX_BPF_STACK % 16) == 0,
{
}

pub fn check_stack_access(base_off: i64, ins_off: i16, sz: i64) -> (res: Result<i64, i32>)
    requires
        -MAX_BPF_STACK <= base_off && base_off <= 0,
        sz == 1i64 || sz == 2i64 || sz == 4i64 || sz == 8i64,
    ensures
        res.is_ok() <==> (-MAX_BPF_STACK <= base_off + (ins_off as i64) && base_off + (ins_off as i64) + sz <= 0),
        res.is_ok() ==> (
            res.unwrap() == base_off + (ins_off as i64)
            && -MAX_BPF_STACK <= res.unwrap()
            && res.unwrap() + sz <= 0
            && 0 <= res.unwrap() + MAX_BPF_STACK
            && res.unwrap() + MAX_BPF_STACK + sz <= MAX_BPF_STACK
        ),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let lo = base_off + (ins_off as i64);
    if lo < -MAX_BPF_STACK || lo + sz > 0 {
        Err(EACCES)
    } else {
        Ok(lo)
    }
}

pub fn check_stack_range(base_off: i64, len: u32) -> (res: Result<(), i32>)
    requires
        -MAX_BPF_STACK <= base_off && base_off <= 0,
        len <= MAX_BPF_VALUE_SIZE,
    ensures
        res.is_ok() <==> (
            (len as i64) <= MAX_BPF_STACK
            && -MAX_BPF_STACK <= base_off
            && base_off + (len as i64) <= 0
            && 0 <= base_off + MAX_BPF_STACK
            && base_off + MAX_BPF_STACK + (len as i64) <= MAX_BPF_STACK
        ),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let sz = len as i64;
    if sz > MAX_BPF_STACK || base_off < -MAX_BPF_STACK || base_off + sz > 0 {
        Err(EACCES)
    } else {
        Ok(())
    }
}

pub fn check_map_access(off: i64, ins_off: i16, sz: i64, vsz: u32, bounded: bool) -> (res: Result<i64, i32>)
    requires
        0 <= off && off <= MAX_BPF_VALUE_SIZE as i64,
        vsz <= MAX_BPF_VALUE_SIZE,
        sz == 1i64 || sz == 2i64 || sz == 4i64 || sz == 8i64,
    ensures
        res.is_ok() <==> (bounded && 0 <= off + (ins_off as i64) && off + (ins_off as i64) + sz <= (vsz as i64)),
        res.is_ok() ==> (0 <= res.unwrap() && res.unwrap() + sz <= (vsz as i64)),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let lo = off + (ins_off as i64);
    if !bounded || lo < 0 || lo + sz > (vsz as i64) {
        Err(EACCES)
    } else {
        Ok(lo)
    }
}

pub fn in_mem_region(addr: u64, sz: usize, base: u64, end: u64) -> (ok: bool)
    ensures
        ok <==> (sz <= u64::MAX as usize && base <= addr && (addr as int) + (sz as int) <= (end as int)),
{
    if sz > (u64::MAX as usize) {
        return false;
    }
    let Some(hi) = addr.checked_add(sz as u64) else {
        return false;
    };
    addr >= base && hi <= end
}

#[derive(Clone, Copy)]
pub struct Tnum {
    pub value: u64,
    pub mask: u64,
}

#[derive(Clone, Copy)]
pub struct ScalarBounds {
    pub tnum: Tnum,
    pub umin: u64,
    pub umax: u64,
    pub smin: i64,
    pub smax: i64,
}

impl ScalarBounds {
    spec fn spec_wf(self) -> bool {
        self.umin <= self.umax && self.smin <= self.smax
    }
}

fn scalar_unknown() -> (res: ScalarBounds)
    ensures
        res.spec_wf(),
{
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
        res.spec_wf(),
        res.smin == v && res.smax == v,
{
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
        res.spec_wf(),
        res.umin == uv && res.umax == uv,
{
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
        res.spec_wf(),
        res.umin == lo && res.umax == hi,
        res.smin == lo as i64 && res.smax == hi as i64,
{
    ScalarBounds {
        tnum: if lo == hi { Tnum { value: lo, mask: 0 } } else { Tnum { value: 0, mask: u64::MAX } },
        umin: lo,
        umax: hi,
        smin: lo as i64,
        smax: hi as i64,
    }
}

fn normalize_scalar(mut b: ScalarBounds) -> (res: Option<ScalarBounds>)
    ensures
        res.is_some() ==> res.unwrap().spec_wf(),
{
    if b.umin > b.umax || b.smin > b.smax {
        return None;
    }
    if b.smin >= 0 {
        let su = b.smin as u64;
        if su > b.umin {
            b.umin = su;
        }
    }
    if b.smax >= 0 {
        let su = b.smax as u64;
        if su < b.umax {
            b.umax = su;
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
        if sv < b.smin || sv > b.smax {
            return None;
        }
        b.smin = sv;
        b.smax = sv;
    }
    Some(b)
}

fn scalar_subsumes(gen: ScalarBounds, spec_b: ScalarBounds) -> bool {
    gen.umin <= spec_b.umin
        && gen.umax >= spec_b.umax
        && gen.smin <= spec_b.smin
        && gen.smax >= spec_b.smax
        && (gen.tnum.mask & spec_b.tnum.mask) == spec_b.tnum.mask
        && ((gen.tnum.value & !gen.tnum.mask) == (spec_b.tnum.value & !gen.tnum.mask))
}

#[derive(Clone, Copy)]
enum RegVal {
    NotInit,
    Scalar(ScalarBounds),
    Ctx(i64),
    Stack(i64),
    MapPtr(usize),
    MapValOrNull(usize),
    MapVal { map_idx: usize, off_min: i64, off_max: i64 },
    Packet { off_min: i64, off_max: i64, range: i64 },
    PacketEnd,
    RingbufOrNull { size: u32 },
    Ringbuf { size: u32, off: i64 },
    SockOrNull(usize),
    SockPtr(usize),
}

spec fn spec_reg_wf(v: RegVal, nmaps: nat) -> bool {
    match v {
        RegVal::Scalar(s) => s.spec_wf(),
        RegVal::Ctx(off) => 0 <= off && off <= 4096,
        RegVal::Stack(off) => -MAX_BPF_STACK <= off && off <= 0,
        RegVal::MapPtr(m) => m < nmaps,
        RegVal::MapValOrNull(m) => m < nmaps,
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
        RegVal::SockOrNull(m) => m < nmaps,
        RegVal::SockPtr(m) => m < nmaps,
        _ => true,
    }
}

spec fn spec_regs_wf(regs: [RegVal; 11], nmaps: nat) -> bool {
    forall|r: int| 0 <= r < 11 ==> spec_reg_wf(#[trigger] regs[r], nmaps)
}

fn reg_eq(a: RegVal, b: RegVal) -> bool {
    match (a, b) {
        (RegVal::NotInit, RegVal::NotInit) => true,
        (RegVal::Scalar(x), RegVal::Scalar(y)) => x.umin == y.umin && x.umax == y.umax
            && x.smin == y.smin && x.smax == y.smax
            && x.tnum.value == y.tnum.value && x.tnum.mask == y.tnum.mask,
        (RegVal::Ctx(o1), RegVal::Ctx(o2)) => o1 == o2,
        (RegVal::Stack(o1), RegVal::Stack(o2)) => o1 == o2,
        (RegVal::MapPtr(m1), RegVal::MapPtr(m2)) => m1 == m2,
        (RegVal::MapValOrNull(m1), RegVal::MapValOrNull(m2)) => m1 == m2,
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
        (RegVal::SockOrNull(m1), RegVal::SockOrNull(m2)) => m1 == m2,
        (RegVal::SockPtr(m1), RegVal::SockPtr(m2)) => m1 == m2,
        _ => false,
    }
}

fn reg_subsumes(gen: RegVal, spec_r: RegVal) -> bool {
    match (gen, spec_r) {
        (RegVal::NotInit, _) => true,
        (RegVal::Scalar(a), RegVal::Scalar(b)) => scalar_subsumes(a, b),
        (RegVal::Ctx(o1), RegVal::Ctx(o2)) => o1 == o2,
        (RegVal::Stack(o1), RegVal::Stack(o2)) => o1 == o2,
        (RegVal::MapPtr(m1), RegVal::MapPtr(m2)) => m1 == m2,
        (RegVal::MapValOrNull(m1), RegVal::MapValOrNull(m2)) => m1 == m2,
        (RegVal::MapValOrNull(m1), RegVal::MapVal { map_idx: m2, off_min: _, off_max: _ }) => m1 == m2,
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
        (RegVal::SockOrNull(m1), RegVal::SockOrNull(m2)) => m1 == m2,
        (RegVal::SockPtr(m1), RegVal::SockPtr(m2)) => m1 == m2,
        _ => false,
    }
}

pub fn alu_scalar_op(is64: bool, op: u8, a: i64, b: i64) -> (res: Option<i64>)
    ensures
        (op == BPF_DIV || op == BPF_MOD) && (if is64 { b as u64 == 0u64 } else { (b as u32) == 0u32 })
            ==> res.is_none(),
{
    if is64 {
        #[verifier::truncate]
        let ua = a as u64;
        #[verifier::truncate]
        let ub = b as u64;
        let r = match op {
            BPF_ADD => ua.wrapping_add(ub),
            BPF_SUB => ua.wrapping_sub(ub),
            BPF_MUL => ua.wrapping_mul(ub),
            BPF_DIV => if ub == 0 { return None; } else { ua / ub },
            BPF_OR => ua | ub,
            BPF_AND => ua & ub,
            BPF_LSH => ua.wrapping_shl((ub & 63) as u32),
            BPF_RSH => ua.wrapping_shr((ub & 63) as u32),
            BPF_NEG => (!ua).wrapping_add(1),
            BPF_MOD => if ub == 0 { return None; } else { ua % ub },
            BPF_XOR => ua ^ ub,
            BPF_MOV => ub,
            BPF_ARSH => (a.wrapping_shr((ub & 63) as u32)) as u64,
            _ => return None,
        };
        #[verifier::truncate]
        let out = r as i64;
        Some(out)
    } else {
        #[verifier::truncate]
        let ua = a as u32;
        #[verifier::truncate]
        let ub = b as u32;
        let r = match op {
            BPF_ADD => ua.wrapping_add(ub),
            BPF_SUB => ua.wrapping_sub(ub),
            BPF_MUL => ua.wrapping_mul(ub),
            BPF_DIV => if ub == 0 { return None; } else { ua / ub },
            BPF_OR => ua | ub,
            BPF_AND => ua & ub,
            BPF_LSH => ua.wrapping_shl(ub & 31),
            BPF_RSH => ua.wrapping_shr(ub & 31),
            BPF_NEG => (!ua).wrapping_add(1),
            BPF_MOD => if ub == 0 { return None; } else { ua % ub },
            BPF_XOR => ua ^ ub,
            BPF_MOV => ub,
            BPF_ARSH => {
                #[verifier::truncate]
                let sa = a as i32;
                #[verifier::truncate]
                let sh = sa.wrapping_shr(ub & 31) as u32;
                sh
            }
            _ => return None,
        };
        Some(r as u64 as i64)
    }
}

pub fn eval_alu64_word(op: u8, a: u64, b: u64) -> (res: Result<u64, i32>)
    ensures
        op == BPF_DIV && b == 0u64 ==> res == Ok::<u64, i32>(0u64),
        op == BPF_MOD && b == 0u64 ==> res == Ok::<u64, i32>(a),
{
    let r = match op {
        BPF_ADD => a.wrapping_add(b),
        BPF_SUB => a.wrapping_sub(b),
        BPF_MUL => a.wrapping_mul(b),
        BPF_DIV => if b == 0 { 0 } else { a / b },
        BPF_OR => a | b,
        BPF_AND => a & b,
        BPF_LSH => a.wrapping_shl((b & 63) as u32),
        BPF_RSH => a.wrapping_shr((b & 63) as u32),
        BPF_NEG => (!a).wrapping_add(1),
        BPF_MOD => if b == 0 { a } else { a % b },
        BPF_XOR => a ^ b,
        BPF_MOV => b,
        BPF_ARSH => {
            #[verifier::truncate]
            let sa = a as i64;
            #[verifier::truncate]
            let sh = sa.wrapping_shr((b & 63) as u32) as u64;
            sh
        }
        _ => return Err(EINVAL),
    };
    Ok(r)
}

pub fn eval_alu32_word(op: u8, a: u32, b: u32) -> (res: Result<u32, i32>)
    ensures
        op == BPF_DIV && b == 0u32 ==> res == Ok::<u32, i32>(0u32),
        op == BPF_MOD && b == 0u32 ==> res == Ok::<u32, i32>(a),
{
    let r = match op {
        BPF_ADD => a.wrapping_add(b),
        BPF_SUB => a.wrapping_sub(b),
        BPF_MUL => a.wrapping_mul(b),
        BPF_DIV => if b == 0 { 0 } else { a / b },
        BPF_OR => a | b,
        BPF_AND => a & b,
        BPF_LSH => a.wrapping_shl(b & 31),
        BPF_RSH => a.wrapping_shr(b & 31),
        BPF_NEG => (!a).wrapping_add(1),
        BPF_MOD => if b == 0 { a } else { a % b },
        BPF_XOR => a ^ b,
        BPF_MOV => b,
        BPF_ARSH => {
            #[verifier::truncate]
            let sa = a as i32;
            #[verifier::truncate]
            let sh = sa.wrapping_shr(b & 31) as u32;
            sh
        }
        _ => return Err(EINVAL),
    };
    Ok(r)
}

pub fn eval_jmp_cond_word(is32: bool, op: u8, a: u64, b: u64) -> Result<bool, i32> {
    let taken = match op {
        BPF_JEQ => a == b,
        BPF_JNE => a != b,
        BPF_JGT => a > b,
        BPF_JGE => a >= b,
        BPF_JLT => a < b,
        BPF_JLE => a <= b,
        BPF_JSET => (a & b) != 0,
        BPF_JSGT => if is32 {
            #[verifier::truncate] let sa = a as u32 as i32;
            #[verifier::truncate] let sb = b as u32 as i32;
            sa > sb
        } else {
            #[verifier::truncate] let sa = a as i64;
            #[verifier::truncate] let sb = b as i64;
            sa > sb
        },
        BPF_JSGE => if is32 {
            #[verifier::truncate] let sa = a as u32 as i32;
            #[verifier::truncate] let sb = b as u32 as i32;
            sa >= sb
        } else {
            #[verifier::truncate] let sa = a as i64;
            #[verifier::truncate] let sb = b as i64;
            sa >= sb
        },
        BPF_JSLT => if is32 {
            #[verifier::truncate] let sa = a as u32 as i32;
            #[verifier::truncate] let sb = b as u32 as i32;
            sa < sb
        } else {
            #[verifier::truncate] let sa = a as i64;
            #[verifier::truncate] let sb = b as i64;
            sa < sb
        },
        BPF_JSLE => if is32 {
            #[verifier::truncate] let sa = a as u32 as i32;
            #[verifier::truncate] let sb = b as u32 as i32;
            sa <= sb
        } else {
            #[verifier::truncate] let sa = a as i64;
            #[verifier::truncate] let sb = b as i64;
            sa <= sb
        },
        _ => return Err(EINVAL),
    };
    Ok(taken)
}

#[derive(Clone, Copy)]
struct StackSpills {
    n: usize,
    slot: [u8; 8],
    val: [RegVal; 8],
}

impl StackSpills {
    spec fn spec_wf(self, nmaps: nat) -> bool {
        self.n <= 8
            && (forall|i: int| 0 <= i < 8 ==> (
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
        slot: [0u8; 8],
        val: [RegVal::NotInit; 8],
    }
}

fn spills_set(mut sp: StackSpills, sl: u8, reg: RegVal, _nmaps: usize) -> (out: StackSpills)
    requires
        sl < 64u8,
        sp.spec_wf(_nmaps as nat),
        spec_reg_wf(reg, _nmaps as nat),
    ensures
        out.spec_wf(_nmaps as nat),
{
    let mut i: usize = 0;
    while i < sp.n
        invariant
            0 <= i <= sp.n,
            sp.spec_wf(_nmaps as nat),
            sl < 64u8,
            spec_reg_wf(reg, _nmaps as nat),
        decreases sp.n - i,
    {
        if sp.slot[i] == sl {
            sp.val[i] = reg;
            return sp;
        }
        i += 1;
    }
    if sp.n < 8 {
        let idx = sp.n;
        sp.slot[idx] = sl;
        sp.val[idx] = reg;
        sp.n = idx + 1;
    } else {
        sp.slot[0] = sl;
        sp.val[0] = reg;
    }
    sp
}

fn spills_clear(mut sp: StackSpills, sl: u8, _nmaps: usize) -> (out: StackSpills)
    requires
        sp.spec_wf(_nmaps as nat),
    ensures
        out.spec_wf(_nmaps as nat),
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
    sp
}

fn spills_get(sp: StackSpills, sl: u8, _nmaps: usize) -> (res: Option<RegVal>)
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

fn spills_subsumes(gen: StackSpills, spec_s: StackSpills) -> bool {
    let mut i: usize = 0;
    while i < gen.n && i < 8
        invariant
            0 <= i <= 8,
        decreases 8 - i,
    {
        let mut found = false;
        let gval = gen.val[i];
        if !matches!(gval, RegVal::NotInit) {
            let sl = gen.slot[i];
            let mut j: usize = 0;
            while j < spec_s.n && j < 8
                invariant
                    0 <= j <= 8,
                decreases 8 - j,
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

#[derive(Clone, Copy)]
struct PathSnap {
    regs: [RegVal; 11],
    stack_init: u64,
    active_rb: u32,
    call_depth: u8,
    spills: StackSpills,
}

impl PathSnap {
    spec fn spec_wf(self, nmaps: nat) -> bool {
        spec_regs_wf(self.regs, nmaps) && self.spills.spec_wf(nmaps)
    }
}

struct PathState {
    pc: usize,
    regs: [RegVal; 11],
    stack_init: u64,
    spills: StackSpills,
    active_rb: u32,
    frames: Vec<CallFrame>,
    ancestors: Vec<(usize, PathSnap)>,
}

impl PathState {
    spec fn spec_wf(&self, n: nat, nmaps: nat) -> bool {
        self.pc < n
            && spec_regs_wf(self.regs, nmaps)
            && self.spills.spec_wf(nmaps)
            && self.frames@.len() <= 8
            && (forall|f: int| 0 <= f < self.frames@.len() ==> (#[trigger] self.frames@[f]).spec_wf(n, nmaps))
            && (forall|a: int| 0 <= a < self.ancestors@.len() ==> (#[trigger] self.ancestors@[a]).1.spec_wf(nmaps))
    }
}

fn state_snap(s: &PathState, _nmaps: usize) -> (out: PathSnap)
    requires
        spec_regs_wf(s.regs, _nmaps as nat),
        s.spills.spec_wf(_nmaps as nat),
    ensures
        out.spec_wf(_nmaps as nat),
{
    #[verifier::truncate]
    let d = s.frames.len() as u8;
    PathSnap {
        regs: s.regs,
        stack_init: s.stack_init,
        active_rb: s.active_rb,
        call_depth: d,
        spills: s.spills,
    }
}

fn clone_state(s: &PathState, _n: usize, _nmaps: usize) -> (out: PathState)
    requires
        s.spec_wf(_n as nat, _nmaps as nat),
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
    let mut anc_c: Vec<(usize, PathSnap)> = Vec::with_capacity(s.ancestors.len());
    let mut j: usize = 0;
    let alen = s.ancestors.len();
    while j < alen
        invariant
            0 <= j <= alen,
            alen == s.ancestors@.len(),
            anc_c@.len() == j,
            forall|a: int| 0 <= a < alen ==> (#[trigger] s.ancestors@[a]).1.spec_wf(_nmaps as nat),
            forall|a: int| 0 <= a < j ==> (#[trigger] anc_c@[a]).1.spec_wf(_nmaps as nat),
        decreases alen - j,
    {
        anc_c.push(s.ancestors[j]);
        j += 1;
    }
    PathState {
        pc: s.pc,
        regs: s.regs,
        stack_init: s.stack_init,
        spills: s.spills,
        active_rb: s.active_rb,
        frames: frames_c,
        ancestors: anc_c,
    }
}

fn snap_eq(a: &PathSnap, b: &PathSnap) -> bool {
    if a.stack_init != b.stack_init || a.active_rb != b.active_rb || a.call_depth != b.call_depth {
        return false;
    }
    let mut r: usize = 0;
    while r < 11
        invariant
            0 <= r <= 11,
        decreases 11 - r,
    {
        if !reg_eq(a.regs[r], b.regs[r]) {
            return false;
        }
        r += 1;
    }
    true
}

fn snap_subsumes(gen: &PathSnap, spec_s: &PathSnap) -> bool {
    if gen.call_depth != spec_s.call_depth || gen.active_rb != spec_s.active_rb {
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
    spills_subsumes(gen.spills, spec_s.spills)
}

enum WorkItem {
    Visit(PathState),
    Finish(usize, PathSnap),
}

spec fn spec_work_wf(w: WorkItem, n: nat, nmaps: nat) -> bool {
    match w {
        WorkItem::Visit(st) => st.spec_wf(n, nmaps),
        WorkItem::Finish(fpc, sn) => fpc < n && sn.spec_wf(nmaps),
    }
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

fn branch_target_i32(pc: usize, imm: i32, n: usize) -> (res: Option<usize>)
    requires
        pc < n,
        n <= MAX_BPF_INSNS,
    ensures
        res.is_some() ==> res.unwrap() < n,
{
    let tgt = (pc as i64) + 1 + (imm as i64);
    if tgt >= 0 && tgt < (n as i64) {
        Some(tgt as usize)
    } else {
        None
    }
}

pub fn ctx_max_bytes(prog_type: u32) -> (sz: i64)
    ensures
        0 <= sz && sz <= 4096,
{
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
        BPF_PROG_TYPE_CGROUP_SOCK_ADDR => 64,
        BPF_PROG_TYPE_CGROUP_SOCKOPT => 64,
        _ => 0,
    }
}

fn is_net_skb_prog(prog_type: u32) -> bool {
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

fn scalar_alu_bounds(is64: bool, op: u8, off: i16, a: ScalarBounds, b: ScalarBounds) -> (res: ScalarBounds)
    requires
        a.spec_wf(),
        b.spec_wf(),
    ensures
        res.spec_wf(),
{
    if op == BPF_END {
        if off != 0 {
            return scalar_unknown();
        }
        let bw = b.smin;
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
    if a.umin == a.umax && b.umin == b.umax {
        #[verifier::truncate]
        let sa = a.umin as i64;
        #[verifier::truncate]
        let sb = b.umin as i64;
        if let Some(v) = alu_scalar_op(is64, op, sa, sb) {
            return scalar_const(v);
        }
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
                if let Some(n) = normalize_scalar(res) {
                    return n;
                }
                res
            }
            BPF_RSH => {
                if b.umin == b.umax && b.umin < 64 {
                    #[verifier::truncate]
                    let sh = b.umin as u32;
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
                    #[verifier::truncate]
                    let sh = b.umin as u32;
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
        b.spec_wf(),
    ensures
        res.is_some() ==> res.unwrap().spec_wf(),
{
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
    normalize_scalar(r)
}

fn check_stack_range_init(stack_init: u64, off: i64, len: u32) -> (ok: bool)
    requires
        -MAX_BPF_STACK <= off && off <= 0,
        len <= MAX_BPF_VALUE_SIZE,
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

fn mark_stack_range_init(mut stack_init: u64, mut spills: StackSpills, off: i64, len: u32, _nmaps: usize) -> (out: (u64, StackSpills))
    requires
        -MAX_BPF_STACK <= off && off <= 0,
        len <= MAX_BPF_VALUE_SIZE,
        (off + (len as i64)) <= 0,
        spills.spec_wf(_nmaps as nat),
    ensures
        out.1.spec_wf(_nmaps as nat),
{
    if len == 0 {
        return (stack_init, spills);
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
        stack_init = stack_init | (1u64 << sl);
        spills = spills_clear(spills, sl as u8, _nmaps);
        sl += 1;
    }
    (stack_init, spills)
}

pub fn validate_btf_bytes(btf: &[u8]) -> (res: Result<u32, i32>) {
    let len = btf.len();
    if len < 24 || len > (16 << 20) {
        return Err(EINVAL);
    }
    let magic = (btf[0] as u16) | ((btf[1] as u16) << 8);
    let version = btf[2];
    let flags = btf[3];
    let hdr_len = (btf[4] as u32)
        | ((btf[5] as u32) << 8)
        | ((btf[6] as u32) << 16)
        | ((btf[7] as u32) << 24);
    if magic != BPF_BTF_MAGIC || version != BTF_VERSION || flags != 0 || hdr_len < 24 || (hdr_len as usize) > len {
        return Err(EINVAL);
    }
    let mut h: usize = 24;
    while h < (hdr_len as usize)
        invariant
            24 <= h <= hdr_len as usize,
            (hdr_len as usize) <= len,
            len == btf@.len(),
        decreases (hdr_len as usize) - h,
    {
        if btf[h] != 0 {
            return Err(EINVAL);
        }
        h += 1;
    }
    let type_off = (btf[8] as u32)
        | ((btf[9] as u32) << 8)
        | ((btf[10] as u32) << 16)
        | ((btf[11] as u32) << 24);
    let type_len = (btf[12] as u32)
        | ((btf[13] as u32) << 8)
        | ((btf[14] as u32) << 16)
        | ((btf[15] as u32) << 24);
    let str_off = (btf[16] as u32)
        | ((btf[17] as u32) << 8)
        | ((btf[18] as u32) << 16)
        | ((btf[19] as u32) << 24);
    let str_len = (btf[20] as u32)
        | ((btf[21] as u32) << 8)
        | ((btf[22] as u32) << 16)
        | ((btf[23] as u32) << 24);

    if (type_off % 4) != 0 || (type_len % 4) != 0 {
        return Err(EINVAL);
    }
    let type_start = (hdr_len as usize) + (type_off as usize);
    let type_end = type_start + (type_len as usize);
    let str_start = (hdr_len as usize) + (str_off as usize);
    let str_end = str_start + (str_len as usize);
    if type_end > len || str_end > len {
        return Err(EINVAL);
    }
    if type_len > 0 && str_len > 0 && type_end > str_start && str_end > type_start {
        return Err(EINVAL);
    }
    if str_len > 0 {
        if btf[str_start] != 0 || btf[str_end - 1] != 0 {
            return Err(EINVAL);
        }
    }
    let mut off = type_start;
    let mut nr_types: u32 = 0;
    while off < type_end
        invariant
            len <= (16usize << 20),
            type_start <= off <= type_end,
            type_end <= len,
            len == btf@.len(),
        decreases type_end - off,
    {
        if type_end - off < 12 || nr_types >= 0x000f_ffff {
            return Err(EINVAL);
        }
        let name_off = (btf[off] as u32)
            | ((btf[off + 1] as u32) << 8)
            | ((btf[off + 2] as u32) << 16)
            | ((btf[off + 3] as u32) << 24);
        if name_off >= str_len {
            return Err(EINVAL);
        }
        let info = (btf[off + 4] as u32)
            | ((btf[off + 5] as u32) << 8)
            | ((btf[off + 6] as u32) << 16)
            | ((btf[off + 7] as u32) << 24);
        let vlen = (info & 0xffff) as usize;
        let kind = (info >> 24) & 0x1f;
        let extra: usize = match kind {
            1 | 14 | 17 => 4,
            3 => 12,
            4 | 5 => vlen * 12,
            6 => vlen * 8,
            13 => vlen * 8,
            15 => vlen * 12,
            19 => vlen * 12,
            2 | 7 | 8 | 9 | 10 | 11 | 12 | 16 | 18 => 0,
            _ => return Err(EINVAL),
        };
        if extra > type_end - off - 12 {
            return Err(EINVAL);
        }
        off = off + 12 + extra;
        nr_types += 1;
    }
    if off != type_end {
        return Err(EINVAL);
    }
    Ok(nr_types)
}

pub fn compute_prog_tag(insns: &[BpfInsn]) -> (tag: [u8; 8]) {
    let n = insns.len();
    let max_n = if n > MAX_BPF_INSNS { MAX_BPF_INSNS } else { n };
    let mut raw: Vec<u8> = Vec::with_capacity(max_n * 8);
    let mut i: usize = 0;
    while i < max_n
        invariant
            0 <= i <= max_n,
            max_n <= insns@.len(),
            max_n <= MAX_BPF_INSNS,
        decreases max_n - i,
    {
        let ins = insns[i];
        raw.push(ins.code);
        raw.push(ins.regs);
        #[verifier::truncate]
        let o0 = (ins.off as u16 % 256) as u8;
        #[verifier::truncate]
        let o1 = ((ins.off as u16 / 256) % 256) as u8;
        raw.push(o0);
        raw.push(o1);
        let imm_val: u32 = if ins.code == 0x18 && ins.src() == BPF_PSEUDO_MAP_FD {
            0u32
        } else {
            #[verifier::truncate]
            let uv = ins.imm as u32;
            uv
        };
        raw.push((imm_val % 256) as u8);
        raw.push(((imm_val / 256) % 256) as u8);
        raw.push(((imm_val / 65536) % 256) as u8);
        raw.push(((imm_val / 16777216) % 256) as u8);
        i += 1;
    }
    let digest = crypto::sha1(&raw);
    [
        digest[0], digest[1], digest[2], digest[3],
        digest[4], digest[5], digest[6], digest[7],
    ]
}

pub fn lpm_prefix_matches(query: &[u8], entry_key: &[u8], prefix_bits: u32) -> (ok: bool) {
    if query.len() < 4 || entry_key.len() != query.len() {
        return false;
    }
    let data_bytes = query.len() - 4;
    if data_bytes > MAX_BPF_KEY_SIZE as usize || (prefix_bits as usize) > data_bytes * 8 {
        return false;
    }
    let full_bytes = (prefix_bits / 8) as usize;
    let rem_bits = (prefix_bits % 8) as u32;
    let mut i: usize = 0;
    let _qlen = query.len();
    let _elen = entry_key.len();
    while i < full_bytes
        invariant
            0 <= i <= full_bytes,
            full_bytes <= data_bytes,
            4 + data_bytes == _qlen,
            _qlen == _elen,
            _qlen == query@.len(),
            _elen == entry_key@.len(),
        decreases full_bytes - i,
    {
        if query[4 + i] != entry_key[4 + i] {
            return false;
        }
        i += 1;
    }
    if rem_bits > 0 && full_bytes < data_bytes {
        #[verifier::truncate]
        let mask = ((0xffu32 << (8 - rem_bits)) & 0xff) as u8;
        if (query[4 + full_bytes] & mask) != (entry_key[4 + full_bytes] & mask) {
            return false;
        }
    }
    true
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
        decreases n - i,
    {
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
            } else if ins.src() != 0 {
                log_str(log, b"unsupported ld_imm64 src\n");
                return Err(EINVAL);
            }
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
        i += 1;
    }
    Ok(())
}

fn check_mem_readable(
    reg: RegVal,
    off_delta: i16,
    len: u32,
    stack_init: u64,
    ctx_sz: i64,
    map_metas: &[BpfMapMeta],
) -> (res: Result<(), i32>)
    requires
        spec_reg_wf(reg, map_metas@.len()),
        len <= MAX_BPF_VALUE_SIZE,
        0 <= ctx_sz && ctx_sz <= 4096,
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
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

fn check_helper_call(
    helper_id: i32,
    prog_type: u32,
    regs: &[RegVal; 11],
    stack_init: &mut u64,
    spills: &mut StackSpills,
    active_rb: &mut u32,
    map_metas: &[BpfMapMeta],
    log: &mut Vec<u8>,
) -> (res: Result<RegVal, i32>)
    requires
        old(spills).spec_wf(map_metas@.len()),
        spec_regs_wf(*regs, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        final(spills).spec_wf(map_metas@.len()),
        res.is_ok() ==> spec_reg_wf(res.unwrap(), map_metas@.len()),
{
    let nmaps = map_metas.len();
    let ctx_sz = ctx_max_bytes(prog_type);
    match helper_id {
        BPF_FUNC_MAP_LOOKUP_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else {
                log_str(log, b"R1 type!=map_ptr in map_lookup_elem\n");
                return Err(EACCES);
            };
            if midx >= map_metas.len() { return Err(EACCES); }
            check_mem_readable(regs[2], 0, map_metas[midx].key_size, *stack_init, ctx_sz, map_metas)?;
            let mt = map_metas[midx].map_type;
            if mt == BPF_MAP_TYPE_SOCKMAP || mt == BPF_MAP_TYPE_SOCKHASH {
                Ok(RegVal::SockOrNull(midx))
            } else {
                Ok(RegVal::MapValOrNull(midx))
            }
        }
        BPF_FUNC_MAP_UPDATE_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            check_mem_readable(regs[2], 0, map_metas[midx].key_size, *stack_init, ctx_sz, map_metas)?;
            check_mem_readable(regs[3], 0, map_metas[midx].value_size, *stack_init, ctx_sz, map_metas)?;
            if !matches!(regs[4], RegVal::Scalar(_)) { return Err(EACCES); }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_MAP_DELETE_ELEM => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            check_mem_readable(regs[2], 0, map_metas[midx].key_size, *stack_init, ctx_sz, map_metas)?;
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
                    let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, len_u32, nmaps);
                    *stack_init = ni;
                    *spills = ns;
                }
                RegVal::MapVal { map_idx, off_min, off_max } => {
                    if map_idx >= map_metas.len() { return Err(EACCES); }
                    if off_max + (len_u32 as i64) > (map_metas[map_idx].value_size as i64) || off_min < 0 {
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
                check_mem_readable(regs[1], 0, szb.umax as u32, *stack_init, ctx_sz, map_metas)?;
            } else {
                let RegVal::Stack(off) = regs[1] else { return Err(EACCES); };
                check_stack_range(off, szb.umax as u32)?;
                let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, szb.umax as u32, nmaps);
                *stack_init = ni;
                *spills = ns;
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_GET_CURRENT_COMM => {
            let RegVal::Scalar(szb) = regs[2] else { return Err(EACCES); };
            if szb.umin == 0 || szb.umax > MAX_BPF_STACK as u64 {
                return Err(EACCES);
            }
            let RegVal::Stack(off) = regs[1] else { return Err(EACCES); };
            check_stack_range(off, szb.umax as u32)?;
            let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, szb.umax as u32, nmaps);
            *stack_init = ni;
            *spills = ns;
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
                check_mem_readable(regs[4], 0, szb.umax as u32, *stack_init, ctx_sz, map_metas)?;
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
            let RegVal::Stack(off) = regs[2] else { return Err(EACCES); };
            check_stack_range(off, szb.umax as u32)?;
            let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, szb.umax as u32, nmaps);
            *stack_init = ni;
            *spills = ns;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_RINGBUF_OUTPUT => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() || map_metas[midx].map_type != BPF_MAP_TYPE_RINGBUF { return Err(EACCES); }
            let RegVal::Scalar(szb) = regs[3] else { return Err(EACCES); };
            if szb.umax == 0 || szb.umax > MAX_BPF_VALUE_SIZE as u64 { return Err(EACCES); }
            check_mem_readable(regs[2], 0, szb.umax as u32, *stack_init, ctx_sz, map_metas)?;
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
            let RegVal::Stack(off) = regs[3] else { return Err(EACCES); };
            check_stack_range(off, szb.umax as u32)?;
            let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, szb.umax as u32, nmaps);
            *stack_init = ni;
            *spills = ns;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SKB_STORE_BYTES => {
            if !is_net_skb_prog(prog_type) || !matches!(regs[1], RegVal::Ctx(_)) { return Err(EINVAL); }
            let RegVal::Scalar(szb) = regs[4] else { return Err(EACCES); };
            if szb.umax == 0 || szb.umax > MAX_BPF_VALUE_SIZE as u64 { return Err(EACCES); }
            check_mem_readable(regs[3], 0, szb.umax as u32, *stack_init, ctx_sz, map_metas)?;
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
                check_mem_readable(regs[3], 0, map_metas[midx].key_size, *stack_init, ctx_sz, map_metas)?;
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
                check_mem_readable(regs[3], 0, map_metas[midx].key_size, *stack_init, ctx_sz, map_metas)?;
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
            check_mem_readable(regs[3], 0, map_metas[midx].key_size, *stack_init, ctx_sz, map_metas)?;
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
            let RegVal::Stack(off) = regs[2] else { return Err(EACCES); };
            check_stack_range(off, szb.umax as u32)?;
            let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, szb.umax as u32, nmaps);
            *stack_init = ni;
            *spills = ns;
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SK_STORAGE_GET => {
            let RegVal::MapPtr(midx) = regs[1] else { return Err(EACCES); };
            if midx >= map_metas.len() { return Err(EACCES); }
            Ok(RegVal::MapValOrNull(midx))
        }
        BPF_FUNC_LOAD_HDR_OPT => {
            if let (RegVal::Stack(off), RegVal::Scalar(szb)) = (regs[2], regs[3]) {
                if szb.umax <= MAX_BPF_STACK as u64 && szb.umax > 0 {
                    check_stack_range(off, szb.umax as u32)?;
                    let (ni, ns) = mark_stack_range_init(*stack_init, *spills, off, szb.umax as u32, nmaps);
                    *stack_init = ni;
                    *spills = ns;
                }
            }
            Ok(RegVal::Scalar(scalar_unknown()))
        }
        BPF_FUNC_SKB_CHANGE_PROTO | BPF_FUNC_SKB_CHANGE_HEAD | BPF_FUNC_SOCK_OPS_CB_FLAGS_SET
        | BPF_FUNC_SK_LOOKUP_TCP | BPF_FUNC_SK_LOOKUP_UDP | BPF_FUNC_SK_RELEASE
        | BPF_FUNC_SK_FULLSOCK | BPF_FUNC_STORE_HDR_OPT | BPF_FUNC_FOR_EACH_MAP_ELEM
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
        dst < 11 && src < 11,
        pc + 1 < _n,
        0 <= ctx_sz && ctx_sz <= 4096,
        old(st).spec_wf(_n as nat, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        final(st).spec_wf(_n as nat, map_metas@.len()),
{
    let is64 = ins.class() == BPF_ALU64;
    let op = ins.op();
    if op == BPF_END {
        let RegVal::Scalar(sb) = st.regs[dst] else {
            log_str(log, b"BPF_END requires scalar\n");
            return Err(EACCES);
        };
        let bw = scalar_const(ins.imm as i64);
        st.regs[dst] = RegVal::Scalar(scalar_alu_bounds(is64, BPF_END, 0, sb, bw));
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
                st.regs[dst] = RegVal::Scalar(scalar_alu_bounds(is64, op, 0, a, b));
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
            _ => {
                log_str(log, b"disallowed ALU pointer arithmetic\n");
                return Err(EACCES);
            }
        }
    }
    st.pc = pc + 1;
    Ok(())
}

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
        pc + 1 < _n,
        0 <= ctx_sz && ctx_sz <= 4096,
        old(st).spec_wf(_n as nat, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
    ensures
        final(st).spec_wf(_n as nat, map_metas@.len()),
{
    let nmaps = map_metas.len();
    let sz = insn_mem_bytes(ins.size())?;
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
                st.spills = spills_clear(st.spills, slot, nmaps);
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
                        if let Some(spv) = spills_get(st.spills, slot, nmaps) {
                            st.regs[dst] = spv;
                        } else {
                            st.regs[dst] = RegVal::Scalar(scalar_unknown());
                        }
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else {
                    let (ni, mut ns) = mark_stack_range_init(st.stack_init, st.spills, lo, sz as u32, nmaps);
                    st.stack_init = ni;
                    if ins.class() == BPF_STX && sz == 8 && check_stack_align(lo, 8) {
                        ns = spills_set(ns, slot, st.regs[src], nmaps);
                    }
                    st.spills = ns;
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
                    if !matches!(prog_type, BPF_PROG_TYPE_SCHED_CLS | BPF_PROG_TYPE_SCHED_ACT | BPF_PROG_TYPE_CGROUP_SKB | BPF_PROG_TYPE_SOCK_OPS | BPF_PROG_TYPE_CGROUP_SOCK_ADDR) {
                        return Err(EACCES);
                    }
                } else if prog_type == BPF_PROG_TYPE_XDP || prog_type == BPF_PROG_TYPE_SK_MSG {
                    if lo == 0 && (sz == 4 || sz == 8) {
                        st.regs[dst] = RegVal::Packet { off_min: 0, off_max: 0, range: 0 };
                    } else if lo == 8 && (sz == 4 || sz == 8) {
                        st.regs[dst] = RegVal::PacketEnd;
                    } else {
                        st.regs[dst] = RegVal::Scalar(scalar_unknown());
                    }
                } else if is_net_skb_prog(prog_type) {
                    if lo == 76 && (sz == 4 || sz == 8) {
                        st.regs[dst] = RegVal::Packet { off_min: 0, off_max: 0, range: 0 };
                    } else if lo == 80 && (sz == 4 || sz == 8) {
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
            _ => {
                log_str(log, b"invalid memory access base ptr\n");
                return Err(EACCES);
            }
        }
    }
    st.pc = pc + 1;
    Ok(())
}

fn step_jmp_insn(
    ins: BpfInsn,
    pc: usize,
    n: usize,
    dst: usize,
    src: usize,
    prog_type: u32,
    cur_snap: PathSnap,
    map_metas: &[BpfMapMeta],
    mut st: PathState,
    work: &mut Vec<WorkItem>,
    seen_exit: &mut bool,
    log: &mut Vec<u8>,
) -> (res: Result<(), i32>)
    requires
        dst < 11 && src < 11,
        pc < n && n <= MAX_BPF_INSNS,
        cur_snap.spec_wf(map_metas@.len()),
        st.spec_wf(n as nat, map_metas@.len()),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
        forall|w: int| 0 <= w < old(work)@.len() ==> spec_work_wf(#[trigger] old(work)@[w], n as nat, map_metas@.len()),
    ensures
        forall|w: int| 0 <= w < final(work)@.len() ==> spec_work_wf(#[trigger] final(work)@[w], n as nat, map_metas@.len()),
{
    let nmaps = map_metas.len();
    let op = ins.op();
    if op == BPF_EXIT {
        if st.frames.len() > 0 {
            let fr = st.frames.pop().unwrap();
            let ret_v = st.regs[0];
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
                    st.spec_wf(n as nat, nmaps as nat),
                decreases 6 - r,
            {
                st.regs[r] = RegVal::NotInit;
                r += 1;
            }
            st.regs[0] = ret_v;
            st.pc = fr.ret_pc;
            work.push(WorkItem::Visit(st));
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
        }
    } else if op == BPF_CALL {
        if pc + 1 >= n {
            return Err(EINVAL);
        }
        if src == BPF_PSEUDO_CALL {
            if st.frames.len() >= 8 {
                log_str(log, b"bpf subprog call stack depth > 8\n");
                return Err(EACCES);
            }
            let Some(tgt) = branch_target_i32(pc, ins.imm, n) else {
                return Err(EINVAL);
            };
            let fr = CallFrame {
                ret_pc: pc + 1,
                r6: st.regs[6],
                r7: st.regs[7],
                r8: st.regs[8],
                r9: st.regs[9],
                stack_init: st.stack_init,
                spills: st.spills,
            };
            st.frames.push(fr);
            st.regs[6] = RegVal::NotInit;
            st.regs[7] = RegVal::NotInit;
            st.regs[8] = RegVal::NotInit;
            st.regs[9] = RegVal::NotInit;
            st.regs[10] = RegVal::Stack(0);
            st.stack_init = 0;
            st.spills = empty_spills();
            st.pc = tgt;
            if st.ancestors.len() < 128 {
                st.ancestors.push((pc, cur_snap));
            }
            work.push(WorkItem::Visit(st));
        } else {
            let ret_r = check_helper_call(
                ins.imm,
                prog_type,
                &st.regs,
                &mut st.stack_init,
                &mut st.spills,
                &mut st.active_rb,
                map_metas,
                log,
            )?;
            st.regs[0] = ret_r;
            if matches!(ins.imm, BPF_FUNC_RINGBUF_SUBMIT | BPF_FUNC_RINGBUF_DISCARD) {
                let mut rk: usize = 0;
                while rk < 11
                    invariant
                        0 <= rk <= 11,
                        st.spec_wf(n as nat, nmaps as nat),
                    decreases 11 - rk,
                {
                    if matches!(st.regs[rk], RegVal::Ringbuf { .. }) {
                        st.regs[rk] = RegVal::NotInit;
                    }
                    rk += 1;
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
            work.push(WorkItem::Visit(st));
        }
    } else if op == BPF_JA {
        let tgt_opt = if ins.class() == BPF_JMP {
            branch_target(pc, ins.off, n)
        } else {
            branch_target_i32(pc, ins.imm, n)
        };
        let Some(tgt) = tgt_opt else { return Err(EINVAL); };
        if tgt <= pc && st.ancestors.len() < 128 {
            st.ancestors.push((pc, cur_snap));
        }
        st.pc = tgt;
        work.push(WorkItem::Visit(st));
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
        let cur_regs = st.regs;
        let mut ft_st = clone_state(&st, n, nmaps);
        let mut br_st = st;
        ft_st.pc = pc + 1;
        br_st.pc = tgt;
        if tgt <= pc && br_st.ancestors.len() < 128 {
            br_st.ancestors.push((pc, cur_snap));
        }

        let mut ft_ok = true;
        let mut br_ok = true;

        if !ins.is_src_reg() && ins.imm == 0 {
            match br_st.regs[dst] {
                RegVal::MapValOrNull(midx) => {
                    let nn = RegVal::MapVal { map_idx: midx, off_min: 0, off_max: 0 };
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_st.regs[dst] = zero;
                        ft_st.regs[dst] = nn;
                    } else if op == BPF_JNE {
                        br_st.regs[dst] = nn;
                        ft_st.regs[dst] = zero;
                    }
                }
                RegVal::RingbufOrNull { size } => {
                    let nn = RegVal::Ringbuf { size, off: 0 };
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_st.regs[dst] = zero;
                        if br_st.active_rb > 0 { br_st.active_rb -= 1; }
                        ft_st.regs[dst] = nn;
                    } else if op == BPF_JNE {
                        br_st.regs[dst] = nn;
                        ft_st.regs[dst] = zero;
                        if ft_st.active_rb > 0 { ft_st.active_rb -= 1; }
                    }
                }
                RegVal::SockOrNull(midx) => {
                    let nn = RegVal::SockPtr(midx);
                    let zero = RegVal::Scalar(scalar_const(0));
                    if op == BPF_JEQ {
                        br_st.regs[dst] = zero;
                        ft_st.regs[dst] = nn;
                    } else if op == BPF_JNE {
                        br_st.regs[dst] = nn;
                        ft_st.regs[dst] = zero;
                    }
                }
                _ => {}
            }
        }

        if ins.is_src_reg() {
            match (cur_regs[dst], cur_regs[src]) {
                (RegVal::Packet { off_min, off_max, range }, RegVal::PacketEnd) => {
                    let new_r = if off_max > range { off_max } else { range };
                    if op == BPF_JGT {
                        ft_st.regs[dst] = RegVal::Packet { off_min, off_max, range: new_r };
                    } else if op == BPF_JLE {
                        br_st.regs[dst] = RegVal::Packet { off_min, off_max, range: new_r };
                    }
                }
                _ => {}
            }
        }

        let cmp_const: Option<i64> = if !ins.is_src_reg() {
            Some(ins.imm as i64)
        } else if let RegVal::Scalar(sb) = cur_regs[src] {
            if sb.smin == sb.smax { Some(sb.smin) } else { None }
        } else {
            None
        };
        if let (RegVal::Scalar(db), Some(cval)) = (cur_regs[dst], cmp_const) {
            match refine_scalar_const(op, db, cval, false, is32) {
                Some(nb) => ft_st.regs[dst] = RegVal::Scalar(nb),
                None => ft_ok = false,
            }
            match refine_scalar_const(op, db, cval, true, is32) {
                Some(nb) => br_st.regs[dst] = RegVal::Scalar(nb),
                None => br_ok = false,
            }
        }

        if ft_ok {
            work.push(WorkItem::Visit(ft_st));
        }
        if br_ok {
            work.push(WorkItem::Visit(br_st));
        }
    }
    Ok(())
}

pub fn verify_program_core(
    insns: &[BpfInsn],
    is_ld_imm_hi: &[bool],
    pc_to_map: &[usize],
    map_metas: &[BpfMapMeta],
    prog_type: u32,
    log: &mut Vec<u8>,
) -> (res: Result<u32, i32>)
    requires
        is_ld_imm_hi@.len() == insns@.len(),
        pc_to_map@.len() == insns@.len(),
        forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
{
    let n = insns.len();
    if n == 0 || n > MAX_BPF_INSNS {
        log_str(log, b"invalid insn count\n");
        return Err(EINVAL);
    }
    let ctx_sz = ctx_max_bytes(prog_type);
    if ctx_sz == 0 {
        log_str(log, b"unsupported prog_type\n");
        return Err(EINVAL);
    }
    validate_insn_table(insns, is_ld_imm_hi, pc_to_map, map_metas, prog_type, log)?;

    let mut init_regs = [RegVal::NotInit; 11];
    init_regs[1] = RegVal::Ctx(0);
    init_regs[10] = RegVal::Stack(0);
    let init_state = PathState {
        pc: 0,
        regs: init_regs,
        stack_init: 0,
        spills: empty_spills(),
        active_rb: 0,
        frames: Vec::new(),
        ancestors: Vec::new(),
    };

    let nmaps = map_metas.len();
    let mut completed_head: Vec<usize> = vec![usize::MAX; n];
    let mut completed_nodes: Vec<(PathSnap, usize)> = Vec::new();
    let mut work: Vec<WorkItem> = Vec::new();
    work.push(WorkItem::Visit(init_state));

    let max_steps: usize = 65536;
    let mut steps: usize = 0;
    let mut verified_insns: u32 = 0;
    let mut seen_exit = false;

    while work.len() > 0 && steps < max_steps
        invariant
            n == insns@.len(),
            1 <= n <= MAX_BPF_INSNS,
            nmaps == map_metas@.len(),
            completed_head@.len() == n,
            pc_to_map@.len() == n,
            is_ld_imm_hi@.len() == n,
            steps <= max_steps,
            0 <= ctx_sz && ctx_sz <= 4096,
            forall|k: int| 0 <= k < map_metas@.len() ==> (#[trigger] map_metas@[k]).spec_valid(),
            forall|w: int| 0 <= w < work@.len() ==> spec_work_wf(#[trigger] work@[w], n as nat, nmaps as nat),
            forall|c: int| 0 <= c < completed_nodes@.len() ==> (#[trigger] completed_nodes@[c]).0.spec_wf(nmaps as nat),
        decreases max_steps - steps,
    {
        steps += 1;
        let item = work.pop().unwrap();
        let mut st = match item {
            WorkItem::Finish(fpc, fsnap) => {
                let old_head = completed_head[fpc];
                let new_id = completed_nodes.len();
                completed_nodes.push((fsnap, old_head));
                vfs::vops::vec_set(&mut completed_head, fpc, new_id);
                continue;
            }
            WorkItem::Visit(s) => s,
        };
        let pc = st.pc;
        if is_ld_imm_hi[pc] {
            log_str(log, b"jump into middle of ld_imm64\n");
            return Err(EINVAL);
        }
        let cur_snap = state_snap(&st, nmaps);

        let mut ai: usize = 0;
        let alen = st.ancestors.len();
        while ai < alen
            invariant
                0 <= ai <= alen,
                alen == st.ancestors@.len(),
            decreases alen - ai,
        {
            let (apc, ref asnap) = st.ancestors[ai];
            if apc == pc && snap_eq(asnap, &cur_snap) {
                log_str(log, b"infinite loop detected at pc ");
                log_u64(log, pc as u64);
                log_str(log, b"\n");
                return Err(EINVAL);
            }
            ai += 1;
        }

        if st.frames.len() == 0 {
            let mut cur_node = completed_head[pc];
            let mut csteps: usize = 0;
            let mut pruned = false;
            while cur_node < completed_nodes.len() && csteps < 64
                invariant
                    0 <= csteps <= 64,
                decreases 64 - csteps,
            {
                if snap_subsumes(&completed_nodes[cur_node].0, &cur_snap) {
                    pruned = true;
                    break;
                }
                cur_node = completed_nodes[cur_node].1;
                csteps += 1;
            }
            if pruned {
                continue;
            }
            work.push(WorkItem::Finish(pc, cur_snap));
        }

        if verified_insns < 1_000_000 {
            verified_insns += 1;
        }
        let ins = insns[pc];
        if !ins.regs_valid() {
            return Err(EINVAL);
        }
        let dst = ins.dst();
        let src = ins.src();

        if ins.code == 0x18 {
            if pc + 2 >= n {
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
            work.push(WorkItem::Visit(st));
            continue;
        }

        match ins.class() {
            BPF_ALU | BPF_ALU64 => {
                if pc + 1 >= n {
                    return Err(EINVAL);
                }
                step_alu_insn(ins, pc, n, dst, src, ctx_sz, map_metas, &mut st, log)?;
                work.push(WorkItem::Visit(st));
            }
            BPF_LDX | BPF_ST | BPF_STX => {
                if pc + 1 >= n {
                    return Err(EINVAL);
                }
                step_mem_insn(ins, pc, n, dst, src, prog_type, ctx_sz, map_metas, &mut st, log)?;
                work.push(WorkItem::Visit(st));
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
                work.push(WorkItem::Visit(st));
            }
            BPF_JMP | BPF_JMP32 => {
                step_jmp_insn(ins, pc, n, dst, src, prog_type, cur_snap, map_metas, st, &mut work, &mut seen_exit, log)?;
            }
            _ => return Err(EINVAL),
        }
    }
    if steps >= max_steps && work.len() > 0 {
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

// ---- AArch64 Native JIT Encoder --------------------------------------------------------

const fn arm_reg(bpf_reg: usize) -> (res: Option<u32>)
    ensures
        res.is_some() ==> res.unwrap() < 32u32,
{
    match bpf_reg {
        0 => Some(7),   // x7 = BPF R0
        1 => Some(0),   // x0 = BPF R1 (ctx)
        2 => Some(1),   // x1 = BPF R2
        3 => Some(2),   // x2 = BPF R3
        4 => Some(3),   // x3 = BPF R4
        5 => Some(4),   // x4 = BPF R5
        6 => Some(19),  // x19 = BPF R6
        7 => Some(20),  // x20 = BPF R7
        8 => Some(21),  // x21 = BPF R8
        9 => Some(22),  // x22 = BPF R9
        10 => Some(25), // x25 = BPF R10 (stack top)
        _ => None,
    }
}

fn emit_mov64_imm(code: &mut Vec<u32>, rd: u32, imm: u64)
    requires
        rd < 32u32,
    ensures
        old(code)@.len() + 1 <= final(code)@.len() && final(code)@.len() <= old(code)@.len() + 4,
{
    #[verifier::truncate]
    let b0 = (imm as u32) & 0xffff;
    code.push(0xd280_0000 | (b0 << 5) | rd); // movz xd, #lo
    let b1 = ((imm >> 16) as u32) & 0xffff;
    let b2 = ((imm >> 32) as u32) & 0xffff;
    let b3 = ((imm >> 48) as u32) & 0xffff;
    if b1 != 0 { code.push(0xf2a0_0000 | (b1 << 5) | rd); }
    if b2 != 0 { code.push(0xf2c0_0000 | (b2 << 5) | rd); }
    if b3 != 0 { code.push(0xf2e0_0000 | (b3 << 5) | rd); }
}

fn emit_mov_rr(code: &mut Vec<u32>, sf: u32, rd: u32, rm: u32)
    requires
        sf <= 1u32,
        rd < 32u32,
        rm < 32u32,
    ensures
        final(code)@.len() == old(code)@.len() + 1,
{
    // ORR Rd, RZR, Rm
    code.push(0x2a00_03e0 | (sf << 31) | (rm << 16) | rd);
}

fn emit_addr_off(code: &mut Vec<u32>, base_arm: u32, off: i16) -> (res: u32)
    requires
        base_arm < 32u32,
    ensures
        res < 32u32,
        old(code)@.len() <= final(code)@.len() && final(code)@.len() <= old(code)@.len() + 5,
{
    if off == 0 {
        return base_arm;
    }
    emit_mov64_imm(code, 10, off as i64 as u64);
    code.push(0x8b0a_0000 | (base_arm << 5) | 10); // add x10, base, x10
    10u32
}

pub fn jit_encode(insns: &[BpfInsn]) -> (res: Option<Vec<u32>>)
    ensures
        res.is_some() ==> (1 <= res.unwrap()@.len() && res.unwrap()@.len() <= 65536),
{
    let n = insns.len();
    if n == 0 || n > MAX_BPF_INSNS {
        return None;
    }

    // Pre-scan to distinguish main body vs BPF_PSEUDO_CALL subprogram bodies.
    let mut is_subprog_entry: Vec<bool> = vec![false; n];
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
            k += 2;
            continue;
        }
        if ins.class() == BPF_JMP && ins.op() == BPF_CALL && ins.src() == BPF_PSEUDO_CALL {
            let Some(tgt) = branch_target_i32(k, ins.imm, n) else { return None; };
            vfs::vops::vec_set(&mut is_subprog_entry, tgt, true);
        }
        k += 1;
    }

    let mut is_main_pc: Vec<bool> = vec![false; n];
    let mut main_stk: Vec<usize> = Vec::new();
    main_stk.push(0);
    let mut scan_steps: usize = 0;
    while main_stk.len() > 0 && scan_steps < MAX_BPF_INSNS * 2
        invariant
            n == insns@.len(),
            n <= MAX_BPF_INSNS,
            is_main_pc@.len() == n,
            scan_steps <= MAX_BPF_INSNS * 2,
        decreases MAX_BPF_INSNS * 2 - scan_steps,
    {
        scan_steps += 1;
        let pc = main_stk.pop().unwrap();
        if pc >= n || is_main_pc[pc] {
            continue;
        }
        vfs::vops::vec_set(&mut is_main_pc, pc, true);
        let ins = insns[pc];
        if ins.code == 0x18 {
            if pc + 2 < n {
                main_stk.push(pc + 2);
            }
            continue;
        }
        let cls = ins.class();
        if cls == BPF_JMP || cls == BPF_JMP32 {
            let op = ins.op();
            if op == BPF_EXIT {
            } else if op == BPF_CALL {
                if pc + 1 < n { main_stk.push(pc + 1); }
            } else if op == BPF_JA {
                let tgt_opt = if cls == BPF_JMP { branch_target(pc, ins.off, n) } else { branch_target_i32(pc, ins.imm, n) };
                if let Some(tgt) = tgt_opt { main_stk.push(tgt); }
            } else {
                if pc + 1 < n { main_stk.push(pc + 1); }
                if let Some(tgt) = branch_target(pc, ins.off, n) { main_stk.push(tgt); }
            }
        } else if pc + 1 < n {
            main_stk.push(pc + 1);
        }
    }

    let mut code: Vec<u32> = Vec::with_capacity(n * 8 + 32);
    // Main prologue: preserve x29,x30,x19..x22,x25,x26,x27; save helper veneer (x1->x26), runtime (x2->x27); allocate 512B BPF stack (x25 = R10).
    code.push(0xd101_43ff); // sub sp, sp, #80
    code.push(0xa900_7bfd); // stp x29, x30, [sp, #0]
    code.push(0x9100_03fd); // mov x29, sp
    code.push(0xa901_53f3); // stp x19, x20, [sp, #16]
    code.push(0xa902_5bf5); // stp x21, x22, [sp, #32]
    code.push(0xa903_6bf9); // stp x25, x26, [sp, #48]
    code.push(0xf900_23fb); // str x27, [sp, #64]
    emit_mov_rr(&mut code, 1, 26, 1);
    emit_mov_rr(&mut code, 1, 27, 2);
    code.push(0xd108_03ff); // sub sp, sp, #512
    code.push(0x9108_03f9); // add x25, sp, #512

    let mut insn_pos: Vec<usize> = vec![0usize; n + 1];
    let mut fixups: Vec<(usize, usize, u8)> = Vec::new();

    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == insns@.len(),
            1 <= n <= MAX_BPF_INSNS,
            insn_pos@.len() == n + 1,
            is_subprog_entry@.len() == n,
            is_main_pc@.len() == n,
            1 <= code@.len() && code@.len() <= 65536,
            forall|fk: int| 0 <= fk < fixups@.len() ==> (
                (#[trigger] fixups@[fk]).0 < code@.len()
                && fixups@[fk].1 <= n
                && fixups@[fk].2 <= 17u8
            ),
        decreases n - i,
    {
        if code.len() + 32 > 65536 {
            return None;
        }
        vfs::vops::vec_set(&mut insn_pos, i, code.len());
        if is_subprog_entry[i] && !is_main_pc[i] {
            code.push(0xd101_03ff); // sub sp, sp, #64
            code.push(0xa900_7bf9); // stp x25, x30, [sp, #0]
            code.push(0xa901_53f3); // stp x19, x20, [sp, #16]
            code.push(0xa902_5bf5); // stp x21, x22, [sp, #32]
            code.push(0xd108_03ff); // sub sp, sp, #512
            code.push(0x9108_03f9); // add x25, sp, #512
        }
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
                // Resolve map pointer at instruction PC via runtime helper veneer (id = 0x8000_0000 | pc).
                emit_mov64_imm(&mut code, 0, 0x8000_0000u64 | (i as u64));
                emit_mov_rr(&mut code, 1, 6, 27);
                code.push(0xd63f_0340); // blr x26
                emit_mov_rr(&mut code, 1, rd, 0);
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
                    let is_be = ins.is_src_reg();
                    match (is_be, ins.imm) {
                        (false, 16) => code.push(0x5300_3c00 | (rd << 5) | rd), // uxth wd, wd
                        (false, 32) => code.push(0x2a00_03e0 | (rd << 16) | rd), // mov wd, wd
                        (false, 64) => {}
                        (true, 16) => {
                            code.push(0x5ac0_0400 | (rd << 5) | rd); // rev16 wd, wd
                            code.push(0x5300_3c00 | (rd << 5) | rd); // uxth wd, wd
                        }
                        (true, 32) => code.push(0x5ac0_0800 | (rd << 5) | rd), // rev wd, wd
                        (true, 64) => code.push(0xdac0_0c00 | (rd << 5) | rd), // rev xd, xd
                        _ => return None,
                    }
                    i += 1;
                    continue;
                }
                if op == BPF_NEG {
                    code.push(0x4b00_03e0 | (sf << 31) | (rd << 16) | rd);
                    i += 1;
                    continue;
                }
                if op == BPF_MOV && ins.off != 0 {
                    if !ins.is_src_reg() { return None; }
                    let Some(rm) = arm_reg(ins.src()) else { return None; };
                    match ins.off {
                        8 => code.push(0x1300_1c00 | (sf << 31) | (sf << 22) | (rm << 5) | rd),
                        16 => code.push(0x1300_3c00 | (sf << 31) | (sf << 22) | (rm << 5) | rd),
                        32 if sf == 1 => code.push(0x9340_7c00 | (rm << 5) | rd),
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
                    BPF_ADD => code.push(0x0b00_0000 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_SUB => code.push(0x4b00_0000 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_MUL => code.push(0x1b00_7c00 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_DIV => code.push(0x1ac0_0800 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_MOD => {
                        code.push(0x1ac0_0800 | (sf << 31) | (rm << 16) | (rd << 5) | 10);
                        code.push(0x1b00_8000 | (sf << 31) | (rm << 16) | (rd << 10) | (10 << 5) | rd);
                    }
                    BPF_OR => code.push(0x2a00_0000 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_AND => code.push(0x0a00_0000 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_XOR => code.push(0x4a00_0000 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_LSH => code.push(0x1ac0_2000 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_RSH => code.push(0x1ac0_2400 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_ARSH => code.push(0x1ac0_2800 | (sf << 31) | (rm << 16) | (rd << 5) | rd),
                    BPF_MOV => emit_mov_rr(&mut code, sf, rd, rm),
                    _ => return None,
                }
            }
            BPF_LDX => {
                if !matches!(ins.mode(), BPF_MEM | BPF_MEMSX) || ins.dst() == 10 {
                    return None;
                }
                let Some(rd) = arm_reg(ins.dst()) else { return None; };
                let Some(rn) = arm_reg(ins.src()) else { return None; };
                let base = emit_addr_off(&mut code, rn, ins.off);
                let sz = ins.size();
                if ins.mode() == BPF_MEM {
                    match sz {
                        0x10 => code.push(0x3940_0000 | (base << 5) | rd),
                        0x08 => code.push(0x7940_0000 | (base << 5) | rd),
                        0x00 => code.push(0xb940_0000 | (base << 5) | rd),
                        0x18 => code.push(0xf940_0000 | (base << 5) | rd),
                        _ => return None,
                    }
                } else {
                    match sz {
                        0x10 => code.push(0x3980_0000 | (base << 5) | rd),
                        0x08 => code.push(0x7980_0000 | (base << 5) | rd),
                        0x00 => code.push(0xb980_0000 | (base << 5) | rd),
                        _ => return None,
                    }
                }
            }
            BPF_ST | BPF_STX => {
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
                match ins.size() {
                    0x10 => code.push(0x3900_0000 | (base << 5) | rs),
                    0x08 => code.push(0x7900_0000 | (base << 5) | rs),
                    0x00 => code.push(0xb900_0000 | (base << 5) | rs),
                    0x18 => code.push(0xf900_0000 | (base << 5) | rs),
                    _ => return None,
                }
            }
            BPF_JMP | BPF_JMP32 => {
                let sf = if cls == BPF_JMP { 1u32 } else { 0u32 };
                let op = ins.op();
                if op == BPF_EXIT && cls == BPF_JMP {
                    if is_main_pc[i] {
                        code.push(0x9108_03ff); // add sp, sp, #512
                        code.push(0xaa07_03e0); // mov x0, x7
                        code.push(0xf940_23fb); // ldr x27, [sp, #64]
                        code.push(0xa943_6bf9); // ldp x25, x26, [sp, #48]
                        code.push(0xa942_5bf5); // ldp x21, x22, [sp, #32]
                        code.push(0xa941_53f3); // ldp x19, x20, [sp, #16]
                        code.push(0xa940_7bfd); // ldp x29, x30, [sp, #0]
                        code.push(0x9101_43ff); // add sp, sp, #80
                        code.push(0xd65f_03c0); // ret
                    } else {
                        code.push(0x9108_03ff); // add sp, sp, #512
                        code.push(0xa942_5bf5); // ldp x21, x22, [sp, #32]
                        code.push(0xa941_53f3); // ldp x19, x20, [sp, #16]
                        code.push(0xa940_7bf9); // ldp x25, x30, [sp, #0]
                        code.push(0x9101_03ff); // add sp, sp, #64
                        code.push(0xd65f_03c0); // ret
                    }
                } else if op == BPF_JA {
                    let tgt_opt = if cls == BPF_JMP {
                        branch_target(i, ins.off, n)
                    } else {
                        branch_target_i32(i, ins.imm, n)
                    };
                    let Some(tgt) = tgt_opt else { return None; };
                    fixups.push((code.len(), tgt, 16u8));
                    code.push(0x1400_0000);
                } else if op == BPF_CALL && cls == BPF_JMP {
                    if ins.src() == BPF_PSEUDO_CALL {
                        let Some(tgt) = branch_target_i32(i, ins.imm, n) else { return None; };
                        fixups.push((code.len(), tgt, 17u8));
                        code.push(0x9400_0000);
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
                        code.push(0xd63f_0340); // blr x26
                        emit_mov_rr(&mut code, 1, 7, 0); // x7 = R0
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
                        code.push(0x6a00_001f | (sf << 31) | (rm << 16) | (rd << 5));
                    } else {
                        code.push(0x6b00_001f | (sf << 31) | (rm << 16) | (rd << 5));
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
                    code.push(0x5400_0000 | (cond as u32));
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
            insn_pos@.len() == n + 1,
            forall|fk: int| 0 <= fk < fixups@.len() ==> (
                (#[trigger] fixups@[fk]).0 < code_len
                && fixups@[fk].1 <= n
                && fixups@[fk].2 <= 17u8
            ),
        decreases fixups@.len() - fidx,
    {
        let (pos, tgt_pc, tag) = fixups[fidx];
        let tgt_idx = insn_pos[tgt_pc];
        if tgt_idx > code_len {
            return None;
        }
        let diff = (tgt_idx as i64) - (pos as i64);
        if tag < 16 {
            if diff < -0x4_0000 || diff >= 0x4_0000 {
                return None;
            }
            #[verifier::truncate]
            let d32 = diff as i32;
            #[verifier::truncate]
            let imm19 = (d32 & 0x7_ffff) as u32;
            vfs::vops::vec_set(&mut code, pos, 0x5400_0000 | (imm19 << 5) | (tag as u32));
        } else {
            if diff < -0x200_0000 || diff >= 0x200_0000 {
                return None;
            }
            #[verifier::truncate]
            let d32 = diff as i32;
            #[verifier::truncate]
            let u32v = d32 as u32;
            let imm26 = u32v & 0x03ff_ffff;
            let op_base = if tag == 17 { 0x9400_0000u32 } else { 0x1400_0000u32 };
            vfs::vops::vec_set(&mut code, pos, op_base | imm26);
        }
        fidx += 1;
    }
    Some(code)
}

pub fn jit_calc_order(bytes: usize) -> (res: Option<usize>)
    requires
        bytes <= 262_144,
    ensures
        res.is_some() ==> (
            res.unwrap() <= 6
            && (4096usize << res.unwrap()) >= bytes
        ),
{
    let mut order: usize = 0;
    while order < 6 && (4096usize << order) < bytes
        invariant
            0 <= order <= 6,
            bytes <= 262_144,
        decreases 6 - order,
    {
        order += 1;
    }
    if (4096usize << order) < bytes {
        None
    } else {
        Some(order)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<BpfInsn>() == 8);
