// SPDX-License-Identifier: Apache-2.0
//! Verified eBPF map metadata, bytecode verifier, interpreter, and AArch64 JIT encoder (`kernel/bpf/`).
use crate::crypto;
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

// ---- Concrete ALU semantics -------------------------------------------------
// What each ALU instruction computes (Documentation/bpf/standardization/
// instruction-set.rst). The interpreters run the eval_* functions below, whose
// ensures are these specs, and the checker's scalar bounds are proved against
// the same specs (image_bpf::scalar_alu_bounds), so the two cannot disagree
// about a value.

pub open spec fn spec_bswap16(v: u16) -> u16 {
    (v << 8u16) | (v >> 8u16)
}

pub open spec fn spec_bswap32(v: u32) -> u32 {
    ((v & 0xffu32) << 24u32) | ((v & 0xff00u32) << 8u32) | ((v >> 8u32) & 0xff00u32) | (v >> 24u32)
}

pub open spec fn spec_bswap64(v: u64) -> u64 {
    ((spec_bswap32(v as u32) as u64) << 32u64) | (spec_bswap32((v >> 32u64) as u32) as u64)
}

pub fn bswap16_word(v: u16) -> (res: u16)
    ensures res == spec_bswap16(v),
{
    (v << 8u16) | (v >> 8u16)
}

pub fn bswap32_word(v: u32) -> (res: u32)
    ensures res == spec_bswap32(v),
{
    ((v & 0xffu32) << 24u32) | ((v & 0xff00u32) << 8u32) | ((v >> 8u32) & 0xff00u32) | (v >> 24u32)
}

pub fn bswap64_word(v: u64) -> (res: u64)
    ensures res == spec_bswap64(v),
{
    #[verifier::truncate]
    let lo = v as u32;
    #[verifier::truncate]
    let hi = (v >> 32u64) as u32;
    ((bswap32_word(lo) as u64) << 32u64) | (bswap32_word(hi) as u64)
}

/// BPF_END of width `bits` on a little-endian machine. `swap` is set for
/// BPF_ALU|BPF_TO_BE and for BPF_ALU64 (bswap, which swaps whatever the
/// source bit says); BPF_ALU|BPF_TO_LE only truncates.
pub open spec fn spec_end_word(swap: bool, bits: i32, v: u64) -> Option<u64> {
    if bits == 16 {
        Some(if swap { spec_bswap16(v as u16) as u64 } else { (v as u16) as u64 })
    } else if bits == 32 {
        Some(if swap { spec_bswap32(v as u32) as u64 } else { (v as u32) as u64 })
    } else if bits == 64 {
        Some(if swap { spec_bswap64(v) } else { v })
    } else {
        None
    }
}

pub fn eval_end_word(swap: bool, bits: i32, v: u64) -> (res: Option<u64>)
    ensures res == spec_end_word(swap, bits, v),
{
    #[verifier::truncate]
    let v16 = v as u16;
    #[verifier::truncate]
    let v32 = v as u32;
    match bits {
        16 => Some(if swap { bswap16_word(v16) as u64 } else { v16 as u64 }),
        32 => Some(if swap { bswap32_word(v32) as u64 } else { v32 as u64 }),
        64 => Some(if swap { bswap64_word(v) } else { v }),
        _ => None,
    }
}

/// BPF_MOV with a non-zero offset: sign-extend the low `off` bits, to 64 bits
/// (BPF_ALU64) or to 32 with the upper half cleared (BPF_ALU).
pub open spec fn spec_movsx_word(is64: bool, off: i16, v: u64) -> Option<u64> {
    let s: Option<i64> = if off == 8 {
        Some((v as i8) as i64)
    } else if off == 16 {
        Some((v as i16) as i64)
    } else if off == 32 {
        Some((v as i32) as i64)
    } else {
        None
    };
    match s {
        Some(x) => Some(if is64 { x as u64 } else { (x as u32) as u64 }),
        None => None,
    }
}

pub fn eval_movsx_word(is64: bool, off: i16, v: u64) -> (res: Option<u64>)
    ensures res == spec_movsx_word(is64, off, v),
{
    #[verifier::truncate]
    let s8 = v as i8;
    #[verifier::truncate]
    let s16 = v as i16;
    #[verifier::truncate]
    let s32 = v as i32;
    let x: i64 = match off {
        8 => s8 as i64,
        16 => s16 as i64,
        32 => s32 as i64,
        _ => return None,
    };
    if is64 {
        #[verifier::truncate]
        let r = x as u64;
        Some(r)
    } else {
        #[verifier::truncate]
        let r = x as u32;
        Some(r as u64)
    }
}

pub spec const SPEC_TWO64: int = 0x1_0000_0000_0000_0000;

/// The signed value of a 64-bit word.
pub open spec fn spec_s64(x: u64) -> int {
    if x < 0x8000_0000_0000_0000u64 { x as int } else { x - SPEC_TWO64 }
}

pub proof fn lemma_s64(x: u64)
    ensures
        (x as i64) as int == spec_s64(x),
        (x as i64) as u64 == x,
{
    assert(x >= 0x8000_0000_0000_0000u64 ==> (x as i64) as int == x as int - 0x1_0000_0000_0000_0000int) by (bit_vector);
    assert((x as i64) as u64 == x) by (bit_vector);
}

pub proof fn lemma_s64_of(v: i64)
    ensures
        spec_s64(v as u64) == v,
        (v as u64) as i64 == v,
{
    assert((v as u64) as i64 == v) by (bit_vector);
    lemma_s64(v as u64);
}

/// BPF_ALU64 (Documentation/bpf/standardization/instruction-set.rst); None
/// for an operation that is not one.
pub open spec fn spec_alu64_word(op: u8, a: u64, b: u64) -> Option<u64> {
    if op == BPF_ADD {
        Some(spec_wrap_add64(a, b))
    } else if op == BPF_SUB {
        Some(spec_wrap_sub64(a, b))
    } else if op == BPF_MUL {
        Some(((a * b) % SPEC_TWO64) as u64)
    } else if op == BPF_DIV {
        Some(if b == 0 { 0 } else { a / b })
    } else if op == BPF_OR {
        Some(a | b)
    } else if op == BPF_AND {
        Some(a & b)
    } else if op == BPF_LSH {
        Some(a << (b & 63))
    } else if op == BPF_RSH {
        Some(a >> (b & 63))
    } else if op == BPF_NEG {
        Some(spec_wrap_sub64(0, a))
    } else if op == BPF_MOD {
        Some(if b == 0 { a } else { a % b })
    } else if op == BPF_XOR {
        Some(a ^ b)
    } else if op == BPF_MOV {
        Some(b)
    } else if op == BPF_ARSH {
        Some(((a as i64) >> (b & 63)) as u64)
    } else {
        None
    }
}

pub open spec fn spec_wrap_add64(a: u64, b: u64) -> u64 {
    if a + b >= SPEC_TWO64 { (a + b - SPEC_TWO64) as u64 } else { (a + b) as u64 }
}

pub open spec fn spec_wrap_sub64(a: u64, b: u64) -> u64 {
    if a >= b { (a - b) as u64 } else { (a - b + SPEC_TWO64) as u64 }
}

/// BPF_ALU: the same on the low 32 bits.
pub open spec fn spec_alu32_word(op: u8, a: u32, b: u32) -> Option<u32> {
    if op == BPF_ADD {
        Some(((a + b) % 0x1_0000_0000) as u32)
    } else if op == BPF_SUB {
        Some(((a - b) % 0x1_0000_0000) as u32)
    } else if op == BPF_MUL {
        Some(((a * b) % 0x1_0000_0000) as u32)
    } else if op == BPF_DIV {
        Some(if b == 0 { 0 } else { a / b })
    } else if op == BPF_OR {
        Some(a | b)
    } else if op == BPF_AND {
        Some(a & b)
    } else if op == BPF_LSH {
        Some(a << (b & 31))
    } else if op == BPF_RSH {
        Some(a >> (b & 31))
    } else if op == BPF_NEG {
        Some(((0 - a) % 0x1_0000_0000) as u32)
    } else if op == BPF_MOD {
        Some(if b == 0 { a } else { a % b })
    } else if op == BPF_XOR {
        Some(a ^ b)
    } else if op == BPF_MOV {
        Some(b)
    } else if op == BPF_ARSH {
        Some(((a as i32) >> (b & 31)) as u32)
    } else {
        None
    }
}

/// Fold an instruction over two known values, with the interpreter's own
/// arithmetic. Division by zero is left to the interpreter.
pub fn alu_scalar_op(is64: bool, op: u8, a: i64, b: i64) -> (res: Option<i64>)
    ensures
        (op == BPF_DIV || op == BPF_MOD) && (if is64 { b as u64 == 0u64 } else { (b as u32) == 0u32 })
            ==> res.is_none(),
        is64 ==> (res matches Some(v) ==> spec_alu64_word(op, a as u64, b as u64) == Some(v as u64)),
        !is64 ==> (res matches Some(v) ==> spec_alu32_word(op, a as u32, b as u32) matches Some(w) && v as u64 == w as u64),
{
    if is64 {
        #[verifier::truncate]
        let ua = a as u64;
        #[verifier::truncate]
        let ub = b as u64;
        if (op == BPF_DIV || op == BPF_MOD) && ub == 0 {
            return None;
        }
        match eval_alu64_word(op, ua, ub) {
            Ok(r) => {
                #[verifier::truncate]
                let out = r as i64;
                proof { lemma_s64(r); }
                Some(out)
            }
            Err(_) => None,
        }
    } else {
        #[verifier::truncate]
        let ua = a as u32;
        #[verifier::truncate]
        let ub = b as u32;
        if (op == BPF_DIV || op == BPF_MOD) && ub == 0 {
            return None;
        }
        match eval_alu32_word(op, ua, ub) {
            Ok(r) => Some(r as i64),
            Err(_) => None,
        }
    }
}

pub fn eval_alu64_word(op: u8, a: u64, b: u64) -> (res: Result<u64, i32>)
    ensures
        res == match spec_alu64_word(op, a, b) {
            Some(v) => Ok::<u64, i32>(v),
            None => Err::<u64, i32>(EINVAL),
        },
{
    proof { assert(b & 63 < 64) by (bit_vector); }
    let sh = b & 63;
    let r = match op {
        BPF_ADD => a.wrapping_add(b),
        BPF_SUB => a.wrapping_sub(b),
        BPF_MUL => a.wrapping_mul(b),
        BPF_DIV => if b == 0 { 0 } else { a / b },
        BPF_OR => a | b,
        BPF_AND => a & b,
        BPF_LSH => a << sh,
        BPF_RSH => a >> sh,
        BPF_NEG => 0u64.wrapping_sub(a),
        BPF_MOD => if b == 0 { a } else { a % b },
        BPF_XOR => a ^ b,
        BPF_MOV => b,
        BPF_ARSH => {
            #[verifier::truncate]
            let sa = a as i64;
            #[verifier::truncate]
            let out = (sa >> sh) as u64;
            out
        }
        _ => return Err(EINVAL),
    };
    Ok(r)
}

pub fn eval_alu32_word(op: u8, a: u32, b: u32) -> (res: Result<u32, i32>)
    ensures
        res == match spec_alu32_word(op, a, b) {
            Some(v) => Ok::<u32, i32>(v),
            None => Err::<u32, i32>(EINVAL),
        },
{
    proof { assert(b & 31 < 32) by (bit_vector); }
    let sh = b & 31;
    let r = match op {
        BPF_ADD => a.wrapping_add(b),
        BPF_SUB => a.wrapping_sub(b),
        BPF_MUL => a.wrapping_mul(b),
        BPF_DIV => if b == 0 { 0 } else { a / b },
        BPF_OR => a | b,
        BPF_AND => a & b,
        BPF_LSH => a << sh,
        BPF_RSH => a >> sh,
        BPF_NEG => 0u32.wrapping_sub(a),
        BPF_MOD => if b == 0 { a } else { a % b },
        BPF_XOR => a ^ b,
        BPF_MOV => b,
        BPF_ARSH => {
            #[verifier::truncate]
            let sa = a as i32;
            #[verifier::truncate]
            let out = (sa >> sh) as u32;
            out
        }
        _ => return Err(EINVAL),
    };
    Ok(r)
}

/// Whether a conditional jump is taken. For BPF_JMP32 the caller passes the
/// low halves, zero-extended.
pub open spec fn spec_jmp_taken(is32: bool, op: u8, a: u64, b: u64) -> Option<bool> {
    let sa = if is32 { (a as u32 as i32) as int } else { spec_s64(a) };
    let sb = if is32 { (b as u32 as i32) as int } else { spec_s64(b) };
    if op == BPF_JEQ {
        Some(a == b)
    } else if op == BPF_JNE {
        Some(a != b)
    } else if op == BPF_JGT {
        Some(a > b)
    } else if op == BPF_JGE {
        Some(a >= b)
    } else if op == BPF_JLT {
        Some(a < b)
    } else if op == BPF_JLE {
        Some(a <= b)
    } else if op == BPF_JSET {
        Some((a & b) != 0)
    } else if op == BPF_JSGT {
        Some(sa > sb)
    } else if op == BPF_JSGE {
        Some(sa >= sb)
    } else if op == BPF_JSLT {
        Some(sa < sb)
    } else if op == BPF_JSLE {
        Some(sa <= sb)
    } else {
        None
    }
}

pub fn eval_jmp_cond_word(is32: bool, op: u8, a: u64, b: u64) -> (res: Result<bool, i32>)
    ensures
        res == match spec_jmp_taken(is32, op, a, b) {
            Some(v) => Ok::<bool, i32>(v),
            None => Err::<bool, i32>(EINVAL),
        },
{
    proof {
        lemma_s64(a);
        lemma_s64(b);
    }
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
