// SPDX-License-Identifier: Apache-2.0
//! Verified seccomp-bpf cBPF validator, action precedence, and interpreter (`kernel/seccomp.c`).
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const AUDIT_ARCH_AARCH64: u32 = 0xc000_00b7;

pub const SECCOMP_SET_MODE_STRICT: u32 = 0;
pub const SECCOMP_SET_MODE_FILTER: u32 = 1;
pub const SECCOMP_GET_ACTION_AVAIL: u32 = 2;
pub const SECCOMP_GET_NOTIF_SIZES: u32 = 3;

pub const SECCOMP_FILTER_FLAG_TSYNC: u32 = 1 << 0;
pub const SECCOMP_FILTER_FLAG_LOG: u32 = 1 << 1;
pub const SECCOMP_FILTER_FLAG_SPEC_ALLOW: u32 = 1 << 2;
pub const SECCOMP_FILTER_FLAG_NEW_LISTENER: u32 = 1 << 3;
pub const SECCOMP_FILTER_FLAG_TSYNC_ESRCH: u32 = 1 << 4;
pub const SECCOMP_FILTER_FLAG_WAIT_KILLABLE_RECV: u32 = 1 << 5;
pub const SECCOMP_FILTER_FLAG_MASK: u32 = 0x3f;

pub const SECCOMP_RET_KILL_PROCESS: u32 = 0x8000_0000;
pub const SECCOMP_RET_KILL_THREAD: u32 = 0x0000_0000;
pub const SECCOMP_RET_TRAP: u32 = 0x0003_0000;
pub const SECCOMP_RET_ERRNO: u32 = 0x0005_0000;
pub const SECCOMP_RET_USER_NOTIF: u32 = 0x7fc0_0000;
pub const SECCOMP_RET_TRACE: u32 = 0x7ff0_0000;
pub const SECCOMP_RET_LOG: u32 = 0x7ffc_0000;
pub const SECCOMP_RET_ALLOW: u32 = 0x7fff_0000;
pub const SECCOMP_RET_ACTION_FULL: u32 = 0xffff_0000;
pub const SECCOMP_RET_DATA: u32 = 0x0000_ffff;

pub const SECCOMP_USER_NOTIF_FLAG_CONTINUE: u32 = 1 << 0;
pub const SECCOMP_USER_NOTIF_FD_SYNC_WAKE_UP: u32 = 1 << 0;
pub const SECCOMP_ADDFD_FLAG_SETFD: u32 = 1 << 0;
pub const SECCOMP_ADDFD_FLAG_SEND: u32 = 1 << 1;
pub const SECCOMP_O_CLOEXEC: u32 = 0x8_0000;

pub const SECCOMP_IOCTL_NOTIF_RECV: u32 = 0xC050_2100;
pub const SECCOMP_IOCTL_NOTIF_SEND: u32 = 0xC018_2101;
pub const SECCOMP_IOCTL_NOTIF_ID_VALID: u32 = 0x4008_2102;
pub const SECCOMP_IOCTL_NOTIF_ID_VALID_WRONG_DIR: u32 = 0xC008_2102;
pub const SECCOMP_IOCTL_NOTIF_ADDFD: u32 = 0x4018_2103;
pub const SECCOMP_IOCTL_NOTIF_SET_FLAGS: u32 = 0x4008_2104;

pub const MAX_SECCOMP_FILTER_INSNS: usize = 4096;
pub const MAX_SECCOMP_INSNS_PER_PATH: usize = 32768;
pub const SECCOMP_FILTER_PENALTY: usize = 4;
pub const SECCOMP_DATA_SIZE: u32 = 64;
pub const BPF_MEMWORDS: u32 = 16;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct SockFilter {
    pub code: u16,
    pub jt: u8,
    pub jf: u8,
    pub k: u32,
}

global size_of SockFilter == 8;

pub open spec fn spec_action_rank(act: u32) -> i32 {
    (act & 0xffff_0000u32) as i32
}

pub open spec fn spec_min_action(a: u32, b: u32) -> u32 {
    if spec_action_rank(b) < spec_action_rank(a) { b } else { a }
}

pub open spec fn spec_eval_chain_min(results: Seq<u32>) -> u32
    decreases results.len(),
{
    if results.len() == 0 {
        SECCOMP_RET_ALLOW
    } else {
        spec_min_action(spec_eval_chain_min(results.drop_last()), results.last())
    }
}

pub open spec fn spec_seq_min_rank(results: Seq<u32>) -> i32
    decreases results.len(),
{
    if results.len() == 0 {
        spec_action_rank(SECCOMP_RET_ALLOW)
    } else {
        let prev = spec_seq_min_rank(results.drop_last());
        let r = spec_action_rank(results.last());
        if r < prev { r } else { prev }
    }
}

pub open spec fn spec_read_abs_u32(data: Seq<u8>, sz: u16, off: int) -> u32 {
    if data.len() == 64 && sz == 0x00u16 && 0 <= off && off <= 60 {
        (data[off] as u32)
            | ((data[off + 1] as u32) << 8u32)
            | ((data[off + 2] as u32) << 16u32)
            | ((data[off + 3] as u32) << 24u32)
    } else if data.len() == 64 && sz == 0x08u16 && 0 <= off && off <= 62 {
        (data[off] as u32) | ((data[off + 1] as u32) << 8u32)
    } else if data.len() == 64 && sz == 0x10u16 && 0 <= off && off < 64 {
        data[off] as u32
    } else {
        0u32
    }
}

pub open spec fn spec_eval_alu(op: u16, a: u32, rhs: u32) -> u32 {
    if op == 0x00u16 {
        ((a as nat + rhs as nat) % 0x1_0000_0000nat) as u32
    } else if op == 0x10u16 {
        if a >= rhs {
            (a - rhs) as u32
        } else {
            (a as int + 0x1_0000_0000 - rhs as int) as u32
        }
    } else if op == 0x20u16 {
        ((a as nat * rhs as nat) % 0x1_0000_0000nat) as u32
    } else if op == 0x30u16 {
        if rhs == 0u32 { 0u32 } else { a / rhs }
    } else if op == 0x40u16 {
        a | rhs
    } else if op == 0x50u16 {
        a & rhs
    } else if op == 0x60u16 {
        a << (rhs & 31u32)
    } else if op == 0x70u16 {
        a >> (rhs & 31u32)
    } else if op == 0x80u16 {
        if a == 0u32 { 0u32 } else { (0x1_0000_0000 - a as int) as u32 }
    } else if op == 0x90u16 {
        if rhs == 0u32 { 0u32 } else { a % rhs }
    } else if op == 0xa0u16 {
        a ^ rhs
    } else {
        a
    }
}

#[verifier::opaque]
pub open spec fn spec_eval_filter_at(
    insns: Seq<SockFilter>,
    data: Seq<u8>,
    pc: nat,
    a: u32,
    x: u32,
    mem: Seq<u32>,
) -> u32
    decreases insns.len() - pc,
{
    if pc >= insns.len() || mem.len() != 16 || data.len() != 64 {
        SECCOMP_RET_KILL_PROCESS
    } else {
        let f = insns[pc as int];
        let cls = f.code & 0x07u16;
        let src_x = (f.code & 0x08u16) != 0u16;
        let rhs = if src_x { x } else { f.k };
        if cls == 0x00u16 {
            let sz = f.code & 0x18u16;
            let mode = f.code & 0xe0u16;
            if mode == 0x00u16 {
                spec_eval_filter_at(insns, data, pc + 1, f.k, x, mem)
            } else if mode == 0x20u16 {
                let na = spec_read_abs_u32(data, sz, f.k as int);
                spec_eval_filter_at(insns, data, pc + 1, na, x, mem)
            } else if mode == 0x40u16 {
                let off = ((x as nat + f.k as nat) % 0x1_0000_0000nat) as int;
                let na = spec_read_abs_u32(data, sz, off);
                spec_eval_filter_at(insns, data, pc + 1, na, x, mem)
            } else if mode == 0x60u16 {
                if f.k >= 16u32 {
                    SECCOMP_RET_KILL_PROCESS
                } else {
                    spec_eval_filter_at(insns, data, pc + 1, mem[f.k as int], x, mem)
                }
            } else if mode == 0x80u16 {
                spec_eval_filter_at(insns, data, pc + 1, 64u32, x, mem)
            } else {
                spec_eval_filter_at(insns, data, pc + 1, a, x, mem)
            }
        } else if cls == 0x01u16 {
            let mode = f.code & 0xe0u16;
            if mode == 0x00u16 {
                spec_eval_filter_at(insns, data, pc + 1, a, f.k, mem)
            } else if mode == 0x60u16 {
                if f.k >= 16u32 {
                    SECCOMP_RET_KILL_PROCESS
                } else {
                    spec_eval_filter_at(insns, data, pc + 1, a, mem[f.k as int], mem)
                }
            } else if mode == 0x80u16 {
                spec_eval_filter_at(insns, data, pc + 1, a, 64u32, mem)
            } else {
                spec_eval_filter_at(insns, data, pc + 1, a, x, mem)
            }
        } else if cls == 0x02u16 {
            if f.k >= 16u32 {
                SECCOMP_RET_KILL_PROCESS
            } else {
                spec_eval_filter_at(insns, data, pc + 1, a, x, mem.update(f.k as int, a))
            }
        } else if cls == 0x03u16 {
            if f.k >= 16u32 {
                SECCOMP_RET_KILL_PROCESS
            } else {
                spec_eval_filter_at(insns, data, pc + 1, a, x, mem.update(f.k as int, x))
            }
        } else if cls == 0x04u16 {
            let op = f.code & 0xf0u16;
            let na = spec_eval_alu(op, a, rhs);
            spec_eval_filter_at(insns, data, pc + 1, na, x, mem)
        } else if cls == 0x05u16 {
            let op = f.code & 0x70u16;
            if op == 0x00u16 {
                let tgt = pc + 1 + (f.k as nat);
                if tgt >= insns.len() {
                    SECCOMP_RET_KILL_PROCESS
                } else {
                    spec_eval_filter_at(insns, data, tgt, a, x, mem)
                }
            } else {
                let cond = if op == 0x10u16 {
                    a == rhs
                } else if op == 0x20u16 {
                    a > rhs
                } else if op == 0x30u16 {
                    a >= rhs
                } else if op == 0x40u16 {
                    (a & rhs) != 0u32
                } else {
                    false
                };
                let step: nat = if cond { f.jt as nat } else { f.jf as nat };
                let tgt = pc + 1 + step;
                if tgt >= insns.len() {
                    SECCOMP_RET_KILL_PROCESS
                } else {
                    spec_eval_filter_at(insns, data, tgt, a, x, mem)
                }
            }
        } else if cls == 0x06u16 {
            let rsrc = f.code & 0x18u16;
            if rsrc == 0x10u16 {
                a
            } else if rsrc == 0x08u16 {
                x
            } else {
                f.k
            }
        } else if cls == 0x07u16 {
            if (f.code & 0x80u16) != 0u16 {
                spec_eval_filter_at(insns, data, pc + 1, x, x, mem)
            } else {
                spec_eval_filter_at(insns, data, pc + 1, a, a, mem)
            }
        } else {
            SECCOMP_RET_KILL_PROCESS
        }
    }
}

pub open spec fn spec_eval_filter(insns: Seq<SockFilter>, data: Seq<u8>) -> u32 {
    spec_eval_filter_at(insns, data, 0nat, 0u32, 0u32, Seq::new(16, |_i: int| 0u32))
}

pub open spec fn spec_eval_filters_rev(filters: Seq<Vec<SockFilter>>, data: Seq<u8>) -> Seq<u32>
    decreases filters.len(),
{
    if filters.len() == 0 {
        Seq::empty()
    } else {
        seq![spec_eval_filter(filters.last()@, data)] + spec_eval_filters_rev(filters.drop_last(), data)
    }
}

pub open spec fn spec_seccomp_eval(filters: Seq<Vec<SockFilter>>, data: Seq<u8>) -> u32 {
    spec_eval_chain_min(spec_eval_filters_rev(filters, data))
}

pub proof fn lemma_eval_chain_min_rank(results: Seq<u32>)
    ensures
        spec_action_rank(spec_eval_chain_min(results)) == spec_seq_min_rank(results),
        forall|i: int| 0 <= i < results.len() ==>
            spec_action_rank(spec_eval_chain_min(results)) <= spec_action_rank(#[trigger] results[i]),
        spec_action_rank(spec_eval_chain_min(results)) <= spec_action_rank(SECCOMP_RET_ALLOW),
    decreases results.len(),
{
    if results.len() == 0 {
        assert(spec_action_rank(SECCOMP_RET_ALLOW) <= spec_action_rank(SECCOMP_RET_ALLOW));
    } else {
        let prefix = results.drop_last();
        let last = results.last();
        lemma_eval_chain_min_rank(prefix);
        assert forall|i: int| 0 <= i < results.len() implies
            spec_action_rank(spec_eval_chain_min(results)) <= spec_action_rank(#[trigger] results[i])
        by {
            if i < prefix.len() {
                assert(results[i] == prefix[i]);
            } else {
                assert(results[i] == last);
            }
        };
    }
}

pub proof fn lemma_eval_chain_min_prepend(head: u32, tail: Seq<u32>)
    ensures
        spec_action_rank(spec_eval_chain_min(seq![head] + tail)) <= spec_action_rank(spec_eval_chain_min(tail)),
        spec_action_rank(spec_eval_chain_min(seq![head] + tail)) <= spec_action_rank(head),
    decreases tail.len(),
{
    let comb = seq![head] + tail;
    lemma_eval_chain_min_rank(comb);
    lemma_eval_chain_min_rank(tail);
    if tail.len() == 0 {
        assert(comb =~= seq![head]);
        assert(comb.drop_last() =~= Seq::empty());
        assert(comb.last() == head);
    } else {
        let tail_prefix = tail.drop_last();
        let tail_last = tail.last();
        let comb_prefix = seq![head] + tail_prefix;
        assert(comb.drop_last() =~= comb_prefix);
        assert(comb.last() == tail_last);
        lemma_eval_chain_min_prepend(head, tail_prefix);
    }
}

pub proof fn lemma_eval_chain_min_contains(results: Seq<u32>)
    ensures
        spec_eval_chain_min(results) != SECCOMP_RET_ALLOW ==>
            exists|k: int| 0 <= k < results.len() && results[k] == spec_eval_chain_min(results),
    decreases results.len(),
{
    if results.len() > 0 {
        let prefix = results.drop_last();
        lemma_eval_chain_min_contains(prefix);
        let prev = spec_eval_chain_min(prefix);
        let last = results.last();
        let best = spec_min_action(prev, last);
        if best != SECCOMP_RET_ALLOW {
            if spec_action_rank(last) < spec_action_rank(prev) {
                let k = (results.len() - 1) as int;
                assert(0 <= k < results.len() && results[k] == best);
            } else {
                let k = choose|k: int| 0 <= k < prefix.len() && prefix[k] == prev;
                assert(0 <= k < results.len() && results[k] == best);
            }
        }
    }
}

pub proof fn lemma_seccomp_push_monotonic(filters: Seq<Vec<SockFilter>>, extra: Vec<SockFilter>, data: Seq<u8>)
    ensures
        spec_action_rank(spec_seccomp_eval(filters.push(extra), data))
            <= spec_action_rank(spec_seccomp_eval(filters, data)),
        spec_action_rank(spec_seccomp_eval(filters.push(extra), data))
            <= spec_action_rank(spec_eval_filter(extra@, data)),
{
    let fp = filters.push(extra);
    assert(fp.drop_last() =~= filters);
    assert(fp.last() == extra);
    let head = spec_eval_filter(extra@, data);
    let tail = spec_eval_filters_rev(filters, data);
    lemma_eval_chain_min_prepend(head, tail);
}

pub proof fn lemma_seccomp_action_order()
    ensures
        spec_action_rank(SECCOMP_RET_KILL_PROCESS) < spec_action_rank(SECCOMP_RET_KILL_THREAD),
        spec_action_rank(SECCOMP_RET_KILL_THREAD) < spec_action_rank(SECCOMP_RET_TRAP),
        spec_action_rank(SECCOMP_RET_TRAP) < spec_action_rank(SECCOMP_RET_ERRNO),
        spec_action_rank(SECCOMP_RET_ERRNO) < spec_action_rank(SECCOMP_RET_USER_NOTIF),
        spec_action_rank(SECCOMP_RET_USER_NOTIF) < spec_action_rank(SECCOMP_RET_TRACE),
        spec_action_rank(SECCOMP_RET_TRACE) < spec_action_rank(SECCOMP_RET_LOG),
        spec_action_rank(SECCOMP_RET_LOG) < spec_action_rank(SECCOMP_RET_ALLOW),
{
    assert(
        (((0x8000_0000u32 & 0xffff_0000u32) as i32) < ((0x0000_0000u32 & 0xffff_0000u32) as i32))
        && (((0x0000_0000u32 & 0xffff_0000u32) as i32) < ((0x0003_0000u32 & 0xffff_0000u32) as i32))
        && (((0x0003_0000u32 & 0xffff_0000u32) as i32) < ((0x0005_0000u32 & 0xffff_0000u32) as i32))
        && (((0x0005_0000u32 & 0xffff_0000u32) as i32) < ((0x7fc0_0000u32 & 0xffff_0000u32) as i32))
        && (((0x7fc0_0000u32 & 0xffff_0000u32) as i32) < ((0x7ff0_0000u32 & 0xffff_0000u32) as i32))
        && (((0x7ff0_0000u32 & 0xffff_0000u32) as i32) < ((0x7ffc_0000u32 & 0xffff_0000u32) as i32))
        && (((0x7ffc_0000u32 & 0xffff_0000u32) as i32) < ((0x7fff_0000u32 & 0xffff_0000u32) as i32))
    ) by (bit_vector);
}

pub open spec fn spec_valid_insn(n: nat, i: nat, f: SockFilter) -> bool {
    let cls = f.code & 0x07u16;
    if cls == 0x00u16 || cls == 0x01u16 {
        let mode = f.code & 0xe0u16;
        if mode == 0x20u16 {
            f.k < SECCOMP_DATA_SIZE && (f.k & 3u32) == 0u32 && (f.code & 0x18u16) != 0x18u16
        } else if mode == 0x60u16 {
            f.k < BPF_MEMWORDS
        } else {
            true
        }
    } else if cls == 0x02u16 || cls == 0x03u16 {
        f.k < BPF_MEMWORDS
    } else if cls == 0x04u16 {
        let op = f.code & 0xf0u16;
        !((op == 0x30u16 || op == 0x90u16) && (f.code & 0x08u16) == 0u16 && f.k == 0u32)
    } else if cls == 0x05u16 {
        let op = f.code & 0x70u16;
        if op == 0x00u16 {
            i + 1 + (f.k as nat) < n
        } else if op == 0x10u16 || op == 0x20u16 || op == 0x30u16 || op == 0x40u16 {
            i + 1 + (f.jt as nat) < n && i + 1 + (f.jf as nat) < n
        } else {
            false
        }
    } else if cls == 0x06u16 {
        true
    } else if cls == 0x07u16 {
        (f.code & 0xf8u16) == 0x00u16 || (f.code & 0xf8u16) == 0x80u16
    } else {
        false
    }
}

pub open spec fn spec_valid_filter(insns: Seq<SockFilter>) -> bool {
    1 <= insns.len() && insns.len() <= MAX_SECCOMP_FILTER_INSNS
        && (forall|i: int| 0 <= i < insns.len() ==> #[trigger] spec_valid_insn(insns.len(), i as nat, insns[i]))
        && (insns[insns.len() - 1].code & 0x07u16) == 0x06u16
}

pub proof fn lemma_valid_abs_bounds(k: u32)
    requires
        k < SECCOMP_DATA_SIZE,
        (k & 3u32) == 0u32,
    ensures
        k <= 60u32,
        k + 4 <= 64u32,
{
    assert((k < 64u32 && (k & 3u32) == 0u32) ==> k <= 60u32) by (bit_vector);
}

pub fn validate_filter_len(len: u16) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (1 <= len as usize && len as usize <= MAX_SECCOMP_FILTER_INSNS),
        res.is_ok() ==> (res.unwrap() == len as usize && res.unwrap() * 8 <= 32768),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if len == 0 || (len as usize) > MAX_SECCOMP_FILTER_INSNS {
        Err(EINVAL)
    } else {
        Ok(len as usize)
    }
}

pub fn is_known_action(act: u32) -> (ok: bool)
    ensures
        ok <==> (
            act == SECCOMP_RET_KILL_PROCESS
            || act == SECCOMP_RET_KILL_THREAD
            || act == SECCOMP_RET_TRAP
            || act == SECCOMP_RET_ERRNO
            || act == SECCOMP_RET_USER_NOTIF
            || act == SECCOMP_RET_TRACE
            || act == SECCOMP_RET_LOG
            || act == SECCOMP_RET_ALLOW
        ),
{
    matches!(
        act,
        SECCOMP_RET_KILL_PROCESS
            | SECCOMP_RET_KILL_THREAD
            | SECCOMP_RET_TRAP
            | SECCOMP_RET_ERRNO
            | SECCOMP_RET_USER_NOTIF
            | SECCOMP_RET_TRACE
            | SECCOMP_RET_LOG
            | SECCOMP_RET_ALLOW
    )
}

pub fn min_seccomp_action(cur_best: u32, next: u32) -> (res: u32)
    ensures
        res == spec_min_action(cur_best, next),
        spec_action_rank(res) <= spec_action_rank(cur_best),
        spec_action_rank(res) <= spec_action_rank(next),
        res == cur_best || res == next,
{
    #[verifier::truncate]
    let next_rank = (next & 0xffff_0000u32) as i32;
    #[verifier::truncate]
    let cur_rank = (cur_best & 0xffff_0000u32) as i32;
    if next_rank < cur_rank {
        next
    } else {
        cur_best
    }
}

pub fn eval_action_chain(results: &[u32]) -> (best: u32)
    ensures
        best == spec_eval_chain_min(results@),
        spec_action_rank(best) <= spec_action_rank(SECCOMP_RET_ALLOW),
        forall|i: int| 0 <= i < results@.len() ==> spec_action_rank(best) <= spec_action_rank(#[trigger] results@[i]),
        results@.len() == 0 ==> best == SECCOMP_RET_ALLOW,
        (exists|i: int| 0 <= i < results@.len() && (results@[i] & 0xffff_0000u32) == SECCOMP_RET_KILL_PROCESS)
            ==> (best & 0xffff_0000u32) == SECCOMP_RET_KILL_PROCESS,
{
    let mut best: u32 = SECCOMP_RET_ALLOW;
    let mut i: usize = 0;
    while i < results.len()
        invariant
            0 <= i <= results@.len(),
            best == spec_eval_chain_min(results@.subrange(0, i as int)),
            spec_action_rank(best) <= spec_action_rank(SECCOMP_RET_ALLOW),
            forall|j: int| 0 <= j < i ==> spec_action_rank(best) <= spec_action_rank(#[trigger] results@[j]),
            (exists|j: int| 0 <= j < i && (results@[j] & 0xffff_0000u32) == SECCOMP_RET_KILL_PROCESS)
                ==> (best & 0xffff_0000u32) == SECCOMP_RET_KILL_PROCESS,
        decreases results@.len() - i,
    {
        let r = results[i];
        let prev_best = best;
        best = min_seccomp_action(prev_best, r);
        proof {
            let sub_next = results@.subrange(0, (i + 1) as int);
            assert(sub_next.drop_last() =~= results@.subrange(0, i as int));
            assert(sub_next.last() == r);
            assert((((r & 0xffff_0000u32) as i32) == i32::MIN) <==> ((r & 0xffff_0000u32) == 0x8000_0000u32))
                by (bit_vector);
            assert((((prev_best & 0xffff_0000u32) as i32) == i32::MIN) <==> ((prev_best & 0xffff_0000u32) == 0x8000_0000u32))
                by (bit_vector);
            assert(((r & 0xffff_0000u32) as i32) >= i32::MIN) by (bit_vector);
            assert(((prev_best & 0xffff_0000u32) as i32) >= i32::MIN) by (bit_vector);
        }
        i += 1;
    }
    proof {
        assert(results@.subrange(0, results@.len() as int) =~= results@);
    }
    best
}

pub fn validate_filter(insns: &[SockFilter]) -> (ok: bool)
    ensures
        ok == spec_valid_filter(insns@),
{
    let n = insns.len();
    if n == 0 || n > MAX_SECCOMP_FILTER_INSNS {
        return false;
    }
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == insns@.len(),
            1 <= n <= MAX_SECCOMP_FILTER_INSNS,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_valid_insn(n as nat, j as nat, insns@[j]),
        decreases n - i,
    {
        let f = insns[i];
        let cls = f.code & 0x07;
        let valid = match cls {
            0x00 | 0x01 => {
                // LD / LDX
                let mode = f.code & 0xe0;
                if mode == 0x20 {
                    // BPF_ABS within seccomp_data (64 bytes), 4-byte aligned
                    f.k < SECCOMP_DATA_SIZE && (f.k & 3) == 0 && (f.code & 0x18) != 0x18
                } else if mode == 0x60 {
                    // BPF_MEM
                    f.k < BPF_MEMWORDS
                } else {
                    true
                }
            }
            0x02 | 0x03 => {
                // ST / STX
                f.k < BPF_MEMWORDS
            }
            0x04 => {
                // ALU
                let op = f.code & 0xf0;
                !((op == 0x30 || op == 0x90) && (f.code & 0x08 == 0) && f.k == 0)
            }
            0x05 => {
                // JMP
                let op = f.code & 0x70;
                if op == 0x00 {
                    (f.k as usize) < n && i + 1 + (f.k as usize) < n
                } else if op == 0x10 || op == 0x20 || op == 0x30 || op == 0x40 {
                    i + 1 + (f.jt as usize) < n && i + 1 + (f.jf as usize) < n
                } else {
                    false
                }
            }
            0x06 => true, // RET
            0x07 => {
                // MISC: TAX (0x00) or TXA (0x80)
                (f.code & 0xf8) == 0x00 || (f.code & 0xf8) == 0x80
            }
            _ => false,
        };
        if !valid {
            proof {
                assert(!spec_valid_insn(n as nat, i as nat, insns@[i as int]));
                let idx: int = i as int;
                assert(0 <= idx && idx < insns@.len());
                if spec_valid_filter(insns@) {
                    assert(spec_valid_insn(insns@.len(), idx as nat, insns@[idx]));
                }
            }
            return false;
        }
        i += 1;
    }
    (insns[n - 1].code & 0x07) == 0x06
}

fn read_abs_u32(data: &[u8; 64], sz: u16, off: usize) -> (v: u32)
    ensures
        v == spec_read_abs_u32(data@, sz, off as int),
{
    if sz == 0x00 && off <= 60 {
        (data[off] as u32)
            | ((data[off + 1] as u32) << 8)
            | ((data[off + 2] as u32) << 16)
            | ((data[off + 3] as u32) << 24)
    } else if sz == 0x08 && off <= 62 {
        (data[off] as u32) | ((data[off + 1] as u32) << 8)
    } else if sz == 0x10 && off < 64 {
        data[off] as u32
    } else {
        0
    }
}

pub fn eval_alu(op: u16, a: u32, rhs: u32) -> (res: u32)
    ensures
        res == spec_eval_alu(op, a, rhs),
{
    if op == 0x00 {
        let sum = (a as u64) + (rhs as u64);
        (sum % 0x1_0000_0000u64) as u32
    } else if op == 0x10 {
        if a >= rhs {
            a - rhs
        } else {
            ((a as u64) + 0x1_0000_0000u64 - (rhs as u64)) as u32
        }
    } else if op == 0x20 {
        proof {
            assert((a as nat) * (rhs as nat) < 0x1_0000_0000u64 * 0x1_0000_0000u64) by (nonlinear_arith)
                requires 0 <= a <= 0xffff_ffffu32, 0 <= rhs <= 0xffff_ffffu32;
        }
        let prod = (a as u64) * (rhs as u64);
        (prod % 0x1_0000_0000u64) as u32
    } else if op == 0x30 {
        if rhs == 0 { 0 } else { a / rhs }
    } else if op == 0x40 {
        a | rhs
    } else if op == 0x50 {
        a & rhs
    } else if op == 0x60 {
        let s = rhs & 31;
        proof {
            assert((rhs & 31u32) < 32u32) by (bit_vector);
        }
        a << s
    } else if op == 0x70 {
        let s = rhs & 31;
        proof {
            assert((rhs & 31u32) < 32u32) by (bit_vector);
        }
        a >> s
    } else if op == 0x80 {
        if a == 0 { 0 } else { (0x1_0000_0000u64 - (a as u64)) as u32 }
    } else if op == 0x90 {
        if rhs == 0 { 0 } else { a % rhs }
    } else if op == 0xa0 {
        a ^ rhs
    } else {
        a
    }
}

pub fn eval_filter(insns: &[SockFilter], data: &[u8; 64]) -> (ret: u32)
    ensures
        ret == spec_eval_filter(insns@, data@),
{
    let mut a: u32 = 0;
    let mut x: u32 = 0;
    let mut mem = [0u32; 16];
    let mut pc: usize = 0;
    let n = insns.len();
    proof {
        reveal(spec_eval_filter_at);
        assert(mem@ =~= Seq::new(16, |_i: int| 0u32));
    }
    while pc < n
        invariant
            n == insns@.len(),
            mem@.len() == 16,
            data@.len() == 64,
            spec_eval_filter(insns@, data@) == spec_eval_filter_at(insns@, data@, pc as nat, a, x, mem@),
        decreases n - pc,
    {
        proof {
            reveal(spec_eval_filter_at);
        }
        let f = insns[pc];
        let cls = f.code & 0x07;
        let src_x = (f.code & 0x08) != 0;
        let rhs = if src_x { x } else { f.k };
        match cls {
            0x00 => {
                // BPF_LD
                let sz = f.code & 0x18;
                let mode = f.code & 0xe0;
                if mode == 0x00 {
                    a = f.k;
                } else if mode == 0x20 {
                    a = read_abs_u32(data, sz, f.k as usize);
                } else if mode == 0x40 {
                    let sum = (x as u64) + (f.k as u64);
                    let off = (sum % 0x1_0000_0000u64) as usize;
                    a = read_abs_u32(data, sz, off);
                } else if mode == 0x60 {
                    if (f.k as usize) >= 16 {
                        return SECCOMP_RET_KILL_PROCESS;
                    }
                    a = mem[f.k as usize];
                } else if mode == 0x80 {
                    a = 64;
                }
            }
            0x01 => {
                // BPF_LDX
                let mode = f.code & 0xe0;
                if mode == 0x00 {
                    x = f.k;
                } else if mode == 0x60 {
                    if (f.k as usize) >= 16 {
                        return SECCOMP_RET_KILL_PROCESS;
                    }
                    x = mem[f.k as usize];
                } else if mode == 0x80 {
                    x = 64;
                }
            }
            0x02 => {
                if (f.k as usize) >= 16 {
                    return SECCOMP_RET_KILL_PROCESS;
                }
                mem[f.k as usize] = a;
            }
            0x03 => {
                if (f.k as usize) >= 16 {
                    return SECCOMP_RET_KILL_PROCESS;
                }
                mem[f.k as usize] = x;
            }
            0x04 => {
                let op = f.code & 0xf0;
                a = eval_alu(op, a, rhs);
            }
            0x05 => {
                let op = f.code & 0x70;
                if op == 0x00 {
                    let Some(b) = pc.checked_add(1) else { return SECCOMP_RET_KILL_PROCESS; };
                    let Some(tgt) = b.checked_add(f.k as usize) else { return SECCOMP_RET_KILL_PROCESS; };
                    if tgt >= n {
                        return SECCOMP_RET_KILL_PROCESS;
                    }
                    pc = tgt;
                    continue;
                }
                let cond = if op == 0x10 {
                    a == rhs
                } else if op == 0x20 {
                    a > rhs
                } else if op == 0x30 {
                    a >= rhs
                } else if op == 0x40 {
                    (a & rhs) != 0
                } else {
                    false
                };
                let step = if cond { f.jt as usize } else { f.jf as usize };
                let Some(b) = pc.checked_add(1) else { return SECCOMP_RET_KILL_PROCESS; };
                let Some(tgt) = b.checked_add(step) else { return SECCOMP_RET_KILL_PROCESS; };
                if tgt >= n {
                    return SECCOMP_RET_KILL_PROCESS;
                }
                pc = tgt;
                continue;
            }
            0x06 => {
                let rsrc = f.code & 0x18;
                return if rsrc == 0x10 {
                    a
                } else if rsrc == 0x08 {
                    x
                } else {
                    f.k
                };
            }
            0x07 => {
                if (f.code & 0x80) != 0 {
                    a = x;
                } else {
                    x = a;
                }
            }
            _ => return SECCOMP_RET_KILL_PROCESS,
        }
        pc += 1;
    }
    proof {
        reveal(spec_eval_filter_at);
    }
    SECCOMP_RET_KILL_PROCESS
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SeccompNotifSizes {
    pub seccomp_notif: u16,
    pub seccomp_notif_resp: u16,
    pub seccomp_data: u16,
}

global size_of SeccompNotifSizes == 6;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SeccompData {
    pub nr: i32,
    pub arch: u32,
    pub instruction_pointer: u64,
    pub args: [u64; 6],
}

global size_of SeccompData == 64;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SeccompNotif {
    pub id: u64,
    pub pid: u32,
    pub flags: u32,
    pub data: SeccompData,
}

global size_of SeccompNotif == 80;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SeccompNotifResp {
    pub id: u64,
    pub val: i64,
    pub error: i32,
    pub flags: u32,
}

global size_of SeccompNotifResp == 24;

#[repr(C)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SeccompNotifAddfd {
    pub id: u64,
    pub flags: u32,
    pub srcfd: u32,
    pub newfd: u32,
    pub newfd_flags: u32,
}

global size_of SeccompNotifAddfd == 24;

pub fn get_notif_sizes() -> (s: SeccompNotifSizes)
    ensures
        s.seccomp_notif == 80u16,
        s.seccomp_notif_resp == 24u16,
        s.seccomp_data == 64u16,
{
    SeccompNotifSizes {
        seccomp_notif: 80,
        seccomp_notif_resp: 24,
        seccomp_data: 64,
    }
}

/// Linux seccomp_set_mode_filter() flag rules: unknown flags, TSYNC with
/// NEW_LISTENER unless TSYNC_ESRCH, and WAIT_KILLABLE_RECV without
/// NEW_LISTENER are EINVAL. TSYNC_ESRCH on its own is accepted.
pub fn validate_filter_flags(flags: u32) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res.is_ok() ==> (flags & !SECCOMP_FILTER_FLAG_MASK) == 0u32,
        res.is_ok() ==> ((flags & SECCOMP_FILTER_FLAG_WAIT_KILLABLE_RECV) != 0u32
            ==> (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0u32),
{
    if (flags & !SECCOMP_FILTER_FLAG_MASK) != 0 {
        return Err(EINVAL);
    }
    if (flags & SECCOMP_FILTER_FLAG_WAIT_KILLABLE_RECV) != 0 && (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) == 0 {
        return Err(EINVAL);
    }
    if (flags & SECCOMP_FILTER_FLAG_NEW_LISTENER) != 0
        && (flags & SECCOMP_FILTER_FLAG_TSYNC) != 0
        && (flags & SECCOMP_FILTER_FLAG_TSYNC_ESRCH) == 0
    {
        return Err(EINVAL);
    }
    Ok(())
}

pub fn validate_notif_resp(resp: &SeccompNotifResp) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res.is_ok() <==> (
            (resp.flags & !SECCOMP_USER_NOTIF_FLAG_CONTINUE) == 0u32
            && ((resp.flags & SECCOMP_USER_NOTIF_FLAG_CONTINUE) == 0u32
                || (resp.error == 0i32 && resp.val == 0i64))
        ),
{
    if (resp.flags & !SECCOMP_USER_NOTIF_FLAG_CONTINUE) != 0 {
        return Err(EINVAL);
    }
    if (resp.flags & SECCOMP_USER_NOTIF_FLAG_CONTINUE) != 0 && (resp.error != 0 || resp.val != 0) {
        return Err(EINVAL);
    }
    Ok(())
}

pub fn validate_notif_addfd(addfd: &SeccompNotifAddfd) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (addfd.flags & !(SECCOMP_ADDFD_FLAG_SETFD | SECCOMP_ADDFD_FLAG_SEND)) != 0 {
        return Err(EINVAL);
    }
    if (addfd.flags & SECCOMP_ADDFD_FLAG_SETFD) == 0 && addfd.newfd != 0 {
        return Err(EINVAL);
    }
    if (addfd.newfd_flags & !SECCOMP_O_CLOEXEC) != 0 {
        return Err(EINVAL);
    }
    Ok(())
}

fn write_u32_le_80(b: &mut [u8; 80], off: usize, v: u32)
    requires
        off + 4 <= 80,
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
}

fn write_u64_le_80(b: &mut [u8; 80], off: usize, v: u64)
    requires
        off + 8 <= 80,
{
    write_u32_le_80(b, off, (v & 0xffff_ffff) as u32);
    write_u32_le_80(b, off + 4, ((v >> 32) & 0xffff_ffff) as u32);
}

fn read_u32_le(b: &[u8; 24], off: usize) -> (v: u32)
    requires
        off + 4 <= 24,
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn read_u64_le(b: &[u8; 24], off: usize) -> (v: u64)
    requires
        off + 8 <= 24,
{
    (read_u32_le(b, off) as u64) | ((read_u32_le(b, off + 4) as u64) << 32)
}

pub fn encode_notif_sizes_bytes(s: &SeccompNotifSizes) -> (out: [u8; 6]) {
    [
        (s.seccomp_notif & 0xff) as u8,
        ((s.seccomp_notif >> 8) & 0xff) as u8,
        (s.seccomp_notif_resp & 0xff) as u8,
        ((s.seccomp_notif_resp >> 8) & 0xff) as u8,
        (s.seccomp_data & 0xff) as u8,
        ((s.seccomp_data >> 8) & 0xff) as u8,
    ]
}

pub fn encode_notif_bytes(n: &SeccompNotif) -> (out: [u8; 80]) {
    let mut buf = [0u8; 80];
    write_u64_le_80(&mut buf, 0, n.id);
    write_u32_le_80(&mut buf, 8, n.pid);
    write_u32_le_80(&mut buf, 12, n.flags);
    write_u32_le_80(&mut buf, 16, n.data.nr as u32);
    write_u32_le_80(&mut buf, 20, n.data.arch);
    write_u64_le_80(&mut buf, 24, n.data.instruction_pointer);
    let mut i: usize = 0;
    while i < 6
        invariant
            0 <= i <= 6,
        decreases 6 - i,
    {
        write_u64_le_80(&mut buf, 32 + i * 8, n.data.args[i]);
        i += 1;
    }
    buf
}

pub fn decode_notif_resp_bytes(b: &[u8; 24]) -> (r: SeccompNotifResp) {
    #[verifier::truncate]
    let val = read_u64_le(b, 8) as i64;
    #[verifier::truncate]
    let error = read_u32_le(b, 16) as i32;
    SeccompNotifResp {
        id: read_u64_le(b, 0),
        val,
        error,
        flags: read_u32_le(b, 20),
    }
}

pub fn decode_notif_addfd_bytes(b: &[u8; 24]) -> (r: SeccompNotifAddfd) {
    SeccompNotifAddfd {
        id: read_u64_le(b, 0),
        flags: read_u32_le(b, 8),
        srcfd: read_u32_le(b, 12),
        newfd: read_u32_le(b, 16),
        newfd_flags: read_u32_le(b, 20),
    }
}

pub fn decode_sock_fprog(b: &[u8]) -> (out: (u16, u64))
    requires
        b@.len() >= 16,
{
    #[verifier::truncate]
    let len = ((b[0] as u16) | ((b[1] as u16) << 8)) as u16;
    let ptr = decode_u64_le(b, 8);
    (len, ptr)
}

pub fn decode_sock_filters(raw: &[u8], ninsns: usize) -> (insns: Vec<SockFilter>)
    requires
        ninsns <= MAX_SECCOMP_FILTER_INSNS,
        raw@.len() >= ninsns * 8,
    ensures
        insns@.len() == ninsns,
{
    let mut insns: Vec<SockFilter> = Vec::with_capacity(ninsns);
    let mut i: usize = 0;
    while i < ninsns
        invariant
            0 <= i <= ninsns <= MAX_SECCOMP_FILTER_INSNS,
            raw@.len() >= ninsns * 8,
            insns@.len() == i,
        decreases ninsns - i,
    {
        let off = i * 8;
        let code = (raw[off] as u16) | ((raw[off + 1] as u16) << 8);
        let jt = raw[off + 2];
        let jf = raw[off + 3];
        let k = decode_u32_le(raw, off + 4);
        insns.push(SockFilter { code, jt, jf, k });
        i += 1;
    }
    insns
}

pub fn decode_u32_le(b: &[u8], off: usize) -> (v: u32)
    requires
        off <= usize::MAX - 4,
        off + 4 <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub fn decode_u64_le(b: &[u8], off: usize) -> (v: u64)
    requires
        off <= usize::MAX - 8,
        off + 8 <= b@.len(),
{
    (decode_u32_le(b, off) as u64) | ((decode_u32_le(b, off + 4) as u64) << 32)
}

fn write_u32_le_64(buf: &mut [u8; 64], off: usize, v: u32)
    requires
        off + 4 <= 64,
{
    buf[off] = (v & 0xff) as u8;
    buf[off + 1] = ((v >> 8) & 0xff) as u8;
    buf[off + 2] = ((v >> 16) & 0xff) as u8;
    buf[off + 3] = ((v >> 24) & 0xff) as u8;
}

fn write_u64_le_64(buf: &mut [u8; 64], off: usize, v: u64)
    requires
        off + 8 <= 64,
{
    write_u32_le_64(buf, off, (v & 0xffff_ffff) as u32);
    write_u32_le_64(buf, off + 4, ((v >> 32) & 0xffff_ffff) as u32);
}

pub fn encode_seccomp_data(nr: i32, arch: u32, pc: u64, args: [u64; 6]) -> (data: [u8; 64]) {
    let mut data = [0u8; 64];
    #[verifier::truncate]
    let nr_u32 = nr as u32;
    write_u32_le_64(&mut data, 0, nr_u32);
    write_u32_le_64(&mut data, 4, arch);
    write_u64_le_64(&mut data, 8, pc);
    let mut i: usize = 0;
    while i < 6
        invariant
            0 <= i <= 6,
        decreases 6 - i,
    {
        write_u64_le_64(&mut data, 16 + i * 8, args[i]);
        i += 1;
    }
    data
}

pub fn validate_notif_set_flags(flags: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (flags & !(SECCOMP_USER_NOTIF_FD_SYNC_WAKE_UP as u64)) == 0u64,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & !(SECCOMP_USER_NOTIF_FD_SYNC_WAKE_UP as u64)) != 0 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

/// SECCOMP_RET_ERRNO: the 16 data bits, capped at MAX_ERRNO (4095) as Linux
/// __seccomp_filter() does (not masked, so ERRNO|4096 is 4095, not 0).
pub fn seccomp_errno_from_ret(best: u32) -> (err: i32)
    ensures
        0i32 <= err <= 4095i32,
        (best & 0xffffu32) <= 4095u32 ==> err as u32 == (best & 0xffffu32),
        (best & 0xffffu32) > 4095u32 ==> err == 4095i32,
{
    let data = best & 0xffffu32;
    if data > 4095u32 { 4095i32 } else { data as i32 }
}

pub fn seccomp_trace_msg_from_ret(best: u32) -> u64 {
    (best & SECCOMP_RET_DATA) as u64
}

pub fn check_filter_chain_budget(existing_total: usize, new_insns: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() ==> res.unwrap() <= MAX_SECCOMP_INSNS_PER_PATH,
        res.is_err() ==> res.unwrap_err() == ENOMEM,
{
    let add = new_insns.saturating_add(SECCOMP_FILTER_PENALTY);
    let total = existing_total.saturating_add(add);
    if total > MAX_SECCOMP_INSNS_PER_PATH {
        Err(ENOMEM)
    } else {
        Ok(total)
    }
}

/// Live seccomp state machine proving monotonic restriction across stacked filters.
pub struct Seccomp {
    pub mode: u32,
    pub filters: Vec<Vec<SockFilter>>,
}

impl Seccomp {
    pub fn new() -> (s: Self)
        ensures
            s.mode == 0u32,
            s.filters@.len() == 0,
    {
        Seccomp { mode: 0, filters: Vec::new() }
    }

    pub fn set_strict(&mut self) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> old(self).mode == 0u32,
            res.is_ok() ==> (final(self).mode == 1u32 && final(self).filters@ == old(self).filters@),
            res.is_err() ==> (res.unwrap_err() == EINVAL && final(self).mode == old(self).mode && final(self).filters@ == old(self).filters@),
    {
        if self.mode != 0 {
            return Err(EINVAL);
        }
        self.mode = 1;
        Ok(())
    }

    pub fn apply_filter(
        &mut self,
        flags: u32,
        insns: Vec<SockFilter>,
        no_new_privs: bool,
        has_cap_sys_admin: bool,
    ) -> (res: Result<(), i32>)
        ensures
            res.is_ok() ==> (
                final(self).mode == 2u32
                && final(self).filters@ == old(self).filters@.push(insns)
                && old(self).mode != 1u32
                && (no_new_privs || has_cap_sys_admin)
                && spec_valid_filter(insns@)
                && (flags & !SECCOMP_FILTER_FLAG_MASK) == 0u32
                && (forall|data: Seq<u8>|
                    spec_action_rank(#[trigger] spec_seccomp_eval(final(self).filters@, data))
                        <= spec_action_rank(spec_seccomp_eval(old(self).filters@, data))
                    && spec_action_rank(spec_seccomp_eval(final(self).filters@, data))
                        <= spec_action_rank(spec_eval_filter(insns@, data)))
            ),
            res.is_err() ==> (
                final(self).mode == old(self).mode
                && final(self).filters@ == old(self).filters@
            ),
    {
        validate_filter_flags(flags)?;
        if !validate_filter(insns.as_slice()) {
            return Err(EINVAL);
        }
        if !no_new_privs && !has_cap_sys_admin {
            return Err(EACCES);
        }
        if self.mode == 1 {
            return Err(EINVAL);
        }
        proof {
            assert forall|data: Seq<u8>|
                spec_action_rank(#[trigger] spec_seccomp_eval(self.filters@.push(insns), data))
                    <= spec_action_rank(spec_seccomp_eval(self.filters@, data))
                && spec_action_rank(spec_seccomp_eval(self.filters@.push(insns), data))
                    <= spec_action_rank(spec_eval_filter(insns@, data))
            by {
                lemma_seccomp_push_monotonic(self.filters@, insns, data);
            };
        }
        self.filters.push(insns);
        self.mode = 2;
        Ok(())
    }

    pub fn eval_strict_syscall(nr: usize) -> (allowed: bool)
        ensures
            allowed <==> (nr == 63usize || nr == 64usize || nr == 93usize || nr == 139usize),
    {
        nr == 63 || nr == 64 || nr == 93 || nr == 139
    }

    pub fn select_action(results: &[u32]) -> (out: (u32, usize))
        ensures
            out.0 == spec_eval_chain_min(results@),
            spec_action_rank(out.0) <= spec_action_rank(SECCOMP_RET_ALLOW),
            forall|i: int| 0 <= i < results@.len() ==> spec_action_rank(out.0) <= spec_action_rank(#[trigger] results@[i]),
            results@.len() == 0 ==> (out.0 == SECCOMP_RET_ALLOW && out.1 == 0usize),
            out.0 != SECCOMP_RET_ALLOW ==> (out.1 < results@.len() && results@[out.1 as int] == out.0),
    {
        let best = eval_action_chain(results);
        if best == SECCOMP_RET_ALLOW || results.len() == 0 {
            return (best, 0);
        }
        let mut i: usize = 0;
        while i < results.len()
            invariant
                0 <= i <= results@.len(),
                best == spec_eval_chain_min(results@),
                spec_action_rank(best) <= spec_action_rank(SECCOMP_RET_ALLOW),
                best != SECCOMP_RET_ALLOW,
                forall|j: int| 0 <= j < i ==> results@[j] != best,
                forall|j: int| 0 <= j < results@.len() ==> spec_action_rank(best) <= spec_action_rank(#[trigger] results@[j]),
            decreases results@.len() - i,
        {
            if results[i] == best {
                return (best, i);
            }
            i += 1;
        }
        proof {
            lemma_eval_chain_min_contains(results@);
        }
        (best, 0)
    }
}

} // verus!

#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SockFilter>() == 8);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SeccompNotifSizes>() == 6);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SeccompData>() == 64);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SeccompNotif>() == 80);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SeccompNotifResp>() == 24);
#[cfg(not(verus_keep_ghost))]
const _: () = assert!(core::mem::size_of::<SeccompNotifAddfd>() == 24);
