// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified System V IPC limits, cyclic ID slot models, and semaphore/msg/shm state machines.
extern crate alloc;
use alloc::vec::Vec;
use image_mm_sched::usermm::PAGE;
use image_sec::perm::{Cred, CAP_SYS_ADMIN};
#[cfg(verus_keep_ghost)]
use image_sec::perm::spec_cred_has;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const IPC_PRIVATE: i32 = 0;
pub const IPC_CREAT: u32 = 0o1000;
pub const IPC_EXCL: u32 = 0o2000;
pub const IPC_NOWAIT: u32 = 0o4000;
pub const IPC_RMID: i32 = 0;
pub const IPC_SET: i32 = 1;
pub const IPC_STAT: i32 = 2;
pub const IPC_INFO: i32 = 3;
pub const S_IRUGO: u32 = 0o444;
pub const S_IWUGO: u32 = 0o222;
pub const S_IXUGO: u32 = 0o111;
pub const S_IRWXUGO: u32 = 0o777;
pub const CAP_IPC_LOCK: u32 = 14;
pub const CAP_IPC_OWNER: u32 = 15;

/// IPCMNI_SHIFT (without ipcmni_extend): identifiers are seq << 15 | index.
pub const IPCMNI: usize = 32768;
pub const IPCID_SEQ_MAX: u32 = (i32::MAX as u32) >> 15;

// ipc/sem.c and include/uapi/linux/sem.h
pub const SEMMNI: usize = 32000;
pub const SEMMSL: usize = 32000;
pub const SEMMNS: usize = SEMMNI * SEMMSL;
pub const SEMOPM: usize = 500;
pub const SEMVMX: i32 = 32767;
pub const SEMAEM: i32 = SEMVMX;
pub const SEMUME: i32 = SEMOPM as i32;
pub const SEMUSZ: i32 = 20;
pub const SEM_UNDO: i16 = 0x1000;
pub const GETPID: i32 = 11;
pub const GETVAL: i32 = 12;
pub const GETALL: i32 = 13;
pub const GETNCNT: i32 = 14;
pub const GETZCNT: i32 = 15;
pub const SETVAL: i32 = 16;
pub const SETALL: i32 = 17;
pub const SEM_STAT: i32 = 18;
pub const SEM_INFO: i32 = 19;
pub const SEM_STAT_ANY: i32 = 20;

pub const MSGSSZ: i32 = 16;
pub const MSGSEG: u16 = 0xffff;
pub const MSG_NOERROR: u32 = 0o10000;
pub const MSG_EXCEPT: u32 = 0o20000;
pub const MSG_COPY: u32 = 0o40000;
pub const MSG_STAT: i32 = 11;
pub const MSG_INFO: i32 = 12;
pub const MSG_STAT_ANY: i32 = 13;

pub const SHMMIN: u64 = 1;
pub const SHM_DEST: u32 = 0o1000;
pub const SHM_LOCKED: u32 = 0o2000;
pub const SHM_HUGETLB: u32 = 0o4000;
pub const SHM_RDONLY: u32 = 0o10000;
pub const SHM_RND: u32 = 0o20000;
pub const SHM_REMAP: u32 = 0o40000;
pub const SHM_EXEC: u32 = 0o100000;
pub const SHM_LOCK: i32 = 11;
pub const SHM_UNLOCK: i32 = 12;
pub const SHM_STAT: i32 = 13;
pub const SHM_INFO: i32 = 14;
pub const SHM_STAT_ANY: i32 = 15;
/// SHMLBA: asm-generic's PAGE_SIZE on arm64 (the four-page one is compat's).
pub const SHMLBA: u64 = PAGE;

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Perm {
    pub key: i32,
    pub uid: u32,
    pub gid: u32,
    pub cuid: u32,
    pub cgid: u32,
    pub mode: u32,
    pub seq: u32,
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Sem {
    pub val: i32,
    pub pid: i32,
    pub ncnt: u32,
    pub zcnt: u32,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SemOp {
    pub num: u16,
    pub op: i16,
    pub flg: i16,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Op {
    Done,
    Block(usize),
    Err(i32),
}

// ---- ID / seq roundtrip ----------------------------------------------------

pub open spec fn spec_valid_ipc_slot(seq: u32, idx: usize) -> bool {
    seq <= IPCID_SEQ_MAX && idx < IPCMNI
}

pub open spec fn spec_ipc_id(seq: u32, idx: usize) -> i32 {
    ((seq as usize) * IPCMNI + idx) as i32
}

pub const fn encode_ipc_id(seq: u32, idx: usize) -> (id: i32)
    requires
        spec_valid_ipc_slot(seq, idx),
    ensures
        id == spec_ipc_id(seq, idx),
        0i32 <= id,
        (id as usize) == (seq as usize) * IPCMNI + idx,
        (id as usize) % IPCMNI == idx,
        ((id as usize) / IPCMNI) as u32 == seq,
{
    let raw = (seq as usize) * IPCMNI + idx;
    proof {
        assert(IPCID_SEQ_MAX == 65535u32) by (bit_vector);
        assert(raw <= i32::MAX as usize);
        assert(raw % IPCMNI == idx) by (nonlinear_arith)
            requires raw == (seq as usize) * IPCMNI + idx, idx < IPCMNI, IPCMNI == 32768usize;
        assert(raw / IPCMNI == seq as usize) by (nonlinear_arith)
            requires raw == (seq as usize) * IPCMNI + idx, idx < IPCMNI, IPCMNI == 32768usize;
    }
    raw as i32
}

pub const fn decode_ipc_id(id: i32) -> (res: Option<(u32, usize)>)
    ensures
        res.is_some() <==> id >= 0i32,
        res.is_some() ==> ({
            let (seq, idx) = res.unwrap();
            spec_valid_ipc_slot(seq, idx)
                && spec_ipc_id(seq, idx) == id
                && encode_ipc_id_spec_ok(seq, idx, id)
        }),
{
    if id < 0 {
        return None;
    }
    let u = id as usize;
    let idx = u % IPCMNI;
    let seq = (u / IPCMNI) as u32;
    proof {
        assert(IPCID_SEQ_MAX == 65535u32) by (bit_vector);
        assert(u / 32768usize <= 65535usize) by (nonlinear_arith)
            requires u <= i32::MAX as usize;
        assert((u / IPCMNI) * IPCMNI + (u % IPCMNI) == u);
    }
    Some((seq, idx))
}

pub open spec fn encode_ipc_id_spec_ok(seq: u32, idx: usize, id: i32) -> bool {
    (seq as usize) * IPCMNI + idx == (id as usize)
}

pub proof fn lemma_ipc_id_roundtrip(seq: u32, idx: usize)
    requires
        spec_valid_ipc_slot(seq, idx),
    ensures
        ({
            let id = spec_ipc_id(seq, idx);
            0i32 <= id
                && ((id as usize) % IPCMNI) == idx
                && (((id as usize) / IPCMNI) as u32) == seq
        }),
{
    let id = spec_ipc_id(seq, idx);
    assert(IPCID_SEQ_MAX == 65535u32) by (bit_vector);
    assert((seq as usize) * IPCMNI + idx <= i32::MAX as usize);
    assert(((id as usize) % IPCMNI) == idx) by (nonlinear_arith)
        requires (id as usize) == (seq as usize) * IPCMNI + idx, idx < IPCMNI, IPCMNI == 32768usize;
    assert(((id as usize) / IPCMNI) == (seq as usize)) by (nonlinear_arith)
        requires (id as usize) == (seq as usize) * IPCMNI + idx, idx < IPCMNI, IPCMNI == 32768usize;
}

pub const fn next_ipc_seq(seq: u32) -> (next: u32)
    ensures
        next <= IPCID_SEQ_MAX,
        seq < IPCID_SEQ_MAX ==> next == seq + 1u32,
        seq >= IPCID_SEQ_MAX ==> next == 0u32,
{
    if seq >= IPCID_SEQ_MAX {
        0
    } else {
        seq + 1
    }
}

// ---- DAC permissions (ipcperms) -------------------------------------------

pub open spec fn spec_ipc_dac_bits(mode: u32, is_owner: bool, is_group: bool) -> u32 {
    if is_owner {
        (mode >> 6u32) & 7u32
    } else if is_group {
        (mode >> 3u32) & 7u32
    } else {
        mode & 7u32
    }
}

pub open spec fn spec_ipc_requested(flag: u32) -> u32 {
    ((flag >> 6u32) | (flag >> 3u32) | flag) & 7u32
}

pub const fn ipcperms_eval(
    mode: u32,
    is_owner: bool,
    is_group: bool,
    has_cap_ipc_owner: bool,
    flag: u32,
) -> (ok: bool)
    ensures
        ok <==> (has_cap_ipc_owner || (spec_ipc_requested(flag) & !spec_ipc_dac_bits(mode, is_owner, is_group) & 7u32) == 0u32),
        has_cap_ipc_owner ==> ok,
        (!has_cap_ipc_owner && (flag == S_IRUGO || flag == S_IWUGO || flag == S_IXUGO || flag == (S_IRUGO | S_IWUGO)))
            ==> (ok <==> ((spec_ipc_dac_bits(mode, is_owner, is_group) & (flag & 7u32)) == (flag & 7u32))),
{
    if has_cap_ipc_owner {
        return true;
    }
    let mut granted = mode;
    if is_owner {
        granted >>= 6;
    } else if is_group {
        granted >>= 3;
    }
    let requested = (flag >> 6) | (flag >> 3) | flag;
    let ok = (requested & !granted & 0o7) == 0;
    proof {
        let req3 = spec_ipc_requested(flag);
        let g3 = spec_ipc_dac_bits(mode, is_owner, is_group);
        assert((requested & !granted & 7u32) == (req3 & !g3 & 7u32)) by (bit_vector)
            requires
                requested == ((flag >> 6u32) | (flag >> 3u32) | flag),
                req3 == (((flag >> 6u32) | (flag >> 3u32) | flag) & 7u32),
                granted == (if is_owner { mode >> 6u32 } else if is_group { mode >> 3u32 } else { mode }),
                g3 == (if is_owner { (mode >> 6u32) & 7u32 } else if is_group { (mode >> 3u32) & 7u32 } else { mode & 7u32 });
        assert((flag == 0o444u32 || flag == 0o222u32 || flag == 0o111u32 || flag == (0o444u32 | 0o222u32))
            ==> (((req3 & !g3 & 7u32) == 0u32) <==> ((g3 & (flag & 7u32)) == (flag & 7u32)))) by (bit_vector)
            requires req3 == (((flag >> 6u32) | (flag >> 3u32) | flag) & 7u32);
    }
    ok
}

pub fn ipcperms_cred(p: &Perm, c: &Cred, flag: u32) -> (ok: bool)
    ensures
        spec_cred_has(*c, CAP_IPC_OWNER) ==> ok,
        (!spec_cred_has(*c, CAP_IPC_OWNER) && (c.euid == p.cuid || c.euid == p.uid))
            ==> (ok <==> ((spec_ipc_requested(flag) & !spec_ipc_dac_bits(p.mode, true, false) & 7u32) == 0u32)),
{
    let is_owner = c.euid == p.cuid || c.euid == p.uid;
    let is_group = if is_owner { false } else { c.in_group(p.cgid) || c.in_group(p.gid) };
    let cap = c.has(CAP_IPC_OWNER);
    ipcperms_eval(p.mode, is_owner, is_group, cap, flag)
}

pub fn owner_or_admin_cred(p: &Perm, c: &Cred) -> (ok: bool)
    ensures
        ok <==> (c.euid == p.cuid || c.euid == p.uid || spec_cred_has(*c, CAP_SYS_ADMIN)),
{
    c.euid == p.cuid || c.euid == p.uid || c.has(CAP_SYS_ADMIN)
}

impl Perm {
    pub const fn new_perm(key: i32, flg: u32, c: &Cred) -> (p: Perm)
        ensures
            p.key == key,
            p.uid == c.euid,
            p.gid == c.egid,
            p.cuid == c.euid,
            p.cgid == c.egid,
            p.mode == (flg & S_IRWXUGO),
            p.seq == 0u32,
    {
        Perm { key, uid: c.euid, gid: c.egid, cuid: c.euid, cgid: c.egid, mode: flg & S_IRWXUGO, seq: 0 }
    }

    pub fn update_fields(&mut self, uid: u32, gid: u32, mode: u32) -> (res: Result<(), i32>)
        ensures
            res.is_ok() <==> (uid != u32::MAX && gid != u32::MAX),
            res.is_ok() ==> (
                final(self).uid == uid
                && final(self).gid == gid
                && (final(self).mode & !S_IRWXUGO) == (old(self).mode & !S_IRWXUGO)
                && (final(self).mode & S_IRWXUGO) == (mode & S_IRWXUGO)
                && final(self).key == old(self).key
                && final(self).cuid == old(self).cuid
                && final(self).cgid == old(self).cgid
                && final(self).seq == old(self).seq
            ),
            res.is_err() ==> (res.unwrap_err() == EINVAL && *final(self) == *old(self)),
    {
        if uid == u32::MAX || gid == u32::MAX {
            return Err(EINVAL);
        }
        let old_mode = self.mode;
        let new_mode = (old_mode & !S_IRWXUGO) | (mode & S_IRWXUGO);
        proof {
            assert((new_mode & !0o777u32) == (old_mode & !0o777u32)
                && (new_mode & 0o777u32) == (mode & 0o777u32)) by (bit_vector)
                requires new_mode == ((old_mode & !0o777u32) | (mode & 0o777u32));
        }
        self.uid = uid;
        self.gid = gid;
        self.mode = new_mode;
        Ok(())
    }
}

// ---- SHM page rounding & accounting ---------------------------------------

pub const fn shm_round_pages(size: u64) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() <==> (size >= SHMMIN && size <= u64::MAX - (PAGE - 1u64)),
        res.is_some() ==> ({
            let (pages, rounded) = res.unwrap();
            pages >= 1u64
                && (pages as int) * (PAGE as int) == (rounded as int)
                && rounded >= size
                && rounded - size < PAGE
                && (rounded % PAGE) == 0u64
        }),
{
    if size < SHMMIN || size > u64::MAX - (PAGE - 1) {
        return None;
    }
    let pages = ((size - 1) / PAGE) + 1;
    proof {
        assert((((size as int) - 1) / 4096 + 1) * 4096 <= u64::MAX) by (nonlinear_arith)
            requires size >= 1u64, size <= u64::MAX - 4095u64;
    }
    let rounded = pages * PAGE;
    proof {
        assert(rounded >= size && rounded - size < 4096u64 && (rounded % 4096u64) == 0u64) by (nonlinear_arith)
            requires
                size >= 1u64,
                (pages as int) == (((size as int) - 1) / 4096) + 1,
                rounded == pages * 4096u64;
    }
    Some((pages, rounded))
}

pub const fn validate_shmget_new(
    size: u64,
    shmmax_val: u64,
    shmall_val: u64,
    shm_tot: u64,
    in_use: usize,
    shmmni_val: usize,
) -> (res: Result<(u64, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (pages, rounded) = res.unwrap();
            size >= SHMMIN
                && size <= shmmax_val
                && pages >= 1u64
                && (pages as int) * (PAGE as int) == (rounded as int)
                && rounded >= size
                && (rounded % PAGE) == 0u64
                && (shm_tot as int) + (pages as int) <= (shmall_val as int)
                && in_use + 1usize <= shmmni_val
        }),
{
    if size < SHMMIN || size > shmmax_val {
        return Err(EINVAL);
    }
    let (pages, rounded) = match shm_round_pages(size) {
        Some(pr) => pr,
        None => return Err(EINVAL),
    };
    if shm_tot > shmall_val || pages > shmall_val - shm_tot {
        return Err(ENOSPC);
    }
    if in_use >= shmmni_val {
        return Err(ENOSPC);
    }
    Ok((pages, rounded))
}

pub const fn validate_mni_limit(v: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> v <= IPCMNI,
        res.is_ok() ==> res.unwrap() == v,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if v > IPCMNI {
        Err(EINVAL)
    } else {
        Ok(v)
    }
}

pub const fn validate_msg_byte_limit(v: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> v <= (i32::MAX as usize),
        res.is_ok() ==> res.unwrap() == v,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if v > i32::MAX as usize {
        Err(EINVAL)
    } else {
        Ok(v)
    }
}

// ---- SEM bounds & atomic perform/rollback ----------------------------------

pub open spec fn spec_valid_semval(v: i32) -> bool {
    0i32 <= v && v <= SEMVMX
}

pub open spec fn spec_valid_undo(u: i32) -> bool {
    -SEMAEM - 1i32 <= u && u <= SEMAEM
}

pub const fn validate_semget_args(
    nsems: i32,
    existing_len: Option<usize>,
    used_sems: usize,
    in_use: usize,
) -> (res: Result<(), i32>)
    ensures
        (nsems < 0i32 || (nsems as usize) > SEMMSL) ==> res == Err::<(), i32>(EINVAL),
        res.is_ok() ==> (
            0i32 <= nsems
            && (nsems as usize) <= SEMMSL
            && match existing_len {
                Some(len) => (nsems as usize) <= len,
                None => nsems > 0i32
                    && used_sems + (nsems as usize) <= SEMMNS
                    && in_use < SEMMNI,
            }
        ),
{
    if nsems < 0 || (nsems as usize) > SEMMSL {
        return Err(EINVAL);
    }
    match existing_len {
        Some(len) => {
            if (nsems as usize) > len {
                Err(EINVAL)
            } else {
                Ok(())
            }
        }
        None => {
            if nsems == 0 {
                return Err(EINVAL);
            }
            if used_sems > SEMMNS || (nsems as usize) > SEMMNS - used_sems || in_use >= SEMMNI {
                return Err(ENOSPC);
            }
            Ok(())
        }
    }
}

pub const fn validate_semctl_setval(val: i32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_valid_semval(val),
        res.is_err() ==> res.unwrap_err() == ERANGE,
{
    if val < 0 || val > SEMVMX {
        Err(ERANGE)
    } else {
        Ok(())
    }
}

pub const fn validate_semop_args(semid: i32, nsops: u32) -> (res: Result<(), i32>)
    ensures
        (nsops < 1u32 || semid < 0i32) ==> res == Err::<(), i32>(EINVAL),
        (nsops >= 1u32 && semid >= 0i32 && (nsops as usize) > SEMOPM) ==> res == Err::<(), i32>(E2BIG),
        res.is_ok() <==> (semid >= 0i32 && 1u32 <= nsops && (nsops as usize) <= SEMOPM),
{
    if nsops < 1 || semid < 0 {
        Err(EINVAL)
    } else if (nsops as usize) > SEMOPM {
        Err(E2BIG)
    } else {
        Ok(())
    }
}

pub const fn apply_exit_undo_val(cur_val: i32, adj: i32) -> (next: i32)
    requires
        spec_valid_semval(cur_val),
        spec_valid_undo(adj),
    ensures
        spec_valid_semval(next),
        cur_val + adj < 0i32 ==> next == 0i32,
        cur_val + adj > SEMVMX ==> next == SEMVMX,
        (0i32 <= cur_val + adj && cur_val + adj <= SEMVMX) ==> next == cur_val + adj,
{
    let sum = cur_val + adj;
    if sum < 0 {
        0
    } else if sum > SEMVMX {
        SEMVMX
    } else {
        sum
    }
}

pub open spec fn spec_sems_vals(sems: Seq<Sem>) -> Seq<i32> {
    Seq::new(sems.len(), |i: int| sems[i].val)
}

pub open spec fn spec_apply_semop_vals(vals: Seq<i32>, op: SemOp) -> Seq<i32>
    recommends
        (op.num as int) < vals.len(),
{
    let idx = op.num as int;
    vals.update(idx, (vals[idx] + (op.op as int)) as i32)
}

pub open spec fn spec_apply_semop_prefix(vals: Seq<i32>, ops: Seq<SemOp>, n: int) -> Seq<i32>
    recommends
        0 <= n <= ops.len(),
    decreases n,
{
    if n <= 0 {
        vals
    } else {
        spec_apply_semop_vals(spec_apply_semop_prefix(vals, ops, n - 1), ops[n - 1])
    }
}

pub open spec fn spec_apply_undo_step(undo: Seq<i32>, op: SemOp) -> Seq<i32>
    recommends
        (op.num as int) < undo.len(),
{
    if (op.flg & SEM_UNDO) != 0i16 {
        let idx = op.num as int;
        undo.update(idx, (undo[idx] - (op.op as int)) as i32)
    } else {
        undo
    }
}

pub open spec fn spec_apply_undo_prefix(undo: Seq<i32>, ops: Seq<SemOp>, n: int) -> Seq<i32>
    recommends
        0 <= n <= ops.len(),
    decreases n,
{
    if n <= 0 {
        undo
    } else {
        spec_apply_undo_step(spec_apply_undo_prefix(undo, ops, n - 1), ops[n - 1])
    }
}

pub open spec fn spec_seq_valid_semvals(vals: Seq<i32>, nsems: nat) -> bool {
    vals.len() == nsems && (forall|k: int| 0 <= k < nsems ==> spec_valid_semval(#[trigger] vals[k]))
}

pub open spec fn spec_seq_valid_undos(undo: Seq<i32>, nsems: nat) -> bool {
    undo.len() == nsems && (forall|k: int| 0 <= k < nsems ==> spec_valid_undo(#[trigger] undo[k]))
}

pub open spec fn spec_op_block_lt(r: Op, n: nat) -> bool {
    match r {
        Op::Block(bi) => bi < n,
        _ => true,
    }
}

#[allow(unused_variables)]
pub fn perform_semops(
    sems: &mut Vec<Sem>,
    ops: &Vec<SemOp>,
    undo: &mut Vec<i32>,
    has_undo: bool,
    pid: i32,
) -> (res: Op)
    requires
        forall|k: int| 0 <= k < old(sems)@.len() ==> spec_valid_semval((#[trigger] old(sems)@[k]).val),
        forall|i: int| 0 <= i < ops@.len() ==> ((#[trigger] ops@[i]).num as usize) < old(sems)@.len(),
        has_undo ==> (
            old(undo)@.len() == old(sems)@.len()
            && (forall|k: int| 0 <= k < old(undo)@.len() ==> spec_valid_undo(#[trigger] old(undo)@[k]))
        ),
        (forall|i: int| 0 <= i < ops@.len() && ((#[trigger] ops@[i]).flg & SEM_UNDO) != 0i16 ==> has_undo),
    ensures
        final(sems)@.len() == old(sems)@.len(),
        final(undo)@.len() == old(undo)@.len(),
        forall|k: int| 0 <= k < final(sems)@.len() ==> spec_valid_semval((#[trigger] final(sems)@[k]).val),
        has_undo ==> (forall|k: int| 0 <= k < final(undo)@.len() ==> spec_valid_undo(#[trigger] final(undo)@[k])),
        res == Op::Done ==> (
            spec_sems_vals(final(sems)@) =~= spec_apply_semop_prefix(spec_sems_vals(old(sems)@), ops@, ops@.len() as int)
            && (has_undo ==> final(undo)@ =~= spec_apply_undo_prefix(old(undo)@, ops@, ops@.len() as int))
        ),
        res != Op::Done ==> (
            spec_sems_vals(final(sems)@) =~= spec_sems_vals(old(sems)@)
            && (has_undo ==> final(undo)@ =~= old(undo)@)
        ),
        match res {
            Op::Block(bi) => bi < ops@.len(),
            _ => true,
        },
{
    let _nsems = sems.len();
    let nops = ops.len();
    let mut done: usize = 0;
    let mut result = Op::Done;
    let mut i: usize = 0;
    while i < nops
        invariant_except_break
            result == Op::Done,
        invariant
            0 <= i <= nops,
            done == i,
            nops == ops@.len(),
            _nsems == sems@.len(),
            undo@.len() == old(undo)@.len(),
            has_undo ==> undo@.len() == _nsems,
            spec_op_block_lt(result, ops@.len() as nat),
            forall|k: int| 0 <= k < _nsems ==> spec_valid_semval((#[trigger] sems@[k]).val),
            has_undo ==> (forall|k: int| 0 <= k < _nsems ==> spec_valid_undo(#[trigger] undo@[k])),
            forall|j: int| 0 <= j < nops ==> ((#[trigger] ops@[j]).num as usize) < _nsems,
            forall|j: int| 0 <= j < nops && ((#[trigger] ops@[j]).flg & SEM_UNDO) != 0i16 ==> has_undo,
            spec_sems_vals(sems@) =~= spec_apply_semop_prefix(spec_sems_vals(old(sems)@), ops@, done as int),
            forall|p: int| 0 <= p <= done ==> spec_seq_valid_semvals(
                #[trigger] spec_apply_semop_prefix(spec_sems_vals(old(sems)@), ops@, p),
                _nsems as nat,
            ),
            has_undo ==> undo@ =~= spec_apply_undo_prefix(old(undo)@, ops@, done as int),
            has_undo ==> (forall|p: int| 0 <= p <= done ==> spec_seq_valid_undos(
                #[trigger] spec_apply_undo_prefix(old(undo)@, ops@, p),
                _nsems as nat,
            )),
        ensures
            result == Op::Done ==> i == nops,
        decreases nops - i,
    {
        let sop = ops[i];
        let num = sop.num as usize;
        let cur = sems[num].val;
        let delta = sop.op as i32;
        if (sop.op == 0 && cur != 0) || cur + delta <= -1 {
            result = if ((sop.flg as i32) & (IPC_NOWAIT as i32)) != 0 {
                Op::Err(EAGAIN)
            } else {
                Op::Block(i)
            };
            break;
        }
        let r = cur + delta;
        if r > SEMVMX {
            result = Op::Err(ERANGE);
            break;
        }
        if (sop.flg & SEM_UNDO) != 0 {
            let adj_cur = undo[num];
            let adj_new = adj_cur - delta;
            if adj_new < -SEMAEM - 1 || adj_new > SEMAEM {
                result = Op::Err(ERANGE);
                break;
            }
            vfs::vops::vec_set(undo, num, adj_new);
        }
        let mut s = sems[num];
        s.val = r;
        proof {
            let orig_vals = spec_sems_vals(old(sems)@);
            let p_next = (i + 1) as int;
            let step_out = spec_apply_semop_prefix(orig_vals, ops@, p_next);
            let next_sems = sems@.update(num as int, s);
            assert(step_out =~= spec_apply_semop_vals(spec_apply_semop_prefix(orig_vals, ops@, i as int), sop));
            assert forall|k: int| #![auto] 0 <= k < _nsems implies spec_sems_vals(next_sems)[k] == step_out[k] by {
                if k == num as int {
                    assert(next_sems[k].val == r);
                } else {
                    assert(next_sems[k] == sems@[k]);
                    assert(spec_sems_vals(sems@)[k] == spec_apply_semop_prefix(orig_vals, ops@, i as int)[k]);
                }
            };
            assert(spec_sems_vals(next_sems) =~= step_out);
            if has_undo {
                assert(spec_apply_undo_prefix(old(undo)@, ops@, p_next)
                    =~= spec_apply_undo_step(spec_apply_undo_prefix(old(undo)@, ops@, i as int), sop));
                assert(undo@ =~= spec_apply_undo_prefix(old(undo)@, ops@, p_next));
            }
        }
        vfs::vops::vec_set(sems, num, s);
        done = i + 1;
        i += 1;
    }
    if matches!(result, Op::Done) {
        let mut p_idx: usize = 0;
        while p_idx < nops
            invariant
                0 <= p_idx <= nops,
                nops == ops@.len(),
                _nsems == sems@.len(),
                undo@.len() == old(undo)@.len(),
                has_undo ==> undo@.len() == _nsems,
                forall|j: int| 0 <= j < nops ==> ((#[trigger] ops@[j]).num as usize) < _nsems,
                forall|k: int| 0 <= k < _nsems ==> spec_valid_semval((#[trigger] sems@[k]).val),
                has_undo ==> (forall|k: int| 0 <= k < _nsems ==> spec_valid_undo(#[trigger] undo@[k])),
                spec_sems_vals(sems@) =~= spec_apply_semop_prefix(spec_sems_vals(old(sems)@), ops@, nops as int),
                has_undo ==> undo@ =~= spec_apply_undo_prefix(old(undo)@, ops@, nops as int),
            decreases nops - p_idx,
        {
            let num = ops[p_idx].num as usize;
            let mut s = sems[num];
            s.pid = pid;
            proof {
                let next_sems = sems@.update(num as int, s);
                assert forall|k: int| #![auto] 0 <= k < _nsems implies spec_sems_vals(next_sems)[k] == spec_sems_vals(sems@)[k] by {
                    if k != num as int {
                        assert(next_sems[k] == sems@[k]);
                    }
                };
            }
            vfs::vops::vec_set(sems, num, s);
            p_idx += 1;
        }
        return Op::Done;
    }
    while done > 0
        invariant
            0 <= done <= nops,
            nops == ops@.len(),
            _nsems == sems@.len(),
            undo@.len() == old(undo)@.len(),
            has_undo ==> undo@.len() == _nsems,
            forall|j: int| 0 <= j < nops ==> ((#[trigger] ops@[j]).num as usize) < _nsems,
            forall|j: int| 0 <= j < nops && ((#[trigger] ops@[j]).flg & SEM_UNDO) != 0i16 ==> has_undo,
            forall|k: int| 0 <= k < _nsems ==> spec_valid_semval((#[trigger] sems@[k]).val),
            has_undo ==> (forall|k: int| 0 <= k < _nsems ==> spec_valid_undo(#[trigger] undo@[k])),
            spec_sems_vals(sems@) =~= spec_apply_semop_prefix(spec_sems_vals(old(sems)@), ops@, done as int),
            forall|p: int| 0 <= p <= done ==> spec_seq_valid_semvals(
                #[trigger] spec_apply_semop_prefix(spec_sems_vals(old(sems)@), ops@, p),
                _nsems as nat,
            ),
            has_undo ==> undo@ =~= spec_apply_undo_prefix(old(undo)@, ops@, done as int),
            has_undo ==> (forall|p: int| 0 <= p <= done ==> spec_seq_valid_undos(
                #[trigger] spec_apply_undo_prefix(old(undo)@, ops@, p),
                _nsems as nat,
            )),
        decreases done,
    {
        done -= 1;
        let sop = ops[done];
        let num = sop.num as usize;
        let mut s = sems[num];
        let old_v = s.val;
        proof {
            let orig_vals = spec_sems_vals(old(sems)@);
            let step_in = spec_apply_semop_prefix(orig_vals, ops@, done as int);
            assert(spec_seq_valid_semvals(step_in, _nsems as nat));
            assert(spec_sems_vals(sems@) =~= spec_apply_semop_vals(step_in, sop));
            assert(spec_sems_vals(sems@)[num as int] == old_v);
            assert(spec_valid_semval(step_in[num as int]));
            assert(old_v == step_in[num as int] + (sop.op as int));
            if (sop.flg & SEM_UNDO) != 0i16 {
                let u_in = spec_apply_undo_prefix(old(undo)@, ops@, done as int);
                assert(spec_seq_valid_undos(u_in, _nsems as nat));
                assert(undo@ =~= spec_apply_undo_step(u_in, sop));
                assert(spec_valid_undo(u_in[num as int]));
                assert(undo@[num as int] == u_in[num as int] - (sop.op as int));
            }
        }
        s.val = old_v - (sop.op as i32);
        proof {
            let orig_vals = spec_sems_vals(old(sems)@);
            let step_in = spec_apply_semop_prefix(orig_vals, ops@, done as int);
            assert(spec_seq_valid_semvals(step_in, _nsems as nat));
            let next_sems = sems@.update(num as int, s);
            assert forall|k: int| #![auto] 0 <= k < _nsems implies spec_sems_vals(next_sems)[k] == step_in[k] by {
                if k == num as int {
                    assert(next_sems[k].val == step_in[k]);
                } else {
                    assert(next_sems[k] == sems@[k]);
                    assert(spec_sems_vals(sems@)[k] == spec_apply_semop_vals(step_in, sop)[k]);
                }
            };
            assert(spec_sems_vals(next_sems) =~= step_in);
        }
        vfs::vops::vec_set(sems, num, s);
        if (sop.flg & SEM_UNDO) != 0 {
            let cur_u = undo[num];
            vfs::vops::vec_set(undo, num, cur_u + (sop.op as i32));
        }
        proof {
            if has_undo {
                assert(undo@ =~= spec_apply_undo_prefix(old(undo)@, ops@, done as int));
            }
        }
    }
    result
}

// ---- MSG limits, accounting, & priority matching --------------------------

pub const fn validate_msgsnd_args(sz: u64, id: i32, mtype: i64, cur_msgmax: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (sz <= (cur_msgmax as u64) && id >= 0i32 && mtype >= 1i64),
        res.is_ok() ==> (res.unwrap() == (sz as usize) && res.unwrap() <= cur_msgmax),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if sz > cur_msgmax as u64 || id < 0 || mtype < 1 {
        Err(EINVAL)
    } else {
        Ok(sz as usize)
    }
}

pub const fn validate_msgrcv_args(id: i32, sz: u64, flg: u32) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (
            id >= 0i32
            && (sz as i64) >= 0i64
            && !((flg & MSG_COPY) != 0u32 && ((flg & MSG_EXCEPT) != 0u32 || (flg & IPC_NOWAIT) == 0u32))
        ),
        res.is_ok() ==> (res.unwrap() == (sz as usize) && res.unwrap() <= (i64::MAX as usize)),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if id < 0 || (sz as i64) < 0 {
        return Err(EINVAL);
    }
    if (flg & MSG_COPY) != 0 && ((flg & MSG_EXCEPT) != 0 || (flg & IPC_NOWAIT) == 0) {
        return Err(EINVAL);
    }
    proof {
        assert(((sz as i64) >= 0i64) ==> (sz <= (i64::MAX as u64))) by (bit_vector);
    }
    Ok(sz as usize)
}

pub const fn msg_fits_in_queue(sz: usize, q_cbytes: usize, q_len: usize, q_bytes: usize) -> (fits: bool)
    ensures
        fits <==> (
            (sz as int) + (q_cbytes as int) <= (q_bytes as int)
            && 1int + (q_len as int) <= (q_bytes as int)
        ),
{
    sz <= q_bytes && q_cbytes <= q_bytes - sz && q_bytes >= 1 && q_len <= q_bytes - 1
}

pub const fn msg_copy_len_ok(msg_len: usize, sz: usize, cur_msgmax: usize) -> (ok: bool)
    ensures
        ok <==> msg_len <= (if sz < cur_msgmax { sz } else { cur_msgmax }),
{
    let cap = if sz < cur_msgmax { sz } else { cur_msgmax };
    msg_len <= cap
}

pub fn find_msg_idx(types: &Vec<i64>, typ: i64, flg: u32) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < types@.len(),
        (flg & MSG_COPY) != 0u32 ==> (
            res.is_some() <==> (typ >= 0i64 && (typ as usize) < types@.len())
        ),
        ((flg & MSG_COPY) == 0u32 && typ == 0i64) ==> (
            (types@.len() == 0 ==> res.is_none())
                && (types@.len() > 0 ==> res == Some::<usize>(0usize))
        ),
        ((flg & MSG_COPY) == 0u32 && typ > 0i64 && (flg & MSG_EXCEPT) == 0u32) ==> (
            (res.is_some() ==> (
                types@[res.unwrap() as int] == typ
                && (forall|j: int| 0 <= j < res.unwrap() ==> (#[trigger] types@[j]) != typ)
            ))
            && (res.is_none() ==> (forall|j: int| 0 <= j < types@.len() ==> (#[trigger] types@[j]) != typ))
        ),
        ((flg & MSG_COPY) == 0u32 && typ > 0i64 && (flg & MSG_EXCEPT) != 0u32) ==> (
            (res.is_some() ==> (
                types@[res.unwrap() as int] != typ
                && (forall|j: int| 0 <= j < res.unwrap() ==> (#[trigger] types@[j]) == typ)
            ))
            && (res.is_none() ==> (forall|j: int| 0 <= j < types@.len() ==> (#[trigger] types@[j]) == typ))
        ),
        ((flg & MSG_COPY) == 0u32 && typ < 0i64) ==> ({
            let lim: i64 = if typ == i64::MIN { i64::MAX } else { (-typ) as i64 };
            (res.is_some() ==> (
                types@[res.unwrap() as int] <= lim
                && (forall|j: int| 0 <= j < types@.len() && (#[trigger] types@[j]) <= lim
                    ==> types@[res.unwrap() as int] <= types@[j])
                && (forall|j: int| 0 <= j < res.unwrap() && (#[trigger] types@[j]) <= lim
                    ==> types@[j] > types@[res.unwrap() as int])
            ))
            && (res.is_none() ==> (forall|j: int| 0 <= j < types@.len() ==> (#[trigger] types@[j]) > lim))
        }),
{
    let n = types.len();
    if (flg & MSG_COPY) != 0 {
        if typ >= 0 && (typ as usize) < n {
            return Some(typ as usize);
        } else {
            return None;
        }
    }
    if typ == 0 {
        return if n == 0 { None } else { Some(0) };
    }
    if typ < 0 {
        let lim = if typ == i64::MIN { i64::MAX } else { -typ };
        let mut best: Option<usize> = None;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == types@.len(),
                best.is_none() ==> (forall|j: int| 0 <= j < i ==> (#[trigger] types@[j]) > lim),
                best.is_some() ==> (
                    best.unwrap() < i
                    && types@[best.unwrap() as int] <= lim
                    && (forall|j: int| 0 <= j < i && (#[trigger] types@[j]) <= lim
                        ==> types@[best.unwrap() as int] <= types@[j])
                    && (forall|j: int| 0 <= j < best.unwrap() && (#[trigger] types@[j]) <= lim
                        ==> types@[j] > types@[best.unwrap() as int])
                ),
            decreases n - i,
        {
            let t = types[i];
            let take = if t <= lim {
                match best {
                    None => true,
                    Some(b) => t < types[b],
                }
            } else {
                false
            };
            if take {
                best = Some(i);
            }
            i += 1;
        }
        return best;
    }
    let except = (flg & MSG_EXCEPT) != 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == types@.len(),
            (flg & MSG_COPY) == 0u32,
            typ > 0i64,
            except == ((flg & MSG_EXCEPT) != 0u32),
            !except ==> (forall|j: int| 0 <= j < i ==> (#[trigger] types@[j]) != typ),
            except ==> (forall|j: int| 0 <= j < i ==> (#[trigger] types@[j]) == typ),
        decreases n - i,
    {
        let t = types[i];
        let matched = if except { t != typ } else { t == typ };
        if matched {
            return Some(i);
        }
        i += 1;
    }
    None
}

impl Perm {
    /// ipc_addid(): owner and creator are the caller's effective ids.
    pub fn new(key: i32, flg: u32, c: &Cred) -> Perm {
        Perm::new_perm(key, flg, c)
    }

    /// struct ipc64_perm, 48 bytes.
    #[verifier::truncate]
    pub fn put(&self, b: &mut Vec<u8>) {
        let vals: [u32; 6] = [
            self.key as u32,
            self.uid,
            self.gid,
            self.cuid,
            self.cgid,
            self.mode,
        ];
        let mut i: usize = 0;
        while i < 6
            invariant 0 <= i <= 6,
            decreases 6 - i,
        {
            let v = vals[i];
            b.push((v & 0xff) as u8);
            b.push(((v >> 8u32) & 0xff) as u8);
            b.push(((v >> 16u32) & 0xff) as u8);
            b.push(((v >> 24u32) & 0xff) as u8);
            i += 1;
        }
        let s = self.seq as u16;
        b.push((s & 0xff) as u8);
        b.push(((s >> 8u16) & 0xff) as u8);
        let mut z: usize = 0;
        while z < 22
            invariant 0 <= z <= 22,
            decreases 22 - z,
        {
            b.push(0);
            z += 1;
        }
    }

    /// ipc_update_perm(): IPC_SET's uid, gid and permission bits.
    pub fn update(&mut self, from: &[u8]) -> Result<(), i32> {
        if from.len() < 24 {
            return Err(EINVAL);
        }
        let uid = (from[4] as u32)
            | ((from[5] as u32) << 8u32)
            | ((from[6] as u32) << 16u32)
            | ((from[7] as u32) << 24u32);
        let gid = (from[8] as u32)
            | ((from[9] as u32) << 8u32)
            | ((from[10] as u32) << 16u32)
            | ((from[11] as u32) << 24u32);
        let mode = (from[20] as u32)
            | ((from[21] as u32) << 8u32)
            | ((from[22] as u32) << 16u32)
            | ((from[23] as u32) << 24u32);
        self.update_fields(uid, gid, mode)
    }
}

} // verus!
