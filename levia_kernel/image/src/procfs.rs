// SPDX-License-Identifier: Apache-2.0
//! procfs: the fixed files (a SynthFs underneath) plus a directory per
//! process, made up on every lookup from the process table. Compare
//! fs/proc/base.c (the pid directories), fd.c, array.c (stat, status),
//! task_mmu.c (maps) and namespaces.c.
//!
//! Inode numbers below 1 << 62 are the SynthFs's; above, they encode
//! (pid, entry, index), so a pid directory needs no state of its own.
extern crate alloc;
use crate::process::{self, Kind, Process};
use crate::sched::WaitQueue;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::synthfs::SynthFs;
use vfs::vops::bytes_eq;
use vfs::{Attr, CharDevice, CharDeviceHandle, DirEntry, FileSystem, Ino, SetAttr, StatFs, Vfs, S_IFDIR, S_IFLNK, S_IFREG};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const DYN: u64 = 1u64 << 62;
pub const NET_SYS_BIT: u64 = 1u64 << 61;
pub const NET_PROC_BIT: u64 = 1u64 << 60;
pub const PROC_PID_MAX: u32 = 0x3f_ffffu32;
pub const NS_COUNT: u32 = 10u32;
pub const PID_GEN_MOD: u64 = 65535u64;
pub const NSFS_MAGIC: u64 = 0x6e73_6673;
pub const NSFS_DEV: u64 = 5u64;

#[derive(Clone, Copy, PartialEq, Eq)]
enum E {
    PidDir = 1,
    Stat,
    Status,
    Cmdline,
    Comm,
    Exe,
    Cwd,
    Root,
    FdDir,
    Fd,
    Maps,
    Mounts,
    Environ,
    Statm,
    TaskDir,
    Task,
    OomScore,
    OomScoreAdj,
    Limits,
    MapFiles,
    NsDir,
    Ns,
    Mountinfo,
    Io,
    UidMap,
    GidMap,
    Setgroups,
    Cgroup,
    NsInode,
    FdInfoDir,
    FdInfo,
    Smaps,
    Pagemap,
    TimerslackNs,
    CoredumpFilter,
    TimensOffsets,
    Autogroup,
    NumaMaps,
    FdTarget,
    Syscall,
    Mem,
    Sched,
    Schedstat,
    AttrDir,
    AttrFile,
    Auxv,
    Personality,
    ClearRefs,
    Children,
    Timers,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ProcEvent {
    Mounts,
    Hostname,
    VtActive,
}

spec fn spec_e_to_u8(e: E) -> u8 {
    match e {
        E::PidDir => 1u8,
        E::Stat => 2u8,
        E::Status => 3u8,
        E::Cmdline => 4u8,
        E::Comm => 5u8,
        E::Exe => 6u8,
        E::Cwd => 7u8,
        E::Root => 8u8,
        E::FdDir => 9u8,
        E::Fd => 10u8,
        E::Maps => 11u8,
        E::Mounts => 12u8,
        E::Environ => 13u8,
        E::Statm => 14u8,
        E::TaskDir => 15u8,
        E::Task => 16u8,
        E::OomScoreAdj => 17u8,
        E::Limits => 18u8,
        E::MapFiles => 19u8,
        E::NsDir => 20u8,
        E::Ns => 21u8,
        E::Mountinfo => 22u8,
        E::Io => 23u8,
        E::UidMap => 24u8,
        E::GidMap => 25u8,
        E::Setgroups => 26u8,
        E::Cgroup => 27u8,
        E::NsInode => 28u8,
        E::FdInfoDir => 29u8,
        E::FdInfo => 30u8,
        E::Smaps => 31u8,
        E::Pagemap => 32u8,
        E::TimerslackNs => 33u8,
        E::CoredumpFilter => 34u8,
        E::TimensOffsets => 35u8,
        E::OomScore => 36u8,
        E::Autogroup => 37u8,
        E::NumaMaps => 38u8,
        E::FdTarget => 39u8,
        E::Syscall => 40u8,
        E::Mem => 41u8,
        E::Sched => 42u8,
        E::Schedstat => 43u8,
        E::AttrDir => 44u8,
        E::AttrFile => 45u8,
        E::Auxv => 46u8,
        E::Personality => 47u8,
        E::ClearRefs => 48u8,
        E::Children => 49u8,
        E::Timers => 50u8,
    }
}

spec fn spec_u8_to_e(v: u8) -> Option<E> {
    match v {
        1u8 => Some(E::PidDir),
        2u8 => Some(E::Stat),
        3u8 => Some(E::Status),
        4u8 => Some(E::Cmdline),
        5u8 => Some(E::Comm),
        6u8 => Some(E::Exe),
        7u8 => Some(E::Cwd),
        8u8 => Some(E::Root),
        9u8 => Some(E::FdDir),
        10u8 => Some(E::Fd),
        11u8 => Some(E::Maps),
        12u8 => Some(E::Mounts),
        13u8 => Some(E::Environ),
        14u8 => Some(E::Statm),
        15u8 => Some(E::TaskDir),
        16u8 => Some(E::Task),
        17u8 => Some(E::OomScoreAdj),
        18u8 => Some(E::Limits),
        19u8 => Some(E::MapFiles),
        20u8 => Some(E::NsDir),
        21u8 => Some(E::Ns),
        22u8 => Some(E::Mountinfo),
        23u8 => Some(E::Io),
        24u8 => Some(E::UidMap),
        25u8 => Some(E::GidMap),
        26u8 => Some(E::Setgroups),
        27u8 => Some(E::Cgroup),
        28u8 => Some(E::NsInode),
        29u8 => Some(E::FdInfoDir),
        30u8 => Some(E::FdInfo),
        31u8 => Some(E::Smaps),
        32u8 => Some(E::Pagemap),
        33u8 => Some(E::TimerslackNs),
        34u8 => Some(E::CoredumpFilter),
        35u8 => Some(E::TimensOffsets),
        36u8 => Some(E::OomScore),
        37u8 => Some(E::Autogroup),
        38u8 => Some(E::NumaMaps),
        39u8 => Some(E::FdTarget),
        40u8 => Some(E::Syscall),
        41u8 => Some(E::Mem),
        42u8 => Some(E::Sched),
        43u8 => Some(E::Schedstat),
        44u8 => Some(E::AttrDir),
        45u8 => Some(E::AttrFile),
        46u8 => Some(E::Auxv),
        47u8 => Some(E::Personality),
        48u8 => Some(E::ClearRefs),
        49u8 => Some(E::Children),
        50u8 => Some(E::Timers),
        _ => None,
    }
}

fn e_to_u8(e: E) -> (r: u8)
    ensures
        r == spec_e_to_u8(e),
        1 <= r && r <= 50,
{
    match e {
        E::PidDir => 1,
        E::Stat => 2,
        E::Status => 3,
        E::Cmdline => 4,
        E::Comm => 5,
        E::Exe => 6,
        E::Cwd => 7,
        E::Root => 8,
        E::FdDir => 9,
        E::Fd => 10,
        E::Maps => 11,
        E::Mounts => 12,
        E::Environ => 13,
        E::Statm => 14,
        E::TaskDir => 15,
        E::Task => 16,
        E::OomScoreAdj => 17,
        E::Limits => 18,
        E::MapFiles => 19,
        E::NsDir => 20,
        E::Ns => 21,
        E::Mountinfo => 22,
        E::Io => 23,
        E::UidMap => 24,
        E::GidMap => 25,
        E::Setgroups => 26,
        E::Cgroup => 27,
        E::NsInode => 28,
        E::FdInfoDir => 29,
        E::FdInfo => 30,
        E::Smaps => 31,
        E::Pagemap => 32,
        E::TimerslackNs => 33,
        E::CoredumpFilter => 34,
        E::TimensOffsets => 35,
        E::OomScore => 36,
        E::Autogroup => 37,
        E::NumaMaps => 38,
        E::FdTarget => 39,
        E::Syscall => 40,
        E::Mem => 41,
        E::Sched => 42,
        E::Schedstat => 43,
        E::AttrDir => 44,
        E::AttrFile => 45,
        E::Auxv => 46,
        E::Personality => 47,
        E::ClearRefs => 48,
        E::Children => 49,
        E::Timers => 50,
    }
}

fn u8_to_e(v: u8) -> (r: Option<E>)
    ensures
        r == spec_u8_to_e(v),
        r.is_some() <==> (1 <= v && v <= 50),
{
    match v {
        1 => Some(E::PidDir),
        2 => Some(E::Stat),
        3 => Some(E::Status),
        4 => Some(E::Cmdline),
        5 => Some(E::Comm),
        6 => Some(E::Exe),
        7 => Some(E::Cwd),
        8 => Some(E::Root),
        9 => Some(E::FdDir),
        10 => Some(E::Fd),
        11 => Some(E::Maps),
        12 => Some(E::Mounts),
        13 => Some(E::Environ),
        14 => Some(E::Statm),
        15 => Some(E::TaskDir),
        16 => Some(E::Task),
        17 => Some(E::OomScoreAdj),
        18 => Some(E::Limits),
        19 => Some(E::MapFiles),
        20 => Some(E::NsDir),
        21 => Some(E::Ns),
        22 => Some(E::Mountinfo),
        23 => Some(E::Io),
        24 => Some(E::UidMap),
        25 => Some(E::GidMap),
        26 => Some(E::Setgroups),
        27 => Some(E::Cgroup),
        28 => Some(E::NsInode),
        29 => Some(E::FdInfoDir),
        30 => Some(E::FdInfo),
        31 => Some(E::Smaps),
        32 => Some(E::Pagemap),
        33 => Some(E::TimerslackNs),
        34 => Some(E::CoredumpFilter),
        35 => Some(E::TimensOffsets),
        36 => Some(E::OomScore),
        37 => Some(E::Autogroup),
        38 => Some(E::NumaMaps),
        39 => Some(E::FdTarget),
        40 => Some(E::Syscall),
        41 => Some(E::Mem),
        42 => Some(E::Sched),
        43 => Some(E::Schedstat),
        44 => Some(E::AttrDir),
        45 => Some(E::AttrFile),
        46 => Some(E::Auxv),
        47 => Some(E::Personality),
        48 => Some(E::ClearRefs),
        49 => Some(E::Children),
        50 => Some(E::Timers),
        _ => None,
    }
}

proof fn lemma_e_u8_roundtrip(e: E)
    ensures
        1 <= spec_e_to_u8(e) <= 50,
        spec_u8_to_e(spec_e_to_u8(e)) == Some(e),
{
}

proof fn lemma_u8_e_roundtrip(v: u8)
    requires
        1 <= v && v <= 50,
    ensures
        spec_u8_to_e(v).is_some(),
        spec_e_to_u8(spec_u8_to_e(v).unwrap()) == v,
{
}

spec fn spec_enc(pid: u32, e: E, idx: u32) -> Ino {
    (1u64 << 62) | ((pid as u64) << 24) | ((spec_e_to_u8(e) as u64) << 16) | ((idx as u64) & 0xffffu64)
}

spec fn spec_dec(ino: Ino) -> Option<(u32, E, u32)> {
    if (ino & (1u64 << 62)) == 0 {
        None
    } else {
        let ev = ((ino >> 16) & 0xffu64) as u8;
        match spec_u8_to_e(ev) {
            Some(e) => Some((
                ((ino >> 24) & 0x3f_ffffu64) as u32,
                e,
                (ino & 0xffffu64) as u32,
            )),
            None => None,
        }
    }
}

proof fn lemma_enc_bv_props(pid: u32, e_u8: u8, idx: u32)
    requires
        pid <= PROC_PID_MAX,
        1 <= e_u8 && e_u8 <= 50,
        idx <= 0xffffu32,
    ensures
        (((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) & (1u64 << 62)) != 0,
        (((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) >> 16) & 0xffu64) as u8) == e_u8,
        (((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) >> 24) & 0x3f_ffffu64) as u32) == pid,
        ((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) & 0xffffu64) as u32) == idx,
        (((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) >= (1u64 << 62)),
        ((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) & (1u64 << 61)) == 0),
{
    assert(
        (pid <= 0x3f_ffffu32 && 1u8 <= e_u8 && e_u8 <= 50u8 && idx <= 0xffffu32) ==> (
            (((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) & (1u64 << 62)) != 0u64
            && (((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) >> 16) & 0xffu64) as u8) == e_u8
            && (((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) >> 24) & 0x3f_ffffu64) as u32) == pid
            && ((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) & 0xffffu64) as u32) == idx
            && (((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) >= (1u64 << 62))
            && ((((1u64 << 62) | ((pid as u64) << 24) | ((e_u8 as u64) << 16) | ((idx as u64) & 0xffffu64)) & (1u64 << 61)) == 0u64)
        )
    ) by (bit_vector);
}

#[verifier::truncate]
fn enc(pid: u32, e: E, idx: u32) -> (ino: Ino)
    ensures
        ino == spec_enc(pid, e, idx),
        (pid <= PROC_PID_MAX && idx <= 0xffffu32) ==> (
            ino >= DYN
            && (ino & NET_SYS_BIT) == 0
            && spec_dec(ino) == Some((pid, e, idx))
        ),
{
    let ev = e_to_u8(e);
    let ino = DYN | ((pid as u64) << 24) | ((ev as u64) << 16) | ((idx as u64) & 0xffff);
    proof {
        lemma_e_u8_roundtrip(e);
        if pid <= PROC_PID_MAX && idx <= 0xffffu32 {
            lemma_enc_bv_props(pid, ev, idx);
        }
    }
    ino
}

#[verifier::truncate]
fn dec(ino: Ino) -> (r: Option<(u32, E, u32)>)
    ensures
        r == spec_dec(ino),
        (ino < DYN || (ino & DYN) == 0) ==> r.is_none(),
        (match r {
            Some((pid, e, idx)) => pid <= PROC_PID_MAX && idx <= 0xffffu32 && spec_e_to_u8(e) == (((ino >> 16) & 0xffu64) as u8) && (ino & DYN) != 0,
            None => true,
        }),
{
    proof {
        assert((ino < (1u64 << 62)) ==> ((ino & (1u64 << 62)) == 0u64)) by (bit_vector);
        assert(
            (((ino >> 16) & 0xffu64) <= 0xffu64)
            && (((ino >> 24) & 0x3f_ffffu64) <= 0x3f_ffffu64)
            && ((ino & 0xffffu64) <= 0xffffu64)
        ) by (bit_vector);
    }
    if ino & DYN == 0 {
        return None;
    }
    let ev = ((ino >> 16) & 0xff) as u8;
    let e = match u8_to_e(ev) {
        Some(v) => v,
        None => return None,
    };
    proof {
        lemma_u8_e_roundtrip(ev);
    }
    let pid = ((ino >> 24) & 0x3f_ffff) as u32;
    let idx = (ino & 0xffff) as u32;
    Some((pid, e, idx))
}

proof fn lemma_enc_dec_roundtrip(pid: u32, e: E, idx: u32)
    requires
        pid <= PROC_PID_MAX,
        idx <= 0xffffu32,
    ensures
        spec_dec(spec_enc(pid, e, idx)) == Some((pid, e, idx)),
        spec_enc(pid, e, idx) >= DYN,
        (spec_enc(pid, e, idx) & NET_SYS_BIT) == 0,
{
    lemma_e_u8_roundtrip(e);
    lemma_enc_bv_props(pid, spec_e_to_u8(e), idx);
}

proof fn lemma_enc_injective(p1: u32, e1: E, i1: u32, p2: u32, e2: E, i2: u32)
    requires
        p1 <= PROC_PID_MAX && i1 <= 0xffffu32,
        p2 <= PROC_PID_MAX && i2 <= 0xffffu32,
        spec_enc(p1, e1, i1) == spec_enc(p2, e2, i2),
    ensures
        p1 == p2 && e1 == e2 && i1 == i2,
{
    lemma_enc_dec_roundtrip(p1, e1, i1);
    lemma_enc_dec_roundtrip(p2, e2, i2);
}

// =========================================================================
// /proc/<pid> canonical numeric parser
// =========================================================================

pub open spec fn spec_is_ascii_digit(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

pub open spec fn spec_decimal_bytes(s: Seq<u8>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_decimal_bytes(s.drop_last()) * 10 + (s[s.len() - 1] - b'0') as int
    }
}

pub open spec fn spec_is_canonical_u32_bytes(s: Seq<u8>) -> bool {
    s.len() > 0
    && (forall|i: int| 0 <= i < s.len() ==> spec_is_ascii_digit(s[i]))
    && (s.len() == 1 || s[0] != b'0')
    && spec_decimal_bytes(s) <= u32::MAX as int
}

proof fn lemma_decimal_all_digits_nonneg(s: Seq<u8>)
    requires
        forall|i: int| 0 <= i < s.len() ==> spec_is_ascii_digit(s[i]),
    ensures
        spec_decimal_bytes(s) >= 0,
    decreases s.len(),
{
    if s.len() > 0 {
        assert(forall|i: int| 0 <= i < s.drop_last().len() ==> spec_is_ascii_digit(s.drop_last()[i]));
        lemma_decimal_all_digits_nonneg(s.drop_last());
    }
}

proof fn lemma_decimal_prefix_monotone(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
        forall|i: int| 0 <= i < s.len() ==> spec_is_ascii_digit(s[i]),
    ensures
        spec_decimal_bytes(s.take(k)) <= spec_decimal_bytes(s),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.take(k) =~= s);
    } else {
        lemma_decimal_prefix_monotone(s, k + 1);
        let p = s.take(k + 1);
        assert(p.drop_last() =~= s.take(k));
        assert(forall|i: int| 0 <= i < p.drop_last().len() ==> spec_is_ascii_digit(p.drop_last()[i]));
        lemma_decimal_all_digits_nonneg(p.drop_last());
        assert(spec_is_ascii_digit(p[k]));
    }
}

proof fn lemma_canonical_gt1_ge_10(s: Seq<u8>)
    requires
        s.len() > 1,
        s[0] != b'0',
        forall|i: int| 0 <= i < s.len() ==> spec_is_ascii_digit(s[i]),
    ensures
        spec_decimal_bytes(s) >= 10,
    decreases s.len(),
{
    let p = s.drop_last();
    assert(forall|i: int| 0 <= i < p.len() ==> spec_is_ascii_digit(p[i]));
    if p.len() == 1 {
        assert(p[0] == s[0]);
        assert(b'0' < p[0] && p[0] <= b'9');
        assert(p.drop_last().len() == 0);
        assert(spec_decimal_bytes(p.drop_last()) == 0);
        assert(spec_decimal_bytes(p) == (p[0] - b'0') as int);
        assert(spec_decimal_bytes(p) >= 1);
    } else {
        assert(p[0] == s[0]);
        lemma_canonical_gt1_ge_10(p);
    }
    assert(spec_is_ascii_digit(s[s.len() - 1]));
}

pub proof fn lemma_canonical_decimal_injective(s1: Seq<u8>, s2: Seq<u8>)
    requires
        spec_is_canonical_u32_bytes(s1),
        spec_is_canonical_u32_bytes(s2),
        spec_decimal_bytes(s1) == spec_decimal_bytes(s2),
    ensures
        s1 =~= s2,
    decreases s1.len(),
{
    if s1.len() == 1 {
        assert(s1.drop_last().len() == 0);
        assert(spec_decimal_bytes(s1.drop_last()) == 0);
        assert(spec_is_ascii_digit(s1[0]));
        assert(spec_decimal_bytes(s1) == (s1[0] - b'0') as int);
        assert(spec_decimal_bytes(s1) <= 9);
        if s2.len() > 1 {
            lemma_canonical_gt1_ge_10(s2);
            assert(false);
        }
        assert(s2.len() == 1);
        assert(s2.drop_last().len() == 0);
        assert(spec_decimal_bytes(s2.drop_last()) == 0);
        assert(spec_is_ascii_digit(s2[0]));
        assert(spec_decimal_bytes(s2) == (s2[0] - b'0') as int);
        assert(s1[0] == s2[0]);
        assert(s1 =~= s2);
    } else {
        lemma_canonical_gt1_ge_10(s1);
        assert(spec_decimal_bytes(s1) >= 10);
        if s2.len() == 1 {
            assert(s2.drop_last().len() == 0);
            assert(spec_decimal_bytes(s2.drop_last()) == 0);
            assert(spec_is_ascii_digit(s2[0]));
            assert(spec_decimal_bytes(s2) == (s2[0] - b'0') as int);
            assert(spec_decimal_bytes(s2) <= 9);
            assert(false);
        }
        let p1 = s1.drop_last();
        let p2 = s2.drop_last();
        let d1 = (s1[s1.len() - 1] - b'0') as int;
        let d2 = (s2[s2.len() - 1] - b'0') as int;
        let q1 = spec_decimal_bytes(p1);
        let q2 = spec_decimal_bytes(p2);
        assert(0 <= d1 <= 9);
        assert(0 <= d2 <= 9);
        assert(q1 * 10 + d1 == q2 * 10 + d2);
        assert((q1 - q2) * 10 == d2 - d1);
        assert(q1 == q2 && d1 == d2);
        assert(s1[s1.len() - 1] == s2[s2.len() - 1]);
        assert(forall|i: int| 0 <= i < p1.len() ==> spec_is_ascii_digit(p1[i]));
        assert(forall|i: int| 0 <= i < p2.len() ==> spec_is_ascii_digit(p2[i]));
        assert(p1[0] == s1[0] && p2[0] == s2[0]);
        lemma_decimal_all_digits_nonneg(p1);
        lemma_decimal_all_digits_nonneg(p2);
        lemma_canonical_decimal_injective(p1, p2);
        assert(s1.len() == p1.len() + 1);
        assert(s2.len() == p2.len() + 1);
        assert(forall|i: int| 0 <= i < p1.len() ==> s1[i] == p1[i] && s2[i] == p2[i]);
        assert(s1 =~= s2);
    }
}

pub fn parse_proc_u32_canonical(b: &[u8]) -> (r: Option<u32>)
    ensures
        r.is_some() <==> spec_is_canonical_u32_bytes(b@),
        (match r {
            Some(v) => (v as int) == spec_decimal_bytes(b@),
            None => true,
        }),
{
    if b.len() == 0 {
        return None;
    }
    if b.len() > 1 && b[0] == b'0' {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b.len(),
            b.len() > 0,
            b.len() == 1 || b[0] != b'0',
            acc <= u32::MAX as u64,
            forall|k: int| 0 <= k < i as int ==> spec_is_ascii_digit(b@[k]),
            (acc as int) == spec_decimal_bytes(b@.take(i as int)),
        decreases b.len() - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            proof {
                assert(!spec_is_ascii_digit(b@[i as int]));
            }
            return None;
        }
        let d = (c - b'0') as u64;
        let next = acc * 10 + d;
        proof {
            assert(b@.take((i + 1) as int).drop_last() =~= b@.take(i as int));
            assert((next as int) == spec_decimal_bytes(b@.take((i + 1) as int)));
        }
        if next > u32::MAX as u64 {
            proof {
                if forall|k: int| 0 <= k < b@.len() ==> spec_is_ascii_digit(b@[k]) {
                    lemma_decimal_prefix_monotone(b@, (i + 1) as int);
                }
            }
            return None;
        }
        acc = next;
        i += 1;
    }
    proof {
        assert(b@.take(b@.len() as int) =~= b@);
    }
    Some(acc as u32)
}

pub fn parse_proc_pid_bytes(b: &[u8]) -> (r: Option<u32>)
    ensures
        r.is_some() <==> (spec_is_canonical_u32_bytes(b@) && spec_decimal_bytes(b@) >= 1),
        (match r {
            Some(v) => v >= 1 && (v as int) == spec_decimal_bytes(b@),
            None => true,
        }),
{
    match parse_proc_u32_canonical(b) {
        Some(v) => {
            if v == 0 {
                None
            } else {
                Some(v)
            }
        }
        None => None,
    }
}

// =========================================================================
// Namespace inode ID uniqueness & lookup helpers
// =========================================================================

pub open spec fn spec_encode_ns_inode_raw(kind_idx: u32, id: u32) -> Ino {
    (1u64 << 62) | ((id as u64) << 24) | (28u64 << 16) | ((kind_idx as u64) & 0xffffu64)
}

pub open spec fn spec_is_ns_inode_raw(ino: Ino) -> bool {
    (ino & (1u64 << 62)) != 0 && (((ino >> 16) & 0xffu64) as u8) == 28u8
}

#[verifier::truncate]
pub fn encode_ns_inode_idx(kind_idx: u32, id: u32) -> (r: Option<Ino>)
    ensures
        (kind_idx < NS_COUNT && id <= PROC_PID_MAX) ==> (
            r == Some(spec_encode_ns_inode_raw(kind_idx, id))
            && r.unwrap() >= DYN
            && (r.unwrap() & NET_SYS_BIT) == 0
            && spec_is_ns_inode_raw(r.unwrap())
        ),
        !(kind_idx < NS_COUNT && id <= PROC_PID_MAX) ==> r.is_none(),
{
    if kind_idx >= NS_COUNT || id > PROC_PID_MAX {
        return None;
    }
    let ino = enc(id, E::NsInode, kind_idx);
    Some(ino)
}

#[verifier::truncate]
pub fn decode_ns_inode_idx(ino: Ino) -> (r: Option<(u32, u32)>)
    ensures
        r.is_some() ==> r.unwrap().0 <= PROC_PID_MAX && r.unwrap().1 < NS_COUNT && spec_is_ns_inode_raw(ino),
        (!spec_is_ns_inode_raw(ino) || ino < DYN) ==> r.is_none(),
{
    let (id, e, idx) = match dec(ino) {
        Some(v) => v,
        None => return None,
    };
    if e_to_u8(e) != 28 {
        return None;
    }
    if idx >= NS_COUNT {
        return None;
    }
    Some((id, idx))
}

pub proof fn lemma_ns_inode_unique(k1: u32, id1: u32, k2: u32, id2: u32)
    requires
        k1 < NS_COUNT && id1 <= PROC_PID_MAX,
        k2 < NS_COUNT && id2 <= PROC_PID_MAX,
        spec_encode_ns_inode_raw(k1, id1) == spec_encode_ns_inode_raw(k2, id2),
    ensures
        k1 == k2 && id1 == id2,
{
    lemma_enc_injective(id1, E::NsInode, k1, id2, E::NsInode, k2);
}

pub proof fn lemma_ns_allocator_distinct_inodes(id1: u32, k1: u32, id2: u32, k2: u32, after_first: u32)
    requires
        1 <= id1 && id1 < after_first,
        after_first <= id2 && id2 <= PROC_PID_MAX,
        k1 < NS_COUNT && k2 < NS_COUNT,
    ensures
        spec_encode_ns_inode_raw(k1, id1) != spec_encode_ns_inode_raw(k2, id2),
{
    if spec_encode_ns_inode_raw(k1, id1) == spec_encode_ns_inode_raw(k2, id2) {
        lemma_ns_inode_unique(k1, id1, k2, id2);
        assert(id1 == id2);
    }
}

// =========================================================================
// proc_event classification & generation monotonicity
// =========================================================================

pub fn classify_proc_event(
    is_sysfs: bool,
    is_proc: bool,
    ino: Ino,
    host_ino: Ino,
    vt_ino: Ino,
) -> (r: Option<ProcEvent>)
    ensures
        is_sysfs ==> (r == if vt_ino != 0 && ino == vt_ino { Some(ProcEvent::VtActive) } else { None }),
        (!is_sysfs && !is_proc) ==> r.is_none(),
        (!is_sysfs && is_proc && ino == host_ino && host_ino != 0 && r != Some(ProcEvent::Mounts)) ==> r == Some(ProcEvent::Hostname),
{
    if is_sysfs {
        if vt_ino != 0 && ino == vt_ino {
            return Some(ProcEvent::VtActive);
        } else {
            return None;
        }
    }
    if !is_proc {
        return None;
    }
    match dec(ino) {
        Some((_, e, _)) => {
            let eu = e_to_u8(e);
            if eu == 12 || eu == 22 {
                return Some(ProcEvent::Mounts);
            }
        }
        None => {}
    }
    if host_ino != 0 && ino == host_ino {
        Some(ProcEvent::Hostname)
    } else {
        None
    }
}

pub fn bump_proc_event_gen(cur: u64) -> (next: u64)
    requires
        cur >= 1,
        cur < u64::MAX,
    ensures
        next == cur + 1,
        next > cur,
        next >= 2,
{
    cur + 1
}

#[allow(dead_code)]
pub struct ProcEventGenTracker {
    pub mounts: u64,
    pub hostname: u64,
    pub vt_active: u64,
}

#[allow(dead_code)]
impl ProcEventGenTracker {
    pub open spec fn wf(&self) -> bool {
        self.mounts >= 1 && self.hostname >= 1 && self.vt_active >= 1
    }

    pub open spec fn get_spec(&self, ev: ProcEvent) -> u64 {
        match ev {
            ProcEvent::Mounts => self.mounts,
            ProcEvent::Hostname => self.hostname,
            ProcEvent::VtActive => self.vt_active,
        }
    }

    pub fn gen_of(&self, ev: ProcEvent) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.get_spec(ev),
            r >= 1,
    {
        match ev {
            ProcEvent::Mounts => self.mounts,
            ProcEvent::Hostname => self.hostname,
            ProcEvent::VtActive => self.vt_active,
        }
    }

    pub fn bump(&mut self, ev: ProcEvent)
        requires
            old(self).wf(),
            old(self).get_spec(ev) < u64::MAX,
        ensures
            final(self).wf(),
            final(self).get_spec(ev) == old(self).get_spec(ev) + 1,
            final(self).get_spec(ev) > old(self).get_spec(ev),
            forall|other: ProcEvent| other != ev ==> final(self).get_spec(other) == old(self).get_spec(other),
    {
        match ev {
            ProcEvent::Mounts => {
                self.mounts = bump_proc_event_gen(self.mounts);
            }
            ProcEvent::Hostname => {
                self.hostname = bump_proc_event_gen(self.hostname);
            }
            ProcEvent::VtActive => {
                self.vt_active = bump_proc_event_gen(self.vt_active);
            }
        }
    }
}

#[verifier::truncate]
pub fn pid_gen_from_id(pidfd_id: u64) -> (r: u32)
    ensures
        1 <= r && r <= 65535,
        (r as u64) == (pidfd_id % PID_GEN_MOD) + 1,
{
    ((pidfd_id % PID_GEN_MOD) as u32) + 1
}

/// Parses optional `<N>` priority prefix on `/dev/kmsg` writes (`0..=7`), returning `(level, text_start)`.
pub fn parse_kmsg_priority(b: &[u8]) -> (res: (u8, usize))
    ensures
        res.0 <= 7u8,
        res.1 <= b@.len(),
{
    if b.len() >= 3 && b[0] == b'<' && b[1] >= b'0' && b[1] <= b'7' && b[2] == b'>' {
        (b[1] - b'0', 3)
    } else {
        (6u8, 0)
    }
}

exec static HOST_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
exec static HOSTNAME_INO: AtomicU64Cell = AtomicU64Cell::new(0);
exec static VT_ACTIVE_GEN: AtomicU64Cell = AtomicU64Cell::new(1);
exec static VT_ACTIVE_INO: AtomicU64Cell = AtomicU64Cell::new(0);

pub fn host_gen() -> u64 { HOST_GEN.load() }

pub fn bump_host_gen() {
    let mut cur = HOST_GEN.load();
    let mut tries: usize = 0;
    while cur >= 1 && cur < u64::MAX && tries < 64
        invariant 0 <= tries <= 64,
        decreases 64 - tries,
    {
        let next = bump_proc_event_gen(cur);
        match HOST_GEN.compare_exchange(cur, next) {
            Ok(_) => break,
            Err(obs) => cur = obs,
        }
        tries += 1;
    }
    if tries == 64 {
        let _ = HOST_GEN.fetch_add(1);
    }
    crate::anon::global_poll_hub().notify();
}

pub fn set_hostname_ino(ino: Ino) { HOSTNAME_INO.store(ino); }
pub fn vt_active_gen() -> u64 { VT_ACTIVE_GEN.load() }

pub fn bump_vt_active_gen() {
    let mut cur = VT_ACTIVE_GEN.load();
    let mut tries: usize = 0;
    while cur >= 1 && cur < u64::MAX && tries < 64
        invariant 0 <= tries <= 64,
        decreases 64 - tries,
    {
        let next = bump_proc_event_gen(cur);
        match VT_ACTIVE_GEN.compare_exchange(cur, next) {
            Ok(_) => break,
            Err(obs) => cur = obs,
        }
        tries += 1;
    }
    if tries == 64 {
        let _ = VT_ACTIVE_GEN.fetch_add(1);
    }
    crate::anon::global_poll_hub().notify();
}

pub fn set_vt_active_ino(ino: Ino) { VT_ACTIVE_INO.store(ino); }

pub fn is_ns_inode(fs_name: &str, ino: Ino) -> bool {
    vfs::vops::str_eq(fs_name, "proc") && ns_inode_info(ino).is_some()
}

pub fn ns_inode_info(ino: Ino) -> Option<(&'static str, u32)> {
    match decode_ns_inode_idx(ino) {
        Some((id, idx)) => match idx {
            0 => Some(("cgroup", id)),
            1 => Some(("ipc", id)),
            2 => Some(("mnt", id)),
            3 => Some(("net", id)),
            4 => Some(("pid", id)),
            5 => Some(("pid_for_children", id)),
            6 => Some(("time", id)),
            7 => Some(("time_for_children", id)),
            8 => Some(("user", id)),
            9 => Some(("uts", id)),
            _ => None,
        },
        None => None,
    }
}

pub fn encode_ns_inode(kind: &str, id: u32) -> Option<Ino> {
    let b = kind.as_bytes();
    let idx: Option<u32> = if bytes_eq(b, b"cgroup") {
        Some(0)
    } else if bytes_eq(b, b"ipc") {
        Some(1)
    } else if bytes_eq(b, b"mnt") {
        Some(2)
    } else if bytes_eq(b, b"net") {
        Some(3)
    } else if bytes_eq(b, b"pid") {
        Some(4)
    } else if bytes_eq(b, b"pid_for_children") {
        Some(5)
    } else if bytes_eq(b, b"time") {
        Some(6)
    } else if bytes_eq(b, b"time_for_children") {
        Some(7)
    } else if bytes_eq(b, b"user") {
        Some(8)
    } else if bytes_eq(b, b"uts") {
        Some(9)
    } else {
        None
    };
    match idx {
        Some(i) => encode_ns_inode_idx(i, id),
        None => None,
    }
}

pub fn maps_inode_pid(ino: Ino) -> Option<u32> {
    match dec(ino) {
        Some((pid, E::Maps, _)) => Some(pid),
        _ => None,
    }
}

pub fn proc_event_of(fs_name: &str, ino: Ino) -> Option<ProcEvent> {
    let h = HOSTNAME_INO.load();
    let v = VT_ACTIVE_INO.load();
    let b = fs_name.as_bytes();
    classify_proc_event(bytes_eq(b, b"sysfs"), bytes_eq(b, b"proc"), ino, h, v)
}

pub fn proc_event_gen(ns: &Vfs, ev: ProcEvent) -> u64 {
    match ev { ProcEvent::Mounts => ns.gen(), ProcEvent::Hostname => host_gen(), ProcEvent::VtActive => vt_active_gen() }
}

pub fn pid_of_dir(fs_name: &str, ino: Ino) -> Option<(u32, u32)> {
    if !bytes_eq(fs_name.as_bytes(), b"proc") { return None; }
    match dec(ino) {
        Some((pid, E::PidDir, gen)) => Some((pid, gen)),
        _ => None,
    }
}

fn fmt_mnt_opts(flags: u32) -> String {
    let mut s = String::from(if flags & vfs::MNT_RDONLY != 0 { "ro" } else { "rw" });
    if flags & vfs::MNT_NOSUID != 0 { s.push_str(",nosuid"); }
    if flags & vfs::MNT_NODEV != 0 { s.push_str(",nodev"); }
    if flags & vfs::MNT_NOEXEC != 0 { s.push_str(",noexec"); }
    if flags & vfs::MNT_NOATIME != 0 { s.push_str(",noatime"); }
    if flags & vfs::MNT_NODIRATIME != 0 { s.push_str(",nodiratime"); }
    if flags & vfs::MNT_RELATIME != 0 { s.push_str(",relatime"); }
    if flags & vfs::MNT_NOSYMFOLLOW != 0 { s.push_str(",nosymfollow"); }
    s
}

exec static NET_PATHS_CLASS: LockClass = LockClass::new("proc_sys_net");
exec static MAPS_CUR_CLASS: LockClass = LockClass::new("proc_maps_cur");
exec static MAP_NAMES_CLASS: LockClass = LockClass::new("proc_map_files");

const FILES: [(&str, E); 42] = [
    ("attr", E::AttrDir), ("autogroup", E::Autogroup), ("auxv", E::Auxv), ("cgroup", E::Cgroup), ("children", E::Children), ("clear_refs", E::ClearRefs), ("cmdline", E::Cmdline), ("comm", E::Comm), ("coredump_filter", E::CoredumpFilter), ("cwd", E::Cwd), ("environ", E::Environ), ("exe", E::Exe),
    ("fd", E::FdDir), ("fdinfo", E::FdInfoDir), ("io", E::Io), ("limits", E::Limits), ("map_files", E::MapFiles), ("maps", E::Maps), ("mem", E::Mem),
    ("gid_map", E::GidMap), ("mountinfo", E::Mountinfo), ("mounts", E::Mounts), ("ns", E::NsDir), ("numa_maps", E::NumaMaps), ("oom_score", E::OomScore), ("oom_score_adj", E::OomScoreAdj),
    ("pagemap", E::Pagemap), ("personality", E::Personality), ("root", E::Root), ("sched", E::Sched), ("schedstat", E::Schedstat), ("setgroups", E::Setgroups), ("smaps", E::Smaps), ("stat", E::Stat), ("statm", E::Statm),
    ("status", E::Status), ("syscall", E::Syscall), ("task", E::TaskDir), ("timens_offsets", E::TimensOffsets), ("timers", E::Timers), ("timerslack_ns", E::TimerslackNs), ("uid_map", E::UidMap),
];
const ATTR_FILES: [&str; 6] = ["current", "exec", "fscreate", "keycreate", "prev", "sockcreate"];
const NS: [&str; 10] = ["cgroup", "ipc", "mnt", "net", "pid", "pid_for_children", "time", "time_for_children", "user", "uts"];
const FLAT_NET: [&str; 33] = [
    "arp", "dev", "dev_mcast", "fib_trie", "fib_triestat", "icmp", "icmp6",
    "if_inet6", "igmp", "igmp6", "ip6_flowlabel", "ipv6_route", "mcfilter",
    "mcfilter6", "netstat", "pnp", "protocols", "raw", "raw6", "route",
    "rt_cache", "snmp", "snmp6", "sockstat", "sockstat6", "tcp", "tcp6",
    "udp", "udp6", "udplite", "udplite6", "unix", "xfrm_stat",
];

fn vma_format_anon_name(v: &crate::usermm::Vma) -> Option<String> {
    let Some(ref nm) = v.anon_name else { return None; };
    if v.special.is_some() || v.sysv.is_some() {
        return None;
    }
    let mut s = vfs::vops::string_with_capacity(nm.as_str().len().saturating_add(16));
    if let Some((ref f, _)) = v.file {
        if crate::usermm::is_anon_shmem_file(f) {
            s.push_str("[anon_shmem:");
            s.push_str(nm.as_str());
            s.push(']');
            return Some(s);
        }
        return None;
    }
    s.push_str("[anon:");
    s.push_str(nm.as_str());
    s.push(']');
    Some(s)
}

fn proc_usize_min(a: usize, b: usize) -> (r: usize)
    ensures
        r <= a,
        r <= b,
        r == a || r == b,
{
    if a < b { a } else { b }
}

fn proc_usize_max(a: usize, b: usize) -> (r: usize)
    ensures
        r >= a,
        r >= b,
        r == a || r == b,
{
    if a > b { a } else { b }
}

fn proc_u64_max(a: u64, b: u64) -> (r: u64)
    ensures
        r >= a && r >= b,
        r == a || r == b,
{
    if a > b { a } else { b }
}

fn proc_push_oct_u64(out: &mut String, v: u64, width: usize) {
    let mut rev: Vec<u8> = Vec::new();
    if v == 0 {
        rev.push(b'0');
    } else {
        let mut x = v;
        while x > 0
            decreases x,
        {
            rev.push(b'0' + (x % 8) as u8);
            x /= 8;
        }
    }
    let mut p = rev.len();
    while p < width
        decreases width - p,
    {
        out.push('0');
        p += 1;
    }
    let mut i = rev.len();
    while i > 0
        invariant i <= rev@.len(),
        decreases i,
    {
        i -= 1;
        out.push(rev[i] as char);
    }
}

fn proc_push_str_left(out: &mut String, s: &str, width: usize) {
    out.push_str(s);
    let mut p = s.len();
    while p < width
        decreases width - p,
    {
        out.push(' ');
        p += 1;
    }
}

fn proc_push_lim_left(out: &mut String, v: u64) {
    if v == u64::MAX {
        proc_push_str_left(out, "unlimited", 20);
    } else {
        let start = out.as_str().len();
        vfs::vops::push_dec_u64(out, v);
        let cur = out.as_str().len();
        let written = if cur >= start { cur - start } else { 0 };
        let mut p = written;
        while p < 20
            decreases 20 - p,
        {
            out.push(' ');
            p += 1;
        }
    }
}

fn proc_push_path2(rel: &str, name: &str) -> String {
    if rel.is_empty() {
        String::from(name)
    } else {
        let mut s = String::from(rel);
        s.push('/');
        s.push_str(name);
        s
    }
}

/// The memory lines of /proc/<pid>/status that are not in statm: kB, and pages for the last three.
struct StatusVm {
    stk: u64,
    exe: u64,
    lib: u64,
    pte: u64,
    anon: u64,
    file: u64,
    shmem: u64,
}

/// RssAnon, RssFile and RssShmem: every resident page is in exactly one.
/// `file` pages are in page-cache frames, `sh_file` of them shmem; `sh_anon`
/// shmem pages are in other frames.
fn split_rss(rss: u64, file: u64, sh_file: u64, sh_anon: u64) -> (r: (u64, u64, u64))
    ensures
        r.0 + r.1 + r.2 == rss,
        file <= rss && sh_file <= file && sh_anon <= rss - file ==> r.2 == sh_file + sh_anon && r.1 == file - sh_file,
{
    let f = if file < rss { file } else { rss };
    let sf = if sh_file < f { sh_file } else { f };
    let a = rss - f;
    let sa = if sh_anon < a { sh_anon } else { a };
    (a - sa, f - sf, sf + sa)
}

fn proc_str_contains_slash(s: &str) -> bool {
    let b = s.as_bytes();
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == b'/' { return true; }
        i += 1;
    }
    false
}

fn proc_rsplit_slash_parent(rel: &str) -> Option<String> {
    let b = rel.as_bytes();
    let blen = b.len();
    let mut i = blen;
    while i > 0
        invariant
            i <= blen,
            blen == b@.len(),
            blen <= usize::MAX,
        decreases i,
    {
        i -= 1;
        if b[i] == b'/' {
            return if i > 0 { vfs::vops::bytes_slice_to_utf8_string(&b[..i]).ok() } else { None };
        }
    }
    None
}

fn proc_flat_net_contains(rel: &str) -> bool {
    let mut i: usize = 0;
    while i < FLAT_NET.len()
        invariant 0 <= i <= FLAT_NET@.len(),
        decreases FLAT_NET@.len() - i,
    {
        if vfs::vops::str_eq(FLAT_NET[i], rel) { return true; }
        i += 1;
    }
    false
}

/// The entries Linux's tid_base_stuff lacks: /proc/<pid>/task/<tid>/ neither
/// lists nor looks them up.
fn proc_tgid_only(e: E) -> (r: bool)
    ensures
        r == (e == E::TaskDir || e == E::Autogroup || e == E::CoredumpFilter || e == E::MapFiles
            || e == E::TimensOffsets || e == E::TimerslackNs || e == E::Timers),
{
    match e {
        E::TaskDir | E::Autogroup | E::CoredumpFilter | E::MapFiles | E::TimensOffsets | E::TimerslackNs
            | E::Timers => true,
        _ => false,
    }
}

/// The entries only tid_base_stuff has: /proc/<pid>/task/<tid>/ lists and
/// looks them up, /proc/<pid>/ neither (CONFIG_PROC_CHILDREN's `children`).
fn proc_tid_only(e: E) -> (r: bool)
    ensures
        r == (e == E::Children),
{
    match e {
        E::Children => true,
        _ => false,
    }
}

/// The mode of a per-pid regular file, as fs/proc/base.c gives it.
fn proc_pid_file_mode(e: E, idx: u32) -> (m: u32)
    ensures
        e == E::ClearRefs ==> m == S_IFREG | 0o200,
        (e == E::Auxv || e == E::Personality || e == E::Environ || e == E::Io || e == E::Pagemap
            || e == E::Syscall) ==> m == S_IFREG | 0o400,
        e == E::Mem ==> m == S_IFREG | 0o600,
{
    match e {
        E::ClearRefs => S_IFREG | 0o200,
        E::Auxv | E::Personality | E::Environ | E::Io | E::Pagemap | E::Syscall => S_IFREG | 0o400,
        E::Mem => S_IFREG | 0o600,
        E::AttrFile => S_IFREG | if idx == 4 { 0o444 } else { 0o666 },
        E::OomScoreAdj | E::Comm | E::UidMap | E::GidMap | E::Setgroups | E::TimerslackNs | E::CoredumpFilter
            | E::TimensOffsets | E::Autogroup => S_IFREG | 0o644,
        _ => S_IFREG | 0o444,
    }
}

fn proc_lookup_files(name: &str, allow_task_dir: bool) -> Option<E> {
    let mut i: usize = 0;
    while i < FILES.len()
        invariant 0 <= i <= FILES@.len(),
        decreases FILES@.len() - i,
    {
        let (f, e) = FILES[i];
        if (allow_task_dir || !proc_tgid_only(e)) && !(allow_task_dir && proc_tid_only(e))
            && vfs::vops::str_eq(f, name)
        {
            return Some(e);
        }
        i += 1;
    }
    None
}

fn proc_lookup_ns(name: &str) -> Option<usize> {
    let mut i: usize = 0;
    while i < NS.len()
        invariant 0 <= i <= NS@.len(),
        decreases NS@.len() - i,
    {
        if vfs::vops::str_eq(NS[i], name) { return Some(i); }
        i += 1;
    }
    None
}

fn proc_lookup_attr(name: &str) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < ATTR_FILES@.len(),
{
    let mut i: usize = 0;
    while i < ATTR_FILES.len()
        invariant 0 <= i <= ATTR_FILES@.len(),
        decreases ATTR_FILES@.len() - i,
    {
        if vfs::vops::str_eq(ATTR_FILES[i], name) { return Some(i); }
        i += 1;
    }
    None
}

fn proc_attr(ino: Ino, mode: u32, nlink: u32, uid: u32, gid: u32, blksize: u32, t: u64) -> Attr {
    Attr {
        ino,
        mode,
        nlink,
        uid,
        gid,
        rdev: 0,
        size: 0,
        blocks: 0,
        blksize,
        atime: t,
        mtime: t,
        ctime: t,
    }
}

fn proc_hex_len(x: u64, min_w: usize) -> usize {
    let mut d: usize = 1;
    let mut v = x >> 4;
    while v != 0
        decreases v,
    {
        d = d.saturating_add(1);
        proof {
            let prev = v;
            assert(prev != 0 ==> (prev >> 4u64) < prev) by (bit_vector);
        }
        v >>= 4;
    }
    proc_usize_max(d, min_w)
}

fn proc_dec_len(n: u64) -> usize {
    let mut x = n;
    let mut c: usize = 1;
    while x >= 10
        decreases x,
    {
        x /= 10;
        c = c.saturating_add(1);
    }
    c
}

pub fn pid_gen(p: &Process) -> u32 {
    pid_gen_from_id(p.pidfd_id)
}

exec static MOUNTS_CACHE_CLASS: LockClass = LockClass::new("proc_mounts_cache");
exec static MOUNTS_TEXT_CACHE: SpinLock<Vec<(u64, u64, u64, u64, bool, Arc<Vec<u8>>)>> =
    SpinLock::new(&MOUNTS_CACHE_CLASS, Vec::new());

fn render_mounts_cached(vfs: &Vfs, is_mountinfo: bool) -> Arc<Vec<u8>> {
    let (k0, k1, k2, k3) = vfs.mounts_cache_key();
    // A chrooted reader's text is relative to its root: not shared.
    let reader_root = if crate::syscall_fs::CHROOT_ACTIVE.load_relaxed() {
        match crate::process::current_process() {
            Some(cp) => {
                let r = cp.fs.lock_irqsave().root;
                Some(r)
            }
            None => None,
        }
    } else {
        None
    };
    let chrooted = match reader_root { Some(r) => r != vfs.root(), None => false };
    if !chrooted {
        let g = MOUNTS_TEXT_CACHE.lock_irqsave();
        let gv = &*g;
        let mut ci: usize = 0;
        while ci < gv.len()
            invariant 0 <= ci <= gv@.len(),
            decreases gv@.len() - ci,
        {
            if gv[ci].0 == k0 && gv[ci].1 == k1 && gv[ci].2 == k2 && gv[ci].3 == k3 && gv[ci].4 == is_mountinfo {
                return Arc::clone(&gv[ci].5);
            }
            ci += 1;
        }
    }
    let mounts = vfs.mounts();
    let mut s = vfs::vops::string_with_capacity(mounts.len().saturating_mul(96));
    let mut mi: usize = 0;
    while mi < mounts.len()
        invariant 0 <= mi <= mounts@.len(),
        decreases mounts@.len() - mi,
    {
        let m = &mounts[mi];
        let mut opts = String::from(fmt_mnt_opts(m.flags));
        if let Some(co) = crate::cgroup::mount_opts_for(m.fstype, &m.target, &m.source) {
            opts.push(',');
            opts.push_str(&co);
        }
        if is_mountinfo {
            let mut prop = String::new();
            if m.shared_group != 0 {
                prop.push_str(" shared:");
                vfs::vops::push_dec_u64(&mut prop, m.shared_group as u64);
            }
            if m.master_group != 0 {
                prop.push_str(" master:");
                vfs::vops::push_dec_u64(&mut prop, m.master_group as u64);
            }
            if m.unbindable { prop.push_str(" unbindable"); }
            let sdev = (if vfs::vops::str_eq(m.fstype, "pidfs") { vfs::PIDFS_DEV } else { vfs::source_dev(&m.source, m.id) }) as u32;
            vfs::vops::push_dec_u64(&mut s, (m.id.saturating_add(1)) as u64); s.push(' ');
            vfs::vops::push_dec_u64(&mut s, m.parent_id as u64); s.push(' ');
            vfs::vops::push_dec_u64(&mut s, vfs::dev_major(sdev) as u64); s.push(':');
            vfs::vops::push_dec_u64(&mut s, vfs::dev_minor(sdev) as u64); s.push(' ');
            s.push_str(m.root_path.as_str()); s.push(' ');
            s.push_str(m.target.as_str()); s.push(' ');
            s.push_str(opts.as_str());
            s.push_str(prop.as_str());
            s.push_str(" - ");
            s.push_str(m.fstype); s.push(' ');
            s.push_str(m.source.as_str()); s.push(' ');
            s.push_str(opts.as_str()); s.push('\n');
        } else {
            s.push_str(m.source.as_str()); s.push(' ');
            s.push_str(m.target.as_str()); s.push(' ');
            s.push_str(m.fstype); s.push(' ');
            s.push_str(opts.as_str()); s.push_str(" 0 0\n");
        }
        mi += 1;
    }
    let arc = Arc::new(vfs::vops::vec_from_slice(s.as_str().as_bytes()));
    let (ck0, ck1, ck2, ck3) = vfs.mounts_cache_key();
    if !chrooted && ck0 == k0 && ck1 == k1 && ck2 == k2 && ck3 == k3 {
        let mut g = MOUNTS_TEXT_CACHE.lock_irqsave();
        let gv = &mut *g;
        let mut exists = false;
        let mut ci: usize = 0;
        while ci < gv.len()
            invariant 0 <= ci <= gv@.len(),
            decreases gv@.len() - ci,
        {
            if gv[ci].0 == k0 && gv[ci].1 == k1 && gv[ci].2 == k2 && gv[ci].3 == k3 && gv[ci].4 == is_mountinfo {
                gv[ci].5 = Arc::clone(&arc);
                exists = true;
                break;
            }
            ci += 1;
        }
        if !exists {
            if gv.len() >= 8 {
                let _ = gv.remove(0);
            }
            gv.push((k0, k1, k2, k3, is_mountinfo, Arc::clone(&arc)));
        }
    }
    arc
}

/// /proc/<pid>/map_files/<start>-<end> inodes: MAPF_BIT plus an id naming
/// (pid, start, end) in `MapFileNames`; MAPF_TGT_BIT marks the inode a link
/// resolves to when its file has no mount to point at (shared anonymous
/// memory's shmem file).
pub const MAPF_BIT: u64 = 1u64 << 59;
pub const MAPF_TGT_BIT: u64 = 1u64 << 58;
pub const MAPF_MAX: usize = 4096;

/// The map_files names handed out, as (id, pid, start, end). Bounded: past
/// MAPF_MAX the oldest goes, and its inode reads as gone (ENOENT).
pub struct MapFileNames {
    pub entries: Vec<(u64, u32, u64, u64)>,
    pub next: u64,
}

impl MapFileNames {
    pub open spec fn wf(&self) -> bool {
        self.entries@.len() <= MAPF_MAX
    }

    pub const fn new() -> (r: MapFileNames)
        ensures
            r.wf(),
            r.entries@.len() == 0,
    {
        MapFileNames { entries: Vec::new(), next: 1 }
    }

    /// The id naming (pid, start, end), given a new one if it has none.
    pub fn intern(&mut self, pid: u32, start: u64, end: u64) -> (id: u64)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            exists|i: int| 0 <= i < final(self).entries@.len() && (#[trigger] final(self).entries@[i]) == (id, pid, start, end),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
                self.wf(),
            decreases self.entries@.len() - i,
        {
            let e = self.entries[i];
            if e.1 == pid && e.2 == start && e.3 == end {
                proof {
                    assert(self.entries@[i as int] == (e.0, pid, start, end));
                }
                return e.0;
            }
            i += 1;
        }
        if self.entries.len() >= MAPF_MAX {
            self.entries.remove(0);
        }
        let id = self.next;
        self.next = if self.next < 0xffff_ffffu64 { self.next + 1 } else { 1 };
        self.entries.push((id, pid, start, end));
        proof {
            assert(self.entries@[self.entries@.len() - 1] == (id, pid, start, end));
        }
        id
    }

    /// The (pid, start, end) named by `id`, if it is still held.
    pub fn find(&self, id: u64) -> (r: Option<(u32, u64, u64)>)
        ensures
            r.is_some() ==> exists|i: int| 0 <= i < self.entries@.len()
                && (#[trigger] self.entries@[i]) == (id, r.unwrap().0, r.unwrap().1, r.unwrap().2),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0 <= i <= self.entries@.len(),
            decreases self.entries@.len() - i,
        {
            let e = self.entries[i];
            if e.0 == id {
                proof {
                    assert(self.entries@[i as int] == (id, e.1, e.2, e.3));
                }
                return Some((e.1, e.2, e.3));
            }
            i += 1;
        }
        None
    }
}

pub struct MapFileNamesInv;

impl sync::spin::LockInv<MapFileNames> for MapFileNamesInv {
    open spec fn inv(t: &MapFileNames) -> bool {
        t.wf()
    }
}

pub struct ProcFs {
    sb_id: usize,
    base: Arc<SynthFs>,
    ns: Arc<Vfs>,
    pid_ns: Arc<crate::nsproxy::PidNs>,
    sys_ino: Ino,
    sys_net_ino: Ino,
    proc_net_ino: Ino,
    net_paths: SpinLock<(BTreeMap<String, Ino>, BTreeMap<Ino, String>, u64)>,
    maps_cursor: SpinLock<(u64, u64, u64, u64, bool)>,
    map_names: SpinLock<MapFileNames, MapFileNamesInv>,
}

impl ProcFs {
    pub fn new(base: Arc<SynthFs>, ns: Arc<Vfs>, pid_ns: Arc<crate::nsproxy::PidNs>) -> ProcFs {
        let sys_ino = match base.lookup(base.root(), "sys") { Ok(v) => v, Err(_) => 0 };
        let sys_net_ino = if sys_ino != 0 {
            match base.lookup(sys_ino, "net") { Ok(v) => v, Err(_) => 0 }
        } else {
            0
        };
        let proc_net_ino = match base.lookup(base.root(), "net") { Ok(v) => v, Err(_) => 0 };
        ProcFs {
            sb_id: vfs::alloc_sb_id(),
            base,
            ns,
            pid_ns,
            sys_ino,
            sys_net_ino,
            proc_net_ino,
            net_paths: SpinLock::new(&NET_PATHS_CLASS, (BTreeMap::new(), BTreeMap::new(), 1)),
            maps_cursor: SpinLock::new(&MAPS_CUR_CLASS, (0, 0, 0, 0, false)),
            map_names: SpinLock::new_inv(&MAP_NAMES_CLASS, MapFileNames::new()),
        }
    }

    fn dec_sysnet(&self, ino: Ino) -> Option<String> {
        if ino != 0 && ino == self.sys_net_ino { return Some(String::new()); }
        if ino & NET_SYS_BIT == 0 || ino & DYN != 0 { return None; }
        self.net_paths.lock_irqsave().1.get(&ino).cloned()
    }

    fn intern_sysnet(&self, rel: &str) -> Ino {
        if rel.is_empty() && self.sys_net_ino != 0 { return self.sys_net_ino; }
        let mut gg = self.net_paths.lock_irqsave();
        let g = gg.borrow_mut();
        let rel_key = String::from(rel);
        if let Some(&ino) = g.0.get(&rel_key) { return ino; }
        let id = g.2;
        g.2 = id.saturating_add(1);
        let ino = NET_SYS_BIT | id;
        g.0.insert(rel_key.clone(), ino);
        g.1.insert(ino, rel_key);
        ino
    }

    fn sysnet_parent(&self, rel: &str) -> Ino {
        if rel.is_empty() { return self.sys_ino; }
        match proc_rsplit_slash_parent(rel) {
            Some(ref p) => self.intern_sysnet(p.as_str()),
            None => self.sys_net_ino,
        }
    }

    fn dec_pn(&self, ino: Ino) -> Option<String> {
        if ino != 0 && ino == self.proc_net_ino { return Some(String::new()); }
        if ino & NET_PROC_BIT == 0 || ino & DYN != 0 { return None; }
        let gg = self.net_paths.lock_irqsave();
        let g = gg.borrow();
        match g.1.get(&ino) {
            Some(s) => {
                let bs = s.as_str().as_bytes();
                if bs.len() >= 3 && vfs::vops::bytes_starts_with(bs, b"pn:") {
                    vfs::vops::bytes_slice_to_utf8_string(&bs[3..]).ok()
                } else {
                    None
                }
            }
            None => None,
        }
    }

    fn intern_pn(&self, rel: &str) -> Ino {
        if rel.is_empty() && self.proc_net_ino != 0 { return self.proc_net_ino; }
        let mut k = String::from("pn:");
        k.push_str(rel);
        let mut gg = self.net_paths.lock_irqsave();
        let g = gg.borrow_mut();
        if let Some(&ino) = g.0.get(&k) { return ino; }
        let id = g.2;
        g.2 = id.saturating_add(1);
        let ino = NET_PROC_BIT | id;
        g.0.insert(k.clone(), ino);
        g.1.insert(ino, k);
        ino
    }

    /// The inode of /proc/<pid>/map_files/<start>-<end>.
    fn mapf_ino(&self, pid: u32, start: u64, end: u64) -> (ino: Ino)
        ensures
            (ino & MAPF_BIT) != 0,
            (ino & MAPF_TGT_BIT) == 0,
            (ino & DYN) == 0,
    {
        let mut g = self.map_names.lock_irqsave_inv();
        let id = g.borrow_mut().intern(pid, start, end);
        g.unlock();
        let ino = MAPF_BIT | (id & 0xffff_ffffu64);
        proof {
            assert(((1u64 << 59) | (id & 0xffff_ffffu64)) & (1u64 << 59) != 0u64) by (bit_vector);
            assert(((1u64 << 59) | (id & 0xffff_ffffu64)) & (1u64 << 58) == 0u64) by (bit_vector);
            assert(((1u64 << 59) | (id & 0xffff_ffffu64)) & (1u64 << 62) == 0u64) by (bit_vector);
        }
        ino
    }

    /// For a map_files inode: the process, the file mapped at exactly
    /// [start, end), whether the mapping may be written, the pid, and
    /// whether this is the link's target rather than the link.
    fn mapf_target(&self, ino: Ino) -> (r: Result<(Arc<Process>, Arc<crate::usermm::FileRef>, bool, u32, bool), i32>)
        ensures
            r.is_ok() ==> (ino & MAPF_BIT) != 0 && (ino & DYN) == 0,
            r.is_ok() ==> r.unwrap().4 == ((ino & MAPF_TGT_BIT) != 0),
    {
        if ino & MAPF_BIT == 0 || ino & DYN != 0 {
            return Err(ENOENT);
        }
        let id = ino & 0xffff_ffffu64;
        let g = self.map_names.lock_irqsave_inv();
        let named = g.borrow().find(id);
        g.unlock();
        let Some((pid, start, end)) = named else { return Err(ENOENT) };
        let p = self.proc_of(pid)?;
        let mm = p.mm.lock_irqsave().clone();
        let found = {
            let mg = mm.lock();
            match mg.vmas.get(&start) {
                Some(v) => {
                    if v.end == end {
                        match &v.file {
                            Some((f, _)) => Some((f.clone(), v.may_write || (v.prot & 2u32) != 0)),
                            None => None,
                        }
                    } else {
                        None
                    }
                }
                None => None,
            }
        };
        let Some((f, wr)) = found else { return Err(ENOENT) };
        Ok((p, f, wr, pid, ino & MAPF_TGT_BIT != 0))
    }

    fn procnet_entry(&self, rel: &str, net: &crate::net::ns::NetNs) -> Option<(bool, Vec<String>)> {
        if vfs::vops::str_eq(rel, "") {
            let mut v: Vec<String> = Vec::new();
            let mut i: usize = 0;
            while i < FLAT_NET.len()
                invariant 0 <= i <= FLAT_NET@.len(),
                decreases FLAT_NET@.len() - i,
            {
                v.push(String::from(FLAT_NET[i]));
                i += 1;
            }
            v.push(String::from("dev_snmp6"));
            v.push(String::from("ipconfig"));
            v.push(String::from("stat"));
            v.push(String::from("vlan"));
            Some((true, v))
        } else if vfs::vops::str_eq(rel, "dev_snmp6") {
            let all = net.all();
            let mut v: Vec<String> = Vec::new();
            let mut i: usize = 0;
            while i < all.len()
                invariant 0 <= i <= all@.len(),
                decreases all@.len() - i,
            {
                if all[i].mtu.load() >= 1280 {
                    v.push(all[i].name());
                }
                i += 1;
            }
            Some((true, v))
        } else if vfs::vops::str_eq(rel, "ipconfig") {
            let mut v = Vec::new();
            v.push(String::from("ntp_servers"));
            Some((true, v))
        } else if vfs::vops::str_eq(rel, "stat") {
            let mut v = Vec::new();
            v.push(String::from("rt_cache"));
            Some((true, v))
        } else if vfs::vops::str_eq(rel, "vlan") {
            let mut v = Vec::new();
            v.push(String::from("config"));
            Some((true, v))
        } else if vfs::vops::str_eq(rel, "ipconfig/ntp_servers")
            || vfs::vops::str_eq(rel, "stat/rt_cache")
            || vfs::vops::str_eq(rel, "vlan/config")
        {
            Some((false, Vec::new()))
        } else if vfs::vops::str_starts_with(rel, "dev_snmp6/") {
            let rb = rel.as_bytes();
            let has_dev = if rb.len() >= 10 {
                if let Ok(dev_s) = vfs::vops::bytes_slice_to_utf8_string(&rb[10..]) {
                    let dev = dev_s.as_str();
                    if !proc_str_contains_slash(dev) {
                        match net.by_exact_name(dev) {
                            Some(i) => i.mtu.load() >= 1280,
                            None => false,
                        }
                    } else {
                        false
                    }
                } else {
                    false
                }
            } else {
                false
            };
            if has_dev { Some((false, Vec::new())) } else { None }
        } else if proc_flat_net_contains(rel) {
            Some((false, Vec::new()))
        } else {
            None
        }
    }

    fn proc_of(&self, pid: u32) -> Result<Arc<Process>, i32> {
        match process::find_process(pid) {
            Some(p) => Ok(p),
            None => Err(ENOENT),
        }
    }

    fn proc_of_or_tid(&self, pid: u32) -> Result<Arc<Process>, i32> {
        if let Some(p) = process::find_process(pid) {
            return Ok(p);
        }
        let tids = process::TIDS.lock_irqsave();
        match tids.get(&pid) {
            Some(t) => Ok(t.process.clone()),
            None => Err(ENOENT),
        }
    }

    fn vfs_of(&self, p: &Process) -> Arc<Vfs> {
        if p.ns_is_init_mnt.load_relaxed() {
            return self.ns.clone();
        }
        let g = p.ns.lock_irqsave();
        match g.mnt {
            Some(ref m) => m.vfs.clone(),
            None => self.ns.clone(),
        }
    }

    fn state(p: &Process, tid: u32) -> char {
        if p.zombie.load() { return 'Z'; }
        let target = if tid != 0 { tid } else { p.pid };
        let thsg = p.threads.lock_irqsave();
        let ths = thsg.borrow();
        let tlen = ths.len();
        let mut chosen: Option<usize> = None;
        let mut ti: usize = 0;
        while ti < tlen
            invariant
                0 <= ti <= tlen,
                tlen == ths@.len(),
                chosen.is_some() ==> chosen.unwrap() < tlen,
            decreases tlen - ti,
        {
            if ths[ti].tid == target {
                chosen = Some(ti);
                break;
            }
            ti += 1;
        }
        let idx = match chosen {
            Some(i) => Some(i),
            None => if tlen == 0 { None } else { Some(0) },
        };
        // A thread in a ptrace stop is 't'; a group stop is 'T', except for a
        // traced thread its tracer resumed from its group-stop trap.
        match idx {
            Some(i) => {
                if ths[i].ptrace_stopped.load() { return 't'; }
                if p.stopped.load()
                    && !(ths[i].ptracer_pid.load_relaxed() != 0
                        && ths[i].gstop_trapped_seq.load() == p.gstop_seq.load())
                {
                    return 'T';
                }
            }
            None => {
                if p.stopped.load() { return 'T'; }
            }
        }
        let running = match idx {
            Some(i) => {
                let opt_task = ths[i].task_get();
                match opt_task {
                    Some(k) => k.state.load() == crate::sched::RUNNING,
                    None => false,
                }
            }
            None => false,
        };
        let killable = match idx {
            Some(i) => ths[i].killable_wait.load(),
            None => false,
        };
        // task_state_index(): TASK_KILLABLE includes TASK_UNINTERRUPTIBLE, so 'D'.
        if running { 'R' } else if killable { 'D' } else { 'S' }
    }

    fn cpu_ns(p: &Process) -> u64 { p.cpu_ns() }

    /// (vsize, rss, start_stack) and (start_code, end_code, start_data,
    /// end_data, start_brk), read under one hold of the mm lock.
    fn vm(p: &Process) -> ((u64, u64, u64), (u64, u64, u64, u64, u64)) {
        let mm = p.mm.lock_irqsave().clone();
        let g = mm.lock();
        let mut vsz: u64 = 0;
        let mut fallback_stack: u64 = 0;
        #[cfg(verus_keep_ghost)]
        {
            let vkeys = vfs::vops::btree_keys(&g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                invariant 0 <= vki <= vkeys@.len(),
                decreases vkeys@.len() - vki,
            {
                if let Some(v) = g.vmas.get(&vkeys[vki]) {
                    vsz = vsz.wrapping_add(v.end.wrapping_sub(v.start));
                    if v.grows_down {
                        fallback_stack = v.end.saturating_sub(16);
                    }
                }
                vki += 1;
            }
        }
        #[cfg(not(verus_keep_ghost))]
        {
            for v in g.vmas.values() {
                vsz = vsz.wrapping_add(v.end.wrapping_sub(v.start));
                if v.grows_down {
                    fallback_stack = v.end.saturating_sub(16);
                }
            }
        }
        let start_stack = if g.start_stack != 0 { g.start_stack } else { fallback_stack };
        ((vsz, g.resident_pages() as u64, start_stack),
         (g.start_code, g.end_code, g.start_data, g.end_data, g.brk_start))
    }

    fn content(&self, pid: u32, e: E, idx: u32) -> Result<Vec<u8>, i32> {
        let p = self.proc_of_or_tid(pid)?;
        let ppid = match p.parent_proc() {
            Some(x) => x.pid,
            None => 0,
        };
        let comm = if idx != 0 {
            let th = process::TIDS.lock_irqsave().get(&idx).cloned();
            match th {
                Some(t) => t.comm.lock_irqsave().clone(),
                None => p.comm.lock_irqsave().clone(),
            }
        } else {
            p.comm.lock_irqsave().clone()
        };
        let nthreads = proc_usize_max(p.threads.lock_irqsave().len(), 1);
        Ok(match e {
            E::Stat => {
                let has_mm = !p.zombie.load();
                let ((vsz, rss, start_stack), (sc, ec, sd, ed, sb)) =
                    if has_mm { Self::vm(&p) } else { ((0, 0, 0), (0, 0, 0, 0, 0)) };
                let start = p.start_ns / 10_000_000;
                let tty_nr = p.ctty.load();
                let nice = p.nice.load();
                let prio64 = 20i64 + (nice as i64);
                let prio = if prio64 > i32::MAX as i64 { i32::MAX } else if prio64 < i32::MIN as i64 { i32::MIN } else { prio64 as i32 };
                let target_id = if idx != 0 { idx } else { pid };
                let vpid = self.pid_ns.vpid_of(target_id);
                let vppid = self.pid_ns.vpid_of(ppid);
                let vpgid = self.pid_ns.vpid_of(p.pgid.load());
                let vsid = self.pid_ns.vpid_of(p.sid.load());
                let cpu_hz = Self::cpu_ns(&p) / 10_000_000;
                let cutime_hz = p.cutime_ns.load() / 10_000_000;
                // 52 fields; the addresses take most of it
                let mut s = vfs::vops::string_with_capacity(512);
                vfs::vops::push_dec_u64(&mut s, vpid as u64);
                s.push_str(" (");
                let cb = comm.as_str().as_bytes();
                let mut nul_end: usize = 0;
                while nul_end < cb.len() && cb[nul_end] != 0u8
                    invariant 0 <= nul_end <= cb@.len(),
                    decreases cb@.len() - nul_end,
                {
                    nul_end += 1;
                }
                if let Ok(clean_comm) = vfs::vops::bytes_slice_to_utf8_string(&cb[..nul_end]) {
                    s.push_str(clean_comm.as_str());
                }
                s.push_str(") ");
                s.push(Self::state(&p, idx));
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, vppid as u64);
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, vpgid as u64);
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, vsid as u64);
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, tty_nr as u64);
                s.push_str(" -1 4194560 0 0 0 0 ");
                vfs::vops::push_dec_u64(&mut s, cpu_hz);
                s.push_str(" 0 ");
                vfs::vops::push_dec_u64(&mut s, cutime_hz);
                s.push_str(" 0 ");
                vfs::vops::push_dec_i64(&mut s, prio as i64);
                s.push(' ');
                vfs::vops::push_dec_i64(&mut s, nice as i64);
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, nthreads as u64);
                s.push_str(" 0 ");
                vfs::vops::push_dec_u64(&mut s, start);
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, vsz);
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, rss);
                s.push_str(" 18446744073709551615 ");
                // do_task_stat(): the mm's addresses only to a reader that may
                // ptrace the task (code bounds read 1 to others), 0 with no mm
                let permitted = proc_ptrace_read_ok(&p).is_ok();
                vfs::vops::push_dec_u64(&mut s, if !has_mm { 0 } else if !permitted { 1 } else { sc });
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, if !has_mm { 0 } else if !permitted { 1 } else { ec });
                s.push(' ');
                vfs::vops::push_dec_u64(&mut s, if has_mm && permitted { start_stack } else { 0 });
                s.push_str(" 0 0 0 0 0 0 0 0 0 17 0 0 0 0 0 0");
                if has_mm && permitted {
                    let mm_words: [u64; 7] = [
                        sd, ed, sb,
                        p.arg_start.load_relaxed(), p.arg_end.load_relaxed(),
                        p.env_start.load_relaxed(), p.env_end.load_relaxed(),
                    ];
                    let mut wi: usize = 0;
                    while wi < 7
                        decreases 7 - wi,
                    {
                        s.push(' ');
                        vfs::vops::push_dec_u64(&mut s, mm_words[wi]);
                        wi += 1;
                    }
                } else {
                    s.push_str(" 0 0 0 0 0 0 0");
                }
                s.push_str(" 0\n");
                vfs::vops::string_into_bytes(s)
            }
            E::Status => {
                let zombie = p.zombie.load();
                let mut vm = StatusVm { stk: 0, exe: 0, lib: 0, pte: 0, anon: 0, file: 0, shmem: 0 };
                let (vsz, rss, lck, data_kb, swap_pages) = if zombie {
                    (0, 0, 0, 0, 0)
                } else {
                    let mm = p.mm.lock_irqsave().clone();
                    let g = mm.lock();
                    let mut vsz: u64 = 0;
                    let mut data: u64 = 0;
                    let mut text: u64 = 0;
                    // resident shmem pages, in frames counted as file pages and in others
                    let mut sh_file: u64 = 0;
                    let mut sh_anon: u64 = 0;
                    let vkeys = vfs::vops::btree_keys(&g.vmas);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        invariant 0 <= vki <= vkeys@.len(),
                        decreases vkeys@.len() - vki,
                    {
                        if let Some(v) = g.vmas.get(&vkeys[vki]) {
                            let span = v.end.saturating_sub(v.start);
                            vsz = vsz.wrapping_add(span);
                            if !v.grows_down && !v.shared && (v.prot & 2) != 0 {
                                data = data.wrapping_add(span);
                            }
                            if v.grows_down {
                                vm.stk = vm.stk.saturating_add(span / 1024);
                            }
                            if v.prot & 4 != 0 && v.file.is_some() {
                                text = text.saturating_add(span);
                            }
                            let shmem = match &v.file {
                                Some((f, _)) => {
                                    let n = f.fs.name();
                                    // "shmem": shared anonymous and System V memory (`shm_file`)
                                    vfs::vops::str_eq(n, "shmem") || vfs::vops::str_eq(n, "tmpfs") || vfs::vops::str_eq(n, "memfd")
                                }
                                None => v.shared && v.special.is_none(),
                            };
                            if shmem {
                                let mut keys: vfs::vops::PagedVec<u64> = vfs::vops::PagedVec::new();
                                g.pages.collect_keys_in_range(v.start, v.end, &mut keys);
                                let mut ki: usize = 0;
                                while ki < keys.len()
                                    decreases keys.count() - ki,
                                {
                                    let Some(&va) = keys.get(ki) else { break };
                                    ki += 1;
                                    if let Some(fr) = g.pages.get(&va) {
                                        if fr.is_file_backed() {
                                            sh_file = sh_file.saturating_add(1);
                                        } else if v.shared {
                                            sh_anon = sh_anon.saturating_add(1);
                                        }
                                    }
                                }
                            }
                        }
                        vki += 1;
                    }
                    let (anon, file, shm) = split_rss(
                        g.resident_pages() as u64,
                        (g.file_mapped_pages as u64).saturating_add(g.ro_run_pages as u64),
                        sh_file,
                        sh_anon,
                    );
                    vm.anon = anon;
                    vm.file = file;
                    vm.shmem = shm;
                    vm.exe = (g.end_code.saturating_add(4095) & !4095).saturating_sub(g.start_code & !4095) / 1024;
                    vm.lib = (text / 1024).saturating_sub(vm.exe);
                    vm.pte = (g.pt.tables as u64).saturating_mul(4);
                    (vsz, g.resident_pages() as u64, g.locked_pages() as u64, data / 1024, g.swap_pages.len() as u64)
                };
                let (blk, pnd) = {
                    let thsg = p.threads.lock_irqsave();
                    let ths = thsg.borrow();
                    if ths.is_empty() { (0u64, 0u64) } else { (ths[0].sigmask.load(), ths[0].pending.load()) }
                };
                let (ign, cgt) = {
                    let h = p.sighand.lock_irqsave().clone();
                    let a = h.lock_irqsave();
                    let mut ign = 0u64;
                    let mut cgt = 0u64;
                    let mut s: usize = 1;
                    while s < 65
                        invariant 1 <= s <= 65,
                        decreases 65 - s,
                    {
                        match a[s].sa_handler {
                            0 => {}
                            1 => { ign |= 1u64 << (s - 1); }
                            _ => { cgt |= 1u64 << (s - 1); }
                        }
                        s += 1;
                    }
                    (ign, cgt)
                };
                // /proc/<pid>/task/<tid>/status: that thread's own credentials.
                let cr = if idx != 0 {
                    match process::find_thread(idx) {
                        Some(th) => {
                            let own = if th.process.pid == pid { *th.own_cred.lock_irqsave() } else { None };
                            crate::perm::pick_cred(own, p.cred())
                        }
                        None => p.cred(),
                    }
                } else {
                    p.cred()
                };
                let st = match Self::state(&p, idx) {
                    'R' => "R (running)",
                    'Z' => "Z (zombie)",
                    'T' => "T (stopped)",
                    't' => "t (tracing stop)",
                    'D' => "D (disk sleep)",
                    _ => "S (sleeping)",
                };
                let files = p.files.lock_irqsave().clone();
                let fds = files.fds_len();
                let (cap_amb, no_new_privs, thp_off) = {
                    let g = p.prctl.lock_irqsave();
                    // PR_SET_THP_DISABLE without "except advised"
                    let off = match g.get(&41) { Some(&v) => v == 1, None => false };
                    let ca = match g.get(&47) { Some(&v) => v, None => 0 };
                    let nnp = match g.get(&38) { Some(&v) => v, None => 0 };
                    (ca, nnp, off)
                };
                // the thread's own (the leader's for /proc/PID/status)
                let (seccomp_mode, seccomp_filters) = match crate::process::find_thread(if idx != 0 { idx } else { pid }) {
                    Some(st) => (st.seccomp_mode.load(), st.seccomp_filters.lock_irqsave().len()),
                    None => (0, 0),
                };
                let vtgid = self.pid_ns.vpid_of(pid);
                let vpid = self.pid_ns.vpid_of(if idx != 0 { idx } else { pid });
                let vppid = self.pid_ns.vpid_of(ppid);
                let hwm = proc_u64_max(p.maxrss_kb.load(), rss.saturating_mul(4));
                let target_tid = if idx != 0 { idx } else { pid };
                let tpid = match process::find_thread(target_tid) {
                    Some(th) => th.ptracer_pid.load(),
                    None => 0,
                };
                let vtpid = if tpid != 0 { self.pid_ns.vpid_of(tpid) } else { 0 };
                let umask = p.fs.lock_irqsave().umask;
                let mut s = String::new();
                s.push_str("Name:\t"); s.push_str(comm.as_str());
                s.push_str("\nUmask:\t"); proc_push_oct_u64(&mut s, umask as u64, 4);
                s.push_str("\nState:\t"); s.push_str(st);
                s.push_str("\nTgid:\t"); vfs::vops::push_dec_u64(&mut s, vtgid as u64);
                s.push_str("\nNgid:\t0\nPid:\t"); vfs::vops::push_dec_u64(&mut s, vpid as u64);
                s.push_str("\nPPid:\t"); vfs::vops::push_dec_u64(&mut s, vppid as u64);
                s.push_str("\nTracerPid:\t"); vfs::vops::push_dec_u64(&mut s, vtpid as u64);
                s.push_str("\nUid:\t"); vfs::vops::push_dec_u64(&mut s, cr.uid as u64);
                s.push('\t'); vfs::vops::push_dec_u64(&mut s, cr.euid as u64);
                s.push('\t'); vfs::vops::push_dec_u64(&mut s, cr.suid as u64);
                s.push('\t'); vfs::vops::push_dec_u64(&mut s, cr.fsuid as u64);
                s.push_str("\nGid:\t"); vfs::vops::push_dec_u64(&mut s, cr.gid as u64);
                s.push('\t'); vfs::vops::push_dec_u64(&mut s, cr.egid as u64);
                s.push('\t'); vfs::vops::push_dec_u64(&mut s, cr.sgid as u64);
                s.push('\t'); vfs::vops::push_dec_u64(&mut s, cr.fsgid as u64);
                s.push_str("\nFDSize:\t"); vfs::vops::push_dec_u64(&mut s, proc_usize_max(fds, 64) as u64);
                s.push_str("\nGroups:\t");
                let ng = if cr.ngroups <= cr.groups.len() { cr.ngroups } else { cr.groups.len() };
                let mut gi: usize = 0;
                while gi < ng
                    invariant 0 <= gi <= ng <= cr.groups@.len(),
                    decreases ng - gi,
                {
                    if gi > 0 { s.push(' '); }
                    vfs::vops::push_dec_u64(&mut s, cr.groups[gi] as u64);
                    gi += 1;
                }
                // task_state(): a trailing space after the groups, then each id in
                // every pid namespace from the reader's down to the task's own.
                s.push(' ');
                let mut ns_chain: Vec<Arc<crate::nsproxy::PidNs>> = Vec::new();
                {
                    let mut cur = p.ns.lock_irqsave().pid.clone();
                    loop
                        decreases cur.level,
                    {
                        ns_chain.push(cur.clone());
                        if cur.id == self.pid_ns.id || cur.id == 0 {
                            break;
                        }
                        match cur.parent.clone() {
                            Some(par) if par.level < cur.level => cur = par,
                            _ => break,
                        }
                    }
                }
                // unshare(CLONE_NEWPID) moves only the children: no number there yet
                let mut inner: usize = 0;
                while inner < ns_chain.len() && ns_chain[inner].vpid_of(target_tid) == 0
                    invariant
                        inner <= ns_chain@.len(),
                    decreases ns_chain@.len() - inner,
                {
                    inner += 1;
                }
                let ns_ids: [u32; 4] = [pid, target_tid, p.pgid.load(), p.sid.load()];
                let ns_labels: [&str; 4] = ["\nNStgid:", "\nNSpid:", "\nNSpgid:", "\nNSsid:"];
                let mut nk: usize = 0;
                while nk < 4usize
                    invariant
                        inner <= ns_chain@.len(),
                    decreases 4usize - nk,
                {
                    s.push_str(ns_labels[nk]);
                    let mut ci = ns_chain.len();
                    while ci > inner
                        invariant
                            inner <= ci <= ns_chain@.len(),
                            nk < 4usize,
                        decreases ci,
                    {
                        ci -= 1;
                        s.push('\t');
                        vfs::vops::push_dec_u64(&mut s, ns_chain[ci].vpid_of(ns_ids[nk]) as u64);
                    }
                    nk += 1;
                }
                s.push_str("\nKthread:\t0");
                // Linux prints none of these once the memory is gone.
                if !zombie {
                    let rows: [(&str, u64); 16] = [
                        ("\nVmPeak:\t", vsz / 1024),
                        ("\nVmSize:\t", vsz / 1024),
                        ("\nVmLck:\t", lck.saturating_mul(4)),
                        ("\nVmPin:\t", 0),
                        ("\nVmHWM:\t", hwm),
                        ("\nVmRSS:\t", rss.saturating_mul(4)),
                        ("\nRssAnon:\t", vm.anon.saturating_mul(4)),
                        ("\nRssFile:\t", vm.file.saturating_mul(4)),
                        ("\nRssShmem:\t", vm.shmem.saturating_mul(4)),
                        ("\nVmData:\t", data_kb),
                        ("\nVmStk:\t", vm.stk),
                        ("\nVmExe:\t", vm.exe),
                        ("\nVmLib:\t", vm.lib),
                        ("\nVmPTE:\t", vm.pte),
                        ("\nVmSwap:\t", swap_pages.saturating_mul(4)),
                        ("\nHugetlbPages:\t", 0),
                    ];
                    let mut ri: usize = 0;
                    while ri < 16
                        invariant 0 <= ri <= 16,
                        decreases 16 - ri,
                    {
                        s.push_str(rows[ri].0);
                        vfs::vops::push_dec_u64_padded(&mut s, rows[ri].1, 8, ' ');
                        s.push_str(" kB");
                        ri += 1;
                    }
                    s.push_str("\nCoreDumping:\t0\nTHP_enabled:\t");
                    s.push_str(if thp_off { "0" } else { "1" });
                    s.push_str("\nuntag_mask:\t0xffffffffffffff");
                }
                s.push_str("\nThreads:\t"); vfs::vops::push_dec_u64(&mut s, nthreads as u64);
                s.push_str("\nSigQ:\t0/7788\nSigPnd:\t"); vfs::vops::push_hex_u64_padded(&mut s, pnd, 16, false);
                s.push_str("\nShdPnd:\t"); vfs::vops::push_hex_u64_padded(&mut s, p.pending.load(), 16, false);
                s.push_str("\nSigBlk:\t"); vfs::vops::push_hex_u64_padded(&mut s, blk, 16, false);
                s.push_str("\nSigIgn:\t"); vfs::vops::push_hex_u64_padded(&mut s, ign, 16, false);
                s.push_str("\nSigCgt:\t"); vfs::vops::push_hex_u64_padded(&mut s, cgt, 16, false);
                s.push_str("\nCapInh:\t"); vfs::vops::push_hex_u64_padded(&mut s, cr.cap_inh, 16, false);
                s.push_str("\nCapPrm:\t"); vfs::vops::push_hex_u64_padded(&mut s, cr.cap_prm, 16, false);
                s.push_str("\nCapEff:\t"); vfs::vops::push_hex_u64_padded(&mut s, cr.cap_eff, 16, false);
                s.push_str("\nCapBnd:\t"); vfs::vops::push_hex_u64_padded(&mut s, cr.cap_bnd, 16, false);
                s.push_str("\nCapAmb:\t"); vfs::vops::push_hex_u64_padded(&mut s, cap_amb, 16, false);
                s.push_str("\nNoNewPrivs:\t"); vfs::vops::push_dec_u64(&mut s, no_new_privs);
                s.push_str("\nSeccomp:\t"); vfs::vops::push_dec_u64(&mut s, seccomp_mode as u64);
                s.push_str("\nSeccomp_filters:\t"); vfs::vops::push_dec_u64(&mut s, seccomp_filters as u64);
                s.push_str("\nCpus_allowed:\t"); vfs::vops::push_hex_u64(&mut s, crate::smp::online_mask());
                s.push_str("\nCpus_allowed_list:\t0-"); vfs::vops::push_dec_u64(&mut s, (crate::smp::possible().saturating_sub(1)) as u64);
                s.push_str("\nMems_allowed:\t1\nMems_allowed_list:\t0");
                let (vcsw, nvcsw) = if idx != 0 {
                    let th_opt = process::TIDS.lock_irqsave().get(&idx).cloned();
                    match th_opt.and_then(|t| crate::sched::task_sched_stats(t.task_id.load())) {
                        Some(st) => (st.4, st.5),
                        None => (p.nvcsw.load_relaxed(), p.nivcsw.load_relaxed()),
                    }
                } else {
                    (p.nvcsw.load_relaxed(), p.nivcsw.load_relaxed())
                };
                s.push_str("\nvoluntary_ctxt_switches:\t");
                vfs::vops::push_dec_u64(&mut s, vcsw);
                s.push_str("\nnonvoluntary_ctxt_switches:\t");
                vfs::vops::push_dec_u64(&mut s, nvcsw);
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Statm => {
                let mm = p.mm.lock_irqsave().clone();
                let g = mm.lock();
                let mut vsz = 0u64;
                let res = g.resident_pages() as u64;
                let fp = g.file_mapped_pages as u64;
                let sh = if fp < res { fp } else { res };
                let mut text = 0u64;
                let mut data = 0u64;
                #[cfg(verus_keep_ghost)]
                {
                    let vkeys = vfs::vops::btree_keys(&g.vmas);
                    let mut vki: usize = 0;
                    while vki < vkeys.len()
                        invariant 0 <= vki <= vkeys@.len(),
                        decreases vkeys@.len() - vki,
                    {
                        if let Some(v) = g.vmas.get(&vkeys[vki]) {
                            let span = v.end.saturating_sub(v.start);
                            vsz = vsz.wrapping_add(span);
                            let npages = span / 4096;
                            if v.prot & 4 != 0 && v.file.is_some() {
                                text = text.saturating_add(npages);
                            } else {
                                data = data.saturating_add(npages);
                            }
                        }
                        vki += 1;
                    }
                }
                #[cfg(not(verus_keep_ghost))]
                {
                    for v in g.vmas.values() {
                        let span = v.end.saturating_sub(v.start);
                        vsz = vsz.wrapping_add(span);
                        let npages = span / 4096;
                        if v.prot & 4 != 0 && v.file.is_some() {
                            text = text.saturating_add(npages);
                        } else {
                            data = data.saturating_add(npages);
                        }
                    }
                }
                let mut s = String::new();
                vfs::vops::push_dec_u64(&mut s, vsz / 4096); s.push(' ');
                vfs::vops::push_dec_u64(&mut s, res); s.push(' ');
                vfs::vops::push_dec_u64(&mut s, sh); s.push(' ');
                vfs::vops::push_dec_u64(&mut s, text); s.push_str(" 0 ");
                vfs::vops::push_dec_u64(&mut s, data); s.push_str(" 0\n");
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Cmdline => {
                let a_start = p.arg_start.load_relaxed();
                let a_end = p.arg_end.load_relaxed();
                if !p.zombie.load() && a_start != 0 && a_end > a_start {
                    let span_u64 = a_end - a_start;
                    let len = if span_u64 > 4096u64 { 4096usize } else { span_u64 as usize };
                    let mut buf = vfs::vops::vec_zeroed(len);
                    let mm = p.mm.lock_irqsave().clone();
                    let ok = {
                        let mut g = mm.lock();
                        g.read_bytes(a_start, buf.as_mut_slice()).is_ok()
                    };
                    if ok && !buf.is_empty() {
                        // Match Linux get_mm_cmdline(): trim redundant trailing NUL padding
                        // (e.g. Android Zygote setArgV0 overwriting argv[0] in place).
                        let mut end_len = buf.len();
                        while end_len > 1 && buf[end_len - 1] == 0u8 && buf[end_len - 2] == 0u8
                            invariant 1 <= end_len <= buf@.len(),
                            decreases end_len,
                        {
                            end_len -= 1;
                        }
                        if end_len == 1 && buf[0] == 0u8 {
                            p.cmdline.lock_irqsave().clone()
                        } else {
                            buf.truncate(end_len);
                            buf
                        }
                    } else {
                        p.cmdline.lock_irqsave().clone()
                    }
                } else {
                    p.cmdline.lock_irqsave().clone()
                }
            }
            E::Comm => {
                let mut s = comm;
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Environ => {
                proc_ptrace_read_ok(&p)?;
                // environ_read(): the bytes from env_start to env_end in the
                // task's memory; nothing before exec set them
                let e_start = p.env_start.load_relaxed();
                let e_end = p.env_end.load_relaxed();
                if p.zombie.load() || e_start == 0 || e_end <= e_start {
                    Vec::new()
                } else {
                    let span = e_end - e_start;
                    let len = if span > PROC_ENVIRON_MAX { PROC_ENVIRON_MAX as usize } else { span as usize };
                    let mut buf = vfs::vops::vec_zeroed(len);
                    let mm = p.mm.lock_irqsave().clone();
                    let ok = {
                        let mut g = mm.lock();
                        g.read_bytes(e_start, buf.as_mut_slice()).is_ok()
                    };
                    if ok { buf } else { Vec::new() }
                }
            }
            E::Auxv => {
                // proc_pid_auxv(): mm_access(PTRACE_MODE_READ_FSCREDS), then
                // mm->saved_auxv through its first AT_NULL pair
                proc_ptrace_read_ok(&p)?;
                if p.zombie.load() {
                    Vec::new()
                } else {
                    let mm = p.mm.lock_irqsave().clone();
                    let words = mm.lock().saved_auxv.clone();
                    proc_auxv_bytes(&words)
                }
            }
            E::Personality => {
                // proc_pid_personality(): "%08x\n" under lock_trace()
                proc_lock_trace_ok(&p)?;
                let mut s = String::new();
                vfs::vops::push_hex_u64_padded(&mut s, p.personality.load() as u64, 8, false);
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::ClearRefs => {
                // proc_clear_refs_operations has no read
                return Err(EINVAL);
            }
            E::Children => {
                // children_seq_show(): "<pid> " for each child of the thread,
                // oldest first, zombies included. Levia keeps children per
                // process, so the leader's file lists them all and the other
                // threads' files are empty; Linux lists a child under the
                // thread that forked it.
                let mut s = String::new();
                if idx == p.pid {
                    let kids = p.children.lock_irqsave().clone();
                    let mut ci: usize = 0;
                    while ci < kids.len()
                        invariant 0 <= ci <= kids@.len(),
                        decreases kids@.len() - ci,
                    {
                        let v = self.pid_ns.vpid_of(kids[ci].pid);
                        if v != 0 {
                            vfs::vops::push_dec_u64(&mut s, v as u64);
                            s.push(' ');
                        }
                        ci += 1;
                    }
                }
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Timers => {
                // show_timer(), CONFIG_CHECKPOINT_RESTORE: each POSIX timer of
                // the process, newest first (posix_timers is an hlist each new
                // timer is added at the head of).
                // (seq, id, signo, value, notify, tid, clock), copied under the lock
                let rows: Vec<(u64, i32, u32, u64, i32, u32, u32)> = {
                    let g = p.timers.lock_irqsave();
                    let keys = vfs::vops::btree_keys(&*g);
                    let mut out: Vec<(u64, i32, u32, u64, i32, u32, u32)> = Vec::new();
                    let mut ki: usize = 0;
                    while ki < keys.len()
                        invariant 0 <= ki <= keys@.len(),
                        decreases keys@.len() - ki,
                    {
                        if let Some(tm) = g.get(&keys[ki]) {
                            out.push((tm.seq, keys[ki], tm.signo, tm.value, tm.notify, tm.tid, tm.clock));
                        }
                        ki += 1;
                    }
                    out
                };
                let mut s = String::new();
                // seq values are distinct: each round lists the newest timer
                // older than the one before.
                let mut below: u64 = u64::MAX;
                let mut round: usize = 0;
                while round < rows.len()
                    invariant 0 <= round <= rows@.len(),
                    decreases rows@.len() - round,
                {
                    let mut best: usize = rows.len();
                    let mut j: usize = 0;
                    while j < rows.len()
                        invariant
                            0 <= j <= rows@.len(),
                            best <= rows@.len(),
                        decreases rows@.len() - j,
                    {
                        if rows[j].0 < below && (best == rows.len() || rows[j].0 > rows[best].0) {
                            best = j;
                        }
                        j += 1;
                    }
                    if best >= rows.len() {
                        break;
                    }
                    let (seq, id, signo, value, notify, tid, clock) = rows[best];
                    // si_signo and it_clock are ints: a SIGEV_NONE timer keeps
                    // the signal number it was given, and CPU clocks are negative.
                    #[verifier::truncate]
                    let signo_i = signo as i32;
                    // process_cpu_timer_create() and thread_cpu_timer_create()
                    // store PROCESS_CLOCK (-6) and THREAD_CLOCK (-2) for
                    // CLOCK_PROCESS_CPUTIME_ID and CLOCK_THREAD_CPUTIME_ID.
                    #[verifier::truncate]
                    let clock_raw = clock as i32;
                    let clock_i: i32 = if clock == 2 { -6 } else if clock == 3 { -2 } else { clock_raw };
                    below = seq;
                    round += 1;
                    s.push_str("ID: ");
                    vfs::vops::push_dec_i64(&mut s, id as i64);
                    s.push_str("\nsignal: ");
                    vfs::vops::push_dec_i64(&mut s, signo_i as i64);
                    s.push('/');
                    vfs::vops::push_hex_u64_padded(&mut s, value, 16, false);
                    s.push_str("\nnotify: ");
                    let base = notify & !4i32;
                    s.push_str(if base == 1 { "none" } else if base == 2 { "thread" } else { "signal" });
                    s.push_str(if (notify & 4i32) != 0 { "/tid." } else { "/pid." });
                    let who = if (notify & 4i32) != 0 { tid } else { p.pid };
                    vfs::vops::push_dec_u64(&mut s, self.pid_ns.vpid_of(who) as u64);
                    s.push_str("\nClockID: ");
                    vfs::vops::push_dec_i64(&mut s, clock_i as i64);
                    s.push('\n');
                }
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::NumaMaps => {
                proc_ptrace_read_ok(&p)?;
                vfs::vops::vec_from_slice(crate::numa_mm::format_numa_maps(p.pid).as_str().as_bytes())
            }
            E::Syscall => {
                proc_ptrace_read_ok(&p)?;
                let target_tid = if idx != 0 { idx } else { p.pid };
                let th_opt = process::TIDS.lock_irqsave().get(&target_tid).cloned();
                let mut s = String::new();
                match th_opt {
                    Some(th) => fmt_task_syscall(&mut s, &th),
                    None => s.push_str("-1 0x0 0x0\n"),
                }
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Maps | E::Smaps => Vec::new(),
            E::Mounts => {
                let arc = render_mounts_cached(&self.vfs_of(&p), false);
                vfs::vops::vec_from_slice(arc.as_slice())
            }
            E::Mountinfo => {
                let arc = render_mounts_cached(&self.vfs_of(&p), true);
                vfs::vops::vec_from_slice(arc.as_slice())
            }
            E::Autogroup => {
                let s = crate::sched::proc_sched_autogroup_read(&p);
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Cgroup => {
                let s = crate::cgroup::proc_cgroup(pid, idx);
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::OomScore => {
                let mut s = String::new();
                vfs::vops::push_dec_i64(&mut s, crate::usermm::process_oom_score(p.pid) as i64);
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::OomScoreAdj => {
                let mut s = String::new();
                vfs::vops::push_dec_i64(&mut s, p.oom_score_adj.load() as i64);
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::UidMap | E::GidMap => {
                let u = p.ns.lock_irqsave().user.clone();
                let s = crate::nsproxy::show_map(&u, e == E::GidMap);
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Setgroups => {
                let u = p.ns.lock_irqsave().user.clone();
                let txt: &[u8] = if u.setgroups_allowed.load() { b"allow\n" } else { b"deny\n" };
                vfs::vops::vec_from_slice(txt)
            }
            E::Io => {
                proc_ptrace_read_ok(&p)?;
                let mut rc = p.rchar.load_relaxed();
                let mut wc = p.wchar.load_relaxed();
                let mut sc = p.syscr.load_relaxed();
                let mut sw = p.syscw.load_relaxed();
                {
                    let thsg = p.threads.lock_irqsave();
                    let ths = thsg.borrow();
                    let mut ti: usize = 0;
                    while ti < ths.len()
                        invariant
                            0 <= ti <= ths@.len(),
                        decreases ths@.len() - ti,
                    {
                        rc = rc.saturating_add(ths[ti].rchar.load_relaxed());
                        wc = wc.saturating_add(ths[ti].wchar.load_relaxed());
                        sc = sc.saturating_add(ths[ti].syscr.load_relaxed());
                        sw = sw.saturating_add(ths[ti].syscw.load_relaxed());
                        ti += 1;
                    }
                }
                let mut s = String::from("rchar: ");
                vfs::vops::push_dec_u64(&mut s, rc);
                s.push_str("\nwchar: ");
                vfs::vops::push_dec_u64(&mut s, wc);
                s.push_str("\nsyscr: ");
                vfs::vops::push_dec_u64(&mut s, sc);
                s.push_str("\nsyscw: ");
                vfs::vops::push_dec_u64(&mut s, sw);
                s.push_str("\nread_bytes: ");
                vfs::vops::push_dec_u64(&mut s, p.read_bytes.load_relaxed());
                s.push_str("\nwrite_bytes: ");
                vfs::vops::push_dec_u64(&mut s, p.write_bytes.load_relaxed());
                s.push_str("\ncancelled_write_bytes: 0\n");
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Sched | E::Schedstat => {
                let task_id = if idx != 0 {
                    process::TIDS.lock_irqsave().get(&idx).map(|t| t.task_id.load()).unwrap_or(0)
                } else {
                    let thsg = p.threads.lock_irqsave();
                    let ths = thsg.borrow();
                    if ths.is_empty() { 0 } else { ths[0].task_id.load() }
                };
                let (rt_ns, wait_ns, sleep_ns, sw, nvcsw, nivcsw, mig, waker_pid, blk_pc) =
                    crate::sched::task_sched_stats(task_id).unwrap_or((
                        Self::cpu_ns(&p),
                        0,
                        0,
                        p.nvcsw.load_relaxed().saturating_add(p.nivcsw.load_relaxed()),
                        p.nvcsw.load_relaxed(),
                        p.nivcsw.load_relaxed(),
                        0,
                        0,
                        0,
                    ));
                let mut s = String::new();
                if e == E::Schedstat {
                    vfs::vops::push_dec_u64(&mut s, rt_ns);
                    s.push(' ');
                    vfs::vops::push_dec_u64(&mut s, wait_ns);
                    s.push(' ');
                    vfs::vops::push_dec_u64(&mut s, sw);
                    s.push('\n');
                } else {
                    s.push_str(comm.as_str());
                    s.push_str(" (");
                    vfs::vops::push_dec_u64(&mut s, if idx != 0 { idx } else { pid } as u64);
                    s.push_str(", #threads: ");
                    vfs::vops::push_dec_u64(&mut s, nthreads as u64);
                    s.push_str(")\n-------------------------------------------------------------------\nse.sum_exec_runtime\t:\t");
                    vfs::vops::push_dec_u64(&mut s, rt_ns);
                    s.push_str("\nse.wait_sum\t:\t");
                    vfs::vops::push_dec_u64(&mut s, wait_ns);
                    s.push_str("\nse.sleep_sum\t:\t");
                    vfs::vops::push_dec_u64(&mut s, sleep_ns);
                    s.push_str("\nse.nr_migrations\t:\t");
                    vfs::vops::push_dec_u64(&mut s, mig);
                    s.push_str("\nnr_switches\t:\t");
                    vfs::vops::push_dec_u64(&mut s, sw);
                    s.push_str("\nnr_voluntary_switches\t:\t");
                    vfs::vops::push_dec_u64(&mut s, nvcsw);
                    s.push_str("\nnr_involuntary_switches\t:\t");
                    vfs::vops::push_dec_u64(&mut s, nivcsw);
                    s.push_str("\nlast_waker_pid\t:\t");
                    vfs::vops::push_dec_u64(&mut s, waker_pid as u64);
                    s.push_str("\nlast_blocked_pc\t:\t0x");
                    vfs::vops::push_hex_u64(&mut s, blk_pc);
                    if let Some((ua, ue, umin, umax, cur_cpu, adpf_b)) = crate::sched::task_pelt_stats(task_id) {
                        s.push_str("\nse.avg.util_avg\t:\t");
                        vfs::vops::push_dec_u64(&mut s, ua as u64);
                        s.push_str("\nse.avg.util_est\t:\t");
                        vfs::vops::push_dec_u64(&mut s, ue as u64);
                        s.push_str("\nuclamp.min\t:\t");
                        vfs::vops::push_dec_u64(&mut s, umin as u64);
                        s.push_str("\nuclamp.max\t:\t");
                        vfs::vops::push_dec_u64(&mut s, umax as u64);
                        s.push_str("\ncpu\t:\t");
                        vfs::vops::push_dec_u64(&mut s, cur_cpu as u64);
                        s.push_str("\nadpf.boost_min\t:\t");
                        vfs::vops::push_dec_u64(&mut s, adpf_b as u64);
                    }
                    s.push('\n');
                }
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::Limits => {
                let rl = *p.rlimits.lock_irqsave();
                // proc_pid_limits(): "%-25s %-20s %-20s %-10s\n" for each of the
                // RLIM_NLIMITS limits; a limit without a unit ends after the hard limit.
                let names: [&str; 16] = [
                    "Max cpu time", "Max file size", "Max data size", "Max stack size",
                    "Max core file size", "Max resident set", "Max processes", "Max open files",
                    "Max locked memory", "Max address space", "Max file locks", "Max pending signals",
                    "Max msgqueue size", "Max nice priority", "Max realtime priority", "Max realtime timeout",
                ];
                let units: [&str; 16] = [
                    "seconds", "bytes", "bytes", "bytes", "bytes", "bytes", "processes", "files",
                    "bytes", "bytes", "locks", "signals", "bytes", "", "", "us",
                ];
                let mut s = String::from("Limit                     Soft Limit           Hard Limit           Units     \n");
                let mut li: usize = 0;
                while li < 16usize
                    invariant
                        0 <= li <= 16usize,
                    decreases 16usize - li,
                {
                    proc_push_str_left(&mut s, names[li], 25);
                    s.push(' ');
                    proc_push_lim_left(&mut s, rl[li][0]);
                    s.push(' ');
                    proc_push_lim_left(&mut s, rl[li][1]);
                    s.push(' ');
                    if units[li].len() > 0 {
                        proc_push_str_left(&mut s, units[li], 10);
                    }
                    s.push('\n');
                    li += 1;
                }
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::FdInfo => {
                proc_ptrace_read_ok(&p)?;
                let (f, cloexec) = {
                    let files = p.files.lock_irqsave().clone();
                    match files.get_entry(idx as usize) {
                        Some(slot) => (slot.file, slot.cloexec),
                        None => return Err(ENOENT),
                    }
                };
                let pos = f.off.load_relaxed();
                let mut flags = f.flags.load();
                if cloexec { flags |= process::O_CLOEXEC; }
                let (mnt_id, ino, extra) = match &f.kind {
                    Kind::Inode { ns, loc, .. } | Kind::Chr { ns, loc, .. } => {
                        let ino = match ns.stat(*loc) { Ok(a) => a.ino, Err(_) => loc.ino };
                        (loc.mnt.saturating_add(1), ino, String::new())
                    }
                    Kind::PipeRead(x) | Kind::PipeWrite(x) | Kind::PipeRW(x) => (0, x.ino, String::new()),
                    Kind::Socket(sk) => (0, crate::net::socket_inode(sk.0.common().cookie), String::new()),
                    Kind::Anon(a) => {
                        let ino = if let Some(pf) = a.as_pidfd() {
                            pf.pidfd_id
                        } else {
                            a.anon_id() & 0xffff_ffff
                        };
                        let ex = if let Some(pf) = a.as_pidfd() {
                            if process::tid_exists(pf.pid) {
                                // pidfd_show_fdinfo(): the pid in this procfs's pid
                                // namespace (0 if not visible), then in each pid
                                // namespace below it down to the task's own.
                                let vpid = self.pid_ns.vpid_of(pf.pid);
                                let mut s = String::from("Pid:\t");
                                vfs::vops::push_dec_u64(&mut s, vpid as u64);
                                s.push_str("\nNSpid:\t");
                                vfs::vops::push_dec_u64(&mut s, vpid as u64);
                                if vpid != 0 {
                                    let mut below: Vec<Arc<crate::nsproxy::PidNs>> = Vec::new();
                                    let mut cur = pf.pid_ns.clone();
                                    loop
                                        decreases cur.level,
                                    {
                                        if cur.id == self.pid_ns.id || cur.id == 0 {
                                            break;
                                        }
                                        below.push(cur.clone());
                                        match cur.parent.clone() {
                                            Some(par) if par.level < cur.level => cur = par,
                                            _ => break,
                                        }
                                    }
                                    let mut bi = below.len();
                                    while bi > 0
                                        invariant bi <= below@.len(),
                                        decreases bi,
                                    {
                                        bi -= 1;
                                        // unshare(CLONE_NEWPID) moves only the children: the
                                        // task has no number in that innermost namespace.
                                        let v = below[bi].vpid_of(pf.pid);
                                        if v != 0 {
                                            s.push('\t');
                                            vfs::vops::push_dec_u64(&mut s, v as u64);
                                        }
                                    }
                                }
                                s.push('\n');
                                s
                            } else {
                                String::from("Pid:\t-1\nNSpid:\t-1\n")
                            }
                        } else if let Some(ino_fd) = a.as_inotify() {
                            ino_fd.fdinfo()
                        } else {
                            String::new()
                        };
                        (0, ino, ex)
                    }
                };
                let mut s = String::from("pos:\t");
                vfs::vops::push_dec_u64(&mut s, pos);
                s.push_str("\nflags:\t0");
                proc_push_oct_u64(&mut s, flags as u64, 1);
                s.push_str("\nmnt_id:\t");
                vfs::vops::push_dec_u64(&mut s, mnt_id as u64);
                s.push_str("\nino:\t");
                vfs::vops::push_dec_u64(&mut s, ino);
                s.push('\n');
                s.push_str(extra.as_str());
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::TimerslackNs => {
                let val = {
                    let g = p.prctl.lock_irqsave();
                    match g.get(&29) { Some(&v) => v, None => 50_000 }
                };
                let mut s = String::new();
                vfs::vops::push_dec_u64(&mut s, val);
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::CoredumpFilter => {
                let val = {
                    let g = p.prctl.lock_irqsave();
                    match g.get(&0x10003) { Some(&v) => v, None => 0x33 }
                };
                let mut s = String::new();
                vfs::vops::push_hex_u64_padded(&mut s, val, 8, false);
                s.push('\n');
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::TimensOffsets => {
                let s = crate::nsproxy::show_timens_offsets(&p);
                vfs::vops::vec_from_slice(s.as_str().as_bytes())
            }
            E::AttrFile => {
                if (idx as usize) >= ATTR_FILES.len() { return Err(ENOENT); }
                let Some(s) = crate::selinux::proc_attr_read(pid, ATTR_FILES[idx as usize]) else {
                    return Err(ENOENT);
                };
                if s.is_empty() {
                    Vec::new()
                } else {
                    let mut v = vfs::vops::vec_from_slice(s.as_str().as_bytes());
                    v.push(0);
                    v
                }
            }
            _ => return Err(EINVAL),
        })
    }

    fn link(&self, pid: u32, e: E, idx: u32) -> Result<String, i32> {
        let p = self.proc_of(pid)?;
        match e {
            E::Exe => { proc_ptrace_read_ok(&p)?; Ok(p.exe.lock_irqsave().clone()) }
            E::Cwd => {
                proc_ptrace_read_ok(&p)?;
                let l = p.fs.lock_irqsave().cwd;
                let vf = self.vfs_of(&p);
                match vf.path_of(l) {
                    Ok(s) => Ok(s),
                    Err(e) => {
                        // A cwd removed while in use: the path it had, as d_path
                        // shows it, with " (deleted)".
                        let ns_id = vf.id();
                        let fid = vf.fs_id(l);
                        let g = crate::syscall_fs::DEAD_NAMES.lock_irqsave_inv();
                        let rec = g.borrow().find_path(ns_id, fid, l.ino);
                        g.unlock();
                        match rec {
                            Some(mut s) => {
                                s.push_str(" (deleted)");
                                Ok(s)
                            }
                            None => Err(e),
                        }
                    }
                }
            }
            E::Root => { proc_ptrace_read_ok(&p)?; let l = p.fs.lock_irqsave().root; self.vfs_of(&p).path_of(l) }
            E::Fd => {
                proc_ptrace_read_ok(&p)?;
                let files = p.files.lock_irqsave().clone();
                let f = files.get_fd(idx as i32)?;
                match &f.kind {
                    Kind::Inode { ns, loc, .. } | Kind::Chr { ns, loc, .. } => match ns.path_of(*loc) {
                        Ok(s) => Ok(s),
                        Err(_) => {
                            // Removed while open: the path it had when removed,
                            // else the path it was opened by, with " (deleted)"
                            // once its last link is gone. A record is only for an
                            // inode with no links left: a file that still has one
                            // can only match a record left by an earlier inode
                            // with the same number.
                            let ns_id = ns.id();
                            let fid = ns.fs_id(*loc);
                            let linked_file = match ns.stat(*loc) {
                                Ok(a) => (a.mode & 0o170000) != 0o040000 && a.nlink > 0,
                                Err(_) => false,
                            };
                            if linked_file {
                                // A file that still has a link, whose name a
                                // rename moved after it was opened: where renames
                                // took that name, as d_path follows the dentry.
                                // Other links, and files opened later, keep the
                                // names they were opened by.
                                if let Some(op) = &f.path {
                                    let g = crate::syscall_fs::MOVED_NAMES.lock_irqsave_inv();
                                    let moved = g.borrow().find_to(ns_id, fid, loc.ino, op.as_str(), f.file_id);
                                    g.unlock();
                                    if let Some(mp) = moved {
                                        return Ok(mp);
                                    }
                                }
                            }
                            let rec = if linked_file {
                                None
                            } else {
                                let g = crate::syscall_fs::DEAD_NAMES.lock_irqsave_inv();
                                let r = g.borrow().find_path(ns_id, fid, loc.ino);
                                g.unlock();
                                r
                            };
                            match rec {
                                Some(mut s) => {
                                    s.push_str(" (deleted)");
                                    Ok(s)
                                }
                                None => match f.path.clone() {
                                    Some(mut p) => {
                                        let unlinked = match ns.stat(*loc) {
                                            Ok(a) => a.nlink == 0,
                                            Err(_) => false,
                                        };
                                        if unlinked && !vfs::vops::str_ends_with(p.as_str(), " (deleted)") {
                                            p.push_str(" (deleted)");
                                        }
                                        Ok(p)
                                    }
                                    None => Err(ENOENT),
                                },
                            }
                        }
                    },
                    Kind::PipeRead(x) | Kind::PipeWrite(x) | Kind::PipeRW(x) => {
                        let mut s = String::from("pipe:[");
                        vfs::vops::push_dec_u64(&mut s, x.ino);
                        s.push(']');
                        Ok(s)
                    }
                    Kind::Socket(sk) => {
                        let mut s = String::from("socket:[");
                        vfs::vops::push_dec_u64(&mut s, crate::net::socket_inode(sk.0.common().cookie));
                        s.push(']');
                        Ok(s)
                    }
                    Kind::Anon(a) => {
                        let mut s = String::from("anon_inode:");
                        s.push_str(a.name());
                        Ok(s)
                    }
                }
            }
            E::Ns => {
                proc_ptrace_read_ok(&p)?;
                if (idx as usize) >= NS.len() { return Err(ENOENT); }
                let k = NS[idx as usize];
                let disp = if vfs::vops::str_eq(k, "time_for_children") { "time" } else { k };
                let mut s = String::from(disp);
                s.push_str(":[");
                vfs::vops::push_dec_u64(&mut s, crate::nsproxy::inum(k, Self::ns_id(&p, k)) as u64);
                s.push(']');
                Ok(s)
            }
            _ => Err(EINVAL),
        }
    }

    /// The id of the process's namespace of this kind (0: the initial one).
    fn ns_id(p: &Process, kind: &str) -> u32 {
        crate::nsproxy::proc_ns_id(p, kind)
    }

    fn is_dir(e: E) -> bool {
        match e {
            E::PidDir | E::FdDir | E::FdInfoDir | E::TaskDir | E::Task | E::MapFiles | E::NsDir | E::AttrDir => true,
            _ => false,
        }
    }
    fn is_link(e: E) -> bool {
        match e {
            E::Exe | E::Cwd | E::Root | E::Fd | E::Ns => true,
            _ => false,
        }
    }
}

/// "<start>-<end>" in hex without leading zeros, as dname_to_vma_addr()
/// reads a map_files name.
fn parse_map_files_name(b: &[u8]) -> (r: Option<(u64, u64)>)
    ensures
        r.is_some() ==> b@.len() >= 3,
{
    let mut vals: [u64; 2] = [0, 0];
    let mut part: usize = 0;
    let mut digits: usize = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            part <= 1,
            digits <= 16,
            i >= digits,
            part == 1 ==> i >= digits + 2,
        decreases b@.len() - i,
    {
        let c = b[i];
        if c == b'-' {
            if part == 1 || digits == 0 {
                return None;
            }
            part = 1;
            digits = 0;
        } else {
            let d: u64 = if c >= b'0' && c <= b'9' {
                (c - b'0') as u64
            } else if c >= b'a' && c <= b'f' {
                (c - b'a') as u64 + 10
            } else if c >= b'A' && c <= b'F' {
                (c - b'A') as u64 + 10
            } else {
                return None;
            };
            if digits == 1 && vals[part] == 0 {
                return None;
            }
            if digits >= 16 {
                return None;
            }
            if vals[part] > 0x0fff_ffff_ffff_ffffu64 {
                return None;
            }
            vals[part] = vals[part] * 16 + d;
            digits += 1;
        }
        i += 1;
    }
    if part != 1 || digits == 0 {
        return None;
    }
    Some((vals[0], vals[1]))
}

/// proc_pid_syscall(): the call `th` sleeps in, with all six arguments, or -1
/// when it sleeps outside a system call (a page fault); "running" on a CPU.
/// The registers are the ones its kernel entry saved.
fn fmt_task_syscall(s: &mut String, th: &Arc<process::Thread>) {
    let me = match process::current_thread() {
        Some(c) => c.tid == th.tid,
        None => false,
    };
    let task = match th.task_get() {
        Some(t) if t.stack_base() != 0 => t,
        _ => {
            s.push_str("-1 0x0 0x0\n");
            return;
        }
    };
    let mut r = uapi::PtRegs::default();
    if me || !task.on_cpu.load() {
        let frame = task.user_frame();
        crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs { frame, out: &mut r });
    }
    let nr = r.syscallno;
    if !me && task.on_cpu.load() {
        s.push_str("running\n");
        return;
    }
    if nr < 0 {
        s.push_str("-1");
    } else {
        vfs::vops::push_dec_u64(s, nr as u64);
        s.push_str(" 0x"); vfs::vops::push_hex_u64(s, r.orig_x0);
        let mut i: usize = 1;
        while i < 6
            decreases 6 - i,
        {
            s.push_str(" 0x"); vfs::vops::push_hex_u64(s, r.user_regs.regs[i]);
            i += 1;
        }
    }
    s.push_str(" 0x"); vfs::vops::push_hex_u64(s, r.user_regs.sp);
    s.push_str(" 0x"); vfs::vops::push_hex_u64(s, r.user_regs.pc);
    s.push('\n');
}

fn proc_ptrace_read_ok(p: &Arc<Process>) -> Result<(), i32> {
    let Some(me) = process::current_process() else {
        return Err(ESRCH);
    };
    if me.pid == p.pid {
        return Ok(());
    }
    crate::ptrace::ptrace_may_access_mode(
        &me,
        p,
        crate::perm::PTRACE_MODE_READ | crate::perm::PTRACE_MODE_FSCREDS,
    )
}

/// lock_trace(): PTRACE_MODE_ATTACH_FSCREDS, EPERM when refused.
fn proc_lock_trace_ok(p: &Arc<Process>) -> (r: Result<(), i32>)
    ensures
        r.is_err() ==> (r.unwrap_err() == EPERM || r.unwrap_err() == ESRCH),
{
    let Some(me) = process::current_process() else {
        return Err(ESRCH);
    };
    if me.pid == p.pid {
        return Ok(());
    }
    match crate::ptrace::ptrace_may_access_mode(
        &me,
        p,
        crate::perm::PTRACE_MODE_ATTACH | crate::perm::PTRACE_MODE_FSCREDS,
    ) {
        Ok(()) => Ok(()),
        Err(_) => Err(EPERM),
    }
}

/// The most of an environment /proc/<pid>/environ reads in one go.
const PROC_ENVIRON_MAX: u64 = 0x20_0000;

/// /proc/<pid>/auxv: the saved vector's (type, value) pairs through the first
/// AT_NULL type, as proc_pid_auxv(); a vector with none shows one AT_NULL pair.
fn proc_auxv_bytes(words: &Vec<u64>) -> (out: Vec<u8>)
    ensures
        out@.len() >= 16,
        out@.len() % 16 == 0,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    let mut ended = false;
    while i + 1 < words.len() && !ended
        invariant
            i % 2 == 0,
            out@.len() == 8 * i,
            i <= words@.len(),
            ended ==> i >= 2,
        decreases words@.len() - i,
    {
        let key = words[i];
        vfs::vops::vec_extend_from_slice(&mut out, &vfs::vops::u64_to_le(key));
        vfs::vops::vec_extend_from_slice(&mut out, &vfs::vops::u64_to_le(words[i + 1]));
        if key == 0 {
            ended = true;
        }
        i += 2;
    }
    if !ended {
        vfs::vops::vec_extend_from_slice(&mut out, &vfs::vops::u64_to_le(0));
        vfs::vops::vec_extend_from_slice(&mut out, &vfs::vops::u64_to_le(0));
    }
    proof {
        assert(out@.len() == 8 * i || out@.len() == 8 * i + 16);
        assert(out@.len() % 16 == 0) by (nonlinear_arith)
            requires
                out@.len() == 8 * i || out@.len() == 8 * i + 16,
                i % 2 == 0;
    }
    out
}

/// clear_refs_write(): at most 12 bytes, read as a C string, stripped of
/// white space and parsed by kstrtoint(); types 1 to 5 are known.
fn clear_refs_type(b: &[u8]) -> (r: Result<u32, i32>)
    ensures
        r.is_ok() ==> (1 <= r.unwrap() && r.unwrap() <= 5),
        r.is_err() ==> (r.unwrap_err() == EINVAL || r.unwrap_err() == ERANGE),
{
    let n = if b.len() > 12 { 12 } else { b.len() };
    let mut end: usize = 0;
    while end < n && b[end] != 0u8
        invariant end <= n, n <= b@.len(),
        decreases n - end,
    {
        end += 1;
    }
    let mut lo: usize = 0;
    while lo < end && (b[lo] == b' ' || (b[lo] >= 9u8 && b[lo] <= 13u8))
        invariant lo <= end, end <= b@.len(),
        decreases end - lo,
    {
        lo += 1;
    }
    let mut hi: usize = end;
    while hi > lo && (b[hi - 1] == b' ' || (b[hi - 1] >= 9u8 && b[hi - 1] <= 13u8))
        invariant lo <= hi, hi <= end, end <= b@.len(),
        decreases hi - lo,
    {
        hi -= 1;
    }
    let mut i = lo;
    let mut neg = false;
    if i < hi && (b[i] == b'+' || b[i] == b'-') {
        neg = b[i] == b'-';
        i += 1;
    }
    if i >= hi {
        return Err(EINVAL);
    }
    let mut mag: u64 = 0;
    let mut big = false;
    while i < hi
        invariant i <= hi, hi <= b@.len(), mag <= 10_000_000_000_009u64,
        decreases hi - i,
    {
        let c = b[i];
        if c < b'0' || c > b'9' {
            return Err(EINVAL);
        }
        if mag > 1_000_000_000_000u64 {
            big = true;
        } else {
            mag = mag * 10 + (c - b'0') as u64;
        }
        i += 1;
    }
    if big || (neg && mag > 2_147_483_648u64) || (!neg && mag > 2_147_483_647u64) {
        return Err(ERANGE);
    }
    if neg || mag < 1 || mag > 5 {
        return Err(EINVAL);
    }
    Ok(mag as u32)
}

pub(crate) fn check_open_perm(fs_name: &str, ino: Ino) -> Result<(), i32> {
    if !vfs::vops::str_eq(fs_name, "proc") {
        return Ok(());
    }
    let Some((pid, e, _)) = dec(ino) else {
        return Ok(());
    };
    let restricted = matches!(
        e,
        E::Maps
            | E::Smaps
            | E::Pagemap
            | E::Environ
            | E::Syscall
            | E::FdInfo
            | E::NumaMaps
            | E::Io
            | E::Mem
            | E::FdDir
            | E::FdInfoDir
            | E::MapFiles
            | E::NsDir
            | E::Ns
    );
    if !restricted {
        return Ok(());
    }
    let p_opt = if let Some(p) = process::find_process(pid) {
        Some(p)
    } else {
        let tids = process::TIDS.lock_irqsave();
        match tids.get(&pid) {
            Some(t) => Some(t.process.clone()),
            None => None,
        }
    };
    let Some(p) = p_opt else {
        return Err(ENOENT);
    };
    proc_ptrace_read_ok(&p)
}

impl FileSystem for ProcFs {
    fn name(&self) -> &'static str { "proc" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { self.base.root() }
    fn has_atime(&self) -> bool { false }

    fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], _mount_prefix: Option<&str>, add_open_ref: bool, follow_final: bool) -> vfs::WalkFastRes {
        if start != self.base.root() {
            return vfs::WalkFastRes::Fallback;
        }
        let mut si: usize = 0;
        while si < submounts.len()
            invariant 0 <= si <= submounts@.len(),
            decreases submounts@.len() - si,
        {
            if submounts[si] == start {
                return vfs::WalkFastRes::Fallback;
            }
            si += 1;
        }
        let bytes = path.as_bytes();
        let blen = bytes.len();
        if blen == 0 || bytes[blen - 1] == b'/' {
            return vfs::WalkFastRes::Fallback;
        }
        let mut pos: usize = 0;
        while pos < blen && bytes[pos] == b'/'
            invariant 0 <= pos <= blen, blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        if pos >= blen {
            return vfs::WalkFastRes::Fallback;
        }
        let c1_start = pos;
        while pos < blen && bytes[pos] != b'/'
            invariant c1_start <= pos <= blen, blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        let c1_end = pos;
        while pos < blen && bytes[pos] == b'/'
            invariant c1_start <= c1_end <= pos <= blen, blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        let comp1 = match vfs::vops::str_subslice(path, c1_start, c1_end) {
            Some(s) => s,
            None => return vfs::WalkFastRes::Fallback,
        };
        if vfs::vops::str_eq(comp1, "self") && pos < blen {
            let c2_start = pos;
            while pos < blen && bytes[pos] != b'/'
                invariant c2_start <= pos <= blen, blen == bytes@.len(),
                decreases blen - pos,
            {
                pos += 1;
            }
            if pos != blen {
                return vfs::WalkFastRes::Fallback;
            }
            let comp2 = match vfs::vops::str_subslice(path, c2_start, blen) {
                Some(s) => s,
                None => return vfs::WalkFastRes::Fallback,
            };
            if vfs::vops::str_eq(comp2, ".") || vfs::vops::str_eq(comp2, "..") {
                return vfs::WalkFastRes::Fallback;
            }
            let Some(p) = crate::process::current_process() else {
                return vfs::WalkFastRes::Fallback;
            };
            let vpid = self.pid_ns.vpid_of(p.pid);
            if vpid == 0 {
                return vfs::WalkFastRes::Fallback;
            }
            let Some(e) = proc_lookup_files(comp2, true) else {
                return vfs::WalkFastRes::Err(ENOENT);
            };
            if Self::is_dir(e) || Self::is_link(e) {
                return vfs::WalkFastRes::Fallback;
            }
            let ino = enc(p.pid, e, 0);
            let parent_ino = enc(p.pid, E::PidDir, pid_gen(&p));
            let mut sj: usize = 0;
            while sj < submounts.len()
                invariant 0 <= sj <= submounts@.len(),
                decreases submounts@.len() - sj,
            {
                if submounts[sj] == ino || submounts[sj] == parent_ino {
                    return vfs::WalkFastRes::Fallback;
                }
                sj += 1;
            }
            let mode = proc_pid_file_mode(e, 0);
            // an open of a file anyone may read needs no owner
            let (uid, gid, t) = if add_open_ref && mode == (S_IFREG | 0o444) {
                (0u32, 0u32, 0u64)
            } else {
                let dumpable = match p.prctl.lock_irqsave().get(&3) { Some(&v) => v == 0, None => true };
                let (u, g) = if dumpable {
                    let cr = p.cred();
                    (cr.euid, cr.egid)
                } else {
                    (0, 0)
                };
                let ts = (crate::time::realtime_ns() / 1_000_000_000)
                    .saturating_sub(crate::time::now_ns().saturating_sub(p.start_ns) / 1_000_000_000);
                (u, g, ts)
            };
            return vfs::WalkFastRes::Hit(vfs::WalkFastHit {
                ino,
                parent_ino,
                symlinks_followed: true,
                self_pid: vpid,
                attr: proc_attr(ino, mode, 1, uid, gid, 1024, t),
                atime_ns: 0,
                mtime_ns: 0,
                ctime_ns: 0,
                iflags: 0,
                has_xattrs: false,
            });
        }
        let first_b = bytes[c1_start];
        if (first_b >= b'0' && first_b <= b'9')
            || vfs::vops::str_eq(comp1, "self")
            || vfs::vops::str_eq(comp1, "thread-self")
            || vfs::vops::str_eq(comp1, "net")
            || vfs::vops::str_eq(comp1, "sys")
            || vfs::vops::str_eq(comp1, ".")
            || vfs::vops::str_eq(comp1, "..")
        {
            return vfs::WalkFastRes::Fallback;
        }
        self.base.walk_same_fs(start, path, submounts, None, add_open_ref, follow_final)
    }

    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<(usize, Attr)> {
        if self.dec_sysnet(ino).is_some() || self.dec_pn(ino).is_some() {
            let a = self.getattr(ino)?;
            if vfs::is_dir(a.mode) { return Err(EISDIR); }
            let n = self.read(ino, off, buf)?;
            return Ok((n, a));
        }
        let Some((_, e, _)) = dec(ino) else {
            return self.base.read_with_attr(ino, off, buf);
        };
        if Self::is_dir(e) { return Err(EISDIR); }
        let n = self.read(ino, off, buf)?;
        Ok((n, proc_attr(ino, S_IFREG | 0o444, 1, 0, 0, 1024, 0)))
    }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        if let Some(rel) = self.dec_sysnet(dir) {
            let net = crate::nsproxy::current().net;
            let not_dir = match crate::net::sysctl_net_entry(&rel, &net) {
                Some(x) => !x.0,
                None => false,
            };
            if not_dir { return Err(ENOTDIR); }
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") { return Ok(self.sysnet_parent(&rel)); }
            if proc_str_contains_slash(name) { return Err(ENOENT); }
            let child = proc_push_path2(&rel, name);
            if crate::net::sysctl_net_entry(&child, &net).is_some() {
                return Ok(self.intern_sysnet(&child));
            }
            return Err(ENOENT);
        }
        if let Some(rel) = self.dec_pn(dir) {
            let net = crate::nsproxy::current().net;
            let is_dir = match self.procnet_entry(&rel, &net) {
                Some(x) => x.0,
                None => false,
            };
            if !is_dir { return Err(ENOTDIR); }
            if vfs::vops::str_eq(name, ".") { return Ok(dir); }
            if vfs::vops::str_eq(name, "..") {
                return Ok(if rel.is_empty() {
                    self.base.root()
                } else {
                    match proc_rsplit_slash_parent(&rel) {
                        Some(ref p) => self.intern_pn(p.as_str()),
                        None => self.proc_net_ino,
                    }
                });
            }
            if proc_str_contains_slash(name) { return Err(ENOENT); }
            let child = proc_push_path2(&rel, name);
            if self.procnet_entry(&child, &net).is_some() {
                return Ok(self.intern_pn(&child));
            }
            return Err(ENOENT);
        }
        let Some((pid, e, idx)) = dec(dir) else {
            if dir == self.base.root() {
                if vfs::vops::str_eq(name, "0") && crate::process::current_process().is_none() {
                    return Ok(enc(0, E::PidDir, 0));
                }
                if let Some(vpid) = parse_proc_pid_bytes(name.as_bytes()) {
                    let Some(host) = self.pid_ns.host_of(vpid) else { return Err(ENOENT); };
                    // a thread id names its process's directory too (hidden from readdir)
                    if let Some(p) = process::find_process(host) {
                        return Ok(enc(host, E::PidDir, pid_gen(&p)));
                    }
                    let tp = {
                        let tids = process::TIDS.lock_irqsave();
                        match tids.get(&host) { Some(t) => Some(t.process.clone()), None => None }
                    };
                    if let Some(p) = tp {
                        return Ok(enc(host, E::PidDir, pid_gen(&p)));
                    }
                    return Err(ENOENT);
                }
            }
            return self.base.lookup(dir, name);
        };
        if e == E::PidDir && idx != 0 {
            let p = self.proc_of_or_tid(pid)?;
            if pid_gen(&p) != idx { return Err(ENOENT); }
        }
        if vfs::vops::str_eq(name, ".") {
            return Ok(dir);
        }
        if vfs::vops::str_eq(name, "..") {
            return match e {
                E::PidDir => Ok(self.base.root()),
                E::Task => Ok(enc(pid, E::TaskDir, 0)),
                _ => Ok(enc(pid, E::PidDir, 0)),
            };
        }
        match (e, name) {
            (E::PidDir, n) => {
                if pid == 0 && crate::process::current_process().is_none() {
                    if vfs::vops::str_eq(n, "mounts") {
                        return Ok(enc(0, E::Mounts, 0));
                    } else if vfs::vops::str_eq(n, "mountinfo") {
                        return Ok(enc(0, E::Mountinfo, 0));
                    } else {
                        return Err(ENOENT);
                    }
                }
                let p = self.proc_of_or_tid(pid)?;
                let tid = if p.pid == pid { 0 } else { pid };
                match proc_lookup_files(n, true) {
                    Some(x) => Ok(enc(p.pid, x, tid)),
                    None => Err(ENOENT),
                }
            }
            (E::Task, n) => {
                let p = self.proc_of(pid)?;
                match proc_lookup_files(n, false) {
                    Some(x) => Ok(enc(p.pid, x, idx)),
                    None => Err(ENOENT),
                }
            }
            (E::FdDir, n) => {
                let p = self.proc_of(pid)?;
                proc_ptrace_read_ok(&p)?;
                let Some(fd) = parse_proc_u32_canonical(n.as_bytes()) else { return Err(ENOENT); };
                let files = p.files.lock_irqsave().clone();
                if files.get_fd(fd as i32).is_err() { return Err(ENOENT); }
                Ok(enc(pid, E::Fd, fd))
            }
            (E::MapFiles, n) => {
                // proc_map_files_lookup(): ptrace read access and a name
                // "<start>-<end>" of a mapping with a file. Reading or following
                // the link takes CAP_SYS_ADMIN or CAP_CHECKPOINT_RESTORE.
                let p = self.proc_of(pid)?;
                proc_ptrace_read_ok(&p)?;
                let Some((s0, e0)) = parse_map_files_name(n.as_bytes()) else { return Err(ENOENT) };
                let mm = p.mm.lock_irqsave().clone();
                let has_file = {
                    let mg = mm.lock();
                    match mg.vmas.get(&s0) {
                        Some(vm) => vm.end == e0 && vm.file.is_some(),
                        None => false,
                    }
                };
                if !has_file {
                    return Err(ENOENT);
                }
                Ok(self.mapf_ino(pid, s0, e0))
            }
            (E::FdInfoDir, n) => {
                let p = self.proc_of(pid)?;
                proc_ptrace_read_ok(&p)?;
                let Some(fd) = parse_proc_u32_canonical(n.as_bytes()) else { return Err(ENOENT); };
                let files = p.files.lock_irqsave().clone();
                if files.get_fd(fd as i32).is_err() { return Err(ENOENT); }
                Ok(enc(pid, E::FdInfo, fd))
            }
            (E::TaskDir, n) => {
                let Some(vtid) = parse_proc_pid_bytes(n.as_bytes()) else { return Err(ENOENT); };
                let Some(htid) = self.pid_ns.host_of(vtid) else { return Err(ENOENT); };
                let p = self.proc_of(pid)?;
                let thsg = p.threads.lock_irqsave();
                let ths = thsg.borrow();
                let tlen = ths.len();
                let mut found = false;
                let mut ti: usize = 0;
                while ti < tlen
                    invariant
                        0 <= ti <= tlen,
                        tlen == ths@.len(),
                    decreases tlen - ti,
                {
                    if ths[ti].tid == htid {
                        found = true;
                        break;
                    }
                    ti += 1;
                }
                if found { Ok(enc(pid, E::Task, htid)) } else { Err(ENOENT) }
            }
            (E::NsDir, n) => match proc_lookup_ns(n) {
                Some(i) => Ok(enc(pid, E::Ns, i as u32)),
                None => Err(ENOENT),
            },
            (E::AttrDir, n) => match proc_lookup_attr(n) {
                Some(i) => Ok(enc(pid, E::AttrFile, i as u32)),
                None => Err(ENOENT),
            },
            _ => Err(ENOTDIR),
        }
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        if let Some(rel) = self.dec_sysnet(ino) {
            let net = crate::nsproxy::current().net;
            let Some((is_dir, perms, _)) = crate::net::sysctl_net_entry(&rel, &net) else { return Err(ENOENT); };
            let mode = if is_dir { S_IFDIR | (perms as u32) } else { S_IFREG | (perms as u32) };
            return Ok(proc_attr(ino, mode, if is_dir { 2 } else { 1 }, 0, 0, 1024, 0));
        }
        if let Some(rel) = self.dec_pn(ino) {
            let net = crate::nsproxy::current().net;
            let Some((is_dir, _)) = self.procnet_entry(&rel, &net) else { return Err(ENOENT); };
            let mode = if is_dir { S_IFDIR | 0o555 } else { S_IFREG | 0o444 };
            return Ok(proc_attr(ino, mode, if is_dir { 2 } else { 1 }, 0, 0, 1024, 0));
        }
        if ino & MAPF_BIT != 0 && ino & DYN == 0 {
            let (p, f, _wr, _pid, tgt) = self.mapf_target(ino)?;
            if tgt {
                // the mapped file itself (shmem, which no mount reaches)
                return f.fs.getattr(f.ino);
            }
            let dumpable = match p.prctl.lock_irqsave().get(&3) { Some(&v) => v == 0, None => true };
            let (uid, gid) = if dumpable {
                let cr = p.cred();
                (cr.euid, cr.egid)
            } else {
                (0, 0)
            };
            // proc_map_files_instantiate(): the mapped file's f_mode
            let mut a = proc_attr(ino, S_IFLNK | 0o400 | (if f.fwrite { 0o200u32 } else { 0u32 }), 1, uid, gid, 0, 0);
            a.size = 64;
            return Ok(a);
        }
        let Some((pid, e, idx)) = dec(ino) else { return self.base.getattr(ino) };
        if e == E::NsInode {
            // nsfs: the namespace's inode, the same in every process in it
            if (idx as usize) >= NS.len() { return Err(ENOENT); }
            return Ok(proc_attr(crate::nsproxy::inum(NS[idx as usize], pid), S_IFREG | 0o444, 1, 0, 0, 4096, 0));
        }
        if e == E::FdTarget {
            let p = self.proc_of(pid)?;
            let files = p.files.lock_irqsave().clone();
            let Ok(f) = files.get_fd(idx as i32) else { return Err(ENOENT); };
            let dumpable = match p.prctl.lock_irqsave().get(&3) { Some(&v) => v == 0, None => true };
            let (uid, gid) = if dumpable {
                let cr = p.cred();
                (cr.euid, cr.egid)
            } else {
                (0, 0)
            };
            let mode = match &f.kind {
                Kind::PipeRead(_) | Kind::PipeWrite(_) | Kind::PipeRW(_) => vfs::S_IFIFO | 0o600,
                Kind::Socket(_) => vfs::S_IFSOCK | 0o777,
                _ => S_IFREG | 0o600,
            };
            return Ok(proc_attr(ino, mode, 1, uid, gid, 0, 0));
        }
        if pid == 0 && crate::process::current_process().is_none() {
            return Ok(proc_attr(
                ino,
                if Self::is_dir(e) { S_IFDIR | 0o555 } else { S_IFREG | 0o444 },
                if Self::is_dir(e) { 2 } else { 1 },
                0,
                0,
                1024,
                0,
            ));
        }
        let p = self.proc_of_or_tid(pid)?;
        if e == E::PidDir && idx != 0 && pid_gen(&p) != idx {
            return Err(ENOENT);
        }
        let dumpable = match p.prctl.lock_irqsave().get(&3) { Some(&v) => v == 0, None => true };
        let (uid, gid) = if dumpable {
            let cr = p.cred();
            (cr.euid, cr.egid)
        } else {
            (0, 0)
        };
        let mode = if Self::is_dir(e) { S_IFDIR | 0o555 } else if Self::is_link(e) { S_IFLNK | 0o777 }
                   else { proc_pid_file_mode(e, idx) };
        let t = (crate::time::realtime_ns() / 1_000_000_000).saturating_sub(crate::time::now_ns().saturating_sub(p.start_ns) / 1_000_000_000);
        Ok(proc_attr(ino, mode, if Self::is_dir(e) { 2 } else { 1 }, uid, gid, 1024, t))
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        if let Some(rel) = self.dec_sysnet(ino) {
            let net = crate::nsproxy::current().net;
            let (s, _) = crate::net::sysctl_net_io(&rel, &net, None)?;
            let data = s.as_str().as_bytes();
            let dlen = data.len();
            if off >= dlen as u64 { return Ok(0); }
            let d_off = off as usize;
            let k = proc_usize_min(buf.len(), dlen - d_off);
            vfs::vops::slice_copy(&mut buf[..k], &data[d_off..d_off + k]);
            return Ok(k);
        }
        if let Some(rel) = self.dec_pn(ino) {
            let net = crate::nsproxy::current().net;
            match self.procnet_entry(&rel, &net) {
                Some((true, _)) => return Err(EISDIR),
                Some((false, _)) => {
                    let s = match crate::net::proc_net_extra(&rel) {
                        Some(v) => v,
                        None => crate::net::proc_net(&rel),
                    };
                    let data = s.as_str().as_bytes();
                    let dlen = data.len();
                    if off >= dlen as u64 { return Ok(0); }
                    let d_off = off as usize;
                    let k = proc_usize_min(buf.len(), dlen - d_off);
                    vfs::vops::slice_copy(&mut buf[..k], &data[d_off..d_off + k]);
                    return Ok(k);
                }
                None => return Err(ENOENT),
            }
        }
        let Some((pid, e, idx)) = dec(ino) else { return self.base.read(ino, off, buf) };
        if e == E::NsInode { return Err(EINVAL); }
        if Self::is_dir(e) { return Err(EISDIR); }
        if Self::is_link(e) { return Err(EINVAL); }
        if e == E::Mem {
            let Some(me) = process::current_process() else { return Err(ESRCH); };
            let p = self.proc_of(pid)?;
            crate::ptrace::ptrace_may_access(&me, &p)?;
            let mm = p.mm.lock_irqsave().clone();
            let mut g = mm.lock();
            return g.read_bytes_user(off, buf);
        }
        if e == E::Pagemap {
            let p = self.proc_of(pid)?;
            proc_ptrace_read_ok(&p)?;
            let mm = p.mm.lock_irqsave().clone();
            let g = mm.lock();
            let cap_sys_admin = crate::perm::has(crate::perm::CAP_SYS_ADMIN);
            let max_off = (crate::usermm::TASK_SIZE / 4096) * 8;
            if off >= max_off { return Ok(0); }
            let avail = max_off - off;
            let avail_us = if avail > usize::MAX as u64 { usize::MAX } else { avail as usize };
            let blen = buf.len();
            let n = proc_usize_min(blen, avail_us);
            let mut pos = 0usize;
            while pos < n
                invariant
                    0 <= pos <= n <= blen,
                    buf@.len() == blen,
                    blen <= usize::MAX,
                decreases n - pos,
            {
                let foff = off.wrapping_add(pos as u64);
                let entry_idx = foff / 8;
                let in_entry = (foff % 8) as usize;
                let vaddr = entry_idx.saturating_mul(4096);
                let val = if let Some(pfn) = g.pfn_of(vaddr) {
                    (1u64 << 63) | if cap_sys_admin { pfn & 0x007f_ffff_ffff_ffffu64 } else { 0 }
                } else {
                    0
                };
                let bytes = vfs::vops::u64_to_le(val);
                let take = proc_usize_min(8 - in_entry, n - pos);
                vfs::vops::slice_copy(&mut buf[pos..pos + take], &bytes[in_entry..in_entry + take]);
                pos += take;
            }
            return Ok(n);
        }
        if e == E::Maps || e == E::Smaps {
            let is_smaps = e == E::Smaps;
            let p = self.proc_of(pid)?;
            proc_ptrace_read_ok(&p)?;
            let mm = p.mm.lock_irqsave().clone();
            let cur_hint = if off > 0 { *self.maps_cursor.lock_irqsave() } else { (0, 0, 0, 0, is_smaps) };
            let g = mm.lock();
            if buf.is_empty() { return Ok(0); }
            if off > 0
                && cur_hint.4 == is_smaps
                && cur_hint.0 == g.id && cur_hint.1 == g.vmas_gen
                && cur_hint.3 == u64::MAX && off >= cur_hint.2
            {
                return Ok(0);
            }
            let (start_va, mut cur_off) = if off > 0
                && cur_hint.4 == is_smaps
                && cur_hint.0 == g.id && cur_hint.1 == g.vmas_gen
                && off >= cur_hint.2 && cur_hint.3 != 0 && cur_hint.3 != u64::MAX && g.vmas.contains_key(&cur_hint.3)
            {
                (cur_hint.3, cur_hint.2)
            } else {
                (0u64, 0u64)
            };
            let blen = buf.len();
            let mut next_cur: Option<(u64, u64, u64, u64, bool)> = None;
            let mut written: usize = 0;
            let mut line = vfs::vops::string_with_capacity(if e == E::Smaps { 512 } else { 160 });
            let mut hit_full = false;
            #[cfg(verus_keep_ghost)]
            {
                let vkeys = vfs::vops::btree_keys(&g.vmas);
                let mut vki: usize = 0;
                while vki < vkeys.len()
                    invariant
                        0 <= vki <= vkeys@.len(),
                        0usize <= written <= blen,
                        buf@.len() == blen,
                        blen <= usize::MAX,
                    decreases vkeys@.len() - vki,
                {
                    let v_key = vkeys[vki];
                    vki += 1;
                    if v_key < start_va {
                        continue;
                    }
                    let Some(v) = g.vmas.get(&v_key) else {
                        continue;
                    };
                    let v_start_off = cur_off;
                    let anon_label = vma_format_anon_name(v);
                    let mut lazy_path = String::new();
                    let (voff, dev, ino_num, path_str): (u64, usize, u64, &str) = if let Some(ref al) = anon_label {
                        let vo = match &v.file { Some((_, o)) => *o, None => 0 };
                        (vo, 0, 0, al.as_str())
                    } else {
                        match (&v.file, &v.special) {
                            (Some((f, o)), _) => {
                                if f.path.is_empty() && f.ino != 0 {
                                    if let Ok(p) = crate::storage::ns().path_of(vfs::Loc { mnt: f.dev, ino: f.ino }) {
                                        lazy_path = p;
                                    }
                                    (*o, f.dev, f.ino, lazy_path.as_str())
                                } else {
                                    (*o, f.dev, f.ino, f.path.as_str())
                                }
                            }
                            (None, Some((name, _, pgoff))) => ((*pgoff as u64).saturating_mul(4096), 0, 0, *name),
                            (None, None) => (0, 0, 0, if v.grows_down { "[stack]" } else if v.is_brk { "[heap]" } else { "" }),
                        }
                    };
                    if e == E::Maps {
                        let base_len = proc_hex_len(v.start, 8)
                            .saturating_add(1)
                            .saturating_add(proc_hex_len(v.end, 8))
                            .saturating_add(1)
                            .saturating_add(4)
                            .saturating_add(1)
                            .saturating_add(proc_hex_len(voff, 8))
                            .saturating_add(4)
                            .saturating_add(proc_hex_len(dev as u64, 2))
                            .saturating_add(1)
                            .saturating_add(proc_dec_len(ino_num));
                        let line_len = (if path_str.is_empty() { base_len } else { proc_usize_max(base_len, 73).saturating_add(path_str.len()) }).saturating_add(1);
                        if cur_off.saturating_add(line_len as u64) <= off {
                            cur_off = cur_off.saturating_add(line_len as u64);
                            continue;
                        }
                    }
                    line.clear();
                    let share = if v.shared && v.special.is_none() { 's' } else { 'p' };
                    vfs::vops::push_hex_u64_padded(&mut line, v.start, 8, false);
                    line.push('-');
                    vfs::vops::push_hex_u64_padded(&mut line, v.end, 8, false);
                    line.push(' ');
                    line.push(if v.prot & 1 != 0 { 'r' } else { '-' });
                    line.push(if v.prot & 2 != 0 { 'w' } else { '-' });
                    line.push(if v.prot & 4 != 0 { 'x' } else { '-' });
                    line.push(share);
                    line.push(' ');
                    vfs::vops::push_hex_u64_padded(&mut line, voff, 8, false);
                    line.push_str(" 00:");
                    vfs::vops::push_hex_u64_padded(&mut line, dev as u64, 2, false);
                    line.push(' ');
                    vfs::vops::push_dec_u64(&mut line, ino_num);
                    if !path_str.is_empty() {
                        let pad = 73usize.saturating_sub(line.as_str().len());
                        let mut pi: usize = 0;
                        while pi < pad
                            invariant
                                0 <= pi <= pad,
                            decreases pad - pi,
                        {
                            line.push(' ');
                            pi += 1;
                        }
                        line.push_str(path_str);
                    }
                    line.push('\n');
                    if e == E::Smaps {
                        let st = crate::usermm::smaps_vma_stats(&g, v);
                        let locked_kb = if v.locked { st.size_kb } else { 0 };
                        line.push_str("Size:           "); vfs::vops::push_dec_u64_padded(&mut line, st.size_kb, 8, ' ');
                        line.push_str(" kB\nKernelPageSize:        4 kB\nMMUPageSize:           4 kB\nRss:            ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.rss_kb, 8, ' ');
                        line.push_str(" kB\nPss:            ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.pss_kb, 8, ' ');
                        line.push_str(" kB\nShared_Clean:   ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.shared_clean_kb, 8, ' ');
                        line.push_str(" kB\nShared_Dirty:   ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.shared_dirty_kb, 8, ' ');
                        line.push_str(" kB\nPrivate_Clean:  ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.private_clean_kb, 8, ' ');
                        line.push_str(" kB\nPrivate_Dirty:  ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.private_dirty_kb, 8, ' ');
                        line.push_str(" kB\nReferenced:     ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.referenced_kb, 8, ' ');
                        line.push_str(" kB\nAnonymous:      ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.anonymous_kb, 8, ' ');
                        line.push_str(" kB\nAnonHugePages:  ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.anon_hugepages_kb, 8, ' ');
                        line.push_str(" kB\nSwap:           ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.swap_kb, 8, ' ');
                        line.push_str(" kB\nLocked:         ");
                        vfs::vops::push_dec_u64_padded(&mut line, locked_kb, 8, ' ');
                        line.push_str(" kB\nVmFlags:");
                        if v.prot & 1 != 0 { line.push_str(" rd"); }
                        if v.prot & 2 != 0 { line.push_str(" wr"); }
                        if v.prot & 4 != 0 { line.push_str(" ex"); }
                        if v.shared { line.push_str(" sh"); }
                        if v.locked { line.push_str(" lo"); }
                        if st.anon_hugepages_kb > 0 { line.push_str(" hg"); }
                        line.push('\n');
                    }
                    let bytes = line.as_str().as_bytes();
                    let b_len = bytes.len();
                    let end_off = cur_off.saturating_add(b_len as u64);
                    if end_off > off {
                        let s0_u64 = off.saturating_sub(cur_off);
                        let s0 = if s0_u64 > b_len as u64 { b_len } else { s0_u64 as usize };
                        let take = proc_usize_min(b_len - s0, blen - written);
                        vfs::vops::slice_copy(&mut buf[written..written + take], &bytes[s0..s0 + take]);
                        written += take;
                    }
                    cur_off = end_off;
                    if written == blen {
                        next_cur = Some((g.id, g.vmas_gen, v_start_off, v_key, is_smaps));
                        hit_full = true;
                        break;
                    }
                }
            }
            #[cfg(not(verus_keep_ghost))]
            {
                const SPACES73: &str = "                                                                         ";
                const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";
                let mut stack_line = [0u8; 192];
                for (&v_key, v) in g.vmas.range(start_va..) {
                    let v_start_off = cur_off;
                    let anon_label = vma_format_anon_name(v);
                    let mut lazy_path = String::new();
                    let (voff, dev, ino_num, path_str): (u64, usize, u64, &str) = if let Some(ref al) = anon_label {
                        let vo = match &v.file { Some((_, o)) => *o, None => 0 };
                        (vo, 0, 0, al.as_str())
                    } else {
                        match (&v.file, &v.special) {
                            (Some((f, o)), _) => {
                                if f.path.is_empty() && f.ino != 0 {
                                    if let Ok(p) = crate::storage::ns().path_of(vfs::Loc { mnt: f.dev, ino: f.ino }) {
                                        lazy_path = p;
                                    }
                                    (*o, f.dev, f.ino, lazy_path.as_str())
                                } else {
                                    (*o, f.dev, f.ino, f.path.as_str())
                                }
                            }
                            (None, Some((name, _, pgoff))) => ((*pgoff as u64).saturating_mul(4096), 0, 0, *name),
                            (None, None) => (0, 0, 0, if v.grows_down { "[stack]" } else if v.is_brk { "[heap]" } else { "" }),
                        }
                    };
                    if e == E::Maps && cur_off < off {
                        let base_len = proc_hex_len(v.start, 8)
                            .saturating_add(1)
                            .saturating_add(proc_hex_len(v.end, 8))
                            .saturating_add(1)
                            .saturating_add(4)
                            .saturating_add(1)
                            .saturating_add(proc_hex_len(voff, 8))
                            .saturating_add(4)
                            .saturating_add(proc_hex_len(dev as u64, 2))
                            .saturating_add(1)
                            .saturating_add(proc_dec_len(ino_num));
                        let line_len = (if path_str.is_empty() { base_len } else { proc_usize_max(base_len, 73).saturating_add(path_str.len()) }).saturating_add(1);
                        if cur_off.saturating_add(line_len as u64) <= off {
                            cur_off = cur_off.saturating_add(line_len as u64);
                            continue;
                        }
                    }
                    if e == E::Maps && path_str.len() <= 100usize {
                        let mut p: usize = 0;
                        let mut tmp = [0u8; 24];
                        // v.start (hex min width 8)
                        let mut x = v.start;
                        let mut k: usize = 0;
                        if x == 0 { tmp[0] = b'0'; k = 1; } else {
                            while x > 0 { tmp[k] = HEX_LOWER[(x & 15) as usize]; k += 1; x >>= 4; }
                        }
                        while k < 8 { stack_line[p] = b'0'; p += 1; k += 1; }
                        let mut ri = if v.start == 0 { 1 } else { (64 - v.start.leading_zeros() as usize + 3) / 4 };
                        while ri > 0 { ri -= 1; stack_line[p] = tmp[ri]; p += 1; }
                        stack_line[p] = b'-'; p += 1;
                        // v.end (hex min width 8)
                        x = v.end;
                        k = 0;
                        if x == 0 { tmp[0] = b'0'; k = 1; } else {
                            while x > 0 { tmp[k] = HEX_LOWER[(x & 15) as usize]; k += 1; x >>= 4; }
                        }
                        while k < 8 { stack_line[p] = b'0'; p += 1; k += 1; }
                        ri = if v.end == 0 { 1 } else { (64 - v.end.leading_zeros() as usize + 3) / 4 };
                        while ri > 0 { ri -= 1; stack_line[p] = tmp[ri]; p += 1; }
                        stack_line[p] = b' '; p += 1;
                        stack_line[p] = if v.prot & 1 != 0 { b'r' } else { b'-' }; p += 1;
                        stack_line[p] = if v.prot & 2 != 0 { b'w' } else { b'-' }; p += 1;
                        stack_line[p] = if v.prot & 4 != 0 { b'x' } else { b'-' }; p += 1;
                        stack_line[p] = if v.shared && v.special.is_none() { b's' } else { b'p' }; p += 1;
                        stack_line[p] = b' '; p += 1;
                        // voff (hex min width 8)
                        if voff == 0 {
                            stack_line[p..p + 8].copy_from_slice(b"00000000");
                            p += 8;
                        } else {
                            x = voff;
                            k = 0;
                            while x > 0 { tmp[k] = HEX_LOWER[(x & 15) as usize]; k += 1; x >>= 4; }
                            let digits = k;
                            while k < 8 { stack_line[p] = b'0'; p += 1; k += 1; }
                            ri = digits;
                            while ri > 0 { ri -= 1; stack_line[p] = tmp[ri]; p += 1; }
                        }
                        stack_line[p..p + 4].copy_from_slice(b" 00:");
                        p += 4;
                        // dev (hex min width 2)
                        let dv = dev as u64;
                        if dv < 256 {
                            stack_line[p] = HEX_LOWER[((dv >> 4) & 15) as usize];
                            stack_line[p + 1] = HEX_LOWER[(dv & 15) as usize];
                            p += 2;
                        } else {
                            x = dv;
                            k = 0;
                            while x > 0 { tmp[k] = HEX_LOWER[(x & 15) as usize]; k += 1; x >>= 4; }
                            ri = k;
                            while ri > 0 { ri -= 1; stack_line[p] = tmp[ri]; p += 1; }
                        }
                        stack_line[p] = b' '; p += 1;
                        // ino_num (dec)
                        if ino_num == 0 {
                            stack_line[p] = b'0'; p += 1;
                        } else {
                            x = ino_num;
                            k = 0;
                            while x > 0 { tmp[k] = b'0' + (x % 10) as u8; k += 1; x /= 10; }
                            ri = k;
                            while ri > 0 { ri -= 1; stack_line[p] = tmp[ri]; p += 1; }
                        }
                        if !path_str.is_empty() {
                            if p < 73 {
                                let pad = 73 - p;
                                stack_line[p..p + pad].copy_from_slice(&SPACES73.as_bytes()[..pad]);
                                p += pad;
                            }
                            let pb = path_str.as_bytes();
                            stack_line[p..p + pb.len()].copy_from_slice(pb);
                            p += pb.len();
                        }
                        stack_line[p] = b'\n'; p += 1;
                        let b_len = p;
                        let end_off = cur_off.saturating_add(b_len as u64);
                        if end_off > off {
                            let s0 = off.saturating_sub(cur_off).min(b_len as u64) as usize;
                            let take = (b_len - s0).min(blen - written);
                            buf[written..written + take].copy_from_slice(&stack_line[s0..s0 + take]);
                            written += take;
                        }
                        cur_off = end_off;
                        if written == blen {
                            next_cur = Some((g.id, g.vmas_gen, v_start_off, v_key, is_smaps));
                            hit_full = true;
                            break;
                        }
                        continue;
                    }
                    line.clear();
                    let share = if v.shared && v.special.is_none() { 's' } else { 'p' };
                    vfs::vops::push_hex_u64_padded(&mut line, v.start, 8, false);
                    line.push('-');
                    vfs::vops::push_hex_u64_padded(&mut line, v.end, 8, false);
                    line.push(' ');
                    line.push(if v.prot & 1 != 0 { 'r' } else { '-' });
                    line.push(if v.prot & 2 != 0 { 'w' } else { '-' });
                    line.push(if v.prot & 4 != 0 { 'x' } else { '-' });
                    line.push(share);
                    line.push(' ');
                    vfs::vops::push_hex_u64_padded(&mut line, voff, 8, false);
                    line.push_str(" 00:");
                    vfs::vops::push_hex_u64_padded(&mut line, dev as u64, 2, false);
                    line.push(' ');
                    vfs::vops::push_dec_u64(&mut line, ino_num);
                    if !path_str.is_empty() {
                        let pad = 73usize.saturating_sub(line.len());
                        if pad > 0 {
                            line.push_str(&SPACES73[..pad.min(73)]);
                        }
                        line.push_str(path_str);
                    }
                    line.push('\n');
                    if e == E::Smaps {
                        let st = crate::usermm::smaps_vma_stats(&g, v);
                        let locked_kb = if v.locked { st.size_kb } else { 0 };
                        line.push_str("Size:           "); vfs::vops::push_dec_u64_padded(&mut line, st.size_kb, 8, ' ');
                        line.push_str(" kB\nKernelPageSize:        4 kB\nMMUPageSize:           4 kB\nRss:            ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.rss_kb, 8, ' ');
                        line.push_str(" kB\nPss:            ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.pss_kb, 8, ' ');
                        line.push_str(" kB\nShared_Clean:   ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.shared_clean_kb, 8, ' ');
                        line.push_str(" kB\nShared_Dirty:   ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.shared_dirty_kb, 8, ' ');
                        line.push_str(" kB\nPrivate_Clean:  ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.private_clean_kb, 8, ' ');
                        line.push_str(" kB\nPrivate_Dirty:  ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.private_dirty_kb, 8, ' ');
                        line.push_str(" kB\nReferenced:     ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.referenced_kb, 8, ' ');
                        line.push_str(" kB\nAnonymous:      ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.anonymous_kb, 8, ' ');
                        line.push_str(" kB\nAnonHugePages:  ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.anon_hugepages_kb, 8, ' ');
                        line.push_str(" kB\nSwap:           ");
                        vfs::vops::push_dec_u64_padded(&mut line, st.swap_kb, 8, ' ');
                        line.push_str(" kB\nLocked:         ");
                        vfs::vops::push_dec_u64_padded(&mut line, locked_kb, 8, ' ');
                        line.push_str(" kB\nVmFlags:");
                        if v.prot & 1 != 0 { line.push_str(" rd"); }
                        if v.prot & 2 != 0 { line.push_str(" wr"); }
                        if v.prot & 4 != 0 { line.push_str(" ex"); }
                        if v.shared { line.push_str(" sh"); }
                        if v.locked { line.push_str(" lo"); }
                        if st.anon_hugepages_kb > 0 { line.push_str(" hg"); }
                        line.push('\n');
                    }
                    let bytes = line.as_bytes();
                    let b_len = bytes.len();
                    let end_off = cur_off.saturating_add(b_len as u64);
                    if end_off > off {
                        let s0 = off.saturating_sub(cur_off).min(b_len as u64) as usize;
                        let take = (b_len - s0).min(blen - written);
                        buf[written..written + take].copy_from_slice(&bytes[s0..s0 + take]);
                        written += take;
                    }
                    cur_off = end_off;
                    if written == blen {
                        next_cur = Some((g.id, g.vmas_gen, v_start_off, v_key, is_smaps));
                        hit_full = true;
                        break;
                    }
                }
            }
            if !hit_full {
                next_cur = Some((g.id, g.vmas_gen, cur_off, u64::MAX, is_smaps));
            }
            vfs::vops::drop_val(g);
            if let Some(nc) = next_cur {
                *self.maps_cursor.lock_irqsave() = nc;
            }
            return Ok(written);
        }
        if e == E::Mounts || e == E::Mountinfo {
            let is_mi = e == E::Mountinfo;
            let arc = if pid == 0 && e == E::Mounts {
                if let Some(p) = crate::process::current_process() {
                    render_mounts_cached(&self.vfs_of(&p), false)
                } else {
                    render_mounts_cached(&self.ns, false)
                }
            } else {
                let p = self.proc_of(pid)?;
                render_mounts_cached(&self.vfs_of(&p), is_mi)
            };
            if off >= arc.len() as u64 { return Ok(0); }
            let k = proc_usize_min(buf.len(), arc.len() - off as usize);
            vfs::vops::slice_copy(&mut buf[..k], &arc.as_slice()[off as usize..off as usize + k]);
            return Ok(k);
        }
        let data = self.content(pid, e, idx)?;
        if off >= data.len() as u64 { return Ok(0); }
        let k = proc_usize_min(buf.len(), data.len() - off as usize);
        vfs::vops::slice_copy(&mut buf[..k], &data.as_slice()[off as usize..off as usize + k]);
        Ok(k)
    }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        if let Some(rel) = self.dec_sysnet(dir) {
            let net = crate::nsproxy::current().net;
            let Some((is_dir, _, children)) = crate::net::sysctl_net_entry(&rel, &net) else { return Err(ENOENT); };
            if !is_dir { return Err(ENOTDIR); }
            let mut v = Vec::new();
            v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
            v.push(DirEntry { ino: self.sysnet_parent(&rel), name: String::from(".."), dtype: 4 });
            let mut ci: usize = 0;
            while ci < children.len()
                invariant 0 <= ci <= children@.len(),
                decreases children@.len() - ci,
            {
                let name = children[ci].clone();
                let child = proc_push_path2(&rel, name.as_str());
                let c_dir = match crate::net::sysctl_net_entry(&child, &net) {
                    Some(x) => x.0,
                    None => false,
                };
                v.push(DirEntry { ino: self.intern_sysnet(&child), name, dtype: if c_dir { 4 } else { 8 } });
                ci += 1;
            }
            return Ok(v);
        }
        if let Some(rel) = self.dec_pn(dir) {
            let net = crate::nsproxy::current().net;
            let Some((is_dir, children)) = self.procnet_entry(&rel, &net) else { return Err(ENOENT); };
            if !is_dir { return Err(ENOTDIR); }
            let parent_ino = if rel.is_empty() {
                self.base.root()
            } else {
                match proc_rsplit_slash_parent(&rel) {
                    Some(ref p) => self.intern_pn(p.as_str()),
                    None => self.proc_net_ino,
                }
            };
            let mut v = Vec::new();
            v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
            v.push(DirEntry { ino: parent_ino, name: String::from(".."), dtype: 4 });
            let mut ci: usize = 0;
            while ci < children.len()
                invariant 0 <= ci <= children@.len(),
                decreases children@.len() - ci,
            {
                let name = children[ci].clone();
                let child = proc_push_path2(&rel, name.as_str());
                let c_dir = match self.procnet_entry(&child, &net) {
                    Some(x) => x.0,
                    None => false,
                };
                v.push(DirEntry { ino: self.intern_pn(&child), name, dtype: if c_dir { 4 } else { 8 } });
                ci += 1;
            }
            return Ok(v);
        }
        let Some((pid, e, idx)) = dec(dir) else {
            let mut v = self.base.readdir(dir)?;
            if dir == self.base.root() {
                if self.pid_ns.id == 0 {
                    let procs = process::all_processes();
                    let mut pi: usize = 0;
                    while pi < procs.len()
                        invariant 0 <= pi <= procs@.len(),
                        decreases procs@.len() - pi,
                    {
                        let p = &procs[pi];
                        let mut nm = String::new();
                        vfs::vops::push_dec_u64(&mut nm, p.pid as u64);
                        v.push(DirEntry { ino: enc(p.pid, E::PidDir, pid_gen(p)), name: nm, dtype: 4 });
                        pi += 1;
                    }
                } else {
                    let vpids = self.pid_ns.all_vpids();
                    let mut vi: usize = 0;
                    while vi < vpids.len()
                        invariant 0 <= vi <= vpids@.len(),
                        decreases vpids@.len() - vi,
                    {
                        let (vp, hp) = vpids[vi];
                        if let Some(p) = process::find_process(hp) {
                            let mut nm = String::new();
                            vfs::vops::push_dec_u64(&mut nm, vp as u64);
                            v.push(DirEntry { ino: enc(hp, E::PidDir, pid_gen(&p)), name: nm, dtype: 4 });
                        }
                        vi += 1;
                    }
                }
            }
            return Ok(v);
        };
        let p = self.proc_of_or_tid(pid)?;
        let mut v = Vec::new();
        v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        v.push(DirEntry { ino: self.base.root(), name: String::from(".."), dtype: 4 });
        match e {
            E::PidDir | E::Task => {
                let tid = if e == E::Task { idx } else if p.pid == pid { 0 } else { pid };
                let mut fi: usize = 0;
                while fi < FILES.len()
                    invariant 0 <= fi <= FILES@.len(),
                    decreases FILES@.len() - fi,
                {
                    let (n, x) = FILES[fi];
                    if !(e == E::Task && proc_tgid_only(x)) && !(e == E::PidDir && proc_tid_only(x)) {
                        v.push(DirEntry { ino: enc(p.pid, x, tid), name: String::from(n), dtype: if Self::is_dir(x) { 4 } else if Self::is_link(x) { 10 } else { 8 } });
                    }
                    fi += 1;
                }
            }
            E::FdDir | E::FdInfoDir => {
                proc_ptrace_read_ok(&p)?;
                let t = p.files.lock_irqsave().clone();
                let fds = t.open_fd_indices();
                let entry_e = if e == E::FdDir { E::Fd } else { E::FdInfo };
                let dtype = if e == E::FdDir { 10 } else { 8 };
                let mut ki: usize = 0;
                while ki < fds.len()
                    invariant 0 <= ki <= fds@.len(),
                    decreases fds@.len() - ki,
                {
                    let i = fds[ki];
                    let mut nm = String::new();
                    vfs::vops::push_dec_u64(&mut nm, i as u64);
                    v.push(DirEntry { ino: enc(pid, entry_e, i as u32), name: nm, dtype });
                    ki += 1;
                }
            }
            E::TaskDir => {
                let mut tids: Vec<u32> = Vec::new();
                {
                    let thsg = p.threads.lock_irqsave();
                    let ths = thsg.borrow();
                    let tlen = ths.len();
                    let mut ti: usize = 0;
                    while ti < tlen
                        invariant
                            0 <= ti <= tlen,
                            tlen == ths@.len(),
                        decreases tlen - ti,
                    {
                        tids.push(ths[ti].tid);
                        ti += 1;
                    }
                }
                let mut ti: usize = 0;
                while ti < tids.len()
                    invariant 0 <= ti <= tids@.len(),
                    decreases tids@.len() - ti,
                {
                    let t = tids[ti];
                    let vt = self.pid_ns.vpid_of(t);
                    if vt != 0 {
                        let mut nm = String::new();
                        vfs::vops::push_dec_u64(&mut nm, vt as u64);
                        v.push(DirEntry { ino: enc(pid, E::Task, t), name: nm, dtype: 4 });
                    }
                    ti += 1;
                }
            }
            E::NsDir => {
                let mut ni: usize = 0;
                while ni < NS.len()
                    invariant 0 <= ni <= NS@.len(),
                    decreases NS@.len() - ni,
                {
                    v.push(DirEntry { ino: enc(pid, E::Ns, ni as u32), name: String::from(NS[ni]), dtype: 10 });
                    ni += 1;
                }
            }
            E::AttrDir => {
                let mut ai: usize = 0;
                while ai < ATTR_FILES.len()
                    invariant 0 <= ai <= ATTR_FILES@.len(),
                    decreases ATTR_FILES@.len() - ai,
                {
                    v.push(DirEntry { ino: enc(pid, E::AttrFile, ai as u32), name: String::from(ATTR_FILES[ai]), dtype: 8 });
                    ai += 1;
                }
            }
            E::MapFiles => {
                // proc_map_files_readdir(): one link per mapping with a file
                proc_ptrace_read_ok(&p)?;
                let mm = p.mm.lock_irqsave().clone();
                let ranges = {
                    let mg = mm.lock();
                    let keys = vfs::vops::btree_keys(&mg.vmas);
                    let mut rs: Vec<(u64, u64)> = Vec::new();
                    let mut ki: usize = 0;
                    while ki < keys.len()
                        invariant
                            0 <= ki <= keys@.len(),
                        decreases keys@.len() - ki,
                    {
                        if let Some(vm) = mg.vmas.get(&keys[ki]) {
                            if vm.file.is_some() {
                                rs.push((vm.start, vm.end));
                            }
                        }
                        ki += 1;
                    }
                    rs
                };
                let mut ri: usize = 0;
                while ri < ranges.len()
                    invariant
                        0 <= ri <= ranges@.len(),
                    decreases ranges@.len() - ri,
                {
                    let (s0, e0) = ranges[ri];
                    let mut name = String::new();
                    vfs::vops::push_hex_u64(&mut name, s0);
                    name.push('-');
                    vfs::vops::push_hex_u64(&mut name, e0);
                    v.push(DirEntry { ino: self.mapf_ino(pid, s0, e0), name, dtype: 10 });
                    ri += 1;
                }
            }
            _ => return Err(ENOTDIR),
        }
        Ok(v)
    }

    fn magic(&self, ino: Ino) -> Option<vfs::Magic> {
        if ino & MAPF_BIT != 0 && ino & DYN == 0 {
            // proc_map_files_get_link(): CAP_SYS_ADMIN or CAP_CHECKPOINT_RESTORE.
            // Then the mapped file, where a mount of its filesystem reaches
            // it; else (shmem) an inode here that reports its attributes.
            if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) && !crate::perm::has(40u32) {
                return Some(vfs::Magic::Err(EPERM));
            }
            let Ok((_p, f, _wr, _pid, tgt)) = self.mapf_target(ino) else { return None };
            if tgt {
                return None;
            }
            let loc = vfs::Loc { mnt: f.dev, ino: f.ino };
            let same_fs = match self.ns.try_fs(loc) {
                Some(fs) => fs.ptr_eq(&f.fs),
                None => false,
            };
            if same_fs {
                return Some(vfs::Magic::LocPath(loc, f.path.clone()));
            }
            return Some(vfs::Magic::Local(ino | MAPF_TGT_BIT));
        }
        let (pid, e, idx) = dec(ino)?;
        match e {
            E::Ns => {
                // the nsfs inode carries the namespace's id where a pid would be
                if (idx as usize) >= NS.len() { return None; }
                let p = process::find_process(pid)?;
                if proc_ptrace_read_ok(&p).is_err() { return None; }
                if vfs::vops::str_eq(NS[idx as usize], "net") {
                    crate::net::iface::pin_netns(&p.ns.lock_irqsave().net);
                }
                Some(vfs::Magic::Local(enc(Self::ns_id(&p, NS[idx as usize]), E::NsInode, idx)))
            }
            E::Fd => {
                let p = process::find_process(pid)?;
                if proc_ptrace_read_ok(&p).is_err() { return None; }
                let files = p.files.lock_irqsave().clone();
                let Ok(f) = files.get_fd(idx as i32) else { return None; };
                match f.loc() {
                    Some((_, l)) => match &f.path {
                        Some(p) => Some(vfs::Magic::LocPath(l, p.clone())),
                        None => Some(vfs::Magic::Loc(l)),
                    },
                    None => Some(vfs::Magic::Local(enc(pid, E::FdTarget, idx))),
                }
            }
            E::Cwd => match process::find_process(pid) {
                Some(p) => {
                    if proc_ptrace_read_ok(&p).is_err() { return None; }
                    Some(vfs::Magic::Loc(p.fs.lock_irqsave().cwd))
                }
                None => None,
            },
            E::Root => match process::find_process(pid) {
                Some(p) => {
                    if proc_ptrace_read_ok(&p).is_err() { return None; }
                    Some(vfs::Magic::Loc(p.fs.lock_irqsave().root))
                }
                None => None,
            },
            E::Exe => {
                let p = process::find_process(pid)?;
                if proc_ptrace_read_ok(&p).is_err() { return None; }
                let loc_opt = *p.exe_loc.lock_irqsave();
                let path = p.exe.lock_irqsave().clone();
                if let Some(l) = loc_opt {
                    return Some(vfs::Magic::LocPath(l, path));
                }
                if path.is_empty() || vfs::vops::str_starts_with(&path, "/proc/") {
                    return None;
                }
                let v = self.vfs_of(&p);
                match v.resolve(v.root(), &path, true) {
                    Ok(l) => Some(vfs::Magic::LocPath(l, path)),
                    Err(_) => None,
                }
            }
            _ => None,
        }
    }

    fn readlink(&self, ino: Ino) -> vfs::Result<String> {
        if ino & MAPF_BIT != 0 && ino & DYN == 0 {
            // proc_pid_readlink(): only the ptrace access checked at lookup;
            // following the link is what needs a capability (magic()).
            let (_p, f, _wr, _pid, tgt) = self.mapf_target(ino)?;
            if tgt {
                return Err(EINVAL);
            }
            if !f.path.is_empty() {
                return Ok(f.path.clone());
            }
            return self.ns.path_of(vfs::Loc { mnt: f.dev, ino: f.ino });
        }
        match dec(ino) { Some((pid, e, idx)) => self.link(pid, e, idx), None => self.base.readlink(ino) }
    }

    fn write(&self, ino: Ino, off: u64, b: &[u8]) -> vfs::Result<usize> {
        if let Some(rel) = self.dec_sysnet(ino) {
            let net = crate::nsproxy::current().net;
            return match crate::net::sysctl_net_io(&rel, &net, Some(b)) {
                Ok((_, w)) => Ok(w),
                Err(e) => Err(e),
            };
        }
        if ino & NET_PROC_BIT != 0 || (ino != 0 && ino == self.proc_net_ino) {
            return Err(EACCES);
        }
        match dec(ino) {
            Some((pid, E::Mem, _)) => {
                let Some(me) = process::current_process() else { return Err(ESRCH); };
                let p = self.proc_of(pid)?;
                crate::ptrace::ptrace_may_access(&me, &p)?;
                let mm = p.mm.lock_irqsave().clone();
                mm.lock().write_bytes(off, b)?;
                Ok(b.len())
            }
            Some((pid, E::OomScoreAdj, _)) => {
                // proc_oom_score_adj_write(): -1000..1000; lowering it takes CAP_SYS_RESOURCE
                let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) else { return Err(EINVAL); };
                let t = vfs::vops::str_trim(s.as_str());
                let Some(v64) = vfs::vops::parse_i64_dec(t.as_bytes()) else { return Err(EINVAL); };
                if v64 < -1000 || v64 > 1000 { return Err(EINVAL); }
                let v = v64 as i32;
                let p = self.proc_of(pid)?;
                if v < p.oom_score_adj.load() && !crate::perm::has(crate::perm::CAP_SYS_RESOURCE) { return Err(EACCES); }
                p.oom_score_adj.store(v);
                Ok(b.len())
            }
            Some((pid, E::UidMap, _)) | Some((pid, E::GidMap, _)) => {
                let p = self.proc_of(pid)?;
                let user = p.ns.lock_irqsave().user.clone();
                let is_gid = match dec(ino) {
                    Some((_, E::GidMap, _)) => true,
                    _ => false,
                };
                crate::nsproxy::write_map(&user, is_gid, b)
            }
            Some((pid, E::Setgroups, _)) => {
                let p = self.proc_of(pid)?;
                let user = p.ns.lock_irqsave().user.clone();
                crate::nsproxy::write_setgroups(&user, b)
            }
            Some((pid, E::Comm, tid)) => {
                let p = self.proc_of_or_tid(pid)?;
                let mut end: usize = 0;
                while end < b.len() && b[end] != 0u8
                    invariant 0 <= end <= b@.len(),
                    decreases b@.len() - end,
                {
                    end += 1;
                }
                while end > 0 && b[end - 1] == b'\n'
                    invariant 0 <= end <= b@.len(),
                    decreases end,
                {
                    end -= 1;
                }
                let name = match vfs::vops::bytes_slice_to_utf8_string(&b[..end]) {
                    Ok(s) => {
                        let bs = s.as_str().as_bytes();
                        let bslen = bs.len();
                        let mut k = proc_usize_min(bslen, 15);
                        while k > 0 && k < bslen && (bs[k - 1] & 0x80) != 0 && (bs[k] & 0xc0) == 0x80
                            invariant
                                0 <= k <= bslen,
                                bslen == bs@.len(),
                                bslen <= usize::MAX,
                            decreases k,
                        {
                            k -= 1;
                        }
                        if k < bslen && (bs[k] & 0xc0) == 0x80 {
                            while k > 0 && k < bslen && (bs[k] & 0xc0) == 0x80
                                invariant
                                    0 <= k <= bslen,
                                    bslen == bs@.len(),
                                    bslen <= usize::MAX,
                                decreases k,
                            {
                                k -= 1;
                            }
                        }
                        match vfs::vops::bytes_slice_to_utf8_string(&bs[..k]) {
                            Ok(cs) => cs,
                            Err(_) => String::new(),
                        }
                    }
                    Err(_) => String::new(),
                };
                let th = if tid != 0 {
                    process::TIDS.lock_irqsave().get(&tid).cloned()
                } else {
                    process::TIDS.lock_irqsave().get(&pid).cloned()
                };
                if let Some(th) = th {
                    *th.comm.lock_irqsave() = name.clone();
                }
                if tid == 0 || tid == pid {
                    *p.comm.lock_irqsave() = name;
                }
                Ok(b.len())
            }
            Some((pid, E::ClearRefs, _)) => {
                // clear_refs_write(): the type is checked before the task
                let t = clear_refs_type(b)?;
                let p = self.proc_of(pid)?;
                if t == 5 {
                    // CLEAR_REFS_MM_HIWATER_RSS: reset_mm_hiwater_rss()
                    let mm = p.mm.lock_irqsave().clone();
                    let res = {
                        let mut g = mm.lock();
                        g.reset_maxrss()
                    };
                    p.maxrss_kb.store((res as u64).saturating_mul(4));
                }
                // 1 to 4 clear accessed and soft-dirty bits, which no page
                // table here keeps (arm64 has no soft-dirty either)
                Ok(if b.len() > 12 { 12 } else { b.len() })
            }
            Some((pid, E::TimerslackNs, _)) => {
                let p = self.proc_of(pid)?;
                let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) else { return Err(EINVAL); };
                let t = vfs::vops::str_trim(s.as_str());
                let Some(v) = vfs::vops::parse_i64_dec(t.as_bytes()) else { return Err(EINVAL); };
                if v < 0 { return Err(EINVAL); }
                let mut pr = p.prctl.lock_irqsave();
                let val = if v == 0 {
                    match pr.get(&0x10029) { Some(&x) => x, None => 50_000 }
                } else {
                    v as u64
                };
                pr.insert(29, val);
                p.timerslack_ns.store(val);
                Ok(b.len())
            }
            Some((pid, E::CoredumpFilter, _)) => {
                let p = self.proc_of(pid)?;
                let Ok(s_owned) = vfs::vops::bytes_slice_to_utf8_string(b) else { return Err(EINVAL); };
                let s = vfs::vops::str_trim(s_owned.as_str());
                let sb = s.as_bytes();
                let hex_bytes = if vfs::vops::bytes_starts_with(sb, b"0x") || vfs::vops::bytes_starts_with(sb, b"0X") {
                    &sb[2..]
                } else {
                    sb
                };
                let Some(v) = vfs::vops::parse_u64_hex(hex_bytes) else { return Err(EINVAL); };
                p.prctl.lock_irqsave().insert(0x10003, v);
                Ok(b.len())
            }
            Some((pid, E::TimensOffsets, _)) => {
                let p = self.proc_of(pid)?;
                crate::nsproxy::write_timens_offsets(&p, b)
            }
            Some((pid, E::Autogroup, _)) => {
                let p = self.proc_of(pid)?;
                crate::sched::proc_sched_autogroup_write(&p, b)
            }
            Some((pid, E::AttrFile, idx)) => {
                if (idx as usize) >= ATTR_FILES.len() { return Err(ENOENT); }
                crate::selinux::proc_attr_write(pid, ATTR_FILES[idx as usize], b)
            }
            Some(_) => Err(EACCES),
            None => self.base.write(ino, 0, b),
        }
    }
    fn create(&self, _: Ino, _: &str, _: u32, _: u32) -> vfs::Result<Ino> { Err(EACCES) }
    fn mkdir(&self, _: Ino, _: &str, _: u32) -> vfs::Result<Ino> { Err(EACCES) }
    fn unlink(&self, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    fn rmdir(&self, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    fn rename(&self, _: Ino, _: &str, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    fn symlink(&self, _: Ino, _: &str, _: &str) -> vfs::Result<Ino> { Err(EACCES) }
    fn link(&self, _: Ino, _: Ino, _: &str) -> vfs::Result<()> { Err(EACCES) }
    /// O_TRUNC on a proc file is not an error (fopen("w") does it): a size
    /// change is ignored, anything else refused.
    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        if ino & (NET_SYS_BIT | NET_PROC_BIT) != 0 || (ino != 0 && (ino == self.sys_net_ino || ino == self.proc_net_ino)) {
            if a.mode.is_none() && a.uid.is_none() && a.gid.is_none() { return Ok(()); }
            return Err(EPERM);
        }
        if a.mode.is_none() && a.uid.is_none() && a.gid.is_none() { Ok(()) } else { Err(EPERM) }
    }
    fn statfs(&self) -> StatFs { self.base.statfs() }
}

// ---- /dev/kmsg & /proc/kmsg ring buffer -------------------------------------------------

#[derive(Clone)]
struct KmsgRecord {
    #[allow(dead_code)]
    seq: u64,
    ts_us: u64,
    level: u8,
    text: String,
}

struct KmsgRing {
    records: VecDeque<KmsgRecord>,
    next_seq: u64,
    #[allow(dead_code)]
    read_seq: u64,
    synced_bytes: usize,
}

fn proc_find_byte(b: &[u8], target: u8) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < b@.len(),
{
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == target { return Some(i); }
        i += 1;
    }
    None
}

fn proc_bytes_lossy_trimmed(b: &[u8], trim_cr_nl: bool) -> String {
    let mut end = b.len();
    if trim_cr_nl {
        while end > 0 && (b[end - 1] == b'\r' || b[end - 1] == b'\n')
            invariant 0 <= end <= b@.len(),
            decreases end,
        {
            end -= 1;
        }
    } else {
        while end > 0 && b[end - 1] == b'\r'
            invariant 0 <= end <= b@.len(),
            decreases end,
        {
            end -= 1;
        }
    }
    let slice = &b[..end];
    if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(slice) {
        return s;
    }
    let mut out = String::new();
    let mut i: usize = 0;
    while i < slice.len()
        invariant 0 <= i <= slice@.len(),
        decreases slice@.len() - i,
    {
        let ch = slice[i];
        if ch < 0x80 {
            out.push(ch as char);
        } else {
            out.push('\u{FFFD}');
        }
        i += 1;
    }
    out
}

fn proc_parse_kmsg_ts(inside: &[u8]) -> Option<u64> {
    let ts_str = vfs::vops::bytes_slice_to_utf8_string(inside).ok()?;
    let trimmed = vfs::vops::str_trim(ts_str.as_str());
    let tb = trimmed.as_bytes();
    let tblen = tb.len();
    let dot = proc_find_byte(tb, b'.')?;
    if dot >= tblen { return None; }
    let sb = vfs::vops::bytes_trim(&tb[..dot]);
    let ub = vfs::vops::bytes_trim(&tb[dot + 1..]);
    let sec = vfs::vops::parse_u64_dec(sb)?;
    let usec = vfs::vops::parse_u64_dec(ub)?;
    Some(sec.saturating_mul(1_000_000).saturating_add(usec))
}

impl KmsgRing {
    fn sync_console(&mut self) {
        let mut raw = Vec::new();
        crate::console::log_read(true, false, false, &mut raw, 65536);
        if raw.len() < self.synced_bytes {
            self.synced_bytes = 0;
        }
        if raw.len() == self.synced_bytes {
            return;
        }
        let slice = &raw.as_slice()[self.synced_bytes..];
        let slen = slice.len();
        let mut start = 0usize;
        while start < slen
            invariant
                0 <= start <= slen,
                slen == slice@.len(),
                slen <= usize::MAX,
            decreases slen - start,
        {
            let Some(rel_nl) = proc_find_byte(&slice[start..], b'\n') else { break; };
            let end = start + rel_nl;
            let line = &slice[start..end];
            start = end + 1;
            self.synced_bytes = self.synced_bytes.saturating_add(rel_nl + 1);
            if line.is_empty() {
                continue;
            }
            let (lvl, p_off) = parse_kmsg_priority(line);
            let llen = line.len();
            if p_off > llen {
                continue;
            }
            let rest = &line[p_off..];
            let rlen = rest.len();
            let (ts_us, body) = if vfs::vops::bytes_starts_with(rest, b"[") {
                if let Some(cl) = proc_find_byte(rest, b']') {
                    let parsed_us = if 1usize <= cl && cl < rlen {
                        match proc_parse_kmsg_ts(&rest[1..cl]) {
                            Some(v) => v,
                            None => crate::time::now_ns() / 1000,
                        }
                    } else {
                        crate::time::now_ns() / 1000
                    };
                    let after = if cl < rlen { &rest[cl + 1..] } else { &rest[rlen..] };
                    let trimmed = if vfs::vops::bytes_starts_with(after, b" ") { &after[1..] } else { after };
                    (parsed_us, trimmed)
                } else {
                    (crate::time::now_ns() / 1000, rest)
                }
            } else {
                (crate::time::now_ns() / 1000, rest)
            };
            let text = proc_bytes_lossy_trimmed(body, false);
            if self.records.len() >= 512 {
                self.records.pop_front();
            }
            let seq = self.next_seq;
            self.next_seq = self.next_seq.saturating_add(1);
            self.records.push_back(KmsgRecord { seq, ts_us, level: lvl, text });
        }
    }
}

pub fn proc_fd_target(fs_name: &str, ino: Ino) -> Option<(u32, i32)> {
    if !vfs::vops::str_eq(fs_name, "proc") {
        return None;
    }
    match dec(ino) {
        Some((pid, E::FdTarget, idx)) => Some((pid, idx as i32)),
        _ => None,
    }
}

exec static KMSG_CLASS: LockClass = LockClass::new("kmsg_ring");
exec static KMSG_WQ_CLASS: LockClass = LockClass::new("kmsg_wq");
exec static KMSG_RING: SpinLock<KmsgRing> = SpinLock::new(&KMSG_CLASS, KmsgRing {
    records: VecDeque::new(),
    next_seq: 0,
    read_seq: 0,
    synced_bytes: 0,
});
exec static KMSG_WQ: WaitQueue = WaitQueue::with_class(&KMSG_WQ_CLASS);
pub exec static CONSOLE_LOGLEVEL: AtomicU32Cell = AtomicU32Cell::new(7);

const KMSG_TX_CAP: usize = 65536;
struct KmsgTxRing {
    buf: [u8; 65536],
    head: usize,
    tail: usize,
    len: usize,
}

impl KmsgTxRing {
    const fn new() -> Self {
        KmsgTxRing { buf: [0u8; 65536], head: 0, tail: 0, len: 0 }
    }

    fn push_slice(&mut self, b: &[u8]) -> bool {
        if self.head >= KMSG_TX_CAP || self.tail >= KMSG_TX_CAP || self.len > KMSG_TX_CAP {
            self.head = 0;
            self.tail = 0;
            self.len = 0;
        }
        let n = b.len();
        if n == 0 {
            return true;
        }
        if KMSG_TX_CAP - self.len < n {
            return false;
        }
        let mut i: usize = 0;
        while i < n
            invariant
                n == b@.len(),
                0 <= i <= n,
                self.tail < KMSG_TX_CAP,
                self.len <= KMSG_TX_CAP,
            decreases n - i,
        {
            self.buf[self.tail] = b[i];
            self.tail = if self.tail + 1 >= KMSG_TX_CAP { 0 } else { self.tail + 1 };
            if self.len < KMSG_TX_CAP {
                self.len += 1;
            }
            i += 1;
        }
        true
    }

    fn pop_into(&mut self, out: &mut [u8; 512]) -> (n: usize)
        ensures
            n <= 512usize,
    {
        if self.head >= KMSG_TX_CAP || self.tail >= KMSG_TX_CAP || self.len > KMSG_TX_CAP {
            self.head = 0;
            self.tail = 0;
            self.len = 0;
            return 0;
        }
        let mut n: usize = 0;
        while n < 512 && self.len > 0
            invariant
                0 <= n <= 512usize,
                self.head < KMSG_TX_CAP,
                self.len <= KMSG_TX_CAP,
            decreases 512usize - n,
        {
            out[n] = self.buf[self.head];
            self.head = if self.head + 1 >= KMSG_TX_CAP { 0 } else { self.head + 1 };
            self.len -= 1;
            n += 1;
        }
        n
    }
}

exec static KMSG_TX_CLASS: LockClass = LockClass::new("kmsg_tx");
exec static KMSG_TX_WQ_CLASS: LockClass = LockClass::new("kmsg_tx_wq");
exec static KMSG_TX_RING: SpinLock<KmsgTxRing> = SpinLock::new(&KMSG_TX_CLASS, KmsgTxRing::new());
exec static KMSG_TX_WQ: WaitQueue = WaitQueue::with_class(&KMSG_TX_WQ_CLASS);
exec static KMSG_TX_LEN: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static KMSG_TX_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

fn kmsg_tx_drain_one() -> usize {
    let mut chunk = [0u8; 512];
    let n = {
        let mut r = KMSG_TX_RING.lock_irqsave();
        let got = r.pop_into(&mut chunk);
        KMSG_TX_LEN.store(r.len);
        got
    };
    if n > 0 && n <= 512 {
        crate::console::write_bytes(&chunk[..n]);
    }
    n
}

#[verifier::exec_allows_no_decreases_clause]
fn kmsg_console_loop() {
    while KMSG_TX_ACTIVE.load_relaxed() {
        KMSG_TX_WQ.wait_until(|| KMSG_TX_LEN.load() > 0 || !KMSG_TX_ACTIVE.load_relaxed());
        if !KMSG_TX_ACTIVE.load_relaxed() {
            break;
        }
        while KMSG_TX_ACTIVE.load_relaxed() && kmsg_tx_drain_one() > 0 {}
    }
}

pub fn start_kmsg_console_thread() {
    if !KMSG_TX_ACTIVE.swap(true) {
        let _ = crate::sched::spawn("kconsole", 0, || kmsg_console_loop());
    }
}

pub fn flush_kmsg_console_sync() {
    KMSG_TX_ACTIVE.store(false);
    KMSG_TX_WQ.wake_all();
    let mut iters: usize = 0;
    while iters < 256
        invariant 0 <= iters <= 256usize,
        decreases 256usize - iters,
    {
        if kmsg_tx_drain_one() == 0 {
            break;
        }
        iters += 1;
    }
}

pub fn flush_kmsg_console_panic() {
    KMSG_TX_ACTIVE.store(false);
    let mut iters: usize = 0;
    while iters < 256
        invariant 0 <= iters <= 256usize,
        decreases 256usize - iters,
    {
        let mut chunk = [0u8; 512];
        let n = match KMSG_TX_RING.try_lock_irqsave() {
            Some(mut r) => {
                let got = r.pop_into(&mut chunk);
                KMSG_TX_LEN.store(r.len);
                got
            }
            None => 0,
        };
        if n == 0 || n > 512 {
            break;
        }
        crate::console::write_bytes(&chunk[..n]);
        iters += 1;
    }
}

pub fn kmsg_write(bytes: &[u8]) -> vfs::Result<usize> {
    if bytes.is_empty() || bytes.len() > 2048 {
        return Err(EINVAL);
    }
    let (lvl, start) = parse_kmsg_priority(bytes);
    let body = proc_bytes_lossy_trimmed(&bytes[start..], true);
    let ts_us = crate::time::now_ns() / 1000;
    {
        let mut k = KMSG_RING.lock_irqsave();
        k.sync_console();
        if k.records.len() >= 512 {
            k.records.pop_front();
        }
        let seq = k.next_seq;
        k.next_seq = k.next_seq.saturating_add(1);
        k.records.push_back(KmsgRecord { seq, ts_us, level: lvl, text: body.clone() });
    }
    KMSG_WQ.wake_all();
    crate::anon::global_poll_hub().notify();
    if (lvl as u32) < CONSOLE_LOGLEVEL.load_relaxed() {
        let mut con = String::from("[");
        vfs::vops::push_dec_u64_padded(&mut con, ts_us / 1_000_000, 5, ' ');
        con.push('.');
        vfs::vops::push_dec_u64_padded(&mut con, ts_us % 1_000_000, 6, '0');
        con.push_str("] ");
        con.push_str(body.as_str());
        con.push('\n');
        let cbytes = con.as_str().as_bytes();
        let queued = if KMSG_TX_ACTIVE.load_relaxed() {
            let ok = {
                let mut r = KMSG_TX_RING.lock_irqsave();
                let pushed = r.push_slice(cbytes);
                if pushed {
                    KMSG_TX_LEN.store(r.len);
                }
                pushed
            };
            if ok {
                KMSG_TX_WQ.wake_one();
            }
            ok
        } else {
            false
        };
        if !queued {
            crate::console::write_bytes(cbytes);
        }
    }
    Ok(bytes.len())
}

pub fn kmsg_proc_read() -> String {
    let mut kg = KMSG_RING.lock_irqsave();
    let k = kg.borrow_mut();
    k.sync_console();
    let mut out = String::new();
    let rlen = k.records.len();
    let mut ri: usize = 0;
    while ri < rlen
        invariant
            0 <= ri <= rlen,
            rlen == k.records@.len(),
        decreases rlen - ri,
    {
        let r = &k.records[ri];
        out.push('<');
        vfs::vops::push_dec_u64(&mut out, r.level as u64);
        out.push_str(">[");
        vfs::vops::push_dec_u64_padded(&mut out, r.ts_us / 1_000_000, 5, ' ');
        out.push('.');
        vfs::vops::push_dec_u64_padded(&mut out, r.ts_us % 1_000_000, 6, '0');
        out.push_str("] ");
        out.push_str(r.text.as_str());
        out.push('\n');
        ri += 1;
    }
    out
}

exec static PROC_KMSG_INO: AtomicU64Cell = AtomicU64Cell::new(0);
exec static PROC_KMSG_FILE_CLASS: LockClass = LockClass::new("proc_kmsg_file");

pub fn set_proc_kmsg_ino(ino: Ino) {
    PROC_KMSG_INO.store(ino);
}

pub fn is_proc_kmsg(fs_name: &str, ino: Ino) -> bool {
    ino != 0 && ino == PROC_KMSG_INO.load_relaxed() && vfs::vops::str_eq(fs_name, "proc")
}

struct ProcKmsgFile {
    next_seq: SpinLock<u64>,
}

pub fn open_proc_kmsg_dev() -> CharDeviceHandle {
    let first = {
        let mut kg = KMSG_RING.lock_irqsave();
        let k = kg.borrow_mut();
        k.sync_console();
        match vfs::vops::vecdeque_front(&k.records) {
            Some(r) => r.seq,
            None => k.next_seq,
        }
    };
    CharDeviceHandle::new(Arc::new(ProcKmsgFile {
        next_seq: SpinLock::new(&PROC_KMSG_FILE_CLASS, first),
    }))
}

impl CharDevice for ProcKmsgFile {
    fn poll(&self) -> u16 {
        let seq = *self.next_seq.lock_irqsave();
        let mut kg = KMSG_RING.lock_irqsave();
        let k = kg.borrow_mut();
        k.sync_console();
        if seq < k.next_seq { 1u16 } else { 0u16 }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read(&self, _off: u64, buf: &mut [u8], nb: bool) -> vfs::Result<usize> {
        if buf.is_empty() {
            return Ok(0);
        }
        loop {
            let mut sg = self.next_seq.lock_irqsave();
            let mut kg = KMSG_RING.lock_irqsave();
            let k = kg.borrow_mut();
            k.sync_console();
            let first = match vfs::vops::vecdeque_front(&k.records) {
                Some(r) => r.seq,
                None => k.next_seq,
            };
            let old_seq = *sg;
            let cur_seq = if old_seq < first {
                *sg = first;
                first
            } else {
                old_seq
            };
            if cur_seq < k.next_seq {
                let mut copied: usize = 0;
                let rlen = k.records.len();
                let diff = cur_seq - first;
                let mut idx: usize = if diff <= (rlen as u64) { diff as usize } else { rlen };
                while idx < rlen
                    invariant
                        0usize <= idx <= rlen,
                        rlen == k.records@.len(),
                        0usize <= copied <= buf@.len(),
                    decreases rlen - idx,
                {
                    let r = &k.records[idx];
                    let mut line = String::from("<");
                    vfs::vops::push_dec_u64(&mut line, r.level as u64);
                    line.push_str(">[");
                    vfs::vops::push_dec_u64_padded(&mut line, r.ts_us / 1_000_000, 5, ' ');
                    line.push('.');
                    vfs::vops::push_dec_u64_padded(&mut line, r.ts_us % 1_000_000, 6, '0');
                    line.push_str("] ");
                    line.push_str(r.text.as_str());
                    line.push('\n');
                    let rb = line.as_str().as_bytes();
                    let rbl = rb.len();
                    if copied == 0 && rbl > buf.len() {
                        let take = buf.len();
                        vfs::vops::slice_copy(&mut buf[..take], &rb[..take]);
                        copied = take;
                        *sg = r.seq.saturating_add(1);
                        break;
                    } else if rbl <= buf.len() - copied {
                        vfs::vops::slice_copy(&mut buf[copied..copied + rbl], rb);
                        copied += rbl;
                        *sg = r.seq.saturating_add(1);
                        idx += 1;
                    } else {
                        break;
                    }
                }
                return Ok(copied);
            }
            let wait_seq = cur_seq;
            vfs::vops::drop_val(kg);
            vfs::vops::drop_val(sg);
            if nb {
                return Err(EAGAIN);
            }
            if crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
            KMSG_WQ.wait_until(|| {
                let mut kg2 = KMSG_RING.lock_irqsave();
                let k2 = kg2.borrow_mut();
                k2.sync_console();
                k2.next_seq > wait_seq || crate::signal::pending_for_current()
            });
        }
    }

    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> {
        Err(EIO)
    }
}

} // verus!
