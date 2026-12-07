// SPDX-License-Identifier: Apache-2.0
//! BSD process accounting (`acct(2)`, `kernel/acct.c`): v3 64-byte records.
extern crate alloc;
use crate::process::{current_process, Process};
use sync::hooks::AtomicBoolCell;
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use vfs::errno::*;
use vfs::vops::str_starts_with;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

const CAP_SYS_PACCT: u32 = 20;

pub const ACCT_VERSION: u8 = 3;
#[allow(dead_code)]
pub const ACCT_RECORD_SIZE: usize = 64;
#[allow(dead_code)]
pub const ACCT_COMM_SIZE: usize = 16;
pub const ACCT_MAX_COMM_BYTES: usize = 15;
pub const ACCT_AFORK: u8 = 0x01;
pub const ACCT_ASU: u8 = 0x02;
pub const ACCT_AGROUP: u8 = 0x20;

#[allow(dead_code)]
pub const COMP_T_MANT_MASK: u64 = 0x1fff;
#[allow(dead_code)]
pub const COMP_T_MAX_EXP: u16 = 7;
#[allow(dead_code)]
pub const COMP_T_MAX_VAL: u64 = 0x1fffu64 << 21u64;

#[allow(dead_code)]
pub const COMP2_T_MANT_MASK: u64 = 0xfffff;
#[allow(dead_code)]
pub const COMP2_T_MAX_EXP: u32 = 31;

pub open spec fn spec_comp_t_exp(c: u16) -> u16 {
    c >> 13u16
}

pub open spec fn spec_comp_t_mant(c: u16) -> u16 {
    c & 0x1fffu16
}

pub open spec fn spec_decode_comp_t(c: u16) -> u64 {
    ((spec_comp_t_mant(c) as u64) << ((3u16 * spec_comp_t_exp(c)) as u64))
}

pub open spec fn spec_comp2_t_exp(c: u32) -> u32 {
    (c >> 20u32) & 0x1fu32
}

pub open spec fn spec_comp2_t_mant(c: u32) -> u32 {
    c & 0xfffffu32
}

pub open spec fn spec_decode_comp2_t(c: u32) -> u64 {
    ((spec_comp2_t_mant(c) as u64) << ((3u32 * spec_comp2_t_exp(c)) as u64))
}

pub open spec fn spec_le16_bytes(b0: u8, b1: u8) -> u16 {
    (b0 as u16) | ((b1 as u16) << 8u16)
}

pub open spec fn spec_le32_bytes(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)
}

pub proof fn lemma_comp_t_shift_step(orig: u64, v_cur: u64, exp: u16)
    requires
        exp < 7u16,
        v_cur == (orig >> ((3u16 * exp) as u64)),
    ensures
        (v_cur >> 3u64) == (orig >> ((3u16 * ((exp + 1u16) as u16)) as u64)),
{
    assert((v_cur >> 3u64) == (orig >> ((3u16 * ((exp + 1u16) as u16)) as u64))) by (bit_vector)
        requires
            exp < 7u16,
            v_cur == (orig >> ((3u16 * exp) as u64));
}

pub proof fn lemma_comp_t_pack(exp: u16, v_cur: u64, orig: u64)
    requires
        exp <= 7u16,
        v_cur == (orig >> ((3u16 * exp) as u64)),
        v_cur <= 0x1fffu64,
    ensures
        ({
            let c: u16 = ((exp << 13u16) | ((v_cur as u16) & 0x1fffu16));
            let decoded: u64 = ((c & 0x1fffu16) as u64) << ((3u16 * (c >> 13u16)) as u64);
            (c >> 13u16) == exp
                && (c & 0x1fffu16) == (v_cur as u16)
                && decoded <= orig
                && (orig - decoded) < (1u64 << ((3u16 * exp) as u64))
                && (exp == 0u16 ==> (c == (orig as u16) && decoded == orig))
        }),
{
    let c: u16 = (exp << 13u16) | ((v_cur as u16) & 0x1fffu16);
    assert((c >> 13u16) == exp && (c & 0x1fffu16) == (v_cur as u16)) by (bit_vector)
        requires
            exp <= 7u16,
            v_cur <= 0x1fffu64,
            c == ((exp << 13u16) | ((v_cur as u16) & 0x1fffu16));
    let decoded: u64 = ((c & 0x1fffu16) as u64) << ((3u16 * (c >> 13u16)) as u64);
    assert(decoded <= orig && (orig - decoded) < (1u64 << ((3u16 * exp) as u64))) by (bit_vector)
        requires
            exp <= 7u16,
            v_cur == (orig >> ((3u16 * exp) as u64)),
            v_cur <= 0x1fffu64,
            (c >> 13u16) == exp,
            (c & 0x1fffu16) == (v_cur as u16),
            decoded == (((c & 0x1fffu16) as u64) << ((3u16 * (c >> 13u16)) as u64));
    assert(exp == 0u16 ==> (c == (orig as u16) && decoded == orig)) by (bit_vector)
        requires
            exp <= 7u16,
            v_cur == (orig >> ((3u16 * exp) as u64)),
            v_cur <= 0x1fffu64,
            c == ((exp << 13u16) | ((v_cur as u16) & 0x1fffu16)),
            decoded == (((c & 0x1fffu16) as u64) << ((3u16 * (c >> 13u16)) as u64));
}

pub proof fn lemma_le16_roundtrip(x: u16)
    ensures
        spec_le16_bytes((x & 0xffu16) as u8, ((x >> 8u16) & 0xffu16) as u8) == x,
{
    let b0: u8 = (x & 0xffu16) as u8;
    let b1: u8 = ((x >> 8u16) & 0xffu16) as u8;
    assert(((b0 as u16) | ((b1 as u16) << 8u16)) == x) by (bit_vector)
        requires
            b0 == ((x & 0xffu16) as u8),
            b1 == (((x >> 8u16) & 0xffu16) as u8);
}

pub proof fn lemma_le32_roundtrip(x: u32)
    ensures
        spec_le32_bytes(
            (x & 0xffu32) as u8,
            ((x >> 8u32) & 0xffu32) as u8,
            ((x >> 16u32) & 0xffu32) as u8,
            ((x >> 24u32) & 0xffu32) as u8,
        ) == x,
{
    let b0: u8 = (x & 0xffu32) as u8;
    let b1: u8 = ((x >> 8u32) & 0xffu32) as u8;
    let b2: u8 = ((x >> 16u32) & 0xffu32) as u8;
    let b3: u8 = ((x >> 24u32) & 0xffu32) as u8;
    assert(((b0 as u32) | ((b1 as u32) << 8u32) | ((b2 as u32) << 16u32) | ((b3 as u32) << 24u32)) == x) by (bit_vector)
        requires
            b0 == ((x & 0xffu32) as u8),
            b1 == (((x >> 8u32) & 0xffu32) as u8),
            b2 == (((x >> 16u32) & 0xffu32) as u8),
            b3 == (((x >> 24u32) & 0xffu32) as u8);
}

pub fn encode_comp_t(v_in: u64) -> (c: u16)
    ensures
        spec_comp_t_exp(c) <= COMP_T_MAX_EXP,
        (spec_comp_t_mant(c) as u64) <= COMP_T_MANT_MASK,
        c == ((spec_comp_t_exp(c) << 13u16) | spec_comp_t_mant(c)),
        v_in <= COMP_T_MAX_VAL ==> (
            spec_decode_comp_t(c) <= v_in
            && (v_in - spec_decode_comp_t(c)) < (1u64 << ((3u16 * spec_comp_t_exp(c)) as u64))
        ),
        v_in <= COMP_T_MANT_MASK ==> (
            spec_comp_t_exp(c) == 0u16
            && c == (v_in as u16)
            && spec_decode_comp_t(c) == v_in
        ),
{
    let mut v = v_in;
    let mut exp: u16 = 0;
    proof {
        assert((v_in >> 0u64) == v_in) by (bit_vector);
        assert((COMP_T_MAX_VAL >> 0u64) == COMP_T_MAX_VAL) by (bit_vector);
    }
    while v > 0x1fff && exp < 7
        invariant
            exp <= 7u16,
            v <= v_in,
            v == (v_in >> ((3u16 * exp) as u64)),
            v_in <= COMP_T_MANT_MASK ==> exp == 0u16,
            v_in <= COMP_T_MAX_VAL ==> (v <= (COMP_T_MAX_VAL >> ((3u16 * exp) as u64))),
        decreases 7u16 - exp,
    {
        proof {
            assert((v >> 3u64) <= v) by (bit_vector);
            lemma_comp_t_shift_step(v_in, v, exp);
            if v_in <= COMP_T_MAX_VAL {
                assert((v >> 3u64) <= (COMP_T_MAX_VAL >> ((3u16 * ((exp + 1u16) as u16)) as u64))) by (bit_vector)
                    requires
                        exp < 7u16,
                        v_in <= (0x1fffu64 << 21u64),
                        v == (v_in >> ((3u16 * exp) as u64));
            }
        }
        v >>= 3;
        exp += 1;
    }
    let masked = v & 0x1fff;
    proof {
        assert(masked <= 0x1fffu64) by (bit_vector)
            requires masked == (v & 0x1fffu64);
    }
    let mant = masked as u16;
    let c = (exp << 13) | mant;
    proof {
        assert(COMP_T_MANT_MASK <= COMP_T_MAX_VAL) by (bit_vector);
        assert((c >> 13u16) == exp && (c & 0x1fffu16) == mant
            && (((c >> 13u16) << 13u16) | (c & 0x1fffu16)) == c) by (bit_vector)
            requires
                exp <= 7u16,
                mant <= 0x1fffu16,
                c == ((exp << 13u16) | mant);
        if v_in <= COMP_T_MAX_VAL {
            if exp == 7u16 {
                assert((COMP_T_MAX_VAL >> 21u64) == 0x1fffu64) by (bit_vector);
            }
            assert(mant == ((v as u16) & 0x1fffu16)) by (bit_vector)
                requires
                    v <= 0x1fffu64,
                    masked == (v & 0x1fffu64),
                    mant == (masked as u16);
            lemma_comp_t_pack(exp, v, v_in);
        }
    }
    c
}

pub proof fn lemma_comp2_t_shift_step(orig: u64, v_cur: u64, exp: u32)
    requires
        exp < 15u32,
        v_cur == (orig >> ((3u32 * exp) as u64)),
    ensures
        (v_cur >> 3u64) == (orig >> ((3u32 * ((exp + 1u32) as u32)) as u64)),
{
    assert((v_cur >> 3u64) == (orig >> ((3u32 * ((exp + 1u32) as u32)) as u64))) by (bit_vector)
        requires
            exp < 15u32,
            v_cur == (orig >> ((3u32 * exp) as u64));
}

pub proof fn lemma_comp2_t_pack(exp: u32, v_cur: u64, orig: u64)
    requires
        exp <= 15u32,
        v_cur == (orig >> ((3u32 * exp) as u64)),
        v_cur <= 0xfffffu64,
    ensures
        ({
            let c: u32 = ((exp << 20u32) | ((v_cur as u32) & 0xfffffu32));
            let decoded: u64 = ((c & 0xfffffu32) as u64) << ((3u32 * ((c >> 20u32) & 0x1fu32)) as u64);
            ((c >> 20u32) & 0x1fu32) == exp
                && (c & 0xfffffu32) == (v_cur as u32)
                && c <= 0x01ff_ffffu32
                && decoded <= orig
                && (orig - decoded) < (1u64 << ((3u32 * exp) as u64))
                && (exp == 0u32 ==> (c == (orig as u32) && decoded == orig))
        }),
{
    let c: u32 = (exp << 20u32) | ((v_cur as u32) & 0xfffffu32);
    assert(((c >> 20u32) & 0x1fu32) == exp
        && (c & 0xfffffu32) == (v_cur as u32)
        && c <= 0x01ff_ffffu32) by (bit_vector)
        requires
            exp <= 15u32,
            v_cur <= 0xfffffu64,
            c == ((exp << 20u32) | ((v_cur as u32) & 0xfffffu32));
    let decoded: u64 = ((c & 0xfffffu32) as u64) << ((3u32 * ((c >> 20u32) & 0x1fu32)) as u64);
    assert(decoded <= orig && (orig - decoded) < (1u64 << ((3u32 * exp) as u64))) by (bit_vector)
        requires
            exp <= 15u32,
            v_cur == (orig >> ((3u32 * exp) as u64)),
            v_cur <= 0xfffffu64,
            ((c >> 20u32) & 0x1fu32) == exp,
            (c & 0xfffffu32) == (v_cur as u32),
            decoded == (((c & 0xfffffu32) as u64) << ((3u32 * ((c >> 20u32) & 0x1fu32)) as u64));
    assert(exp == 0u32 ==> (c == (orig as u32) && decoded == orig)) by (bit_vector)
        requires
            exp <= 15u32,
            v_cur == (orig >> ((3u32 * exp) as u64)),
            v_cur <= 0xfffffu64,
            c == ((exp << 20u32) | ((v_cur as u32) & 0xfffffu32)),
            decoded == (((c & 0xfffffu32) as u64) << ((3u32 * ((c >> 20u32) & 0x1fu32)) as u64));
}

#[allow(dead_code)]
pub fn encode_comp2_t(v_in: u64) -> (c: u32)
    ensures
        spec_comp2_t_exp(c) <= 15u32,
        spec_comp2_t_exp(c) <= COMP2_T_MAX_EXP,
        (spec_comp2_t_mant(c) as u64) <= COMP2_T_MANT_MASK,
        c <= 0x01ff_ffffu32,
        spec_decode_comp2_t(c) <= v_in,
        (v_in - spec_decode_comp2_t(c)) < (1u64 << ((3u32 * spec_comp2_t_exp(c)) as u64)),
        v_in <= COMP2_T_MANT_MASK ==> (
            spec_comp2_t_exp(c) == 0u32
            && c == (v_in as u32)
            && spec_decode_comp2_t(c) == v_in
        ),
{
    let mut v = v_in;
    let mut exp: u32 = 0;
    proof {
        assert((v_in >> 0u64) == v_in) by (bit_vector);
    }
    while v > 0xfffff && exp < 31
        invariant
            exp <= 15u32,
            v <= v_in,
            v == (v_in >> ((3u32 * exp) as u64)),
            v_in <= COMP2_T_MANT_MASK ==> exp == 0u32,
        decreases 31u32 - exp,
    {
        proof {
            assert((v >> 3u64) <= v) by (bit_vector);
            assert(exp < 15u32) by (bit_vector)
                requires
                    v > 0xfffffu64,
                    exp <= 15u32,
                    v == (v_in >> ((3u32 * exp) as u64));
            lemma_comp2_t_shift_step(v_in, v, exp);
        }
        v >>= 3;
        exp += 1;
    }
    let masked = v & 0xfffff;
    proof {
        assert(masked <= 0xfffffu64) by (bit_vector)
            requires masked == (v & 0xfffffu64);
    }
    let mant = masked as u32;
    let c = (exp << 20) | mant;
    proof {
        assert(v <= 0xfffffu64) by (bit_vector)
            requires
                exp <= 15u32,
                !(v > 0xfffffu64 && exp < 31u32),
                v == (v_in >> ((3u32 * exp) as u64));
        assert(mant == ((v as u32) & 0xfffffu32)) by (bit_vector)
            requires
                v <= 0xfffffu64,
                masked == (v & 0xfffffu64),
                mant == (masked as u32);
        lemma_comp2_t_pack(exp, v, v_in);
    }
    c
}

pub const fn acct_free_space_ok(blocks: u64, bfree: u64) -> (ok: bool)
    ensures
        blocks == 0u64 ==> ok,
        (blocks > 0u64 && blocks <= u64::MAX / 2u64 && bfree <= u64::MAX / 100u64)
            ==> (ok <==> (bfree * 100u64 >= blocks * 2u64)),
{
    if blocks == 0 {
        return true;
    }
    let lhs = if bfree <= u64::MAX / 100 { bfree * 100 } else { u64::MAX };
    let rhs = if blocks <= u64::MAX / 2 { blocks * 2 } else { u64::MAX };
    lhs >= rhs
}

pub const fn encode_acct_flags(did_exec: bool, is_root: bool) -> (flags: u8)
    ensures
        (flags & ACCT_AGROUP) != 0u8,
        ((flags & ACCT_AFORK) != 0u8) == !did_exec,
        ((flags & ACCT_ASU) != 0u8) == is_root,
        (flags & !(ACCT_AGROUP | ACCT_AFORK | ACCT_ASU)) == 0u8,
{
    let b_exec: u8 = if !did_exec { ACCT_AFORK } else { 0 };
    let b_root: u8 = if is_root { ACCT_ASU } else { 0 };
    let f: u8 = (ACCT_AGROUP | b_exec) | b_root;
    proof {
        assert((f & 0x20u8) != 0u8
            && (((f & 0x01u8) != 0u8) == !did_exec)
            && (((f & 0x02u8) != 0u8) == is_root)
            && ((f & !(0x20u8 | 0x01u8 | 0x02u8)) == 0u8)) by (bit_vector)
            requires
                b_exec == (if !did_exec { 0x01u8 } else { 0u8 }),
                b_root == (if is_root { 0x02u8 } else { 0u8 }),
                f == ((0x20u8 | b_exec) | b_root);
    }
    f
}

pub fn build_acct_v3_record(
    ac_flag: u8,
    ctty: u16,
    exit_status: u32,
    uid: u32,
    gid: u32,
    pid: u32,
    ppid: u32,
    btime_s: u32,
    etime_bits: u32,
    utime: u16,
    stime: u16,
    mem: u16,
    comm: &[u8],
) -> (rec: [u8; 64])
    ensures
        rec@.len() == ACCT_RECORD_SIZE,
        rec@[0] == ac_flag,
        rec@[1] == ACCT_VERSION,
        spec_le16_bytes(rec@[2], rec@[3]) == ctty,
        spec_le32_bytes(rec@[4], rec@[5], rec@[6], rec@[7]) == exit_status,
        spec_le32_bytes(rec@[8], rec@[9], rec@[10], rec@[11]) == uid,
        spec_le32_bytes(rec@[12], rec@[13], rec@[14], rec@[15]) == gid,
        spec_le32_bytes(rec@[16], rec@[17], rec@[18], rec@[19]) == pid,
        spec_le32_bytes(rec@[20], rec@[21], rec@[22], rec@[23]) == ppid,
        spec_le32_bytes(rec@[24], rec@[25], rec@[26], rec@[27]) == btime_s,
        spec_le32_bytes(rec@[28], rec@[29], rec@[30], rec@[31]) == etime_bits,
        spec_le16_bytes(rec@[32], rec@[33]) == utime,
        spec_le16_bytes(rec@[34], rec@[35]) == stime,
        spec_le16_bytes(rec@[36], rec@[37]) == mem,
        forall|k: int| 38 <= k < 48 ==> (#[trigger] rec@[k]) == 0u8,
        ({
            let clen: int = if comm@.len() < (ACCT_MAX_COMM_BYTES as nat) { comm@.len() as int } else { ACCT_MAX_COMM_BYTES as int };
            (forall|k: int| 0 <= k < clen ==> rec@[48 + k] == (#[trigger] comm@[k]))
                && (forall|idx: int| 48 + clen <= idx < 64 ==> (#[trigger] rec@[idx]) == 0u8)
                && rec@[63] == 0u8
        }),
{
    let clen = if comm.len() < ACCT_MAX_COMM_BYTES { comm.len() } else { ACCT_MAX_COMM_BYTES };
    let rec: [u8; 64] = [
        ac_flag,
        ACCT_VERSION,
        (ctty & 0xff) as u8,
        ((ctty >> 8) & 0xff) as u8,
        (exit_status & 0xff) as u8,
        ((exit_status >> 8) & 0xff) as u8,
        ((exit_status >> 16) & 0xff) as u8,
        ((exit_status >> 24) & 0xff) as u8,
        (uid & 0xff) as u8,
        ((uid >> 8) & 0xff) as u8,
        ((uid >> 16) & 0xff) as u8,
        ((uid >> 24) & 0xff) as u8,
        (gid & 0xff) as u8,
        ((gid >> 8) & 0xff) as u8,
        ((gid >> 16) & 0xff) as u8,
        ((gid >> 24) & 0xff) as u8,
        (pid & 0xff) as u8,
        ((pid >> 8) & 0xff) as u8,
        ((pid >> 16) & 0xff) as u8,
        ((pid >> 24) & 0xff) as u8,
        (ppid & 0xff) as u8,
        ((ppid >> 8) & 0xff) as u8,
        ((ppid >> 16) & 0xff) as u8,
        ((ppid >> 24) & 0xff) as u8,
        (btime_s & 0xff) as u8,
        ((btime_s >> 8) & 0xff) as u8,
        ((btime_s >> 16) & 0xff) as u8,
        ((btime_s >> 24) & 0xff) as u8,
        (etime_bits & 0xff) as u8,
        ((etime_bits >> 8) & 0xff) as u8,
        ((etime_bits >> 16) & 0xff) as u8,
        ((etime_bits >> 24) & 0xff) as u8,
        (utime & 0xff) as u8,
        ((utime >> 8) & 0xff) as u8,
        (stime & 0xff) as u8,
        ((stime >> 8) & 0xff) as u8,
        (mem & 0xff) as u8,
        ((mem >> 8) & 0xff) as u8,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        if 0 < clen { comm[0] } else { 0 },
        if 1 < clen { comm[1] } else { 0 },
        if 2 < clen { comm[2] } else { 0 },
        if 3 < clen { comm[3] } else { 0 },
        if 4 < clen { comm[4] } else { 0 },
        if 5 < clen { comm[5] } else { 0 },
        if 6 < clen { comm[6] } else { 0 },
        if 7 < clen { comm[7] } else { 0 },
        if 8 < clen { comm[8] } else { 0 },
        if 9 < clen { comm[9] } else { 0 },
        if 10 < clen { comm[10] } else { 0 },
        if 11 < clen { comm[11] } else { 0 },
        if 12 < clen { comm[12] } else { 0 },
        if 13 < clen { comm[13] } else { 0 },
        if 14 < clen { comm[14] } else { 0 },
        0,
    ];
    proof {
        lemma_le16_roundtrip(ctty);
        lemma_le32_roundtrip(exit_status);
        lemma_le32_roundtrip(uid);
        lemma_le32_roundtrip(gid);
        lemma_le32_roundtrip(pid);
        lemma_le32_roundtrip(ppid);
        lemma_le32_roundtrip(btime_s);
        lemma_le32_roundtrip(etime_bits);
        lemma_le16_roundtrip(utime);
        lemma_le16_roundtrip(stime);
        lemma_le16_roundtrip(mem);
    }
    rec
}

/// Encode a non-negative `u64` tick count into IEEE-754 single-precision (`f32`) bits
/// using round-to-nearest-even (identical to `(val as f32).to_bits()`).
pub fn encode_u64_to_f32_bits(val: u64) -> (bits: u32)
    ensures
        (val == 0u64) <==> (bits == 0u32),
{
    if val == 0u64 {
        return 0u32;
    }
    let mut exp_unbiased: u32 = 0u32;
    let mut rem_hi: u64 = val;
    while rem_hi > 1u64 && exp_unbiased < 63u32
        invariant
            exp_unbiased <= 63u32,
            rem_hi >= 1u64,
        decreases rem_hi,
    {
        proof {
            assert((rem_hi >> 1u64) >= 1u64 && (rem_hi >> 1u64) < rem_hi) by (bit_vector)
                requires rem_hi > 1u64;
        }
        rem_hi = rem_hi >> 1u64;
        exp_unbiased += 1u32;
    }
    let mut exp: u32 = exp_unbiased + 127u32;
    let mant: u32 = if exp_unbiased <= 23u32 {
        let shift = (23u32 - exp_unbiased) as u64;
        #[verifier::truncate]
        let m = ((val << shift) & 0x7f_ffffu64) as u32;
        m
    } else {
        let drop = (exp_unbiased - 23u32) as u64;
        let sig = val >> drop;
        proof {
            assert((1u64 << drop) >= 2u64) by (bit_vector)
                requires 1u64 <= drop && drop <= 40u64;
            assert(sig < u64::MAX) by (bit_vector)
                requires sig == (val >> drop), 1u64 <= drop && drop <= 40u64;
        }
        let mask = (1u64 << drop) - 1u64;
        let rem = val & mask;
        let half = 1u64 << (drop - 1u64);
        let round_up = rem > half || (rem == half && (sig & 1u64) != 0u64);
        let rounded = if round_up { sig + 1u64 } else { sig };
        if rounded >= (1u64 << 24u64) {
            exp += 1u32;
            #[verifier::truncate]
            let m = ((rounded >> 1u64) & 0x7f_ffffu64) as u32;
            m
        } else {
            #[verifier::truncate]
            let m = (rounded & 0x7f_ffffu64) as u32;
            m
        }
    };
    let bits = (exp << 23u32) | mant;
    assert(127u32 <= exp && exp <= 191u32);
    assert(bits != 0u32) by (bit_vector)
        requires
            127u32 <= exp && exp <= 191u32,
            bits == ((exp << 23u32) | mant);
    bits
}

struct AcctTarget {
    fs: vfs::FsHandle,
    ino: vfs::Ino,
}

impl AcctTarget {
    fn drop_inner(&mut self) {
        self.fs.release(self.ino);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for AcctTarget {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

exec static ACCT_CLASS: LockClass = LockClass::new("acct");
exec static ACCT: Mutex<Option<AcctTarget>> = Mutex::new(&ACCT_CLASS, None);
exec static ACCT_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

/// `acct(const char *filename)` (syscall 89).
pub fn sys_acct(path_ptr: u64) -> (res: Result<i64, i32>)
    ensures
        (crate::uaccess::spec_untagged_user_va(path_ptr) != 0u64
            && crate::uaccess::spec_untagged_user_va(path_ptr) >= crate::uaccess::USER_TOP) ==> res.is_err(),
{
    if !crate::perm::has(CAP_SYS_PACCT) {
        return Err(EPERM);
    }
    if path_ptr == 0 {
        proof {
            assert(crate::uaccess::spec_untagged_user_va(0u64) == 0u64) by (bit_vector);
        }
        let mut g = ACCT.lock();
        ACCT_ACTIVE.store(false);
        let _old = vfs::vops::mem_replace(&mut *g, None);
        return Ok(0);
    }
    let path = crate::uaccess::read_cstr(path_ptr, 4096)?;
    if path.is_empty() {
        return Err(ENOENT);
    }
    let v = crate::storage::ns();
    let p = match current_process() {
        Some(proc_arc) => proc_arc,
        None => return Err(EINVAL),
    };
    let base = if str_starts_with(path.as_str(), "/") {
        p.fs.lock_irqsave().root
    } else {
        p.fs.lock_irqsave().cwd
    };
    let l = v.resolve(base, path.as_str(), true)?;
    let a = v.stat(l)?;
    if vfs::is_dir(a.mode) {
        return Err(EISDIR);
    }
    if (a.mode & vfs::S_IFMT) != vfs::S_IFREG {
        return Err(EACCES);
    }
    if v.is_ro(l) {
        return Err(EROFS);
    }
    let fs = v.fs(l);
    fs.open_ref(l.ino);
    let mut g = ACCT.lock();
    ACCT_ACTIVE.store(true);
    let _old = vfs::vops::mem_replace(&mut *g, Some(AcctTarget { fs, ino: l.ino }));
    Ok(0)
}

/// Emit one 64-byte `struct acct_v3` record when the last thread of `p` exits.
pub fn on_process_exit(p: &Process) {
    if !ACCT_ACTIVE.load_relaxed() {
        return;
    }
    let g = ACCT.lock();
    let target = match *g {
        Some(ref t) => t,
        None => return,
    };
    let sf = target.fs.statfs();
    if !acct_free_space_ok(sf.blocks, sf.bfree) {
        return;
    }
    let now_ns = crate::time::now_ns();
    let real_ns = crate::time::realtime_ns();
    let elapsed_ns = now_ns.saturating_sub(p.start_ns);
    let btime_ns = real_ns.saturating_sub(elapsed_ns);
    let cred = p.cred();
    let ppid = match p.parent_proc() {
        Some(par) => par.pid,
        None => 0,
    };
    let ac_flag = encode_acct_flags(
        p.did_exec.load(),
        cred.uid == 0 || cred.euid == 0,
    );
    let etime_bits = encode_u64_to_f32_bits(elapsed_ns / 10_000_000);
    let utime = encode_comp_t(p.utime_ns.load() / 10_000_000);
    let stime = encode_comp_t(p.stime_ns.load() / 10_000_000);
    let mem = encode_comp_t(p.maxrss_kb.load());
    let comm = p.comm.lock_irqsave().clone();
    #[verifier::truncate]
    let ctty16 = p.ctty.load() as u16;
    #[verifier::truncate]
    let exit32 = p.exit_status.load() as u32;
    #[verifier::truncate]
    let btime32 = (btime_ns / 1_000_000_000) as u32;
    let rec = build_acct_v3_record(
        ac_flag,
        ctty16,
        exit32,
        cred.uid,
        cred.gid,
        p.pid,
        ppid,
        btime32,
        etime_bits,
        utime,
        stime,
        mem,
        comm.as_str().as_bytes(),
    );

    if let Ok(attr) = target.fs.getattr(target.ino) {
        let _ = target.fs.write(target.ino, attr.size, &rec);
    }
}

} // verus!
