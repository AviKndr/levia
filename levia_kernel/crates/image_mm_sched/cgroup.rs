// SPDX-License-Identifier: Apache-2.0
//! Verified cgroup v2 inode encoding, path/name validation, and memory/pids accounting.
use alloc::vec::Vec;
use vfs::errno::*;
use vfs::Ino;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const CGROUP2_SUPER_MAGIC: u64 = 0x6367_7270;
pub const CG_NAME_MAX: usize = 255;
pub const CG_PATH_MAX: usize = 4096;
pub const CG_MAX_DEPTH: usize = 64;
pub const CG_MAX_ID: u64 = 0x00ff_ffff_ffff_fffeu64;

pub open spec fn spec_enc_dir(cg: u64) -> Ino {
    (((cg + 1u64) as u64) << 8u64) as Ino
}

pub open spec fn spec_enc_file(cg: u64, kind: u8) -> Ino {
    (((((cg + 1u64) as u64) << 8u64) as u64) | (kind as u64)) as Ino
}

pub open spec fn spec_is_ascii_ws(c: u8) -> bool {
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

pub open spec fn spec_is_digit(c: u8) -> bool {
    b'0' <= c && c <= b'9'
}

pub open spec fn spec_all_digits(s: Seq<u8>) -> bool {
    forall|i: int| 0 <= i < s.len() ==> spec_is_digit(s[i])
}

pub open spec fn spec_parse_dec_nat(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_parse_dec_nat(s.drop_last()) * 10 + ((s.last() - b'0') as nat)
    }
}

pub open spec fn spec_is_valid_cg_name(b: Seq<u8>) -> bool {
    1 <= b.len() && b.len() <= CG_NAME_MAX
        && !(b.len() == 1 && b[0] == b'.')
        && !(b.len() == 2 && b[0] == b'.' && b[1] == b'.')
        && (forall|i: int| 0 <= i < b.len() ==> b[i] != b'/' && b[i] != 0u8)
}

pub open spec fn spec_is_valid_cg_path_basic(b: Seq<u8>) -> bool {
    1 <= b.len() && b.len() <= CG_PATH_MAX
        && b[0] == b'/'
        && (forall|i: int| 0 <= i < b.len() ==> b[i] != 0u8)
        && (b.len() > 1 ==> b[b.len() - 1] != b'/')
        && (forall|i: int| 0 <= i && i + 1 < b.len() ==> !((#[trigger] b[i]) == b'/' && b[i + 1] == b'/'))
}

pub fn enc_dir(cg: u64) -> (ino: Ino)
    requires
        cg <= CG_MAX_ID,
    ensures
        ino == spec_enc_dir(cg),
        (ino >> 8u64) == cg + 1u64,
        (ino & 0xffu64) == 0u64,
{
    let ino = (cg + 1) << 8;
    proof {
        assert((ino >> 8u64) == add(cg, 1u64) && (ino & 0xffu64) == 0u64) by (bit_vector)
            requires
                cg <= 0x00ff_ffff_ffff_fffeu64,
                ino == (add(cg, 1u64) << 8u64);
    }
    ino
}

pub fn enc_file(cg: u64, kind: u8) -> (ino: Ino)
    requires
        cg <= CG_MAX_ID,
    ensures
        ino == spec_enc_file(cg, kind),
        (ino >> 8u64) == cg + 1u64,
        (ino & 0xffu64) == kind as u64,
{
    let ino = ((cg + 1) << 8) | (kind as u64);
    proof {
        assert((ino >> 8u64) == add(cg, 1u64) && (ino & 0xffu64) == (kind as u64)) by (bit_vector)
            requires
                cg <= 0x00ff_ffff_ffff_fffeu64,
                ino == ((add(cg, 1u64) << 8u64) | (kind as u64));
    }
    ino
}

pub fn dec_ino(ino: Ino) -> (res: Option<(u64, u8)>)
    ensures
        res.is_some() <==> (ino >> 8u64) > 0u64,
        res.is_some() ==> ({
            let (cg, kind) = res.unwrap();
            cg == (ino >> 8u64) - 1u64
                && cg <= CG_MAX_ID
                && kind == (ino & 0xffu64) as u8
                && spec_enc_file(cg, kind) == ino
        }),
{
    let hi = ino >> 8;
    if hi == 0 {
        return None;
    }
    let cg = hi - 1;
    #[verifier::truncate]
    let kind = (ino & 0xff) as u8;
    proof {
        assert(
            cg <= 0x00ff_ffff_ffff_fffeu64
                && (((add(cg, 1u64) << 8u64) | (kind as u64)) == ino)
        ) by (bit_vector)
            requires
                hi == (ino >> 8u64),
                hi > 0u64,
                cg == sub(hi, 1u64),
                kind == ((ino & 0xffu64) as u8);
    }
    Some((cg, kind))
}

pub proof fn lemma_cg_ino_unique(cg1: u64, k1: u8, cg2: u64, k2: u8)
    requires
        cg1 <= CG_MAX_ID,
        cg2 <= CG_MAX_ID,
    ensures
        (cg1 != cg2 || k1 != k2) ==> spec_enc_file(cg1, k1) != spec_enc_file(cg2, k2),
        k1 != 0u8 ==> spec_enc_dir(cg1) != spec_enc_file(cg1, k1),
{
    let i1 = spec_enc_file(cg1, k1);
    let i2 = spec_enc_file(cg2, k2);
    assert((cg1 != cg2 || k1 != k2) ==> i1 != i2) by (bit_vector)
        requires
            cg1 <= 0x00ff_ffff_ffff_fffeu64,
            cg2 <= 0x00ff_ffff_ffff_fffeu64,
            i1 == ((add(cg1, 1u64) << 8u64) | (k1 as u64)),
            i2 == ((add(cg2, 1u64) << 8u64) | (k2 as u64));
    let d1 = spec_enc_dir(cg1);
    assert(k1 != 0u8 ==> d1 != i1) by (bit_vector)
        requires
            cg1 <= 0x00ff_ffff_ffff_fffeu64,
            d1 == (add(cg1, 1u64) << 8u64),
            i1 == ((add(cg1, 1u64) << 8u64) | (k1 as u64));
}

pub fn is_valid_cgroup_name(b: &[u8]) -> (ok: bool)
    ensures
        ok == spec_is_valid_cg_name(b@),
{
    if b.len() == 0 || b.len() > CG_NAME_MAX {
        return false;
    }
    if b.len() == 1 && b[0] == b'.' {
        return false;
    }
    if b.len() == 2 && b[0] == b'.' && b[1] == b'.' {
        return false;
    }
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            1 <= b@.len() <= CG_NAME_MAX,
            !(b@.len() == 1 && b@[0] == b'.'),
            !(b@.len() == 2 && b@[0] == b'.' && b@[1] == b'.'),
            forall|j: int| 0 <= j < i ==> b@[j] != b'/' && b@[j] != 0u8,
        decreases b@.len() - i,
    {
        if b[i] == b'/' || b[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

#[allow(dead_code)]
pub fn validate_cgroup2_path(b: &[u8]) -> (res: core::result::Result<(), i32>)
    ensures
        res.is_ok() ==> spec_is_valid_cg_path_basic(b@),
{
    if b.len() == 0 || b[0] != b'/' {
        return Err(EINVAL);
    }
    if b.len() > CG_PATH_MAX {
        return Err(ENAMETOOLONG);
    }
    if b.len() == 1 {
        return Ok(());
    }
    if b[b.len() - 1] == b'/' {
        return Err(EINVAL);
    }
    let mut comp_start: usize = 1;
    let mut i: usize = 1;
    while i < b.len()
        invariant
            1 <= comp_start <= i <= b@.len(),
            b@.len() <= CG_PATH_MAX,
            b@[0] == b'/',
            b@[b@.len() - 1] != b'/',
            b@[comp_start - 1] == b'/',
            forall|j: int| 0 <= j < i ==> b@[j] != 0u8,
            forall|j: int| 0 <= j && j + 1 < i ==> !((#[trigger] b@[j]) == b'/' && b@[j + 1] == b'/'),
            forall|j: int| comp_start <= j < i ==> b@[j] != b'/',
        decreases b@.len() - i,
    {
        let ch = b[i];
        if ch == 0 {
            return Err(EINVAL);
        }
        if ch == b'/' {
            let clen = i - comp_start;
            if clen == 0 || clen > CG_NAME_MAX {
                return Err(if clen == 0 { EINVAL } else { ENAMETOOLONG });
            }
            if (clen == 1 && b[comp_start] == b'.')
                || (clen == 2 && b[comp_start] == b'.' && b[comp_start + 1] == b'.')
            {
                return Err(EINVAL);
            }
            comp_start = i + 1;
        }
        i += 1;
    }
    let last_len = b.len() - comp_start;
    if last_len == 0 || last_len > CG_NAME_MAX {
        return Err(if last_len == 0 { EINVAL } else { ENAMETOOLONG });
    }
    if (last_len == 1 && b[comp_start] == b'.')
        || (last_len == 2 && b[comp_start] == b'.' && b[comp_start + 1] == b'.')
    {
        return Err(EINVAL);
    }
    Ok(())
}

pub fn is_ascii_ws(c: u8) -> (ok: bool)
    ensures
        ok == spec_is_ascii_ws(c),
{
    c == b' ' || c == b'\t' || c == b'\n' || c == b'\r'
}

pub fn trim_ascii_range(b: &[u8]) -> (rng: (usize, usize))
    ensures
        rng.0 <= rng.1 <= b@.len(),
        forall|i: int| 0 <= i < rng.0 ==> spec_is_ascii_ws(b@[i]),
        forall|i: int| rng.1 <= i < b@.len() ==> spec_is_ascii_ws(b@[i]),
        rng.0 < rng.1 ==> (!spec_is_ascii_ws(b@[rng.0 as int]) && !spec_is_ascii_ws(b@[rng.1 - 1])),
{
    let mut start: usize = 0;
    while start < b.len() && is_ascii_ws(b[start])
        invariant
            0 <= start <= b@.len(),
            forall|i: int| 0 <= i < start ==> spec_is_ascii_ws(b@[i]),
        decreases b@.len() - start,
    {
        start += 1;
    }
    let mut end: usize = b.len();
    while end > start && is_ascii_ws(b[end - 1])
        invariant
            start <= end <= b@.len(),
            forall|i: int| 0 <= i < start ==> spec_is_ascii_ws(b@[i]),
            forall|i: int| end <= i < b@.len() ==> spec_is_ascii_ws(b@[i]),
            start < b@.len() ==> !spec_is_ascii_ws(b@[start as int]),
        decreases end - start,
    {
        end -= 1;
    }
    (start, end)
}

pub open spec fn spec_trimmed_range(b: Seq<u8>, s: int, e: int) -> bool {
    0 <= s <= e <= b.len()
        && (forall|i: int| 0 <= i < s ==> spec_is_ascii_ws(b[i]))
        && (forall|i: int| e <= i < b.len() ==> spec_is_ascii_ws(b[i]))
        && (s < e ==> (!spec_is_ascii_ws(b[s]) && !spec_is_ascii_ws(b[e - 1])))
}

pub fn parse_cgroup_max_limit(b: &[u8]) -> (res: core::result::Result<Option<u64>, i32>)
    ensures
        res.is_ok() ==> exists|s: int, e: int|
            spec_trimmed_range(b@, s, e)
                && s < e
                && (match res.unwrap() {
                    None => b@.subrange(s, e) == seq![b'm', b'a', b'x'],
                    Some(v) => spec_all_digits(b@.subrange(s, e))
                        && (v as nat) == spec_parse_dec_nat(b@.subrange(s, e)),
                }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let (s, e) = trim_ascii_range(b);
    let len = e - s;
    if len == 0 {
        return Err(EINVAL);
    }
    if len == 3 && b[s] == b'm' && b[s + 1] == b'a' && b[s + 2] == b'x' {
        proof {
            let trimmed = b@.subrange(s as int, e as int);
            assert(trimmed =~= seq![b'm', b'a', b'x']);
            assert(spec_trimmed_range(b@, s as int, e as int));
        }
        return Ok(None);
    }
    let mut acc: u64 = 0;
    let mut i: usize = s;
    proof {
        assert(b@.subrange(s as int, s as int) =~= Seq::<u8>::empty());
    }
    while i < e
        invariant
            s <= i <= e <= b@.len(),
            s < e,
            spec_trimmed_range(b@, s as int, e as int),
            spec_all_digits(b@.subrange(s as int, i as int)),
            (acc as nat) == spec_parse_dec_nat(b@.subrange(s as int, i as int)),
        decreases e - i,
    {
        let ch = b[i];
        if ch < b'0' || ch > b'9' {
            return Err(EINVAL);
        }
        let digit = (ch - b'0') as u64;
        let mul10 = match acc.checked_mul(10) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let next = match mul10.checked_add(digit) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        proof {
            let prev = b@.subrange(s as int, i as int);
            let nxt = b@.subrange(s as int, (i + 1) as int);
            assert(nxt.drop_last() =~= prev);
            assert(nxt.last() == ch);
        }
        acc = next;
        i += 1;
    }
    proof {
        assert(spec_trimmed_range(b@, s as int, e as int));
    }
    Ok(Some(acc))
}

pub fn charge_anon_step(proc_anon: u64, cg_charged: u64, delta: u64) -> (res: core::result::Result<(u64, u64), i32>)
    ensures
        res.is_ok() <==> (proc_anon as int) + (delta as int) <= (u64::MAX as int),
        res.is_ok() ==> ({
            let (new_proc, new_cg) = res.unwrap();
            (new_proc as int) == (proc_anon as int) + (delta as int)
                && new_cg >= cg_charged
                && (cg_charged >= proc_anon ==> new_cg >= new_proc)
                && ((cg_charged as int) + (delta as int) <= (u64::MAX as int)
                    ==> (new_cg as int) == (cg_charged as int) + (delta as int))
        }),
        res.is_err() ==> res.unwrap_err() == ENOMEM,
{
    let new_proc = match proc_anon.checked_add(delta) {
        Some(v) => v,
        None => return Err(ENOMEM),
    };
    let new_cg = cg_charged.saturating_add(delta);
    Ok((new_proc, new_cg))
}

pub fn uncharge_anon_step(proc_anon: u64, cg_charged: u64, req: u64) -> (res: (u64, u64, u64))
    ensures
        ({
            let (sub, new_proc, new_cg) = res;
            sub <= req
                && sub <= proc_anon
                && new_proc == proc_anon - sub
                && new_cg <= cg_charged
                && (cg_charged >= sub ==> new_cg == cg_charged - sub)
                && (cg_charged >= proc_anon ==> new_cg >= new_proc)
        }),
{
    let sub = if proc_anon < req { proc_anon } else { req };
    let new_proc = proc_anon - sub;
    let new_cg = cg_charged.saturating_sub(sub);
    (sub, new_proc, new_cg)
}

pub fn move_pid_charge_step(old_cg_charged: u64, new_cg_charged: u64, anon: u64) -> (res: (u64, u64))
    ensures
        ({
            let (old_after, new_after) = res;
            old_after <= old_cg_charged
                && new_after >= new_cg_charged
                && (old_cg_charged >= anon && (new_cg_charged as int) + (anon as int) <= (u64::MAX as int)
                    ==> ((old_after as int) + (new_after as int) == (old_cg_charged as int) + (new_cg_charged as int)))
        }),
{
    (old_cg_charged.saturating_sub(anon), new_cg_charged.saturating_add(anon))
}

pub fn tmpfs_delta_up(old_size: u64, new_size: u64) -> (delta: u64)
    ensures
        new_size <= old_size ==> delta == 0u64,
        new_size > old_size ==> (delta == new_size - old_size && old_size + delta == new_size),
{
    if new_size <= old_size { 0 } else { new_size - old_size }
}

pub fn tmpfs_delta_down(old_size: u64, new_size: u64) -> (delta: u64)
    ensures
        new_size >= old_size ==> delta == 0u64,
        new_size < old_size ==> (delta == old_size - new_size && new_size + delta == old_size),
{
    if new_size >= old_size { 0 } else { old_size - new_size }
}

pub fn mem_limit_count_delta(was_limited: bool, is_limited: bool) -> (delta: i32)
    ensures
        (!was_limited && is_limited) ==> delta == 1i32,
        (was_limited && !is_limited) ==> delta == -1i32,
        (was_limited == is_limited) ==> delta == 0i32,
{
    if !was_limited && is_limited {
        1
    } else if was_limited && !is_limited {
        -1
    } else {
        0
    }
}

pub open spec fn spec_limit_ok(lim: Option<u64>, usage: u64, delta: u64) -> bool {
    match lim {
        None => true,
        Some(l) => (usage as int) + (delta as int) <= (l as int),
    }
}

pub fn check_hierarchy_limit(usages: &[u64], limits: &[Option<u64>], delta: u64) -> (res: Option<u64>)
    requires
        usages@.len() == limits@.len(),
    ensures
        res.is_none() <==> (forall|i: int| 0 <= i < limits@.len() ==> spec_limit_ok(#[trigger] limits@[i], usages@[i], delta)),
        res.is_some() ==> exists|i: int| 0 <= i < limits@.len()
            && limits@[i] == Some(res.unwrap())
            && (usages@[i] as int) + (delta as int) > (res.unwrap() as int),
{
    let mut i: usize = 0;
    while i < limits.len()
        invariant
            0 <= i <= limits@.len(),
            usages@.len() == limits@.len(),
            forall|j: int| 0 <= j < i ==> spec_limit_ok(#[trigger] limits@[j], usages@[j], delta),
        decreases limits@.len() - i,
    {
        if let Some(lim) = limits[i] {
            let over = match usages[i].checked_add(delta) {
                Some(sum) => sum > lim,
                None => true,
            };
            if over {
                return Some(lim);
            }
        }
        i += 1;
    }
    None
}

pub proof fn lemma_charge_uncharge_roundtrip(proc_anon: u64, cg_charged: u64, delta: u64)
    requires
        cg_charged >= proc_anon,
        (proc_anon as int) + (delta as int) <= (u64::MAX as int),
        (cg_charged as int) + (delta as int) <= (u64::MAX as int),
    ensures
        ({
            let p1 = (proc_anon + delta) as u64;
            let c1 = (cg_charged + delta) as u64;
            let sub = if p1 < delta { p1 } else { delta };
            (p1 - sub) == proc_anon && (c1 - sub) == cg_charged
        }),
{
}

pub open spec fn spec_sum_u64(s: Seq<u64>) -> int
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_sum_u64(s.drop_last()) + (s.last() as int)
    }
}

proof fn lemma_sum_u64_update(s: Seq<u64>, idx: int, new_val: u64)
    requires
        0 <= idx < s.len(),
    ensures
        spec_sum_u64(s.update(idx, new_val)) == spec_sum_u64(s) - (s[idx] as int) + (new_val as int),
    decreases s.len(),
{
    let u = s.update(idx, new_val);
    if idx == s.len() - 1 {
        assert(u.drop_last() =~= s.drop_last());
        assert(u.last() == new_val);
    } else {
        assert(u.drop_last() =~= s.drop_last().update(idx, new_val));
        assert(u.last() == s.last());
        lemma_sum_u64_update(s.drop_last(), idx, new_val);
    }
}

pub struct CgChargeModel {
    pub cg_charged: Vec<u64>,
    pub proc_cg: Vec<usize>,
    pub proc_anon: Vec<u64>,
}

impl CgChargeModel {
    pub open spec fn wf(&self) -> bool {
        self.cg_charged@.len() >= 1
            && self.proc_cg@.len() == self.proc_anon@.len()
            && (forall|p: int| 0 <= p < self.proc_cg@.len() ==> #[trigger] self.proc_cg@[p] < self.cg_charged@.len())
            && spec_sum_u64(self.cg_charged@) == spec_sum_u64(self.proc_anon@)
    }

    #[allow(dead_code)]
    pub fn charge(&mut self, pid: usize, delta: u64) -> (res: core::result::Result<(), i32>)
        requires
            old(self).wf(),
            pid < old(self).proc_cg@.len(),
        ensures
            final(self).wf(),
            final(self).cg_charged@.len() == old(self).cg_charged@.len(),
            final(self).proc_cg@ == old(self).proc_cg@,
            res.is_ok() ==> (
                final(self).proc_anon@[pid as int] == old(self).proc_anon@[pid as int] + delta
                && spec_sum_u64(final(self).cg_charged@) == spec_sum_u64(old(self).cg_charged@) + (delta as int)
            ),
            res.is_err() ==> (
                res == Err::<(), i32>(ENOMEM)
                && final(self).cg_charged@ == old(self).cg_charged@
                && final(self).proc_anon@ == old(self).proc_anon@
            ),
    {
        let cg = self.proc_cg[pid];
        let p_old = self.proc_anon[pid];
        let c_old = self.cg_charged[cg];
        let p_new = match p_old.checked_add(delta) {
            Some(v) => v,
            None => return Err(ENOMEM),
        };
        let c_new = match c_old.checked_add(delta) {
            Some(v) => v,
            None => return Err(ENOMEM),
        };
        vfs::vops::vec_set(&mut self.proc_anon, pid, p_new);
        vfs::vops::vec_set(&mut self.cg_charged, cg, c_new);
        proof {
            lemma_sum_u64_update(old(self).proc_anon@, pid as int, p_new);
            lemma_sum_u64_update(old(self).cg_charged@, cg as int, c_new);
        }
        Ok(())
    }

    #[allow(dead_code)]
    pub fn move_pid_model(&mut self, pid: usize, dst_cg: usize)
        requires
            old(self).wf(),
            pid < old(self).proc_cg@.len(),
            dst_cg < old(self).cg_charged@.len(),
            old(self).cg_charged@[old(self).proc_cg@[pid as int] as int] >= old(self).proc_anon@[pid as int],
            (old(self).cg_charged@[dst_cg as int] as int) + (old(self).proc_anon@[pid as int] as int) <= (u64::MAX as int),
        ensures
            final(self).wf(),
            final(self).proc_anon@ == old(self).proc_anon@,
            final(self).proc_cg@[pid as int] == dst_cg,
            spec_sum_u64(final(self).cg_charged@) == spec_sum_u64(old(self).cg_charged@),
    {
        let src_cg = self.proc_cg[pid];
        if src_cg == dst_cg {
            return;
        }
        let anon = self.proc_anon[pid];
        let src_new = self.cg_charged[src_cg] - anon;
        let dst_new = self.cg_charged[dst_cg] + anon;
        vfs::vops::vec_set(&mut self.cg_charged, src_cg, src_new);
        vfs::vops::vec_set(&mut self.cg_charged, dst_cg, dst_new);
        vfs::vops::vec_set(&mut self.proc_cg, pid, dst_cg);
        proof {
            let mid_cg = old(self).cg_charged@.update(src_cg as int, src_new);
            lemma_sum_u64_update(old(self).cg_charged@, src_cg as int, src_new);
            lemma_sum_u64_update(mid_cg, dst_cg as int, dst_new);
            assert(self.cg_charged@ =~= mid_cg.update(dst_cg as int, dst_new));
        }
    }
}

// ---- Track 7B: User namespaces & cgroup v2/v1 controllers verified logic ----

pub const USERNS_MAX_LEVEL: u32 = 32;
pub const NS_CLONE_NEWTIME: u64 = 0x0000_0080;
pub const NS_CLONE_FS: u64 = 0x0000_0200;
pub const NS_CLONE_SIGHAND: u64 = 0x0000_0800;
pub const NS_CLONE_THREAD: u64 = 0x0001_0000;
pub const NS_CLONE_NEWNS: u64 = 0x0002_0000;
pub const NS_CLONE_NEWCGROUP: u64 = 0x0200_0000;
pub const NS_CLONE_NEWUTS: u64 = 0x0400_0000;
pub const NS_CLONE_NEWIPC: u64 = 0x0800_0000;
pub const NS_CLONE_NEWUSER: u64 = 0x1000_0000;
pub const NS_CLONE_NEWPID: u64 = 0x2000_0000;
pub const NS_CLONE_NEWNET: u64 = 0x4000_0000;
pub const NS_INUM_BASE: u64 = 0xF000_0100;

pub const CGROUP1_SUPER_MAGIC: u64 = 0x0027_e0eb;
pub const CPU_WEIGHT_MIN: u32 = 1;
pub const CPU_WEIGHT_MAX: u32 = 10000;
pub const CPU_PERIOD_MIN_US: u64 = 1000;
pub const CPU_PERIOD_MAX_US: u64 = 1_000_000;
pub const CPU_PERIOD_DEFAULT_US: u64 = 100_000;
pub const CPU_QUOTA_MAX_US: u64 = 1_000_000_000_000;

pub const MEM_EV_LOW: u8 = 1;
pub const MEM_EV_HIGH: u8 = 2;
pub const MEM_EV_MAX: u8 = 4;

/// User namespace nesting check matching Linux `parent_ns->level > 32 => -EUSERS`.
/// Level 0 (`init_user_ns`) allows 32 nested levels of children below child 0 (up to level 33).
pub const fn can_nest_userns(parent_level: u32) -> (res: core::result::Result<u32, i32>)
    ensures
        res.is_ok() <==> parent_level <= USERNS_MAX_LEVEL,
        res.is_ok() ==> res.unwrap() == parent_level + 1u32,
        res.is_err() ==> res.unwrap_err() == EUSERS,
{
    if parent_level > USERNS_MAX_LEVEL {
        Err(EUSERS)
    } else {
        Ok(parent_level + 1)
    }
}

/// Maps a namespace sequence ID into a unique non-zero nsfs inode number (`>= 0xF000_0100` for id > 0).
pub const fn ns_inum_from_id(init_default: u64, id: u32) -> (inum: u64)
    requires
        init_default > 0u64,
    ensures
        id == 0u32 ==> inum == init_default,
        id > 0u32 ==> (inum == NS_INUM_BASE + (id as u64) && inum > 0xF000_0000u64 && inum > 0u64),
        inum > 0u64,
{
    if id == 0 {
        init_default
    } else {
        NS_INUM_BASE + (id as u64)
    }
}

/// Validates Linux `CLONE_NEWUSER` compatibility rules against sharing VM/FS/SIGHAND/THREAD flags.
pub const fn check_clone_userns_flags(flags: u64) -> (res: core::result::Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (flags & NS_CLONE_NEWUSER) == 0u64
            || (flags & (NS_CLONE_FS | NS_CLONE_SIGHAND | NS_CLONE_THREAD)) == 0u64
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if (flags & NS_CLONE_NEWUSER) != 0
        && (flags & (NS_CLONE_FS | NS_CLONE_SIGHAND | NS_CLONE_THREAD)) != 0
    {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

/// Unprivileged `uid_map`/`gid_map` permission predicate: allows self-only single-extent map
/// (requiring `setgroups == "deny"` for `gid_map`), or parent `CAP_SETUID`/`CAP_SETGID`.
pub const fn can_write_unpriv_id_map(
    is_gid: bool,
    setgroups_allowed: bool,
    num_extents: usize,
    first_count: u32,
    same_owner: bool,
    id_matches_caller: bool,
    has_parent_setid_cap: bool,
) -> (allowed: bool)
    ensures
        (!has_parent_setid_cap && is_gid && setgroups_allowed) ==> !allowed,
        (!has_parent_setid_cap && (num_extents != 1usize || first_count != 1u32 || !same_owner || !id_matches_caller))
            ==> !allowed,
{
    if has_parent_setid_cap {
        return true;
    }
    num_extents == 1usize
        && first_count == 1u32
        && same_owner
        && id_matches_caller
        && (!is_gid || !setgroups_allowed)
}

fn parse_dec_u64_slice(b: &[u8], s: usize, e: usize) -> (res: Option<u64>)
    requires
        0 <= s <= e <= b@.len(),
    ensures
        res.is_some() ==> (
            s < e
            && spec_all_digits(b@.subrange(s as int, e as int))
            && (res.unwrap() as nat) == spec_parse_dec_nat(b@.subrange(s as int, e as int))
        ),
        s == e ==> res.is_none(),
{
    if s >= e {
        return None;
    }
    let mut acc: u64 = 0;
    let mut i: usize = s;
    proof {
        assert(b@.subrange(s as int, s as int) =~= Seq::<u8>::empty());
    }
    while i < e
        invariant
            s <= i <= e <= b@.len(),
            s < e,
            spec_all_digits(b@.subrange(s as int, i as int)),
            (acc as nat) == spec_parse_dec_nat(b@.subrange(s as int, i as int)),
        decreases e - i,
    {
        let ch = b[i];
        if ch < b'0' || ch > b'9' {
            return None;
        }
        let digit = (ch - b'0') as u64;
        let mul10 = acc.checked_mul(10)?;
        let next = mul10.checked_add(digit)?;
        proof {
            let prev = b@.subrange(s as int, i as int);
            let nxt = b@.subrange(s as int, (i + 1) as int);
            assert(nxt.drop_last() =~= prev);
            assert(nxt.last() == ch);
        }
        acc = next;
        i += 1;
    }
    Some(acc)
}

fn parse_opt_max_u64_slice(b: &[u8], s: usize, e: usize) -> (res: core::result::Result<Option<u64>, i32>)
    requires
        0 <= s <= e <= b@.len(),
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        s == e ==> res.is_err(),
{
    if s >= e {
        return Err(EINVAL);
    }
    if e - s == 3 && b[s] == b'm' && b[s + 1] == b'a' && b[s + 2] == b'x' {
        return Ok(None);
    }
    match parse_dec_u64_slice(b, s, e) {
        Some(v) => Ok(Some(v)),
        None => Err(EINVAL),
    }
}

pub fn parse_bool_flag(b: &[u8]) -> (res: core::result::Result<bool, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let (s, e) = trim_ascii_range(b);
    if e - s != 1 {
        return Err(EINVAL);
    }
    if b[s] == b'0' {
        Ok(false)
    } else if b[s] == b'1' {
        Ok(true)
    } else {
        Err(EINVAL)
    }
}

pub open spec fn spec_pids_slot_ok(cur: u64, max: Option<u64>) -> bool {
    match max {
        Some(lim) => cur < lim,
        None => true,
    }
}

/// Checks hierarchical `pids.max` admission for fork across self + ancestors.
pub fn pids_admit(anc_cur: &[u64], anc_max: &[Option<u64>]) -> (res: core::result::Result<(), i32>)
    requires
        anc_cur@.len() == anc_max@.len(),
    ensures
        res.is_ok() <==> (forall|i: int| 0 <= i < anc_cur@.len() ==> spec_pids_slot_ok(#[trigger] anc_cur@[i], anc_max@[i])),
        res.is_err() ==> res.unwrap_err() == EAGAIN,
{
    let mut i: usize = 0;
    while i < anc_cur.len()
        invariant
            0 <= i <= anc_cur@.len(),
            anc_cur@.len() == anc_max@.len(),
            forall|k: int| 0 <= k < i ==> spec_pids_slot_ok(#[trigger] anc_cur@[k], anc_max@[k]),
        decreases anc_cur@.len() - i,
    {
        if let Some(lim) = anc_max[i] {
            if anc_cur[i] >= lim {
                return Err(EAGAIN);
            }
        }
        i += 1;
    }
    Ok(())
}

pub fn parse_cpu_weight(b: &[u8]) -> (res: core::result::Result<u32, i32>)
    ensures
        res.is_ok() ==> (CPU_WEIGHT_MIN <= res.unwrap() && res.unwrap() <= CPU_WEIGHT_MAX),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let (s, e) = trim_ascii_range(b);
    let Some(v) = parse_dec_u64_slice(b, s, e) else {
        return Err(EINVAL);
    };
    if v < CPU_WEIGHT_MIN as u64 || v > CPU_WEIGHT_MAX as u64 {
        return Err(EINVAL);
    }
    Ok(v as u32)
}

/// Parses cgroup v2 `cpu.max`: `"<quota|max>"` or `"<quota|max> <period_us>"`.
pub fn parse_cpu_max(b: &[u8]) -> (res: core::result::Result<(Option<u64>, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (q, p) = res.unwrap();
            CPU_PERIOD_MIN_US <= p && p <= CPU_PERIOD_MAX_US
                && (match q { Some(v) => 0u64 < v && v <= CPU_QUOTA_MAX_US, None => true })
        }),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let (s, e) = trim_ascii_range(b);
    if s >= e {
        return Err(EINVAL);
    }
    let mut tok1_end = s;
    while tok1_end < e && !is_ascii_ws(b[tok1_end])
        invariant s <= tok1_end <= e <= b@.len(),
        decreases e - tok1_end,
    {
        tok1_end += 1;
    }
    let quota = parse_opt_max_u64_slice(b, s, tok1_end)?;
    if let Some(q) = quota {
        if q == 0 || q > CPU_QUOTA_MAX_US {
            return Err(EINVAL);
        }
    }
    if tok1_end == e {
        return Ok((quota, CPU_PERIOD_DEFAULT_US));
    }
    let mut tok2_start = tok1_end;
    while tok2_start < e && is_ascii_ws(b[tok2_start])
        invariant tok1_end <= tok2_start <= e <= b@.len(),
        decreases e - tok2_start,
    {
        tok2_start += 1;
    }
    if tok2_start >= e {
        return Ok((quota, CPU_PERIOD_DEFAULT_US));
    }
    let mut tok2_end = tok2_start;
    while tok2_end < e && !is_ascii_ws(b[tok2_end])
        invariant tok2_start <= tok2_end <= e <= b@.len(),
        decreases e - tok2_end,
    {
        tok2_end += 1;
    }
    if tok2_end < e {
        return Err(EINVAL);
    }
    let Some(period) = parse_dec_u64_slice(b, tok2_start, tok2_end) else {
        return Err(EINVAL);
    };
    if period < CPU_PERIOD_MIN_US || period > CPU_PERIOD_MAX_US {
        return Err(EINVAL);
    }
    Ok((quota, period))
}

pub const fn cpu_quota_throttle(used_ns: u64, quota_us: Option<u64>, _period_us: u64) -> (throttled: bool)
    ensures
        quota_us.is_none() ==> !throttled,
{
    match quota_us {
        None => false,
        Some(q) => match q.checked_mul(1000u64) {
            Some(lim_ns) => used_ns >= lim_ns,
            None => false,
        },
    }
}

/// Compute proportional throttle sleep duration (`200us..5ms`) when cgroup memory exceeds `memory.high`.
pub const fn mem_high_delay_ns(over_bytes: u64, high_bytes: u64) -> (ns: u64)
    ensures
        over_bytes == 0u64 ==> ns == 0u64,
{
    if over_bytes == 0 {
        return 0;
    }
    let den: u128 = if high_bytes == 0 { 1u128 } else { high_bytes as u128 };
    proof {
        assert(((over_bytes as int) * 5_000_000) <= (u128::MAX as int)) by (nonlinear_arith)
            requires 0 <= (over_bytes as int) <= (u64::MAX as int);
    }
    let scaled: u128 = ((over_bytes as u128) * 5_000_000u128) / den;
    if scaled < 200_000u128 {
        200_000u64
    } else if scaled > 5_000_000u128 {
        5_000_000u64
    } else {
        scaled as u64
    }
}

/// Token-bucket state step for cgroup v2 `io.max` throttling (`bps` and `iops`).
/// Returns `(next_tokens_bytes, next_tokens_iops, next_last_ns, wait_ns)`.
pub fn io_throttle_step(
    tokens_bytes: u64,
    tokens_iops: u64,
    last_ns: u64,
    now_ns: u64,
    bps_limit: Option<u64>,
    iops_limit: Option<u64>,
    req_bytes: u64,
) -> (u64, u64, u64, u64) {
    let elapsed: u64 = if now_ns > last_ns { now_ns - last_ns } else { 0u64 };
    let mut wait_ns: u64 = 0;

    let next_b: u64 = match bps_limit {
        None => 0u64,
        Some(lim) => {
            if lim == 0 {
                0u64
            } else {
                let cap_clamped: u64 = if lim > req_bytes { lim } else { req_bytes };
                let refill_clamped: u64 = match (elapsed as u128).checked_mul(lim as u128) {
                    Some(prod) => {
                        let r = prod / 1_000_000_000u128;
                        if r > (cap_clamped as u128) { cap_clamped } else { r as u64 }
                    }
                    None => cap_clamped,
                };
                let avail_s: u64 = tokens_bytes.saturating_add(refill_clamped);
                let avail: u64 = if avail_s > cap_clamped { cap_clamped } else { avail_s };
                if avail >= req_bytes {
                    avail - req_bytes
                } else {
                    let deficit: u64 = req_bytes - avail;
                    proof {
                        assert(((deficit as int) * 1_000_000_000) <= (u128::MAX as int)) by (nonlinear_arith)
                            requires 0 <= (deficit as int) <= (u64::MAX as int);
                    }
                    let w_raw: u128 = ((deficit as u128) * 1_000_000_000u128) / (lim as u128);
                    let w: u64 = if w_raw >= 250_000_000u128 { 250_000_000u64 } else { (w_raw as u64) + 1u64 };
                    if w > wait_ns {
                        wait_ns = w;
                    }
                    0u64
                }
            }
        }
    };

    let next_i: u64 = match iops_limit {
        None => 0u64,
        Some(lim) => {
            if lim == 0 {
                0u64
            } else {
                let refill_clamped: u64 = match (elapsed as u128).checked_mul(lim as u128) {
                    Some(prod) => {
                        let r = prod / 1_000_000_000u128;
                        if r > (lim as u128) { lim } else { r as u64 }
                    }
                    None => lim,
                };
                let avail_s: u64 = tokens_iops.saturating_add(refill_clamped);
                let avail: u64 = if avail_s > lim { lim } else { avail_s };
                if avail >= 1u64 {
                    avail - 1u64
                } else {
                    let w_raw: u128 = 1_000_000_000u128 / (lim as u128);
                    let w: u64 = if w_raw >= 250_000_000u128 { 250_000_000u64 } else { (w_raw as u64) + 1u64 };
                    if w > wait_ns {
                        wait_ns = w;
                    }
                    0u64
                }
            }
        }
    };

    (next_b, next_i, now_ns, wait_ns)
}

/// Parses Linux cpulist syntax (e.g. `"0-3,5,7-7\n"`, or empty `""` -> `0`) into a `u64` bitmap.
pub fn parse_cpuset_list(b: &[u8], max_id: u32) -> (res: core::result::Result<u64, i32>)
    requires
        max_id < 64u32,
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let (s, e) = trim_ascii_range(b);
    if s >= e {
        return Ok(0);
    }
    let mut mask: u64 = 0;
    let mut i: usize = s;
    while i < e
        invariant
            s <= i <= e <= b@.len(),
            max_id < 64u32,
        decreases e - i,
    {
        let a_start = i;
        while i < e && b[i] != b',' && b[i] != b'-'
            invariant a_start <= i <= e <= b@.len(),
            decreases e - i,
        {
            i += 1;
        }
        let Some(lo64) = parse_dec_u64_slice(b, a_start, i) else {
            return Err(EINVAL);
        };
        if lo64 > max_id as u64 {
            return Err(EINVAL);
        }
        let lo = lo64 as u32;
        let hi = if i < e && b[i] == b'-' {
            i += 1;
            let b_start = i;
            while i < e && b[i] != b','
                invariant b_start <= i <= e <= b@.len(),
                decreases e - i,
            {
                if b[i] == b'-' {
                    return Err(EINVAL);
                }
                i += 1;
            }
            let Some(hi64) = parse_dec_u64_slice(b, b_start, i) else {
                return Err(EINVAL);
            };
            if hi64 > max_id as u64 {
                return Err(EINVAL);
            }
            let h = hi64 as u32;
            if h < lo {
                return Err(EINVAL);
            }
            h
        } else {
            lo
        };
        let mut bit = lo;
        while bit <= hi
            invariant
                lo <= bit,
                hi <= max_id,
                max_id < 64u32,
            decreases (hi as int) - (bit as int) + 1,
        {
            mask = mask | (1u64 << (bit as u64));
            if bit == hi {
                break;
            }
            bit += 1;
        }
        if i < e {
            // must be ',' because loop stopped at ','
            if b[i] != b',' || i + 1 == e {
                return Err(EINVAL);
            }
            i += 1;
        }
    }
    Ok(mask)
}

pub const fn cpuset_effective_mask(parent_eff: u64, req: u64) -> (eff: u64)
    ensures
        (eff & !parent_eff) == 0u64,
        req == 0u64 ==> eff == parent_eff,
        req != 0u64 ==> eff == (parent_eff & req),
{
    if req == 0 {
        proof {
            assert((parent_eff & !parent_eff) == 0u64) by (bit_vector);
        }
        parent_eff
    } else {
        let m = parent_eff & req;
        proof {
            assert(((parent_eff & req) & !parent_eff) == 0u64) by (bit_vector);
        }
        m
    }
}

pub const fn cpuset_affinity_intersect(task_mask: u64, cg_mask: u64) -> (eff: u64)
    ensures
        cg_mask == 0u64 ==> eff == task_mask,
        cg_mask != 0u64 ==> ((eff & !cg_mask) == 0u64 && eff != 0u64),
{
    if cg_mask == 0 {
        task_mask
    } else {
        let inter = task_mask & cg_mask;
        if inter != 0 {
            proof {
                assert(((task_mask & cg_mask) & !cg_mask) == 0u64) by (bit_vector);
            }
            inter
        } else {
            proof {
                assert((cg_mask & !cg_mask) == 0u64) by (bit_vector);
            }
            cg_mask
        }
    }
}

pub const fn check_memory_thresholds(
    cur_after: u64,
    low: Option<u64>,
    high: Option<u64>,
    max: Option<u64>,
) -> (flags: u8)
    ensures
        (flags & !(MEM_EV_LOW | MEM_EV_HIGH | MEM_EV_MAX)) == 0u8,
{
    let mut f: u8 = 0;
    if let Some(l) = low {
        if cur_after > l {
            f = f + MEM_EV_LOW;
        }
    }
    if let Some(h) = high {
        if cur_after > h {
            f = f + MEM_EV_HIGH;
        }
    }
    if let Some(m) = max {
        if cur_after > m {
            f = f + MEM_EV_MAX;
        }
    }
    proof {
        assert((f & !(1u8 | 2u8 | 4u8)) == 0u8) by (bit_vector)
            requires f <= 7u8;
    }
    f
}

fn slice_eq_bytes(b: &[u8], s: usize, e: usize, lit: &[u8]) -> (eq: bool)
    requires
        0 <= s <= e <= b@.len(),
{
    if e - s != lit.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < lit.len()
        invariant 0 <= i <= lit@.len(), e - s == lit@.len(), 0 <= s <= e <= b@.len(),
        decreases lit@.len() - i,
    {
        if b[s + i] != lit[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Validates controller names for cgroup v2 (`v2_only == true`) or v1/v2 (`v2_only == false`).
pub fn is_valid_cgroup_ctrl(b: &[u8], v2_only: bool) -> (ok: bool) {
    let e = b.len();
    if slice_eq_bytes(b, 0, e, b"cpu")
        || slice_eq_bytes(b, 0, e, b"io")
        || slice_eq_bytes(b, 0, e, b"memory")
        || slice_eq_bytes(b, 0, e, b"pids")
        || slice_eq_bytes(b, 0, e, b"cpuset")
        || slice_eq_bytes(b, 0, e, b"hugetlb")
    {
        return true;
    }
    if v2_only {
        return false;
    }
    slice_eq_bytes(b, 0, e, b"cpuacct")
        || slice_eq_bytes(b, 0, e, b"blkio")
        || slice_eq_bytes(b, 0, e, b"devices")
        || slice_eq_bytes(b, 0, e, b"freezer")
        || slice_eq_bytes(b, 0, e, b"perf_event")
        || slice_eq_bytes(b, 0, e, b"net_cls")
        || slice_eq_bytes(b, 0, e, b"net_prio")
        || slice_eq_bytes(b, 0, e, b"misc")
        || slice_eq_bytes(b, 0, e, b"rdma")
        || slice_eq_bytes(b, 0, e, b"debug")
}

/// Parses an `io.max` rule line `"<maj>:<min> [rbps=...] [wbps=...] [riops=...] [wiops=...]"`.
pub fn parse_io_max_line(
    b: &[u8],
) -> (res: core::result::Result<(u32, u32, Option<u64>, Option<u64>, Option<u64>, Option<u64>), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let (s, e) = trim_ascii_range(b);
    if s >= e {
        return Err(EINVAL);
    }
    let mut i = s;
    let mut colon: Option<usize> = None;
    while i < e && !is_ascii_ws(b[i])
        invariant s <= i <= e <= b@.len(), colon.is_some() ==> (s <= colon.unwrap() < i),
        decreases e - i,
    {
        if b[i] == b':' {
            if colon.is_some() {
                return Err(EINVAL);
            }
            colon = Some(i);
        }
        i += 1;
    }
    let Some(cpos) = colon else {
        return Err(EINVAL);
    };
    let Some(maj64) = parse_dec_u64_slice(b, s, cpos) else {
        return Err(EINVAL);
    };
    let Some(min64) = parse_dec_u64_slice(b, cpos + 1, i) else {
        return Err(EINVAL);
    };
    if maj64 > u32::MAX as u64 || min64 > u32::MAX as u64 {
        return Err(EINVAL);
    }
    let mut rbps: Option<u64> = None;
    let mut wbps: Option<u64> = None;
    let mut riops: Option<u64> = None;
    let mut wiops: Option<u64> = None;
    let mut saw_rule = false;
    while i < e
        invariant s <= i <= e <= b@.len(),
        decreases e - i,
    {
        let _prev_i = i;
        while i < e && is_ascii_ws(b[i])
            invariant _prev_i <= i <= e <= b@.len(), s <= _prev_i,
            decreases e - i,
        {
            i += 1;
        }
        if i >= e {
            break;
        }
        let ts = i;
        let mut eq: Option<usize> = None;
        while i < e && !is_ascii_ws(b[i])
            invariant
                s <= _prev_i <= ts <= i <= e <= b@.len(),
                ts < e,
                !spec_is_ascii_ws(b@[ts as int]),
                eq.is_some() ==> (ts <= eq.unwrap() < i),
            decreases e - i,
        {
            if b[i] == b'=' && eq.is_none() {
                eq = Some(i);
            }
            i += 1;
        }
        proof {
            assert(i > _prev_i);
        }
        let Some(epos) = eq else {
            return Err(EINVAL);
        };
        let val = parse_opt_max_u64_slice(b, epos + 1, i)?;
        if slice_eq_bytes(b, ts, epos, b"rbps") {
            rbps = val;
        } else if slice_eq_bytes(b, ts, epos, b"wbps") {
            wbps = val;
        } else if slice_eq_bytes(b, ts, epos, b"riops") {
            riops = val;
        } else if slice_eq_bytes(b, ts, epos, b"wiops") {
            wiops = val;
        } else {
            return Err(EINVAL);
        }
        saw_rule = true;
    }
    if !saw_rule {
        return Err(EINVAL);
    }
    Ok((maj64 as u32, min64 as u32, rbps, wbps, riops, wiops))
}

} // verus!
