// SPDX-License-Identifier: Apache-2.0
//! Verified Linux keyring permission masks, quotas, expiry, and keyctl validation (`security/keys/`).
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const KEY_SPEC_THREAD_KEYRING: i32 = -1;
pub const KEY_SPEC_PROCESS_KEYRING: i32 = -2;
pub const KEY_SPEC_SESSION_KEYRING: i32 = -3;
pub const KEY_SPEC_USER_KEYRING: i32 = -4;
pub const KEY_SPEC_USER_SESSION_KEYRING: i32 = -5;
pub const KEY_SPEC_GROUP_KEYRING: i32 = -6;
pub const KEY_SPEC_REQKEY_AUTH_KEY: i32 = -7;

pub const KEYCTL_GET_KEYRING_ID: u32 = 0;
pub const KEYCTL_JOIN_SESSION_KEYRING: u32 = 1;
pub const KEYCTL_UPDATE: u32 = 2;
pub const KEYCTL_REVOKE: u32 = 3;
pub const KEYCTL_CHOWN: u32 = 4;
pub const KEYCTL_SETPERM: u32 = 5;
pub const KEYCTL_DESCRIBE: u32 = 6;
pub const KEYCTL_CLEAR: u32 = 7;
pub const KEYCTL_LINK: u32 = 8;
pub const KEYCTL_UNLINK: u32 = 9;
pub const KEYCTL_SEARCH: u32 = 10;
pub const KEYCTL_READ: u32 = 11;
pub const KEYCTL_INSTANTIATE: u32 = 12;
pub const KEYCTL_NEGATE: u32 = 13;
pub const KEYCTL_SET_REQKEY_KEYRING: u32 = 14;
pub const KEYCTL_SET_TIMEOUT: u32 = 15;
pub const KEYCTL_ASSUME_AUTHORITY: u32 = 16;
pub const KEYCTL_SESSION_TO_PARENT: u32 = 18;
pub const KEYCTL_INVALIDATE: u32 = 21;
pub const KEYCTL_GET_PERSISTENT: u32 = 22;
pub const KEYCTL_MAX_CMD: u32 = KEYCTL_GET_PERSISTENT;

pub const KEY_FLAG_INSTANTIATED: u32 = 0x01;
pub const KEY_FLAG_REVOKED: u32 = 0x02;
pub const KEY_FLAG_DEAD: u32 = 0x04;
pub const KEY_FLAG_NEGATIVE: u32 = 0x20;
pub const KEY_FLAG_INVALIDATED: u32 = 0x80;
pub const EKEYEXPIRED: i32 = 127;
pub const EDQUOT: i32 = 122;

pub const KEY_NEED_VIEW: u32 = 0x01;
pub const KEY_NEED_READ: u32 = 0x02;
pub const KEY_NEED_WRITE: u32 = 0x04;
pub const KEY_NEED_SEARCH: u32 = 0x08;
pub const KEY_NEED_LINK: u32 = 0x10;
pub const KEY_NEED_SETATTR: u32 = 0x20;
pub const KEY_NEED_ALL: u32 = 0x3f;

pub const KEY_POS_VIEW: u32 = 0x0100_0000;
pub const KEY_POS_READ: u32 = 0x0200_0000;
pub const KEY_POS_WRITE: u32 = 0x0400_0000;
pub const KEY_POS_SEARCH: u32 = 0x0800_0000;
pub const KEY_POS_LINK: u32 = 0x1000_0000;
pub const KEY_POS_SETATTR: u32 = 0x2000_0000;
pub const KEY_POS_ALL: u32 = 0x3f00_0000;

pub const KEY_USR_VIEW: u32 = 0x0001_0000;
pub const KEY_USR_READ: u32 = 0x0002_0000;
pub const KEY_USR_WRITE: u32 = 0x0004_0000;
pub const KEY_USR_SEARCH: u32 = 0x0008_0000;
pub const KEY_USR_LINK: u32 = 0x0010_0000;
pub const KEY_USR_SETATTR: u32 = 0x0020_0000;
pub const KEY_USR_ALL: u32 = 0x003f_0000;

pub const KEY_GRP_VIEW: u32 = 0x0000_0100;
pub const KEY_GRP_READ: u32 = 0x0000_0200;
pub const KEY_GRP_WRITE: u32 = 0x0000_0400;
pub const KEY_GRP_SEARCH: u32 = 0x0000_0800;
pub const KEY_GRP_LINK: u32 = 0x0000_1000;
pub const KEY_GRP_SETATTR: u32 = 0x0000_2000;
pub const KEY_GRP_ALL: u32 = 0x0000_3f00;

pub const KEY_OTH_VIEW: u32 = 0x0000_0001;
pub const KEY_OTH_READ: u32 = 0x0000_0002;
pub const KEY_OTH_WRITE: u32 = 0x0000_0004;
pub const KEY_OTH_SEARCH: u32 = 0x0000_0008;
pub const KEY_OTH_LINK: u32 = 0x0000_0010;
pub const KEY_OTH_SETATTR: u32 = 0x0000_0020;
pub const KEY_OTH_ALL: u32 = 0x0000_003f;

pub const KEY_PERM_MASK: u32 = KEY_POS_ALL | KEY_USR_ALL | KEY_GRP_ALL | KEY_OTH_ALL;
pub const DEFAULT_PERM: u32 = KEY_POS_ALL | KEY_USR_ALL | KEY_GRP_VIEW | KEY_OTH_VIEW;

pub const KEY_TYPE_MAX_LEN: usize = 32;
pub const KEY_DESC_MAX_LEN: usize = 4096;
pub const KEY_MAX_PAYLOAD_LEN: usize = 1024 * 1024;
pub const KEY_USER_MAX_PAYLOAD_LEN: usize = 32767;
pub const KEY_BIG_KEY_MAX_PAYLOAD_LEN: usize = 0xfffff;
pub const KEY_MAX_RING_DEPTH: usize = 8;
pub const KEYQUOTA_MAX_KEYS: usize = 200;
pub const KEYQUOTA_MAX_BYTES: usize = 20000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyKind {
    User,
    Logon,
    Keyring,
    BigKey,
    Encrypted,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Key {
    pub kind: KeyKind,
    pub uid: u32,
    pub gid: u32,
    pub perm: u32,
    pub flags: u32,
    pub expiry: u64,
}

pub open spec fn spec_key_perm_allows(k: Key, uid: u32, gid: u32, possessed: bool, need: u32) -> bool {
    need != 0u32 && (
        (spec_effective_key_perm(k.perm, k.uid, k.gid, uid, gid, possessed) & need) == need
        || (need == KEY_NEED_READ && possessed
            && (spec_effective_key_perm(k.perm, k.uid, k.gid, uid, gid, true) & KEY_NEED_SEARCH) == KEY_NEED_SEARCH)
    )
}

pub open spec fn spec_key_allows(k: Key, uid: u32, gid: u32, possessed: bool, need: u32, now: u64) -> bool {
    (k.flags & (KEY_FLAG_REVOKED | KEY_FLAG_DEAD | KEY_FLAG_INVALIDATED)) == 0u32
        && (k.expiry == 0u64 || now < k.expiry)
        && ((need & KEY_NEED_READ) == 0u32 || (k.flags & KEY_FLAG_NEGATIVE) == 0u32)
        && ((need & KEY_NEED_READ) == 0u32 || k.kind != KeyKind::Logon)
        && spec_key_perm_allows(k, uid, gid, possessed, need)
}

pub open spec fn spec_effective_key_perm(
    perm: u32,
    key_uid: u32,
    key_gid: u32,
    uid: u32,
    gid: u32,
    possessed: bool,
) -> u32 {
    let p = if possessed { (perm >> 24u32) & KEY_NEED_ALL } else { 0u32 };
    let u = if key_uid == uid { (perm >> 16u32) & KEY_NEED_ALL } else { 0u32 };
    let g = if key_gid == gid { (perm >> 8u32) & KEY_NEED_ALL } else { 0u32 };
    let o = perm & KEY_NEED_ALL;
    p | u | g | o
}

pub proof fn lemma_key_perm_masks_disjoint()
    ensures
        (KEY_POS_ALL & KEY_USR_ALL) == 0u32,
        (KEY_POS_ALL & KEY_GRP_ALL) == 0u32,
        (KEY_POS_ALL & KEY_OTH_ALL) == 0u32,
        (KEY_USR_ALL & KEY_GRP_ALL) == 0u32,
        (KEY_USR_ALL & KEY_OTH_ALL) == 0u32,
        (KEY_GRP_ALL & KEY_OTH_ALL) == 0u32,
        KEY_PERM_MASK == 0x3f3f_3f3fu32,
        (DEFAULT_PERM & !KEY_PERM_MASK) == 0u32,
{
    assert(
        ((0x3f00_0000u32 & 0x003f_0000u32) == 0u32)
        && ((0x3f00_0000u32 & 0x0000_3f00u32) == 0u32)
        && ((0x3f00_0000u32 & 0x0000_003fu32) == 0u32)
        && ((0x003f_0000u32 & 0x0000_3f00u32) == 0u32)
        && ((0x003f_0000u32 & 0x0000_003fu32) == 0u32)
        && ((0x0000_3f00u32 & 0x0000_003fu32) == 0u32)
        && ((0x3f00_0000u32 | 0x003f_0000u32 | 0x0000_3f00u32 | 0x0000_003fu32) == 0x3f3f_3f3fu32)
        && (((0x3f00_0000u32 | 0x003f_0000u32 | 0x0000_0100u32 | 0x0000_0001u32) & !0x3f3f_3f3fu32) == 0u32)
    ) by (bit_vector);
}

pub fn check_key_perm(
    perm: u32,
    key_uid: u32,
    key_gid: u32,
    uid: u32,
    gid: u32,
    possessed: bool,
    need: u32,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (need != 0u32 && (spec_effective_key_perm(perm, key_uid, key_gid, uid, gid, possessed) & need) == need),
        (need & !KEY_NEED_ALL) != 0u32 ==> res.is_err(),
        perm == 0u32 ==> res.is_err(),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if need == 0 {
        return Err(EACCES);
    }
    let eff = (if possessed { (perm >> 24) & KEY_NEED_ALL } else { 0 })
        | (if key_uid == uid { (perm >> 16) & KEY_NEED_ALL } else { 0 })
        | (if key_gid == gid { (perm >> 8) & KEY_NEED_ALL } else { 0 })
        | (perm & KEY_NEED_ALL);
    proof {
        assert((eff & !0x3fu32) == 0u32) by (bit_vector)
            requires eff == (
                (if possessed { (perm >> 24u32) & 0x3fu32 } else { 0u32 })
                | (if key_uid == uid { (perm >> 16u32) & 0x3fu32 } else { 0u32 })
                | (if key_gid == gid { (perm >> 8u32) & 0x3fu32 } else { 0u32 })
                | (perm & 0x3fu32)
            );
        assert(((need & !0x3fu32) != 0u32) ==> ((eff & need) != need)) by (bit_vector)
            requires (eff & !0x3fu32) == 0u32;
        assert((perm == 0u32 && need != 0u32) ==> ((eff & need) != need)) by (bit_vector)
            requires
                eff == (
                    (if possessed { (perm >> 24u32) & 0x3fu32 } else { 0u32 })
                    | (if key_uid == uid { (perm >> 16u32) & 0x3fu32 } else { 0u32 })
                    | (if key_gid == gid { (perm >> 8u32) & 0x3fu32 } else { 0u32 })
                    | (perm & 0x3fu32)
                );
    }
    if (eff & need) == need {
        Ok(())
    } else {
        Err(EACCES)
    }
}

pub fn check_perm_write_bits(
    perm: u32,
    key_uid: u32,
    key_gid: u32,
    uid: u32,
    gid: u32,
    possessed: bool,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (possessed && (perm & KEY_POS_WRITE) != 0u32)
            || (key_uid == uid && (perm & KEY_USR_WRITE) != 0u32)
            || (key_gid == gid && (perm & KEY_GRP_WRITE) != 0u32)
            || ((perm & KEY_OTH_WRITE) != 0u32)
        ),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    let r = check_key_perm(perm, key_uid, key_gid, uid, gid, possessed, KEY_NEED_WRITE);
    proof {
        let eff = spec_effective_key_perm(perm, key_uid, key_gid, uid, gid, possessed);
        assert(((eff & 0x04u32) == 0x04u32) <==> (
            (possessed && (perm & 0x0400_0000u32) != 0u32)
            || (key_uid == uid && (perm & 0x0004_0000u32) != 0u32)
            || (key_gid == gid && (perm & 0x0000_0400u32) != 0u32)
            || ((perm & 0x0000_0004u32) != 0u32)
        )) by (bit_vector)
            requires eff == (
                (if possessed { (perm >> 24u32) & 0x3fu32 } else { 0u32 })
                | (if key_uid == uid { (perm >> 16u32) & 0x3fu32 } else { 0u32 })
                | (if key_gid == gid { (perm >> 8u32) & 0x3fu32 } else { 0u32 })
                | (perm & 0x3fu32)
            );
    }
    r
}

pub proof fn lemma_key_possession_monotonic(
    perm: u32,
    key_uid: u32,
    key_gid: u32,
    uid: u32,
    gid: u32,
    need: u32,
)
    ensures
        ((spec_effective_key_perm(perm, key_uid, key_gid, uid, gid, false) & need) == need)
            ==> ((spec_effective_key_perm(perm, key_uid, key_gid, uid, gid, true) & need) == need),
{
    let e0 = spec_effective_key_perm(perm, key_uid, key_gid, uid, gid, false);
    let e1 = spec_effective_key_perm(perm, key_uid, key_gid, uid, gid, true);
    let p = (perm >> 24u32) & 0x3fu32;
    let u = if key_uid == uid { (perm >> 16u32) & 0x3fu32 } else { 0u32 };
    let g = if key_gid == gid { (perm >> 8u32) & 0x3fu32 } else { 0u32 };
    let o = perm & 0x3fu32;
    assert(e0 == (0u32 | u | g | o));
    assert(e1 == (p | u | g | o));
    assert((((0u32 | u | g | o) & need) == need) ==> (((p | u | g | o) & need) == need))
        by (bit_vector);
}

pub fn validate_payload_len(kind: KeyKind, plen: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> plen <= KEY_MAX_PAYLOAD_LEN,
        (res.is_ok() && matches!(kind, KeyKind::Keyring)) ==> plen == 0,
        (res.is_ok() && matches!(kind, KeyKind::User | KeyKind::Logon)) ==> plen <= KEY_USER_MAX_PAYLOAD_LEN,
        (res.is_ok() && matches!(kind, KeyKind::BigKey)) ==> plen <= KEY_BIG_KEY_MAX_PAYLOAD_LEN,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if plen > KEY_MAX_PAYLOAD_LEN {
        return Err(EINVAL);
    }
    match kind {
        KeyKind::Keyring => if plen != 0 { return Err(EINVAL); },
        KeyKind::User | KeyKind::Logon => if plen > KEY_USER_MAX_PAYLOAD_LEN { return Err(EINVAL); },
        KeyKind::BigKey => if plen >= 0x10_0000 { return Err(EINVAL); },
        KeyKind::Encrypted => {}
    }
    Ok(())
}

pub fn validate_update_payload_len(plen: usize) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> plen <= KEY_MAX_PAYLOAD_LEN,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if plen > KEY_MAX_PAYLOAD_LEN {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub fn check_quota_charge(
    cur_keys: usize,
    cur_bytes: usize,
    add_bytes: usize,
    max_keys: usize,
    max_bytes: usize,
) -> (res: Result<(usize, usize), i32>)
    ensures
        res.is_ok() ==> (
            res.unwrap().0 == cur_keys + 1
            && res.unwrap().1 == cur_bytes + add_bytes
            && res.unwrap().0 <= max_keys
            && res.unwrap().1 <= max_bytes
        ),
        res.is_err() ==> res.unwrap_err() == EDQUOT,
{
    let Some(nk) = cur_keys.checked_add(1) else { return Err(EDQUOT); };
    let Some(nb) = cur_bytes.checked_add(add_bytes) else { return Err(EDQUOT); };
    if nk > max_keys || nb > max_bytes {
        Err(EDQUOT)
    } else {
        Ok((nk, nb))
    }
}

pub fn is_expired_ts(expiry: u64, now: u64) -> (exp: bool)
    ensures
        exp <==> (expiry != 0u64 && now >= expiry),
{
    expiry != 0 && now >= expiry
}

pub fn check_key_state_bits(flags: u32, expiry: u64, now: u64) -> (res: Result<(), i32>)
    ensures
        (flags & KEY_FLAG_REVOKED) != 0u32 ==> res == Err::<(), i32>(EKEYREVOKED),
        ((flags & KEY_FLAG_REVOKED) == 0u32 && expiry != 0u64 && now >= expiry) ==> res == Err::<(), i32>(EKEYEXPIRED),
        res.is_ok() <==> (
            (flags & (KEY_FLAG_REVOKED | KEY_FLAG_DEAD | KEY_FLAG_INVALIDATED)) == 0u32
            && (expiry == 0u64 || now < expiry)
        ),
{
    if (flags & KEY_FLAG_REVOKED) != 0 {
        proof {
            assert(((flags & 0x02u32) != 0u32) ==> ((flags & (0x02u32 | 0x04u32 | 0x80u32)) != 0u32))
                by (bit_vector);
        }
        return Err(EKEYREVOKED);
    }
    if is_expired_ts(expiry, now) {
        return Err(EKEYEXPIRED);
    }
    if (flags & (KEY_FLAG_DEAD | KEY_FLAG_INVALIDATED)) != 0 {
        proof {
            assert(((flags & (0x04u32 | 0x80u32)) != 0u32)
                ==> ((flags & (0x02u32 | 0x04u32 | 0x80u32)) != 0u32)) by (bit_vector);
        }
        return Err(ENOKEY);
    }
    proof {
        assert(((flags & 0x02u32) == 0u32 && (flags & (0x04u32 | 0x80u32)) == 0u32)
            ==> ((flags & (0x02u32 | 0x04u32 | 0x80u32)) == 0u32)) by (bit_vector);
    }
    Ok(())
}

pub fn next_serial_step(cur: i32) -> (next: i32)
    requires
        3 <= cur && cur <= i32::MAX - 1,
    ensures
        3 <= next && next <= i32::MAX - 1,
{
    if cur >= i32::MAX - 1 { 3 } else { cur + 1 }
}

pub fn validate_keyctl_cmd(cmd: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() ==> (
            res.unwrap() == cmd
            && cmd <= KEYCTL_MAX_CMD
            && cmd != KEYCTL_INSTANTIATE
            && cmd != KEYCTL_NEGATE
            && cmd != KEYCTL_ASSUME_AUTHORITY
        ),
        (cmd == KEYCTL_INSTANTIATE || cmd == KEYCTL_NEGATE || cmd == KEYCTL_ASSUME_AUTHORITY)
            ==> res == Err::<u32, i32>(EINVAL),
        (cmd > KEYCTL_MAX_CMD) ==> res == Err::<u32, i32>(EOPNOTSUPP),
        cmd == KEYCTL_SESSION_TO_PARENT ==> res == Ok::<u32, i32>(cmd),
{
    match cmd {
        KEYCTL_GET_KEYRING_ID
        | KEYCTL_JOIN_SESSION_KEYRING
        | KEYCTL_UPDATE
        | KEYCTL_REVOKE
        | KEYCTL_CHOWN
        | KEYCTL_SETPERM
        | KEYCTL_DESCRIBE
        | KEYCTL_CLEAR
        | KEYCTL_LINK
        | KEYCTL_UNLINK
        | KEYCTL_SEARCH
        | KEYCTL_READ
        | KEYCTL_SET_REQKEY_KEYRING
        | KEYCTL_SET_TIMEOUT
        | KEYCTL_SESSION_TO_PARENT
        | KEYCTL_INVALIDATE
        | KEYCTL_GET_PERSISTENT => Ok(cmd),
        KEYCTL_INSTANTIATE | KEYCTL_NEGATE | KEYCTL_ASSUME_AUTHORITY => Err(EINVAL),
        _ => Err(EOPNOTSUPP),
    }
}

pub fn validate_reqkey_default(req: i32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (req == -1 || (0 <= req && req <= 5) || req == 7),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if req == -1 || (0 <= req && req <= 5) || req == 7 {
        Ok(())
    } else {
        Err(EINVAL)
    }
}

pub fn bounded_copy_len(data_len: usize, buf_len: usize) -> (n: usize)
    ensures
        n <= data_len && n <= buf_len,
        n == (if data_len <= buf_len { data_len } else { buf_len }),
{
    if data_len <= buf_len { data_len } else { buf_len }
}

pub fn release_quota_charge(cur_keys: usize, cur_bytes: usize, sub_bytes: usize) -> (res: (usize, usize))
    ensures
        res.0 <= cur_keys,
        res.1 <= cur_bytes,
{
    let nk = if cur_keys > 0 { cur_keys - 1 } else { 0 };
    let nb = if cur_bytes >= sub_bytes { cur_bytes - sub_bytes } else { 0 };
    (nk, nb)
}

pub fn delta_quota_charge(
    cur_bytes: usize,
    old_bytes: usize,
    new_bytes: usize,
    max_bytes: usize,
) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() ==> res.unwrap() <= max_bytes,
        res.is_err() ==> res.unwrap_err() == EDQUOT,
{
    let nb = if cur_bytes >= old_bytes {
        cur_bytes - old_bytes
    } else {
        0
    };
    let Some(total) = nb.checked_add(new_bytes) else { return Err(EDQUOT); };
    if total > max_bytes {
        Err(EDQUOT)
    } else {
        Ok(total)
    }
}

pub proof fn lemma_key_check_perm_possession_monotonic(
    k: Key,
    uid: u32,
    gid: u32,
    need: u32,
    now: u64,
)
    ensures
        spec_key_allows(k, uid, gid, false, need, now) ==> spec_key_allows(k, uid, gid, true, need, now),
{
    if spec_key_allows(k, uid, gid, false, need, now) {
        lemma_key_possession_monotonic(k.perm, k.uid, k.gid, uid, gid, need);
    }
}

fn eq_bytes(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> a@ =~= b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

impl Key {
    pub fn parse_kind(ktype: &[u8]) -> (res: Result<KeyKind, i32>)
        ensures
            (ktype@.len() > 0 && ktype@[0] == b'.') ==> res == Err::<KeyKind, i32>(EPERM),
            res.is_ok() ==> (ktype@.len() > 0 && ktype@[0] != b'.'),
    {
        if ktype.len() > 0 && ktype[0] == b'.' {
            return Err(EPERM);
        }
        if eq_bytes(ktype, b"user") {
            Ok(KeyKind::User)
        } else if eq_bytes(ktype, b"logon") {
            Ok(KeyKind::Logon)
        } else if eq_bytes(ktype, b"keyring") {
            Ok(KeyKind::Keyring)
        } else if eq_bytes(ktype, b"big_key") {
            Ok(KeyKind::BigKey)
        } else if eq_bytes(ktype, b"encrypted") {
            Ok(KeyKind::Encrypted)
        } else {
            Err(ENODEV)
        }
    }

    pub fn is_keyring(&self) -> (ok: bool)
        ensures
            ok <==> matches!(self.kind, KeyKind::Keyring),
    {
        matches!(self.kind, KeyKind::Keyring)
    }

    pub fn check_perm(
        &self,
        uid: u32,
        gid: u32,
        possessed: bool,
        need: u32,
        now: u64,
    ) -> (res: Result<(), i32>)
        ensures
            (self.flags & KEY_FLAG_REVOKED) != 0u32 ==> res == Err::<(), i32>(EKEYREVOKED),
            ((self.flags & KEY_FLAG_REVOKED) == 0u32 && self.expiry != 0u64 && now >= self.expiry)
                ==> res == Err::<(), i32>(EKEYEXPIRED),
            ((need & KEY_NEED_READ) != 0u32 && matches!(self.kind, KeyKind::Logon)) ==> res.is_err(),
            self.perm == 0u32 ==> res.is_err(),
            res.is_ok() <==> spec_key_allows(*self, uid, gid, possessed, need, now),
    {
        check_key_state_bits(self.flags, self.expiry, now)?;
        if (need & KEY_NEED_READ) != 0 && (self.flags & KEY_FLAG_NEGATIVE) != 0 {
            return Err(ENOKEY);
        }
        if need == KEY_NEED_WRITE {
            proof {
                let kperm = self.perm;
                let kuid = self.uid;
                let kgid = self.gid;
                let eff = spec_effective_key_perm(kperm, kuid, kgid, uid, gid, possessed);
                assert(((eff & 0x04u32) == 0x04u32) <==> (
                    (possessed && (kperm & 0x0400_0000u32) != 0u32)
                    || (kuid == uid && (kperm & 0x0004_0000u32) != 0u32)
                    || (kgid == gid && (kperm & 0x0000_0400u32) != 0u32)
                    || ((kperm & 0x0000_0004u32) != 0u32)
                )) by (bit_vector)
                    requires eff == (
                        (if possessed { (kperm >> 24u32) & 0x3fu32 } else { 0u32 })
                        | (if kuid == uid { (kperm >> 16u32) & 0x3fu32 } else { 0u32 })
                        | (if kgid == gid { (kperm >> 8u32) & 0x3fu32 } else { 0u32 })
                        | (kperm & 0x3fu32)
                    );
            }
        }
        let perm_res = if need == KEY_NEED_WRITE {
            check_perm_write_bits(self.perm, self.uid, self.gid, uid, gid, possessed)
        } else {
            check_key_perm(self.perm, self.uid, self.gid, uid, gid, possessed, need)
        };
        if let Err(e) = perm_res {
            if need != KEY_NEED_READ || e != EACCES || !possessed
                || check_key_perm(self.perm, self.uid, self.gid, uid, gid, true, KEY_NEED_SEARCH).is_err()
            {
                return Err(e);
            }
        }
        if (need & KEY_NEED_READ) != 0 && matches!(self.kind, KeyKind::Logon) {
            return Err(EOPNOTSUPP);
        }
        proof {
            if self.perm == 0u32 {
                let kuid = self.uid;
                let kgid = self.gid;
                let effp = spec_effective_key_perm(self.perm, kuid, kgid, uid, gid, possessed);
                let effs = spec_effective_key_perm(self.perm, kuid, kgid, uid, gid, true);
                assert((0u32 & 0x0400_0000u32) == 0u32
                    && (0u32 & 0x0004_0000u32) == 0u32
                    && (0u32 & 0x0000_0400u32) == 0u32
                    && (0u32 & 0x0000_0004u32) == 0u32) by (bit_vector);
                assert(effp == 0u32 && effs == 0u32) by (bit_vector)
                    requires
                        effp == (
                            (if possessed { (0u32 >> 24u32) & 0x3fu32 } else { 0u32 })
                            | (if kuid == uid { (0u32 >> 16u32) & 0x3fu32 } else { 0u32 })
                            | (if kgid == gid { (0u32 >> 8u32) & 0x3fu32 } else { 0u32 })
                            | (0u32 & 0x3fu32)
                        ),
                        effs == (
                            ((0u32 >> 24u32) & 0x3fu32)
                            | (if kuid == uid { (0u32 >> 16u32) & 0x3fu32 } else { 0u32 })
                            | (if kgid == gid { (0u32 >> 8u32) & 0x3fu32 } else { 0u32 })
                            | (0u32 & 0x3fu32)
                        );
            }
        }
        Ok(())
    }

    pub fn check_possession_node(&self, uid: u32, gid: u32, now: u64) -> (ok: bool)
        ensures
            ok ==> spec_key_allows(*self, uid, gid, true, KEY_NEED_SEARCH, now),
    {
        if (self.flags & KEY_FLAG_NEGATIVE) != 0 {
            return false;
        }
        if check_key_state_bits(self.flags, self.expiry, now).is_err() {
            return false;
        }
        proof {
            assert((0x08u32 & 0x02u32) == 0u32) by (bit_vector);
        }
        check_key_perm(self.perm, self.uid, self.gid, uid, gid, true, KEY_NEED_SEARCH).is_ok()
    }

    pub fn check_search_candidate(&self, uid: u32, gid: u32, possessed: bool, now: u64) -> (res: Result<(), i32>)
        ensures
            (self.flags & KEY_FLAG_REVOKED) != 0u32 ==> res == Err::<(), i32>(EKEYREVOKED),
            ((self.flags & KEY_FLAG_REVOKED) == 0u32 && self.expiry != 0u64 && now >= self.expiry)
                ==> res == Err::<(), i32>(EKEYEXPIRED),
            res.is_ok() <==> (
                (self.flags & KEY_FLAG_NEGATIVE) == 0u32
                && spec_key_allows(*self, uid, gid, possessed, KEY_NEED_SEARCH, now)
            ),
    {
        check_key_state_bits(self.flags, self.expiry, now)?;
        if (self.flags & KEY_FLAG_NEGATIVE) != 0 {
            return Err(ENOKEY);
        }
        proof {
            assert((0x08u32 & 0x02u32) == 0u32) by (bit_vector);
        }
        check_key_perm(self.perm, self.uid, self.gid, uid, gid, possessed, KEY_NEED_SEARCH)
    }

    pub fn check_search_keyring(&self, uid: u32, gid: u32, possessed: bool, now: u64) -> (ok: bool)
        ensures
            ok ==> (matches!(self.kind, KeyKind::Keyring) && spec_key_allows(*self, uid, gid, possessed, KEY_NEED_SEARCH, now)),
    {
        if !self.is_keyring() {
            return false;
        }
        if check_key_state_bits(self.flags, self.expiry, now).is_err() {
            return false;
        }
        proof {
            assert((0x08u32 & 0x02u32) == 0u32) by (bit_vector);
        }
        check_key_perm(self.perm, self.uid, self.gid, uid, gid, possessed, KEY_NEED_SEARCH).is_ok()
    }
}

pub fn check_setperm_access(
    k: &Key,
    uid: u32,
    gid: u32,
    possessed: bool,
    new_perm: u32,
    has_sys_admin: bool,
    now: u64,
) -> (res: Result<(), i32>)
    ensures
        (new_perm & !KEY_PERM_MASK) != 0u32 ==> res == Err::<(), i32>(EINVAL),
        res.is_ok() ==> ((new_perm & !KEY_PERM_MASK) == 0u32 && (k.uid == uid || has_sys_admin) && spec_key_allows(*k, uid, gid, possessed, KEY_NEED_SETATTR, now)),
{
    if (new_perm & !KEY_PERM_MASK) != 0 {
        return Err(EINVAL);
    }
    k.check_perm(uid, gid, possessed, KEY_NEED_SETATTR, now)?;
    if k.uid != uid && !has_sys_admin {
        return Err(EACCES);
    }
    Ok(())
}

pub fn check_chown_access(uid: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> uid == 0u32,
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if uid != 0 {
        Err(EACCES)
    } else {
        Ok(())
    }
}

pub fn check_get_persistent_access(target_uid: u32, uid: u32) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (target_uid == uid || uid == 0u32),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if target_uid != uid && uid != 0 {
        Err(EPERM)
    } else {
        Ok(())
    }
}

pub fn encode_children_serials(children: &[i32]) -> (out: Vec<u8>)
    requires
        children@.len() <= usize::MAX / 4,
    ensures
        out@.len() == children@.len() * 4,
{
    let mut raw: Vec<u8> = Vec::with_capacity(children.len() * 4);
    let mut i: usize = 0;
    while i < children.len()
        invariant
            0 <= i <= children@.len(),
            raw@.len() == i * 4,
        decreases children@.len() - i,
    {
        #[verifier::truncate]
        let c = children[i] as u32;
        #[verifier::truncate]
        let b0 = (c & 0xffu32) as u8;
        #[verifier::truncate]
        let b1 = ((c >> 8u32) & 0xffu32) as u8;
        #[verifier::truncate]
        let b2 = ((c >> 16u32) & 0xffu32) as u8;
        #[verifier::truncate]
        let b3 = ((c >> 24u32) & 0xffu32) as u8;
        raw.push(b0);
        raw.push(b1);
        raw.push(b2);
        raw.push(b3);
        i += 1;
    }
    raw
}

} // verus!
