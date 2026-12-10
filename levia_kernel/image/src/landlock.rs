// SPDX-License-Identifier: Apache-2.0
//! securityfs (/sys/kernel/security) and the Landlock LSM (syscalls 444..446).
extern crate alloc;
use crate::anon::{AnonFile, AnonHandle};
use crate::uaccess::{copy_from_user, copy_to_user};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::synthfs::SynthFs;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_sec::landlock::*;

verus! {

exec static DOMAIN_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);
exec static LL_RULES_CLASS: LockClass = LockClass::new("landlock_ruleset");
pub exec static LANDLOCK_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);

pub enum CreateRulesetAction {
    Version,
    Errata,
    Create {
        handled_fs: u64,
        handled_net: u64,
        scoped: u64,
        quiet_fs: u64,
        quiet_net: u64,
        quiet_scoped: u64,
        handled_permissions: u64,
    },
}

fn le_u32_4(b: &[u8; 4]) -> (v: u32) {
    (b[0] as u32)
        | ((b[1] as u32) << 8u32)
        | ((b[2] as u32) << 16u32)
        | ((b[3] as u32) << 24u32)
}

fn le_u64_at_56(b: &[u8; 56], off: usize) -> (v: u64)
    requires off + 8 <= 56,
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

fn le_u64_at_24(b: &[u8; 24], off: usize) -> (v: u64)
    requires off + 8 <= 24,
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

fn le_u64_at_16(b: &[u8; 16], off: usize) -> (v: u64)
    requires off + 8 <= 16,
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

fn le_u64_at_12(b: &[u8; 12]) -> (v: u64) {
    (b[0] as u64)
        | ((b[1] as u64) << 8u64)
        | ((b[2] as u64) << 16u64)
        | ((b[3] as u64) << 24u64)
        | ((b[4] as u64) << 32u64)
        | ((b[5] as u64) << 40u64)
        | ((b[6] as u64) << 48u64)
        | ((b[7] as u64) << 56u64)
}

fn le_i32_at_12_8(b: &[u8; 12]) -> (v: i32) {
    let raw: u32 = (b[8] as u32)
        | ((b[9] as u32) << 8u32)
        | ((b[10] as u32) << 16u32)
        | ((b[11] as u32) << 24u32);
    #[verifier::truncate]
    let s = raw as i32;
    s
}

fn encode_u32_le_4(v: u32) -> (out: [u8; 4]) {
    #[verifier::truncate]
    let b0 = (v & 0xffu32) as u8;
    #[verifier::truncate]
    let b1 = ((v >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate]
    let b2 = ((v >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate]
    let b3 = ((v >> 24u32) & 0xffu32) as u8;
    [b0, b1, b2, b3]
}

fn encode_u64_le_8(v: u64) -> (out: [u8; 8]) {
    #[verifier::truncate]
    let b0 = (v & 0xffu64) as u8;
    #[verifier::truncate]
    let b1 = ((v >> 8u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b2 = ((v >> 16u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b3 = ((v >> 24u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b4 = ((v >> 32u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b5 = ((v >> 40u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b6 = ((v >> 48u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b7 = ((v >> 56u64) & 0xffu64) as u8;
    [b0, b1, b2, b3, b4, b5, b6, b7]
}

fn slice_copy_from_user_56(dst: &mut [u8; 56], head: usize, src: u64) -> (res: Result<(), i32>)
    requires head <= 56,
{
    let mut tmp: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < head
        invariant 0 <= i <= head, tmp@.len() == i,
        decreases head - i,
    {
        tmp.push(0u8);
        i += 1;
    }
    if copy_from_user(tmp.as_mut_slice(), src).is_err() {
        return Err(EFAULT);
    }
    let mut j: usize = 0;
    while j < head
        invariant 0 <= j <= head <= 56, tmp@.len() == head,
        decreases head - j,
    {
        dst[j] = tmp[j];
        j += 1;
    }
    Ok(())
}

pub fn parse_create_ruleset_attr(attr: u64, size: usize, flags: u32) -> (res: Result<CreateRulesetAction, i32>)
    ensures
        (flags & !(LANDLOCK_CREATE_RULESET_VERSION | LANDLOCK_CREATE_RULESET_ERRATA)) != 0u32
            ==> res == Err::<CreateRulesetAction, i32>(EINVAL),
        (flags == LANDLOCK_CREATE_RULESET_VERSION && attr == 0u64 && size == 0usize)
            ==> res matches Ok(CreateRulesetAction::Version),
        (flags == LANDLOCK_CREATE_RULESET_ERRATA && attr == 0u64 && size == 0usize)
            ==> res matches Ok(CreateRulesetAction::Errata),
        (flags == 0u32 && attr == 0u64) ==> res == Err::<CreateRulesetAction, i32>(EFAULT),
        (flags == 0u32 && attr != 0u64 && size < 8usize) ==> res == Err::<CreateRulesetAction, i32>(EINVAL),
        (flags == 0u32 && attr != 0u64 && size > 4096usize) ==> res == Err::<CreateRulesetAction, i32>(E2BIG),
{
    let mask: u32 = LANDLOCK_CREATE_RULESET_VERSION | LANDLOCK_CREATE_RULESET_ERRATA;
    proof {
        assert(
            ((flags == 0u32) ==> (flags & !mask) == 0u32)
            && ((flags == 1u32) ==> (flags & !mask) == 0u32)
            && ((flags == 2u32) ==> (flags & !mask) == 0u32)
        ) by (bit_vector)
            requires mask == ((1u32 << 0u32) | (1u32 << 1u32));
        assert(LANDLOCK_CREATE_RULESET_VERSION == 1u32 && LANDLOCK_CREATE_RULESET_ERRATA == 2u32) by (bit_vector);
    }
    if (flags & !mask) != 0 {
        return Err(EINVAL);
    }
    if flags == LANDLOCK_CREATE_RULESET_VERSION {
        if attr != 0 || size != 0 {
            return Err(EINVAL);
        }
        return Ok(CreateRulesetAction::Version);
    }
    if flags == LANDLOCK_CREATE_RULESET_ERRATA {
        if attr != 0 || size != 0 {
            return Err(EINVAL);
        }
        return Ok(CreateRulesetAction::Errata);
    }
    if flags != 0 {
        return Err(EINVAL);
    }
    if attr == 0 {
        return Err(EFAULT);
    }
    if size < 8 {
        return Err(EINVAL);
    }
    if size > 4096 {
        return Err(E2BIG);
    }
    let mut buf = [0u8; 56];
    let head = if size < 56 { size } else { 56 };
    slice_copy_from_user_56(&mut buf, head, attr)?;
    if size > 56 {
        let tail_len = size - 56;
        let Some(tail_addr) = attr.checked_add(56u64) else {
            return Err(EFAULT);
        };
        let mut tail: Vec<u8> = Vec::new();
        let mut k: usize = 0;
        while k < tail_len
            invariant
                0 <= k <= tail_len,
                tail@.len() == k,
                flags == 0u32 && attr != 0u64 && 8usize <= size && size <= 4096usize,
                (flags & !(LANDLOCK_CREATE_RULESET_VERSION | LANDLOCK_CREATE_RULESET_ERRATA)) == 0u32,
            decreases tail_len - k,
        {
            tail.push(0u8);
            k += 1;
        }
        if copy_from_user(tail.as_mut_slice(), tail_addr).is_err() {
            return Err(EFAULT);
        }
        let mut idx: usize = 0;
        while idx < tail.len()
            invariant
                0 <= idx <= tail@.len(),
                flags == 0u32 && attr != 0u64 && 8usize <= size && size <= 4096usize,
                (flags & !(LANDLOCK_CREATE_RULESET_VERSION | LANDLOCK_CREATE_RULESET_ERRATA)) == 0u32,
            decreases tail@.len() - idx,
        {
            if tail[idx] != 0u8 {
                return Err(E2BIG);
            }
            idx += 1;
        }
    }
    let handled_fs = le_u64_at_56(&buf, 0);
    let handled_net = if size >= 16 { le_u64_at_56(&buf, 8) } else { 0u64 };
    let scoped = if size >= 24 { le_u64_at_56(&buf, 16) } else { 0u64 };
    let quiet_fs = if size >= 32 { le_u64_at_56(&buf, 24) } else { 0u64 };
    let quiet_net = if size >= 40 { le_u64_at_56(&buf, 32) } else { 0u64 };
    let quiet_scoped = if size >= 48 { le_u64_at_56(&buf, 40) } else { 0u64 };
    let handled_permissions = if size >= 56 { le_u64_at_56(&buf, 48) } else { 0u64 };
    validate_ruleset_masks_v12(
        handled_fs,
        handled_net,
        scoped,
        quiet_fs,
        quiet_net,
        quiet_scoped,
        handled_permissions,
    )?;
    Ok(CreateRulesetAction::Create {
        handled_fs,
        handled_net,
        scoped,
        quiet_fs,
        quiet_net,
        quiet_scoped,
        handled_permissions,
    })
}

pub fn read_namespace_attr(rule_attr: u64, handled_permissions: u64) -> (res: Result<(u64, u64), i32>)
    ensures
        rule_attr == 0u64 ==> res == Err::<(u64, u64), i32>(EFAULT),
        res.is_ok() ==> (handled_permissions & LANDLOCK_PERMISSION_NAMESPACE_USE) != 0u64,
{
    if rule_attr == 0 {
        return Err(EFAULT);
    }
    let mut buf = [0u8; 24];
    if copy_from_user(&mut buf, rule_attr).is_err() {
        return Err(EFAULT);
    }
    let permissions = le_u64_at_24(&buf, 0);
    let allowed_ns = le_u64_at_24(&buf, 8);
    let quiet_ns = le_u64_at_24(&buf, 16);
    validate_namespace_rule(handled_permissions, permissions, allowed_ns, quiet_ns)
}

pub fn read_capability_attr(rule_attr: u64, handled_permissions: u64) -> (res: Result<(u64, u64), i32>)
    ensures
        rule_attr == 0u64 ==> res == Err::<(u64, u64), i32>(EFAULT),
        res.is_ok() ==> (handled_permissions & LANDLOCK_PERMISSION_CAPABILITY_USE) != 0u64,
{
    if rule_attr == 0 {
        return Err(EFAULT);
    }
    let mut buf = [0u8; 24];
    if copy_from_user(&mut buf, rule_attr).is_err() {
        return Err(EFAULT);
    }
    let permissions = le_u64_at_24(&buf, 0);
    let allowed_caps = le_u64_at_24(&buf, 8);
    let quiet_caps = le_u64_at_24(&buf, 16);
    validate_capability_rule(handled_permissions, permissions, allowed_caps, quiet_caps)
}

pub fn read_path_beneath_attr(rule_attr: u64, handled_fs: u64) -> (res: Result<(u64, i32), i32>)
    ensures
        rule_attr == 0u64 ==> res == Err::<(u64, i32), i32>(EFAULT),
        res.is_ok() ==> (res.unwrap().0 != 0u64 && (res.unwrap().0 & !handled_fs) == 0u64),
{
    if rule_attr == 0 {
        return Err(EFAULT);
    }
    let mut buf = [0u8; 12];
    if copy_from_user(&mut buf, rule_attr).is_err() {
        return Err(EFAULT);
    }
    let allowed_access = le_u64_at_12(&buf);
    let parent_fd = le_i32_at_12_8(&buf);
    validate_path_beneath_rule(handled_fs, allowed_access)?;
    Ok((allowed_access, parent_fd))
}

pub fn read_net_port_attr(rule_attr: u64, handled_net: u64) -> (res: Result<(u16, u64), i32>)
    ensures
        rule_attr == 0u64 ==> res == Err::<(u16, u64), i32>(EFAULT),
        res.is_ok() ==> (res.unwrap().1 != 0u64 && (res.unwrap().1 & !handled_net) == 0u64),
{
    if rule_attr == 0 {
        return Err(EFAULT);
    }
    let mut buf = [0u8; 16];
    if copy_from_user(&mut buf, rule_attr).is_err() {
        return Err(EFAULT);
    }
    let allowed_access = le_u64_at_16(&buf, 0);
    let port_u64 = le_u64_at_16(&buf, 8);
    let port = validate_net_port_rule(handled_net, allowed_access, port_u64)?;
    Ok((port, allowed_access))
}

pub fn sys_lsm_list_modules(ids_ptr: u64, size_ptr: u64, flags: u32) -> (res: Result<i64, i32>)
    ensures
        flags != 0u32 ==> res == Err::<i64, i32>(EINVAL),
        (flags == 0u32 && (ids_ptr == 0u64 || size_ptr == 0u64)) ==> res == Err::<i64, i32>(EFAULT),
        res.is_ok() ==> res.unwrap() == 2i64,
{
    if flags != 0 {
        return Err(EINVAL);
    }
    if ids_ptr == 0 || size_ptr == 0 {
        return Err(EFAULT);
    }
    let mut cap_buf = [0u8; 4];
    if copy_from_user(&mut cap_buf, size_ptr).is_err() {
        return Err(EFAULT);
    }
    let cap = le_u32_4(&cap_buf);
    let need: u32 = 16; // 2 * 8 (LSM_ID_CAPABILITY = 100, LSM_ID_LANDLOCK = 110)
    let need_buf = encode_u32_le_4(need);
    if copy_to_user(size_ptr, &need_buf).is_err() {
        return Err(EFAULT);
    }
    if cap < need {
        return Err(E2BIG);
    }
    let id0 = encode_u64_le_8(100u64);
    let id1 = encode_u64_le_8(110u64);
    if copy_to_user(ids_ptr, &id0).is_err() {
        return Err(EFAULT);
    }
    let Some(next_ptr) = ids_ptr.checked_add(8u64) else {
        return Err(EFAULT);
    };
    if copy_to_user(next_ptr, &id1).is_err() {
        return Err(EFAULT);
    }
    Ok(2)
}

pub fn sys_lsm_get_self_attr(_attr: u32, _ctx: u64, size_ptr: u64, flags: u32) -> (res: Result<i64, i32>)
    ensures
        ((flags & !1u32) != 0u32 || size_ptr == 0u64) ==> res == Err::<i64, i32>(EINVAL),
        res.is_err(),
{
    if (flags & !1u32) != 0 || size_ptr == 0 {
        return Err(EINVAL);
    }
    let mut buf = [0u8; 4];
    if copy_from_user(&mut buf, size_ptr).is_err() {
        return Err(EFAULT);
    }
    Err(EOPNOTSUPP)
}

pub fn sys_lsm_set_self_attr(_attr: u32, _ctx: u64, _size: u32, flags: u32) -> (res: Result<i64, i32>)
    ensures
        flags != 0u32 ==> res == Err::<i64, i32>(EINVAL),
        flags == 0u32 ==> res == Err::<i64, i32>(EOPNOTSUPP),
{
    if flags != 0 {
        return Err(EINVAL);
    }
    Err(EOPNOTSUPP)
}

fn clone_path_rules(src: &Vec<(Vec<u8>, u64)>) -> Vec<(Vec<u8>, u64)> {
    let mut out: Vec<(Vec<u8>, u64)> = Vec::new();
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src@.len(),
        decreases src@.len() - i,
    {
        let entry = &src[i];
        out.push((vfs::vops::vec_from_slice(entry.0.as_slice()), entry.1));
        i += 1;
    }
    out
}

fn clone_net_rules(src: &Vec<(u16, u64)>) -> Vec<(u16, u64)> {
    let mut out: Vec<(u16, u64)> = Vec::new();
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src@.len(),
        decreases src@.len() - i,
    {
        let entry = &src[i];
        out.push((entry.0, entry.1));
        i += 1;
    }
    out
}

fn clone_layer(src: &LandlockLayer) -> LandlockLayer {
    LandlockLayer {
        domain_id: src.domain_id,
        handled_fs: src.handled_fs,
        handled_net: src.handled_net,
        scoped: src.scoped,
        quiet_fs: src.quiet_fs,
        quiet_net: src.quiet_net,
        quiet_scoped: src.quiet_scoped,
        handled_permissions: src.handled_permissions,
        allowed_ns_types: src.allowed_ns_types,
        quiet_ns_types: src.quiet_ns_types,
        allowed_caps: src.allowed_caps,
        quiet_caps: src.quiet_caps,
        path_rules: clone_path_rules(&src.path_rules),
        net_rules: clone_net_rules(&src.net_rules),
    }
}

fn copy_process_layers(p: &crate::process::Process) -> Vec<LandlockLayer> {
    let g = p.landlock.lock_irqsave();
    let layers: &Vec<Arc<LandlockLayer>> = &*g;
    let mut out: Vec<LandlockLayer> = Vec::new();
    let mut i: usize = 0;
    while i < layers.len()
        invariant
            0 <= i <= layers@.len(),
        decreases layers@.len() - i,
    {
        let l: &LandlockLayer = &*layers[i];
        out.push(clone_layer(l));
        i += 1;
    }
    out
}

fn copy_domain_ids(p: &crate::process::Process) -> Vec<u64> {
    let g = p.landlock.lock_irqsave();
    let layers: &Vec<Arc<LandlockLayer>> = &*g;
    let mut out: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < layers.len()
        invariant
            0 <= i <= layers@.len(),
        decreases layers@.len() - i,
    {
        out.push(layers[i].domain_id);
        i += 1;
    }
    out
}

pub fn normalize_abs_path(s: &str) -> String {
    let bytes = normalize_abs_bytes(s.as_bytes());
    match vfs::vops::bytes_to_utf8_string(bytes) {
        Ok(st) => st,
        Err(_) => String::from("/"),
    }
}

pub fn new_securityfs() -> Arc<SynthFs> {
    let sec = Arc::new(SynthFs::new("securityfs", SECURITYFS_MAGIC));
    sec.text("lsm", || String::from("capability,selinux,landlock"));
    sec
}

pub struct RulesetRules {
    pub path_rules: Vec<(Vec<u8>, u64)>,
    pub net_rules: Vec<(u16, u64)>,
    pub allowed_ns_types: u64,
    pub quiet_ns_types: u64,
    pub allowed_caps: u64,
    pub quiet_caps: u64,
}

pub struct LandlockRuleset {
    pub id: u64,
    pub handled_fs: u64,
    pub handled_net: u64,
    pub scoped: u64,
    pub quiet_fs: u64,
    pub quiet_net: u64,
    pub quiet_scoped: u64,
    pub handled_permissions: u64,
    rules: SpinLock<RulesetRules>,
}

impl AnonFile for LandlockRuleset {
    fn name(&self) -> &'static str { "[landlock-ruleset]" }
    fn anon_id(&self) -> u64 { self.id }
    fn poll(&self) -> u16 { 0 }
}

pub fn sys_landlock_create_ruleset(attr: u64, size: usize, flags: u32) -> Result<i64, i32> {
    match parse_create_ruleset_attr(attr, size, flags)? {
        CreateRulesetAction::Version => Ok(LANDLOCK_ABI_VERSION),
        CreateRulesetAction::Errata => Ok(0),
        CreateRulesetAction::Create {
            handled_fs,
            handled_net,
            scoped,
            quiet_fs,
            quiet_net,
            quiet_scoped,
            handled_permissions,
        } => {
            let rs = Arc::new(LandlockRuleset {
                id: crate::anon::next_anon_id(),
                handled_fs,
                handled_net,
                scoped,
                quiet_fs,
                quiet_net,
                quiet_scoped,
                handled_permissions,
                rules: SpinLock::new(
                    &LL_RULES_CLASS,
                    RulesetRules {
                        path_rules: Vec::new(),
                        net_rules: Vec::new(),
                        allowed_ns_types: 0,
                        quiet_ns_types: 0,
                        allowed_caps: 0,
                        quiet_caps: 0,
                    },
                ),
            });
            crate::anon::install_anon(AnonHandle::Landlock(rs), crate::process::O_CLOEXEC)
        }
    }
}

pub fn sys_landlock_add_rule(ruleset_fd: i32, rule_type: u32, rule_attr: u64, flags: u32) -> Result<i64, i32> {
    const EBADFD: i32 = 77;
    if flags != 0 { return Err(EINVAL); }
    if rule_attr == 0 { return Err(EFAULT); }
    let f = crate::syscall::file(ruleset_fd)?;
    let a = match &f.kind {
        crate::process::Kind::Anon(a) => a,
        _ => return Err(EBADFD),
    };
    let rs = match a.as_landlock() {
        Some(r) => r,
        None => return Err(EBADFD),
    };
    match rule_type {
        LANDLOCK_RULE_PATH_BENEATH => {
            let (allowed_access, parent_fd) = read_path_beneath_attr(rule_attr, rs.handled_fs)?;
            let pf = crate::syscall::file(parent_fd)?;
            let (ns, loc) = match pf.loc() {
                Some(v) => v,
                None => return Err(EBADF),
            };
            let norm = match ns.path_of(loc) {
                Ok(s) => normalize_abs_bytes(s.as_str().as_bytes()),
                Err(_) => match &pf.path {
                    Some(s) => normalize_abs_bytes(s.as_str().as_bytes()),
                    None => normalize_abs_bytes(b"/"),
                },
            };
            let mut rg = rs.rules.lock_irqsave();
            (&mut *rg).path_rules.push((norm, allowed_access));
            Ok(0)
        }
        LANDLOCK_RULE_NET_PORT => {
            let (port, allowed_access) = read_net_port_attr(rule_attr, rs.handled_net)?;
            let mut rg = rs.rules.lock_irqsave();
            (&mut *rg).net_rules.push((port, allowed_access));
            Ok(0)
        }
        LANDLOCK_RULE_NAMESPACE => {
            let (allowed_ns, quiet_ns) = read_namespace_attr(rule_attr, rs.handled_permissions)?;
            let mut rg = rs.rules.lock_irqsave();
            (&mut *rg).allowed_ns_types |= allowed_ns;
            (&mut *rg).quiet_ns_types |= quiet_ns;
            Ok(0)
        }
        LANDLOCK_RULE_CAPABILITY => {
            let (allowed_caps, quiet_caps) = read_capability_attr(rule_attr, rs.handled_permissions)?;
            let mut rg = rs.rules.lock_irqsave();
            (&mut *rg).allowed_caps |= allowed_caps;
            (&mut *rg).quiet_caps |= quiet_caps;
            Ok(0)
        }
        _ => Err(EINVAL),
    }
}

pub fn sys_landlock_restrict_self(ruleset_fd: i32, flags: u32) -> Result<i64, i32> {
    const EBADFD: i32 = 77;
    let p = match crate::process::current_process() {
        Some(p) => p,
        None => return Err(EINVAL),
    };
    let no_new_privs = {
        let pg = p.prctl.lock_irqsave();
        match pg.get(&38) {
            Some(&v) => v != 0,
            None => false,
        }
    };
    let uns = p.ns.lock_irqsave().user.clone();
    let has_cap = crate::nsproxy::ns_capable(&uns, crate::perm::CAP_SYS_ADMIN);
    if validate_restrict_self(ruleset_fd, flags, no_new_privs, has_cap)? {
        return Ok(0);
    }
    let f = crate::syscall::file(ruleset_fd)?;
    let a = match &f.kind {
        crate::process::Kind::Anon(a) => a,
        _ => return Err(EBADFD),
    };
    let rs = match a.as_landlock() {
        Some(r) => r,
        None => return Err(EBADFD),
    };
    if (flags & LANDLOCK_RESTRICT_SELF_TSYNC) != 0 && !no_new_privs {
        let mut pg = p.prctl.lock_irqsave();
        (&mut *pg).insert(38, 1);
    }
    let (path_rules, net_rules, allowed_ns_types, quiet_ns_types, allowed_caps, quiet_caps) = {
        let rg = rs.rules.lock_irqsave();
        (
            clone_path_rules(&rg.path_rules),
            clone_net_rules(&rg.net_rules),
            rg.allowed_ns_types,
            rg.quiet_ns_types,
            rg.allowed_caps,
            rg.quiet_caps,
        )
    };
    let domain_id = DOMAIN_SEQ.fetch_add(1);
    let layer = LandlockLayer {
        domain_id,
        handled_fs: rs.handled_fs,
        handled_net: rs.handled_net,
        scoped: rs.scoped,
        quiet_fs: rs.quiet_fs,
        quiet_net: rs.quiet_net,
        quiet_scoped: rs.quiet_scoped,
        handled_permissions: rs.handled_permissions,
        allowed_ns_types,
        quiet_ns_types,
        allowed_caps,
        quiet_caps,
        path_rules,
        net_rules,
    };
    let mut ll = p.landlock.lock_irqsave();
    let layers: &mut Vec<Arc<LandlockLayer>> = &mut *ll;
    let mut domain = Landlock::new();
    let mut i: usize = 0;
    while i < layers.len()
        invariant
            0 <= i <= layers@.len(),
        decreases layers@.len() - i,
    {
        domain.restrict(clone_layer(&*layers[i]))?;
        i += 1;
    }
    domain.restrict(clone_layer(&layer))?;
    layers.push(Arc::new(layer));
    LANDLOCK_ACTIVE.store(true);
    vfs::vops::drop_val(ll);
    crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_DOMAIN, 446, 0, domain_id, flags as u64);
    Ok(0)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn is_active() -> bool {
    LANDLOCK_ACTIVE.load_relaxed()
}

pub fn has_rules() -> bool {
    if !LANDLOCK_ACTIVE.load_relaxed() {
        return false;
    }
    match crate::process::current_process() {
        Some(p) => !p.landlock.lock_irqsave().is_empty(),
        None => false,
    }
}

pub fn check_path(path: &str, access: u64) -> (res: Result<(), i32>)
    ensures
        access == 0u64 ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if access == 0 || !LANDLOCK_ACTIVE.load_relaxed() { return Ok(()); }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() { return Ok(()); }
    let domain = Landlock { layers };
    if let Err(e) = domain.check_access(path.as_bytes(), access) {
        let deny_id = domain.first_denying_fs_domain(path.as_bytes(), access);
        crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_ACCESS, 0, e, deny_id, access);
        return Err(e);
    }
    Ok(())
}

pub fn check_net(port: u16, access: u64) -> (res: Result<(), i32>)
    ensures
        access == 0u64 ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if access == 0 || !LANDLOCK_ACTIVE.load_relaxed() { return Ok(()); }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() { return Ok(()); }
    let domain = Landlock { layers };
    if let Err(e) = domain.check_net(port, access) {
        let deny_id = domain.first_denying_net_domain(port, access);
        crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_ACCESS, 0, e, deny_id, access);
        return Err(e);
    }
    Ok(())
}

pub fn current_domain_ids() -> Vec<u64> {
    if !LANDLOCK_ACTIVE.load_relaxed() { return Vec::new(); }
    let Some(p) = crate::process::current_process() else { return Vec::new() };
    let layers = copy_process_layers(&*p);
    Landlock { layers }.domain_ids()
}

pub fn check_scope_against(target_domains: &[u64], scope_bit: u64) -> Result<(), i32> {
    if !LANDLOCK_ACTIVE.load_relaxed() { return Ok(()); }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() { return Ok(()); }
    let domain = Landlock { layers };
    if let Err(e) = domain.check_scope(scope_bit, target_domains) {
        let deny_id = domain.first_denying_scope_domain(scope_bit, target_domains);
        crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_ACCESS, 0, e, deny_id, scope_bit);
        return Err(e);
    }
    Ok(())
}

pub fn check_scope_signal(target: &Arc<crate::process::Process>) -> Result<(), i32> {
    if !LANDLOCK_ACTIVE.load_relaxed() { return Ok(()); }
    let is_self = match crate::process::current_process() {
        Some(me) => me.pid == target.pid,
        None => false,
    };
    if is_self {
        return Ok(());
    }
    let td = copy_domain_ids(&**target);
    check_scope_against(td.as_slice(), LANDLOCK_SCOPE_SIGNAL)
}

#[allow(dead_code)]
pub fn landlock_may_rename(
    old_parent_path: &str,
    old_mode: u32,
    new_parent_path: &str,
    dst_existing_mode: Option<u32>,
    same_dir: bool,
) -> Result<(), i32> {
    if !has_rules() { return Ok(()); }
    let (need_refer, rm_bit, mk_bit, dst_rm_opt) = rename_access_masks(old_mode, dst_existing_mode, same_dir);
    if need_refer {
        check_path(old_parent_path, LANDLOCK_ACCESS_FS_REFER)?;
        check_path(new_parent_path, LANDLOCK_ACCESS_FS_REFER)?;
    }
    check_path(old_parent_path, rm_bit)?;
    check_path(new_parent_path, mk_bit)?;
    if let Some(drm) = dst_rm_opt {
        check_path(new_parent_path, drm)?;
    }
    Ok(())
}

pub fn landlock_may_mount() -> Result<(), i32> {
    if !LANDLOCK_ACTIVE.load_relaxed() { return Ok(()); }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() { return Ok(()); }
    let domain = Landlock { layers };
    if let Err(e) = domain.check_mount() {
        if let Some((dom_id, handled_fs)) = domain.first_denying_mount_layer() {
            crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_ACCESS, 40, e, dom_id, handled_fs);
        }
        return Err(e);
    }
    Ok(())
}

pub fn landlock_may_ptrace(target: &Arc<crate::process::Process>) -> Result<(), i32> {
    if !LANDLOCK_ACTIVE.load_relaxed() { return Ok(()); }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() { return Ok(()); }
    let domain = Landlock { layers };
    let target_domains = copy_domain_ids(&**target);
    if let Err(e) = domain.check_ptrace(target_domains.as_slice()) {
        let dom_ids = domain.domain_ids();
        let dom = if dom_ids.len() > 0 { dom_ids[dom_ids.len() - 1] } else { 0 };
        crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_ACCESS, 117, e, dom, 0);
        return Err(e);
    }
    Ok(())
}

pub fn landlock_may_udp(port: u16, is_bind: bool) -> Result<(), i32> {
    check_net(port, udp_access_mask(is_bind))
}

pub fn landlock_may_ioctl(path: &str, is_device: bool, cmd: u32) -> Result<(), i32> {
    if let Some(acc) = ioctl_required_access(is_device, cmd) {
        check_path(path, acc)?;
    }
    Ok(())
}

/// Linux 7.4 Landlock ABI v12: check whether namespace operations (`CLONE_NEW*`) are allowed.
pub fn landlock_may_namespace(ns_flags: u64) -> (res: Result<(), i32>)
    ensures
        ns_flags == 0u64 ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if ns_flags == 0 || !LANDLOCK_ACTIVE.load_relaxed() {
        return Ok(());
    }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() {
        return Ok(());
    }
    let domain = Landlock { layers };
    if let Err(e) = domain.check_namespace(ns_flags) {
        if let Some((dom_id, quiet)) = domain.first_denying_ns_layer(ns_flags) {
            if !quiet {
                crate::perm::audit_log(crate::perm::AUDIT_LANDLOCK_ACCESS, 0, e, dom_id, ns_flags);
            }
        }
        return Err(e);
    }
    Ok(())
}

/// Linux 7.4 Landlock ABI v12: check whether capability `cap` is permitted by all active layers.
pub fn landlock_may_capability(cap: u32) -> (res: Result<(), i32>)
    ensures
        cap >= 64u32 ==> res.is_ok(),
        res.is_err() ==> res.unwrap_err() == EPERM,
{
    if cap >= 64 || !LANDLOCK_ACTIVE.load_relaxed() {
        return Ok(());
    }
    let Some(p) = crate::process::current_process() else { return Ok(()) };
    let layers = copy_process_layers(&*p);
    if layers.is_empty() {
        return Ok(());
    }
    let domain = Landlock { layers };
    if let Err(e) = domain.check_capability(cap) {
        if let Some((dom_id, quiet)) = domain.first_denying_cap_layer(cap) {
            if !quiet {
                crate::perm::audit_log(
                    crate::perm::AUDIT_LANDLOCK_ACCESS,
                    0,
                    e,
                    dom_id,
                    1u64 << (cap as u64),
                );
            }
        }
        return Err(e);
    }
    Ok(())
}

} // verus!
