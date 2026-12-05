// SPDX-License-Identifier: Apache-2.0
//! Verus-verified SELinux security context parser, TE/policydb rule loader,
//! access-vector engine (Stage 1 permissive + Stage 2 enforcing TE), and class/perm tables.
extern crate alloc;

use alloc::string::String;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SELINUX_MAGIC: u64 = 0xf97c_ff8c;
pub const SELINUX_POLICYDB_MAGIC: u32 = 0xf97c_ff8c;
pub const SELINUX_POLICY_VERS: u32 = 33;
pub const SELINUX_CTX_MAX: usize = 256;

// Core SELinux object classes
pub const SECCLASS_SECURITY: u16 = 1;
pub const SECCLASS_PROCESS: u16 = 2;
pub const SECCLASS_SYSTEM: u16 = 3;
pub const SECCLASS_CAPABILITY: u16 = 4;
pub const SECCLASS_FILESYSTEM: u16 = 5;
pub const SECCLASS_FILE: u16 = 6;
pub const SECCLASS_DIR: u16 = 7;
pub const SECCLASS_FD: u16 = 8;
pub const SECCLASS_LNK_FILE: u16 = 9;
pub const SECCLASS_CHR_FILE: u16 = 10;
pub const SECCLASS_BLK_FILE: u16 = 11;
pub const SECCLASS_SOCK_FILE: u16 = 12;
pub const SECCLASS_FIFO_FILE: u16 = 13;
pub const SECCLASS_SOCKET: u16 = 14;
pub const SECCLASS_TCP_SOCKET: u16 = 15;
pub const SECCLASS_UDP_SOCKET: u16 = 16;
pub const SECCLASS_UNIX_STREAM_SOCKET: u16 = 17;
pub const SECCLASS_UNIX_DGRAM_SOCKET: u16 = 18;
pub const SECCLASS_BINDER: u16 = 19;
pub const SECCLASS_SERVICE_MANAGER: u16 = 20;
pub const SECCLASS_PROPERTY_SERVICE: u16 = 21;

// File / dir permission bits
pub const FILE_PERM_READ: u32 = 1 << 0;
pub const FILE_PERM_WRITE: u32 = 1 << 1;
pub const FILE_PERM_CREATE: u32 = 1 << 2;
pub const FILE_PERM_GETATTR: u32 = 1 << 3;
pub const FILE_PERM_SETATTR: u32 = 1 << 4;
pub const FILE_PERM_UNLINK: u32 = 1 << 5;
pub const FILE_PERM_OPEN: u32 = 1 << 6;
pub const FILE_PERM_EXECUTE: u32 = 1 << 7;
pub const FILE_PERM_IOCTL: u32 = 1 << 8;
pub const FILE_PERM_MAP: u32 = 1 << 9;
pub const FILE_PERM_APPEND: u32 = 1 << 10;

// Socket permission bits
pub const SOCK_PERM_CONNECTTO: u32 = 1 << 3;

// Binder permission bits
pub const BINDER_PERM_IMPERSONATE: u32 = 1 << 0;
pub const BINDER_PERM_CALL: u32 = 1 << 1;
pub const BINDER_PERM_SET_CONTEXT_MGR: u32 = 1 << 2;
pub const BINDER_PERM_TRANSFER: u32 = 1 << 3;

pub struct SecCtxParts {
    pub user: String,
    pub role: String,
    pub ty: String,
    pub mls: Option<String>,
    pub canonical: String,
}

#[derive(Clone)]
pub struct TeRule {
    pub src_type: String,
    pub dst_type: String,
    pub class_id: u16,
    pub perms: u32,
    pub is_deny: bool,
}

#[derive(Clone)]
pub struct TypeTransRule {
    pub src_type: String,
    pub dst_type: String,
    pub class_id: u16,
    pub new_type: String,
}

#[derive(Clone)]
pub struct SePolicy {
    pub version: u32,
    pub rules: Vec<TeRule>,
    pub trans: Vec<TypeTransRule>,
    pub raw_blob: Vec<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct AvDecision {
    pub allowed: u32,
    pub decided: u32,
    pub auditallow: u32,
    pub auditdeny: u32,
    pub seqno: u32,
    pub flags: u32,
}

pub fn empty_policy() -> SePolicy {
    SePolicy {
        version: SELINUX_POLICY_VERS,
        rules: Vec::new(),
        trans: Vec::new(),
        raw_blob: Vec::new(),
    }
}

fn is_ctx_char(b: u8) -> bool {
    b >= 0x21u8 && b <= 0x7eu8
}

/// Validate a SELinux security context (`user:role:type[:mls]`) and split its fields.
pub fn validate_sec_context(raw: &[u8]) -> Result<SecCtxParts, i32> {
    if raw.is_empty() {
        return Err(EINVAL);
    }
    let mut len = raw.len();
    if len > SELINUX_CTX_MAX {
        return Err(EINVAL);
    }
    if len > 0 && raw[len - 1] == 0 {
        len -= 1;
    }
    if len == 0 || len >= SELINUX_CTX_MAX {
        return Err(EINVAL);
    }
    let slice = &raw[..len];
    let mut colons: [usize; 3] = [0, 0, 0];
    let mut n_colons: usize = 0;
    let mut i: usize = 0;
    while i < len
        invariant
            0usize <= i <= len,
            len == slice@.len(),
            0usize <= n_colons <= 3usize,
        decreases len - i,
    {
        let b = slice[i];
        if !is_ctx_char(b) {
            return Err(EINVAL);
        }
        if b == b':' {
            if n_colons < 3usize {
                colons[n_colons] = i;
                n_colons += 1;
            }
        }
        i += 1;
    }
    if n_colons < 2usize {
        return Err(EINVAL);
    }
    let c0 = colons[0];
    let c1 = colons[1];
    let ty_end = if n_colons >= 3usize { colons[2] } else { len };
    if c0 == 0 || c0 >= len || c1 >= len || c1 <= c0 + 1 {
        return Err(EINVAL);
    }
    if ty_end <= c1 + 1 || ty_end > len {
        return Err(EINVAL);
    }
    if n_colons >= 3usize && len <= ty_end + 1 {
        return Err(EINVAL);
    }
    let user = vfs::vops::bytes_slice_to_utf8_string(&slice[0..c0])?;
    let role = vfs::vops::bytes_slice_to_utf8_string(&slice[c0 + 1..c1])?;
    let ty = vfs::vops::bytes_slice_to_utf8_string(&slice[c1 + 1..ty_end])?;
    let mls = if n_colons >= 3usize {
        Some(vfs::vops::bytes_slice_to_utf8_string(&slice[ty_end + 1..len])?)
    } else {
        None
    };
    let canonical = vfs::vops::bytes_slice_to_utf8_string(slice)?;
    Ok(SecCtxParts { user, role, ty, mls, canonical })
}

pub const SE_CLASSES: [(&str, u16); 21] = [
    ("security", SECCLASS_SECURITY),
    ("process", SECCLASS_PROCESS),
    ("system", SECCLASS_SYSTEM),
    ("capability", SECCLASS_CAPABILITY),
    ("filesystem", SECCLASS_FILESYSTEM),
    ("file", SECCLASS_FILE),
    ("dir", SECCLASS_DIR),
    ("fd", SECCLASS_FD),
    ("lnk_file", SECCLASS_LNK_FILE),
    ("chr_file", SECCLASS_CHR_FILE),
    ("blk_file", SECCLASS_BLK_FILE),
    ("sock_file", SECCLASS_SOCK_FILE),
    ("fifo_file", SECCLASS_FIFO_FILE),
    ("socket", SECCLASS_SOCKET),
    ("tcp_socket", SECCLASS_TCP_SOCKET),
    ("udp_socket", SECCLASS_UDP_SOCKET),
    ("unix_stream_socket", SECCLASS_UNIX_STREAM_SOCKET),
    ("unix_dgram_socket", SECCLASS_UNIX_DGRAM_SOCKET),
    ("binder", SECCLASS_BINDER),
    ("service_manager", SECCLASS_SERVICE_MANAGER),
    ("property_service", SECCLASS_PROPERTY_SERVICE),
];

pub fn class_name_to_id(name: &str) -> Option<u16> {
    let mut i: usize = 0;
    while i < SE_CLASSES.len()
        invariant 0usize <= i <= SE_CLASSES@.len(),
        decreases SE_CLASSES@.len() - i,
    {
        if vfs::vops::str_eq(name, SE_CLASSES[i].0) {
            return Some(SE_CLASSES[i].1);
        }
        i += 1;
    }
    None
}

pub fn class_perms_list(class_id: u16) -> &'static [(&'static str, u32)] {
    match class_id {
        SECCLASS_PROCESS => &[
            ("fork", 1 << 0), ("transition", 1 << 1), ("sigchld", 1 << 2),
            ("sigkill", 1 << 3), ("sigstop", 1 << 4), ("signal", 1 << 5),
            ("ptrace", 1 << 6), ("getsched", 1 << 7), ("setsched", 1 << 8),
            ("setcurrent", 1 << 9), ("setexec", 1 << 10), ("setfscreate", 1 << 11),
            ("setsockcreate", 1 << 12), ("noatsecure", 1 << 13),
        ],
        SECCLASS_UNIX_STREAM_SOCKET | SECCLASS_UNIX_DGRAM_SOCKET | SECCLASS_SOCKET
        | SECCLASS_TCP_SOCKET | SECCLASS_UDP_SOCKET => &[
            ("read", 1 << 0), ("write", 1 << 1), ("create", 1 << 2),
            ("connectto", 1 << 3), ("sendto", 1 << 4), ("recvfrom", 1 << 5),
            ("getopt", 1 << 6), ("setopt", 1 << 7),
        ],
        SECCLASS_BINDER => &[
            ("impersonate", BINDER_PERM_IMPERSONATE),
            ("call", BINDER_PERM_CALL),
            ("set_context_mgr", BINDER_PERM_SET_CONTEXT_MGR),
            ("transfer", BINDER_PERM_TRANSFER),
        ],
        SECCLASS_SECURITY => &[
            ("compute_av", 1 << 0), ("compute_create", 1 << 1), ("compute_member", 1 << 2),
            ("check_context", 1 << 3), ("load_policy", 1 << 4), ("compute_relabel", 1 << 5),
            ("setenforce", 1 << 6), ("setbool", 1 << 7),
        ],
        SECCLASS_SERVICE_MANAGER => &[("add", 1 << 0), ("find", 1 << 1), ("list", 1 << 2)],
        SECCLASS_PROPERTY_SERVICE => &[("set", 1 << 0)],
        _ => &[
            ("read", FILE_PERM_READ), ("write", FILE_PERM_WRITE), ("create", FILE_PERM_CREATE),
            ("getattr", FILE_PERM_GETATTR), ("setattr", FILE_PERM_SETATTR), ("unlink", FILE_PERM_UNLINK),
            ("open", FILE_PERM_OPEN), ("execute", FILE_PERM_EXECUTE), ("ioctl", FILE_PERM_IOCTL),
            ("map", FILE_PERM_MAP), ("append", FILE_PERM_APPEND),
        ],
    }
}

pub fn perm_name_to_bit(class_id: u16, perm_name: &str) -> Option<u32> {
    if vfs::vops::str_eq(perm_name, "*") {
        return Some(u32::MAX);
    }
    let list = class_perms_list(class_id);
    let mut i: usize = 0;
    while i < list.len()
        invariant 0usize <= i <= list@.len(),
        decreases list@.len() - i,
    {
        if vfs::vops::str_eq(perm_name, list[i].0) {
            return Some(list[i].1);
        }
        i += 1;
    }
    None
}

fn read_u32_le(b: &[u8], off: usize) -> (v: u32)
    requires off + 4usize <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

fn split_ws_tokens(line: &[u8]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let len = line.len();
    let mut i: usize = 0;
    let mut tok_start: Option<usize> = None;
    while i < len
        invariant
            0usize <= i <= len,
            len == line@.len(),
            tok_start.is_some() ==> tok_start.unwrap() < i,
        decreases len - i,
    {
        let c = line[i];
        if c == b'#' {
            if let Some(s) = tok_start {
                if let Ok(st) = vfs::vops::bytes_slice_to_utf8_string(&line[s..i]) {
                    out.push(st);
                }
                tok_start = None;
            }
            break;
        }
        let is_sep = c == b' ' || c == b'\t' || c == b'\r' || c == b';' || c == b'{' || c == b'}';
        if is_sep {
            if let Some(s) = tok_start {
                if let Ok(st) = vfs::vops::bytes_slice_to_utf8_string(&line[s..i]) {
                    out.push(st);
                }
                tok_start = None;
            }
        } else if tok_start.is_none() {
            tok_start = Some(i);
        }
        i += 1;
    }
    if let Some(s) = tok_start {
        if let Ok(st) = vfs::vops::bytes_slice_to_utf8_string(&line[s..len]) {
            out.push(st);
        }
    }
    out
}

fn split_colon_pair(s: &str) -> Option<(String, String)> {
    let b = s.as_bytes();
    let mut i: usize = 0;
    while i < b.len()
        invariant 0usize <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == b':' {
            if i == 0 || i + 1 >= b.len() {
                return None;
            }
            let a = vfs::vops::bytes_slice_to_utf8_string(&b[..i]).ok()?;
            let c = vfs::vops::bytes_slice_to_utf8_string(&b[i + 1..]).ok()?;
            return Some((a, c));
        }
        i += 1;
    }
    None
}

/// Load a SELinux binary `policydb` blob OR compact text TE ruleset (`allow`/`deny`/`type_transition`).
pub fn parse_policy_load(data: &[u8]) -> Result<SePolicy, i32> {
    if data.is_empty() {
        return Err(EINVAL);
    }
    if data.len() >= 16usize && read_u32_le(data, 0) == SELINUX_POLICYDB_MAGIC {
        let ver = if data.len() >= 20usize && read_u32_le(data, 4) == 8 && vfs::vops::bytes_eq(&data[8..16], b"SE Linux") {
            let v = read_u32_le(data, 16);
            if v >= 15 && v <= 64 { v } else { SELINUX_POLICY_VERS }
        } else {
            let v = read_u32_le(data, 12);
            if v >= 15 && v <= 64 { v } else { SELINUX_POLICY_VERS }
        };
        return Ok(SePolicy {
            version: ver,
            rules: Vec::new(),
            trans: Vec::new(),
            raw_blob: vfs::vops::vec_from_slice(data),
        });
    }

    let mut rules: Vec<TeRule> = Vec::new();
    let mut trans: Vec<TypeTransRule> = Vec::new();
    let mut line_start: usize = 0;
    let mut parsed_any = false;
    let dlen = data.len();
    let mut i: usize = 0;
    while i <= dlen
        invariant
            0usize <= i <= dlen,
            0usize <= line_start <= i,
            dlen == data@.len(),
        decreases (dlen + 1usize) - i,
    {
        let at_end = i == dlen;
        if at_end || data[i] == b'\n' {
            let toks = split_ws_tokens(&data[line_start..i]);
            if !toks.is_empty() {
                let op = toks[0].as_str();
                if vfs::vops::str_eq(op, "allow")
                    || vfs::vops::str_eq(op, "deny")
                    || vfs::vops::str_eq(op, "neverallow")
                {
                    if toks.len() < 4 {
                        return Err(EINVAL);
                    }
                    let is_deny = !vfs::vops::str_eq(op, "allow");
                    let Some((dst_ty, cls_name)) = split_colon_pair(toks[2].as_str()) else {
                        return Err(EINVAL);
                    };
                    let Some(class_id) = class_name_to_id(cls_name.as_str()) else {
                        return Err(EINVAL);
                    };
                    let mut pmask: u32 = 0;
                    let mut ti: usize = 3;
                    while ti < toks.len()
                        invariant 3usize <= ti <= toks@.len(),
                        decreases toks@.len() - ti,
                    {
                        let pb = match perm_name_to_bit(class_id, toks[ti].as_str()) {
                            Some(b) => b,
                            None => return Err(EINVAL),
                        };
                        pmask |= pb;
                        ti += 1;
                    }
                    rules.push(TeRule {
                        src_type: toks[1].clone(),
                        dst_type: dst_ty,
                        class_id,
                        perms: pmask,
                        is_deny,
                    });
                    parsed_any = true;
                } else if vfs::vops::str_eq(op, "type_transition") {
                    if toks.len() != 4 {
                        return Err(EINVAL);
                    }
                    let Some((dst_ty, cls_name)) = split_colon_pair(toks[2].as_str()) else {
                        return Err(EINVAL);
                    };
                    let Some(class_id) = class_name_to_id(cls_name.as_str()) else {
                        return Err(EINVAL);
                    };
                    trans.push(TypeTransRule {
                        src_type: toks[1].clone(),
                        dst_type: dst_ty,
                        class_id,
                        new_type: toks[3].clone(),
                    });
                    parsed_any = true;
                } else {
                    return Err(EINVAL);
                }
            }
            if at_end {
                break;
            }
            line_start = i + 1;
        }
        i += 1;
    }
    if !parsed_any {
        return Err(EINVAL);
    }
    Ok(SePolicy {
        version: SELINUX_POLICY_VERS,
        rules,
        trans,
        raw_blob: vfs::vops::vec_from_slice(data),
    })
}

fn ty_matches(pat: &str, actual: &str) -> bool {
    vfs::vops::str_eq(pat, "*") || vfs::vops::str_eq(pat, actual)
}

/// Evaluate SELinux Access Vector (`compute_av` / AVC).
pub fn compute_access(
    policy: &SePolicy,
    enforcing: bool,
    deny_unknown: bool,
    src_ty: &str,
    dst_ty: &str,
    class_id: u16,
    requested: u32,
    seqno: u32,
) -> (res: AvDecision)
    ensures
        !enforcing ==> res.allowed == u32::MAX,
{
    if !enforcing {
        return AvDecision {
            allowed: u32::MAX,
            decided: u32::MAX,
            auditallow: 0,
            auditdeny: u32::MAX,
            seqno,
            flags: 0,
        };
    }
    if policy.rules.is_empty() && !deny_unknown {
        return AvDecision {
            allowed: requested,
            decided: u32::MAX,
            auditallow: 0,
            auditdeny: !requested,
            seqno,
            flags: 0,
        };
    }
    let mut allow_mask: u32 = 0;
    let mut deny_mask: u32 = 0;
    let mut i: usize = 0;
    while i < policy.rules.len()
        invariant 0usize <= i <= policy.rules@.len(),
        decreases policy.rules@.len() - i,
    {
        let r = &policy.rules[i];
        if r.class_id == class_id
            && ty_matches(r.src_type.as_str(), src_ty)
            && ty_matches(r.dst_type.as_str(), dst_ty)
        {
            if r.is_deny {
                deny_mask |= r.perms;
            } else {
                allow_mask |= r.perms;
            }
        }
        i += 1;
    }
    let eff = allow_mask & !deny_mask;
    AvDecision {
        allowed: eff,
        decided: u32::MAX,
        auditallow: 0,
        auditdeny: !eff,
        seqno,
        flags: 0,
    }
}

/// Compute newly created object/process security context (`type_transition` or default inheritance).
pub fn compute_create_context(
    policy: &SePolicy,
    src_ctx: &str,
    dst_ctx: &str,
    class_id: u16,
) -> Result<String, i32> {
    let src = validate_sec_context(src_ctx.as_bytes())?;
    let dst = validate_sec_context(dst_ctx.as_bytes())?;
    let mut new_ty = dst.ty.clone();
    let mut i: usize = 0;
    while i < policy.trans.len()
        invariant 0usize <= i <= policy.trans@.len(),
        decreases policy.trans@.len() - i,
    {
        let tr = &policy.trans[i];
        if tr.class_id == class_id
            && ty_matches(tr.src_type.as_str(), src.ty.as_str())
            && ty_matches(tr.dst_type.as_str(), dst.ty.as_str())
        {
            new_ty = tr.new_type.clone();
            break;
        }
        i += 1;
    }
    let role = if class_id == SECCLASS_PROCESS {
        src.role.as_str()
    } else {
        "object_r"
    };
    let mut out = String::new();
    out.push_str(src.user.as_str());
    out.push(':');
    out.push_str(role);
    out.push(':');
    out.push_str(new_ty.as_str());
    if let Some(ref m) = src.mls {
        out.push(':');
        out.push_str(m.as_str());
    }
    Ok(out)
}

} // verus!
