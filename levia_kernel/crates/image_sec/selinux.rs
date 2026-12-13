// SPDX-License-Identifier: Apache-2.0
//! Verus-verified SELinux security context parser, TE/policydb rule loader,
//! access-vector engine (Stage 1 permissive + Stage 2 enforcing TE), and class/perm tables.
extern crate alloc;

use alloc::collections::BTreeMap;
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

pub const AVTAB_ALLOWED: u16 = 0x0001;
pub const AVTAB_AUDITALLOW: u16 = 0x0002;
pub const AVTAB_AUDITDENY: u16 = 0x0004;
pub const AVTAB_TRANSITION: u16 = 0x0010;
pub const AVTAB_MEMBER: u16 = 0x0020;
pub const AVTAB_CHANGE: u16 = 0x0040;
pub const SELINUX_AVD_FLAGS_PERMISSIVE: u32 = 1;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GenfsRule {
    pub fstype: String,
    pub path: String,
    pub sclass: u32,
    pub context: String,
}

#[derive(Clone)]
pub struct BinClass {
    pub name: String,
    pub id: u16,
    pub perms: Vec<(String, u32)>,
}

#[derive(Clone, Copy)]
pub struct BinAvEntry {
    pub src: u16,
    pub dst: u16,
    pub cls: u16,
    pub spec: u16,
    pub data: u32,
}

#[derive(Clone)]
pub struct SePolicy {
    pub version: u32,
    pub is_binary: bool,
    pub bin_deny_unknown: bool,
    pub bin_reject_unknown: bool,
    pub rules: Vec<TeRule>,
    pub trans: Vec<TypeTransRule>,
    pub genfs: Vec<GenfsRule>,
    pub raw_blob: Vec<u8>,
    pub bin_classes: Vec<BinClass>,
    pub bin_type_names: Vec<String>,
    pub bin_type_sorted: Vec<(String, u16)>,
    pub bin_permissive: Vec<bool>,
    pub bin_type_attrs: Vec<Vec<u16>>,
    pub bin_type_attr_bits: Vec<Vec<u64>>,
    pub bin_av_by_src: Vec<Vec<BinAvEntry>>,
    pub bin_trans_by_src: Vec<Vec<BinAvEntry>>,
    pub kclass_ids: [u16; 22],
    pub kfile_perm_masks: [u32; 11],
    pub kbinder_perm_masks: [u32; 4],
    pub ksock_connectto_masks: [u32; 2],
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
        is_binary: false,
        bin_deny_unknown: true,
        bin_reject_unknown: false,
        rules: Vec::new(),
        trans: Vec::new(),
        genfs: Vec::new(),
        raw_blob: Vec::new(),
        bin_classes: Vec::new(),
        bin_type_names: Vec::new(),
        bin_type_sorted: Vec::new(),
        bin_permissive: Vec::new(),
        bin_type_attrs: Vec::new(),
        bin_type_attr_bits: Vec::new(),
        bin_av_by_src: Vec::new(),
        bin_trans_by_src: Vec::new(),
        kclass_ids: [0u16; 22],
        kfile_perm_masks: [0u32; 11],
        kbinder_perm_masks: [0u32; 4],
        ksock_connectto_masks: [0u32; 2],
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

fn pd_u16(b: &[u8], pos: &mut usize) -> (res: Option<u16>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    if b.len() - *pos < 2 {
        return None;
    }
    let o = *pos;
    let v = (b[o] as u16) | ((b[o + 1] as u16) << 8);
    *pos = o + 2;
    Some(v)
}

fn pd_u32(b: &[u8], pos: &mut usize) -> (res: Option<u32>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    if b.len() - *pos < 4 {
        return None;
    }
    let v = read_u32_le(b, *pos);
    *pos += 4;
    Some(v)
}

fn pd_skip(b: &[u8], pos: &mut usize, n: usize) -> (res: bool)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    if b.len() - *pos < n {
        return false;
    }
    *pos += n;
    true
}

fn pd_str(b: &[u8], pos: &mut usize, n: usize) -> (res: Option<String>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    if b.len() - *pos < n {
        return None;
    }
    let o = *pos;
    *pos = o + n;
    vfs::vops::bytes_slice_to_utf8_string(&b[o..o + n]).ok()
}

fn pd_skip_ebitmap(b: &[u8], pos: &mut usize) -> (res: bool)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    if pd_u32(b, pos).is_none() || pd_u32(b, pos).is_none() {
        return false;
    }
    let Some(cnt_u32) = pd_u32(b, pos) else { return false; };
    let cnt = cnt_u32 as usize;
    if cnt > 1_000_000usize {
        return false;
    }
    pd_skip(b, pos, cnt * 12)
}

fn pd_read_ebitmap_bits(b: &[u8], pos: &mut usize, max_bit: u32) -> (res: Option<Vec<u16>>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    let mapsize = pd_u32(b, pos)?;
    let _highbit = pd_u32(b, pos)?;
    let cnt_u32 = pd_u32(b, pos)?;
    let cnt = cnt_u32 as usize;
    if cnt > 1_000_000usize || (mapsize != 64 && mapsize != 8 && cnt > 0) {
        if cnt > 1_000_000usize {
            return None;
        }
    }
    let mut bits: Vec<u16> = Vec::new();
    let mut i: usize = 0;
    while i < cnt
        invariant
            0usize <= i <= cnt,
            *pos <= b@.len(),
        decreases cnt - i,
    {
        let startbit = pd_u32(b, pos)?;
        let lo = pd_u32(b, pos)? as u64;
        let hi = pd_u32(b, pos)? as u64;
        let map = lo | (hi << 32);
        let mut k: u32 = 0;
        while k < 64u32
            invariant
                0u32 <= k <= 64u32,
                *pos <= b@.len(),
            decreases 64u32 - k,
        {
            if ((map >> (k as u64)) & 1u64) != 0u64 {
                if let Some(bit_u32) = startbit.checked_add(k) {
                    if bit_u32 <= max_bit && bit_u32 <= u16::MAX as u32 {
                        if bits.try_reserve(1).is_err() {
                            return None;
                        }
                        bits.push(bit_u32 as u16);
                    }
                }
            }
            k += 1;
        }
        i += 1;
    }
    Some(bits)
}

fn pd_read_mls_level(b: &[u8], pos: &mut usize) -> (res: Option<u32>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    let sens = pd_u32(b, pos)?;
    if !pd_skip_ebitmap(b, pos) {
        return None;
    }
    Some(sens)
}

fn pd_read_mls_range(b: &[u8], pos: &mut usize) -> (res: Option<u32>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    let items = pd_u32(b, pos)?;
    if items == 0 || items > 2 {
        return None;
    }
    let lo = pd_read_mls_level(b, pos)?;
    if items > 1 {
        let _hi = pd_read_mls_level(b, pos)?;
    }
    Some(lo)
}

fn pd_read_context(b: &[u8], pos: &mut usize, mls: bool) -> (res: Option<(u32, u32, u32, u32)>)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    let u = pd_u32(b, pos)?;
    let r = pd_u32(b, pos)?;
    let t = pd_u32(b, pos)?;
    let s = if mls { pd_read_mls_range(b, pos)? } else { 0u32 };
    Some((u, r, t, s))
}

fn pd_skip_expr(b: &[u8], pos: &mut usize, ver: u32) -> (res: bool)
    requires *old(pos) <= b@.len(),
    ensures *final(pos) <= b@.len(),
{
    let Some(nel_u32) = pd_u32(b, pos) else { return false; };
    let nel = nel_u32 as usize;
    let mut i: usize = 0;
    while i < nel
        invariant
            0usize <= i <= nel,
            *pos <= b@.len(),
        decreases nel - i,
    {
        let Some(et) = pd_u32(b, pos) else { return false; };
        if pd_u32(b, pos).is_none() || pd_u32(b, pos).is_none() {
            return false;
        }
        if et == 5 {
            if !pd_skip_ebitmap(b, pos) {
                return false;
            }
            if ver >= 25 {
                if !pd_skip_ebitmap(b, pos) || !pd_skip_ebitmap(b, pos) || pd_u32(b, pos).is_none() {
                    return false;
                }
            }
        }
        i += 1;
    }
    true
}

fn pd_read_avtab_into(
    b: &[u8],
    pos: &mut usize,
    nel: usize,
    keep: bool,
    max_type_id: usize,
    max_cls_id: u16,
    av_by_src: &mut Vec<Vec<BinAvEntry>>,
    trans_by_src: &mut Vec<Vec<BinAvEntry>>,
) -> (res: bool)
    requires
        *old(pos) <= b@.len(),
        old(av_by_src)@.len() == max_type_id + 1usize,
        old(trans_by_src)@.len() == max_type_id + 1usize,
    ensures
        *final(pos) <= b@.len(),
        final(av_by_src)@.len() == max_type_id + 1usize,
        final(trans_by_src)@.len() == max_type_id + 1usize,
{
    if nel > 2_000_000usize {
        return false;
    }
    let mut i: usize = 0;
    while i < nel
        invariant
            0usize <= i <= nel,
            *pos <= b@.len(),
            av_by_src@.len() == max_type_id + 1usize,
            trans_by_src@.len() == max_type_id + 1usize,
        decreases nel - i,
    {
        let Some(src) = pd_u16(b, pos) else { return false; };
        let Some(dst) = pd_u16(b, pos) else { return false; };
        let Some(cls) = pd_u16(b, pos) else { return false; };
        let Some(spec) = pd_u16(b, pos) else { return false; };
        if (spec & 0x0700u16) != 0 {
            if !pd_skip(b, pos, 34) {
                return false;
            }
        } else {
            let Some(data) = pd_u32(b, pos) else { return false; };
            if keep {
                if src == 0 || (src as usize) > max_type_id || dst == 0 || (dst as usize) > max_type_id || cls == 0 || cls > max_cls_id {
                    return false;
                }
                let ent = BinAvEntry { src, dst, cls, spec, data };
                if (spec & 0x0007u16) != 0 {
                    let slot = &mut av_by_src[src as usize];
                    if slot.try_reserve(1).is_err() {
                        return false;
                    }
                    slot.push(ent);
                }
                if (spec & 0x0070u16) != 0 {
                    let tslot = &mut trans_by_src[src as usize];
                    if tslot.try_reserve(1).is_err() {
                        return false;
                    }
                    tslot.push(ent);
                }
            }
        }
        i += 1;
    }
    true
}

fn cmp_str_bytes(a: &str, b: &str) -> i32 {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    let min_len = if ab.len() < bb.len() { ab.len() } else { bb.len() };
    let mut i: usize = 0;
    while i < min_len
        invariant 0usize <= i <= min_len, min_len <= ab@.len(), min_len <= bb@.len(),
        decreases min_len - i,
    {
        if ab[i] < bb[i] {
            return -1;
        }
        if ab[i] > bb[i] {
            return 1;
        }
        i += 1;
    }
    if ab.len() < bb.len() { -1 } else if ab.len() > bb.len() { 1 } else { 0 }
}

fn sift_down_types(v: &mut Vec<(String, u16)>, start: usize, end: usize)
    requires start <= end <= old(v)@.len(),
    ensures final(v)@.len() == old(v)@.len(),
{
    let mut root = start;
    while root < end
        invariant
            root <= end <= v@.len(),
            v@.len() == old(v)@.len(),
        decreases end - root,
    {
        let left = match root.checked_mul(2) {
            Some(x) => match x.checked_add(1) {
                Some(y) => y,
                None => break,
            },
            None => break,
        };
        if left >= end {
            break;
        }
        let mut best = root;
        if cmp_str_bytes(v[best].0.as_str(), v[left].0.as_str()) < 0 {
            best = left;
        }
        let right = left + 1;
        if right < end && cmp_str_bytes(v[best].0.as_str(), v[right].0.as_str()) < 0 {
            best = right;
        }
        if best == root {
            break;
        }
        v.swap(root, best);
        root = best;
    }
}

fn sort_type_pairs(v: &mut Vec<(String, u16)>)
    ensures final(v)@.len() == old(v)@.len(),
{
    let n = v.len();
    if n <= 1 {
        return;
    }
    let mut start = n / 2;
    while start > 0
        invariant 0usize <= start <= n, v@.len() == n,
        decreases start,
    {
        start -= 1;
        sift_down_types(v, start, n);
    }
    let mut end = n;
    while end > 1
        invariant 1usize <= end <= n, v@.len() == n,
        decreases end,
    {
        end -= 1;
        v.swap(0, end);
        sift_down_types(v, 0, end);
    }
}

fn lookup_bin_type_id(sorted: &Vec<(String, u16)>, name: &str) -> Option<u16> {
    let mut lo: usize = 0;
    let mut hi: usize = sorted.len();
    while lo < hi
        invariant 0usize <= lo <= hi <= sorted@.len(),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        let c = cmp_str_bytes(sorted[mid].0.as_str(), name);
        if c == 0 {
            return Some(sorted[mid].1);
        } else if c < 0 {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    None
}

fn set_attr_bit(bits: &mut Vec<u64>, attr_id: u16) -> bool {
    if attr_id == 0 {
        return true;
    }
    let idx = (attr_id as usize) - 1;
    let word = idx / 64usize;
    let bit = (idx % 64usize) as u64;
    if word >= bits.len() {
        let old_len = bits.len();
        let need = (word + 1usize) - old_len;
        if bits.try_reserve(need).is_err() {
            return false;
        }
        let mut z: usize = 0;
        while z < need
            invariant
                0usize <= z <= need,
                bits@.len() == old_len + z,
                old_len + need == word + 1usize,
            decreases need - z,
        {
            bits.push(0u64);
            z += 1;
        }
    }
    bits[word] |= 1u64 << bit;
    true
}

fn push_unique_u16(v: &mut Vec<u16>, val: u16) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0usize <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == val {
            return true;
        }
        i += 1;
    }
    if v.try_reserve(1).is_err() {
        return false;
    }
    v.push(val);
    true
}

fn dst_matches_rule(attr_bits: &Vec<Vec<u64>>, concrete_dst: u16, rule_dst: u16) -> bool {
    if concrete_dst == rule_dst {
        return true;
    }
    if rule_dst == 0 {
        return false;
    }
    let d = concrete_dst as usize;
    if d >= attr_bits.len() {
        return false;
    }
    let idx = (rule_dst as usize) - 1;
    let word = idx / 64usize;
    let bit = (idx % 64usize) as u64;
    if word >= attr_bits[d].len() {
        return false;
    }
    (attr_bits[d][word] & (1u64 << bit)) != 0
}

fn find_bin_perm_bit(cls: &BinClass, pname: &str) -> u32 {
    let mut i: usize = 0;
    while i < cls.perms.len()
        invariant 0usize <= i <= cls.perms@.len(),
        decreases cls.perms@.len() - i,
    {
        if vfs::vops::str_eq(cls.perms[i].0.as_str(), pname) {
            return cls.perms[i].1;
        }
        i += 1;
    }
    0
}

fn find_bin_class_by_name<'a>(classes: &'a Vec<BinClass>, cname: &str) -> Option<&'a BinClass> {
    let mut i: usize = 0;
    while i < classes.len()
        invariant 0usize <= i <= classes@.len(),
        decreases classes@.len() - i,
    {
        if vfs::vops::str_eq(classes[i].name.as_str(), cname) {
            return Some(&classes[i]);
        }
        i += 1;
    }
    None
}

/// The binary-policy class id and permission bit for a class and permission
/// named as in the policy source; (0, 0) when the loaded policy does not define
/// them (or no binary policy is loaded).
pub fn lookup_bin_class_perm(policy: &SePolicy, cname: &str, pname: &str) -> (r: (u16, u32))
    ensures
        !policy.is_binary ==> (r.0 == 0u16 && r.1 == 0u32),
{
    if !policy.is_binary {
        return (0, 0);
    }
    match find_bin_class_by_name(&policy.bin_classes, cname) {
        Some(c) => (c.id, find_bin_perm_bit(c, pname)),
        None => (0, 0),
    }
}

fn compute_bin_kernel_tables(classes: &Vec<BinClass>) -> ([u16; 22], [u32; 11], [u32; 4], [u32; 2]) {
    let mut kcls = [0u16; 22];
    let mut kfile = [0u32; 11];
    let mut kbinder = [0u32; 4];
    let mut ksock = [0u32; 2];

    let mut ci: usize = 0;
    while ci < SE_CLASSES.len()
        invariant 0usize <= ci <= SE_CLASSES@.len(),
        decreases SE_CLASSES@.len() - ci,
    {
        let (cname, kid) = SE_CLASSES[ci];
        if (kid as usize) < 22 {
            if let Some(bc) = find_bin_class_by_name(classes, cname) {
                kcls[kid as usize] = bc.id;
            }
        }
        ci += 1;
    }

    if let Some(fcls) = find_bin_class_by_name(classes, "file") {
        let names: [&str; 11] = [
            "read", "write", "create", "getattr", "setattr",
            "unlink", "open", "execute", "ioctl", "map", "append",
        ];
        let mut fi: usize = 0;
        while fi < 11
            invariant 0usize <= fi <= 11usize,
            decreases 11usize - fi,
        {
            kfile[fi] = find_bin_perm_bit(fcls, names[fi]);
            fi += 1;
        }
    }

    if let Some(bcls) = find_bin_class_by_name(classes, "binder") {
        let bnames: [&str; 4] = ["impersonate", "call", "set_context_mgr", "transfer"];
        let mut bi: usize = 0;
        while bi < 4
            invariant 0usize <= bi <= 4usize,
            decreases 4usize - bi,
        {
            kbinder[bi] = find_bin_perm_bit(bcls, bnames[bi]);
            bi += 1;
        }
    }

    if let Some(scls) = find_bin_class_by_name(classes, "unix_stream_socket") {
        ksock[0] = find_bin_perm_bit(scls, "connectto");
    }
    if let Some(dcls) = find_bin_class_by_name(classes, "unix_dgram_socket") {
        ksock[1] = find_bin_perm_bit(dcls, "connectto");
    }

    (kcls, kfile, kbinder, ksock)
}

fn format_ctx_ids(
    users: &BTreeMap<u32, String>,
    roles: &BTreeMap<u32, String>,
    types: &BTreeMap<u32, String>,
    levels: &BTreeMap<u32, String>,
    u: u32,
    r: u32,
    t: u32,
    s: u32,
) -> String {
    let mut out = String::new();
    match users.get(&u) {
        Some(us) => out.push_str(us.as_str()),
        None => out.push('u'),
    }
    out.push(':');
    match roles.get(&r) {
        Some(rs) => out.push_str(rs.as_str()),
        None => out.push_str("object_r"),
    }
    out.push(':');
    match types.get(&t) {
        Some(ts) => out.push_str(ts.as_str()),
        None => out.push_str("unlabeled"),
    }
    out.push(':');
    match levels.get(&s) {
        Some(ls) => out.push_str(ls.as_str()),
        None => out.push_str("s0"),
    }
    out
}

pub fn parse_policydb_binary(b: &[u8]) -> Result<SePolicy, i32> {
    let mut pos: usize = 0;
    let Some(magic) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if magic != SELINUX_POLICYDB_MAGIC {
        return Err(EINVAL);
    }
    let Some(slen) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if slen == 0 || slen > 64 {
        return Err(EINVAL);
    }
    let Some(hdr_str) = pd_str(b, &mut pos, slen as usize) else { return Err(EINVAL); };
    if !vfs::vops::str_eq(hdr_str.as_str(), "SE Linux") {
        return Err(EINVAL);
    }
    let Some(ver) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(cfg) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(nsym) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(nocon) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if nsym != 8 || ver < 15 || ver > 33 || nocon > 16 {
        return Err(EINVAL);
    }
    let mls = (cfg & 1u32) != 0;
    let bin_reject_unknown = (cfg & 2u32) != 0;
    let bin_deny_unknown = (cfg & 4u32) == 0;
    if ver >= 22 && !pd_skip_ebitmap(b, &mut pos) {
        return Err(EINVAL);
    }
    let perm_bits = if ver >= 23 {
        let Some(pb) = pd_read_ebitmap_bits(b, &mut pos, u16::MAX as u32) else {
            return Err(EINVAL);
        };
        pb
    } else {
        Vec::new()
    };

    // Symtab 0: commons (store name -> perm list)
    let mut commons: Vec<(String, Vec<(String, u32)>)> = Vec::new();
    let Some(_c_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(c_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (c_nel as usize) > 16384usize {
        return Err(EINVAL);
    }
    let mut ci: usize = 0;
    while ci < (c_nel as usize)
        invariant 0usize <= ci <= (c_nel as usize), pos <= b@.len(),
        decreases (c_nel as usize) - ci,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
        let Some(p_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if kl > 256 || (p_nel as usize) > 64usize {
            return Err(EINVAL);
        }
        let Some(cname) = pd_str(b, &mut pos, kl as usize) else { return Err(EINVAL); };
        let mut cperms: Vec<(String, u32)> = Vec::new();
        let mut pi: usize = 0;
        while pi < (p_nel as usize)
            invariant 0usize <= pi <= (p_nel as usize), pos <= b@.len(),
            decreases (p_nel as usize) - pi,
        {
            let Some(pkl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            let Some(pval) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            if pkl > 256 {
                return Err(EINVAL);
            }
            let Some(pname) = pd_str(b, &mut pos, pkl as usize) else { return Err(EINVAL); };
            if pval >= 1 && pval <= 32 {
                if cperms.try_reserve(1).is_err() {
                    return Err(ENOMEM);
                }
                cperms.push((pname, 1u32 << (pval - 1)));
            }
            pi += 1;
        }
        if commons.try_reserve(1).is_err() {
            return Err(ENOMEM);
        }
        commons.push((cname, cperms));
        ci += 1;
    }

    // Symtab 1: classes
    let mut bin_classes: Vec<BinClass> = Vec::new();
    let mut max_cls_id: u16 = 0;
    let Some(_cl_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(cl_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (cl_nel as usize) > 16384usize {
        return Err(EINVAL);
    }
    let mut cli: usize = 0;
    while cli < (cl_nel as usize)
        invariant 0usize <= cli <= (cl_nel as usize), pos <= b@.len(),
        decreases (cl_nel as usize) - cli,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(cl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(cval) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
        let Some(p_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(cn_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if kl > 256 || cl > 256 || cval == 0 || cval > u16::MAX as u32 || (p_nel as usize) > 64usize || (cn_nel as usize) > 65536usize {
            return Err(EINVAL);
        }
        let Some(cls_name) = pd_str(b, &mut pos, kl as usize) else { return Err(EINVAL); };
        let comm_name = if cl > 0 {
            let Some(cn) = pd_str(b, &mut pos, cl as usize) else { return Err(EINVAL); };
            Some(cn)
        } else {
            None
        };
        let mut perms: Vec<(String, u32)> = Vec::new();
        if let Some(ref cn) = comm_name {
            let mut kci: usize = 0;
            while kci < commons.len()
                invariant 0usize <= kci <= commons@.len(),
                decreases commons@.len() - kci,
            {
                if vfs::vops::str_eq(commons[kci].0.as_str(), cn.as_str()) {
                    let cplist = &commons[kci].1;
                    let mut cpi: usize = 0;
                    while cpi < cplist.len()
                        invariant 0usize <= cpi <= cplist@.len(),
                        decreases cplist@.len() - cpi,
                    {
                        if perms.try_reserve(1).is_err() {
                            return Err(ENOMEM);
                        }
                        perms.push((cplist[cpi].0.clone(), cplist[cpi].1));
                        cpi += 1;
                    }
                    break;
                }
                kci += 1;
            }
        }
        let mut pi: usize = 0;
        while pi < (p_nel as usize)
            invariant 0usize <= pi <= (p_nel as usize), pos <= b@.len(),
            decreases (p_nel as usize) - pi,
        {
            let Some(pkl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            let Some(pval) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            if pkl > 256 {
                return Err(EINVAL);
            }
            let Some(pname) = pd_str(b, &mut pos, pkl as usize) else { return Err(EINVAL); };
            if pval >= 1 && pval <= 32 {
                if perms.try_reserve(1).is_err() {
                    return Err(ENOMEM);
                }
                perms.push((pname, 1u32 << (pval - 1)));
            }
            pi += 1;
        }
        let mut cni: usize = 0;
        while cni < (cn_nel as usize)
            invariant 0usize <= cni <= (cn_nel as usize), pos <= b@.len(),
            decreases (cn_nel as usize) - cni,
        {
            if pd_u32(b, &mut pos).is_none() || !pd_skip_expr(b, &mut pos, ver) { return Err(EINVAL); }
            cni += 1;
        }
        if ver >= 19 {
            let Some(vn_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            if (vn_nel as usize) > 65536usize {
                return Err(EINVAL);
            }
            let mut vni: usize = 0;
            while vni < (vn_nel as usize)
                invariant 0usize <= vni <= (vn_nel as usize), pos <= b@.len(),
                decreases (vn_nel as usize) - vni,
            {
                if !pd_skip_expr(b, &mut pos, ver) { return Err(EINVAL); }
                vni += 1;
            }
        }
        if ver >= 27 {
            if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() {
                return Err(EINVAL);
            }
        }
        if ver >= 28 && pd_u32(b, &mut pos).is_none() {
            return Err(EINVAL);
        }
        let c_u16 = cval as u16;
        if c_u16 > max_cls_id {
            max_cls_id = c_u16;
        }
        if bin_classes.try_reserve(1).is_err() {
            return Err(ENOMEM);
        }
        bin_classes.push(BinClass { name: cls_name, id: c_u16, perms });
        cli += 1;
    }

    // Symtab 2: roles
    let mut roles: BTreeMap<u32, String> = BTreeMap::new();
    let Some(_r_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(r_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (r_nel as usize) > 65535usize {
        return Err(EINVAL);
    }
    let mut ri: usize = 0;
    while ri < (r_nel as usize)
        invariant 0usize <= ri <= (r_nel as usize), pos <= b@.len(),
        decreases (r_nel as usize) - ri,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(val) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if ver >= 24 && pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
        if kl <= 128 {
            let Some(k) = pd_str(b, &mut pos, kl as usize) else { return Err(EINVAL); };
            roles.insert(val, k);
        } else if !pd_skip(b, &mut pos, kl as usize) {
            return Err(EINVAL);
        }
        if !pd_skip_ebitmap(b, &mut pos) || !pd_skip_ebitmap(b, &mut pos) {
            return Err(EINVAL);
        }
        ri += 1;
    }

    // Symtab 3: types
    let mut types: BTreeMap<u32, String> = BTreeMap::new();
    let mut type_pairs: Vec<(String, u16)> = Vec::new();
    let mut type_is_alias: Vec<bool> = Vec::new();
    let Some(t_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(t_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (t_nprim as usize) > 65535usize || (t_nel as usize) > 65535usize {
        return Err(EINVAL);
    }
    let mut max_type_id: usize = t_nprim as usize;
    let mut ti: usize = 0;
    while ti < (t_nel as usize)
        invariant
            0usize <= ti <= (t_nel as usize),
            pos <= b@.len(),
            max_type_id <= 65535usize,
            type_is_alias@.len() == type_pairs@.len(),
        decreases (t_nel as usize) - ti,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(val) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(props) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if ver >= 24 && pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
        if val == 0 || val > 65535u32 || kl > 256u32 {
            return Err(EINVAL);
        }
        let Some(k) = pd_str(b, &mut pos, kl as usize) else { return Err(EINVAL); };
        if (val as usize) > max_type_id {
            max_type_id = val as usize;
        }
        let is_alias = (props & 2u32) != 0;
        if !is_alias || !types.contains_key(&val) {
            types.insert(val, k.clone());
        }
        if type_pairs.try_reserve(1).is_err() || type_is_alias.try_reserve(1).is_err() {
            return Err(ENOMEM);
        }
        type_pairs.push((k, val as u16));
        type_is_alias.push(is_alias);
        ti += 1;
    }

    // Symtab 4: users
    let mut users: BTreeMap<u32, String> = BTreeMap::new();
    let Some(_u_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(u_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (u_nel as usize) > 65535usize {
        return Err(EINVAL);
    }
    let mut ui: usize = 0;
    while ui < (u_nel as usize)
        invariant 0usize <= ui <= (u_nel as usize), pos <= b@.len(),
        decreases (u_nel as usize) - ui,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(val) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if ver >= 24 && pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
        if kl <= 128 {
            let Some(k) = pd_str(b, &mut pos, kl as usize) else { return Err(EINVAL); };
            users.insert(val, k);
        } else if !pd_skip(b, &mut pos, kl as usize) {
            return Err(EINVAL);
        }
        if !pd_skip_ebitmap(b, &mut pos) { return Err(EINVAL); }
        if mls && (pd_read_mls_range(b, &mut pos).is_none() || pd_read_mls_level(b, &mut pos).is_none()) {
            return Err(EINVAL);
        }
        ui += 1;
    }

    // Symtab 5: bools
    let Some(_b_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(b_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (b_nel as usize) > 65535usize {
        return Err(EINVAL);
    }
    let mut bi: usize = 0;
    while bi < (b_nel as usize)
        invariant 0usize <= bi <= (b_nel as usize), pos <= b@.len(),
        decreases (b_nel as usize) - bi,
    {
        if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if !pd_skip(b, &mut pos, kl as usize) { return Err(EINVAL); }
        bi += 1;
    }

    // Symtab 6: levels
    let mut levels: BTreeMap<u32, String> = BTreeMap::new();
    let Some(_l_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(l_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (l_nel as usize) > 65535usize {
        return Err(EINVAL);
    }
    let mut li: usize = 0;
    while li < (l_nel as usize)
        invariant 0usize <= li <= (l_nel as usize), pos <= b@.len(),
        decreases (l_nel as usize) - li,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(isalias) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let k_opt = if isalias == 0 && kl <= 128 {
            pd_str(b, &mut pos, kl as usize)
        } else {
            if !pd_skip(b, &mut pos, kl as usize) { return Err(EINVAL); }
            None
        };
        let Some(sens) = pd_read_mls_level(b, &mut pos) else { return Err(EINVAL); };
        if let Some(k) = k_opt {
            levels.insert(sens, k);
        }
        li += 1;
    }

    // Symtab 7: cats
    let Some(_ca_nprim) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let Some(ca_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (ca_nel as usize) > 65535usize {
        return Err(EINVAL);
    }
    let mut cai: usize = 0;
    while cai < (ca_nel as usize)
        invariant 0usize <= cai <= (ca_nel as usize), pos <= b@.len(),
        decreases (ca_nel as usize) - cai,
    {
        let Some(kl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() || !pd_skip(b, &mut pos, kl as usize) {
            return Err(EINVAL);
        }
        cai += 1;
    }

    let n_slots = max_type_id + 1usize;
    let mut av_by_src: Vec<Vec<BinAvEntry>> = Vec::new();
    let mut trans_by_src: Vec<Vec<BinAvEntry>> = Vec::new();
    if av_by_src.try_reserve(n_slots).is_err() || trans_by_src.try_reserve(n_slots).is_err() {
        return Err(ENOMEM);
    }
    let mut si: usize = 0;
    while si < n_slots
        invariant 0usize <= si <= n_slots, av_by_src@.len() == si, trans_by_src@.len() == si,
        decreases n_slots - si,
    {
        av_by_src.push(Vec::new());
        trans_by_src.push(Vec::new());
        si += 1;
    }

    // avtab
    let Some(av_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if !pd_read_avtab_into(b, &mut pos, av_nel as usize, true, max_type_id, max_cls_id, &mut av_by_src, &mut trans_by_src) {
        return Err(EINVAL);
    }

    // cond_list
    let Some(cond_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (cond_nel as usize) > 200_000usize {
        return Err(EINVAL);
    }
    let mut coi: usize = 0;
    while coi < (cond_nel as usize)
        invariant
            0usize <= coi <= (cond_nel as usize),
            pos <= b@.len(),
            n_slots == max_type_id + 1usize,
            av_by_src@.len() == n_slots,
            trans_by_src@.len() == n_slots,
        decreases (cond_nel as usize) - coi,
    {
        let Some(cur_state) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        let Some(elen) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if (elen as usize) > 100_000usize || !pd_skip(b, &mut pos, (elen as usize) * 8) {
            return Err(EINVAL);
        }
        let cond_true = cur_state != 0u32;
        let Some(t_nel2) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if !pd_read_avtab_into(b, &mut pos, t_nel2 as usize, cond_true, max_type_id, max_cls_id, &mut av_by_src, &mut trans_by_src) {
            return Err(EINVAL);
        }
        let Some(f_nel2) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if !pd_read_avtab_into(b, &mut pos, f_nel2 as usize, !cond_true, max_type_id, max_cls_id, &mut av_by_src, &mut trans_by_src) {
            return Err(EINVAL);
        }
        coi += 1;
    }

    // role_trans
    let Some(rt_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    let rt_sz: usize = if ver >= 26 { 16 } else { 12 };
    if (rt_nel as usize) > 1_000_000usize || !pd_skip(b, &mut pos, (rt_nel as usize) * rt_sz) {
        return Err(EINVAL);
    }

    // role_allow
    let Some(ra_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (ra_nel as usize) > 1_000_000usize || !pd_skip(b, &mut pos, (ra_nel as usize) * 8) {
        return Err(EINVAL);
    }

    // filename_trans
    if ver >= 25 {
        let Some(ft_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if (ft_nel as usize) > 1_000_000usize {
            return Err(EINVAL);
        }
        let mut fti: usize = 0;
        while fti < (ft_nel as usize)
            invariant 0usize <= fti <= (ft_nel as usize), pos <= b@.len(),
            decreases (ft_nel as usize) - fti,
        {
            let Some(nl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            if !pd_skip(b, &mut pos, nl as usize) {
                return Err(EINVAL);
            }
            if ver >= 33 {
                if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() {
                    return Err(EINVAL);
                }
                let Some(ndatum) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
                if (ndatum as usize) > 100_000usize {
                    return Err(EINVAL);
                }
                let mut di: usize = 0;
                while di < (ndatum as usize)
                    invariant 0usize <= di <= (ndatum as usize), pos <= b@.len(),
                    decreases (ndatum as usize) - di,
                {
                    if !pd_skip_ebitmap(b, &mut pos) || pd_u32(b, &mut pos).is_none() {
                        return Err(EINVAL);
                    }
                    di += 1;
                }
            } else if !pd_skip(b, &mut pos, 16) {
                return Err(EINVAL);
            }
            fti += 1;
        }
    }

    // ocontexts
    let mut oi: u32 = 0;
    while oi < nocon
        invariant 0u32 <= oi <= nocon, pos <= b@.len(),
        decreases nocon - oi,
    {
        let Some(onel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if (onel as usize) > 200_000usize {
            return Err(EINVAL);
        }
        let mut oii: usize = 0;
        while oii < (onel as usize)
            invariant 0usize <= oii <= (onel as usize), pos <= b@.len(),
            decreases (onel as usize) - oii,
        {
            if oi == 0 {
                if pd_u32(b, &mut pos).is_none() || pd_read_context(b, &mut pos, mls).is_none() { return Err(EINVAL); }
            } else if oi == 1 || oi == 3 {
                let Some(nl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
                if !pd_skip(b, &mut pos, nl as usize)
                    || pd_read_context(b, &mut pos, mls).is_none()
                    || pd_read_context(b, &mut pos, mls).is_none()
                {
                    return Err(EINVAL);
                }
            } else if oi == 2 {
                if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none()
                    || pd_read_context(b, &mut pos, mls).is_none()
                {
                    return Err(EINVAL);
                }
            } else if oi == 4 {
                if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none()
                    || pd_read_context(b, &mut pos, mls).is_none()
                {
                    return Err(EINVAL);
                }
            } else if oi == 5 {
                if pd_u32(b, &mut pos).is_none() { return Err(EINVAL); }
                let Some(nl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
                if !pd_skip(b, &mut pos, nl as usize) || pd_read_context(b, &mut pos, mls).is_none() {
                    return Err(EINVAL);
                }
            } else if oi == 6 {
                if !pd_skip(b, &mut pos, 32) || pd_read_context(b, &mut pos, mls).is_none() {
                    return Err(EINVAL);
                }
            } else if oi == 7 {
                if !pd_skip(b, &mut pos, 24) || pd_read_context(b, &mut pos, mls).is_none() {
                    return Err(EINVAL);
                }
            } else if oi == 8 {
                let Some(nl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
                if pd_u32(b, &mut pos).is_none()
                    || !pd_skip(b, &mut pos, nl as usize)
                    || pd_read_context(b, &mut pos, mls).is_none()
                {
                    return Err(EINVAL);
                }
            } else {
                return Err(EINVAL);
            }
            oii += 1;
        }
        oi += 1;
    }

    // genfs
    let mut genfs: Vec<GenfsRule> = Vec::new();
    let Some(g_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
    if (g_nel as usize) > 100_000usize {
        return Err(EINVAL);
    }
    let mut gi: usize = 0;
    while gi < (g_nel as usize)
        invariant 0usize <= gi <= (g_nel as usize), pos <= b@.len(),
        decreases (g_nel as usize) - gi,
    {
        let Some(fl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if fl > 256 {
            return Err(EINVAL);
        }
        let Some(fstype) = pd_str(b, &mut pos, fl as usize) else { return Err(EINVAL); };
        let Some(enel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if (enel as usize) > 200_000usize {
            return Err(EINVAL);
        }
        let mut ei: usize = 0;
        while ei < (enel as usize)
            invariant 0usize <= ei <= (enel as usize), pos <= b@.len(),
            decreases (enel as usize) - ei,
        {
            let Some(nl) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            if nl > 4096 {
                return Err(EINVAL);
            }
            let Some(path) = pd_str(b, &mut pos, nl as usize) else { return Err(EINVAL); };
            let Some(sclass) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
            let Some((u, r, t, s)) = pd_read_context(b, &mut pos, mls) else { return Err(EINVAL); };
            let context = format_ctx_ids(&users, &roles, &types, &levels, u, r, t, s);
            if genfs.try_reserve(1).is_err() {
                return Err(ENOMEM);
            }
            genfs.push(GenfsRule { fstype: fstype.clone(), path, sclass, context });
            ei += 1;
        }
        gi += 1;
    }

    // range_trans (ver >= 18) if not already at EOF
    if ver >= 18 && pos < b.len() {
        let Some(rt2_nel) = pd_u32(b, &mut pos) else { return Err(EINVAL); };
        if (rt2_nel as usize) > 1_000_000usize {
            return Err(EINVAL);
        }
        let mut r2i: usize = 0;
        while r2i < (rt2_nel as usize)
            invariant 0usize <= r2i <= (rt2_nel as usize), pos <= b@.len(),
            decreases (rt2_nel as usize) - r2i,
        {
            if pd_u32(b, &mut pos).is_none() || pd_u32(b, &mut pos).is_none() {
                return Err(EINVAL);
            }
            if ver >= 21 && pd_u32(b, &mut pos).is_none() {
                return Err(EINVAL);
            }
            if pd_read_mls_range(b, &mut pos).is_none() {
                return Err(EINVAL);
            }
            r2i += 1;
        }
    }

    // type_attr_map (ver >= 20)
    let mut bin_type_attrs: Vec<Vec<u16>> = Vec::new();
    let mut bin_type_attr_bits: Vec<Vec<u64>> = Vec::new();
    if bin_type_attrs.try_reserve(n_slots).is_err() || bin_type_attr_bits.try_reserve(n_slots).is_err() {
        return Err(ENOMEM);
    }
    let mut ai: usize = 0;
    while ai < n_slots
        invariant 0usize <= ai <= n_slots, bin_type_attrs@.len() == ai, bin_type_attr_bits@.len() == ai,
        decreases n_slots - ai,
    {
        bin_type_attrs.push(Vec::new());
        bin_type_attr_bits.push(Vec::new());
        ai += 1;
    }

    if ver >= 20 && pos < b.len() {
        let mut tai: usize = 0;
        while tai < (t_nprim as usize)
            invariant
                0usize <= tai <= (t_nprim as usize),
                pos <= b@.len(),
                max_type_id <= 65535usize,
                n_slots == max_type_id + 1usize,
                bin_type_attrs@.len() == n_slots,
                bin_type_attr_bits@.len() == n_slots,
            decreases (t_nprim as usize) - tai,
        {
            let Some(eb) = pd_read_ebitmap_bits(b, &mut pos, max_type_id as u32) else {
                return Err(EINVAL);
            };
            let t_id_usize = tai + 1;
            if t_id_usize < n_slots {
                let mut bi2: usize = 0;
                while bi2 < eb.len()
                    invariant
                        0usize <= bi2 <= eb@.len(),
                        max_type_id <= 65535usize,
                        t_id_usize < bin_type_attrs@.len(),
                        t_id_usize < bin_type_attr_bits@.len(),
                        bin_type_attrs@.len() == n_slots,
                        bin_type_attr_bits@.len() == n_slots,
                    decreases eb@.len() - bi2,
                {
                    let bit0 = eb[bi2];
                    if (bit0 as usize) < max_type_id && bit0 < u16::MAX {
                        let attr_id = bit0 + 1u16;
                        if !push_unique_u16(&mut bin_type_attrs[t_id_usize], attr_id)
                            || !set_attr_bit(&mut bin_type_attr_bits[t_id_usize], attr_id)
                        {
                            return Err(ENOMEM);
                        }
                    }
                    bi2 += 1;
                }
            }
            tai += 1;
        }
    }

    // Ensure every type always contains itself in type_attrs/attr_bits
    let mut tself: usize = 1;
    while tself < n_slots
        invariant
            1usize <= tself <= n_slots,
            n_slots <= 65536usize,
            bin_type_attrs@.len() == n_slots,
            bin_type_attr_bits@.len() == n_slots,
        decreases n_slots - tself,
    {
        if tself <= u16::MAX as usize {
            if !push_unique_u16(&mut bin_type_attrs[tself], tself as u16)
                || !set_attr_bit(&mut bin_type_attr_bits[tself], tself as u16)
            {
                return Err(ENOMEM);
            }
        }
        tself += 1;
    }

    // Build bin_type_names & sorted lookup table
    let mut bin_type_names: Vec<String> = Vec::new();
    let mut bin_permissive: Vec<bool> = Vec::new();
    if bin_type_names.try_reserve(n_slots).is_err() || bin_permissive.try_reserve(n_slots).is_err() {
        return Err(ENOMEM);
    }
    let mut nti: usize = 0;
    while nti < n_slots
        invariant 0usize <= nti <= n_slots, bin_type_names@.len() == nti, bin_permissive@.len() == nti,
        decreases n_slots - nti,
    {
        bin_type_names.push(String::new());
        bin_permissive.push(false);
        nti += 1;
    }
    let mut tpi: usize = 0;
    while tpi < type_pairs.len()
        invariant
            0usize <= tpi <= type_pairs@.len(),
            type_is_alias@.len() == type_pairs@.len(),
            bin_type_names@.len() == n_slots,
        decreases type_pairs@.len() - tpi,
    {
        let tid = type_pairs[tpi].1 as usize;
        if tid < n_slots && (bin_type_names[tid].is_empty() || !type_is_alias[tpi]) {
            bin_type_names[tid] = type_pairs[tpi].0.clone();
        }
        tpi += 1;
    }
    sort_type_pairs(&mut type_pairs);

    let mut pbi: usize = 0;
    while pbi < perm_bits.len()
        invariant 0usize <= pbi <= perm_bits@.len(), bin_permissive@.len() == n_slots,
        decreases perm_bits@.len() - pbi,
    {
        let pid = perm_bits[pbi] as usize;
        if pid < n_slots {
            bin_permissive[pid] = true;
        }
        pbi += 1;
    }

    let (kclass_ids, kfile_perm_masks, kbinder_perm_masks, ksock_connectto_masks) =
        compute_bin_kernel_tables(&bin_classes);

    let mut raw_blob: Vec<u8> = Vec::new();
    if raw_blob.try_reserve(b.len()).is_err() {
        return Err(ENOMEM);
    }
    raw_blob = vfs::vops::vec_from_slice(b);

    Ok(SePolicy {
        version: ver,
        is_binary: true,
        bin_deny_unknown,
        bin_reject_unknown,
        rules: Vec::new(),
        trans: Vec::new(),
        genfs,
        raw_blob,
        bin_classes,
        bin_type_names,
        bin_type_sorted: type_pairs,
        bin_permissive,
        bin_type_attrs,
        bin_type_attr_bits,
        bin_av_by_src: av_by_src,
        bin_trans_by_src: trans_by_src,
        kclass_ids,
        kfile_perm_masks,
        kbinder_perm_masks,
        ksock_connectto_masks,
    })
}

pub fn lookup_genfs(policy: &SePolicy, fstype: &str, rel_path: &str) -> Option<String> {
    let mut best_len: usize = 0;
    let mut best: Option<String> = None;
    let rpb = rel_path.as_bytes();
    let mut i: usize = 0;
    while i < policy.genfs.len()
        invariant 0usize <= i <= policy.genfs@.len(),
        decreases policy.genfs@.len() - i,
    {
        let g = &policy.genfs[i];
        if vfs::vops::str_eq(g.fstype.as_str(), fstype) {
            let pb = g.path.as_str().as_bytes();
            if vfs::vops::str_starts_with(rel_path, g.path.as_str()) {
                let sep_ok = pb.len() == 1
                    || rpb.len() == pb.len()
                    || (rpb.len() > pb.len() && rpb[pb.len()] == b'/');
                if sep_ok && (best.is_none() || pb.len() > best_len) {
                    best_len = pb.len();
                    best = Some(g.context.clone());
                }
            }
        }
        i += 1;
    }
    best
}

/// Load a SELinux binary `policydb` blob OR compact text TE ruleset (`allow`/`deny`/`type_transition`).
pub fn parse_policy_load(data: &[u8]) -> Result<SePolicy, i32> {
    if data.is_empty() {
        return Err(EINVAL);
    }
    if data.len() >= 4usize && read_u32_le(data, 0) == SELINUX_POLICYDB_MAGIC {
        return parse_policydb_binary(data);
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
        is_binary: false,
        bin_deny_unknown: true,
        bin_reject_unknown: false,
        rules,
        trans,
        genfs: Vec::new(),
        raw_blob: vfs::vops::vec_from_slice(data),
        bin_classes: Vec::new(),
        bin_type_names: Vec::new(),
        bin_type_sorted: Vec::new(),
        bin_permissive: Vec::new(),
        bin_type_attrs: Vec::new(),
        bin_type_attr_bits: Vec::new(),
        bin_av_by_src: Vec::new(),
        bin_trans_by_src: Vec::new(),
        kclass_ids: [0u16; 22],
        kfile_perm_masks: [0u32; 11],
        kbinder_perm_masks: [0u32; 4],
        ksock_connectto_masks: [0u32; 2],
    })
}

fn ty_matches(pat: &str, actual: &str) -> bool {
    vfs::vops::str_eq(pat, "*") || vfs::vops::str_eq(pat, actual)
}

fn class_id_known_in_binary(policy: &SePolicy, class_id: u16) -> bool {
    let mut i: usize = 0;
    while i < policy.bin_classes.len()
        invariant 0usize <= i <= policy.bin_classes@.len(),
        decreases policy.bin_classes@.len() - i,
    {
        if policy.bin_classes[i].id == class_id {
            return true;
        }
        i += 1;
    }
    false
}

/// Evaluate SELinux Access Vector (`compute_av` / AVC) in policy-native class/perm IDs.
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
    if policy.is_binary {
        let eff_deny_unknown = deny_unknown || policy.bin_deny_unknown;
        let Some(src_id) = lookup_bin_type_id(&policy.bin_type_sorted, src_ty) else {
            let fallback = if eff_deny_unknown { 0 } else { requested };
            return AvDecision {
                allowed: fallback,
                decided: u32::MAX,
                auditallow: 0,
                auditdeny: !fallback,
                seqno,
                flags: 0,
            };
        };
        if (src_id as usize) < policy.bin_permissive.len() && policy.bin_permissive[src_id as usize] {
            return AvDecision {
                allowed: u32::MAX,
                decided: u32::MAX,
                auditallow: 0,
                auditdeny: 0,
                seqno,
                flags: SELINUX_AVD_FLAGS_PERMISSIVE,
            };
        }
        let Some(dst_id) = lookup_bin_type_id(&policy.bin_type_sorted, dst_ty) else {
            let fallback = if eff_deny_unknown { 0 } else { requested };
            return AvDecision {
                allowed: fallback,
                decided: u32::MAX,
                auditallow: 0,
                auditdeny: !fallback,
                seqno,
                flags: 0,
            };
        };
        if !class_id_known_in_binary(policy, class_id) {
            let fallback = if eff_deny_unknown || policy.bin_reject_unknown { 0 } else { requested };
            return AvDecision {
                allowed: fallback,
                decided: u32::MAX,
                auditallow: 0,
                auditdeny: !fallback,
                seqno,
                flags: 0,
            };
        }
        let mut allowed: u32 = 0;
        let mut auditallow: u32 = 0;
        let mut auditdeny: u32 = u32::MAX;
        if (src_id as usize) < policy.bin_type_attrs.len() {
            let attrs = &policy.bin_type_attrs[src_id as usize];
            let mut ai: usize = 0;
            while ai < attrs.len()
                invariant 0usize <= ai <= attrs@.len(),
                decreases attrs@.len() - ai,
            {
                let sa = attrs[ai] as usize;
                if sa < policy.bin_av_by_src.len() {
                    let entries = &policy.bin_av_by_src[sa];
                    let mut ei: usize = 0;
                    while ei < entries.len()
                        invariant 0usize <= ei <= entries@.len(),
                        decreases entries@.len() - ei,
                    {
                        let e = &entries[ei];
                        if e.cls == class_id && dst_matches_rule(&policy.bin_type_attr_bits, dst_id, e.dst) {
                            if (e.spec & AVTAB_ALLOWED) != 0 {
                                allowed |= e.data;
                            }
                            if (e.spec & AVTAB_AUDITALLOW) != 0 {
                                auditallow |= e.data;
                            }
                            if (e.spec & AVTAB_AUDITDENY) != 0 {
                                auditdeny &= e.data;
                            }
                        }
                        ei += 1;
                    }
                }
                ai += 1;
            }
        }
        return AvDecision {
            allowed,
            decided: u32::MAX,
            auditallow,
            auditdeny,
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

/// True when every requested kernel permission bit has a counterpart in the
/// loaded binary policy. Under deny_unknown Linux denies a permission the
/// policy does not define; it must not be dropped from the request.
pub fn kernel_perms_all_mapped(policy: &SePolicy, kclass_id: u16, kperm_mask: u32) -> (ok: bool)
    ensures
        !policy.is_binary ==> ok,
        (policy.is_binary && kclass_id == SECCLASS_BINDER && kperm_mask >= 16u32) ==> !ok,
{
    if !policy.is_binary {
        return true;
    }
    if kclass_id == SECCLASS_BINDER {
        if kperm_mask >= 16u32 {
            return false;
        }
        let mut bi: usize = 0;
        while bi < 4
            invariant 0usize <= bi <= 4usize, policy.is_binary,
            decreases 4usize - bi,
        {
            if (kperm_mask & (1u32 << (bi as u32))) != 0 && policy.kbinder_perm_masks[bi] == 0 {
                return false;
            }
            bi += 1;
        }
        true
    } else if kclass_id == SECCLASS_UNIX_STREAM_SOCKET || kclass_id == SECCLASS_UNIX_DGRAM_SOCKET {
        if (kperm_mask & !SOCK_PERM_CONNECTTO) != 0 {
            return false;
        }
        let m = if kclass_id == SECCLASS_UNIX_STREAM_SOCKET {
            policy.ksock_connectto_masks[0]
        } else {
            policy.ksock_connectto_masks[1]
        };
        (kperm_mask & SOCK_PERM_CONNECTTO) == 0 || m != 0
    } else {
        if kperm_mask >= (1u32 << 11u32) {
            return false;
        }
        let mut fi: usize = 0;
        while fi < 11
            invariant 0usize <= fi <= 11usize, policy.is_binary,
            decreases 11usize - fi,
        {
            if (kperm_mask & (1u32 << (fi as u32))) != 0 && policy.kfile_perm_masks[fi] == 0 {
                return false;
            }
            fi += 1;
        }
        true
    }
}

pub fn map_kernel_perm_mask(policy: &SePolicy, kclass_id: u16, kperm_mask: u32) -> (u16, u32) {
    if !policy.is_binary {
        return (kclass_id, kperm_mask);
    }
    if (kclass_id as usize) >= policy.kclass_ids.len() {
        return (0, 0);
    }
    let bin_cls = policy.kclass_ids[kclass_id as usize];
    if bin_cls == 0 {
        return (0, 0);
    }
    let mut bin_req: u32 = 0;
    if kclass_id == SECCLASS_BINDER {
        let mut bi: usize = 0;
        while bi < 4
            invariant 0usize <= bi <= 4usize,
            decreases 4usize - bi,
        {
            if (kperm_mask & (1u32 << (bi as u32))) != 0 {
                bin_req |= policy.kbinder_perm_masks[bi];
            }
            bi += 1;
        }
    } else if kclass_id == SECCLASS_UNIX_STREAM_SOCKET {
        if (kperm_mask & SOCK_PERM_CONNECTTO) != 0 {
            bin_req |= policy.ksock_connectto_masks[0];
        }
    } else if kclass_id == SECCLASS_UNIX_DGRAM_SOCKET {
        if (kperm_mask & SOCK_PERM_CONNECTTO) != 0 {
            bin_req |= policy.ksock_connectto_masks[1];
        }
    } else {
        let mut fi: usize = 0;
        while fi < 11
            invariant 0usize <= fi <= 11usize,
            decreases 11usize - fi,
        {
            if (kperm_mask & (1u32 << (fi as u32))) != 0 {
                bin_req |= policy.kfile_perm_masks[fi];
            }
            fi += 1;
        }
    }
    (bin_cls, bin_req)
}

/// Evaluate SELinux Access Vector using kernel-internal `SECCLASS_*` / `*_PERM_*` constants.
pub fn compute_kernel_access(
    policy: &SePolicy,
    enforcing: bool,
    deny_unknown: bool,
    src_ty: &str,
    dst_ty: &str,
    kclass_id: u16,
    krequested: u32,
    seqno: u32,
) -> AvDecision {
    if !enforcing || !policy.is_binary {
        return compute_access(policy, enforcing, deny_unknown, src_ty, dst_ty, kclass_id, krequested, seqno);
    }
    let (bin_cls, bin_req) = map_kernel_perm_mask(policy, kclass_id, krequested);
    let eff_deny = deny_unknown || policy.bin_deny_unknown;
    if bin_cls == 0 || bin_req == 0 {
        let allow_k = if eff_deny || policy.bin_reject_unknown { 0 } else { krequested };
        return AvDecision {
            allowed: allow_k,
            decided: u32::MAX,
            auditallow: 0,
            auditdeny: !allow_k,
            seqno,
            flags: 0,
        };
    }
    let av = compute_access(policy, true, eff_deny, src_ty, dst_ty, bin_cls, bin_req, seqno);
    if av.flags & SELINUX_AVD_FLAGS_PERMISSIVE != 0 {
        return av;
    }
    if eff_deny && !kernel_perms_all_mapped(policy, kclass_id, krequested) {
        return AvDecision {
            allowed: 0,
            decided: av.decided,
            auditallow: av.auditallow,
            auditdeny: av.auditdeny,
            seqno: av.seqno,
            flags: av.flags,
        };
    }
    let mut k_allowed: u32 = 0;
    if (av.allowed & bin_req) == bin_req {
        k_allowed = krequested;
    }
    AvDecision {
        allowed: k_allowed,
        decided: av.decided,
        auditallow: av.auditallow,
        auditdeny: av.auditdeny,
        seqno: av.seqno,
        flags: av.flags,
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
    let proc_cls = if policy.is_binary {
        policy.kclass_ids[SECCLASS_PROCESS as usize]
    } else {
        SECCLASS_PROCESS
    };
    if policy.is_binary {
        if let (Some(src_id), Some(dst_id)) = (
            lookup_bin_type_id(&policy.bin_type_sorted, src.ty.as_str()),
            lookup_bin_type_id(&policy.bin_type_sorted, dst.ty.as_str()),
        ) {
            if (src_id as usize) < policy.bin_type_attrs.len() {
                let attrs = &policy.bin_type_attrs[src_id as usize];
                let mut best_score: u8 = 0;
                let mut best_new: u16 = 0;
                let mut ai: usize = 0;
                while ai < attrs.len()
                    invariant 0usize <= ai <= attrs@.len(),
                    decreases attrs@.len() - ai,
                {
                    let sa = attrs[ai] as usize;
                    if sa < policy.bin_trans_by_src.len() {
                        let entries = &policy.bin_trans_by_src[sa];
                        let mut ei: usize = 0;
                        while ei < entries.len()
                            invariant 0usize <= ei <= entries@.len(),
                            decreases entries@.len() - ei,
                        {
                            let e = &entries[ei];
                            if e.cls == class_id
                                && (e.spec & AVTAB_TRANSITION) != 0
                                && dst_matches_rule(&policy.bin_type_attr_bits, dst_id, e.dst)
                            {
                                let score: u8 = if e.src == src_id && e.dst == dst_id {
                                    4
                                } else if e.src == src_id {
                                    3
                                } else if e.dst == dst_id {
                                    2
                                } else {
                                    1
                                };
                                if score > best_score && (e.data as usize) < policy.bin_type_names.len() {
                                    best_score = score;
                                    best_new = e.data as u16;
                                }
                            }
                            ei += 1;
                        }
                    }
                    ai += 1;
                }
                if best_score > 0 && (best_new as usize) < policy.bin_type_names.len() {
                    let cand = policy.bin_type_names[best_new as usize].as_str();
                    if !cand.is_empty() {
                        new_ty = policy.bin_type_names[best_new as usize].clone();
                    }
                }
            }
        }
    } else {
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
    }
    let role = if proc_cls != 0 && class_id == proc_cls {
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
