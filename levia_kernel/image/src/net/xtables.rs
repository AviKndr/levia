// SPDX-License-Identifier: Apache-2.0
//! Per-NetNs legacy `ip_tables` (`SOL_IP`) and `ip6_tables` (`SOL_IPV6`) sockopt state.
extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use image_net::sock::{ENOPROTOOPT, EPROTONOSUPPORT};
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use sync::hooks::{AtomicBoolCell, AtomicUsizeCell};
use super::iface::NetNs;
pub use image_net::xtables::{
    apply_add_counters, eval_xt_table, validate_xt_table, xt_match_supported,
    xt_match_supported_rev, xt_target_supported, xt_target_supported_rev, IP6T_ENTRY_HDR_LEN,
    IPT_ENTRY_HDR_LEN, XT_ERR_TARGET_LEN, XT_EXT_NAME_LEN, XT_STATE_ESTABLISHED, XT_STATE_NEW,
    XT_STD_TARGET_LEN, XT_VERDICT_ACCEPT, XtBpfHook, XtPktMeta, XtVerdict,
};

verus! {

pub const XT_HOOK_PRE_ROUTING: usize = 0;
pub const XT_HOOK_LOCAL_IN: usize = 1;
pub const XT_HOOK_FORWARD: usize = 2;
pub const XT_HOOK_LOCAL_OUT: usize = 3;
pub const XT_HOOK_POST_ROUTING: usize = 4;

pub const XT_SO_SET_REPLACE: u32 = 64;
pub const XT_SO_SET_ADD_COUNTERS: u32 = 65;

pub const XT_SO_GET_INFO: u32 = 64;
pub const XT_SO_GET_ENTRIES: u32 = 65;
pub const XT_SO_GET_REVISION_MATCH: u32 = 66;
pub const XT_SO_GET_REVISION_TARGET: u32 = 67;
pub const XT6_SO_GET_REVISION_MATCH: u32 = 68;
pub const XT6_SO_GET_REVISION_TARGET: u32 = 69;

pub const XT_MAX_BLOB: usize = 4 * 1024 * 1024;

const XT_TABLE_NAME_LEN: usize = 32;

pub exec static XTABLES_ACTIVE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static NONTRIVIAL_XT_COUNT: AtomicUsizeCell = AtomicUsizeCell::new(0);

pub struct XtTable {
    pub valid_hooks: u32,
    pub hook_entry: [u32; 5],
    pub underflow: [u32; 5],
    pub num_entries: u32,
    pub entries: Vec<u8>,
    pub nontrivial: bool,
}

const XT_CT_MAX_ENTRIES: usize = 4096;

pub struct XtNsTables {
    pub v4: BTreeMap<String, XtTable>,
    pub v6: BTreeMap<String, XtTable>,
    /// key -> (ctmark, reply seen, original source address, original source port)
    pub ct: BTreeMap<(bool, u8, u128, u128, u16, u16), (u32, bool, u128, u16)>,
}

struct KernelXtBpfHook;
impl XtBpfHook for KernelXtBpfHook {
    fn eval_bpf_pinned(&self, path: &str, pkt: &[u8], uid: u32) -> bool {
        crate::bpf::run_pinned_xt_bpf(path, pkt, uid)
    }
}

fn read_u32_le(buf: &[u8], off: usize) -> (v: u32)
    requires off + 4 <= buf@.len(),
{
    (buf[off] as u32)
        | ((buf[off + 1] as u32) << 8u32)
        | ((buf[off + 2] as u32) << 16u32)
        | ((buf[off + 3] as u32) << 24u32)
}

fn write_u16_le(buf: &mut [u8], off: usize, v: u16)
    requires off + 2 <= old(buf)@.len(),
    ensures final(buf)@.len() == old(buf)@.len(),
{
    if off > buf.len() || buf.len() - off < 2 {
        return;
    }
    let le = vfs::vops::u16_to_le(v);
    vfs::vops::slice_copy(&mut buf[off..off + 2], &le);
}

fn write_u32_le(buf: &mut [u8], off: usize, v: u32)
    requires off + 4 <= old(buf)@.len(),
    ensures final(buf)@.len() == old(buf)@.len(),
{
    if off > buf.len() || buf.len() - off < 4 {
        return;
    }
    let le = vfs::vops::u32_to_le(v);
    vfs::vops::slice_copy(&mut buf[off..off + 4], &le);
}

fn parse_cstr_name(buf: &[u8], max_len: usize) -> Result<String, i32> {
    if max_len > buf.len() {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    let mut nul_pos: Option<usize> = None;
    while i < max_len
        invariant
            0 <= i <= max_len,
            max_len <= buf@.len(),
            nul_pos.is_some() ==> nul_pos.unwrap() <= i,
        decreases max_len - i,
    {
        if buf[i] == 0 {
            nul_pos = Some(i);
            break;
        }
        i += 1;
    }
    let Some(end) = nul_pos else {
        return Err(EINVAL);
    };
    if end == 0 || end > max_len {
        return Err(EINVAL);
    }
    vfs::vops::bytes_slice_to_utf8_string(&buf[..end]).map_err(|_| EINVAL)
}

fn build_initial_table(is_v6: bool, valid_hooks: u32) -> XtTable {
    let hdr_len = if is_v6 { IP6T_ENTRY_HDR_LEN } else { IPT_ENTRY_HDR_LEN };
    let target_off_pos: usize = if is_v6 { 0x8c } else { 0x58 };
    let next_off_pos: usize = if is_v6 { 0x8e } else { 0x5a };
    let std_next = hdr_len + XT_STD_TARGET_LEN;
    let err_next = hdr_len + XT_ERR_TARGET_LEN;

    let mut hook_entry = [0u32; 5];
    let mut underflow = [0u32; 5];
    let mut hook_cnt: usize = 0;
    let mut ebase: usize = 0;
    let mut h: usize = 0;
    while h < 5
        invariant
            0 <= h <= 5,
            hook_cnt <= h,
            hdr_len <= 168,
            std_next == hdr_len + XT_STD_TARGET_LEN,
            err_next == hdr_len + XT_ERR_TARGET_LEN,
            ebase <= h * 208,
        decreases 5 - h,
    {
        if (valid_hooks & (1u32 << (h as u32))) != 0 {
            let off = ebase as u32;
            hook_entry[h] = off;
            underflow[h] = off;
            ebase += std_next;
            hook_cnt += 1;
        }
        h += 1;
    }

    let total_bytes = ebase + err_next;
    let mut entries = vfs::vops::vec_zeroed(total_bytes);
    let mut base: usize = 0;
    while base + std_next <= ebase
        invariant
            base <= ebase,
            ebase <= 1040,
            hdr_len <= 168,
            std_next == hdr_len + XT_STD_TARGET_LEN,
            err_next == hdr_len + XT_ERR_TARGET_LEN,
            target_off_pos + 2 <= hdr_len,
            next_off_pos + 2 <= hdr_len,
            entries@.len() == ebase + err_next,
        decreases ebase - base,
    {
        write_u16_le(entries.as_mut_slice(), base + target_off_pos, hdr_len as u16);
        write_u16_le(entries.as_mut_slice(), base + next_off_pos, std_next as u16);
        write_u16_le(entries.as_mut_slice(), base + hdr_len, XT_STD_TARGET_LEN as u16);
        write_u32_le(entries.as_mut_slice(), base + hdr_len + 32, XT_VERDICT_ACCEPT);
        base += std_next;
    }

    write_u16_le(entries.as_mut_slice(), ebase + target_off_pos, hdr_len as u16);
    write_u16_le(entries.as_mut_slice(), ebase + next_off_pos, err_next as u16);
    write_u16_le(entries.as_mut_slice(), ebase + hdr_len, XT_ERR_TARGET_LEN as u16);
    vfs::vops::slice_copy(&mut entries.as_mut_slice()[ebase + hdr_len + 2..ebase + hdr_len + 7], b"ERROR");
    vfs::vops::slice_copy(&mut entries.as_mut_slice()[ebase + hdr_len + 32..ebase + hdr_len + 37], b"ERROR");

    XtTable {
        valid_hooks,
        hook_entry,
        underflow,
        num_entries: (hook_cnt + 1) as u32,
        entries,
        nontrivial: false,
    }
}

pub fn dec_nontrivial_count(n: usize) {
    if n > 0 {
        let prev = NONTRIVIAL_XT_COUNT.fetch_sub(n);
        if prev <= n {
            XTABLES_ACTIVE.store(false);
        }
    }
}

fn adjust_nontrivial(old_v: bool, new_v: bool) {
    if !old_v && new_v {
        NONTRIVIAL_XT_COUNT.fetch_add(1);
        XTABLES_ACTIVE.store(true);
    } else if old_v && !new_v {
        dec_nontrivial_count(1);
    }
}

fn insert_standard_tables(m: &mut BTreeMap<String, XtTable>, is_v6: bool) {
    let defs: [(&str, u32); 5] = [
        ("filter", 0x0e),
        ("mangle", 0x1f),
        ("nat", 0x1b),
        ("raw", 0x09),
        ("security", 0x0e),
    ];
    let mut i: usize = 0;
    while i < 5
        invariant 0 <= i <= 5,
        decreases 5 - i,
    {
        let (name, hooks) = defs[i];
        m.insert(String::from(name), build_initial_table(is_v6, hooks));
        i += 1;
    }
}

impl XtNsTables {
    pub fn new() -> Self {
        let mut v4 = BTreeMap::new();
        let mut v6 = BTreeMap::new();
        insert_standard_tables(&mut v4, false);
        insert_standard_tables(&mut v6, true);
        XtNsTables { v4, v6, ct: BTreeMap::new() }
    }

    pub fn drop_inner(&mut self) {
        let names: [&str; 5] = ["filter", "mangle", "nat", "raw", "security"];
        let mut drop_cnt: usize = 0;
        let mut i: usize = 0;
        while i < 5
            invariant
                0usize <= i <= 5usize,
            decreases 5usize - i,
        {
            let key = String::from(names[i]);
            if let Some(t) = self.v4.get(&key) {
                if t.nontrivial {
                    drop_cnt = drop_cnt.saturating_add(1);
                }
            }
            if let Some(t) = self.v6.get(&key) {
                if t.nontrivial {
                    drop_cnt = drop_cnt.saturating_add(1);
                }
            }
            i += 1;
        }
        dec_nontrivial_count(drop_cnt);
    }
}

fn write_name_padded(dst: &mut [u8], name: &str)
    requires old(dst)@.len() >= XT_TABLE_NAME_LEN,
    ensures final(dst)@.len() == old(dst)@.len(),
{
    let nb = name.as_bytes();
    let n = if nb.len() < XT_TABLE_NAME_LEN { nb.len() } else { XT_TABLE_NAME_LEN - 1 };
    vfs::vops::slice_copy(&mut dst[..n], &nb[..n]);
}

pub fn getsockopt(ns: &NetNs, is_v6: bool, optname: u32, input: &[u8], out_cap: usize) -> Result<Vec<u8>, i32> {
    if !crate::nsproxy::ns_capable(&ns.owner, crate::perm::CAP_NET_ADMIN) {
        return Err(EPERM);
    }
    match optname {
        XT_SO_GET_INFO => {
            if input.len() < XT_TABLE_NAME_LEN || out_cap < 84 {
                return Err(EINVAL);
            }
            let name = parse_cstr_name(input, XT_TABLE_NAME_LEN)?;
            let mut g = ns.xtables.lock_irqsave();
            if g.is_none() {
                *g = Some(XtNsTables::new());
            }
            let Some(ref tables) = *g else {
                return Err(ENOENT);
            };
            let map = if is_v6 { &tables.v6 } else { &tables.v4 };
            let Some(t) = map.get(&name) else {
                return Err(ENOENT);
            };
            let mut out = vfs::vops::vec_zeroed(84);
            write_name_padded(out.as_mut_slice(), name.as_str());
            write_u32_le(out.as_mut_slice(), 32, t.valid_hooks);
            let mut h: usize = 0;
            while h < 5
                invariant
                    0 <= h <= 5,
                    out@.len() == 84,
                decreases 5 - h,
            {
                write_u32_le(out.as_mut_slice(), 36 + h * 4, t.hook_entry[h]);
                write_u32_le(out.as_mut_slice(), 56 + h * 4, t.underflow[h]);
                h += 1;
            }
            write_u32_le(out.as_mut_slice(), 76, t.num_entries);
            let esz_u32: u32 = if t.entries.len() > XT_MAX_BLOB { XT_MAX_BLOB as u32 } else { t.entries.len() as u32 };
            write_u32_le(out.as_mut_slice(), 80, esz_u32);
            Ok(out)
        }
        XT_SO_GET_ENTRIES => {
            if input.len() < 36 {
                return Err(EINVAL);
            }
            let name = parse_cstr_name(input, XT_TABLE_NAME_LEN)?;
            let req_size = read_u32_le(input, 32) as usize;
            let mut g = ns.xtables.lock_irqsave();
            if g.is_none() {
                *g = Some(XtNsTables::new());
            }
            let Some(ref tables) = *g else {
                return Err(ENOENT);
            };
            let map = if is_v6 { &tables.v6 } else { &tables.v4 };
            let Some(t) = map.get(&name) else {
                return Err(ENOENT);
            };
            let esz = t.entries.len();
            if req_size != esz {
                return Err(EAGAIN);
            }
            if esz > XT_MAX_BLOB || out_cap < 40 + esz {
                return Err(EINVAL);
            }
            let mut out = vfs::vops::vec_zeroed(40 + esz);
            write_name_padded(out.as_mut_slice(), name.as_str());
            write_u32_le(out.as_mut_slice(), 32, esz as u32);
            vfs::vops::slice_copy(&mut out.as_mut_slice()[40..40 + esz], t.entries.as_slice());
            Ok(out)
        }
        XT_SO_GET_REVISION_MATCH => {
            if is_v6 {
                return Err(ENOPROTOOPT);
            }
            if input.len() < 30 {
                return Err(EINVAL);
            }
            let ext = parse_cstr_name(input, XT_EXT_NAME_LEN)?;
            if !xt_match_supported(false, ext.as_str()) {
                return Err(ENOENT);
            }
            if !xt_match_supported_rev(false, ext.as_str(), input[29]) {
                return Err(EPROTONOSUPPORT);
            }
            Ok(vfs::vops::vec_from_slice(input))
        }
        XT_SO_GET_REVISION_TARGET => {
            if is_v6 {
                return Err(ENOPROTOOPT);
            }
            if input.len() < 30 {
                return Err(EINVAL);
            }
            let ext = parse_cstr_name(input, XT_EXT_NAME_LEN)?;
            if !xt_target_supported(false, ext.as_str()) {
                return Err(ENOENT);
            }
            if !xt_target_supported_rev(false, ext.as_str(), input[29]) {
                return Err(EPROTONOSUPPORT);
            }
            Ok(vfs::vops::vec_from_slice(input))
        }
        XT6_SO_GET_REVISION_MATCH => {
            if !is_v6 {
                return Err(ENOPROTOOPT);
            }
            if input.len() < 30 {
                return Err(EINVAL);
            }
            let ext = parse_cstr_name(input, XT_EXT_NAME_LEN)?;
            if !xt_match_supported(true, ext.as_str()) {
                return Err(ENOENT);
            }
            if !xt_match_supported_rev(true, ext.as_str(), input[29]) {
                return Err(EPROTONOSUPPORT);
            }
            Ok(vfs::vops::vec_from_slice(input))
        }
        XT6_SO_GET_REVISION_TARGET => {
            if !is_v6 {
                return Err(ENOPROTOOPT);
            }
            if input.len() < 30 {
                return Err(EINVAL);
            }
            let ext = parse_cstr_name(input, XT_EXT_NAME_LEN)?;
            if !xt_target_supported(true, ext.as_str()) {
                return Err(ENOENT);
            }
            if !xt_target_supported_rev(true, ext.as_str(), input[29]) {
                return Err(EPROTONOSUPPORT);
            }
            Ok(vfs::vops::vec_from_slice(input))
        }
        _ => Err(ENOPROTOOPT),
    }
}

pub fn setsockopt(ns: &NetNs, is_v6: bool, optname: u32, val: &[u8]) -> Result<(), i32> {
    if !crate::nsproxy::ns_capable(&ns.owner, crate::perm::CAP_NET_ADMIN) {
        return Err(EPERM);
    }
    match optname {
        XT_SO_SET_REPLACE => {
            if val.len() < 96 {
                return Err(EINVAL);
            }
            let name = parse_cstr_name(val, XT_TABLE_NAME_LEN)?;
            let valid_hooks = read_u32_le(val, 32);
            let num_entries = read_u32_le(val, 36);
            let size = read_u32_le(val, 40) as usize;
            if num_entries == 0 || size > XT_MAX_BLOB || 96 + size > val.len() {
                return Err(EINVAL);
            }
            let mut hook_entry = [0u32; 5];
            let mut underflow = [0u32; 5];
            let mut h: usize = 0;
            while h < 5
                invariant
                    0 <= h <= 5,
                    val@.len() >= 96,
                decreases 5 - h,
            {
                hook_entry[h] = read_u32_le(val, 44 + h * 4);
                underflow[h] = read_u32_le(val, 64 + h * 4);
                h += 1;
            }
            let new_nontrivial = validate_xt_table(
                is_v6,
                valid_hooks,
                &hook_entry,
                &underflow,
                num_entries,
                &val[96..96 + size],
            )?;
            let new_entries = vfs::vops::vec_from_slice(&val[96..96 + size]);
            let mut g = ns.xtables.lock_irqsave();
            if g.is_none() {
                *g = Some(XtNsTables::new());
            }
            let Some(ref mut tables) = *g else {
                return Err(ENOENT);
            };
            let map = if is_v6 { &mut tables.v6 } else { &mut tables.v4 };
            let Some(t) = map.get_mut(&name) else {
                return Err(ENOENT);
            };
            if valid_hooks != t.valid_hooks {
                return Err(EINVAL);
            }
            adjust_nontrivial(t.nontrivial, new_nontrivial);
            t.hook_entry = hook_entry;
            t.underflow = underflow;
            t.num_entries = num_entries;
            t.entries = new_entries;
            t.nontrivial = new_nontrivial;
            Ok(())
        }
        XT_SO_SET_ADD_COUNTERS => {
            if val.len() < 36 {
                return Err(EINVAL);
            }
            let name = parse_cstr_name(val, XT_TABLE_NAME_LEN)?;
            let mut g = ns.xtables.lock_irqsave();
            if g.is_none() {
                *g = Some(XtNsTables::new());
            }
            let Some(ref mut tables) = *g else {
                return Err(ENOENT);
            };
            let map = if is_v6 { &mut tables.v6 } else { &mut tables.v4 };
            let Some(t) = map.get_mut(&name) else {
                return Err(ENOENT);
            };
            apply_add_counters(is_v6, t.entries.as_mut_slice(), t.num_entries, val)
        }
        _ => Err(ENOPROTOOPT),
    }
}

fn fill_ifname(dst: &mut [u8; 16], name: &str) {
    let nb = name.as_bytes();
    let n = if nb.len() < 15 { nb.len() } else { 15 };
    let mut i: usize = 0;
    while i < n
        invariant 0usize <= i <= n <= 15usize, n <= nb@.len(),
        decreases n - i,
    {
        dst[i] = nb[i];
        i += 1;
    }
}

fn fill_l4_meta(meta: &mut XtPktMeta, proto: u8, l4: &[u8]) {
    meta.proto = proto;
    if (proto == 6 || proto == 17) && l4.len() >= 4 {
        meta.sport = ((l4[0] as u16) << 8u16) | (l4[1] as u16);
        meta.dport = ((l4[2] as u16) << 8u16) | (l4[3] as u16);
        if proto == 6 && l4.len() >= 14 {
            meta.tcp_flags = l4[13] & 0x3f;
        }
    } else if (proto == 1 || proto == 58) && l4.len() >= 2 {
        meta.icmp_type = l4[0];
        meta.icmp_code = l4[1];
    }
}

fn write_be16(dst: &mut [u8; 128], off: usize, v: u16)
    requires off + 2 <= 128,
{
    #[verifier::truncate]
    let b0 = (v >> 8u16) as u8;
    #[verifier::truncate]
    let b1 = v as u8;
    dst[off] = b0;
    dst[off + 1] = b1;
}

fn write_be32(dst: &mut [u8; 128], off: usize, v: u32)
    requires off + 4 <= 128,
{
    #[verifier::truncate]
    let b0 = (v >> 24u32) as u8;
    #[verifier::truncate]
    let b1 = (v >> 16u32) as u8;
    #[verifier::truncate]
    let b2 = (v >> 8u32) as u8;
    #[verifier::truncate]
    let b3 = v as u8;
    dst[off] = b0;
    dst[off + 1] = b1;
    dst[off + 2] = b2;
    dst[off + 3] = b3;
}

fn write_be128(dst: &mut [u8; 128], off: usize, v: u128)
    requires off + 16 <= 128,
{
    let mut i: usize = 0;
    while i < 16
        invariant
            0usize <= i <= 16usize,
            off + 16usize <= 128usize,
        decreases 16usize - i,
    {
        let shift: u32 = ((15usize - i) * 8usize) as u32;
        #[verifier::truncate]
        let b = (v >> shift) as u8;
        dst[off + i] = b;
        i += 1;
    }
}

fn fill_pkt_head_v4(meta: &mut XtPktMeta, src: u32, dst: u32, proto: u8, tos: u8, pkt_len: u64, l4: &[u8]) {
    meta.pkt_head[0] = 0x45;
    meta.pkt_head[1] = tos;
    #[verifier::truncate]
    let tlen16: u16 = if pkt_len > 65535 { 65535 } else { pkt_len as u16 };
    write_be16(&mut meta.pkt_head, 2, tlen16);
    meta.pkt_head[8] = 64;
    meta.pkt_head[9] = proto;
    write_be32(&mut meta.pkt_head, 12, src);
    write_be32(&mut meta.pkt_head, 16, dst);
    let copy_len = if l4.len() <= 108usize { l4.len() } else { 108usize };
    let mut i: usize = 0;
    while i < copy_len
        invariant
            0usize <= i <= copy_len <= 108usize,
            copy_len <= l4@.len(),
        decreases copy_len - i,
    {
        meta.pkt_head[20 + i] = l4[i];
        i += 1;
    }
    meta.pkt_head_len = 20 + copy_len;
}

fn fill_pkt_head_v6(meta: &mut XtPktMeta, src: u128, dst: u128, nh: u8, tclass: u8, pkt_len: u64, l4: &[u8]) {
    meta.pkt_head[0] = 0x60 | ((tclass >> 4u8) & 0x0f);
    meta.pkt_head[1] = (tclass & 0x0f) << 4u8;
    #[verifier::truncate]
    let plen16: u16 = if pkt_len > 40 {
        let p = pkt_len - 40;
        if p > 65535 { 65535 } else { p as u16 }
    } else {
        0
    };
    write_be16(&mut meta.pkt_head, 4, plen16);
    meta.pkt_head[6] = nh;
    meta.pkt_head[7] = 64;
    write_be128(&mut meta.pkt_head, 8, src);
    write_be128(&mut meta.pkt_head, 24, dst);
    let copy_len = if l4.len() <= 88usize { l4.len() } else { 88usize };
    let mut i: usize = 0;
    while i < copy_len
        invariant
            0usize <= i <= copy_len <= 88usize,
            copy_len <= l4@.len(),
        decreases copy_len - i,
    {
        meta.pkt_head[40 + i] = l4[i];
        i += 1;
    }
    meta.pkt_head_len = 40 + copy_len;
}

fn ct_key(is_v6: bool, meta: &XtPktMeta) -> (bool, u8, u128, u128, u16, u16) {
    let a = if is_v6 { meta.src_v6 } else { meta.src_v4 as u128 };
    let b = if is_v6 { meta.dst_v6 } else { meta.dst_v4 as u128 };
    if a < b || (a == b && meta.sport <= meta.dport) {
        (is_v6, meta.proto, a, b, meta.sport, meta.dport)
    } else {
        (is_v6, meta.proto, b, a, meta.dport, meta.sport)
    }
}

/// Linux conntrack states: the first packet of a flow is NEW whatever its
/// TCP flags (even with nf_conntrack_tcp_loose a mid-stream ACK creates a
/// NEW entry); a flow is ESTABLISHED only once a packet has been seen in the
/// reply direction. An unsolicited ACK must never match `--state ESTABLISHED`.
fn ct_prepare_meta(is_v6: bool, tables: &XtNsTables, meta: &mut XtPktMeta) -> ((bool, u8, u128, u128, u16, u16), (u128, u16)) {
    let key = ct_key(is_v6, meta);
    let pkt_src = if is_v6 { meta.src_v6 } else { meta.src_v4 as u128 };
    if let Some((saved_mark, saved_est, first_src, first_sport)) = tables.ct.get(&key) {
        meta.ct_mark = *saved_mark;
        let is_reply = pkt_src != *first_src || meta.sport != *first_sport;
        let est = *saved_est || is_reply;
        meta.ct_state = if est { XT_STATE_ESTABLISHED } else { XT_STATE_NEW };
    } else {
        meta.ct_state = XT_STATE_NEW;
    }
    (key, (pkt_src, meta.sport))
}

/// Record the flow after the ruleset accepted the packet. When the table is
/// full, evict one flow that never saw a reply (Linux early_drop of a
/// non-assured entry); if every entry is established, refuse the new flow
/// (Linux drops the packet: "table full") instead of discarding all state.
/// Returns false when the packet must be dropped.
fn ct_commit_meta(
    tables: &mut XtNsTables,
    key: (bool, u8, u128, u128, u16, u16),
    pkt_orig: (u128, u16),
    meta: &XtPktMeta,
) -> bool {
    if !tables.ct.contains_key(&key) && tables.ct.len() >= XT_CT_MAX_ENTRIES {
        let mut victim: Option<(bool, u8, u128, u128, u16, u16)> = None;
        {
            let mut it = tables.ct.iter();
            let mut scanned: usize = 0;
            while scanned < XT_CT_MAX_ENTRIES
                invariant 0usize <= scanned <= XT_CT_MAX_ENTRIES,
                decreases XT_CT_MAX_ENTRIES - scanned,
            {
                scanned += 1;
                match it.next() {
                    Some((k, v)) => {
                        if !v.1 {
                            victim = Some(*k);
                            break;
                        }
                    }
                    None => break,
                }
            }
        }
        match victim {
            Some(k) => { let _ = tables.ct.remove(&k); }
            None => return false,
        }
    }
    let (first_src, first_sport) = match tables.ct.get(&key) {
        Some((_, _, fs, fp)) => (*fs, *fp),
        None => pkt_orig,
    };
    let is_est = meta.ct_state == XT_STATE_ESTABLISHED;
    tables.ct.insert(key, (meta.ct_mark, is_est, first_src, first_sport));
    true
}

pub fn build_meta_v4_parts(
    src: u32,
    dst: u32,
    proto: u8,
    tos: u8,
    is_frag: bool,
    l4: &[u8],
    pkt_len: u64,
    in_if: &str,
    out_if: &str,
    fwmark: u32,
    uid: u32,
    gid: u32,
    has_owner: bool,
    xfrm_sec_path: bool,
    xfrm_bundle: bool,
) -> XtPktMeta {
    let mut m = XtPktMeta::empty_v4();
    m.src_v4 = src;
    m.dst_v4 = dst;
    m.tos = tos;
    m.is_frag = is_frag;
    m.pkt_len = pkt_len;
    m.fwmark = fwmark;
    m.uid = uid;
    m.gid = gid;
    m.has_owner = has_owner;
    m.xfrm_sec_path = xfrm_sec_path;
    m.xfrm_bundle = xfrm_bundle;
    m.now_ns = crate::time::now_ns();
    if !in_if.is_empty() {
        fill_ifname(&mut m.in_if, in_if);
    }
    if !out_if.is_empty() {
        fill_ifname(&mut m.out_if, out_if);
    }
    if !is_frag {
        fill_l4_meta(&mut m, proto, l4);
        fill_pkt_head_v4(&mut m, src, dst, proto, tos, pkt_len, l4);
    } else {
        m.proto = proto;
        fill_pkt_head_v4(&mut m, src, dst, proto, tos, pkt_len, &[]);
    }
    m
}

pub fn build_meta_v6_parts(
    src: u128,
    dst: u128,
    nh: u8,
    tclass: u8,
    is_frag: bool,
    l4: &[u8],
    pkt_len: u64,
    in_if: &str,
    out_if: &str,
    fwmark: u32,
    uid: u32,
    gid: u32,
    has_owner: bool,
    xfrm_sec_path: bool,
    xfrm_bundle: bool,
) -> XtPktMeta {
    let mut m = XtPktMeta::empty_v6();
    m.src_v6 = src;
    m.dst_v6 = dst;
    m.tos = tclass;
    m.is_frag = is_frag;
    m.pkt_len = pkt_len;
    m.fwmark = fwmark;
    m.uid = uid;
    m.gid = gid;
    m.has_owner = has_owner;
    m.xfrm_sec_path = xfrm_sec_path;
    m.xfrm_bundle = xfrm_bundle;
    m.now_ns = crate::time::now_ns();
    if !in_if.is_empty() {
        fill_ifname(&mut m.in_if, in_if);
    }
    if !out_if.is_empty() {
        fill_ifname(&mut m.out_if, out_if);
    }
    if !is_frag {
        fill_l4_meta(&mut m, nh, l4);
        fill_pkt_head_v6(&mut m, src, dst, nh, tclass, pkt_len, l4);
    } else {
        m.proto = nh;
        fill_pkt_head_v6(&mut m, src, dst, nh, tclass, pkt_len, &[]);
    }
    m
}

pub fn eval_hook_v4(ns: &NetNs, hook: usize, meta: &mut XtPktMeta) -> XtVerdict {
    if !XTABLES_ACTIVE.load_relaxed() {
        return XtVerdict::Accept;
    }
    let mut g = ns.xtables.lock_irqsave();
    let Some(ref mut tables) = *g else {
        return XtVerdict::Accept;
    };
    let (ct_k, pkt_src) = ct_prepare_meta(false, tables, meta);
    let bpf_hook = KernelXtBpfHook;
    let names: [&str; 4] = ["raw", "mangle", "filter", "security"];
    let mut verdict = XtVerdict::Accept;
    let mut ti: usize = 0;
    while ti < 4
        invariant 0usize <= ti <= 4usize,
        decreases 4usize - ti,
    {
        let key = String::from(names[ti]);
        if let Some(t) = tables.v4.get_mut(&key) {
            if t.nontrivial {
                let v = eval_xt_table(
                    false,
                    hook,
                    t.valid_hooks,
                    &t.hook_entry,
                    &t.underflow,
                    t.entries.as_mut_slice(),
                    meta,
                    &bpf_hook,
                );
                if v != XtVerdict::Accept {
                    verdict = v;
                    break;
                }
            }
        }
        ti += 1;
    }
    if verdict == XtVerdict::Accept && !ct_commit_meta(tables, ct_k, pkt_src, meta) {
        verdict = XtVerdict::Drop;
    }
    verdict
}

pub fn eval_hook_v6(ns: &NetNs, hook: usize, meta: &mut XtPktMeta) -> XtVerdict {
    if !XTABLES_ACTIVE.load_relaxed() {
        return XtVerdict::Accept;
    }
    let mut g = ns.xtables.lock_irqsave();
    let Some(ref mut tables) = *g else {
        return XtVerdict::Accept;
    };
    let (ct_k, pkt_src) = ct_prepare_meta(true, tables, meta);
    let bpf_hook = KernelXtBpfHook;
    let names: [&str; 4] = ["raw", "mangle", "filter", "security"];
    let mut verdict = XtVerdict::Accept;
    let mut ti: usize = 0;
    while ti < 4
        invariant 0usize <= ti <= 4usize,
        decreases 4usize - ti,
    {
        let key = String::from(names[ti]);
        if let Some(t) = tables.v6.get_mut(&key) {
            if t.nontrivial {
                let v = eval_xt_table(
                    true,
                    hook,
                    t.valid_hooks,
                    &t.hook_entry,
                    &t.underflow,
                    t.entries.as_mut_slice(),
                    meta,
                    &bpf_hook,
                );
                if v != XtVerdict::Accept {
                    verdict = v;
                    break;
                }
            }
        }
        ti += 1;
    }
    if verdict == XtVerdict::Accept && !ct_commit_meta(tables, ct_k, pkt_src, meta) {
        verdict = XtVerdict::Drop;
    }
    verdict
}

pub fn eval_pkt_v4(
    ns: &NetNs,
    hook: usize,
    src: u32,
    dst: u32,
    proto: u8,
    tos: u8,
    is_frag: bool,
    l4: &[u8],
    pkt_len: usize,
    in_if: &str,
    out_if: &str,
    fwmark: &mut u32,
    uid: u32,
    gid: u32,
    has_owner: bool,
    xfrm_sec_path: bool,
    xfrm_bundle: bool,
) -> Result<(), i32> {
    if !XTABLES_ACTIVE.load_relaxed() {
        return Ok(());
    }
    let mut xm = build_meta_v4_parts(
        src, dst, proto, tos, is_frag, l4, pkt_len as u64,
        in_if, out_if, *fwmark, uid, gid, has_owner, xfrm_sec_path, xfrm_bundle,
    );
    let v = eval_hook_v4(ns, hook, &mut xm);
    *fwmark = xm.fwmark;
    match v {
        XtVerdict::Accept => Ok(()),
        XtVerdict::Drop | XtVerdict::Reject => Err(EPERM),
    }
}

pub fn eval_pkt_v6(
    ns: &NetNs,
    hook: usize,
    src: u128,
    dst: u128,
    nh: u8,
    tclass: u8,
    is_frag: bool,
    l4: &[u8],
    pkt_len: usize,
    in_if: &str,
    out_if: &str,
    fwmark: &mut u32,
    uid: u32,
    gid: u32,
    has_owner: bool,
    xfrm_sec_path: bool,
    xfrm_bundle: bool,
) -> Result<(), i32> {
    if !XTABLES_ACTIVE.load_relaxed() {
        return Ok(());
    }
    let mut xm = build_meta_v6_parts(
        src, dst, nh, tclass, is_frag, l4, pkt_len as u64,
        in_if, out_if, *fwmark, uid, gid, has_owner, xfrm_sec_path, xfrm_bundle,
    );
    let v = eval_hook_v6(ns, hook, &mut xm);
    *fwmark = xm.fwmark;
    match v {
        XtVerdict::Accept => Ok(()),
        XtVerdict::Drop | XtVerdict::Reject => Err(EPERM),
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for XtNsTables {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

} // verus!
