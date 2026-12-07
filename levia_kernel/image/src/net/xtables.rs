// SPDX-License-Identifier: Apache-2.0
//! Per-NetNs legacy `ip_tables` (`SOL_IP`) and `ip6_tables` (`SOL_IPV6`) sockopt state.
extern crate alloc;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use image_net::sock::ENOPROTOOPT;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use super::iface::NetNs;

verus! {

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
const XT_EXT_NAME_LEN: usize = 29;
const XT_STD_TARGET_LEN: usize = 40;
const XT_ERR_TARGET_LEN: usize = 64;
const IPT_ENTRY_HDR_LEN: usize = 112;
const IP6T_ENTRY_HDR_LEN: usize = 168;
const XT_VERDICT_ACCEPT: u32 = 0xffff_fffe_u32; // -NF_ACCEPT - 1

pub struct XtTable {
    pub valid_hooks: u32,
    pub hook_entry: [u32; 5],
    pub underflow: [u32; 5],
    pub num_entries: u32,
    pub entries: Vec<u8>,
}

pub struct XtNsTables {
    pub v4: BTreeMap<String, XtTable>,
    pub v6: BTreeMap<String, XtTable>,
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
        XtNsTables { v4, v6 }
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
        XT_SO_GET_REVISION_MATCH | XT_SO_GET_REVISION_TARGET => {
            if is_v6 {
                return Err(ENOPROTOOPT);
            }
            if input.len() < 30 {
                return Err(EINVAL);
            }
            let _ext = parse_cstr_name(input, XT_EXT_NAME_LEN)?;
            Ok(vfs::vops::vec_from_slice(input))
        }
        XT6_SO_GET_REVISION_MATCH | XT6_SO_GET_REVISION_TARGET => {
            if !is_v6 {
                return Err(ENOPROTOOPT);
            }
            if input.len() < 30 {
                return Err(EINVAL);
            }
            let _ext = parse_cstr_name(input, XT_EXT_NAME_LEN)?;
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
            t.hook_entry = hook_entry;
            t.underflow = underflow;
            t.num_entries = num_entries;
            t.entries = new_entries;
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
            let Some(ref tables) = *g else {
                return Err(ENOENT);
            };
            let map = if is_v6 { &tables.v6 } else { &tables.v4 };
            if !map.contains_key(&name) {
                return Err(ENOENT);
            }
            Ok(())
        }
        _ => Err(ENOPROTOOPT),
    }
}

} // verus!
