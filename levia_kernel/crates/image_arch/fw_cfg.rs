// SPDX-License-Identifier: Apache-2.0 OR MIT
//! QEMU fw_cfg MMIO driver and `/sys/firmware/qemu_fw_cfg` exposure.
//! Compare drivers/firmware/qemu_fw_cfg.c.
extern crate alloc;
use crate::console::KLine;
use crate::sysreg::{mmio_read8, mmio_write16};
use alloc::string::String;
use alloc::vec::Vec;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::synthfs::SynthFs;
use vfs::vops::{bytes_slice_to_utf8_string, push_dec_u64};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const QEMU_FW_CFG_PA: u64 = 0x0902_0000;
pub const QEMU_FW_CFG_SIZE: u64 = 0x18;

const FW_CFG_SIGNATURE: u16 = 0x0000;
const FW_CFG_ID: u16 = 0x0001;
const FW_CFG_FILE_DIR: u16 = 0x0019;
pub const FW_CFG_CTRL_OFF: u64 = 8;
pub const FW_CFG_MAX_ENTRIES: usize = 256;
pub const FW_CFG_DIR_ENTRY_BYTES: usize = 64;
pub const FW_CFG_NAME_OFFSET: usize = 8;
pub const FW_CFG_NAME_MAX: usize = 56;
pub const FW_CFG_MAX_READ: usize = 1 << 20;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DirEntryMeta {
    pub size: u32,
    pub select: u16,
    pub name_len: usize,
}

pub open spec fn spec_be16(b: Seq<u8>, off: int) -> u16 {
    (((b[off] as u16) << 8u16) | (b[off + 1] as u16)) as u16
}

pub open spec fn spec_be32(b: Seq<u8>, off: int) -> u32 {
    (((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32)) as u32
}

pub open spec fn spec_le32(b: Seq<u8>, off: int) -> u32 {
    ((b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)) as u32
}

pub open spec fn spec_is_qemu_sig(b: Seq<u8>) -> bool {
    b.len() == 4
        && b[0] == b'Q'
        && b[1] == b'E'
        && b[2] == b'M'
        && b[3] == b'U'
}

pub const fn read_be16(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b@.len(),
    ensures
        res == spec_be16(b@, off as int),
{
    ((b[off] as u16) << 8u16) | (b[off + 1] as u16)
}

pub const fn read_be32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_be32(b@, off as int),
{
    ((b[off] as u32) << 24u32)
        | ((b[off + 1] as u32) << 16u32)
        | ((b[off + 2] as u32) << 8u32)
        | (b[off + 3] as u32)
}

pub const fn read_le32(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b@.len(),
    ensures
        res == spec_le32(b@, off as int),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

pub const fn selector_be_bytes(sel: u16) -> (b: [u8; 2])
    ensures
        spec_be16(b@, 0) == sel,
{
    #[verifier::truncate]
    let hi = (sel >> 8u16) as u8;
    #[verifier::truncate]
    let lo = (sel & 0xffu16) as u8;
    let b = [hi, lo];
    proof {
        assert(((((sel >> 8u16) as u8) as u16) << 8u16) | (((sel & 0xffu16) as u8) as u16) == sel)
            by (bit_vector);
    }
    b
}

pub const fn selector_swap_u16(sel: u16) -> (res: u16)
    ensures
        (res & 0xffu16) == (sel >> 8u16),
        (res >> 8u16) == (sel & 0xffu16),
        ((((res & 0xffu16) << 8u16) | (res >> 8u16)) as u16) == sel,
{
    let res = ((sel & 0xffu16) << 8u16) | (sel >> 8u16);
    proof {
        assert(
            (res & 0xffu16) == (sel >> 8u16)
                && (res >> 8u16) == (sel & 0xffu16)
                && ((((res & 0xffu16) << 8u16) | (res >> 8u16)) as u16) == sel
        ) by (bit_vector)
            requires res == (((sel & 0xffu16) << 8u16) | (sel >> 8u16));
    }
    res
}

pub fn is_qemu_signature(sig: &[u8]) -> (ok: bool)
    ensures
        ok == spec_is_qemu_sig(sig@),
{
    sig.len() == 4
        && sig[0] == b'Q'
        && sig[1] == b'E'
        && sig[2] == b'M'
        && sig[3] == b'U'
}

pub const fn probe_map_size(sz: u64) -> (msz: u64)
    ensures
        msz >= QEMU_FW_CFG_SIZE,
        msz >= sz,
{
    if sz > QEMU_FW_CFG_SIZE { sz } else { QEMU_FW_CFG_SIZE }
}

pub const fn ctrl_addr(base: u64) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (base as int) + (FW_CFG_CTRL_OFF as int) <= (u64::MAX as int),
        res.is_some() ==> res.unwrap() == base + FW_CFG_CTRL_OFF,
{
    base.checked_add(FW_CFG_CTRL_OFF)
}

pub fn clamp_dir_count(raw_be: &[u8]) -> (cnt: usize)
    requires
        raw_be@.len() >= 4,
    ensures
        cnt <= FW_CFG_MAX_ENTRIES,
        (spec_be32(raw_be@, 0) as usize) <= FW_CFG_MAX_ENTRIES
            ==> cnt == (spec_be32(raw_be@, 0) as usize),
        (spec_be32(raw_be@, 0) as usize) > FW_CFG_MAX_ENTRIES
            ==> cnt == FW_CFG_MAX_ENTRIES,
{
    let raw_cnt = read_be32(raw_be, 0) as usize;
    if raw_cnt > FW_CFG_MAX_ENTRIES {
        FW_CFG_MAX_ENTRIES
    } else {
        raw_cnt
    }
}

pub const fn clamp_read_len(size: u32) -> (len: usize)
    ensures
        len <= FW_CFG_MAX_READ,
        len <= size as usize,
{
    let s = size as usize;
    if s > FW_CFG_MAX_READ { FW_CFG_MAX_READ } else { s }
}

pub fn parse_dir_entry(raw: &[u8]) -> (res: Option<DirEntryMeta>)
    ensures
        raw@.len() < FW_CFG_DIR_ENTRY_BYTES <==> res.is_none(),
        res.is_some() ==> res.unwrap().size == spec_be32(raw@, 0),
        res.is_some() ==> res.unwrap().select == spec_be16(raw@, 4),
        res.is_some() ==> res.unwrap().name_len <= FW_CFG_NAME_MAX,
        res.is_some() ==> FW_CFG_NAME_OFFSET + res.unwrap().name_len <= raw@.len(),
        res.is_some() ==> (forall|k: int|
            (FW_CFG_NAME_OFFSET as int) <= k < (FW_CFG_NAME_OFFSET as int) + (res.unwrap().name_len as int)
                ==> #[trigger] raw@[k] != 0u8),
        res.is_some() ==> (res.unwrap().name_len < FW_CFG_NAME_MAX
            ==> raw@[(FW_CFG_NAME_OFFSET as int) + (res.unwrap().name_len as int)] == 0u8),
{
    if raw.len() < FW_CFG_DIR_ENTRY_BYTES {
        return None;
    }
    let size = read_be32(raw, 0);
    let select = read_be16(raw, 4);
    let mut name_len: usize = 0;
    while name_len < FW_CFG_NAME_MAX
        invariant
            0 <= name_len <= FW_CFG_NAME_MAX,
            FW_CFG_DIR_ENTRY_BYTES <= raw@.len(),
            FW_CFG_NAME_OFFSET + FW_CFG_NAME_MAX == FW_CFG_DIR_ENTRY_BYTES,
            size == spec_be32(raw@, 0),
            select == spec_be16(raw@, 4),
            forall|k: int|
                (FW_CFG_NAME_OFFSET as int) <= k < (FW_CFG_NAME_OFFSET as int) + (name_len as int)
                    ==> #[trigger] raw@[k] != 0u8,
        decreases FW_CFG_NAME_MAX - name_len,
    {
        if raw[FW_CFG_NAME_OFFSET + name_len] == 0 {
            return Some(DirEntryMeta { size, select, name_len });
        }
        name_len += 1;
    }
    Some(DirEntryMeta { size, select, name_len })
}

pub fn trim_leading_slashes_idx(b: &[u8]) -> (idx: usize)
    ensures
        idx <= b@.len(),
        forall|k: int| 0 <= k < idx ==> #[trigger] b@[k] == b'/',
        idx < b@.len() ==> b@[idx as int] != b'/',
{
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len(),
            forall|k: int| 0 <= k < i ==> #[trigger] b@[k] == b'/',
        decreases b@.len() - i,
    {
        if b[i] != b'/' {
            return i;
        }
        i += 1;
    }
    i
}

#[derive(Clone)]
pub struct Entry {
    pub size: u32,
    pub select: u16,
    pub name: String,
}

struct State {
    base: u64,
    rev: u32,
    entries: Vec<Entry>,
}

exec static FW_CFG_CLASS: LockClass = LockClass::new("fw_cfg");
exec static FW_CFG: SpinLock<Option<State>> = SpinLock::new(&FW_CFG_CLASS, None);

fn read_sel_bytes(base: u64, ctrl: u64, sel: u16, len: usize) -> (out: Vec<u8>)
    ensures
        out@.len() == len,
{
    mmio_write16(ctrl, selector_swap_u16(sel));
    let mut out = Vec::with_capacity(len);
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            out@.len() == i,
        decreases len - i,
    {
        out.push(mmio_read8(base));
        i += 1;
    }
    out
}

fn bytes_to_lossy_string(b: &[u8]) -> String {
    if let Ok(s) = bytes_slice_to_utf8_string(b) {
        return s;
    }
    let mut out = String::new();
    let n = b.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == b@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let c = b[i];
        if c < 0x80u8 {
            out.push(c as char);
        } else {
            out.push('?');
        }
        i += 1;
    }
    out
}

fn clone_entries(src: &Vec<Entry>) -> Vec<Entry> {
    let mut out: Vec<Entry> = Vec::new();
    let n = src.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == src@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let e = &src[i];
        out.push(Entry {
            size: e.size,
            select: e.select,
            name: e.name.clone(),
        });
        i += 1;
    }
    out
}

fn join_path(a: &str, b: &str) -> String {
    let mut s = String::new();
    s.push_str(a);
    s.push('/');
    s.push_str(b);
    s
}

fn u64_line(v: u64) -> String {
    let mut s = String::new();
    push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

fn str_line(val: &str) -> String {
    let mut s = String::new();
    s.push_str(val);
    s.push('\n');
    s
}

pub fn is_probed() -> bool {
    FW_CFG.lock_irqsave().is_some()
}

pub fn probe(pa: u64, sz: u64) -> bool {
    if is_probed() {
        return true;
    }
    let base = match crate::highmap::ioremap(pa, probe_map_size(sz)) {
        Some(v) => v,
        None => return false,
    };
    let ctrl = match ctrl_addr(base) {
        Some(v) => v,
        None => return false,
    };
    let sig = read_sel_bytes(base, ctrl, FW_CFG_SIGNATURE, 4);
    if !is_qemu_signature(sig.as_slice()) {
        return false;
    }
    let id_b = read_sel_bytes(base, ctrl, FW_CFG_ID, 4);
    let rev = if id_b.len() >= 4 { read_le32(id_b.as_slice(), 0) } else { 0 };
    mmio_write16(ctrl, selector_swap_u16(FW_CFG_FILE_DIR));
    let mut cnt_b = [0u8; 4];
    let mut ci: usize = 0;
    while ci < 4
        invariant
            0 <= ci <= 4,
        decreases 4 - ci,
    {
        cnt_b[ci] = mmio_read8(base);
        ci += 1;
    }
    let count = clamp_dir_count(&cnt_b);
    let mut entries = Vec::with_capacity(count);
    let mut ei: usize = 0;
    while ei < count
        invariant
            0 <= ei <= count,
        decreases count - ei,
    {
        let mut raw = [0u8; FW_CFG_DIR_ENTRY_BYTES];
        let mut bi: usize = 0;
        while bi < FW_CFG_DIR_ENTRY_BYTES
            invariant
                0 <= bi <= FW_CFG_DIR_ENTRY_BYTES,
            decreases FW_CFG_DIR_ENTRY_BYTES - bi,
        {
            raw[bi] = mmio_read8(base);
            bi += 1;
        }
        if let Some(meta) = parse_dir_entry(&raw) {
            if meta.name_len > 0 {
                let name = bytes_to_lossy_string(
                    &raw[FW_CFG_NAME_OFFSET..FW_CFG_NAME_OFFSET + meta.name_len],
                );
                entries.push(Entry {
                    size: meta.size,
                    select: meta.select,
                    name,
                });
            }
        }
        ei += 1;
    }
    let nentries = entries.len();
    {
        let mut g = FW_CFG.lock_irqsave();
        if g.is_some() {
            return true;
        }
        *g = Some(State { base, rev, entries });
    }
    let mut kl = KLine::new();
    kl.push_str("fw_cfg: MMIO at ");
    kl.push_hex_u64(pa);
    kl.push_str(", rev ");
    kl.push_dec_u64(rev as u64);
    kl.push_str(", ");
    kl.push_dec_u64(nentries as u64);
    kl.push_str(" entries");
    kl.print_line();
    true
}

pub fn init(fdt: &dt::Fdt) {
    let n = match fdt.find_compatible("qemu,fw-cfg-mmio") {
        Some(v) => v,
        None => return,
    };
    let (pa, sz) = match fdt.reg(n, 0) {
        Some(v) => v,
        None => return,
    };
    let _ = probe(pa, sz);
}

pub fn read_entry(sel: u16, size: u32) -> Vec<u8> {
    let g = FW_CFG.lock_irqsave();
    let st = match g.as_ref() {
        Some(v) => v,
        None => return Vec::new(),
    };
    let ctrl = match ctrl_addr(st.base) {
        Some(v) => v,
        None => return Vec::new(),
    };
    let len = clamp_read_len(size);
    mmio_write16(ctrl, selector_swap_u16(sel));
    let mut out = Vec::with_capacity(len);
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            out@.len() == i,
        decreases len - i,
    {
        out.push(mmio_read8(st.base));
        i += 1;
    }
    out
}

pub fn populate_sysfs(sys: &SynthFs) {
    let (rev, entries) = {
        let g = FW_CFG.lock_irqsave();
        let st = match g.as_ref() {
            Some(v) => v,
            None => return,
        };
        (st.rev, clone_entries(&st.entries))
    };
    sys.text("firmware/qemu_fw_cfg/rev", move || u64_line(rev as u64));
    let n = entries.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == entries@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let e = &entries[i];
        let sel = e.select;
        let size = e.size;
        let mut sel_str = String::new();
        push_dec_u64(&mut sel_str, sel as u64);

        let mut pass: usize = 0;
        while pass < 2
            invariant
                0 <= pass <= 2,
            decreases 2 - pass,
        {
            let prefix = if pass == 0 {
                "firmware/qemu_fw_cfg/by_key"
            } else {
                "firmware/qemu_fw_cfg/by_select"
            };
            let by_sel = join_path(prefix, sel_str.as_str());
            let n1 = e.name.clone();
            sys.text(join_path(by_sel.as_str(), "name").as_str(), move || str_line(n1.as_str()));
            sys.text(join_path(by_sel.as_str(), "size").as_str(), move || u64_line(size as u64));
            sys.text(join_path(by_sel.as_str(), "key").as_str(), move || u64_line(sel as u64));
            sys.sized_file(
                join_path(by_sel.as_str(), "raw").as_str(),
                0o444,
                size as u64,
                move || read_entry(sel, size),
            );
            pass += 1;
        }

        let nb = e.name.as_str().as_bytes();
        let skip = trim_leading_slashes_idx(nb);
        if skip < nb.len() {
            let clean = bytes_to_lossy_string(&nb[skip..]);
            let by_name = join_path("firmware/qemu_fw_cfg/by_name", clean.as_str());
            sys.text(join_path(by_name.as_str(), "size").as_str(), move || u64_line(size as u64));
            sys.text(join_path(by_name.as_str(), "key").as_str(), move || u64_line(sel as u64));
            sys.sized_file(
                join_path(by_name.as_str(), "raw").as_str(),
                0o444,
                size as u64,
                move || read_entry(sel, size),
            );
        }
        i += 1;
    }
}

} // verus!
