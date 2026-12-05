// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure-Rust Verus-verified ACPI AML bytecode interpreter, _CRS/_PRT decoders,
//! and static PPTT / IORT table parsers for ARM64 UEFI/ACPI discovery.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use alloc::vec::Vec;

verus! {

pub const AML_MAX_DEPTH: usize = 32;
pub const AML_MAX_METHODS_OPS: usize = 4096;
pub const AML_MAX_LOOP_ITERS: usize = 256;
pub const AML_MAX_TABLE_LEN: usize = 0x1000_0000;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AmlMmio {
    pub base: u64,
    pub len: u64,
    pub rw: bool,
    pub cacheable: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AmlIo {
    pub cpu_base: u64,
    pub pci_base: u64,
    pub len: u64,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AmlBusRange {
    pub start: u16,
    pub end: u16,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AmlIrq {
    pub gsi: u32,
    pub level_triggered: bool,
    pub active_low: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AmlPrtEntry {
    pub slot: u8,
    pub pin: u8,
    pub gsi: u32,
    pub link_path: [u8; 64],
    pub link_len: u8,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PpttCpu {
    pub acpi_id: u32,
    pub package_id: u32,
    pub cluster_id: u32,
    pub core_id: u32,
    pub thread_id: u32,
    pub is_thread: bool,
    pub cache_count: u8,
    pub cache_ids: [u32; 4],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PpttCache {
    pub offset: u32,
    pub cache_id: u32,
    pub size: u32,
    pub sets: u32,
    pub ways: u8,
    pub line_size: u16,
    pub attributes: u8,
    pub next_level_off: u32,
}

pub struct PpttInfo {
    pub cpus: Vec<PpttCpu>,
    pub caches: Vec<PpttCache>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IortMapping {
    pub input_base: u32,
    pub id_count: u32,
    pub output_base: u32,
    pub output_ref: u32,
    pub flags: u32,
}

pub struct IortNode {
    pub kind: u8,
    pub offset: u32,
    pub identifier: u32,
    pub base_addr: u64,
    pub pci_seg: u32,
    pub its_ids: Vec<u32>,
    pub mappings: Vec<IortMapping>,
}

pub struct IortInfo {
    pub nodes: Vec<IortNode>,
}

pub enum AmlObj {
    Unit,
    Int(u64),
    Str(Vec<u8>),
    Buf(Vec<u8>),
    Pkg(Vec<AmlObj>),
    NameRef(Vec<u8>),
    FieldRef { buf_name: Vec<u8>, byte_off: usize, width_bits: u8 },
}

pub struct AmlNameEntry {
    pub path: Vec<u8>,
    pub value: AmlObj,
}

pub struct AmlMethod {
    pub path: Vec<u8>,
    pub flags: u8,
    pub block_idx: usize,
    pub start: usize,
    pub end: usize,
}

pub struct AmlNotify {
    pub target: Vec<u8>,
    pub code: u8,
}

pub struct AmlDevice {
    pub path: Vec<u8>,
    pub hid: Vec<u8>,
    pub cids: Vec<Vec<u8>>,
    pub uid: u64,
    pub has_uid: bool,
    pub sta: u32,
    pub has_sta: bool,
    pub adr: u64,
    pub has_adr: bool,
    pub bbn: u8,
    pub has_bbn: bool,
    pub seg: u16,
    pub has_seg: bool,
    pub mmios: Vec<AmlMmio>,
    pub ios: Vec<AmlIo>,
    pub bus_ranges: Vec<AmlBusRange>,
    pub irqs: Vec<AmlIrq>,
    pub prt: Vec<AmlPrtEntry>,
    pub dsd_compat: Vec<u8>,
}

pub struct AmlNamespace {
    pub int_width_bytes: u8,
    pub blocks: Vec<Vec<u8>>,
    pub devices: Vec<AmlDevice>,
    pub names: Vec<AmlNameEntry>,
    pub methods: Vec<AmlMethod>,
    pub notifies: Vec<AmlNotify>,
}

pub struct AcpiPlatformInfo {
    pub pl031: Option<(u64, u64, u32)>,
    pub fw_cfg: Option<(u64, u64)>,
    pub pl011: Option<(u64, u64, u32)>,
    pub pci_mmio32: Option<(u64, u64)>,
    pub pci_mmio64: Option<(u64, u64)>,
    pub pci_io: Option<(u64, u64, u64)>,
    pub pci_bus_range: Option<(u16, u16)>,
    pub pci_prt: Vec<AmlPrtEntry>,
    pub ged_irq: Option<u32>,
    pub has_power_button: bool,
}

pub fn clone_bytes(src: &Vec<u8>) -> (out: Vec<u8>)
    ensures out@ == src@,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src.len(),
            out@.len() == i,
            forall|k: int| 0 <= k < i ==> out@[k] == src@[k],
        decreases src.len() - i,
    {
        out.push(src[i]);
        i = i + 1;
    }
    out
}

pub fn clone_slice(src: &[u8], start: usize, end: usize) -> (out: Vec<u8>)
    requires start <= end, end <= src.len(),
    ensures out@.len() == end - start,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = start;
    while i < end
        invariant
            start <= i <= end <= src.len(),
            out@.len() == i - start,
        decreases end - i,
    {
        out.push(src[i]);
        i = i + 1;
    }
    out
}

pub fn bytes_eq(a: &Vec<u8>, b: &[u8]) -> (eq: bool)
    ensures eq <==> (a@.len() == b@.len() && forall|i: int| 0 <= i < a@.len() ==> a@[i] == b@[i]),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    true
}

pub fn bytes_vec_eq(a: &Vec<u8>, b: &Vec<u8>) -> (eq: bool)
    ensures eq <==> a@ == b@,
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a.len(),
            a@.len() == b@.len(),
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i = i + 1;
    }
    let ghost ok = a@ =~= b@;
    assert(ok);
    true
}

pub fn le16(b: &[u8], off: usize) -> (v: u16)
    requires off <= b.len(), b.len() - off >= 2,
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub fn le32(b: &[u8], off: usize) -> (v: u32)
    requires off <= b.len(), b.len() - off >= 4,
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub fn le64(b: &[u8], off: usize) -> (v: u64)
    requires off <= b.len(), b.len() - off >= 8,
{
    let lo = le32(b, off) as u64;
    let hi = le32(b, off + 4) as u64;
    lo | (hi << 32)
}

fn hex_nibble(n: u8) -> (c: u8) {
    let x = n % 16;
    if x < 10 { (b'0' + x) as u8 } else { (b'A' + (x - 10)) as u8 }
}

/// Decode ACPI 32-bit compressed EISA ID (stored as AML DWord integer) into 7-char ASCII.
pub fn decode_eisa_id(v: u32) -> (out: Vec<u8>)
    ensures out@.len() == 7,
{
    let b0 = (v % 256) as u8;
    let b1 = ((v >> 8) % 256) as u8;
    let b2 = ((v >> 16) % 256) as u8;
    let b3 = ((v >> 24) % 256) as u8;
    let c1 = (((b0 >> 2) % 32) + 0x40u8) as u8;
    let c2 = (((b0 % 4) * 8 + ((b1 >> 5) % 8)) + 0x40u8) as u8;
    let c3 = ((b1 % 32) + 0x40u8) as u8;
    let mut out: Vec<u8> = Vec::with_capacity(7);
    out.push(c1);
    out.push(c2);
    out.push(c3);
    out.push(hex_nibble(b2 >> 4));
    out.push(hex_nibble(b2));
    out.push(hex_nibble(b3 >> 4));
    out.push(hex_nibble(b3));
    out
}

pub fn clone_obj(o: &AmlObj, fuel: usize) -> (out: AmlObj)
    decreases fuel,
{
    if fuel == 0 {
        return AmlObj::Unit;
    }
    let sf = fuel - 1;
    match o {
        AmlObj::Unit => AmlObj::Unit,
        AmlObj::Int(v) => AmlObj::Int(*v),
        AmlObj::Str(s) => AmlObj::Str(clone_bytes(s)),
        AmlObj::Buf(b) => AmlObj::Buf(clone_bytes(b)),
        AmlObj::NameRef(p) => AmlObj::NameRef(clone_bytes(p)),
        AmlObj::FieldRef { buf_name, byte_off, width_bits } => AmlObj::FieldRef {
            buf_name: clone_bytes(buf_name),
            byte_off: *byte_off,
            width_bits: *width_bits,
        },
        AmlObj::Pkg(items) => {
            let mut v: Vec<AmlObj> = Vec::new();
            let mut i: usize = 0;
            while i < items.len()
                invariant 0 <= i <= items.len(), sf < fuel,
                decreases items.len() - i,
            {
                v.push(clone_obj(&items[i], sf));
                i = i + 1;
            }
            AmlObj::Pkg(v)
        }
    }
}

pub fn obj_to_int(o: &AmlObj) -> Option<u64> {
    match o {
        AmlObj::Int(v) => Some(*v),
        AmlObj::Buf(b) => {
            if b.len() >= 8 { Some(le64(b.as_slice(), 0)) }
            else if b.len() >= 4 { Some(le32(b.as_slice(), 0) as u64) }
            else if b.len() >= 2 { Some(le16(b.as_slice(), 0) as u64) }
            else if b.len() == 1 { Some(b[0] as u64) }
            else { Some(0) }
        }
        _ => None,
    }
}

fn is_name_char(b: u8) -> bool {
    (b >= b'A' && b <= b'Z') || (b >= b'0' && b <= b'9') || b == b'_'
}

fn is_name_lead(b: u8) -> bool {
    (b >= b'A' && b <= b'Z') || b == b'_' || b == b'\\' || b == b'^' || b == 0x2e || b == 0x2f || b == 0x00
}

/// Decode AML PkgLength (ACPI 6.x section 20.2.4) bounded within `[pos, limit)`.
/// Returns `(pkg_end, body_start)` where `pos < body_start <= pkg_end <= limit`.
pub fn parse_pkg_length(code: &[u8], pos: usize, limit: usize) -> (res: Option<(usize, usize)>)
    requires limit <= code.len(), limit <= AML_MAX_TABLE_LEN,
    ensures match res {
        Some((end, next)) => pos < next && next <= end && end <= limit,
        None => true,
    },
{
    if pos >= limit {
        return None;
    }
    let rem = limit - pos;
    let b0 = code[pos];
    let byte_count = (b0 >> 6) & 0x03;
    if byte_count == 0 {
        let len = (b0 & 0x3f) as usize;
        if len < 1 || len > rem {
            return None;
        }
        return Some((pos + len, pos + 1));
    }
    let hdr = 1usize + (byte_count as usize);
    if byte_count > 3 || hdr > rem {
        return None;
    }
    let lo = (b0 & 0x0f) as usize;
    let b1 = code[pos + 1] as usize;
    let mut len: usize = lo + b1 * 16usize;
    if byte_count >= 2 {
        let b2 = code[pos + 2] as usize;
        len = len + b2 * 4096usize;
    }
    if byte_count == 3 {
        let b3 = code[pos + 3] as usize;
        len = len + b3 * 1048576usize;
    }
    if len < hdr || len > rem {
        return None;
    }
    Some((pos + len, pos + hdr))
}

/// Parse an AML NameString (ACPI 20.2.2) and resolve it relative to `scope`.
pub fn parse_name_string(
    code: &[u8],
    pos: usize,
    limit: usize,
    scope: &Vec<u8>,
) -> (res: Option<(Vec<u8>, usize)>)
    requires limit <= code.len(), limit <= AML_MAX_TABLE_LEN,
    ensures match res {
        Some((_, next)) => pos < next && next <= limit,
        None => true,
    },
{
    if pos >= limit {
        return None;
    }
    let mut cur = pos;
    let mut abs = false;
    let mut up_count: usize = 0;
    if code[cur] == b'\\' {
        abs = true;
        cur = cur + 1;
    } else {
        while cur < limit && code[cur] == b'^' && up_count < 64
            invariant pos <= cur <= limit <= code.len(), up_count <= 64,
            decreases limit - cur,
        {
            up_count = up_count + 1;
            cur = cur + 1;
        }
    }

    let mut segs: Vec<[u8; 4]> = Vec::new();
    if cur < limit && code[cur] == 0x00 {
        cur = cur + 1;
    } else if cur < limit && code[cur] == 0x2e {
        if limit - cur < 9 {
            return None;
        }
        segs.push([code[cur + 1], code[cur + 2], code[cur + 3], code[cur + 4]]);
        segs.push([code[cur + 5], code[cur + 6], code[cur + 7], code[cur + 8]]);
        cur = cur + 9;
    } else if cur < limit && code[cur] == 0x2f {
        if limit - cur < 2 {
            return None;
        }
        let n = code[cur + 1] as usize;
        cur = cur + 2;
        if n == 0 || n > 64 || limit - cur < n * 4usize {
            return None;
        }
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n <= 64,
                pos <= cur <= limit <= code.len(),
                limit - cur >= (n - k) * 4usize,
            decreases n - k,
        {
            segs.push([code[cur], code[cur + 1], code[cur + 2], code[cur + 3]]);
            cur = cur + 4;
            k = k + 1;
        }
    } else if limit - cur >= 4 && is_name_char(code[cur]) {
        segs.push([code[cur], code[cur + 1], code[cur + 2], code[cur + 3]]);
        cur = cur + 4;
    } else if abs || up_count > 0 {
        // Bare `\` or `^`
    } else {
        return None;
    }

    let full = normalize_path(scope, abs, up_count, &segs);
    if cur <= pos || cur > limit {
        return None;
    }
    Some((full, cur))
}

fn normalize_path(scope: &Vec<u8>, abs: bool, up_count: usize, tail_segs: &Vec<[u8; 4]>) -> Vec<u8> {
    let mut base_segs: Vec<[u8; 4]> = Vec::new();
    if !abs {
        let mut i: usize = 0;
        if scope.len() > 0 && scope[0] == b'\\' {
            i = 1;
        }
        while i <= scope.len() && scope.len() - i >= 4
            invariant 0 <= i <= scope.len(),
            decreases scope.len() - i,
        {
            base_segs.push([scope[i], scope[i + 1], scope[i + 2], scope[i + 3]]);
            i = i + 4;
            if i < scope.len() && scope[i] == b'.' {
                i = i + 1;
            }
        }
        let mut pops: usize = 0;
        while pops < up_count && base_segs.len() > 0
            invariant pops <= up_count,
            decreases up_count - pops,
        {
            let _ = base_segs.pop();
            pops = pops + 1;
        }
    }
    let mut ti: usize = 0;
    while ti < tail_segs.len()
        invariant 0 <= ti <= tail_segs.len(),
        decreases tail_segs.len() - ti,
    {
        base_segs.push(tail_segs[ti]);
        ti = ti + 1;
    }
    let mut out: Vec<u8> = Vec::new();
    out.push(b'\\');
    let mut si: usize = 0;
    while si < base_segs.len()
        invariant 0 <= si <= base_segs.len(),
        decreases base_segs.len() - si,
    {
        if si > 0 {
            out.push(b'.');
        }
        let s = base_segs[si];
        out.push(s[0]);
        out.push(s[1]);
        out.push(s[2]);
        out.push(s[3]);
        si = si + 1;
    }
    out
}

pub fn child_path(scope: &Vec<u8>, seg: &[u8; 4]) -> Vec<u8> {
    let mut out = clone_bytes(scope);
    if out.len() == 0 {
        out.push(b'\\');
    } else if out.len() > 1 {
        out.push(b'.');
    }
    out.push(seg[0]);
    out.push(seg[1]);
    out.push(seg[2]);
    out.push(seg[3]);
    out
}

pub fn parent_path(path: &Vec<u8>) -> Vec<u8> {
    if path.len() <= 5 {
        let mut r: Vec<u8> = Vec::new();
        r.push(b'\\');
        return r;
    }
    let mut last_dot: usize = 0;
    let mut found_dot = false;
    let mut i: usize = 0;
    while i < path.len()
        invariant
            0 <= i <= path.len(),
            last_dot < path.len(),
        decreases path.len() - i,
    {
        if path[i] == b'.' {
            last_dot = i;
            found_dot = true;
        }
        i = i + 1;
    }
    if found_dot {
        clone_slice(path.as_slice(), 0, last_dot)
    } else {
        let mut r: Vec<u8> = Vec::new();
        r.push(b'\\');
        r
    }
}

fn find_name_idx(names: &Vec<AmlNameEntry>, path: &Vec<u8>) -> (res: Option<usize>)
    ensures match res { Some(i) => i < names.len(), None => true },
{
    let mut i: usize = 0;
    while i < names.len()
        invariant 0 <= i <= names.len(),
        decreases names.len() - i,
    {
        if bytes_vec_eq(&names[i].path, path) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

fn set_name(ns: &mut AmlNamespace, path: Vec<u8>, val: AmlObj)
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() == old(ns).devices.len(),
        final(ns).methods.len() == old(ns).methods.len(),
{
    if let Some(idx) = find_name_idx(&ns.names, &path) {
        ns.names[idx].value = val;
    } else {
        ns.names.push(AmlNameEntry { path, value: val });
    }
}

fn find_method_idx(methods: &Vec<AmlMethod>, path: &Vec<u8>) -> (res: Option<usize>)
    ensures match res { Some(i) => i < methods.len(), None => true },
{
    let mut i: usize = 0;
    while i < methods.len()
        invariant 0 <= i <= methods.len(),
        decreases methods.len() - i,
    {
        if bytes_vec_eq(&methods[i].path, path) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

fn ensure_device(ns: &mut AmlNamespace, path: &Vec<u8>) -> (idx: usize)
    ensures
        idx < final(ns).devices.len(),
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
        final(ns).methods.len() == old(ns).methods.len(),
{
    let mut i: usize = 0;
    while i < ns.devices.len()
        invariant 0 <= i <= ns.devices.len(),
        decreases ns.devices.len() - i,
    {
        if bytes_vec_eq(&ns.devices[i].path, path) {
            return i;
        }
        i = i + 1;
    }
    let idx = ns.devices.len();
    ns.devices.push(AmlDevice {
        path: clone_bytes(path),
        hid: Vec::new(),
        cids: Vec::new(),
        uid: 0,
        has_uid: false,
        sta: 0x0f,
        has_sta: false,
        adr: 0,
        has_adr: false,
        bbn: 0,
        has_bbn: false,
        seg: 0,
        has_seg: false,
        mmios: Vec::new(),
        ios: Vec::new(),
        bus_ranges: Vec::new(),
        irqs: Vec::new(),
        prt: Vec::new(),
        dsd_compat: Vec::new(),
    });
    idx
}

fn find_device_idx(devices: &Vec<AmlDevice>, path: &Vec<u8>) -> (res: Option<usize>)
    ensures match res { Some(i) => i < devices.len(), None => true },
{
    let mut i: usize = 0;
    while i < devices.len()
        invariant 0 <= i <= devices.len(),
        decreases devices.len() - i,
    {
        if bytes_vec_eq(&devices[i].path, path) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

struct ExecCtx {
    locals: [AmlObj; 8],
    args: [AmlObj; 7],
    returned: bool,
    ret_val: AmlObj,
    broke: bool,
    continued: bool,
    steps: usize,
}

fn empty_exec_ctx(args_in: &[AmlObj]) -> ExecCtx {
    let mut ctx = ExecCtx {
        locals: [
            AmlObj::Unit, AmlObj::Unit, AmlObj::Unit, AmlObj::Unit,
            AmlObj::Unit, AmlObj::Unit, AmlObj::Unit, AmlObj::Unit,
        ],
        args: [
            AmlObj::Unit, AmlObj::Unit, AmlObj::Unit, AmlObj::Unit,
            AmlObj::Unit, AmlObj::Unit, AmlObj::Unit,
        ],
        returned: false,
        ret_val: AmlObj::Unit,
        broke: false,
        continued: false,
        steps: 0,
    };
    let mut i: usize = 0;
    while i < args_in.len() && i < 7
        invariant 0 <= i <= 7,
        decreases 7 - i,
    {
        ctx.args[i] = clone_obj(&args_in[i], 8);
        i = i + 1;
    }
    ctx
}

fn ones_val(int_width_bytes: u8) -> u64 {
    if int_width_bytes >= 8 { u64::MAX } else { 0xffff_ffffu64 }
}

fn eval_term_arg(
    ns: &mut AmlNamespace,
    ctx: &mut ExecCtx,
    scope: &Vec<u8>,
    block_idx: usize,
    pos: usize,
    limit: usize,
    fuel: usize,
) -> (res: Option<(AmlObj, usize)>)
    requires
        block_idx < ns.blocks.len(),
        limit <= ns.blocks[block_idx as int].len(),
        limit <= AML_MAX_TABLE_LEN,
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
        match res {
            Some((_, next)) => pos < next && next <= limit,
            None => true,
        },
    decreases fuel,
{
    if fuel == 0 || pos >= limit {
        return None;
    }
    let sf = fuel - 1;
    let rem = limit - pos;
    let op = ns.blocks[block_idx][pos];
    match op {
        0x00 => Some((AmlObj::Int(0), pos + 1)),
        0x01 => Some((AmlObj::Int(1), pos + 1)),
        0xff => Some((AmlObj::Int(ones_val(ns.int_width_bytes)), pos + 1)),
        0x0a => {
            if rem < 2 { None }
            else { Some((AmlObj::Int(ns.blocks[block_idx][pos + 1] as u64), pos + 2)) }
        }
        0x0b => {
            if rem < 3 { None }
            else {
                let v = le16(ns.blocks[block_idx].as_slice(), pos + 1) as u64;
                Some((AmlObj::Int(v), pos + 3))
            }
        }
        0x0c => {
            if rem < 5 { None }
            else {
                let v = le32(ns.blocks[block_idx].as_slice(), pos + 1) as u64;
                Some((AmlObj::Int(v), pos + 5))
            }
        }
        0x0e => {
            if rem < 9 { None }
            else {
                let v = le64(ns.blocks[block_idx].as_slice(), pos + 1);
                Some((AmlObj::Int(v), pos + 9))
            }
        }
        0x0d => {
            let mut cur = pos + 1;
            let mut s: Vec<u8> = Vec::new();
            while cur < limit && ns.blocks[block_idx][cur] != 0
                invariant
                    block_idx < ns.blocks.len(),
                    pos + 1 <= cur <= limit <= ns.blocks[block_idx as int].len(),
                    limit <= AML_MAX_TABLE_LEN,
                decreases limit - cur,
            {
                s.push(ns.blocks[block_idx][cur]);
                cur = cur + 1;
            }
            if cur >= limit {
                return None;
            }
            Some((AmlObj::Str(s), cur + 1))
        }
        0x11 => {
            let Some((end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), pos + 1, limit) else {
                return None;
            };
            let Some((sz_obj, data_start)) = eval_term_arg(ns, ctx, scope, block_idx, body, end, sf) else {
                return None;
            };
            let want_u64 = obj_to_int(&sz_obj).unwrap_or(0);
            let want = if want_u64 > 4096 { 4096usize } else { want_u64 as usize };
            let mut buf = clone_slice(ns.blocks[block_idx].as_slice(), data_start, end);
            while buf.len() < want
                invariant want <= 4096,
                decreases want - buf.len(),
            {
                buf.push(0);
            }
            if buf.len() > want {
                let trimmed = clone_slice(buf.as_slice(), 0, want);
                buf = trimmed;
            }
            Some((AmlObj::Buf(buf), end))
        }
        0x12 | 0x13 => {
            let Some((end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), pos + 1, limit) else {
                return None;
            };
            let mut cur = body;
            let num_elems: usize = if op == 0x12 {
                if cur >= end { return None; }
                let n = ns.blocks[block_idx][cur] as usize;
                cur = cur + 1;
                n
            } else {
                let Some((nobj, ncur)) = eval_term_arg(ns, ctx, scope, block_idx, cur, end, sf) else {
                    return None;
                };
                cur = ncur;
                let nv = obj_to_int(&nobj).unwrap_or(0);
                if nv > 256 { 256usize } else { nv as usize }
            };
            let mut elems: Vec<AmlObj> = Vec::new();
            let mut k: usize = 0;
            while cur < end && k < num_elems && k < 256
                invariant
                    sf < fuel,
                    block_idx < ns.blocks.len(),
                    ns.blocks@ == old(ns).blocks@,
                    ns.devices.len() >= old(ns).devices.len(),
                    body <= cur <= end <= limit <= ns.blocks[block_idx as int].len(),
                    limit <= AML_MAX_TABLE_LEN,
                    k <= 256,
                decreases end - cur,
            {
                if let Some((item, next_cur)) = eval_pkg_elem(ns, ctx, scope, block_idx, cur, end, sf) {
                    elems.push(item);
                    cur = next_cur;
                } else {
                    break;
                }
                k = k + 1;
            }
            Some((AmlObj::Pkg(elems), end))
        }
        0x60..=0x67 => {
            let idx = (op - 0x60) as usize;
            Some((clone_obj(&ctx.locals[idx], 8), pos + 1))
        }
        0x68..=0x6e => {
            let idx = (op - 0x68) as usize;
            Some((clone_obj(&ctx.args[idx], 8), pos + 1))
        }
        0x5b => {
            if rem < 2 {
                return None;
            }
            let ex = ns.blocks[block_idx][pos + 1];
            match ex {
                0x30 => Some((AmlObj::Int(2), pos + 2)),
                0x12 => {
                    let Some((p, npos)) = parse_name_string(ns.blocks[block_idx].as_slice(), pos + 2, limit, scope) else {
                        return None;
                    };
                    let exists = find_name_idx(&ns.names, &p).is_some() || find_method_idx(&ns.methods, &p).is_some();
                    let next = skip_target(ns.blocks[block_idx].as_slice(), npos, limit, scope).unwrap_or(npos);
                    if next <= pos || next > limit {
                        return None;
                    }
                    if exists {
                        let _ = store_target(ns, ctx, scope, block_idx, npos, limit, AmlObj::NameRef(p), sf);
                        Some((AmlObj::Int(ones_val(ns.int_width_bytes)), next))
                    } else {
                        Some((AmlObj::Int(0), next))
                    }
                }
                _ => None,
            }
        }
        0x70 => {
            let Some((v, p1)) = eval_term_arg(ns, ctx, scope, block_idx, pos + 1, limit, sf) else {
                return None;
            };
            let next = store_target(ns, ctx, scope, block_idx, p1, limit, clone_obj(&v, 8), sf);
            if next <= pos || next > limit { return None; }
            Some((v, next))
        }
        0x71 => {
            let Some((p, npos)) = parse_name_string(ns.blocks[block_idx].as_slice(), pos + 1, limit, scope) else {
                return None;
            };
            Some((AmlObj::NameRef(p), npos))
        }
        0x72 | 0x74 | 0x77 | 0x79 | 0x7a | 0x7b | 0x7c | 0x7d | 0x7e | 0x7f |
        0x93 | 0x94 | 0x95 | 0x90 | 0x91 => {
            let Some((o1, p1)) = eval_term_arg(ns, ctx, scope, block_idx, pos + 1, limit, sf) else {
                return None;
            };
            let Some((o2, p2)) = eval_term_arg(ns, ctx, scope, block_idx, p1, limit, sf) else {
                return None;
            };
            let a = obj_to_int(&o1).unwrap_or(0);
            let b = obj_to_int(&o2).unwrap_or(0);
            let has_target = !(op == 0x90 || op == 0x91 || op == 0x93 || op == 0x94 || op == 0x95);
            let val: u64 = match op {
                0x72 => a.wrapping_add(b),
                0x74 => a.wrapping_sub(b),
                0x77 => a.wrapping_mul(b),
                0x79 => if b < 64 { a.wrapping_shl(b as u32) } else { 0 },
                0x7a => if b < 64 { a.wrapping_shr(b as u32) } else { 0 },
                0x7b => a & b,
                0x7c => !(a & b),
                0x7d => a | b,
                0x7e => !(a | b),
                0x7f => a ^ b,
                0x90 => if a != 0 && b != 0 { ones_val(ns.int_width_bytes) } else { 0 },
                0x91 => if a != 0 || b != 0 { ones_val(ns.int_width_bytes) } else { 0 },
                0x93 => {
                    let eq = match (&o1, &o2) {
                        (AmlObj::Str(sa), AmlObj::Str(sb)) => bytes_vec_eq(sa, sb),
                        _ => a == b,
                    };
                    if eq { ones_val(ns.int_width_bytes) } else { 0 }
                }
                0x94 => if a > b { ones_val(ns.int_width_bytes) } else { 0 },
                0x95 => if a < b { ones_val(ns.int_width_bytes) } else { 0 },
                _ => 0,
            };
            if has_target {
                let next = store_target(ns, ctx, scope, block_idx, p2, limit, AmlObj::Int(val), sf);
                if next <= pos || next > limit { return None; }
                Some((AmlObj::Int(val), next))
            } else {
                Some((AmlObj::Int(val), p2))
            }
        }
        0x78 => {
            let Some((o1, p1)) = eval_term_arg(ns, ctx, scope, block_idx, pos + 1, limit, sf) else {
                return None;
            };
            let Some((o2, p2)) = eval_term_arg(ns, ctx, scope, block_idx, p1, limit, sf) else {
                return None;
            };
            let a = obj_to_int(&o1).unwrap_or(0);
            let b = obj_to_int(&o2).unwrap_or(1);
            let (q, r) = if b == 0 { (0u64, 0u64) } else { (a / b, a % b) };
            let p3 = store_target(ns, ctx, scope, block_idx, p2, limit, AmlObj::Int(r), sf);
            let p4 = if p3 <= limit {
                store_target(ns, ctx, scope, block_idx, p3, limit, AmlObj::Int(q), sf)
            } else { p3 };
            if p4 <= pos || p4 > limit { return None; }
            Some((AmlObj::Int(q), p4))
        }
        0x80 | 0x92 | 0x99 | 0x87 | 0x83 => {
            let Some((o1, p1)) = eval_term_arg(ns, ctx, scope, block_idx, pos + 1, limit, sf) else {
                return None;
            };
            if op == 0x92 {
                let v = obj_to_int(&o1).unwrap_or(0);
                let out = if v == 0 { ones_val(ns.int_width_bytes) } else { 0 };
                return Some((AmlObj::Int(out), p1));
            }
            if op == 0x83 {
                let out = match o1 {
                    AmlObj::NameRef(ref p) => match find_name_idx(&ns.names, p) {
                        Some(idx) => clone_obj(&ns.names[idx].value, 8),
                        None => AmlObj::Unit,
                    },
                    other => other,
                };
                return Some((out, p1));
            }
            if op == 0x87 {
                let sz: u64 = match &o1 {
                    AmlObj::Buf(b) => b.len() as u64,
                    AmlObj::Str(s) => s.len() as u64,
                    AmlObj::Pkg(v) => v.len() as u64,
                    _ => 0,
                };
                return Some((AmlObj::Int(sz), p1));
            }
            if op == 0x80 {
                let v = !obj_to_int(&o1).unwrap_or(0);
                let next = store_target(ns, ctx, scope, block_idx, p1, limit, AmlObj::Int(v), sf);
                if next <= pos || next > limit { return None; }
                return Some((AmlObj::Int(v), next));
            }
            let iv = obj_to_int(&o1).unwrap_or(0);
            let next = store_target(ns, ctx, scope, block_idx, p1, limit, AmlObj::Int(iv), sf);
            if next <= pos || next > limit { return None; }
            Some((AmlObj::Int(iv), next))
        }
        0x75 | 0x76 => {
            let p1 = pos + 1;
            let Some((cur_v, next)) = read_target_val(ns, ctx, scope, block_idx, p1, limit) else {
                return None;
            };
            let iv = obj_to_int(&cur_v).unwrap_or(0);
            let nv = if op == 0x75 { iv.wrapping_add(1) } else { iv.wrapping_sub(1) };
            let _ = store_target(ns, ctx, scope, block_idx, p1, limit, AmlObj::Int(nv), sf);
            Some((AmlObj::Int(nv), next))
        }
        0x88 => {
            let Some((src, p1)) = eval_term_arg(ns, ctx, scope, block_idx, pos + 1, limit, sf) else {
                return None;
            };
            let Some((idx_obj, p2)) = eval_term_arg(ns, ctx, scope, block_idx, p1, limit, sf) else {
                return None;
            };
            let idx_u64 = obj_to_int(&idx_obj).unwrap_or(0);
            let elem = match &src {
                AmlObj::Pkg(v) => if idx_u64 < v.len() as u64 { clone_obj(&v[idx_u64 as usize], 8) } else { AmlObj::Unit },
                AmlObj::Buf(b) => if idx_u64 < b.len() as u64 { AmlObj::Int(b[idx_u64 as usize] as u64) } else { AmlObj::Int(0) },
                AmlObj::Str(s) => if idx_u64 < s.len() as u64 { AmlObj::Int(s[idx_u64 as usize] as u64) } else { AmlObj::Int(0) },
                _ => AmlObj::Unit,
            };
            let next = store_target(ns, ctx, scope, block_idx, p2, limit, clone_obj(&elem, 8), sf);
            if next <= pos || next > limit { return None; }
            Some((elem, next))
        }
        0x73 => {
            let Some((s1, p1)) = eval_term_arg(ns, ctx, scope, block_idx, pos + 1, limit, sf) else {
                return None;
            };
            let Some((s2, p2)) = eval_term_arg(ns, ctx, scope, block_idx, p1, limit, sf) else {
                return None;
            };
            let mut out: Vec<u8> = Vec::new();
            let is_buf = matches!(&s1, AmlObj::Buf(_)) || matches!(&s2, AmlObj::Buf(_));
            if let AmlObj::Buf(b) | AmlObj::Str(b) = &s1 {
                let mut i: usize = 0;
                while i < b.len() invariant 0 <= i <= b.len(), decreases b.len() - i { out.push(b[i]); i = i + 1; }
            }
            if let AmlObj::Buf(b) | AmlObj::Str(b) = &s2 {
                let mut i: usize = 0;
                while i < b.len() invariant 0 <= i <= b.len(), decreases b.len() - i { out.push(b[i]); i = i + 1; }
            }
            let res = if is_buf { AmlObj::Buf(out) } else { AmlObj::Str(out) };
            let next = store_target(ns, ctx, scope, block_idx, p2, limit, clone_obj(&res, 8), sf);
            if next <= pos || next > limit { return None; }
            Some((res, next))
        }
        _ => {
            if is_name_lead(op) {
                let Some((path, npos)) = parse_name_string(ns.blocks[block_idx].as_slice(), pos, limit, scope) else {
                    return None;
                };
                if let Some(m_idx) = find_method_idx(&ns.methods, &path) {
                    let arg_cnt = (ns.methods[m_idx].flags & 0x07) as usize;
                    let mut margs: Vec<AmlObj> = Vec::new();
                    let mut cur = npos;
                    let mut ai: usize = 0;
                    while ai < arg_cnt && cur < limit
                        invariant
                            sf < fuel,
                            0 <= ai <= arg_cnt,
                            block_idx < ns.blocks.len(),
                            ns.blocks@ == old(ns).blocks@,
                            ns.devices.len() >= old(ns).devices.len(),
                            pos < cur <= limit <= ns.blocks[block_idx as int].len(),
                            limit <= AML_MAX_TABLE_LEN,
                        decreases arg_cnt - ai,
                    {
                        if let Some((av, nc)) = eval_term_arg(ns, ctx, scope, block_idx, cur, limit, sf) {
                            margs.push(av);
                            cur = nc;
                        } else {
                            break;
                        }
                        ai = ai + 1;
                    }
                    let rv = run_method_idx(ns, m_idx, margs.as_slice(), sf);
                    return Some((rv, cur));
                }
                if let Some(n_idx) = find_name_idx(&ns.names, &path) {
                    return Some((clone_obj(&ns.names[n_idx].value, 8), npos));
                }
                Some((AmlObj::NameRef(path), npos))
            } else {
                None
            }
        }
    }
}

fn eval_pkg_elem(
    ns: &mut AmlNamespace,
    ctx: &mut ExecCtx,
    scope: &Vec<u8>,
    block_idx: usize,
    pos: usize,
    limit: usize,
    fuel: usize,
) -> (res: Option<(AmlObj, usize)>)
    requires
        block_idx < ns.blocks.len(),
        limit <= ns.blocks[block_idx as int].len(),
        limit <= AML_MAX_TABLE_LEN,
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
        match res {
            Some((_, next)) => pos < next && next <= limit,
            None => true,
        },
    decreases fuel,
{
    if fuel == 0 || pos >= limit {
        return None;
    }
    let sf = fuel - 1;
    let b = ns.blocks[block_idx][pos];
    if is_name_lead(b) && b != 0x00 && b != 0x01 {
        if let Some((p, next)) = parse_name_string(ns.blocks[block_idx].as_slice(), pos, limit, scope) {
            return Some((AmlObj::NameRef(p), next));
        }
    }
    eval_term_arg(ns, ctx, scope, block_idx, pos, limit, sf)
}

fn skip_target(code: &[u8], pos: usize, limit: usize, scope: &Vec<u8>) -> (res: Option<usize>)
    requires limit <= code.len(), limit <= AML_MAX_TABLE_LEN,
    ensures match res { Some(n) => pos < n && n <= limit, None => true },
{
    if pos >= limit { return None; }
    let b = code[pos];
    if b == 0x00 || (b >= 0x60 && b <= 0x6e) {
        Some(pos + 1)
    } else if is_name_lead(b) {
        match parse_name_string(code, pos, limit, scope) {
            Some((_, n)) => Some(n),
            None => None,
        }
    } else {
        None
    }
}

fn read_target_val(
    ns: &AmlNamespace,
    ctx: &ExecCtx,
    scope: &Vec<u8>,
    block_idx: usize,
    pos: usize,
    limit: usize,
) -> (res: Option<(AmlObj, usize)>)
    requires
        block_idx < ns.blocks.len(),
        limit <= ns.blocks[block_idx as int].len(),
        limit <= AML_MAX_TABLE_LEN,
    ensures match res {
        Some((_, next)) => pos < next && next <= limit,
        None => true,
    },
{
    if pos >= limit { return None; }
    let b = ns.blocks[block_idx][pos];
    if b >= 0x60 && b <= 0x67 {
        Some((clone_obj(&ctx.locals[(b - 0x60) as usize], 8), pos + 1))
    } else if b >= 0x68 && b <= 0x6e {
        Some((clone_obj(&ctx.args[(b - 0x68) as usize], 8), pos + 1))
    } else if is_name_lead(b) {
        let Some((p, next)) = parse_name_string(ns.blocks[block_idx].as_slice(), pos, limit, scope) else {
            return None;
        };
        let v = match find_name_idx(&ns.names, &p) {
            Some(idx) => clone_obj(&ns.names[idx].value, 8),
            None => AmlObj::Int(0),
        };
        Some((v, next))
    } else {
        None
    }
}

fn write_buf_field(buf: &mut Vec<u8>, byte_off: usize, width_bits: u8, val: u64) {
    let nbytes: usize = match width_bits {
        8 => 1,
        16 => 2,
        32 => 4,
        64 => 8,
        _ => 1,
    };
    let mut k: usize = 0;
    while k < nbytes && byte_off < buf.len() && k < buf.len() - byte_off
        invariant 0 <= k <= nbytes <= 8,
        decreases nbytes - k,
    {
        let shift = (k * 8usize) as u64;
        buf[byte_off + k] = ((val >> shift) % 256) as u8;
        k = k + 1;
    }
}

fn store_target(
    ns: &mut AmlNamespace,
    ctx: &mut ExecCtx,
    scope: &Vec<u8>,
    block_idx: usize,
    pos: usize,
    limit: usize,
    val: AmlObj,
    _fuel: usize,
) -> (next: usize)
    requires
        block_idx < ns.blocks.len(),
        limit <= ns.blocks[block_idx as int].len(),
        limit <= AML_MAX_TABLE_LEN,
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
{
    if pos >= limit {
        return limit;
    }
    let b = ns.blocks[block_idx][pos];
    if b == 0x00 {
        return pos + 1;
    }
    if b >= 0x60 && b <= 0x67 {
        ctx.locals[(b - 0x60) as usize] = val;
        return pos + 1;
    }
    if b >= 0x68 && b <= 0x6e {
        ctx.args[(b - 0x68) as usize] = val;
        return pos + 1;
    }
    if is_name_lead(b) {
        if let Some((p, next)) = parse_name_string(ns.blocks[block_idx].as_slice(), pos, limit, scope) {
            if let Some(n_idx) = find_name_idx(&ns.names, &p) {
                match &ns.names[n_idx].value {
                    AmlObj::FieldRef { buf_name, byte_off, width_bits } => {
                        let bname = clone_bytes(buf_name);
                        let off = *byte_off;
                        let wb = *width_bits;
                        let iv = obj_to_int(&val).unwrap_or(0);
                        if bname.len() == 7 && bname[0] == b'\\' && bname[1] == b'L'
                            && bname[2] >= b'0' && bname[2] <= b'7'
                        {
                            let lidx = (bname[2] - b'0') as usize;
                            if let AmlObj::Buf(ref mut buf) = ctx.locals[lidx] {
                                write_buf_field(buf, off, wb, iv);
                            }
                        } else if let Some(bi) = find_name_idx(&ns.names, &bname) {
                            if let AmlObj::Buf(ref mut buf) = ns.names[bi].value {
                                write_buf_field(buf, off, wb, iv);
                            }
                        }
                        return next;
                    }
                    _ => {}
                }
            }
            set_name(ns, p, val);
            return next;
        }
    }
    pos + 1
}

fn local_buf_tag(idx: u8) -> Vec<u8> {
    let mut v: Vec<u8> = Vec::new();
    v.push(b'\\');
    v.push(b'L');
    v.push((b'0' + (idx % 8)) as u8);
    v.push(b'_');
    v.push(b'B');
    v.push(b'U');
    v.push(b'F');
    v
}

fn exec_term_list(
    ns: &mut AmlNamespace,
    ctx: &mut ExecCtx,
    scope: &Vec<u8>,
    block_idx: usize,
    start: usize,
    end: usize,
    in_method: bool,
    fuel: usize,
)
    requires
        block_idx < ns.blocks.len(),
        start <= end,
        end <= ns.blocks[block_idx as int].len(),
        end <= AML_MAX_TABLE_LEN,
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
    decreases fuel,
{
    if fuel == 0 {
        return;
    }
    let sf = fuel - 1;
    let mut cur = start;
    while cur < end && !ctx.returned && !ctx.broke && !ctx.continued && ctx.steps < AML_MAX_METHODS_OPS
        invariant
            sf < fuel,
            block_idx < ns.blocks.len(),
            ns.blocks@ == old(ns).blocks@,
            start <= cur <= end <= ns.blocks[block_idx as int].len(),
            end <= AML_MAX_TABLE_LEN,
            ns.devices.len() >= old(ns).devices.len(),
        decreases end - cur,
    {
        ctx.steps = ctx.steps + 1;
        let op = ns.blocks[block_idx][cur];
        let prev = cur;
        let rem = end - cur;
        match op {
            0xa3 => { cur = cur + 1; }
            0xa5 => { ctx.broke = true; cur = cur + 1; }
            0x9f => { ctx.continued = true; cur = cur + 1; }
            0xa4 => {
                if let Some((v, next)) = eval_term_arg(ns, ctx, scope, block_idx, cur + 1, end, sf) {
                    ctx.ret_val = v;
                    ctx.returned = true;
                    cur = next;
                } else {
                    ctx.returned = true;
                    cur = end;
                }
            }
            0xa0 => {
                let Some((if_end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 1, end) else {
                    break;
                };
                let cond_res = eval_term_arg(ns, ctx, scope, block_idx, body, if_end, sf);
                let mut take_if = false;
                let mut if_body = if_end;
                if let Some((co, nb)) = cond_res {
                    take_if = obj_to_int(&co).unwrap_or(0) != 0;
                    if_body = nb;
                }
                if take_if && if_body <= if_end {
                    exec_term_list(ns, ctx, scope, block_idx, if_body, if_end, in_method, sf);
                }
                cur = if_end;
                if cur < end && ns.blocks[block_idx][cur] == 0xa1 {
                    if let Some((else_end, else_body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 1, end) {
                        if !take_if {
                            exec_term_list(ns, ctx, scope, block_idx, else_body, else_end, in_method, sf);
                        }
                        cur = else_end;
                    } else {
                        break;
                    }
                }
            }
            0xa2 => {
                let Some((w_end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 1, end) else {
                    break;
                };
                let mut iter: usize = 0;
                while iter < AML_MAX_LOOP_ITERS && !ctx.returned && !ctx.broke && ctx.steps < AML_MAX_METHODS_OPS
                    invariant
                        sf < fuel,
                        0 <= iter <= AML_MAX_LOOP_ITERS,
                        block_idx < ns.blocks.len(),
                        ns.blocks@ == old(ns).blocks@,
                        body <= w_end <= end <= ns.blocks[block_idx as int].len(),
                        end <= AML_MAX_TABLE_LEN,
                        ns.devices.len() >= old(ns).devices.len(),
                    decreases AML_MAX_LOOP_ITERS - iter,
                {
                    let Some((co, wbody)) = eval_term_arg(ns, ctx, scope, block_idx, body, w_end, sf) else {
                        break;
                    };
                    if obj_to_int(&co).unwrap_or(0) == 0 {
                        break;
                    }
                    ctx.continued = false;
                    exec_term_list(ns, ctx, scope, block_idx, wbody, w_end, in_method, sf);
                    iter = iter + 1;
                }
                ctx.broke = false;
                ctx.continued = false;
                cur = w_end;
            }
            0x10 => {
                let Some((s_end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 1, end) else {
                    break;
                };
                if let Some((new_scope, list_start)) = parse_name_string(ns.blocks[block_idx].as_slice(), body, s_end, scope) {
                    exec_term_list(ns, ctx, &new_scope, block_idx, list_start, s_end, in_method, sf);
                }
                cur = s_end;
            }
            0x14 => {
                let Some((m_end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 1, end) else {
                    break;
                };
                if let Some((mpath, fpos)) = parse_name_string(ns.blocks[block_idx].as_slice(), body, m_end, scope) {
                    if fpos < m_end {
                        let mflags = ns.blocks[block_idx][fpos];
                        let code_start = fpos + 1;
                        if find_method_idx(&ns.methods, &mpath).is_none() {
                            ns.methods.push(AmlMethod {
                                path: mpath,
                                flags: mflags,
                                block_idx,
                                start: code_start,
                                end: m_end,
                            });
                        }
                    }
                }
                cur = m_end;
            }
            0x08 => {
                let Some((npath, vpos)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 1, end, scope) else {
                    break;
                };
                if let Some((val, next)) = eval_term_arg(ns, ctx, scope, block_idx, vpos, end, sf) {
                    set_name(ns, npath, val);
                    cur = next;
                } else {
                    break;
                }
            }
            0x06 => {
                let Some((src, p1)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 1, end, scope) else { break; };
                let Some((dst, p2)) = parse_name_string(ns.blocks[block_idx].as_slice(), p1, end, scope) else { break; };
                set_name(ns, dst, AmlObj::NameRef(src));
                cur = p2;
            }
            0x15 => {
                let Some((_, p1)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 1, end, scope) else { break; };
                if end - p1 < 2 { break; }
                cur = p1 + 2;
            }
            0x86 => {
                let Some((target, p1)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 1, end, scope) else { break; };
                if let Some((v, next)) = eval_term_arg(ns, ctx, scope, block_idx, p1, end, sf) {
                    let code = (obj_to_int(&v).unwrap_or(0) % 256) as u8;
                    ns.notifies.push(AmlNotify { target, code });
                    cur = next;
                } else {
                    break;
                }
            }
            0x8f | 0x8d | 0x8c | 0x8a | 0x8e => {
                let width: u8 = match op { 0x8f => 8, 0x8d => 16, 0x8c => 32, 0x8a => 64, _ => 8 };
                let p1_start = cur + 1;
                if p1_start < end {
                    let src_b = ns.blocks[block_idx][p1_start];
                    let buf_name_opt: Option<(Vec<u8>, usize)> = if src_b >= 0x60 && src_b <= 0x67 {
                        Some((local_buf_tag(src_b - 0x60), p1_start + 1))
                    } else if is_name_lead(src_b) {
                        parse_name_string(ns.blocks[block_idx].as_slice(), p1_start, end, scope)
                    } else {
                        None
                    };
                    if let Some((bname, p2)) = buf_name_opt {
                        if let Some((idx_obj, p3)) = eval_term_arg(ns, ctx, scope, block_idx, p2, end, sf) {
                            let byte_off = obj_to_int(&idx_obj).unwrap_or(0) as usize;
                            if let Some((fpath, p4)) = parse_name_string(ns.blocks[block_idx].as_slice(), p3, end, scope) {
                                set_name(ns, fpath, AmlObj::FieldRef { buf_name: bname, byte_off, width_bits: width });
                                cur = p4;
                            } else { break; }
                        } else { break; }
                    } else { break; }
                } else { break; }
            }
            0x5b => {
                if rem < 2 { break; }
                let ex = ns.blocks[block_idx][cur + 1];
                match ex {
                    0x82 => {
                        let Some((d_end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 2, end) else {
                            break;
                        };
                        if let Some((dev_path, list_start)) = parse_name_string(ns.blocks[block_idx].as_slice(), body, d_end, scope) {
                            let _ = ensure_device(ns, &dev_path);
                            exec_term_list(ns, ctx, &dev_path, block_idx, list_start, d_end, in_method, sf);
                        }
                        cur = d_end;
                    }
                    0x83 => {
                        let Some((p_end, body)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 2, end) else {
                            break;
                        };
                        if let Some((pscope, p2)) = parse_name_string(ns.blocks[block_idx].as_slice(), body, p_end, scope) {
                            if p_end - p2 >= 6 {
                                exec_term_list(ns, ctx, &pscope, block_idx, p2 + 6, p_end, in_method, sf);
                            }
                        }
                        cur = p_end;
                    }
                    0x84 | 0x85 | 0x81 | 0x86 | 0x87 => {
                        let Some((x_end, _)) = parse_pkg_length(ns.blocks[block_idx].as_slice(), cur + 2, end) else { break; };
                        cur = x_end;
                    }
                    0x80 => {
                        if let Some((_, p1)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 2, end, scope) {
                            if p1 < end {
                                if let Some((_, p2)) = eval_term_arg(ns, ctx, scope, block_idx, p1 + 1, end, sf) {
                                    if let Some((_, p3)) = eval_term_arg(ns, ctx, scope, block_idx, p2, end, sf) {
                                        cur = p3;
                                    } else { break; }
                                } else { break; }
                            } else { break; }
                        } else { break; }
                    }
                    0x01 => {
                        if let Some((_, p1)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 2, end, scope) {
                            if p1 < end { cur = p1 + 1; } else { break; }
                        } else { break; }
                    }
                    0x02 => {
                        if let Some((_, p1)) = parse_name_string(ns.blocks[block_idx].as_slice(), cur + 2, end, scope) {
                            cur = p1;
                        } else { break; }
                    }
                    0x13 => {
                        let Some((_, p1)) = eval_term_arg(ns, ctx, scope, block_idx, cur + 2, end, sf) else { break; };
                        let Some((_, p2)) = eval_term_arg(ns, ctx, scope, block_idx, p1, end, sf) else { break; };
                        let Some((_, p3)) = eval_term_arg(ns, ctx, scope, block_idx, p2, end, sf) else { break; };
                        let Some((_, p4)) = parse_name_string(ns.blocks[block_idx].as_slice(), p3, end, scope) else { break; };
                        cur = p4;
                    }
                    _ => { break; }
                }
            }
            _ => {
                if let Some((_, next)) = eval_term_arg(ns, ctx, scope, block_idx, cur, end, sf) {
                    cur = next;
                } else {
                    break;
                }
            }
        }
        if cur <= prev {
            break;
        }
    }
}

fn run_method_idx(ns: &mut AmlNamespace, m_idx: usize, args: &[AmlObj], fuel: usize) -> (rv: AmlObj)
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
    decreases fuel,
{
    if fuel == 0 || m_idx >= ns.methods.len() {
        return AmlObj::Unit;
    }
    let mpath = clone_bytes(&ns.methods[m_idx].path);
    let mscope = parent_path(&mpath);
    let blk = ns.methods[m_idx].block_idx;
    let start = ns.methods[m_idx].start;
    let end = ns.methods[m_idx].end;
    if blk >= ns.blocks.len() || start > end || end > ns.blocks[blk].len() || end > AML_MAX_TABLE_LEN {
        return AmlObj::Unit;
    }
    let mut ctx = empty_exec_ctx(args);
    exec_term_list(ns, &mut ctx, &mscope, blk, start, end, true, fuel - 1);
    ctx.ret_val
}

pub fn eval_path(ns: &mut AmlNamespace, path: &Vec<u8>, args: &[AmlObj]) -> (rv: AmlObj)
    ensures
        final(ns).blocks@ == old(ns).blocks@,
        final(ns).devices.len() >= old(ns).devices.len(),
{
    if let Some(m_idx) = find_method_idx(&ns.methods, path) {
        return run_method_idx(ns, m_idx, args, AML_MAX_DEPTH);
    }
    if let Some(n_idx) = find_name_idx(&ns.names, path) {
        return clone_obj(&ns.names[n_idx].value, 8);
    }
    AmlObj::Unit
}

/// Decode ACPI `_CRS` resource descriptor buffer (ACPI §6.4).
pub fn parse_crs_buffer(
    buf: &[u8],
    mmios: &mut Vec<AmlMmio>,
    ios: &mut Vec<AmlIo>,
    bus_ranges: &mut Vec<AmlBusRange>,
    irqs: &mut Vec<AmlIrq>,
) {
    if buf.len() > AML_MAX_TABLE_LEN {
        return;
    }
    let total = buf.len();
    let mut pos: usize = 0;
    while pos < total
        invariant 0 <= pos <= total == buf.len(), total <= AML_MAX_TABLE_LEN,
        decreases total - pos,
    {
        let rem = total - pos;
        let tag = buf[pos];
        if (tag & 0x80) == 0 {
            let name = (tag >> 3) & 0x0f;
            let len = (tag & 0x07) as usize;
            if rem - 1 < len {
                break;
            }
            let next = pos + 1 + len;
            if name == 0x0f {
                break;
            } else if name == 0x04 && len >= 2 {
                let mask = le16(buf, pos + 1);
                let mut bit: u32 = 0;
                while bit < 16
                    invariant 0 <= bit <= 16,
                    decreases 16 - bit,
                {
                    if ((mask >> bit) & 1) != 0 {
                        irqs.push(AmlIrq { gsi: bit, level_triggered: false, active_low: false });
                    }
                    bit = bit + 1;
                }
            } else if name == 0x08 && len >= 7 {
                let min_b = le16(buf, pos + 2) as u64;
                let io_len = buf[pos + 7] as u64;
                ios.push(AmlIo { cpu_base: min_b, pci_base: min_b, len: io_len });
            } else if name == 0x09 && len >= 3 {
                let min_b = le16(buf, pos + 1) as u64;
                let io_len = buf[pos + 3] as u64;
                ios.push(AmlIo { cpu_base: min_b, pci_base: min_b, len: io_len });
            }
            pos = next;
        } else {
            if rem < 3 {
                break;
            }
            let len = le16(buf, pos + 1) as usize;
            let body = pos + 3;
            if len == 0 || len > total - body {
                break;
            }
            let next = body + len;
            match tag {
                0x81 if len >= 9 => {
                    let info = buf[body];
                    let min_b = (le16(buf, body + 1) as u64) << 8;
                    let rlen = (le16(buf, body + 7) as u64) << 8;
                    mmios.push(AmlMmio { base: min_b, len: rlen, rw: (info & 1) != 0, cacheable: true });
                }
                0x85 if len >= 17 => {
                    let info = buf[body];
                    let min_b = le32(buf, body + 1) as u64;
                    let rlen = le32(buf, body + 13) as u64;
                    mmios.push(AmlMmio { base: min_b, len: rlen, rw: (info & 1) != 0, cacheable: true });
                }
                0x86 if len >= 9 => {
                    let info = buf[body];
                    let base = le32(buf, body + 1) as u64;
                    let rlen = le32(buf, body + 5) as u64;
                    mmios.push(AmlMmio { base, len: rlen, rw: (info & 1) != 0, cacheable: false });
                }
                0x88 if len >= 13 => {
                    let rtype = buf[body];
                    let rflags = buf[body + 2];
                    let min_b = le16(buf, body + 5) as u64;
                    let trans = le16(buf, body + 9) as u64;
                    let rlen = le16(buf, body + 11) as u64;
                    if rtype == 2 {
                        bus_ranges.push(AmlBusRange { start: (min_b % 65536) as u16, end: (min_b.wrapping_add(rlen.saturating_sub(1)) % 65536) as u16 });
                    } else if rtype == 1 {
                        ios.push(AmlIo { cpu_base: min_b.wrapping_add(trans), pci_base: min_b, len: rlen });
                    } else if rtype == 0 {
                        mmios.push(AmlMmio { base: min_b.wrapping_add(trans), len: rlen, rw: (rflags & 1) != 0, cacheable: (rflags & 6) != 0 });
                    }
                }
                0x87 if len >= 23 => {
                    let rtype = buf[body];
                    let rflags = buf[body + 2];
                    let min_b = le32(buf, body + 7) as u64;
                    let trans = le32(buf, body + 15) as u64;
                    let rlen = le32(buf, body + 19) as u64;
                    if rtype == 2 {
                        bus_ranges.push(AmlBusRange { start: (min_b % 65536) as u16, end: (min_b.wrapping_add(rlen.saturating_sub(1)) % 65536) as u16 });
                    } else if rtype == 1 {
                        ios.push(AmlIo { cpu_base: min_b.wrapping_add(trans), pci_base: min_b, len: rlen });
                    } else if rtype == 0 {
                        mmios.push(AmlMmio { base: min_b.wrapping_add(trans), len: rlen, rw: (rflags & 1) != 0, cacheable: (rflags & 6) != 0 });
                    }
                }
                0x8a if len >= 43 => {
                    let rtype = buf[body];
                    let rflags = buf[body + 2];
                    let min_b = le64(buf, body + 11);
                    let trans = le64(buf, body + 27);
                    let rlen = le64(buf, body + 35);
                    if rtype == 2 {
                        bus_ranges.push(AmlBusRange { start: (min_b % 65536) as u16, end: (min_b.wrapping_add(rlen.saturating_sub(1)) % 65536) as u16 });
                    } else if rtype == 1 {
                        ios.push(AmlIo { cpu_base: min_b.wrapping_add(trans), pci_base: min_b, len: rlen });
                    } else if rtype == 0 {
                        mmios.push(AmlMmio { base: min_b.wrapping_add(trans), len: rlen, rw: (rflags & 1) != 0, cacheable: (rflags & 6) != 0 });
                    }
                }
                0x89 if len >= 6 => {
                    let iflags = buf[body];
                    let cnt = buf[body + 1] as usize;
                    let level = (iflags & 2) == 0;
                    let low = (iflags & 4) != 0;
                    let avail = len - 2;
                    let mut k: usize = 0;
                    while k < cnt && k < 64 && avail >= (k + 1) * 4usize
                        invariant
                            0 <= k <= 64,
                            len >= 6,
                            avail == len - 2,
                            len <= total - body,
                            body + len <= buf.len(),
                            total <= AML_MAX_TABLE_LEN,
                        decreases 64 - k,
                    {
                        let gsi = le32(buf, body + 2 + k * 4usize);
                        irqs.push(AmlIrq { gsi, level_triggered: level, active_low: low });
                        k = k + 1;
                    }
                }
                _ => {}
            }
            pos = next;
        }
    }
}

fn hid_obj_to_bytes(obj: &AmlObj) -> Vec<u8> {
    match obj {
        AmlObj::Str(s) => clone_bytes(s),
        AmlObj::Int(v) => decode_eisa_id((*v % 0x1_0000_0000u64) as u32),
        _ => Vec::new(),
    }
}

fn parse_prt_package(pkg: &AmlObj, out: &mut Vec<AmlPrtEntry>) {
    let AmlObj::Pkg(entries) = pkg else { return; };
    let mut i: usize = 0;
    while i < entries.len()
        invariant 0 <= i <= entries.len(),
        decreases entries.len() - i,
    {
        if let AmlObj::Pkg(ref fields) = entries[i] {
            if fields.len() >= 4 {
                let addr = obj_to_int(&fields[0]).unwrap_or(0);
                let pin = (obj_to_int(&fields[1]).unwrap_or(0) % 256) as u8;
                let slot = ((addr >> 16) % 32) as u8;
                let gsi = (obj_to_int(&fields[3]).unwrap_or(0) % 0x1_0000_0000u64) as u32;
                let mut lp = [0u8; 64];
                let mut llen: u8 = 0;
                match &fields[2] {
                    AmlObj::NameRef(p) | AmlObj::Str(p) => {
                        let copy_n = if p.len() < 64 { p.len() } else { 64 };
                        let mut k: usize = 0;
                        while k < copy_n
                            invariant 0 <= k <= copy_n <= 64, copy_n <= p.len(),
                            decreases copy_n - k,
                        {
                            lp[k] = p[k];
                            k = k + 1;
                        }
                        llen = copy_n as u8;
                    }
                    AmlObj::Int(0) => {}
                    _ => {}
                }
                if pin < 4 {
                    out.push(AmlPrtEntry { slot, pin, gsi, link_path: lp, link_len: llen });
                }
            }
        }
        i = i + 1;
    }
}

fn resolve_devices(ns: &mut AmlNamespace) {
    let count = ns.devices.len();
    let mut i: usize = 0;
    while i < count
        invariant 0 <= i <= count <= ns.devices.len(),
        decreases count - i,
    {
        let dev_path = clone_bytes(&ns.devices[i].path);

        let hid_obj = eval_path(ns, &child_path(&dev_path, b"_HID"), &[]);
        let hid = hid_obj_to_bytes(&hid_obj);
        if hid.len() > 0 {
            ns.devices[i].hid = hid;
        }

        let cid_obj = eval_path(ns, &child_path(&dev_path, b"_CID"), &[]);
        match &cid_obj {
            AmlObj::Pkg(items) => {
                let mut k: usize = 0;
                while k < items.len()
                    invariant
                        0 <= k <= items.len(),
                        i < count <= ns.devices.len(),
                    decreases items.len() - k,
                {
                    let cb = hid_obj_to_bytes(&items[k]);
                    if cb.len() > 0 { ns.devices[i].cids.push(cb); }
                    k = k + 1;
                }
            }
            other => {
                let cb = hid_obj_to_bytes(other);
                if cb.len() > 0 { ns.devices[i].cids.push(cb); }
            }
        }

        let uid_obj = eval_path(ns, &child_path(&dev_path, b"_UID"), &[]);
        if let Some(u) = obj_to_int(&uid_obj) {
            ns.devices[i].uid = u;
            ns.devices[i].has_uid = true;
        }

        let sta_obj = eval_path(ns, &child_path(&dev_path, b"_STA"), &[]);
        if let Some(s) = obj_to_int(&sta_obj) {
            ns.devices[i].sta = (s % 0x1_0000_0000u64) as u32;
            ns.devices[i].has_sta = true;
        }

        let adr_obj = eval_path(ns, &child_path(&dev_path, b"_ADR"), &[]);
        if let Some(a) = obj_to_int(&adr_obj) {
            ns.devices[i].adr = a;
            ns.devices[i].has_adr = true;
        }

        let bbn_obj = eval_path(ns, &child_path(&dev_path, b"_BBN"), &[]);
        if let Some(b) = obj_to_int(&bbn_obj) {
            ns.devices[i].bbn = (b % 256) as u8;
            ns.devices[i].has_bbn = true;
        }

        let seg_obj = eval_path(ns, &child_path(&dev_path, b"_SEG"), &[]);
        if let Some(sg) = obj_to_int(&seg_obj) {
            ns.devices[i].seg = (sg % 65536) as u16;
            ns.devices[i].has_seg = true;
        }

        let crs_obj = eval_path(ns, &child_path(&dev_path, b"_CRS"), &[]);
        if let AmlObj::Buf(ref cbuf) = crs_obj {
            let mut mmios = Vec::new();
            let mut ios = Vec::new();
            let mut buses = Vec::new();
            let mut irqs = Vec::new();
            parse_crs_buffer(cbuf.as_slice(), &mut mmios, &mut ios, &mut buses, &mut irqs);
            ns.devices[i].mmios = mmios;
            ns.devices[i].ios = ios;
            ns.devices[i].bus_ranges = buses;
            ns.devices[i].irqs = irqs;
        }

        let prt_obj = eval_path(ns, &child_path(&dev_path, b"_PRT"), &[]);
        let mut prt = Vec::new();
        parse_prt_package(&prt_obj, &mut prt);
        ns.devices[i].prt = prt;

        let dsd_obj = eval_path(ns, &child_path(&dev_path, b"_DSD"), &[]);
        if let Some(compat) = extract_dsd_compatible(&dsd_obj) {
            ns.devices[i].dsd_compat = compat;
        }

        i = i + 1;
    }

    let dev_cnt = ns.devices.len();
    let mut di: usize = 0;
    while di < dev_cnt
        invariant 0 <= di <= dev_cnt == ns.devices.len(),
        decreases dev_cnt - di,
    {
        let prt_cnt = ns.devices[di].prt.len();
        let mut pi: usize = 0;
        while pi < prt_cnt
            invariant
                0 <= di < dev_cnt == ns.devices.len(),
                0 <= pi <= prt_cnt == ns.devices[di as int].prt.len(),
            decreases prt_cnt - pi,
        {
            let llen = ns.devices[di].prt[pi].link_len as usize;
            if llen > 0 && llen <= 64 {
                let mut lp: Vec<u8> = Vec::new();
                let mut k: usize = 0;
                while k < llen
                    invariant
                        0 <= di < dev_cnt == ns.devices.len(),
                        0 <= pi < prt_cnt == ns.devices[di as int].prt.len(),
                        0 <= k <= llen <= 64,
                    decreases llen - k,
                {
                    lp.push(ns.devices[di].prt[pi].link_path[k]);
                    k = k + 1;
                }
                if let Some(l_idx) = find_device_idx(&ns.devices, &lp) {
                    if ns.devices[l_idx].irqs.len() > 0 {
                        ns.devices[di].prt[pi].gsi = ns.devices[l_idx].irqs[0].gsi;
                    }
                }
            }
            pi = pi + 1;
        }
        di = di + 1;
    }
}

fn extract_dsd_compatible(dsd: &AmlObj) -> Option<Vec<u8>> {
    let AmlObj::Pkg(items) = dsd else { return None; };
    let mut i: usize = 0;
    while i < items.len()
        invariant 0 <= i <= items.len(),
        decreases items.len() - i,
    {
        if let AmlObj::Pkg(ref props) = items[i] {
            let mut k: usize = 0;
            while k < props.len()
                invariant 0 <= k <= props.len(),
                decreases props.len() - k,
            {
                if let AmlObj::Pkg(ref kv) = props[k] {
                    if kv.len() >= 2 {
                        if let AmlObj::Str(ref key) = kv[0] {
                            if bytes_eq(key, b"compatible") {
                                match &kv[1] {
                                    AmlObj::Str(val) => return Some(clone_bytes(val)),
                                    AmlObj::Pkg(vals) if vals.len() > 0 => {
                                        if let AmlObj::Str(val0) = &vals[0] {
                                            return Some(clone_bytes(val0));
                                        }
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                }
                k = k + 1;
            }
        }
        i = i + 1;
    }
    None
}

/// Parse one or more ACPI definition block tables (`DSDT` / `SSDT`) into a unified AML namespace.
pub fn parse_tables(tables: &[&[u8]]) -> AmlNamespace {
    let mut int_w: u8 = 8;
    let mut blocks: Vec<Vec<u8>> = Vec::new();
    let mut ti: usize = 0;
    while ti < tables.len()
        invariant 0 <= ti <= tables.len(),
        decreases tables.len() - ti,
    {
        let raw = tables[ti];
        if raw.len() >= 36 && raw.len() <= AML_MAX_TABLE_LEN {
            let tlen = le32(raw, 4) as usize;
            let use_len = if tlen >= 36 && tlen <= raw.len() { tlen } else { raw.len() };
            if ti == 0 && raw[8] < 2 {
                int_w = 4;
            }
            blocks.push(clone_slice(raw, 36, use_len));
        }
        ti = ti + 1;
    }
    let mut root_scope: Vec<u8> = Vec::new();
    root_scope.push(b'\\');
    let mut ns = AmlNamespace {
        int_width_bytes: int_w,
        blocks,
        devices: Vec::new(),
        names: Vec::new(),
        methods: Vec::new(),
        notifies: Vec::new(),
    };
    let num_blocks = ns.blocks.len();
    let mut bi: usize = 0;
    while bi < num_blocks
        invariant 0 <= bi <= num_blocks <= ns.blocks.len(),
        decreases num_blocks - bi,
    {
        let bend = ns.blocks[bi].len();
        if bend <= AML_MAX_TABLE_LEN {
            let mut ctx = empty_exec_ctx(&[]);
            exec_term_list(&mut ns, &mut ctx, &root_scope, bi, 0, bend, false, AML_MAX_DEPTH);
        }
        bi = bi + 1;
    }
    resolve_devices(&mut ns);
    ns
}

pub fn device_matches_hid(dev: &AmlDevice, hid: &[u8]) -> bool {
    if bytes_eq(&dev.hid, hid) {
        return true;
    }
    let mut i: usize = 0;
    while i < dev.cids.len()
        invariant 0 <= i <= dev.cids.len(),
        decreases dev.cids.len() - i,
    {
        if bytes_eq(&dev.cids[i], hid) {
            return true;
        }
        i = i + 1;
    }
    false
}

pub fn device_enabled(dev: &AmlDevice) -> bool {
    !dev.has_sta || (dev.sta & 0x03) != 0
}

pub fn find_device_by_hid(ns: &AmlNamespace, hid: &[u8]) -> (res: Option<usize>)
    ensures match res { Some(i) => i < ns.devices.len(), None => true },
{
    let mut i: usize = 0;
    while i < ns.devices.len()
        invariant 0 <= i <= ns.devices.len(),
        decreases ns.devices.len() - i,
    {
        if device_enabled(&ns.devices[i]) && device_matches_hid(&ns.devices[i], hid) {
            return Some(i);
        }
        i = i + 1;
    }
    None
}

/// Evaluate GED (`ACPI0013`) `_EVT(gsi)` method and return any `Notify(target, code)` emitted.
pub fn eval_ged_event(ns: &mut AmlNamespace, gsi: u32) -> Option<(Vec<u8>, u8)> {
    let Some(gidx) = find_device_by_hid(ns, b"ACPI0013") else { return None; };
    let evt_path = child_path(&ns.devices[gidx].path, b"_EVT");
    let before = ns.notifies.len();
    let _ = eval_path(ns, &evt_path, &[AmlObj::Int(gsi as u64)]);
    if ns.notifies.len() > before {
        let idx = ns.notifies.len() - 1;
        return Some((clone_bytes(&ns.notifies[idx].target), ns.notifies[idx].code));
    }
    None
}

/// Discover dynamic hardware resources from parsed DSDT/SSDT namespace.
pub fn discover_platform(ns: &AmlNamespace) -> AcpiPlatformInfo {
    let mut pl031: Option<(u64, u64, u32)> = None;
    let mut fw_cfg: Option<(u64, u64)> = None;
    let mut pl011: Option<(u64, u64, u32)> = None;
    let mut pci_mmio32: Option<(u64, u64)> = None;
    let mut pci_mmio64: Option<(u64, u64)> = None;
    let mut pci_io: Option<(u64, u64, u64)> = None;
    let mut pci_bus_range: Option<(u16, u16)> = None;
    let mut pci_prt: Vec<AmlPrtEntry> = Vec::new();
    let mut ged_irq: Option<u32> = None;
    let mut has_power_button = false;

    let mut i: usize = 0;
    while i < ns.devices.len()
        invariant 0 <= i <= ns.devices.len(),
        decreases ns.devices.len() - i,
    {
        let d = &ns.devices[i];
        if !device_enabled(d) {
            i = i + 1;
            continue;
        }
        let first_mmio = if d.mmios.len() > 0 { Some((d.mmios[0].base, d.mmios[0].len)) } else { None };
        let first_irq = if d.irqs.len() > 0 { d.irqs[0].gsi } else { 0 };

        if device_matches_hid(d, b"LNRO0013")
            || device_matches_hid(d, b"ARMH0031")
            || bytes_eq(&d.dsd_compat, b"arm,pl031")
        {
            if let Some((b, l)) = first_mmio {
                pl031 = Some((b, l, first_irq));
            }
        } else if device_matches_hid(d, b"QEMU0002") {
            if let Some((b, l)) = first_mmio {
                fw_cfg = Some((b, l));
            }
        } else if device_matches_hid(d, b"ARMH0011") || device_matches_hid(d, b"ARMHB000") {
            if let Some((b, l)) = first_mmio {
                pl011 = Some((b, l, first_irq));
            }
        } else if device_matches_hid(d, b"ACPI0013") {
            if d.irqs.len() > 0 {
                ged_irq = Some(d.irqs[0].gsi);
            }
        } else if device_matches_hid(d, b"PNP0C0C") {
            has_power_button = true;
        } else if device_matches_hid(d, b"PNP0A08") || device_matches_hid(d, b"PNP0A03") {
            let mut mi: usize = 0;
            while mi < d.mmios.len()
                invariant 0 <= mi <= d.mmios.len(),
                decreases d.mmios.len() - mi,
            {
                let m = d.mmios[mi];
                if m.base < 0x1_0000_0000u64 && m.len <= 0x1_0000_0000u64 - m.base {
                    if pci_mmio32.is_none() { pci_mmio32 = Some((m.base, m.len)); }
                } else if pci_mmio64.is_none() {
                    pci_mmio64 = Some((m.base, m.len));
                }
                mi = mi + 1;
            }
            if d.ios.len() > 0 {
                let io = d.ios[0];
                pci_io = Some((io.cpu_base, io.pci_base, io.len));
            }
            if d.bus_ranges.len() > 0 {
                pci_bus_range = Some((d.bus_ranges[0].start, d.bus_ranges[0].end));
            }
            let mut pi: usize = 0;
            while pi < d.prt.len()
                invariant 0 <= pi <= d.prt.len(),
                decreases d.prt.len() - pi,
            {
                pci_prt.push(d.prt[pi]);
                pi = pi + 1;
            }
        }
        i = i + 1;
    }

    AcpiPlatformInfo {
        pl031,
        fw_cfg,
        pl011,
        pci_mmio32,
        pci_mmio64,
        pci_io,
        pci_bus_range,
        pci_prt,
        ged_irq,
        has_power_button,
    }
}

/// Static ACPI `PPTT` (Processor Properties Topology Table, ACPI §5.2.29) parser.
pub fn parse_pptt(raw: &[u8]) -> Option<PpttInfo> {
    if raw.len() < 36 || raw.len() > AML_MAX_TABLE_LEN {
        return None;
    }
    if !(raw[0] == b'P' && raw[1] == b'P' && raw[2] == b'T' && raw[3] == b'T') {
        return None;
    }
    let tlen = le32(raw, 4) as usize;
    let limit = if tlen >= 36 && tlen <= raw.len() { tlen } else { raw.len() };

    let mut caches: Vec<PpttCache> = Vec::new();
    let mut nodes: Vec<(u32, u8, u32, u32, u32, [u32; 4], u8)> = Vec::new();

    let mut off: usize = 36;
    while off <= limit && limit - off >= 2
        invariant 36 <= off <= limit <= raw.len() <= AML_MAX_TABLE_LEN,
        decreases limit - off,
    {
        let stype = raw[off];
        let slen = raw[off + 1] as usize;
        if slen < 2 || slen > limit - off {
            break;
        }
        if stype == 0 && slen >= 20 {
            let flags = le32(raw, off + 4);
            let parent = le32(raw, off + 8);
            let acpi_id = le32(raw, off + 12);
            let num_res = le32(raw, off + 16) as usize;
            let mut coffs = [0u32; 4];
            let mut ccnt: u8 = 0;
            let mut ri: usize = 0;
            while ri < num_res && ri < 4 && (ri + 1) * 4usize <= slen - 20
                invariant
                    0 <= ri <= 4,
                    ccnt <= ri,
                    36 <= off <= limit <= raw.len() <= AML_MAX_TABLE_LEN,
                    20 <= slen <= limit - off,
                decreases 4 - ri,
            {
                coffs[ri] = le32(raw, off + 20 + ri * 4usize);
                ccnt = ccnt + 1;
                ri = ri + 1;
            }
            nodes.push((off as u32, (flags % 256) as u8, parent, acpi_id, flags, coffs, ccnt));
        } else if stype == 1 && slen >= 24 {
            let flags = le32(raw, off + 4);
            let next_off = le32(raw, off + 8);
            let size = le32(raw, off + 12);
            let sets = le32(raw, off + 16);
            let ways = raw[off + 20];
            let attrs = raw[off + 21];
            let line_size = le16(raw, off + 22);
            let cache_id = if (flags & 0x80) != 0 && slen >= 28 {
                le32(raw, off + 24)
            } else {
                off as u32
            };
            caches.push(PpttCache {
                offset: off as u32,
                cache_id,
                size,
                sets,
                ways,
                line_size,
                attributes: attrs,
                next_level_off: next_off,
            });
        }
        off = off + slen;
    }

    let mut cpus: Vec<PpttCpu> = Vec::new();
    let mut ni: usize = 0;
    while ni < nodes.len()
        invariant 0 <= ni <= nodes.len(),
        decreases nodes.len() - ni,
    {
        let (noff, _, parent_off, acpi_id, flags, coffs, ccnt) = nodes[ni];
        let is_leaf = (flags & 0x08) != 0;
        let id_valid = (flags & 0x02) != 0;
        if is_leaf && id_valid {
            let is_thread = (flags & 0x04) != 0;
            let mut pkg_id: u32 = 0;
            let mut cluster_id: u32 = 0;
            let mut core_id: u32 = acpi_id;
            let mut cur_parent = parent_off;
            let mut hops: usize = 0;
            while cur_parent != 0 && hops < 16
                invariant 0 <= hops <= 16,
                decreases 16 - hops,
            {
                let mut found: Option<usize> = None;
                let mut k: usize = 0;
                while k < nodes.len()
                    invariant
                        0 <= k <= nodes.len(),
                        found.is_none() || found.unwrap() < nodes.len(),
                    decreases nodes.len() - k,
                {
                    if nodes[k].0 == cur_parent {
                        found = Some(k);
                        break;
                    }
                    k = k + 1;
                }
                let Some(pi) = found else { break; };
                let (poff, _, pparent, pacpi, pflags, _, _) = nodes[pi];
                if (pflags & 0x01) != 0 {
                    pkg_id = if (pflags & 0x02) != 0 { pacpi } else { poff };
                } else if is_thread && hops == 0 {
                    core_id = if (pflags & 0x02) != 0 { pacpi } else { poff };
                } else {
                    cluster_id = if (pflags & 0x02) != 0 { pacpi } else { poff };
                }
                cur_parent = pparent;
                hops = hops + 1;
            }
            cpus.push(PpttCpu {
                acpi_id,
                package_id: pkg_id,
                cluster_id,
                core_id: if is_thread { core_id } else { acpi_id },
                thread_id: if is_thread { noff } else { 0 },
                is_thread,
                cache_count: ccnt,
                cache_ids: coffs,
            });
        }
        ni = ni + 1;
    }
    Some(PpttInfo { cpus, caches })
}

/// Static ARM `IORT` (IO Remapping Table, ARM DEN 0049) parser.
pub fn parse_iort(raw: &[u8]) -> Option<IortInfo> {
    if raw.len() < 48 || raw.len() > AML_MAX_TABLE_LEN {
        return None;
    }
    if !(raw[0] == b'I' && raw[1] == b'O' && raw[2] == b'R' && raw[3] == b'T') {
        return None;
    }
    let tlen = le32(raw, 4) as usize;
    let limit = if tlen >= 48 && tlen <= raw.len() { tlen } else { raw.len() };
    let num_nodes = le32(raw, 36) as usize;
    let mut off = le32(raw, 40) as usize;
    if off < 48 {
        off = 48;
    }
    if off > limit {
        return Some(IortInfo { nodes: Vec::new() });
    }

    let mut nodes: Vec<IortNode> = Vec::new();
    let mut ni: usize = 0;
    while ni < num_nodes && limit - off >= 16
        invariant 0 <= ni <= num_nodes, 48 <= off <= limit <= raw.len() <= AML_MAX_TABLE_LEN,
        decreases num_nodes - ni,
    {
        let ntype = raw[off];
        let nlen = le16(raw, off + 1) as usize;
        if nlen < 16 || nlen > limit - off {
            break;
        }
        let nrev = raw[off + 3];
        let identifier = if nrev >= 1 { le32(raw, off + 4) } else { 0 };
        let num_maps = le32(raw, off + 8) as usize;
        let map_off = le32(raw, off + 12) as usize;

        let mut its_ids: Vec<u32> = Vec::new();
        let mut base_addr: u64 = 0;
        let mut pci_seg: u32 = 0;
        if ntype == 0 && nlen >= 20 {
            let its_cnt = le32(raw, off + 16) as usize;
            let mut k: usize = 0;
            while k < its_cnt && k < 256 && (k + 1) * 4usize <= nlen - 20
                invariant
                    0 <= k <= 256,
                    48 <= off <= limit <= raw.len() <= AML_MAX_TABLE_LEN,
                    20 <= nlen <= limit - off,
                decreases 256 - k,
            {
                its_ids.push(le32(raw, off + 20 + k * 4usize));
                k = k + 1;
            }
        } else if ntype == 2 && nlen >= 24 {
            pci_seg = le32(raw, off + 20);
        } else if (ntype == 4 || ntype == 3) && nlen >= 24 {
            base_addr = le64(raw, off + 16);
        }

        let mut mappings: Vec<IortMapping> = Vec::new();
        let mut mi: usize = 0;
        if map_off <= nlen {
            let mavail = nlen - map_off;
            while mi < num_maps && mi < 256 && (mi + 1) * 20usize <= mavail
                invariant
                    0 <= mi <= 256,
                    48 <= off <= limit <= raw.len() <= AML_MAX_TABLE_LEN,
                    nlen <= limit - off,
                    map_off <= nlen,
                    mavail == nlen - map_off,
                decreases 256 - mi,
            {
                let mbase = off + map_off + mi * 20usize;
                mappings.push(IortMapping {
                    input_base: le32(raw, mbase),
                    id_count: le32(raw, mbase + 4),
                    output_base: le32(raw, mbase + 8),
                    output_ref: le32(raw, mbase + 12),
                    flags: le32(raw, mbase + 16),
                });
                mi = mi + 1;
            }
        }

        nodes.push(IortNode {
            kind: ntype,
            offset: off as u32,
            identifier,
            base_addr,
            pci_seg,
            its_ids,
            mappings,
        });
        off = off + nlen;
        ni = ni + 1;
    }
    Some(IortInfo { nodes })
}

} // verus!
