// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A flattened device tree reader with no allocation.
//!
//! The kernel's first act is to ask the firmware what machine it is on, and
//! on QEMU `virt` the answer is a device tree blob handed over in `x0`. This
//! crate reads it in place: no copies, no heap, no `unsafe`. It replaces the
//! one use avos's C tree makes of libfdt at boot.
//!
//! Only what the boot path needs is implemented, and it is implemented for the
//! blobs in `testdata/`, which are exactly what the two QEMU machines the
//! harness boots hand to the kernel (`qemu-system-aarch64 -M virt,dumpdtb=`).
//! Host tests parse those; the kernel parses the live one.
#![cfg_attr(not(test), no_std)]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

global size_of usize == 8;

pub const FDT_MAGIC: u32 = 0xd00d_feed;
pub const FDT_BEGIN_NODE: u32 = 1;
pub const FDT_END_NODE: u32 = 2;
pub const FDT_PROP: u32 = 3;
pub const FDT_NOP: u32 = 4;
pub const FDT_END: u32 = 9;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    BadMagic,
    Truncated,
    Malformed,
    Unsupported,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FdtHeader {
    pub total_size: usize,
    pub off_struct: usize,
    pub size_struct: usize,
    pub off_strings: usize,
    pub size_strings: usize,
}

/// One entry of an `interrupts` property in the GIC binding:
/// (type: 0 = SPI, 1 = PPI; number; flags).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GicInterrupt {
    pub is_ppi: bool,
    pub number: u32,
    pub flags: u32,
}

pub open spec fn spec_be32(b: Seq<u8>, off: int) -> u32 {
    (((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32))
}

pub open spec fn spec_be64(b: Seq<u8>, off: int) -> u64 {
    ((spec_be32(b, off) as u64) << 32) | (spec_be32(b, off + 4) as u64)
}

/// Big-endian 32-bit read with overflow-free bounds check.
pub fn be32(b: &[u8], off: usize) -> (res: Result<u32, Error>)
    ensures
        res.is_ok() <==> (off + 4 <= b@.len()),
        res.is_ok() ==> res.unwrap() == spec_be32(b@, off as int),
        res.is_err() ==> res.unwrap_err() == Error::Truncated,
{
    if off > b.len() || b.len() - off < 4 {
        return Err(Error::Truncated);
    }
    let v = ((b[off] as u32) << 24)
        | ((b[off + 1] as u32) << 16)
        | ((b[off + 2] as u32) << 8)
        | (b[off + 3] as u32);
    Ok(v)
}

/// Align `n` up to a 4-byte boundary without arithmetic overflow.
pub fn checked_align4(n: usize) -> (res: Option<usize>)
    ensures
        res.is_some() <==> n <= usize::MAX - 3,
        res.is_some() ==> {
            let r = res.unwrap();
            (r % 4) == 0 && r >= n && r < n + 4
        },
{
    if n > usize::MAX - 3 {
        None
    } else {
        let n64 = n as u64;
        let r64 = (n64 + 3u64) & !3u64;
        let r = r64 as usize;
        proof {
            assert((r64 & 3u64) == 0u64 && (r64 % 4u64) == 0u64 && r64 >= n64 && r64 < n64 + 4u64)
                by (bit_vector)
                requires
                    n64 <= 0xffff_ffff_ffff_fffcu64,
                    r64 == (((n64 + 3u64) as u64) & !3u64);
        }
        Some(r)
    }
}

/// Validate the FDT v17+ header and locate the structure and strings blocks.
pub fn parse_header(blob: &[u8]) -> (res: Result<FdtHeader, Error>)
    ensures
        res.is_ok() ==> blob@.len() >= 40,
        res.is_ok() ==> spec_be32(blob@, 0) == FDT_MAGIC,
        res.is_ok() ==> spec_be32(blob@, 20) >= 17u32,
        res.is_ok() ==> {
            let h = res.unwrap();
            h.off_struct + h.size_struct <= blob@.len()
                && h.off_strings + h.size_strings <= blob@.len()
        },
{
    let magic = be32(blob, 0)?;
    if magic != FDT_MAGIC {
        return Err(Error::BadMagic);
    }
    let total = be32(blob, 4)? as usize;
    let off_struct = be32(blob, 8)? as usize;
    let off_strings = be32(blob, 12)? as usize;
    let version = be32(blob, 20)?;
    let size_strings = be32(blob, 32)? as usize;
    let size_struct = be32(blob, 36)? as usize;
    if version < 17 {
        return Err(Error::Unsupported);
    }
    let struct_end = match off_struct.checked_add(size_struct) {
        Some(e) if e <= blob.len() => e,
        _ => return Err(Error::Truncated),
    };
    let strings_end = match off_strings.checked_add(size_strings) {
        Some(e) if e <= blob.len() => e,
        _ => return Err(Error::Truncated),
    };
    let _ = (struct_end, strings_end);
    Ok(FdtHeader {
        total_size: total,
        off_struct,
        size_struct,
        off_strings,
        size_strings,
    })
}

/// Big-endian 64-bit read with overflow-free bounds check.
pub fn parse_be64(b: &[u8], off: usize) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (off + 8 <= b@.len()),
        res.is_some() ==> res.unwrap() == spec_be64(b@, off as int),
{
    if off > b.len() || b.len() - off < 8 {
        return None;
    }
    let hi = match be32(b, off) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let lo = match be32(b, off + 4) {
        Ok(v) => v,
        Err(_) => return None,
    };
    Some(((hi as u64) << 32) | (lo as u64))
}

/// Decode two-cell `reg` `(addr, size)` pair `index` without overflow.
pub fn parse_reg_pair(data: &[u8], index: usize) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() <==> ((index as int) * 16 + 16 <= data@.len()),
        res.is_some() ==> {
            let (addr, size) = res.unwrap();
            let off = (index as int) * 16;
            addr == spec_be64(data@, off) && size == spec_be64(data@, off + 8)
        },
{
    let dlen = data.len();
    let off = match index.checked_mul(16) {
        Some(v) => v,
        None => return None,
    };
    if off > dlen || dlen - off < 16 {
        return None;
    }
    let addr = parse_be64(data, off)?;
    let size = parse_be64(data, off + 8)?;
    Some((addr, size))
}

/// Decode one three-cell GIC interrupt specifier starting at `off`.
pub fn parse_gic_cell_triple(data: &[u8], off: usize) -> (res: Option<GicInterrupt>)
    ensures
        res.is_some() <==> (off + 12 <= data@.len()),
        res.is_some() ==> {
            let gi = res.unwrap();
            gi.is_ppi == (spec_be32(data@, off as int) == 1u32)
                && gi.number == spec_be32(data@, off as int + 4)
                && gi.flags == spec_be32(data@, off as int + 8)
        },
{
    if off > data.len() || data.len() - off < 12 {
        return None;
    }
    let kind = match be32(data, off) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let number = match be32(data, off + 4) {
        Ok(v) => v,
        Err(_) => return None,
    };
    let flags = match be32(data, off + 8) {
        Ok(v) => v,
        Err(_) => return None,
    };
    Some(GicInterrupt {
        is_ppi: kind == 1,
        number,
        flags,
    })
}

impl GicInterrupt {
    /// Checked GIC INTID: PPIs start at 16, SPIs at 32. Returns `None` on u32 overflow.
    pub fn checked_intid(&self) -> (res: Option<u32>)
        ensures
            self.is_ppi ==> (res.is_some() <==> self.number <= u32::MAX - 16),
            !self.is_ppi ==> (res.is_some() <==> self.number <= u32::MAX - 32),
            res.is_some() ==> res.unwrap() == if self.is_ppi { 16 + self.number } else { 32 + self.number },
    {
        if self.is_ppi {
            self.number.checked_add(16)
        } else {
            self.number.checked_add(32)
        }
    }

    /// The INTID the GIC uses: PPIs are numbered from 16, SPIs from 32.
    pub fn intid(&self) -> (id: u32)
        ensures
            self.is_ppi && self.number <= u32::MAX - 16 ==> id == 16 + self.number,
            !self.is_ppi && self.number <= u32::MAX - 32 ==> id == 32 + self.number,
    {
        if self.is_ppi {
            self.number.saturating_add(16)
        } else {
            self.number.saturating_add(32)
        }
    }
}

/// A parsed-in-place blob. Cheap to copy; it is two slices.
#[derive(Clone, Copy)]
pub struct Fdt<'a> {
    structs: &'a [u8],
    strings: &'a [u8],
    total_size: usize,
}

/// One node: its raw NUL-free name bytes and where its body starts in the structure block.
#[derive(Clone, Copy, Debug)]
pub struct Node<'a> {
    pub name: &'a [u8],
    pub depth: usize,
    body: usize,
}

impl<'a> Node<'a> {
    pub closed spec fn spec_body(&self) -> usize {
        self.body
    }

    pub fn name(&self) -> &'a [u8] {
        self.name
    }

    pub closed spec fn spec_depth(&self) -> usize {
        self.depth
    }

    pub fn depth(&self) -> (d: usize)
        ensures
            d == self.spec_depth(),
    {
        self.depth
    }
}

/// One property, raw.
#[derive(Clone, Copy, Debug)]
pub struct Prop<'a> {
    pub name: &'a [u8],
    pub data: &'a [u8],
}

fn slice_bytes_eq(a: &[u8], b: &[u8]) -> (eq: bool)
    ensures
        eq <==> (a@ =~= b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    let n = a.len();
    while i < n
        invariant
            n == a@.len(),
            n == b@.len(),
            0 <= i <= n,
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases n - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

pub fn cstr_bytes<'a>(b: &'a [u8], off: usize) -> (res: Result<&'a [u8], Error>)
    ensures
        res.is_ok() ==> off + res.unwrap()@.len() + 1 <= b@.len(),
{
    if off > b.len() {
        return Err(Error::Truncated);
    }
    let mut i = off;
    let n = b.len();
    while i < n && b[i] != 0
        invariant
            n == b@.len(),
            off <= i <= n,
        decreases n - i,
    {
        i += 1;
    }
    if i >= n {
        return Err(Error::Malformed);
    }
    Ok(&b[off..i])
}

impl<'a> Fdt<'a> {
    /// Validate the header and locate the two blocks. `blob` may be longer
    /// than the tree (QEMU pads to a megabyte); `total_size()` says how much
    /// of it is real.
    pub fn new(blob: &'a [u8]) -> Result<Self, Error> {
        let h = parse_header(blob)?;
        let struct_end = h.off_struct.checked_add(h.size_struct).ok_or(Error::Truncated)?;
        let strings_end = h.off_strings.checked_add(h.size_strings).ok_or(Error::Truncated)?;
        if struct_end > blob.len() || strings_end > blob.len() {
            return Err(Error::Truncated);
        }
        let structs = &blob[h.off_struct..struct_end];
        let strings = &blob[h.off_strings..strings_end];
        Ok(Fdt { structs, strings, total_size: h.total_size })
    }

    /// Ghost length of the structure block.
    pub closed spec fn spec_structs_len(&self) -> nat {
        self.structs@.len()
    }

    /// Bytes the tree actually occupies, from its own header.
    pub fn total_size(&self) -> usize {
        self.total_size
    }

    /// Cursor over every node in the tree, in document order, with its depth.
    pub fn nodes(&self) -> (res: Nodes<'a>)
        ensures
            res.spec_fdt() == *self,
            res.spec_pos() == 0,
            res.spec_wf(),
    {
        Nodes { fdt: *self, pos: 0, depth: 0 }
    }

    /// The node at an absolute path such as `/chosen` or `/cpus/cpu@0`.
    pub fn find(&self, path: &str) -> Option<Node<'a>> {
        let pb = path.as_bytes();
        let plen = pb.len();
        let mut p: usize = 0;
        while p < plen && pb[p] == b'/'
            invariant
                plen == pb@.len(),
                0 <= p <= plen,
            decreases plen - p,
        {
            p += 1;
        }
        if p == plen {
            let mut it = self.nodes();
            return it.next_node();
        }
        let mut seg_s = p;
        let mut seg_e = p;
        while seg_e < plen && pb[seg_e] != b'/'
            invariant
                plen == pb@.len(),
                seg_s <= seg_e <= plen,
            decreases plen - seg_e,
        {
            seg_e += 1;
        }
        let mut depth: usize = 2;
        let mut it = self.nodes();
        while let Some(n) = it.next_node()
            invariant
                it.fdt == *self,
                it.pos <= self.structs@.len(),
                plen == pb@.len(),
                seg_s <= seg_e <= plen,
            decreases self.structs@.len() - it.pos,
        {
            if n.depth == depth && slice_bytes_eq(n.name, &pb[seg_s..seg_e]) {
                let mut np = seg_e;
                while np < plen && pb[np] == b'/'
                    invariant
                        plen == pb@.len(),
                        seg_e <= np <= plen,
                    decreases plen - np,
                {
                    np += 1;
                }
                if np == plen {
                    return Some(n);
                }
                let next_s = np;
                let mut next_e = np;
                while next_e < plen && pb[next_e] != b'/'
                    invariant
                        plen == pb@.len(),
                        next_s <= next_e <= plen,
                    decreases plen - next_e,
                {
                    next_e += 1;
                }
                seg_s = next_s;
                seg_e = next_e;
                if depth == usize::MAX {
                    return None;
                }
                depth += 1;
            }
        }
        None
    }

    /// The first node whose `compatible` list contains `compat`.
    pub fn find_compatible(&self, compat: &str) -> Option<Node<'a>> {
        let mut it = self.nodes();
        self.next_compatible(&mut it, compat)
    }

    /// Advance `nodes` to the next node whose `compatible` list contains `compat`.
    pub fn next_compatible(&self, nodes: &mut Nodes<'a>, compat: &str) -> (res: Option<Node<'a>>)
        requires
            old(nodes).spec_fdt() == *self,
            old(nodes).spec_wf(),
        ensures
            final(nodes).spec_fdt() == *self,
            final(nodes).spec_wf(),
            res.is_some() ==> final(nodes).spec_pos() > old(nodes).spec_pos(),
    {
        loop
            invariant
                nodes.fdt == *self,
                nodes.pos <= self.structs@.len(),
                nodes.spec_pos() >= old(nodes).spec_pos(),
            decreases self.structs@.len() - nodes.pos,
        {
            match nodes.next_node() {
                Some(n) => {
                    if self.node_is_compatible(n, compat) {
                        return Some(n);
                    }
                }
                None => return None,
            }
        }
    }

    pub fn node_is_compatible(&self, n: Node<'a>, compat: &str) -> bool {
        let target = compat.as_bytes();
        match self.prop(n, "compatible") {
            Some(p) => {
                let mut it = p.strings();
                while let Some(s) = it.next_bytes()
                    invariant
                        it.data == p.data,
                        it.pos <= p.data@.len(),
                    decreases p.data@.len() - it.pos,
                {
                    if slice_bytes_eq(s, target) {
                        return true;
                    }
                }
                false
            }
            None => false,
        }
    }

    /// Cursor over the properties of `n`.
    pub fn props(&self, n: Node<'a>) -> (res: Props<'a>)
        ensures
            res.spec_fdt() == *self,
            n.spec_body() <= self.spec_structs_len() ==> res.spec_pos() == n.spec_body(),
            res.spec_pos() <= self.spec_structs_len(),
            res.spec_wf(),
    {
        let pos = if n.body <= self.structs.len() { n.body } else { self.structs.len() };
        Props { fdt: *self, pos }
    }

    /// One property by name.
    pub fn prop(&self, n: Node<'a>, name: &str) -> Option<Prop<'a>> {
        let target = name.as_bytes();
        if n.body > self.structs.len() {
            return None;
        }
        let mut it = self.props(n);
        while let Some(p) = it.next_prop()
            invariant
                it.fdt == *self,
                it.pos <= self.structs@.len(),
            decreases self.structs@.len() - it.pos,
        {
            if slice_bytes_eq(p.name, target) {
                return Some(p);
            }
        }
        None
    }

    /// `reg` as `(addr, size)` pairs, assuming two-cell addresses and sizes.
    pub fn reg(&self, n: Node<'a>, index: usize) -> Option<(u64, u64)> {
        let p = self.prop(n, "reg")?;
        parse_reg_pair(p.data, index)
    }
}

pub struct Nodes<'a> {
    fdt: Fdt<'a>,
    pos: usize,
    depth: usize,
}

impl<'a> Nodes<'a> {
    pub closed spec fn spec_fdt(&self) -> Fdt<'a> {
        self.fdt
    }

    pub closed spec fn spec_pos(&self) -> usize {
        self.pos
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_pos() <= self.spec_fdt().spec_structs_len()
    }

    pub fn next_node(&mut self) -> (res: Option<Node<'a>>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_fdt() == old(self).spec_fdt(),
            final(self).spec_wf(),
            res.is_some() ==> final(self).spec_pos() > old(self).spec_pos(),
    {
        let s = self.fdt.structs;
        let slen = s.len();
        while self.pos <= slen
            invariant
                s == self.fdt.structs,
                slen == s@.len(),
                0 <= self.pos <= slen,
                self.pos >= old(self).pos,
            decreases slen - self.pos,
        {
            let Ok(tok) = be32(s, self.pos) else {
                return None;
            };
            match tok {
                FDT_BEGIN_NODE => {
                    let Some(name_off) = self.pos.checked_add(4) else { return None; };
                    let Ok(name) = cstr_bytes(s, name_off) else { return None; };
                    let Some(end1) = name_off.checked_add(name.len()) else { return None; };
                    let Some(end) = end1.checked_add(1) else { return None; };
                    let Some(body) = checked_align4(end) else { return None; };
                    if body > slen || self.depth == usize::MAX {
                        return None;
                    }
                    self.depth += 1;
                    let n = Node { name, depth: self.depth, body };
                    self.pos = body;
                    return Some(n);
                }
                FDT_END_NODE => {
                    self.depth = self.depth.saturating_sub(1);
                    let Some(next) = self.pos.checked_add(4) else { return None; };
                    if next > slen {
                        return None;
                    }
                    self.pos = next;
                }
                FDT_PROP => {
                    let Some(len_off) = self.pos.checked_add(4) else { return None; };
                    let Ok(len_u32) = be32(s, len_off) else { return None; };
                    let len = len_u32 as usize;
                    let Some(hdr_end) = self.pos.checked_add(12) else { return None; };
                    let Some(end) = hdr_end.checked_add(len) else { return None; };
                    let Some(next) = checked_align4(end) else { return None; };
                    if next > slen {
                        return None;
                    }
                    self.pos = next;
                }
                FDT_NOP => {
                    let Some(next) = self.pos.checked_add(4) else { return None; };
                    if next > slen {
                        return None;
                    }
                    self.pos = next;
                }
                _ => return None,
            }
        }
        None
    }
}

pub struct Props<'a> {
    fdt: Fdt<'a>,
    pos: usize,
}

impl<'a> Props<'a> {
    pub closed spec fn spec_fdt(&self) -> Fdt<'a> {
        self.fdt
    }

    pub closed spec fn spec_pos(&self) -> usize {
        self.pos
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_pos() <= self.spec_fdt().spec_structs_len()
    }

    pub fn next_prop(&mut self) -> (res: Option<Prop<'a>>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_fdt() == old(self).spec_fdt(),
            final(self).spec_wf(),
            res.is_some() ==> final(self).spec_pos() > old(self).spec_pos(),
    {
        let s = self.fdt.structs;
        let slen = s.len();
        while self.pos <= slen
            invariant
                s == self.fdt.structs,
                slen == s@.len(),
                0 <= self.pos <= slen,
                self.pos >= old(self).pos,
            decreases slen - self.pos,
        {
            let Ok(tok) = be32(s, self.pos) else {
                return None;
            };
            match tok {
                FDT_PROP => {
                    let Some(len_off) = self.pos.checked_add(4) else { return None; };
                    let Some(name_off) = self.pos.checked_add(8) else { return None; };
                    let Some(data_start) = self.pos.checked_add(12) else { return None; };
                    let Ok(len_u32) = be32(s, len_off) else { return None; };
                    let Ok(nameoff_u32) = be32(s, name_off) else { return None; };
                    let len = len_u32 as usize;
                    let nameoff = nameoff_u32 as usize;
                    let Some(data_end) = data_start.checked_add(len) else { return None; };
                    if data_end > slen {
                        return None;
                    }
                    let data = &s[data_start..data_end];
                    let Ok(name) = cstr_bytes(self.fdt.strings, nameoff) else { return None; };
                    let Some(next) = checked_align4(data_end) else { return None; };
                    if next > slen {
                        return None;
                    }
                    self.pos = next;
                    return Some(Prop { name, data });
                }
                FDT_NOP => {
                    let Some(next) = self.pos.checked_add(4) else { return None; };
                    if next > slen {
                        return None;
                    }
                    self.pos = next;
                }
                _ => return None,
            }
        }
        None
    }
}

pub struct PropStrings<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> PropStrings<'a> {
    pub closed spec fn spec_data(&self) -> &'a [u8] {
        self.data
    }

    pub closed spec fn spec_pos(&self) -> usize {
        self.pos
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_pos() <= self.spec_data()@.len()
    }

    pub fn next_bytes(&mut self) -> (res: Option<&'a [u8]>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_data() == old(self).spec_data(),
            final(self).spec_wf(),
            res.is_some() ==> final(self).spec_pos() > old(self).spec_pos(),
    {
        let n = self.data.len();
        while self.pos < n && self.data[self.pos] == 0
            invariant
                n == self.data@.len(),
                self.pos <= n,
                self.pos >= old(self).pos,
            decreases n - self.pos,
        {
            self.pos += 1;
        }
        if self.pos >= n {
            return None;
        }
        let s = self.pos;
        while self.pos < n && self.data[self.pos] != 0
            invariant
                n == self.data@.len(),
                s < n,
                s <= self.pos <= n,
                self.pos >= old(self).pos,
                self.data@[s as int] != 0,
            decreases n - self.pos,
        {
            self.pos += 1;
        }
        Some(&self.data[s..self.pos])
    }
}

pub struct PropCells<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> PropCells<'a> {
    pub closed spec fn spec_data(&self) -> &'a [u8] {
        self.data
    }

    pub closed spec fn spec_pos(&self) -> usize {
        self.pos
    }

    pub open spec fn spec_wf(&self) -> bool {
        self.spec_pos() <= self.spec_data()@.len()
    }

    pub fn next_u32(&mut self) -> (res: Option<u32>)
        requires
            old(self).spec_wf(),
        ensures
            final(self).spec_data() == old(self).spec_data(),
            final(self).spec_wf(),
            res.is_some() ==> final(self).spec_pos() > old(self).spec_pos(),
    {
        let dlen = self.data.len();
        if self.pos > dlen || dlen - self.pos < 4 {
            return None;
        }
        let Ok(v) = be32(self.data, self.pos) else {
            return None;
        };
        self.pos += 4;
        Some(v)
    }
}

impl<'a> Prop<'a> {
    /// The value as NUL-terminated bytes, if present.
    pub fn as_cstr_bytes(&self) -> Option<&'a [u8]> {
        let mut i: usize = 0;
        let n = self.data.len();
        while i < n && self.data[i] != 0
            invariant
                n == self.data@.len(),
                0 <= i <= n,
            decreases n - i,
        {
            i += 1;
        }
        if i >= n {
            None
        } else {
            Some(&self.data[0..i])
        }
    }

    /// A stringlist (`compatible`), one item at a time.
    pub fn strings(&self) -> (res: PropStrings<'a>)
        ensures
            res.spec_data() == self.data,
            res.spec_pos() == 0,
            res.spec_wf(),
    {
        PropStrings { data: self.data, pos: 0 }
    }

    /// The value as big-endian u32 cells.
    pub fn cells(&self) -> (res: PropCells<'a>)
        ensures
            res.spec_data() == self.data,
            res.spec_pos() == 0,
            res.spec_wf(),
    {
        PropCells { data: self.data, pos: 0 }
    }

    /// First big-endian u32 cell, if at least 4 bytes.
    pub fn first_u32(&self) -> Option<u32> {
        be32(self.data, 0).ok()
    }

    /// Number of complete 32-bit cells.
    pub fn cells_count(&self) -> usize {
        self.data.len() / 4
    }

    /// Cell at `index`.
    pub fn cell(&self, index: usize) -> Option<u32> {
        let off = index.checked_mul(4)?;
        be32(self.data, off).ok()
    }

    /// GIC interrupt specifier at `index`.
    pub fn nth_gic_interrupt(&self, index: usize) -> Option<GicInterrupt> {
        let off = index.checked_mul(12)?;
        parse_gic_cell_triple(self.data, off)
    }
}

} // verus!

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
