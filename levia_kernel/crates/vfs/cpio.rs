// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Unpack an initramfs: the "newc" cpio format (magic 070701) that
//! usr/gen_init_cpio writes and init/initramfs.c reads -- directories,
//! regular files, symlinks and device nodes, into a directory of the VFS.
//!
//! Includes `StreamUnpacker`, which processes arbitrary chunks from a streaming
//! decompressor so unpacking `initramfs.cpio.gz` never needs a large
//! contiguous allocation.
use crate::*;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

#[derive(Default, Debug, Clone, Copy, PartialEq, Eq)]
pub struct Unpacked {
    pub files: usize,
    pub dirs: usize,
    pub links: usize,
    pub nodes: usize,
    pub bytes: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EntryMeta {
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub mtime: u64,
    pub size: usize,
    pub rdev: u32,
    pub namesize: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewcHeader {
    pub ino: u32,
    pub mode: u32,
    pub uid: u32,
    pub gid: u32,
    pub nlink: u32,
    pub mtime: u64,
    pub filesize: usize,
    pub devmajor: u32,
    pub devminor: u32,
    pub rdevmajor: u32,
    pub rdevminor: u32,
    pub namesize: usize,
    pub check: u32,
    pub padded_name: usize,
    pub data_pad: usize,
}

pub open spec fn spec_is_hex_digit(c: u8) -> bool {
    (b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f') || (b'A' <= c && c <= b'F')
}

pub open spec fn spec_hex_digit(c: u8) -> nat {
    if b'0' <= c && c <= b'9' {
        (c - b'0') as nat
    } else if b'a' <= c && c <= b'f' {
        (c - b'a' + 10) as nat
    } else if b'A' <= c && c <= b'F' {
        (c - b'A' + 10) as nat
    } else {
        0
    }
}

pub open spec fn spec_hex(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_hex(s.drop_last()) * 16 + spec_hex_digit(s.last())
    }
}

pub open spec fn spec_pow16(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        1
    } else {
        spec_pow16((n - 1) as nat) * 16
    }
}

proof fn lemma_spec_hex_bound(s: Seq<u8>)
    ensures
        spec_hex(s) < spec_pow16(s.len()),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_spec_hex_bound(s.drop_last());
        assert(spec_hex_digit(s.last()) < 16);
    }
}

proof fn lemma_pow16_8()
    ensures
        spec_pow16(8) == 0x1_0000_0000nat,
        spec_pow16(16) == 0x1_0000_0000_0000_0000nat,
{
    assert_by(spec_pow16(8) == 0x1_0000_0000nat, {
        reveal_with_fuel(spec_pow16, 9);
    });
    assert_by(spec_pow16(16) == 0x1_0000_0000_0000_0000nat, {
        reveal_with_fuel(spec_pow16, 17);
    });
}

/// Parse up to 16 ASCII hex digits into a `u64` without overflow.
pub fn hex(b: &[u8]) -> (res: Result<u64>)
    ensures
        res.is_ok() <==> (b@.len() <= 16 && forall|i: int| 0 <= i < b@.len() ==> #[trigger] spec_is_hex_digit(b@[i])),
        res.is_ok() ==> (res.unwrap() as nat) == spec_hex(b@),
        res.is_ok() && b@.len() == 8 ==> res.unwrap() <= 0xffff_ffffu64,
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if b.len() > 16 {
        return Err(EINVAL);
    }
    let mut v: u64 = 0;
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0 <= i <= b@.len() <= 16,
            (v as nat) == spec_hex(b@.take(i as int)),
            (v as nat) < spec_pow16(i as nat),
            v <= 0x0fff_ffff_ffff_ffffu64 || i == 16,
            forall|j: int| 0 <= j < i ==> #[trigger] spec_is_hex_digit(b@[j]),
        decreases b@.len() - i,
    {
        let c = b[i];
        let d: u8 = if c >= b'0' && c <= b'9' {
            c - b'0'
        } else if c >= b'a' && c <= b'f' {
            c - b'a' + 10
        } else if c >= b'A' && c <= b'F' {
            c - b'A' + 10
        } else {
            proof {
                assert(!spec_is_hex_digit(b@[i as int]));
            }
            return Err(EINVAL);
        };
        proof {
            if i == 15 {
                reveal_with_fuel(spec_pow16, 16);
                assert(spec_pow16(15) == 0x1000_0000_0000_0000nat);
            }
            assert(v <= 0x0fff_ffff_ffff_ffffu64);
            let old_v = v;
            let shifted = ((old_v << 4u64) | (d as u64)) as u64;
            assert(shifted as nat == (old_v as nat) * 16 + (d as nat)) by (bit_vector)
                requires
                    old_v <= 0x0fff_ffff_ffff_ffffu64,
                    d <= 15u8,
                    shifted == (((old_v << 4u64) | (d as u64)) as u64);
            let pref_next = b@.take((i + 1) as int);
            assert(pref_next.drop_last() =~= b@.take(i as int));
            assert(pref_next.last() == c);
            lemma_spec_hex_bound(pref_next);
            if i + 1 < 16 {
                lemma_pow16_8();
                // spec_pow16(i + 1) <= spec_pow16(15)
                assert(spec_pow16((i + 1) as nat) <= 0x1000_0000_0000_0000nat) by {
                    reveal_with_fuel(spec_pow16, 16);
                };
            }
        }
        v = (v << 4) | (d as u64);
        i += 1;
    }
    proof {
        assert(b@.take(b@.len() as int) =~= b@);
        if b@.len() == 8 {
            lemma_pow16_8();
        }
    }
    Ok(v)
}

/// Overflow-free 4-byte alignment `(n + 3) & !3`.
pub fn align4(n: usize) -> (res: Result<usize>)
    ensures
        res.is_ok() <==> n <= usize::MAX - 3,
        res.is_ok() ==> {
            let r = res.unwrap();
            (r % 4) == 0 && r >= n && r < n + 4
        },
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if n > usize::MAX - 3 {
        return Err(EINVAL);
    }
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
    Ok(r)
}

/// Number of zero padding bytes needed after `size` bytes to reach a 4-byte boundary.
pub fn data_pad4(size: usize) -> (pad: usize)
    ensures
        pad < 4,
        size <= usize::MAX - 3 ==> ((size + pad) % 4) == 0,
{
    let size64 = size as u64;
    let rem = size64 & 3u64;
    proof {
        assert(rem <= 3u64) by (bit_vector)
            requires rem == (size64 & 3u64);
    }
    let pad64 = (4u64 - rem) & 3u64;
    let pad = pad64 as usize;
    proof {
        assert(pad64 < 4u64) by (bit_vector)
            requires
                rem == (size64 & 3u64),
                pad64 == (((4u64 - rem) as u64) & 3u64);
        assert(size64 <= 0xffff_ffff_ffff_fffcu64 ==> (((size64 + pad64) as u64) % 4u64) == 0u64)
            by (bit_vector)
            requires
                rem == (size64 & 3u64),
                pad64 == (((4u64 - rem) as u64) & 3u64);
    }
    pad
}

pub open spec fn spec_is_newc_magic(h: Seq<u8>) -> bool {
    h.len() >= 6
        && h[0] == b'0' && h[1] == b'7' && h[2] == b'0'
        && h[3] == b'7' && h[4] == b'0' && (h[5] == b'1' || h[5] == b'2')
}

/// Parse a 110-byte `newc` ("070701" / "070702") cpio header without overflow or panic.
pub fn parse_newc_header(h: &[u8]) -> (res: Result<NewcHeader>)
    ensures
        res.is_ok() ==> h@.len() >= 110 && spec_is_newc_magic(h@),
        res.is_ok() ==> {
            let hdr = res.unwrap();
            hdr.namesize >= 1
                && hdr.namesize <= 0xffff_ffffusize
                && hdr.filesize <= 0xffff_ffffusize
                && hdr.padded_name >= hdr.namesize
                && hdr.padded_name <= 0x1_0000_0002usize
                && ((110 + hdr.padded_name) % 4) == 0
                && hdr.data_pad < 4
                && ((hdr.filesize + hdr.data_pad) % 4) == 0
        },
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if h.len() < 110 {
        return Err(EINVAL);
    }
    if h[0] != b'0' || h[1] != b'7' || h[2] != b'0' || h[3] != b'7' || h[4] != b'0'
        || (h[5] != b'1' && h[5] != b'2')
    {
        return Err(EINVAL);
    }
    let mut fields = [0u64; 13];
    let mut i: usize = 0;
    while i < 13
        invariant
            0 <= i <= 13,
            h@.len() >= 110,
            forall|k: int| 0 <= k < i ==> fields[k] <= 0xffff_ffffu64,
        decreases 13 - i,
    {
        let start = 6 + i * 8;
        let end = start + 8;
        let val = hex(&h[start..end])?;
        fields[i] = val;
        i += 1;
    }
    let namesize = fields[11] as usize;
    if namesize == 0 {
        return Err(EINVAL);
    }
    let filesize = fields[6] as usize;
    let aligned = align4(110 + namesize)?;
    let padded_name = aligned - 110;
    let data_pad = data_pad4(filesize);
    Ok(NewcHeader {
        ino: fields[0] as u32,
        mode: fields[1] as u32,
        uid: fields[2] as u32,
        gid: fields[3] as u32,
        nlink: fields[4] as u32,
        mtime: fields[5],
        filesize,
        devmajor: fields[7] as u32,
        devminor: fields[8] as u32,
        rdevmajor: fields[9] as u32,
        rdevminor: fields[10] as u32,
        namesize,
        check: fields[12] as u32,
        padded_name,
        data_pad,
    })
}

pub open spec fn spec_is_trailer(b: Seq<u8>) -> bool {
    b.len() == 10
        && b[0] == b'T' && b[1] == b'R' && b[2] == b'A' && b[3] == b'I' && b[4] == b'L'
        && b[5] == b'E' && b[6] == b'R' && b[7] == b'!' && b[8] == b'!' && b[9] == b'!'
}

pub fn is_trailer_name(b: &[u8]) -> (ok: bool)
    ensures ok == spec_is_trailer(b@),
{
    b.len() == 10
        && b[0] == b'T' && b[1] == b'R' && b[2] == b'A' && b[3] == b'I' && b[4] == b'L'
        && b[5] == b'E' && b[6] == b'R' && b[7] == b'!' && b[8] == b'!' && b[9] == b'!'
}

pub fn is_dot_name(b: &[u8]) -> (ok: bool)
    ensures ok <==> (b@.len() == 1 && b@[0] == b'.'),
{
    b.len() == 1 && b[0] == b'.'
}

#[derive(Clone, Copy)]
pub enum StreamState {
    Header,
    Name { meta: EntryMeta, need: usize },
    FileData { meta: EntryMeta, written: usize, pad: usize },
    SymlinkData { meta: EntryMeta, pad: usize },
    SkipData { rem: usize },
}

impl StreamState {
    pub open spec fn is_header(&self) -> bool {
        match self { StreamState::Header => true, _ => false }
    }
    pub open spec fn is_name(&self) -> bool {
        match self { StreamState::Name { .. } => true, _ => false }
    }
    pub open spec fn is_file_data(&self) -> bool {
        match self { StreamState::FileData { .. } => true, _ => false }
    }
    pub open spec fn is_symlink_data(&self) -> bool {
        match self { StreamState::SymlinkData { .. } => true, _ => false }
    }
    pub open spec fn is_skip_data(&self) -> bool {
        match self { StreamState::SkipData { .. } => true, _ => false }
    }
}

pub enum NameStep {
    SkipOrDone,
    MakeDir(EntryMeta),
    CreateEmptyFile(EntryMeta),
    StartFile(EntryMeta),
    CreateEmptySymlink(EntryMeta),
    StartSymlink,
    CreateNode(EntryMeta),
}

pub struct CpioStream {
    pub buf: Vec<u8>,
    pub off: usize,
    pub state: StreamState,
    pub sym_buf: Vec<u8>,
    pub unpacked: Unpacked,
}

impl CpioStream {
    pub open spec fn inv(&self) -> bool {
        self.off <= self.buf@.len()
            && self.buf@.len() <= usize::MAX
            && match &self.state {
                StreamState::Header => true,
                StreamState::Name { meta, need } =>
                    meta.namesize >= 1
                        && meta.namesize <= 0xffff_ffffusize
                        && meta.size <= 0xffff_ffffusize
                        && *need >= meta.namesize
                        && *need <= 0x1_0000_0002usize,
                StreamState::FileData { meta, written, pad } =>
                    meta.namesize >= 1
                        && meta.size <= 0xffff_ffffusize
                        && *written < meta.size
                        && *pad < 4,
                StreamState::SymlinkData { meta, pad } =>
                    meta.namesize >= 1
                        && meta.size <= 0xffff_ffffusize
                        && self.sym_buf@.len() < meta.size
                        && *pad < 4,
                StreamState::SkipData { rem } => *rem > 0,
            }
    }

    pub open spec fn spec_name_ready(&self) -> bool {
        match self.state {
            StreamState::Name { need, .. } => self.buf@.len() - self.off >= need,
            _ => false,
        }
    }

    pub fn new() -> (s: Self)
        ensures
            s.inv(),
            s.state.is_header(),
    {
        Self {
            buf: Vec::new(),
            off: 0,
            state: StreamState::Header,
            sym_buf: Vec::new(),
            unpacked: Unpacked { files: 0, dirs: 0, links: 0, nodes: 0, bytes: 0 },
        }
    }

    /// Compact consumed prefix if at least half of `buf` was consumed, then append `chunk`.
    pub fn push_chunk(&mut self, chunk: &[u8]) -> (res: Result<()>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).state == old(self).state,
            final(self).sym_buf == old(self).sym_buf,
            final(self).unpacked == old(self).unpacked,
    {
        if chunk.len() == 0 {
            return Ok(());
        }
        if self.off > 0 && self.off >= self.buf.len() / 2 {
            let len = self.buf.len();
            let rem = len - self.off;
            let mut i: usize = 0;
            while i < rem
                invariant
                    0 <= i <= rem,
                    self.buf@.len() == len,
                    self.off + rem == len,
                    self.sym_buf == old(self).sym_buf,
                    self.inv(),
                decreases rem - i,
            {
                let b = self.buf[self.off + i];
                self.buf[i] = b;
                i += 1;
            }
            self.buf.truncate(rem);
            self.off = 0;
        }
        if chunk.len() > usize::MAX - self.buf.len() {
            return Err(EINVAL);
        }
        self.buf.extend_from_slice(chunk);
        Ok(())
    }

    pub fn skip_zero_words(&mut self)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            final(self).state == old(self).state,
            final(self).sym_buf == old(self).sym_buf,
            final(self).unpacked == old(self).unpacked,
    {
        while self.buf.len() - self.off >= 4
            invariant
                self.inv(),
                self.state == old(self).state,
                self.sym_buf == old(self).sym_buf,
                self.unpacked == old(self).unpacked,
            decreases self.buf@.len() - self.off,
        {
            if self.buf[self.off] == 0
                && self.buf[self.off + 1] == 0
                && self.buf[self.off + 2] == 0
                && self.buf[self.off + 3] == 0
            {
                self.off += 4;
            } else {
                break;
            }
        }
    }

    /// Try to parse a 110-byte `newc` header in `Header` state.
    pub fn step_header(&mut self) -> (res: Result<bool>)
        requires
            old(self).inv(),
            old(self).state.is_header(),
        ensures
            final(self).inv(),
            res.is_ok() ==> (
                (res.unwrap() ==> final(self).state.is_name())
                && (!res.unwrap() ==> final(self).state.is_header())
            ),
    {
        self.skip_zero_words();
        if self.buf.len() - self.off < 110 {
            return Ok(false);
        }
        let hdr = parse_newc_header(&self.buf[self.off..self.off + 110])?;
        let meta = EntryMeta {
            mode: hdr.mode,
            uid: hdr.uid,
            gid: hdr.gid,
            mtime: hdr.mtime,
            size: hdr.filesize,
            rdev: mkdev(hdr.rdevmajor, hdr.rdevminor),
            namesize: hdr.namesize,
        };
        self.off += 110;
        self.state = StreamState::Name { meta, need: hdr.padded_name };
        Ok(true)
    }

    pub fn name_ready(&self) -> (ready: bool)
        requires
            self.inv(),
            self.state.is_name(),
        ensures
            ready == self.spec_name_ready(),
    {
        match self.state {
            StreamState::Name { need, .. } => self.buf.len() - self.off >= need,
            _ => false,
        }
    }

    /// Raw name bytes (excluding trailing NUL) when `Name` state has enough buffered bytes.
    pub fn name_bytes(&self) -> (name: &[u8])
        requires
            self.inv(),
            self.state.is_name(),
            self.spec_name_ready(),
        ensures
            match self.state {
                StreamState::Name { meta, .. } => name@.len() == meta.namesize - 1,
                _ => false,
            },
    {
        match self.state {
            StreamState::Name { meta, .. } => {
                &self.buf[self.off..self.off + meta.namesize - 1]
            }
            _ => &self.buf[0..0],
        }
    }

    /// Consume the buffered entry name and transition to the entry body state.
    pub fn advance_name(&mut self) -> (step: NameStep)
        requires
            old(self).inv(),
            old(self).state.is_name(),
            old(self).spec_name_ready(),
        ensures
            final(self).inv(),
            match step {
                NameStep::StartFile(m) => final(self).state.is_file_data() && m.size > 0,
                NameStep::StartSymlink => final(self).state.is_symlink_data(),
                _ => final(self).state.is_header() || final(self).state.is_skip_data(),
            },
    {
        let (meta, need) = match self.state {
            StreamState::Name { meta, need } => (meta, need),
            _ => return NameStep::SkipOrDone,
        };
        let is_special = {
            let name = &self.buf[self.off..self.off + meta.namesize - 1];
            is_trailer_name(name) || is_dot_name(name)
        };
        let data_pad = data_pad4(meta.size);
        self.off += need;
        if is_special {
            let skip = meta.size + data_pad;
            self.state = if skip == 0 {
                StreamState::Header
            } else {
                StreamState::SkipData { rem: skip }
            };
            return NameStep::SkipOrDone;
        }
        match meta.mode & S_IFMT {
            S_IFDIR => {
                self.unpacked.dirs = self.unpacked.dirs.saturating_add(1);
                let skip = meta.size + data_pad;
                self.state = if skip == 0 {
                    StreamState::Header
                } else {
                    StreamState::SkipData { rem: skip }
                };
                NameStep::MakeDir(meta)
            }
            S_IFREG => {
                self.unpacked.files = self.unpacked.files.saturating_add(1);
                self.unpacked.bytes = self.unpacked.bytes.saturating_add(meta.size);
                if meta.size == 0 {
                    self.state = StreamState::Header;
                    NameStep::CreateEmptyFile(meta)
                } else {
                    self.state = StreamState::FileData { meta, written: 0, pad: data_pad };
                    NameStep::StartFile(meta)
                }
            }
            S_IFLNK => {
                self.unpacked.links = self.unpacked.links.saturating_add(1);
                if meta.size == 0 {
                    self.state = StreamState::Header;
                    NameStep::CreateEmptySymlink(meta)
                } else {
                    self.sym_buf.clear();
                    self.state = StreamState::SymlinkData { meta, pad: data_pad };
                    NameStep::StartSymlink
                }
            }
            S_IFCHR | S_IFBLK | S_IFIFO | S_IFSOCK => {
                self.unpacked.nodes = self.unpacked.nodes.saturating_add(1);
                let skip = meta.size + data_pad;
                self.state = if skip == 0 {
                    StreamState::Header
                } else {
                    StreamState::SkipData { rem: skip }
                };
                NameStep::CreateNode(meta)
            }
            _ => {
                let skip = meta.size + data_pad;
                self.state = if skip == 0 {
                    StreamState::Header
                } else {
                    StreamState::SkipData { rem: skip }
                };
                NameStep::SkipOrDone
            }
        }
    }

    pub fn peek_file_chunk(&self) -> (chunk: &[u8])
        requires
            self.inv(),
            self.state.is_file_data(),
        ensures
            match self.state {
                StreamState::FileData { meta, written, .. } =>
                    chunk@.len() <= self.buf@.len() - self.off && chunk@.len() <= meta.size - written,
                _ => false,
            },
    {
        match self.state {
            StreamState::FileData { meta, written, .. } => {
                let avail = self.buf.len() - self.off;
                let left = meta.size - written;
                let take = if avail < left { avail } else { left };
                &self.buf[self.off..self.off + take]
            }
            _ => &self.buf[0..0],
        }
    }

    /// Consume `take` bytes of file data; returns `Some(meta)` once all `meta.size` bytes are written.
    pub fn consume_file_bytes(&mut self, take: usize) -> (done: Option<EntryMeta>)
        requires
            old(self).inv(),
            old(self).state.is_file_data(),
            match old(self).state {
                StreamState::FileData { meta, written, .. } =>
                    take <= old(self).buf@.len() - old(self).off && take <= meta.size - written,
                _ => false,
            },
        ensures
            final(self).inv(),
            done.is_some() ==> (final(self).state.is_header() || final(self).state.is_skip_data()),
            done.is_none() ==> final(self).state.is_file_data(),
    {
        let (meta, mut written, pad) = match self.state {
            StreamState::FileData { meta, written, pad } => (meta, written, pad),
            _ => return None,
        };
        self.off += take;
        written += take;
        if written < meta.size {
            self.state = StreamState::FileData { meta, written, pad };
            return None;
        }
        let skip_pad = self.buf.len() - self.off;
        if skip_pad < pad {
            let remaining = pad - skip_pad;
            self.off = self.buf.len();
            self.state = StreamState::SkipData { rem: remaining };
        } else {
            self.off += pad;
            self.state = StreamState::Header;
        }
        Some(meta)
    }

    /// Buffer symlink target bytes into `self.sym_buf`; returns `Some((target_end, meta))` when complete.
    pub fn step_symlink(&mut self) -> (done: Option<(usize, EntryMeta)>)
        requires
            old(self).inv(),
            old(self).state.is_symlink_data(),
        ensures
            final(self).inv(),
            match done {
                Some((end, _)) => end <= final(self).sym_buf@.len()
                    && (final(self).state.is_header() || final(self).state.is_skip_data()),
                None => final(self).state.is_symlink_data(),
            },
    {
        let (meta, pad) = match self.state {
            StreamState::SymlinkData { meta, pad } => (meta, pad),
            _ => return None,
        };
        let avail = self.buf.len() - self.off;
        let need = meta.size - self.sym_buf.len();
        if avail == 0 {
            return None;
        }
        let take = if avail < need { avail } else { need };
        if take > usize::MAX - self.sym_buf.len() {
            return None;
        }
        self.sym_buf.extend_from_slice(&self.buf[self.off..self.off + take]);
        self.off += take;
        if self.sym_buf.len() < meta.size {
            return None;
        }
        let mut end: usize = 0;
        while end < self.sym_buf.len() && self.sym_buf[end] != 0
            invariant
                0 <= end <= self.sym_buf@.len(),
            decreases self.sym_buf@.len() - end,
        {
            end += 1;
        }
        self.state = if pad == 0 {
            StreamState::Header
        } else {
            StreamState::SkipData { rem: pad }
        };
        Some((end, meta))
    }

    /// Skip trailing alignment/unused data bytes; returns true if more data remains in `buf`.
    pub fn step_skip(&mut self) -> (need_more: bool)
        requires
            old(self).inv(),
            old(self).state.is_skip_data(),
        ensures
            final(self).inv(),
            need_more ==> final(self).state.is_skip_data(),
            !need_more ==> final(self).state.is_header(),
    {
        let rem = match self.state {
            StreamState::SkipData { rem } => rem,
            _ => return false,
        };
        let avail = self.buf.len() - self.off;
        if avail == 0 {
            return true;
        }
        let take = if avail < rem { avail } else { rem };
        self.off += take;
        let left = rem - take;
        if left == 0 {
            self.state = StreamState::Header;
            false
        } else {
            self.state = StreamState::SkipData { rem: left };
            true
        }
    }

    pub fn finish_stream(&mut self) -> (res: Result<Unpacked>)
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if !matches!(self.state, StreamState::Header) {
            return Err(EINVAL);
        }
        self.skip_zero_words();
        let mut i = self.off;
        while i < self.buf.len()
            invariant
                self.inv(),
                self.off <= i <= self.buf@.len(),
            decreases self.buf@.len() - i,
        {
            if self.buf[i] != 0 {
                return Err(EINVAL);
            }
            i += 1;
        }
        Ok(self.unpacked)
    }
}

enum RuntimeTarget {
    None,
    File { loc: Loc, fs: crate::FsHandle },
    Symlink { path: String },
}

/// Incremental "newc" cpio unpacker fed arbitrary byte chunks.
pub struct StreamUnpacker<'a> {
    vfs: &'a Vfs,
    at: Loc,
    stream: CpioStream,
    target: RuntimeTarget,
}

impl<'a> StreamUnpacker<'a> {
    pub closed spec fn inv(&self) -> bool {
        self.stream.inv()
    }

    pub fn new(vfs: &'a Vfs, at: Loc) -> (u: Self)
        ensures
            u.inv(),
    {
        Self {
            vfs,
            at,
            stream: CpioStream::new(),
            target: RuntimeTarget::None,
        }
    }

    fn apply_meta(&self, loc: Loc, meta: EntryMeta) {
        let _ = self.vfs.fs(loc).setattr(
            loc.ino,
            &SetAttr {
                mode: None,
                uid: Some(meta.uid),
                gid: Some(meta.gid),
                size: None,
                atime: None,
                mtime: Some(meta.mtime),
            },
        );
    }

    #[verifier::exec_allows_no_decreases_clause]
    pub fn feed(&mut self, chunk: &[u8]) -> Result<()>
        requires
            old(self).inv(),
        ensures
            final(self).inv(),
    {
        if chunk.is_empty() {
            return Ok(());
        }
        self.stream.push_chunk(chunk)?;

        loop
            invariant
                self.inv(),
        {
            match self.stream.state {
                StreamState::Header => {
                    if !self.stream.step_header()? {
                        break;
                    }
                }
                StreamState::Name { .. } => {
                    if !self.stream.name_ready() {
                        break;
                    }
                    let path = {
                        let raw_name = self.stream.name_bytes();
                        if !vops::is_valid_utf8(raw_name) {
                            return Err(EINVAL);
                        }
                        let start = trim_dot_slash_start(raw_name);
                        vops::bytes_slice_to_utf8_string(&raw_name[start..])?
                    };
                    match self.stream.advance_name() {
                        NameStep::SkipOrDone => {}
                        NameStep::MakeDir(meta) => {
                            let l = match self.vfs.mkdir(self.at, &path, mode_perms(meta.mode)) {
                                Ok(l) => Some(l),
                                Err(e) => {
                                    if e == EEXIST {
                                        self.vfs.resolve(self.at, &path, false).ok()
                                    } else {
                                        return Err(e);
                                    }
                                }
                            };
                            if let Some(l) = l {
                                self.apply_meta(l, meta);
                            }
                        }
                        NameStep::CreateEmptyFile(meta) => {
                            let _ = self.vfs.unlink(self.at, &path);
                            let loc = self.vfs.mknod(self.at, &path, S_IFREG | mode_perms(meta.mode), 0)?;
                            self.apply_meta(loc, meta);
                        }
                        NameStep::StartFile(meta) => {
                            let _ = self.vfs.unlink(self.at, &path);
                            let loc = self.vfs.mknod(self.at, &path, S_IFREG | mode_perms(meta.mode), 0)?;
                            let fs = self.vfs.fs(loc);
                            self.target = RuntimeTarget::File { loc, fs };
                        }
                        NameStep::CreateEmptySymlink(meta) => {
                            let _ = self.vfs.unlink(self.at, &path);
                            self.vfs.symlink(self.at, "", &path)?;
                            if let Ok(l) = self.vfs.resolve(self.at, &path, false) {
                                self.apply_meta(l, meta);
                            }
                        }
                        NameStep::StartSymlink => {
                            let _ = self.vfs.unlink(self.at, &path);
                            self.target = RuntimeTarget::Symlink { path };
                        }
                        NameStep::CreateNode(meta) => {
                            let _ = self.vfs.unlink(self.at, &path);
                            let l = self.vfs.mknod(self.at, &path, meta.mode, meta.rdev)?;
                            self.apply_meta(l, meta);
                        }
                    }
                }
                StreamState::FileData { written, .. } => {
                    let take = {
                        let slice = self.stream.peek_file_chunk();
                        if slice.is_empty() {
                            break;
                        }
                        let (loc, fs) = match &self.target {
                            RuntimeTarget::File { loc, fs } => (*loc, fs),
                            _ => return Err(EINVAL),
                        };
                        let mut w: usize = 0;
                        while w < slice.len()
                            invariant
                                0 <= w <= slice@.len(),
                                self.inv(),
                        {
                            let off = (written as u64).saturating_add(w as u64);
                            let left = slice.len() - w;
                            let n = fs.write(loc.ino, off, &slice[w..])?;
                            if n == 0 || n > left {
                                return Err(EIO);
                            }
                            w = w + n;
                        }
                        slice.len()
                    };
                    if let Some(meta) = self.stream.consume_file_bytes(take) {
                        if let RuntimeTarget::File { loc, fs } = vops::mem_replace(&mut self.target, RuntimeTarget::None) {
                            let _ = fs.setattr(
                                loc.ino,
                                &SetAttr {
                                    mode: None,
                                    uid: Some(meta.uid),
                                    gid: Some(meta.gid),
                                    size: None,
                                    atime: None,
                                    mtime: Some(meta.mtime),
                                },
                            );
                        }
                    }
                }
                StreamState::SymlinkData { .. } => {
                    let sym = match self.stream.step_symlink() {
                        Some(v) => v,
                        None => break,
                    };
                    let (end, meta) = sym;
                    let path = match vops::mem_replace(&mut self.target, RuntimeTarget::None) {
                        RuntimeTarget::Symlink { path } => path,
                        _ => return Err(EINVAL),
                    };
                    if end > self.stream.sym_buf.len() {
                        return Err(EINVAL);
                    }
                    let target = vops::bytes_slice_to_utf8_string(&self.stream.sym_buf[..end])?;
                    self.vfs.symlink(self.at, &target, &path)?;
                    if let Ok(l) = self.vfs.resolve(self.at, &path, false) {
                        self.apply_meta(l, meta);
                    }
                }
                StreamState::SkipData { .. } => {
                    if self.stream.step_skip() {
                        break;
                    }
                }
            }
        }
        Ok(())
    }

    pub fn finish(mut self) -> Result<Unpacked>
        requires
            self.inv(),
    {
        self.stream.finish_stream()
    }
}

pub fn unpack(vfs: &Vfs, at: Loc, archive: &[u8]) -> Result<Unpacked> {
    let mut u = StreamUnpacker::new(vfs, at);
    let mut pos: usize = 0;
    while pos < archive.len()
        invariant
            0 <= pos <= archive@.len(),
            u.inv(),
        decreases archive@.len() - pos,
    {
        let rem = archive.len() - pos;
        let take = if rem < 65536 { rem } else { 65536 };
        u.feed(&archive[pos..pos + take])?;
        pos += take;
    }
    u.finish()
}

} // verus!
