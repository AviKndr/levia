// SPDX-License-Identifier: Apache-2.0
//! Verified read-only EROFS filesystem (`fs/erofs/`) supporting flat, inline,
//! chunk-based, and LZ4-compressed files, directories, symlinks, and short/long xattrs.
extern crate alloc;

use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use vfs::errno::*;
use vfs::vops::{
    bytes_eq, bytes_slice_to_utf8_string, slice_copy, slice_fill, u16_from_le, u32_from_le,
    u64_from_le, vec_set, vec_zeroed,
};
use vfs::{
    alloc_sb_id, dtype_of, Attr, AttrExt, DirEntry, FileSystem, FsOp, FsOpReply, Ino, SetAttr,
    StatFs, S_IFDIR, S_IFLNK, S_IFMT, S_IFREG,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const EROFS_SUPER_MAGIC: u64 = 0xE0F5_E1E2;
pub const EROFS_SUPER_OFFSET: u64 = 1024;
pub const EROFS_SUPER_LEN: usize = 128;

pub const EROFS_INODE_FLAT_PLAIN: u16 = 0;
pub const EROFS_INODE_FLAT_COMPRESSION_LEGACY: u16 = 1;
pub const EROFS_INODE_FLAT_INLINE: u16 = 2;
pub const EROFS_INODE_FLAT_COMPRESSION: u16 = 3;
pub const EROFS_INODE_CHUNK_BASED: u16 = 4;

pub const EROFS_FEATURE_INCOMPAT_ZERO_PADDING: u32 = 0x0000_0001;
pub const EROFS_FEATURE_INCOMPAT_XATTR_PREFIXES: u32 = 0x0000_0040;

pub const EROFS_CHUNK_FORMAT_BLKBITS_MASK: u16 = 0x001f;
pub const EROFS_CHUNK_FORMAT_INDEXES: u16 = 0x0020;

pub const Z_EROFS_ADVISE_COMPACTED_2B: u16 = 0x0001;
pub const Z_EROFS_ADVISE_BIG_PCLUSTER_1: u16 = 0x0002;
pub const Z_EROFS_ADVISE_BIG_PCLUSTER_2: u16 = 0x0004;
pub const Z_EROFS_ADVISE_INLINE_PCLUSTER: u16 = 0x0008;

pub const Z_EROFS_LCLUSTER_TYPE_PLAIN: u16 = 0;
pub const Z_EROFS_LCLUSTER_TYPE_HEAD1: u16 = 1;
pub const Z_EROFS_LCLUSTER_TYPE_NONHEAD: u16 = 2;
pub const Z_EROFS_LCLUSTER_TYPE_HEAD2: u16 = 3;

pub const EROFS_NULL_ADDR: u32 = 0xffff_ffff;

pub trait ErofsReader: Send + Sync {
    fn read_at(&self, off: u64, out: &mut [u8]) -> Result<usize, i32>;
    fn size(&self) -> u64;
    fn shrink(&self, _target_pages: usize) -> usize {
        0
    }
}

#[derive(Clone)]
struct XattrLongPrefix {
    base_index: u8,
    infix: String,
}

#[derive(Clone)]
struct ErofsInodeMeta {
    is_ext: bool,
    datalayout: u16,
    xattr_icount: u16,
    mode: u32,
    nlink: u32,
    size: u64,
    raw_blkaddr: u32,
    chunk_format: u16,
    uid: u32,
    gid: u32,
    mtime: u64,
    mtime_nsec: u32,
    inode_off: u64,
}

#[derive(Clone)]
struct LclusterInfo {
    kind: u16,
    clusterofs: u16,
    delta0: u16,
    blkaddr: u32,
}

fn copy_to_vec(dst: &mut Vec<u8>, d_off: usize, src: &[u8], s_off: usize, len: usize)
    requires
        d_off + len <= old(dst)@.len(),
        s_off + len <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dmax = dst.len();
    let _smax = src.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len,
            dst@.len() == old(dst)@.len() == _dmax,
            src@.len() == _smax,
            d_off + len <= _dmax,
            s_off + len <= _smax,
        decreases len - i,
    {
        vec_set(dst, d_off + i, src[s_off + i]);
        i += 1;
    }
}

fn read_exact_vec(reader: &dyn ErofsReader, off: u64, len: usize) -> (res: Result<Vec<u8>, i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == len,
{
    let mut v = vec_zeroed(len);
    read_exact_reader(reader, off, v.as_mut_slice())?;
    if v.len() != len {
        return Err(EIO);
    }
    Ok(v)
}

fn le16(b: &[u8], off: usize) -> u16 {
    if off <= b.len() && b.len() - off >= 2 {
        u16_from_le([b[off], b[off + 1]])
    } else {
        0
    }
}

fn le32(b: &[u8], off: usize) -> u32 {
    if off <= b.len() && b.len() - off >= 4 {
        u32_from_le([b[off], b[off + 1], b[off + 2], b[off + 3]])
    } else {
        0
    }
}

fn le64(b: &[u8], off: usize) -> u64 {
    if off <= b.len() && b.len() - off >= 8 {
        u64_from_le([
            b[off], b[off + 1], b[off + 2], b[off + 3],
            b[off + 4], b[off + 5], b[off + 6], b[off + 7],
        ])
    } else {
        0
    }
}

fn round_up_usize(x: usize, align: usize) -> usize {
    if align <= 1 {
        return x;
    }
    let rem = x % align;
    if rem == 0 {
        x
    } else {
        x.saturating_add(align - rem)
    }
}

fn round_up_u64(x: u64, align: u64) -> u64 {
    if align <= 1 {
        return x;
    }
    let rem = x % align;
    if rem == 0 {
        x
    } else {
        x.saturating_add(align - rem)
    }
}

fn read_exact_reader(reader: &dyn ErofsReader, off: u64, out: &mut [u8]) -> Result<(), i32> {
    let total = out.len();
    let mut done: usize = 0;
    while done < total
        invariant
            0 <= done <= total,
            total == out@.len(),
        decreases total - done,
    {
        let pos = off.saturating_add(done as u64);
        let n = reader.read_at(pos, &mut out[done..total])?;
        if n == 0 {
            return Err(EIO);
        }
        if n > total - done {
            done = total;
        } else {
            done += n;
        }
    }
    Ok(())
}

/// Pure-Rust Verus-verified raw LZ4 block decompressor for EROFS pclusters.
/// If `zero_pad` is true, strips leading `0x00` bytes (`EROFS_FEATURE_INCOMPAT_ZERO_PADDING`).
pub fn erofs_lz4_decompress(
    src: &[u8],
    dst: &mut [u8],
    expected_out: usize,
    zero_pad: bool,
) -> Result<usize, i32> {
    if expected_out > dst.len() {
        return Err(EINVAL);
    }
    let slen = src.len();
    let mut si: usize = 0;
    if zero_pad {
        while si < slen && src[si] == 0
            invariant 0 <= si <= slen, slen == src@.len(),
            decreases slen - si,
        {
            si += 1;
        }
    }
    let mut di: usize = 0;
    while si < slen && di < expected_out
        invariant
            0 <= si <= slen,
            slen == src@.len(),
            0 <= di <= expected_out,
            expected_out <= dst@.len(),
        decreases slen - si, expected_out - di,
    {
        let ghost si0 = si;
        let tok = src[si];
        si += 1;
        let mut lit_len: usize = (tok >> 4) as usize;
        if lit_len == 15 {
            let mut ext_guard: usize = 0;
            while ext_guard < 16_384
                invariant
                    si0 < si <= slen,
                    slen == src@.len(),
                    0 <= ext_guard <= 16_384,
                decreases 16_384 - ext_guard,
            {
                if si >= slen {
                    return Err(EIO);
                }
                let b = src[si] as usize;
                si += 1;
                lit_len = lit_len.saturating_add(b);
                ext_guard += 1;
                if b != 255 {
                    break;
                }
            }
        }
        if lit_len > slen - si {
            return Err(EIO);
        }
        let rem_lit = expected_out - di;
        let copy_lit = if lit_len > rem_lit { rem_lit } else { lit_len };
        if copy_lit > 0 {
            slice_copy(&mut dst[di..di + copy_lit], &src[si..si + copy_lit]);
            di += copy_lit;
        }
        si += lit_len;
        if di == expected_out || si >= slen {
            break;
        }
        if slen - si < 2 {
            return Err(EIO);
        }
        let m_off = (src[si] as usize) | ((src[si + 1] as usize) << 8);
        si += 2;
        if m_off == 0 || m_off > di {
            return Err(EIO);
        }
        let mut match_len: usize = ((tok & 0x0f) as usize).saturating_add(4);
        if (tok & 0x0f) == 15 {
            let mut ext_guard2: usize = 0;
            while ext_guard2 < 16_384
                invariant
                    si0 < si <= slen,
                    slen == src@.len(),
                    0 <= ext_guard2 <= 16_384,
                decreases 16_384 - ext_guard2,
            {
                if si >= slen {
                    return Err(EIO);
                }
                let b = src[si] as usize;
                si += 1;
                match_len = match_len.saturating_add(b);
                ext_guard2 += 1;
                if b != 255 {
                    break;
                }
            }
        }
        let rem_di = expected_out - di;
        let copy_len = if match_len > rem_di { rem_di } else { match_len };
        let mut mi: usize = 0;
        if m_off >= 8 && copy_len >= 8 {
            let fast_end = copy_len - 8;
            while mi <= fast_end
                invariant
                    0 <= mi <= copy_len,
                    fast_end + 8 == copy_len,
                    di + copy_len <= expected_out <= dst@.len(),
                    m_off >= 8,
                    m_off <= di,
                decreases copy_len - mi,
            {
                let pos_dst = di + mi;
                let src_base = pos_dst - m_off;
                dst[pos_dst] = dst[src_base];
                dst[pos_dst + 1] = dst[src_base + 1];
                dst[pos_dst + 2] = dst[src_base + 2];
                dst[pos_dst + 3] = dst[src_base + 3];
                dst[pos_dst + 4] = dst[src_base + 4];
                dst[pos_dst + 5] = dst[src_base + 5];
                dst[pos_dst + 6] = dst[src_base + 6];
                dst[pos_dst + 7] = dst[src_base + 7];
                mi += 8;
            }
        }
        while mi < copy_len
            invariant
                0 <= mi <= copy_len,
                di + copy_len <= expected_out <= dst@.len(),
                m_off > 0,
                m_off <= di,
            decreases copy_len - mi,
        {
            let pos_dst = di + mi;
            let b = dst[pos_dst - m_off];
            dst[pos_dst] = b;
            mi += 1;
        }
        di += copy_len;
    }
    if di < expected_out {
        return Err(EIO);
    }
    Ok(di)
}

fn std_xattr_prefix(idx: u8) -> &'static str {
    match idx {
        1 => "user.",
        2 => "system.posix_acl_access",
        3 => "system.posix_acl_default",
        4 => "trusted.",
        5 => "lustre.",
        6 => "security.",
        _ => "",
    }
}

fn std_dtype_from_erofs(ft: u8, mode: u32) -> u8 {
    match ft {
        1 => 8,  // REG
        2 => 4,  // DIR
        3 => 2,  // CHR
        4 => 6,  // BLK
        5 => 1,  // FIFO
        6 => 12, // SOCK
        7 => 10, // LNK
        _ => dtype_of(mode),
    }
}

fn trim_nul_bytes(b: &[u8]) -> &[u8] {
    let mut end = b.len();
    while end > 0 && b[end - 1] == 0
        invariant 0 <= end <= b@.len(),
        decreases end,
    {
        end -= 1;
    }
    &b[..end]
}

fn read_bits_le(buf: &[u8], bit_pos: usize, width: usize) -> u16 {
    let mut acc: u32 = 0;
    let mut k: usize = 0;
    while k < width && k < 16
        invariant 0 <= k <= width,
        decreases width - k,
    {
        let bp = bit_pos.saturating_add(k);
        let byte_idx = bp / 8;
        let bit_idx = bp % 8;
        if byte_idx < buf.len() {
            let bit = ((buf[byte_idx] >> (bit_idx as u8)) & 1) as u32;
            acc |= bit << (k as u32);
        }
        k += 1;
    }
    #[verifier::truncate]
    let out = acc as u16;
    out
}

pub exec static EROFS_CACHE_CLASS: LockClass = LockClass::new("erofs_cache");
pub exec static EROFS_LC_CACHE_CLASS: LockClass = LockClass::new("erofs_lc_cache");
pub exec static EROFS_PC_CACHE_CLASS: LockClass = LockClass::new("erofs_pc_cache");
pub exec static EROFS_DIR_CACHE_CLASS: LockClass = LockClass::new("erofs_dir_cache");
pub exec static EROFS_XATTR_CACHE_CLASS: LockClass = LockClass::new("erofs_xattr_cache");

const EROFS_LCLUSTER_CACHE_MAX: usize = 64;
const EROFS_LCLUSTER_ENTRY_MAX: usize = 8192;
const EROFS_PCLUSTER_CACHE_MAX: usize = 64;
const EROFS_DIR_CACHE_MAX: usize = 64;
const EROFS_XATTR_CACHE_MAX: usize = 256;

struct LclusterCached {
    idata_sz: usize,
    advise: u16,
    lcbits: u8,
    clusters: Vec<LclusterInfo>,
}

struct ErofsFifoCache<K: Ord + Clone, V> {
    map: BTreeMap<K, V>,
    order: VecDeque<K>,
}

impl<K: Ord + Clone, V> ErofsFifoCache<K, V> {
    fn new() -> Self {
        Self {
            map: BTreeMap::new(),
            order: VecDeque::new(),
        }
    }

    fn clear(&mut self) {
        self.map.clear();
        self.order.clear();
    }
}

pub struct ErofsFs {
    sb_id: usize,
    reader: Arc<dyn ErofsReader>,
    blkszbits: u8,
    blksize: u64,
    root_nid: u64,
    inos: u64,
    blocks: u32,
    meta_blkaddr: u32,
    xattr_blkaddr: u32,
    feature_incompat: u32,
    long_prefixes: Vec<XattrLongPrefix>,
    inode_cache: Mutex<BTreeMap<u64, ErofsInodeMeta>>,
    lcluster_cache: Mutex<ErofsFifoCache<u64, Arc<LclusterCached>>>,
    pcluster_cache: Mutex<ErofsFifoCache<(u64, usize), Arc<Vec<u8>>>>,
    dir_cache: Mutex<ErofsFifoCache<Ino, Arc<Vec<DirEntry>>>>,
    xattr_cache: Mutex<ErofsFifoCache<Ino, Arc<Vec<(String, Vec<u8>)>>>>,
}

impl ErofsFs {
    pub fn mount_reader<R: ErofsReader + 'static>(reader: Arc<R>) -> Result<Arc<Self>, i32> {
        Self::mount(reader)
    }

    pub fn mount(reader: Arc<dyn ErofsReader>) -> Result<Arc<Self>, i32> {
        let mut sb = [0u8; EROFS_SUPER_LEN];
        read_exact_reader(&*reader, EROFS_SUPER_OFFSET, &mut sb)?;
        let magic = le32(&sb, 0) as u64;
        if magic != EROFS_SUPER_MAGIC {
            return Err(EINVAL);
        }
        let blkszbits = sb[12];
        if blkszbits < 9 || blkszbits > 16 {
            return Err(EINVAL);
        }
        let blksize = 1u64 << (blkszbits as u64);
        if blksize < 512 {
            return Err(EINVAL);
        }
        let root_nid = le16(&sb, 14) as u64;
        let inos = le64(&sb, 16);
        let blocks = le32(&sb, 36);
        let meta_blkaddr = le32(&sb, 40);
        let xattr_blkaddr = le32(&sb, 44);
        let feature_incompat = le32(&sb, 80);
        let prefix_count = sb[91] as usize;
        let prefix_start = le32(&sb, 92) as u64;

        let mut long_prefixes: Vec<XattrLongPrefix> = Vec::new();
        if (feature_incompat & EROFS_FEATURE_INCOMPAT_XATTR_PREFIXES) != 0 && prefix_count > 0 {
            let mut off = prefix_start.saturating_mul(4);
            let mut pi: usize = 0;
            while pi < prefix_count
                invariant 0 <= pi <= prefix_count,
                decreases prefix_count - pi,
            {
                let mut hdr = [0u8; 4];
                if read_exact_reader(&*reader, off, &mut hdr).is_err() {
                    break;
                }
                let item_len = le32(&hdr, 0) as usize;
                if item_len == 0 || item_len > 512 {
                    break;
                }
                let Ok(ibuf) = read_exact_vec(&*reader, off.saturating_add(4), item_len) else {
                    break;
                };
                let base_idx = ibuf[0];
                let infix = if item_len > 1 {
                    match bytes_slice_to_utf8_string(trim_nul_bytes(&ibuf.as_slice()[1..item_len])) {
                        Ok(s) => s,
                        Err(_) => String::new(),
                    }
                } else {
                    String::new()
                };
                long_prefixes.push(XattrLongPrefix { base_index: base_idx, infix });
                off = off.saturating_add(round_up_usize(4usize.saturating_add(item_len), 4) as u64);
                pi += 1;
            }
        }

        Ok(Arc::new(ErofsFs {
            sb_id: alloc_sb_id(),
            reader,
            blkszbits,
            blksize,
            root_nid,
            inos,
            blocks,
            meta_blkaddr,
            xattr_blkaddr,
            feature_incompat,
            long_prefixes,
            inode_cache: Mutex::new(&EROFS_CACHE_CLASS, BTreeMap::new()),
            lcluster_cache: Mutex::new(&EROFS_LC_CACHE_CLASS, ErofsFifoCache::new()),
            pcluster_cache: Mutex::new(&EROFS_PC_CACHE_CLASS, ErofsFifoCache::new()),
            dir_cache: Mutex::new(&EROFS_DIR_CACHE_CLASS, ErofsFifoCache::new()),
            xattr_cache: Mutex::new(&EROFS_XATTR_CACHE_CLASS, ErofsFifoCache::new()),
        }))
    }

    fn effective_blksize(&self) -> (bsz: u64)
        ensures 512 <= bsz <= 65536,
    {
        if self.blksize >= 512 && self.blksize <= 65536 {
            self.blksize
        } else {
            4096
        }
    }

    fn effective_blkszbits(&self) -> (bits: u8)
        ensures 9 <= bits <= 16,
    {
        if self.blkszbits >= 9 && self.blkszbits <= 16 {
            self.blkszbits
        } else {
            12
        }
    }

    fn nid_offset(&self, nid: u64) -> u64 {
        (self.meta_blkaddr as u64)
            .saturating_mul(self.effective_blksize())
            .saturating_add(nid.saturating_mul(32))
    }

    fn read_inode(&self, nid: u64) -> Result<ErofsInodeMeta, i32> {
        {
            let cg = self.inode_cache.lock();
            if let Some(m) = cg.get(&nid) {
                return Ok(m.clone());
            }
        }
        let off = self.nid_offset(nid);
        let mut raw = [0u8; 64];
        read_exact_reader(&*self.reader, off, &mut raw[..32])?;
        let fmt = le16(&raw, 0);
        let is_ext = (fmt & 1) != 0;
        let datalayout = (fmt >> 1) & 0x7;
        if is_ext {
            read_exact_reader(&*self.reader, off.saturating_add(32), &mut raw[32..64])?;
        }
        let xattr_icount = le16(&raw, 2);
        let mode = le16(&raw, 4) as u32;
        let meta = if !is_ext {
            ErofsInodeMeta {
                is_ext: false,
                datalayout,
                xattr_icount,
                mode,
                nlink: le16(&raw, 6) as u32,
                size: le32(&raw, 8) as u64,
                raw_blkaddr: le32(&raw, 16),
                chunk_format: le16(&raw, 16),
                uid: le16(&raw, 24) as u32,
                gid: le16(&raw, 26) as u32,
                mtime: 0,
                mtime_nsec: 0,
                inode_off: off,
            }
        } else {
            ErofsInodeMeta {
                is_ext: true,
                datalayout,
                xattr_icount,
                mode,
                nlink: le32(&raw, 44),
                size: le64(&raw, 8),
                raw_blkaddr: le32(&raw, 16),
                chunk_format: le16(&raw, 16),
                uid: le32(&raw, 24),
                gid: le32(&raw, 28),
                mtime: le64(&raw, 32),
                mtime_nsec: le32(&raw, 40),
                inode_off: off,
            }
        };
        self.inode_cache.lock().insert(nid, meta.clone());
        Ok(meta)
    }

    fn xattr_size(meta: &ErofsInodeMeta) -> u64 {
        if meta.xattr_icount == 0 {
            0
        } else {
            12u64.saturating_add(((meta.xattr_icount as u64).saturating_sub(1)).saturating_mul(4))
        }
    }

    fn inode_header_size(meta: &ErofsInodeMeta) -> u64 {
        if meta.is_ext { 64 } else { 32 }
    }

    fn inline_data_off(&self, meta: &ErofsInodeMeta) -> u64 {
        meta.inode_off
            .saturating_add(Self::inode_header_size(meta))
            .saturating_add(Self::xattr_size(meta))
    }

    fn decode_xattr_name(&self, name_idx: u8, name_bytes: &[u8]) -> Option<String> {
        let mut out = String::new();
        if (name_idx & 0x80) != 0 {
            let lidx = (name_idx & 0x7f) as usize;
            if lidx >= self.long_prefixes.len() {
                return None;
            }
            let pfx = &self.long_prefixes[lidx];
            let base = std_xattr_prefix(pfx.base_index);
            if base.is_empty() {
                return None;
            }
            out.push_str(base);
            out.push_str(pfx.infix.as_str());
        } else {
            let base = std_xattr_prefix(name_idx);
            if base.is_empty() {
                return None;
            }
            out.push_str(base);
        }
        let sfx = bytes_slice_to_utf8_string(name_bytes).ok()?;
        out.push_str(sfx.as_str());
        Some(out)
    }

    fn collect_xattrs(&self, meta: &ErofsInodeMeta) -> Result<Vec<(String, Vec<u8>)>, i32> {
        let mut out: Vec<(String, Vec<u8>)> = Vec::new();
        let xsz = Self::xattr_size(meta) as usize;
        if xsz < 12 || xsz > 65536 {
            return Ok(out);
        }
        let xoff = meta.inode_off.saturating_add(Self::inode_header_size(meta));
        let xbuf = read_exact_vec(&*self.reader, xoff, xsz)?;
        let shared_cnt = xbuf[4] as usize;
        let shared_tbl_end = 12usize.saturating_add(shared_cnt.saturating_mul(4));
        if shared_tbl_end > xsz {
            return Err(EIO);
        }
        let bsz = self.effective_blksize();
        let mut si: usize = 0;
        while si < shared_cnt
            invariant
                0 <= si <= shared_cnt,
                shared_tbl_end <= xsz,
                xbuf@.len() == xsz,
            decreases shared_cnt - si,
        {
            let sid = le32(xbuf.as_slice(), 12usize.saturating_add(si.saturating_mul(4))) as u64;
            let soff = (self.xattr_blkaddr as u64).saturating_mul(bsz).saturating_add(sid.saturating_mul(4));
            let mut ehdr = [0u8; 4];
            if read_exact_reader(&*self.reader, soff, &mut ehdr).is_ok() {
                let nlen = ehdr[0] as usize;
                let nidx = ehdr[1];
                let vsz = le16(&ehdr, 2) as usize;
                if nlen <= 255 && vsz <= 65536 {
                    let btot = nlen + vsz;
                    if let Ok(body) = read_exact_vec(&*self.reader, soff.saturating_add(4), btot) {
                        if let Some(full) = self.decode_xattr_name(nidx, &body.as_slice()[..nlen]) {
                            let mut val = vec_zeroed(vsz);
                            if vsz > 0 {
                                copy_to_vec(&mut val, 0, body.as_slice(), nlen, vsz);
                            }
                            out.push((full, val));
                        }
                    }
                }
            }
            si += 1;
        }
        let mut pos = shared_tbl_end;
        while xsz - pos >= 4
            invariant shared_tbl_end <= pos <= xsz, xsz == xbuf@.len(),
            decreases xsz - pos,
        {
            let nlen = xbuf[pos] as usize;
            let nidx = xbuf[pos + 1];
            let vsz = le16(xbuf.as_slice(), pos + 2) as usize;
            let body_start = pos + 4;
            let total_body = nlen.saturating_add(vsz);
            if total_body > xsz - body_start {
                break;
            }
            if let Some(full) = self.decode_xattr_name(nidx, &xbuf.as_slice()[body_start..body_start + nlen]) {
                let mut val = vec_zeroed(vsz);
                if vsz > 0 {
                    copy_to_vec(&mut val, 0, xbuf.as_slice(), body_start + nlen, vsz);
                }
                out.push((full, val));
            }
            let adv = round_up_usize(4usize.saturating_add(total_body), 4);
            if adv == 0 || adv > xsz - pos {
                break;
            }
            pos += adv;
        }
        Ok(out)
    }

    fn read_plain_or_inline(&self, meta: &ErofsInodeMeta, off: u64, dst: &mut [u8]) -> Result<usize, i32> {
        if off >= meta.size || dst.is_empty() {
            return Ok(0);
        }
        let bsz = self.effective_blksize();
        let rem_file = meta.size - off;
        let to_read = if (dst.len() as u64) < rem_file { dst.len() } else { rem_file as usize };
        if meta.datalayout == EROFS_INODE_FLAT_PLAIN {
            let disk_off = (meta.raw_blkaddr as u64).saturating_mul(bsz).saturating_add(off);
            read_exact_reader(&*self.reader, disk_off, &mut dst[..to_read])?;
            return Ok(to_read);
        }
        if meta.datalayout == EROFS_INODE_FLAT_INLINE {
            let tail_sz = meta.size % bsz;
            let full_bytes = meta.size.saturating_sub(tail_sz);
            let mut done: usize = 0;
            if off < full_bytes {
                let f_take_u64 = full_bytes - off;
                let f_take = if (to_read as u64) < f_take_u64 { to_read } else { f_take_u64 as usize };
                let disk_off = (meta.raw_blkaddr as u64).saturating_mul(bsz).saturating_add(off);
                read_exact_reader(&*self.reader, disk_off, &mut dst[..f_take])?;
                done += f_take;
            }
            if done < to_read {
                let in_off = off.saturating_add(done as u64).saturating_sub(full_bytes);
                let disk_off = self.inline_data_off(meta).saturating_add(in_off);
                read_exact_reader(&*self.reader, disk_off, &mut dst[done..to_read])?;
            }
            return Ok(to_read);
        }
        // EROFS_INODE_CHUNK_BASED
        let cdelta = (meta.chunk_format & EROFS_CHUNK_FORMAT_BLKBITS_MASK) as u8;
        let chunkbits = self.effective_blkszbits().saturating_add(cdelta);
        if chunkbits > 30 {
            return Err(EIO);
        }
        let chunk_sz = 1u64 << (chunkbits as u64);
        if chunk_sz < 512 {
            return Err(EIO);
        }
        let is_idx = (meta.chunk_format & EROFS_CHUNK_FORMAT_INDEXES) != 0;
        let entry_sz: usize = if is_idx { 8 } else { 4 };
        let tbl_off = round_up_u64(self.inline_data_off(meta), entry_sz as u64);
        let mut done: usize = 0;
        while done < to_read
            invariant 0 <= done <= to_read <= dst@.len(), chunk_sz >= 512, entry_sz == 4 || entry_sz == 8,
            decreases to_read - done,
        {
            let cur = off.saturating_add(done as u64);
            let cidx = cur / chunk_sz;
            let in_c = cur % chunk_sz;
            let rem_c = (chunk_sz - in_c) as usize;
            let rem_todo = to_read - done;
            let take = if rem_c < rem_todo { rem_c } else { rem_todo };
            let mut ebuf = [0u8; 8];
            read_exact_reader(&*self.reader, tbl_off.saturating_add(cidx.saturating_mul(entry_sz as u64)), &mut ebuf[..entry_sz])?;
            let blkaddr = if is_idx { le32(&ebuf, 4) } else { le32(&ebuf, 0) };
            if blkaddr == EROFS_NULL_ADDR {
                slice_fill(&mut dst[done..done + take], 0);
            } else {
                let disk_off = (blkaddr as u64).saturating_mul(bsz).saturating_add(in_c);
                read_exact_reader(&*self.reader, disk_off, &mut dst[done..done + take])?;
            }
            done += take;
        }
        Ok(to_read)
    }

    fn read_compressed(&self, meta: &ErofsInodeMeta, off: u64, dst: &mut [u8]) -> Result<usize, i32> {
        if off >= meta.size || dst.is_empty() {
            return Ok(0);
        }
        let bsz = self.effective_blksize();
        let rem_file = meta.size - off;
        let to_read = if (dst.len() as u64) < rem_file { dst.len() } else { rem_file as usize };
        let zero_pad = (self.feature_incompat & EROFS_FEATURE_INCOMPAT_ZERO_PADDING) != 0;
        let map_off = round_up_u64(self.inline_data_off(meta), 8);
        let estart = map_off.saturating_add(8);

        let cached_lc: Option<Arc<LclusterCached>> = {
            let g = self.lcluster_cache.lock();
            match g.map.get(&meta.inode_off) {
                Some(v) => Some(v.clone()),
                None => None,
            }
        };
        let lc_arc: Arc<LclusterCached> = match cached_lc {
            Some(v) => v,
            None => {
                let mut mhdr = [0u8; 8];
                read_exact_reader(&*self.reader, map_off, &mut mhdr)?;
                let idata_sz = le16(&mhdr, 0) as usize;
                let advise = le16(&mhdr, 4);
                let alg = mhdr[6] & 0x0f;
                let lcbits = self.effective_blkszbits().saturating_add(mhdr[7] & 0x07);
                if lcbits < 9 || lcbits > 20 || alg != 0 {
                    return Err(EOPNOTSUPP);
                }
                let lcluster_sz = 1u64 << (lcbits as u64);
                if lcluster_sz < 512 {
                    return Err(EIO);
                }
                let n_lc_u64 = meta.size.saturating_add(lcluster_sz - 1) / lcluster_sz;
                if n_lc_u64 == 0 || n_lc_u64 > 1_000_000 {
                    return Ok(0);
                }
                let n_lclusters = n_lc_u64 as usize;
                let decoded = self.decode_lclusters(meta.datalayout, advise, estart, n_lclusters)?;
                let arc_lc = Arc::new(LclusterCached {
                    idata_sz,
                    advise,
                    lcbits,
                    clusters: decoded,
                });
                if n_lclusters <= EROFS_LCLUSTER_ENTRY_MAX {
                    let mut g = self.lcluster_cache.lock();
                    if !g.map.contains_key(&meta.inode_off) {
                        let mut ev_lim: usize = EROFS_LCLUSTER_CACHE_MAX + 4;
                        while ev_lim > 0 && g.map.len() >= EROFS_LCLUSTER_CACHE_MAX
                            decreases ev_lim,
                        {
                            ev_lim -= 1;
                            let Some(old_k) = g.order.pop_front() else {
                                g.map.clear();
                                break;
                            };
                            g.map.remove(&old_k);
                        }
                        if g.map.len() >= EROFS_LCLUSTER_CACHE_MAX {
                            g.clear();
                        }
                        g.order.push_back(meta.inode_off);
                        g.map.insert(meta.inode_off, arc_lc.clone());
                    }
                }
                arc_lc
            }
        };
        let idata_sz = lc_arc.idata_sz;
        let advise = lc_arc.advise;
        let lcbits = lc_arc.lcbits;
        if lcbits < 9 || lcbits > 20 {
            return Err(EOPNOTSUPP);
        }
        let lcluster_sz = 1u64 << (lcbits as u64);
        if lcluster_sz < 512 {
            return Err(EIO);
        }
        let clusters: &Vec<LclusterInfo> = &lc_arc.clusters;
        let total_lc = clusters.len();
        if total_lc == 0 {
            return Ok(0);
        }

        let mut done: usize = 0;
        while done < to_read
            invariant
                0 <= done <= to_read <= dst@.len(),
                lcluster_sz >= 512,
                bsz >= 512 && bsz <= 65536,
                total_lc == clusters@.len(),
                total_lc > 0,
            decreases to_read - done,
        {
            let cur = off.saturating_add(done as u64);
            let lcn_u64 = cur / lcluster_sz;
            if lcn_u64 >= total_lc as u64 {
                break;
            }
            let lcn = lcn_u64 as usize;
            let mut head_lcn = lcn;
            if clusters[head_lcn].kind == Z_EROFS_LCLUSTER_TYPE_NONHEAD {
                while head_lcn > 0 && clusters[head_lcn].kind == Z_EROFS_LCLUSTER_TYPE_NONHEAD
                    invariant 0 <= head_lcn < total_lc, total_lc == clusters@.len(),
                    decreases head_lcn,
                {
                    head_lcn -= 1;
                }
            }
            let mut logical_start = (head_lcn as u64).saturating_mul(lcluster_sz).saturating_add(clusters[head_lcn].clusterofs as u64);
            if cur < logical_start && head_lcn > 0 {
                head_lcn -= 1;
                while head_lcn > 0 && clusters[head_lcn].kind == Z_EROFS_LCLUSTER_TYPE_NONHEAD
                    invariant 0 <= head_lcn < total_lc, total_lc == clusters@.len(),
                    decreases head_lcn,
                {
                    head_lcn -= 1;
                }
                logical_start = (head_lcn as u64).saturating_mul(lcluster_sz).saturating_add(clusters[head_lcn].clusterofs as u64);
            }
            let hc = &clusters[head_lcn];
            let mut next_head = head_lcn + 1;
            while next_head < total_lc && clusters[next_head].kind == Z_EROFS_LCLUSTER_TYPE_NONHEAD
                invariant head_lcn < next_head <= total_lc, total_lc == clusters@.len(),
                decreases total_lc - next_head,
            {
                next_head += 1;
            }
            let logical_end = if next_head < total_lc {
                (next_head as u64).saturating_mul(lcluster_sz).saturating_add(clusters[next_head].clusterofs as u64)
            } else {
                meta.size
            };
            let clamped_end = if logical_end > meta.size { meta.size } else { logical_end };
            if cur < logical_start || clamped_end <= logical_start || clamped_end - logical_start > 16_777_216 {
                return Err(EIO);
            }
            let pcluster_out_len = (clamped_end - logical_start) as usize;
            let mut pcluster_blks: u64 = 1;
            let big_pc = (advise & (Z_EROFS_ADVISE_BIG_PCLUSTER_1 | Z_EROFS_ADVISE_BIG_PCLUSTER_2)) != 0;
            if big_pc && head_lcn + 1 < total_lc {
                if clusters[head_lcn + 1].kind == Z_EROFS_LCLUSTER_TYPE_NONHEAD
                    && (clusters[head_lcn + 1].delta0 & 0x0800) != 0
                {
                    let ccnt = (clusters[head_lcn + 1].delta0 & 0x07ff) as u64;
                    if ccnt > 0 && ccnt <= 256 {
                        pcluster_blks = ccnt;
                    }
                }
            }
            let pc_key = (meta.inode_off, head_lcn);
            let cached_pc: Option<Arc<Vec<u8>>> = {
                let g = self.pcluster_cache.lock();
                match g.map.get(&pc_key) {
                    Some(v) => Some(v.clone()),
                    None => None,
                }
            };
            let decomp_arc: Arc<Vec<u8>> = match cached_pc {
                Some(v) if v.len() == pcluster_out_len => v,
                _ => {
                    let p_bytes = pcluster_blks.saturating_mul(bsz) as usize;
                    let raw = if (advise & Z_EROFS_ADVISE_INLINE_PCLUSTER) != 0 && next_head >= total_lc {
                        let inl_off = estart.saturating_add(self.compact_table_bytes(advise, estart, total_lc));
                        let inl_len = if idata_sz > 0 && idata_sz <= p_bytes { idata_sz } else { p_bytes };
                        read_exact_vec(&*self.reader, inl_off, inl_len)?
                    } else {
                        let p_off = (hc.blkaddr as u64).saturating_mul(bsz);
                        read_exact_vec(&*self.reader, p_off, p_bytes)?
                    };

                    let mut decomp = vec_zeroed(pcluster_out_len);
                    if hc.kind == Z_EROFS_LCLUSTER_TYPE_PLAIN {
                        let copy_n = if raw.len() < pcluster_out_len { raw.len() } else { pcluster_out_len };
                        copy_to_vec(&mut decomp, 0, raw.as_slice(), 0, copy_n);
                    } else {
                        let _ = erofs_lz4_decompress(raw.as_slice(), decomp.as_mut_slice(), pcluster_out_len, zero_pad)?;
                        if decomp.len() != pcluster_out_len {
                            return Err(EIO);
                        }
                    }
                    let arc_d = Arc::new(decomp);
                    if pcluster_out_len <= 262_144 {
                        let mut g = self.pcluster_cache.lock();
                        if !g.map.contains_key(&pc_key) {
                            let mut ev_lim: usize = EROFS_PCLUSTER_CACHE_MAX + 4;
                            while ev_lim > 0 && g.map.len() >= EROFS_PCLUSTER_CACHE_MAX
                                decreases ev_lim,
                            {
                                ev_lim -= 1;
                                let Some(old_k) = g.order.pop_front() else {
                                    g.map.clear();
                                    break;
                                };
                                g.map.remove(&old_k);
                            }
                            if g.map.len() >= EROFS_PCLUSTER_CACHE_MAX {
                                g.clear();
                            }
                            g.order.push_back(pc_key);
                            g.map.insert(pc_key, arc_d.clone());
                        }
                    }
                    arc_d
                }
            };
            let in_p = (cur - logical_start) as usize;
            if in_p >= pcluster_out_len || decomp_arc.len() < pcluster_out_len {
                return Err(EIO);
            }
            let avail = pcluster_out_len - in_p;
            let rem_todo = to_read - done;
            let take = if avail < rem_todo { avail } else { rem_todo };
            slice_copy(&mut dst[done..done + take], &decomp_arc.as_slice()[in_p..in_p + take]);
            done += take;
        }
        Ok(to_read)
    }

    fn compact_table_bytes(&self, advise: u16, estart: u64, n_lclusters: usize) -> u64 {
        let mut idx: usize = 0;
        let mut off: u64 = 0;
        if (advise & Z_EROFS_ADVISE_COMPACTED_2B) != 0 {
            let align_rem = (estart % 32) as usize;
            let initial = if align_rem == 0 { 0 } else { (32 - align_rem) / 4 };
            let init_n = if initial < n_lclusters { initial } else { n_lclusters };
            let init_packs = init_n.saturating_add(1) / 2;
            off = off.saturating_add((init_packs as u64).saturating_mul(8));
            idx = idx.saturating_add(init_packs.saturating_mul(2));
            let rem_after = n_lclusters.saturating_sub(idx);
            let n2b = rem_after / 16;
            off = off.saturating_add((n2b as u64).saturating_mul(32));
            idx = idx.saturating_add(n2b.saturating_mul(16));
        }
        let rem = n_lclusters.saturating_sub(idx);
        let tail_packs = rem.saturating_add(1) / 2;
        off.saturating_add((tail_packs as u64).saturating_mul(8))
    }

    fn decode_lclusters(
        &self,
        datalayout: u16,
        advise: u16,
        estart: u64,
        n_lclusters: usize,
    ) -> Result<Vec<LclusterInfo>, i32> {
        let mut out: Vec<LclusterInfo> = Vec::with_capacity(n_lclusters);
        if n_lclusters > 1_000_000 {
            return Err(EIO);
        }
        if datalayout == EROFS_INODE_FLAT_COMPRESSION_LEGACY {
            let tbl_off = round_up_u64(estart, 8);
            let buf_len = n_lclusters.saturating_mul(8);
            let buf = read_exact_vec(&*self.reader, tbl_off, buf_len)?;
            let mut i: usize = 0;
            while i < n_lclusters
                invariant
                    0 <= i <= n_lclusters,
                    out@.len() == i,
                    n_lclusters <= 1_000_000,
                    buf@.len() == n_lclusters * 8,
                decreases n_lclusters - i,
            {
                let eo = i * 8;
                let ladv = le16(buf.as_slice(), eo);
                let cofs = le16(buf.as_slice(), eo + 2);
                let kind = ladv & 0x3;
                let uval = le32(buf.as_slice(), eo + 4);
                out.push(LclusterInfo {
                    kind,
                    clusterofs: cofs & 0x0fff,
                    delta0: if kind == Z_EROFS_LCLUSTER_TYPE_NONHEAD { cofs } else { 0 },
                    blkaddr: uval,
                });
                i += 1;
            }
            return Ok(out);
        }

        let tbl_bytes_u64 = self.compact_table_bytes(advise, estart, n_lclusters);
        if tbl_bytes_u64 > 16_777_216 {
            return Err(EIO);
        }
        let tbl_bytes = tbl_bytes_u64 as usize;
        let tbl = read_exact_vec(&*self.reader, estart, tbl_bytes)?;
        let tbl_s = tbl.as_slice();
        let mut rel: usize = 0;
        let mut i: usize = 0;
        let use_2b = (advise & Z_EROFS_ADVISE_COMPACTED_2B) != 0;
        let big_pc = (advise & (Z_EROFS_ADVISE_BIG_PCLUSTER_1 | Z_EROFS_ADVISE_BIG_PCLUSTER_2)) != 0;
        let initial = if use_2b {
            let align_rem = (estart % 32) as usize;
            if align_rem == 0 { 0 } else { (32 - align_rem) / 4 }
        } else {
            n_lclusters
        };
        let init_limit = if initial < n_lclusters { initial } else { n_lclusters };
        while i < init_limit
            invariant
                0 <= i <= n_lclusters,
                init_limit <= n_lclusters,
                out@.len() == i,
                tbl_s@.len() == tbl_bytes,
                rel <= tbl_bytes,
            decreases n_lclusters - i,
        {
            if tbl_bytes - rel < 8 {
                return Err(EIO);
            }
            let pk = &tbl_s[rel..rel + 8];
            rel += 8;
            let mut cur_blk = le32(pk, 4);
            let lo0 = le16(pk, 0);
            let lo1 = le16(pk, 2);
            let k0 = (lo0 >> 12) & 0x3;
            let v0 = lo0 & 0x0fff;
            let h0 = k0 != Z_EROFS_LCLUSTER_TYPE_NONHEAD;
            let k1 = (lo1 >> 12) & 0x3;
            let v1 = lo1 & 0x0fff;
            let h1 = k1 != Z_EROFS_LCLUSTER_TYPE_NONHEAD;
            let b0 = if big_pc {
                if !h0 && (v0 & 0x0800) != 0 {
                    let c0 = (v0 & 0x07ff) as u32;
                    if c0 > 0 {
                        cur_blk = cur_blk.saturating_add(c0);
                    }
                }
                let blk0 = cur_blk;
                if h0 {
                    let mut step: u32 = 1;
                    if i + 1 < n_lclusters && !h1 && (v1 & 0x0800) != 0 {
                        let c1 = (v1 & 0x07ff) as u32;
                        if c1 > 0 {
                            step = c1;
                        }
                    }
                    cur_blk = cur_blk.saturating_add(step);
                }
                blk0
            } else {
                if h0 {
                    cur_blk = cur_blk.saturating_add(1);
                }
                let blk0 = cur_blk;
                if i + 1 < n_lclusters && h1 {
                    cur_blk = cur_blk.saturating_add(1);
                }
                blk0
            };
            out.push(LclusterInfo {
                kind: k0,
                clusterofs: v0,
                delta0: if !h0 { v0 } else { 0 },
                blkaddr: b0,
            });
            i += 1;
            if i < n_lclusters {
                out.push(LclusterInfo {
                    kind: k1,
                    clusterofs: v1,
                    delta0: if !h1 { v1 } else { 0 },
                    blkaddr: cur_blk,
                });
                i += 1;
            }
        }
        if use_2b {
            while n_lclusters - i >= 16
                invariant
                    0 <= i <= n_lclusters,
                    out@.len() == i,
                    tbl_s@.len() == tbl_bytes,
                    rel <= tbl_bytes,
                decreases n_lclusters - i,
            {
                if tbl_bytes - rel < 32 {
                    return Err(EIO);
                }
                let pk = &tbl_s[rel..rel + 32];
                rel += 32;
                let mut cur_blk = le32(pk, 28);
                let mut sub: usize = 0;
                while sub < 16
                    invariant
                        0 <= sub <= 16,
                        out@.len() == i + sub,
                        i + 16 <= n_lclusters,
                        pk@.len() == 32,
                    decreases 16 - sub,
                {
                    let lo = read_bits_le(pk, sub * 14, 14);
                    let k = (lo >> 12) & 0x3;
                    let v = lo & 0x0fff;
                    let is_head = k != Z_EROFS_LCLUSTER_TYPE_NONHEAD;
                    let blk_here = if big_pc {
                        if sub == 0 && !is_head && (v & 0x0800) != 0 {
                            let c0 = (v & 0x07ff) as u32;
                            if c0 > 0 {
                                cur_blk = cur_blk.saturating_add(c0);
                            }
                        }
                        let bh = cur_blk;
                        if is_head {
                            let mut step: u32 = 1;
                            if sub + 1 < 16 {
                                let nlo = read_bits_le(pk, (sub + 1) * 14, 14);
                                let nk = (nlo >> 12) & 0x3;
                                let nv = nlo & 0x0fff;
                                if nk == Z_EROFS_LCLUSTER_TYPE_NONHEAD && (nv & 0x0800) != 0 {
                                    let cn = (nv & 0x07ff) as u32;
                                    if cn > 0 {
                                        step = cn;
                                    }
                                }
                            }
                            cur_blk = cur_blk.saturating_add(step);
                        }
                        bh
                    } else {
                        if is_head {
                            cur_blk = cur_blk.saturating_add(1);
                        }
                        cur_blk
                    };
                    out.push(LclusterInfo {
                        kind: k,
                        clusterofs: v,
                        delta0: if !is_head { v } else { 0 },
                        blkaddr: blk_here,
                    });
                    sub += 1;
                }
                i += 16;
            }
        }
        while i < n_lclusters
            invariant
                0 <= i <= n_lclusters,
                out@.len() == i,
                tbl_s@.len() == tbl_bytes,
                rel <= tbl_bytes,
            decreases n_lclusters - i,
        {
            if tbl_bytes - rel < 8 {
                return Err(EIO);
            }
            let pk = &tbl_s[rel..rel + 8];
            rel += 8;
            let mut cur_blk = le32(pk, 4);
            let lo0 = le16(pk, 0);
            let lo1 = le16(pk, 2);
            let k0 = (lo0 >> 12) & 0x3;
            let v0 = lo0 & 0x0fff;
            let h0 = k0 != Z_EROFS_LCLUSTER_TYPE_NONHEAD;
            let k1 = (lo1 >> 12) & 0x3;
            let v1 = lo1 & 0x0fff;
            let h1 = k1 != Z_EROFS_LCLUSTER_TYPE_NONHEAD;
            let b0 = if big_pc {
                if !h0 && (v0 & 0x0800) != 0 {
                    let c0 = (v0 & 0x07ff) as u32;
                    if c0 > 0 {
                        cur_blk = cur_blk.saturating_add(c0);
                    }
                }
                let blk0 = cur_blk;
                if h0 {
                    let mut step: u32 = 1;
                    if i + 1 < n_lclusters && !h1 && (v1 & 0x0800) != 0 {
                        let c1 = (v1 & 0x07ff) as u32;
                        if c1 > 0 {
                            step = c1;
                        }
                    }
                    cur_blk = cur_blk.saturating_add(step);
                }
                blk0
            } else {
                if h0 {
                    cur_blk = cur_blk.saturating_add(1);
                }
                let blk0 = cur_blk;
                if i + 1 < n_lclusters && h1 {
                    cur_blk = cur_blk.saturating_add(1);
                }
                blk0
            };
            out.push(LclusterInfo {
                kind: k0,
                clusterofs: v0,
                delta0: if !h0 { v0 } else { 0 },
                blkaddr: b0,
            });
            i += 1;
            if i < n_lclusters {
                out.push(LclusterInfo {
                    kind: k1,
                    clusterofs: v1,
                    delta0: if !h1 { v1 } else { 0 },
                    blkaddr: cur_blk,
                });
                i += 1;
            }
        }
        Ok(out)
    }
    fn readdir_cached_arc(&self, dir: Ino) -> vfs::Result<Arc<Vec<DirEntry>>> {
        {
            let g = self.dir_cache.lock();
            if let Some(ents) = g.map.get(&dir) {
                return Ok(ents.clone());
            }
        }
        let m = self.read_inode(dir)?;
        if (m.mode & S_IFMT) != S_IFDIR {
            return Err(ENOTDIR);
        }
        let sz = m.size;
        if sz == 0 || sz > 16_777_216 {
            return Ok(Arc::new(Vec::new()));
        }
        let mut data = vec_zeroed(sz as usize);
        let got = self.read(dir, 0, data.as_mut_slice())?;
        let dlen = if got < data.len() { got } else { data.len() };
        let bsz = self.effective_blksize() as usize;
        let mut out: Vec<DirEntry> = Vec::new();
        let mut blk_off: usize = 0;
        while blk_off < dlen
            invariant 0 <= blk_off <= dlen, dlen <= data@.len(), bsz >= 512,
            decreases dlen - blk_off,
        {
            let rem = dlen - blk_off;
            let this_blk = if rem < bsz { rem } else { bsz };
            if this_blk < 12 {
                break;
            }
            let blk = &data[blk_off..blk_off + this_blk];
            let first_nameoff = le16(blk, 8) as usize;
            if first_nameoff < 12 || first_nameoff > this_blk {
                break;
            }
            let nents = first_nameoff / 12;
            let mut ei: usize = 0;
            while ei < nents
                invariant
                    0 <= ei <= nents,
                    nents * 12 <= blk@.len(),
                    this_blk == blk@.len(),
                decreases nents - ei,
            {
                let doff = ei * 12;
                let enid = le64(blk, doff);
                let noff = le16(blk, doff + 8) as usize;
                let ftype = blk[doff + 10];
                let next_off = if ei + 1 < nents {
                    let no2 = le16(blk, doff + 12 + 8) as usize;
                    if no2 <= this_blk { no2 } else { this_blk }
                } else {
                    this_blk
                };
                if noff <= next_off && next_off <= this_blk {
                    let nb = trim_nul_bytes(&blk[noff..next_off]);
                    if !nb.is_empty() {
                        if let Ok(nm) = bytes_slice_to_utf8_string(nb) {
                            let mode_hint = match ftype {
                                1 => S_IFREG,
                                2 => S_IFDIR,
                                7 => S_IFLNK,
                                _ => 0,
                            };
                            out.push(DirEntry {
                                ino: enid,
                                name: nm,
                                dtype: std_dtype_from_erofs(ftype, mode_hint),
                            });
                        }
                    }
                }
                ei += 1;
            }
            if bsz > dlen - blk_off {
                break;
            }
            blk_off += bsz;
        }
        let arc_out = Arc::new(out);
        if arc_out.len() <= 4096 {
            let mut g = self.dir_cache.lock();
            if !g.map.contains_key(&dir) {
                let mut ev_lim: usize = EROFS_DIR_CACHE_MAX + 4;
                while ev_lim > 0 && g.map.len() >= EROFS_DIR_CACHE_MAX
                    decreases ev_lim,
                {
                    ev_lim -= 1;
                    let Some(old_k) = g.order.pop_front() else {
                        g.map.clear();
                        break;
                    };
                    g.map.remove(&old_k);
                }
                if g.map.len() >= EROFS_DIR_CACHE_MAX {
                    g.clear();
                }
                g.order.push_back(dir);
                g.map.insert(dir, arc_out.clone());
            }
        }
        Ok(arc_out)
    }

    fn collect_xattrs_cached_arc(&self, ino: Ino, meta: &ErofsInodeMeta) -> Result<Arc<Vec<(String, Vec<u8>)>>, i32> {
        {
            let g = self.xattr_cache.lock();
            if let Some(xs) = g.map.get(&ino) {
                return Ok(xs.clone());
            }
        }
        let arc_xs = Arc::new(self.collect_xattrs(meta)?);
        let mut g = self.xattr_cache.lock();
        if !g.map.contains_key(&ino) {
            let mut ev_lim: usize = EROFS_XATTR_CACHE_MAX + 4;
            while ev_lim > 0 && g.map.len() >= EROFS_XATTR_CACHE_MAX
                decreases ev_lim,
            {
                ev_lim -= 1;
                let Some(old_k) = g.order.pop_front() else {
                    g.map.clear();
                    break;
                };
                g.map.remove(&old_k);
            }
            if g.map.len() >= EROFS_XATTR_CACHE_MAX {
                g.clear();
            }
            g.order.push_back(ino);
            g.map.insert(ino, arc_xs.clone());
        }
        Ok(arc_xs)
    }
}

impl FileSystem for ErofsFs {
    fn sb_id(&self) -> usize {
        self.sb_id
    }

    fn name(&self) -> &'static str {
        "erofs"
    }

    fn root(&self) -> Ino {
        self.root_nid
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        let m = self.read_inode(ino)?;
        Ok(Attr {
            ino,
            mode: m.mode,
            nlink: m.nlink,
            uid: m.uid,
            gid: m.gid,
            size: m.size,
            blksize: self.effective_blksize() as u32,
            blocks: m.size.saturating_add(511) / 512,
            atime: m.mtime,
            mtime: m.mtime,
            ctime: m.mtime,
            rdev: m.raw_blkaddr,
        })
    }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        let ents = self.readdir_cached_arc(dir)?;
        let nb = name.as_bytes();
        let mut i: usize = 0;
        while i < ents.len()
            invariant 0 <= i <= ents@.len(),
            decreases ents@.len() - i,
        {
            if bytes_eq(ents[i].name.as_str().as_bytes(), nb) {
                return Ok(ents[i].ino);
            }
            i += 1;
        }
        Err(ENOENT)
    }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        let ents = self.readdir_cached_arc(dir)?;
        Ok((*ents).clone())
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        let m = self.read_inode(ino)?;
        if m.datalayout == EROFS_INODE_FLAT_PLAIN
            || m.datalayout == EROFS_INODE_FLAT_INLINE
            || m.datalayout == EROFS_INODE_CHUNK_BASED
        {
            self.read_plain_or_inline(&m, off, buf)
        } else if m.datalayout == EROFS_INODE_FLAT_COMPRESSION_LEGACY
            || m.datalayout == EROFS_INODE_FLAT_COMPRESSION
        {
            self.read_compressed(&m, off, buf)
        } else {
            Err(EOPNOTSUPP)
        }
    }

    fn readlink(&self, ino: Ino) -> vfs::Result<String> {
        let m = self.read_inode(ino)?;
        if (m.mode & S_IFMT) != S_IFLNK {
            return Err(EINVAL);
        }
        let sz = m.size as usize;
        if sz == 0 || sz > 4096 {
            return Err(EINVAL);
        }
        let mut buf = vec_zeroed(sz);
        let n = self.read(ino, 0, buf.as_mut_slice())?;
        let take = if n < buf.len() { n } else { buf.len() };
        bytes_slice_to_utf8_string(trim_nul_bytes(&buf.as_slice()[..take])).map_err(|_| EIO)
    }

    fn write(&self, _ino: Ino, _off: u64, _buf: &[u8]) -> vfs::Result<usize> { Err(EROFS) }
    fn create(&self, _dir: Ino, _name: &str, _mode: u32, _rdev: u32) -> vfs::Result<Ino> { Err(EROFS) }
    fn mkdir(&self, _dir: Ino, _name: &str, _mode: u32) -> vfs::Result<Ino> { Err(EROFS) }
    fn unlink(&self, _dir: Ino, _name: &str) -> vfs::Result<()> { Err(EROFS) }
    fn rmdir(&self, _dir: Ino, _name: &str) -> vfs::Result<()> { Err(EROFS) }
    fn rename(&self, _odir: Ino, _oname: &str, _ndir: Ino, _nname: &str) -> vfs::Result<()> { Err(EROFS) }
    fn symlink(&self, _dir: Ino, _name: &str, _target: &str) -> vfs::Result<Ino> { Err(EROFS) }
    fn link(&self, _ino: Ino, _dir: Ino, _name: &str) -> vfs::Result<()> { Err(EROFS) }
    fn setattr(&self, _ino: Ino, _a: &SetAttr) -> vfs::Result<()> { Err(EROFS) }

    fn statfs(&self) -> StatFs {
        StatFs {
            fs_type: EROFS_SUPER_MAGIC,
            bsize: self.effective_blksize(),
            blocks: self.blocks as u64,
            bfree: 0,
            files: self.inos,
            ffree: 0,
            namelen: 255,
        }
    }

    fn shrink_cache(&self, target_pages: usize) -> usize {
        if target_pages == 0 {
            return 0;
        }
        let mut freed: usize = 0;
        if let Some(mut g) = self.pcluster_cache.try_lock() {
            let n = g.map.len();
            if n > 0 {
                g.clear();
                freed = freed.saturating_add(n.saturating_mul(4));
            }
        }
        if freed < target_pages {
            if let Some(mut g) = self.lcluster_cache.try_lock() {
                let n = g.map.len();
                if n > 0 {
                    g.clear();
                    freed = freed.saturating_add(n);
                }
            }
        }
        if freed < target_pages {
            if let Some(mut g) = self.dir_cache.try_lock() {
                let n = g.map.len();
                if n > 0 {
                    g.clear();
                    freed = freed.saturating_add(n);
                }
            }
        }
        if freed < target_pages {
            if let Some(mut g) = self.xattr_cache.try_lock() {
                let n = g.map.len();
                if n > 0 {
                    g.clear();
                    freed = freed.saturating_add(n);
                }
            }
        }
        if freed < target_pages {
            freed = freed.saturating_add(self.reader.shrink(target_pages - freed));
        }
        freed
    }

    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> vfs::Result<FsOpReply> {
        let m = self.read_inode(ino)?;
        match op {
            FsOp::GetXattr(name) => {
                let xattrs = self.collect_xattrs_cached_arc(ino, &m)?;
                let nb = name.as_bytes();
                let mut i: usize = 0;
                while i < xattrs.len()
                    invariant 0 <= i <= xattrs@.len(),
                    decreases xattrs@.len() - i,
                {
                    if bytes_eq(xattrs[i].0.as_str().as_bytes(), nb) {
                        return Ok(FsOpReply::Bytes(xattrs[i].1.clone()));
                    }
                    i += 1;
                }
                Err(ENODATA)
            }
            FsOp::ListXattr => {
                let xattrs = self.collect_xattrs_cached_arc(ino, &m)?;
                let mut names: Vec<String> = Vec::with_capacity(xattrs.len());
                let mut i: usize = 0;
                while i < xattrs.len()
                    invariant 0 <= i <= xattrs@.len(),
                    decreases xattrs@.len() - i,
                {
                    names.push(xattrs[i].0.clone());
                    i += 1;
                }
                Ok(FsOpReply::Names(names))
            }
            FsOp::GetAttrExt => Ok(FsOpReply::Attr(AttrExt {
                attr: self.getattr(ino)?,
                atime_ns: m.mtime_nsec,
                mtime_ns: m.mtime_nsec,
                ctime_ns: m.mtime_nsec,
                btime: m.mtime,
                btime_ns: m.mtime_nsec,
            })),
            _ => Err(EROFS),
        }
    }
}

} // verus!
