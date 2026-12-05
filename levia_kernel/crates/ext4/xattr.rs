// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Extended attributes (xattrs): verified inline inode body (ibody) and
//! external block (`i_file_acl`) parsers, writers, hashing, and CRC32C checksums.

use crate::*;
use crate::crc32c::{crc32c, crc32c_u32_le};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const EXT4_XATTR_MAGIC: u32 = 0xEA02_0000;
pub const EXT4_XATTR_HEADER_SIZE: usize = 32;
pub const EXT4_XATTR_ENTRY_HDR_SIZE: usize = 16;
pub const EXT4_XATTR_NAME_MAX: usize = 255;

pub const EXT4_XATTR_INDEX_USER: u8 = 1;
pub const EXT4_XATTR_INDEX_POSIX_ACL_ACCESS: u8 = 2;
pub const EXT4_XATTR_INDEX_POSIX_ACL_DEFAULT: u8 = 3;
pub const EXT4_XATTR_INDEX_TRUSTED: u8 = 4;
pub const EXT4_XATTR_INDEX_SECURITY: u8 = 6;
pub const EXT4_XATTR_INDEX_SYSTEM: u8 = 7;

#[derive(Debug, Clone)]
pub struct XattrEntry {
    pub name_index: u8,
    pub name: Vec<u8>,
    pub value: Vec<u8>,
}

fn bytes_eq(a: &[u8], b: &[u8]) -> (res: bool)
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
            a@.len() == b@.len(),
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn bytes_starts_with(a: &[u8], prefix: &[u8]) -> (res: bool)
    ensures
        res ==> a@.len() >= prefix@.len(),
{
    if a.len() < prefix.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < prefix.len()
        invariant
            0 <= i <= prefix@.len() <= a@.len(),
        decreases prefix@.len() - i,
    {
        if a[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn bytes_has_nul(a: &[u8]) -> (res: bool)
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            0 <= i <= a@.len(),
        decreases a@.len() - i,
    {
        if a[i] == 0u8 {
            return true;
        }
        i += 1;
    }
    false
}

fn copy_subvec(src: &[u8], start: usize, end: usize) -> (out: Vec<u8>)
    requires
        start <= end <= src@.len(),
    ensures
        out@.len() == end - start,
{
    let mut out: Vec<u8> = Vec::new();
    let mut i = start;
    while i < end
        invariant
            start <= i <= end <= src@.len(),
            out@.len() == i - start,
        decreases end - i,
    {
        out.push(src[i]);
        i += 1;
    }
    out
}

fn append_bytes(dst: &mut Vec<u8>, src: &[u8])
{
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src@.len(),
        decreases src@.len() - i,
    {
        dst.push(src[i]);
        i += 1;
    }
}

/// Zero-alloc variant of `xattr_parse_name`: returns `(e_name_index, suffix_start)`.
pub fn xattr_parse_name_slice(full: &[u8]) -> (res: Result<(u8, usize)>)
    ensures
        res matches Ok((_, off)) ==> off <= full@.len(),
{
    if full.len() == 0 || bytes_has_nul(full) {
        return Err(Error::Invalid);
    }
    let p_user = b"user.";
    if bytes_starts_with(full, p_user) {
        let suf_len = full.len() - 5usize;
        if suf_len == 0 {
            return Err(Error::Invalid);
        }
        if suf_len > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        return Ok((EXT4_XATTR_INDEX_USER, 5usize));
    }
    let p_acl_acc = b"system.posix_acl_access";
    if bytes_eq(full, p_acl_acc) {
        return Ok((EXT4_XATTR_INDEX_POSIX_ACL_ACCESS, full.len()));
    }
    let p_acl_def = b"system.posix_acl_default";
    if bytes_eq(full, p_acl_def) {
        return Ok((EXT4_XATTR_INDEX_POSIX_ACL_DEFAULT, full.len()));
    }
    let p_trusted = b"trusted.";
    if bytes_starts_with(full, p_trusted) {
        let suf_len = full.len() - 8usize;
        if suf_len == 0 {
            return Err(Error::Invalid);
        }
        if suf_len > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        return Ok((EXT4_XATTR_INDEX_TRUSTED, 8usize));
    }
    let p_security = b"security.";
    if bytes_starts_with(full, p_security) {
        let suf_len = full.len() - 9usize;
        if suf_len == 0 {
            return Err(Error::Invalid);
        }
        if suf_len > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        return Ok((EXT4_XATTR_INDEX_SECURITY, 9usize));
    }
    Err(Error::Unsupported("xattr namespace"))
}

/// Map a full xattr name (e.g. `b"user.foo"`) into `(e_name_index, suffix)`.
pub fn xattr_parse_name(full: &[u8]) -> (res: Result<(u8, Vec<u8>)>)
{
    if full.len() == 0 || bytes_has_nul(full) {
        return Err(Error::Invalid);
    }
    let p_user = b"user.";
    if bytes_starts_with(full, p_user) {
        let suf_len = full.len() - 5usize;
        if suf_len == 0 {
            return Err(Error::Invalid);
        }
        if suf_len > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        return Ok((EXT4_XATTR_INDEX_USER, copy_subvec(full, 5, full.len())));
    }
    let p_acl_acc = b"system.posix_acl_access";
    if bytes_eq(full, p_acl_acc) {
        return Ok((EXT4_XATTR_INDEX_POSIX_ACL_ACCESS, Vec::new()));
    }
    let p_acl_def = b"system.posix_acl_default";
    if bytes_eq(full, p_acl_def) {
        return Ok((EXT4_XATTR_INDEX_POSIX_ACL_DEFAULT, Vec::new()));
    }
    let p_trusted = b"trusted.";
    if bytes_starts_with(full, p_trusted) {
        let suf_len = full.len() - 8usize;
        if suf_len == 0 {
            return Err(Error::Invalid);
        }
        if suf_len > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        return Ok((EXT4_XATTR_INDEX_TRUSTED, copy_subvec(full, 8, full.len())));
    }
    let p_security = b"security.";
    if bytes_starts_with(full, p_security) {
        let suf_len = full.len() - 9usize;
        if suf_len == 0 {
            return Err(Error::Invalid);
        }
        if suf_len > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        return Ok((EXT4_XATTR_INDEX_SECURITY, copy_subvec(full, 9, full.len())));
    }
    Err(Error::Unsupported("xattr namespace"))
}

/// Format an on-disk `(e_name_index, suffix)` back into a full attribute name.
pub fn xattr_format_name(idx: u8, suffix: &[u8]) -> (res: Option<Vec<u8>>)
{
    if idx == EXT4_XATTR_INDEX_USER {
        let mut out = copy_subvec(b"user.", 0, 5);
        append_bytes(&mut out, suffix);
        Some(out)
    } else if idx == EXT4_XATTR_INDEX_POSIX_ACL_ACCESS {
        if suffix.len() != 0 {
            None
        } else {
            Some(copy_subvec(b"system.posix_acl_access", 0, 23))
        }
    } else if idx == EXT4_XATTR_INDEX_POSIX_ACL_DEFAULT {
        if suffix.len() != 0 {
            None
        } else {
            Some(copy_subvec(b"system.posix_acl_default", 0, 24))
        }
    } else if idx == EXT4_XATTR_INDEX_TRUSTED {
        let mut out = copy_subvec(b"trusted.", 0, 8);
        append_bytes(&mut out, suffix);
        Some(out)
    } else if idx == EXT4_XATTR_INDEX_SECURITY {
        let mut out = copy_subvec(b"security.", 0, 9);
        append_bytes(&mut out, suffix);
        Some(out)
    } else if idx == EXT4_XATTR_INDEX_SYSTEM {
        let mut out = copy_subvec(b"system.", 0, 7);
        append_bytes(&mut out, suffix);
        Some(out)
    } else {
        None
    }
}

pub fn xattr_pad4(n: usize) -> (res: usize)
    requires
        n <= 0x1000_0000usize,
    ensures
        res >= n,
        res <= n + 3,
        res % 4 == 0,
{
    let rem = n % 4usize;
    if rem == 0 {
        n
    } else {
        n + (4usize - rem)
    }
}

pub fn xattr_entry_size(name_len: usize) -> (res: usize)
    requires
        name_len <= EXT4_XATTR_NAME_MAX,
    ensures
        16 + name_len <= res && res <= 272,
        res % 4 == 0,
{
    16usize + xattr_pad4(name_len)
}

fn xattr_cmp_key(idx_a: u8, name_a: &[u8], idx_b: u8, name_b: &[u8]) -> (res: i32)
{
    if idx_a < idx_b {
        return -1;
    }
    if idx_a > idx_b {
        return 1;
    }
    if name_a.len() < name_b.len() {
        return -1;
    }
    if name_a.len() > name_b.len() {
        return 1;
    }
    let mut i: usize = 0;
    while i < name_a.len()
        invariant
            0 <= i <= name_a@.len(),
            name_a@.len() == name_b@.len(),
        decreases name_a@.len() - i,
    {
        if name_a[i] < name_b[i] {
            return -1;
        }
        if name_a[i] > name_b[i] {
            return 1;
        }
        i += 1;
    }
    0
}

fn rol32(x: u32, s: u32) -> (res: u32)
    requires
        0 < s && s < 32,
{
    (x << s) | (x >> (32u32 - s))
}

fn xattr_hash_entry(name: &[u8], padded_val: &[u8]) -> (res: u32)
    requires
        padded_val@.len() % 4 == 0,
{
    let mut hash: u32 = 0;
    let mut i: usize = 0;
    while i < name.len()
        invariant
            0 <= i <= name@.len(),
        decreases name@.len() - i,
    {
        hash = rol32(hash, 5) ^ (name[i] as u32);
        i += 1;
    }
    let mut j: usize = 0;
    while padded_val.len() - j >= 4
        invariant
            0 <= j <= padded_val@.len(),
            padded_val@.len() % 4 == 0,
            j % 4 == 0,
        decreases padded_val@.len() - j,
    {
        hash = rol32(hash, 16) ^ le32(padded_val, j);
        j += 4;
    }
    hash
}

fn xattr_rehash_entries(hashes: &[u32]) -> (res: u32)
{
    let mut hash: u32 = 0;
    let mut i: usize = 0;
    while i < hashes.len()
        invariant
            0 <= i <= hashes@.len(),
        decreases hashes@.len() - i,
    {
        let h = hashes[i];
        if h == 0 {
            return 0;
        }
        hash = rol32(hash, 16) ^ h;
        i += 1;
    }
    hash
}

pub fn xattr_block_csum(csum_seed: u32, pblk: u64, blk: &[u8], bs: usize) -> (res: u32)
    requires
        32 <= bs && bs <= blk@.len(),
{
    let lo = (pblk & 0xffff_ffffu64) as u32;
    let hi = (pblk >> 32u64) as u32;
    let c1 = crc32c_u32_le(csum_seed, lo);
    let c2 = crc32c_u32_le(c1, hi);
    let c3 = crc32c(c2, &blk[..16]);
    let c4 = crc32c_u32_le(c3, 0);
    crc32c(c4, &blk[20..bs])
}

pub fn xattr_entries_find(entries: &[XattrEntry], idx: u8, name: &[u8]) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() < entries@.len(),
{
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
        decreases entries@.len() - i,
    {
        if entries[i].name_index == idx && bytes_eq(&entries[i].name, name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub fn xattr_entries_upsert(
    entries: &mut Vec<XattrEntry>,
    idx: u8,
    name: &[u8],
    value: &[u8],
)
{
    let name_vec = copy_subvec(name, 0, name.len());
    let val_vec = copy_subvec(value, 0, value.len());
    let new_entry = XattrEntry {
        name_index: idx,
        name: name_vec,
        value: val_vec,
    };

    if let Some(pos) = xattr_entries_find(entries, idx, name) {
        entries[pos] = new_entry;
        return;
    }

    let mut insert_at: usize = entries.len();
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
            insert_at <= entries@.len(),
        decreases entries@.len() - i,
    {
        if xattr_cmp_key(idx, name, entries[i].name_index, &entries[i].name) < 0 {
            insert_at = i;
            break;
        }
        i += 1;
    }

    let mut out: Vec<XattrEntry> = Vec::new();
    let mut k: usize = 0;
    while k < insert_at
        invariant
            0 <= k <= insert_at <= entries@.len(),
        decreases insert_at - k,
    {
        out.push(entries[k].clone());
        k += 1;
    }
    out.push(new_entry);
    while k < entries.len()
        invariant
            0 <= k <= entries@.len(),
        decreases entries@.len() - k,
    {
        out.push(entries[k].clone());
        k += 1;
    }
    *entries = out;
}

pub fn xattr_entries_delete(
    entries: &mut Vec<XattrEntry>,
    idx: u8,
    name: &[u8],
) -> (removed: bool)
{
    let pos_opt = xattr_entries_find(entries, idx, name);
    let pos = match pos_opt {
        Some(p) => p,
        None => return false,
    };
    let mut out: Vec<XattrEntry> = Vec::new();
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
        decreases entries@.len() - i,
    {
        if i != pos {
            out.push(entries[i].clone());
        }
        i += 1;
    }
    *entries = out;
    true
}

fn xattr_parse_region(
    buf: &[u8],
    first_off: usize,
    value_base: usize,
    end_off: usize,
) -> (res: Result<Vec<XattrEntry>>)
    requires
        value_base <= first_off <= end_off <= buf@.len(),
        end_off <= 65536usize,
{
    let mut entries: Vec<XattrEntry> = Vec::new();
    let mut pos = first_off;
    let mut min_val_off = end_off;
    let mut terminated = false;

    while end_off - pos >= 4
        invariant
            value_base <= first_off <= pos <= end_off <= buf@.len(),
            end_off <= 65536usize,
            pos <= min_val_off <= end_off,
        decreases end_off - pos,
    {
        if le32(buf, pos) == 0 {
            terminated = true;
            break;
        }
        if end_off - pos < EXT4_XATTR_ENTRY_HDR_SIZE {
            return Err(Error::Corrupt("xattr entry header"));
        }
        let name_len = buf[pos] as usize;
        let name_index = buf[pos + 1];
        let value_offs = le16(buf, pos + 2) as usize;
        let value_inum = le32(buf, pos + 4);
        let value_size = le32(buf, pos + 8) as usize;
        if value_inum != 0 {
            return Err(Error::Unsupported("ea_inode"));
        }
        let next_pos = pos + xattr_entry_size(name_len);
        if next_pos > min_val_off || min_val_off - next_pos < 4 {
            return Err(Error::Corrupt("xattr entry overflow"));
        }
        let name = copy_subvec(buf, pos + 16, pos + 16 + name_len);
        let value = if value_size == 0 {
            Vec::new()
        } else {
            if value_offs > end_off - value_base {
                return Err(Error::Corrupt("xattr value offset"));
            }
            let val_start = value_base + value_offs;
            if value_size > end_off - val_start {
                return Err(Error::Corrupt("xattr value length"));
            }
            if val_start < next_pos + 4 {
                return Err(Error::Corrupt("xattr entry/value overlap"));
            }
            if val_start < min_val_off {
                min_val_off = val_start;
            }
            copy_subvec(buf, val_start, val_start + value_size)
        };
        entries.push(XattrEntry {
            name_index,
            name,
            value,
        });
        pos = next_pos;
    }

    if !terminated {
        return Err(Error::Corrupt("unterminated xattr list"));
    }
    if min_val_off - pos < 4 {
        return Err(Error::Corrupt("xattr terminator overlap"));
    }
    Ok(entries)
}

fn xattr_encode_region(
    buf: &mut [u8],
    entries: &[XattrEntry],
    first_off: usize,
    value_base: usize,
    end_off: usize,
    compute_hashes: bool,
) -> (res: Result<Vec<u32>>)
    requires
        value_base <= first_off <= end_off <= old(buf)@.len(),
        end_off - value_base <= 65536,
    ensures
        final(buf)@.len() == old(buf)@.len(),
        forall|k: int| 0 <= k < first_off ==> #[trigger] final(buf)@[k] == old(buf)@[k],
        forall|k: int| end_off <= k < old(buf)@.len() ==> #[trigger] final(buf)@[k] == old(buf)@[k],
{
    let avail = end_off - first_off;
    if avail < 4 || avail > 65536 {
        return Err(Error::NoSpace);
    }
    let mut entry_bytes: usize = 4;
    let mut val_bytes: usize = 0;
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries@.len(),
            4 <= entry_bytes,
            avail <= 65536,
            entry_bytes + val_bytes <= avail,
        decreases entries@.len() - i,
    {
        if entries[i].name.len() > EXT4_XATTR_NAME_MAX {
            return Err(Error::NameTooLong);
        }
        if entries[i].value.len() > avail {
            return Err(Error::NoSpace);
        }
        let e_sz = xattr_entry_size(entries[i].name.len());
        let v_sz = xattr_pad4(entries[i].value.len());
        if e_sz > avail - entry_bytes - val_bytes {
            return Err(Error::NoSpace);
        }
        entry_bytes += e_sz;
        if v_sz > avail - entry_bytes - val_bytes {
            return Err(Error::NoSpace);
        }
        val_bytes += v_sz;
        i += 1;
    }

    let mut z = first_off;
    while z < end_off
        invariant
            value_base <= first_off <= z <= end_off <= buf@.len(),
            buf@.len() == old(buf)@.len(),
            forall|k: int| 0 <= k < first_off ==> #[trigger] buf@[k] == old(buf)@[k],
            forall|k: int| end_off <= k < old(buf)@.len() ==> #[trigger] buf@[k] == old(buf)@[k],
        decreases end_off - z,
    {
        buf[z] = 0u8;
        z += 1;
    }

    let mut entry_cursor = first_off;
    let mut val_cursor = end_off;
    let mut hashes: Vec<u32> = Vec::new();
    let mut rem_entries = entry_bytes - 4usize;
    let mut j: usize = 0;
    while j < entries.len()
        invariant
            0 <= j <= entries@.len(),
            avail <= 65536,
            value_base <= first_off <= entry_cursor,
            entry_cursor + rem_entries + 4 <= val_cursor <= end_off <= buf@.len(),
            end_off - value_base <= 65536,
            buf@.len() == old(buf)@.len(),
            forall|k: int| 0 <= k < first_off ==> #[trigger] buf@[k] == old(buf)@[k],
            forall|k: int| end_off <= k < old(buf)@.len() ==> #[trigger] buf@[k] == old(buf)@[k],
        decreases entries@.len() - j,
    {
        let e = &entries[j];
        if e.name.len() > EXT4_XATTR_NAME_MAX || e.value.len() > avail {
            return Err(Error::NoSpace);
        }
        let e_sz = xattr_entry_size(e.name.len());
        let v_sz = if e.value.len() == 0 { 0usize } else { xattr_pad4(e.value.len()) };
        if e_sz > rem_entries || v_sz > val_cursor - entry_cursor || (val_cursor - v_sz) - entry_cursor < rem_entries + 4 {
            return Err(Error::NoSpace);
        }

        let v_offs: u16 = if e.value.len() == 0 {
            0u16
        } else {
            val_cursor -= v_sz;
            let mut vi: usize = 0;
            while vi < e.value.len()
                invariant
                    0 <= vi <= e.value@.len() <= v_sz,
                    first_off <= entry_cursor,
                    entry_cursor + e_sz + 4 <= val_cursor,
                    val_cursor + e.value@.len() <= val_cursor + v_sz <= end_off <= buf@.len(),
                    buf@.len() == old(buf)@.len(),
                    forall|k: int| 0 <= k < first_off ==> #[trigger] buf@[k] == old(buf)@[k],
                    forall|k: int| end_off <= k < old(buf)@.len() ==> #[trigger] buf@[k] == old(buf)@[k],
                decreases e.value@.len() - vi,
            {
                buf[val_cursor + vi] = e.value[vi];
                vi += 1;
            }
            let rel = val_cursor - value_base;
            if rel > 0xffffusize {
                return Err(Error::NoSpace);
            }
            rel as u16
        };

        let h: u32 = if compute_hashes {
            if e.value.len() == 0 {
                xattr_hash_entry(&e.name, &[])
            } else {
                xattr_hash_entry(&e.name, &buf[val_cursor..val_cursor + v_sz])
            }
        } else {
            0u32
        };

        buf[entry_cursor] = e.name.len() as u8;
        buf[entry_cursor + 1] = e.name_index;
        put_le16(buf, entry_cursor + 2, v_offs);
        put_le32(buf, entry_cursor + 4, 0u32);
        put_le32(buf, entry_cursor + 8, e.value.len() as u32);
        put_le32(buf, entry_cursor + 12, h);

        let mut ni: usize = 0;
        while ni < e.name.len()
            invariant
                0 <= ni <= e.name@.len(),
                16 + e.name@.len() <= e_sz,
                first_off <= entry_cursor,
                entry_cursor + e_sz + 4 <= val_cursor <= end_off <= buf@.len(),
                buf@.len() == old(buf)@.len(),
                forall|k: int| 0 <= k < first_off ==> #[trigger] buf@[k] == old(buf)@[k],
                forall|k: int| end_off <= k < old(buf)@.len() ==> #[trigger] buf@[k] == old(buf)@[k],
            decreases e.name@.len() - ni,
        {
            buf[entry_cursor + 16 + ni] = e.name[ni];
            ni += 1;
        }

        hashes.push(h);
        entry_cursor += e_sz;
        rem_entries -= e_sz;
        j += 1;
    }

    Ok(hashes)
}

pub fn xattr_ibody_range(inode_size: usize, extra_isize: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> ({
            let h = res.unwrap();
            128 <= h && h + 4 <= inode_size && inode_size <= 65536usize
        }),
{
    if inode_size <= 128 || inode_size > 65536usize {
        return None;
    }
    if extra_isize > inode_size - 128 || (extra_isize % 4usize) != 0 {
        return None;
    }
    let hdr_off = 128usize + extra_isize;
    if hdr_off + 4 > inode_size {
        return None;
    }
    Some(hdr_off)
}

pub fn xattr_ibody_list(
    raw: &[u8],
    inode_size: usize,
    extra_isize: usize,
) -> (res: Result<Vec<XattrEntry>>)
    requires
        inode_size <= raw@.len(),
{
    let hdr_off = match xattr_ibody_range(inode_size, extra_isize) {
        Some(h) => h,
        None => return Ok(Vec::new()),
    };
    let magic = le32(raw, hdr_off);
    if magic == 0 {
        return Ok(Vec::new());
    }
    if magic != EXT4_XATTR_MAGIC {
        return Err(Error::Corrupt("ibody xattr magic"));
    }
    let first = hdr_off + 4;
    xattr_parse_region(raw, first, first, inode_size)
}

pub fn xattr_ibody_write(
    raw: &mut [u8],
    inode_size: usize,
    extra_isize: usize,
    entries: &[XattrEntry],
) -> (res: Result<()>)
    requires
        inode_size <= old(raw)@.len(),
    ensures
        final(raw)@.len() == old(raw)@.len(),
{
    let hdr_off = match xattr_ibody_range(inode_size, extra_isize) {
        Some(h) => h,
        None => return if entries.len() == 0 { Ok(()) } else { Err(Error::NoSpace) },
    };
    if entries.len() == 0 {
        let mut z = hdr_off;
        while z < inode_size
            invariant
                hdr_off <= z <= inode_size <= raw@.len(),
                raw@.len() == old(raw)@.len(),
            decreases inode_size - z,
        {
            raw[z] = 0u8;
            z += 1;
        }
        return Ok(());
    }
    let saved_hdr = le32(raw, hdr_off);
    let first = hdr_off + 4;
    // Save old ibody tail bytes? Callers pass validated space or we rollback if NoSpace:
    let backup = copy_subvec(raw, hdr_off, inode_size);
    put_le32(raw, hdr_off, EXT4_XATTR_MAGIC);
    match xattr_encode_region(raw, entries, first, first, inode_size, false) {
        Ok(_) => Ok(()),
        Err(e) => {
            let mut r: usize = 0;
            while r < backup.len()
                invariant
                    0 <= r <= backup@.len(),
                    hdr_off + backup@.len() == inode_size <= raw@.len(),
                    raw@.len() == old(raw)@.len(),
                decreases backup@.len() - r,
            {
                raw[hdr_off + r] = backup[r];
                r += 1;
            }
            put_le32(raw, hdr_off, saved_hdr);
            Err(e)
        }
    }
}

pub fn xattr_block_parse_header(
    blk: &[u8],
    bs: usize,
    pblk: u64,
    csum_seed: u32,
    check_csum: bool,
) -> (res: Result<u32>)
    requires
        1024 <= bs && bs <= blk@.len(),
{
    if le32(blk, 0) != EXT4_XATTR_MAGIC {
        return Err(Error::Corrupt("xattr block magic"));
    }
    let refcount = le32(blk, 4);
    let blocks = le32(blk, 8);
    if refcount == 0 || blocks != 1 {
        return Err(Error::Corrupt("xattr block header"));
    }
    if check_csum {
        let stored = le32(blk, 16);
        let calc = xattr_block_csum(csum_seed, pblk, blk, bs);
        if stored != calc {
            return Err(Error::Corrupt("xattr block checksum"));
        }
    }
    Ok(refcount)
}

pub fn xattr_block_list(
    blk: &[u8],
    bs: usize,
    pblk: u64,
    csum_seed: u32,
    check_csum: bool,
) -> (res: Result<(u32, Vec<XattrEntry>)>)
    requires
        1024 <= bs && bs <= 65536 && bs <= blk@.len(),
{
    let refcount = match xattr_block_parse_header(blk, bs, pblk, csum_seed, check_csum) {
        Ok(r) => r,
        Err(e) => return Err(e),
    };
    let entries = match xattr_parse_region(blk, EXT4_XATTR_HEADER_SIZE, 0, bs) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    Ok((refcount, entries))
}

pub fn xattr_block_encode(
    blk: &mut [u8],
    bs: usize,
    pblk: u64,
    csum_seed: u32,
    use_csum: bool,
    refcount: u32,
    entries: &[XattrEntry],
) -> (res: Result<()>)
    requires
        1024 <= bs && bs <= 65536 && bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    if refcount == 0 || entries.len() == 0 {
        return Err(Error::Invalid);
    }
    let backup = copy_subvec(blk, 0, bs);
    let hashes = match xattr_encode_region(blk, entries, EXT4_XATTR_HEADER_SIZE, 0, bs, true) {
        Ok(h) => h,
        Err(e) => {
            let mut r: usize = 0;
            while r < bs
                invariant
                    0 <= r <= bs <= blk@.len(),
                    backup@.len() == bs,
                    blk@.len() == old(blk)@.len(),
                decreases bs - r,
            {
                blk[r] = backup[r];
                r += 1;
            }
            return Err(e);
        }
    };
    let h_hash = xattr_rehash_entries(&hashes);
    put_le32(blk, 0, EXT4_XATTR_MAGIC);
    put_le32(blk, 4, refcount);
    put_le32(blk, 8, 1u32);
    put_le32(blk, 12, h_hash);
    put_le32(blk, 16, 0u32);
    put_le32(blk, 20, 0u32);
    put_le32(blk, 24, 0u32);
    put_le32(blk, 28, 0u32);
    if use_csum {
        let c = xattr_block_csum(csum_seed, pblk, blk, bs);
        put_le32(blk, 16, c);
    }
    Ok(())
}

pub fn xattr_block_set_refcount(
    blk: &mut [u8],
    bs: usize,
    pblk: u64,
    csum_seed: u32,
    use_csum: bool,
    refcount: u32,
)
    requires
        1024 <= bs && bs <= old(blk)@.len(),
    ensures
        final(blk)@.len() == old(blk)@.len(),
{
    put_le32(blk, 4, refcount);
    if use_csum {
        put_le32(blk, 16, 0u32);
        let c = xattr_block_csum(csum_seed, pblk, blk, bs);
        put_le32(blk, 16, c);
    } else {
        put_le32(blk, 16, 0u32);
    }
}

} // verus!
