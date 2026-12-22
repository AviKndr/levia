// SPDX-License-Identifier: Apache-2.0
//! Device Mapper (`/dev/mapper/control`) and `dm-verity` block target.
extern crate alloc;

use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{bytes_slice_to_utf8_string, vec_set, vec_zeroed};
use vfs::{dev_major, dev_minor, mkdev, CharDevice, CharDeviceNode, Vfs, S_IFBLK};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

const DM_IOCTL_SIZE: usize = 312;
const DM_MAX_MINORS: u32 = 128;

const DM_READONLY_FLAG: u32 = 1 << 0;
const DM_SUSPEND_FLAG: u32 = 1 << 1;
const DM_STATUS_TABLE_FLAG: u32 = 1 << 4;
const DM_ACTIVE_PRESENT_FLAG: u32 = 1 << 5;
const DM_INACTIVE_PRESENT_FLAG: u32 = 1 << 6;
const DM_BUFFER_FULL_FLAG: u32 = 1 << 8;

const DM_VERSION_CMD: u32 = 0;
const DM_REMOVE_ALL_CMD: u32 = 1;
const DM_LIST_DEVICES_CMD: u32 = 2;
const DM_DEV_CREATE_CMD: u32 = 3;
const DM_DEV_REMOVE_CMD: u32 = 4;
const DM_DEV_RENAME_CMD: u32 = 5;
const DM_DEV_SUSPEND_CMD: u32 = 6;
const DM_DEV_STATUS_CMD: u32 = 7;
const DM_DEV_WAIT_CMD: u32 = 8;
const DM_TABLE_LOAD_CMD: u32 = 9;
const DM_TABLE_CLEAR_CMD: u32 = 10;
const DM_TABLE_DEPS_CMD: u32 = 11;
const DM_TABLE_STATUS_CMD: u32 = 12;
const DM_LIST_VERSIONS_CMD: u32 = 13;
const DM_TARGET_MSG_CMD: u32 = 14;

const BLKROGET: u32 = 0x125e;
const BLKGETSIZE: u32 = 0x1260;
const BLKFLSBUF: u32 = 0x1261;
const BLKSSZGET: u32 = 0x1268;
const BLKBSZGET: u32 = 0x8008_1270;
const BLKGETSIZE64: u32 = 0x8008_1272;
const BLKRASET: u32 = 0x1262;
const BLKRAGET: u32 = 0x1263;
const BLKPBSZGET: u32 = 0x127b;

pub struct DmVerityTable {
    pub sector_start: u64,
    pub sector_count: u64,
    pub version: u32,
    pub is_linear: bool,
    pub is_error: bool,
    pub linear_start_sector: u64,
    pub data_rdev: u32,
    pub hash_rdev: u32,
    pub data_part_off: u64,
    pub hash_part_off: u64,
    pub data_block_size: usize,
    pub hash_block_size: usize,
    pub num_data_blocks: u64,
    pub root_hash: [u8; 32],
    pub salt: Vec<u8>,
    pub levels: Vec<(u64, u64)>,
    pub raw_params: String,
}

#[derive(Clone)]
pub struct DmSlotState {
    pub minor: u32,
    pub name: String,
    pub uuid: String,
    pub suspended: bool,
    pub event_nr: u32,
    pub corrupted: bool,
    pub table_gen: u64,
    pub active: Option<Arc<DmVerityTable>>,
    pub inactive: Option<Arc<DmVerityTable>>,
}

const DM_HASH_CACHE_MAX: usize = 1024;

fn dm_data_cache_max() -> usize {
    if crate::memory::total_kb() >= 2_097_152 { 16384usize } else { 4096usize }
}

exec static DM_HASH_CACHE_CLASS: LockClass = LockClass::new("dm_hash_cache");
exec static DM_DATA_CACHE_CLASS: LockClass = LockClass::new("dm_data_cache");

struct DmHashCache {
    map: BTreeMap<(u64, u64), Arc<Vec<u8>>>,
    order: VecDeque<(u64, u64)>,
}

struct DmDataCache {
    map: BTreeMap<(u32, u64, u64), Arc<Vec<u8>>>,
    order: VecDeque<(u32, u64, u64)>,
}

exec static DM_DATA_CACHE: Mutex<DmDataCache> = Mutex::new(
    &DM_DATA_CACHE_CLASS,
    DmDataCache {
        map: BTreeMap::new(),
        order: VecDeque::new(),
    },
);

fn dm_data_cache_probe_run(
    minor: u32,
    table_gen: u64,
    first_blk: u64,
    max_blks: usize,
) -> (res: (Option<Arc<Vec<u8>>>, usize))
    requires
        max_blks >= 1usize,
    ensures
        res.1 <= max_blks,
        res.0.is_none() ==> (1usize <= res.1 && res.1 <= max_blks),
{
    let g = DM_DATA_CACHE.lock();
    if let Some(v) = g.map.get(&(minor, table_gen, first_blk)) {
        return (Some(v.clone()), 0usize);
    }
    let mut k: usize = 1;
    while k < max_blks
        invariant
            1usize <= k <= max_blks,
        decreases max_blks - k,
    {
        if g.map.contains_key(&(minor, table_gen, first_blk.saturating_add(k as u64))) {
            break;
        }
        k += 1;
    }
    (None, k)
}

fn dm_data_cache_insert_batch(
    minor: u32,
    table_gen: u64,
    cur_gen: &AtomicU64Cell,
    items: &[(u64, Arc<Vec<u8>>)],
) {
    if items.is_empty() || cur_gen.load() != table_gen {
        return;
    }
    let cap = dm_data_cache_max();
    let mut g = DM_DATA_CACHE.lock();
    if cur_gen.load() != table_gen {
        return;
    }
    let mut ii: usize = 0;
    while ii < items.len()
        invariant 0 <= ii <= items@.len(),
        decreases items@.len() - ii,
    {
        let (blk_idx, ref blk) = items[ii];
        let key = (minor, table_gen, blk_idx);
        if !g.map.contains_key(&key) {
            let mut ev_lim: usize = cap.saturating_add(4);
            while ev_lim > 0 && g.map.len() >= cap
                decreases ev_lim,
            {
                ev_lim -= 1;
                let Some(old_k) = g.order.pop_front() else {
                    g.map.clear();
                    break;
                };
                g.map.remove(&old_k);
            }
            if g.map.len() >= cap {
                g.map.clear();
                g.order.clear();
            }
            g.order.push_back(key);
            g.map.insert(key, blk.clone());
        }
        ii += 1;
    }
}

fn dm_data_cache_invalidate_minor(minor: u32) {
    let mut g = DM_DATA_CACHE.lock();
    let mut kept = VecDeque::new();
    let mut lim: usize = g.order.len();
    while lim > 0
        decreases lim,
    {
        lim -= 1;
        let Some(k) = g.order.pop_front() else {
            break;
        };
        if k.0 == minor {
            g.map.remove(&k);
        } else {
            kept.push_back(k);
        }
    }
    g.order = kept;
}

pub fn shrink_dm_caches(target_pages: usize) -> usize {
    if target_pages == 0 {
        return 0;
    }
    let Some(mut g) = DM_DATA_CACHE.try_lock() else {
        return 0;
    };
    let mut freed: usize = 0;
    let mut lim: usize = g.order.len().saturating_add(1);
    while lim > 0 && freed < target_pages && !g.map.is_empty()
        invariant 0usize <= freed,
        decreases lim,
    {
        lim -= 1;
        if let Some(old_k) = g.order.pop_front() {
            if g.map.remove(&old_k).is_some() {
                freed = freed.saturating_add(1);
            }
        } else {
            let n = g.map.len();
            g.map.clear();
            freed = freed.saturating_add(n);
            break;
        }
    }
    if freed < target_pages && !g.map.is_empty() {
        let n = g.map.len();
        g.map.clear();
        g.order.clear();
        freed = freed.saturating_add(n);
    }
    freed
}

pub struct DmDevice {
    pub minor: u32,
    pub st: Mutex<DmSlotState>,
    cur_gen: AtomicU64Cell,
    hash_cache: Mutex<DmHashCache>,
}

impl DmDevice {
    fn new(minor: u32, name: String, uuid: String) -> Arc<Self> {
        let gen = DM_TABLE_GEN_SEQ.fetch_add(1);
        Arc::new(Self {
            minor,
            st: Mutex::new(
                &DM_DEV_CLASS,
                DmSlotState {
                    minor,
                    name,
                    uuid,
                    suspended: false,
                    event_nr: 0,
                    corrupted: false,
                    table_gen: gen,
                    active: None,
                    inactive: None,
                },
            ),
            cur_gen: AtomicU64Cell::new(gen),
            hash_cache: Mutex::new(
                &DM_HASH_CACHE_CLASS,
                DmHashCache {
                    map: BTreeMap::new(),
                    order: VecDeque::new(),
                },
            ),
        })
    }

    fn clear_hash_cache(&self) {
        {
            let mut g = self.hash_cache.lock();
            g.map.clear();
            g.order.clear();
        }
        dm_data_cache_invalidate_minor(self.minor);
    }

    pub fn size_bytes(&self) -> u64 {
        let g = self.st.lock();
        match &g.active {
            Some(t) => t.sector_count.saturating_mul(512),
            None => 0,
        }
    }

    pub fn block_size(&self) -> usize {
        let g = self.st.lock();
        match &g.active {
            Some(t) => t.data_block_size,
            None => 4096,
        }
    }

    pub fn read_verified(&self, off: u64, out: &mut [u8]) -> vfs::Result<usize> {
        let (tbl, corrupted, table_gen) = {
            let g = self.st.lock();
            if g.suspended {
                return Err(EAGAIN);
            }
            (g.active.clone(), g.corrupted, g.table_gen)
        };
        if corrupted {
            return Err(EIO);
        }
        let tbl = match tbl {
            Some(t) => t,
            None => return Err(EIO),
        };
        let total_sz = tbl.sector_count.saturating_mul(512);
        if off >= total_sz || out.is_empty() {
            return Ok(0);
        }
        let rem_avail = total_sz - off;
        let to_read = if (out.len() as u64) < rem_avail { out.len() } else { rem_avail as usize };
        if tbl.is_error {
            return Err(EIO);
        }
        if tbl.is_linear {
            let base_off = tbl.linear_start_sector.saturating_mul(512).saturating_add(off);
            let mut done: usize = 0;
            while done < to_read
                invariant 0 <= done <= to_read <= out@.len(),
                decreases to_read - done,
            {
                let rem = to_read - done;
                let take = if rem > 4_194_304 { 4_194_304 } else { rem };
                let end = done + take;
                match read_raw_rdev_part(tbl.data_rdev, tbl.data_part_off, base_off.saturating_add(done as u64), &mut out[done..end]) {
                    Ok(()) => {}
                    Err(e) => return Err(e),
                }
                done += take;
            }
            return Ok(done);
        }
        let bsz = tbl.data_block_size;
        if bsz < 512 || bsz > 65536 {
            return Err(EIO);
        }
        let bsz64 = bsz as u64;
        let use_data_cache = bsz == 4096;
        let max_batch_blks: usize = if bsz <= 4096 { 32usize } else { 4usize };
        let mut done: usize = 0;
        while done < to_read
            invariant
                0 <= done <= to_read <= out@.len(),
                bsz >= 512 && bsz <= 65536,
                bsz64 == bsz as u64,
                max_batch_blks >= 1 && max_batch_blks <= 32usize,
            decreases to_read - done,
        {
            let cur = off.saturating_add(done as u64);
            let first_blk = cur / bsz64;
            if first_blk >= tbl.num_data_blocks {
                break;
            }
            let in_first = (cur % bsz64) as usize;
            let rem_todo = to_read - done;
            let end_byte = (in_first as u64).saturating_add(rem_todo as u64);
            let need_blks_u64 = end_byte.saturating_add(bsz64 - 1) / bsz64;
            let avail_blks_u64 = tbl.num_data_blocks - first_blk;
            let mut batch_blks: usize = 1;
            if use_data_cache {
                let ra_target_u64 = if need_blks_u64 < 8u64 {
                    8u64
                } else if need_blks_u64 > (max_batch_blks as u64) {
                    max_batch_blks as u64
                } else {
                    need_blks_u64
                };
                let mut want_blks: usize = if avail_blks_u64 < ra_target_u64 {
                    avail_blks_u64 as usize
                } else {
                    ra_target_u64 as usize
                };
                if want_blks == 0 {
                    want_blks = 1;
                }
                if want_blks > max_batch_blks {
                    want_blks = max_batch_blks;
                }
                let (hit_opt, run_blks) = dm_data_cache_probe_run(self.minor, table_gen, first_blk, want_blks);
                if let Some(cblk) = hit_opt {
                    if cblk.len() == 4096 {
                        let in_blk = (cur % 4096u64) as usize;
                        let rem_blk = 4096usize - in_blk;
                        let take = if rem_blk < rem_todo { rem_blk } else { rem_todo };
                        if take > 0 && in_blk <= cblk.len() && take <= cblk.len() - in_blk {
                            slice_copy_range(out, done, cblk.as_slice(), in_blk, take);
                            done += take;
                            continue;
                        }
                    }
                } else {
                    batch_blks = run_blks;
                }
            } else {
                batch_blks = if need_blks_u64 < avail_blks_u64 {
                    if need_blks_u64 > (max_batch_blks as u64) { max_batch_blks } else { need_blks_u64 as usize }
                } else if avail_blks_u64 > (max_batch_blks as u64) {
                    max_batch_blks
                } else {
                    avail_blks_u64 as usize
                };
                if batch_blks == 0 {
                    batch_blks = 1;
                }
                if batch_blks > max_batch_blks {
                    batch_blks = max_batch_blks;
                }
            }
            if (batch_blks as u64) > avail_blks_u64 {
                batch_blks = avail_blks_u64 as usize;
            }
            if batch_blks > max_batch_blks {
                batch_blks = max_batch_blks;
            }
            if batch_blks == 0 {
                batch_blks = 1;
            }
            // Fragmented memory: verify fewer blocks at a time.
            let mut buf = crate::usermm::io_buffer(batch_blks.saturating_mul(bsz));
            let fit_blks = buf.len() / bsz;
            if fit_blks < batch_blks {
                batch_blks = if fit_blks > 0 { fit_blks } else { 1 };
            }
            let batch_bytes = batch_blks.saturating_mul(bsz);
            vfs::vops::vec_resize(&mut buf, batch_bytes, 0u8);
            let disk_off = first_blk.saturating_mul(bsz64);
            match read_raw_rdev_part(tbl.data_rdev, tbl.data_part_off, disk_off, buf.as_mut_slice()) {
                Ok(()) => {}
                Err(e) => return Err(e),
            }
            if buf.len() != batch_bytes {
                return Err(EIO);
            }
            let buf_s = buf.as_slice();
            let mut batch_ins: Vec<(u64, Arc<Vec<u8>>)> = if use_data_cache {
                Vec::with_capacity(batch_blks)
            } else {
                Vec::new()
            };
            let mut last_leaf: Option<(u64, Arc<Vec<u8>>)> = None;
            let done_before = done;
            let mut bi: usize = 0;
            while bi < batch_blks
                invariant
                    0 <= bi <= batch_blks <= 32usize,
                    0 <= done_before <= done <= to_read <= out@.len(),
                    bi == 0usize ==> done == done_before,
                    done_before < to_read,
                    bi > 0 ==> done > done_before,
                    in_first < bsz,
                    bsz >= 512 && bsz <= 65536,
                    bsz64 == bsz as u64,
                    buf_s@.len() == batch_bytes,
                    first_blk + (batch_blks as u64) <= tbl.num_data_blocks,
                decreases batch_blks - bi,
            {
                let blk_off = bi.saturating_mul(bsz);
                if blk_off > batch_bytes || bsz > batch_bytes - blk_off {
                    return Err(EIO);
                }
                let blk_slice = &buf_s[blk_off..blk_off + bsz];
                let blk_idx = first_blk + (bi as u64);
                if !verify_data_block_merkle(&tbl, &self.hash_cache, table_gen, &self.cur_gen, blk_idx, blk_slice, &mut last_leaf) {
                    let mut st = self.st.lock();
                    if st.table_gen == table_gen {
                        st.corrupted = true;
                    }
                    return Err(EIO);
                }
                if use_data_cache {
                    let mut cvec = Vec::with_capacity(4096);
                    vfs::vops::vec_extend_from_slice(&mut cvec, blk_slice);
                    batch_ins.push((blk_idx, Arc::new(cvec)));
                }
                if done < to_read {
                    let in_blk = if bi == 0 { in_first } else { 0usize };
                    let rem_blk = bsz - in_blk;
                    let rem_now = to_read - done;
                    let take = if rem_blk < rem_now { rem_blk } else { rem_now };
                    if take == 0 || in_blk > blk_slice.len() || take > blk_slice.len() - in_blk {
                        return Err(EIO);
                    }
                    slice_copy_range(out, done, blk_slice, in_blk, take);
                    done += take;
                }
                bi += 1;
            }
            if use_data_cache && !batch_ins.is_empty() {
                dm_data_cache_insert_batch(self.minor, table_gen, &self.cur_gen, batch_ins.as_slice());
            }
            if done <= done_before {
                break;
            }
        }
        Ok(done)
    }
}

exec static DM_CLASS: LockClass = LockClass::new("dm_table");
exec static DM_DEV_CLASS: LockClass = LockClass::new("dm_dev");
exec static DM_DEVS: SpinLock<BTreeMap<u32, Arc<DmDevice>>> = SpinLock::new(&DM_CLASS, BTreeMap::new());
exec static DM_EVENT_SEQ: AtomicU32Cell = AtomicU32Cell::new(1);
exec static DM_TABLE_GEN_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);

fn huge_encode_dev(maj: u32, min: u32) -> u64 {
    let lo = (min & 0xff) as u64;
    let m = ((maj & 0xfff) as u64) << 8;
    let hi = ((min >> 8) as u64) << 20;
    lo | m | hi
}

fn huge_decode_dev(dev: u64) -> u32 {
    let maj = ((dev >> 8) & 0xfff) as u32;
    let min = ((dev & 0xff) | ((dev >> 12) & 0xffff_ff00)) as u32;
    mkdev(maj, min)
}

fn le32(b: &[u8], off: usize) -> u32 {
    if off <= b.len() && b.len() - off >= 4 {
        vfs::vops::u32_from_le([b[off], b[off + 1], b[off + 2], b[off + 3]])
    } else {
        0
    }
}

fn le64(b: &[u8], off: usize) -> u64 {
    if off <= b.len() && b.len() - off >= 8 {
        vfs::vops::u64_from_le([
            b[off], b[off + 1], b[off + 2], b[off + 3],
            b[off + 4], b[off + 5], b[off + 6], b[off + 7],
        ])
    } else {
        0
    }
}

fn put_le32_vec(v: &mut Vec<u8>, off: usize, val: u32) {
    let bytes = vfs::vops::u32_to_le(val);
    let mut i: usize = 0;
    while i < 4
        invariant 0 <= i <= 4,
        decreases 4 - i,
    {
        if off <= v.len() && i < v.len() - off {
            vec_set(v, off + i, bytes[i]);
        }
        i += 1;
    }
}

fn put_le64_vec(v: &mut Vec<u8>, off: usize, val: u64) {
    let bytes = vfs::vops::u64_to_le(val);
    let mut i: usize = 0;
    while i < 8
        invariant 0 <= i <= 8,
        decreases 8 - i,
    {
        if off <= v.len() && i < v.len() - off {
            vec_set(v, off + i, bytes[i]);
        }
        i += 1;
    }
}

fn put_cstr_vec(v: &mut Vec<u8>, off: usize, max_len: usize, s: &str) {
    let sb = s.as_bytes();
    let mut i: usize = 0;
    while i < max_len
        invariant 0 <= i <= max_len,
        decreases max_len - i,
    {
        let byte = if i < sb.len() && i + 1 < max_len { sb[i] } else { 0u8 };
        if off <= v.len() && i < v.len() - off {
            vec_set(v, off + i, byte);
        }
        i += 1;
    }
}

fn copy_vec_bytes(v: &mut Vec<u8>, off: usize, src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len()
        invariant 0 <= i <= src@.len(),
        decreases src@.len() - i,
    {
        if off <= v.len() && i < v.len() - off {
            vec_set(v, off + i, src[i]);
        }
        i += 1;
    }
}

fn slice_copy_range(dst: &mut [u8], d_off: usize, src: &[u8], s_off: usize, len: usize)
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
            d_off + len <= dst@.len() == old(dst)@.len() == _dmax,
            s_off + len <= src@.len() == _smax,
        decreases len - i,
    {
        dst[d_off + i] = src[s_off + i];
        i += 1;
    }
}

fn cstr_from_slice(b: &[u8]) -> String {
    let mut end: usize = 0;
    while end < b.len() && b[end] != 0
        invariant 0 <= end <= b@.len(),
        decreases b@.len() - end,
    {
        end += 1;
    }
    match bytes_slice_to_utf8_string(&b[..end]) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

fn round_up_8(x: usize) -> usize {
    let r = x % 8;
    if r == 0 { x } else { x.saturating_add(8 - r) }
}

fn dm_minor_name(minor: u32) -> String {
    let mut s = String::from("dm-");
    vfs::vops::push_dec_u64(&mut s, minor as u64);
    s
}

fn loop_dev_name(idx: u32) -> String {
    let mut s = String::from("loop");
    vfs::vops::push_dec_u64(&mut s, idx as u64);
    s
}

fn push_dm_slave_name(out: &mut Vec<String>, rdev: u32) {
    if rdev == 0 {
        return;
    }
    let maj = dev_major(rdev);
    let min = dev_minor(rdev);
    let nm = if maj == 7 {
        loop_dev_name(min)
    } else if maj == 253 {
        dm_minor_name(min)
    } else if maj == 254 {
        let disk_idx = (min / 16) as u8;
        let part = min % 16;
        let mut s = String::from("vd");
        if disk_idx < 26 {
            s.push((b'a' + disk_idx) as char);
        } else {
            s.push('?');
        }
        if part != 0 {
            vfs::vops::push_dec_u64(&mut s, part as u64);
        }
        s
    } else {
        return;
    };
    let mut i: usize = 0;
    while i < out.len()
        invariant 0 <= i <= out@.len(),
        decreases out@.len() - i,
    {
        if vfs::vops::str_eq(out[i].as_str(), nm.as_str()) {
            return;
        }
        i += 1;
    }
    out.push(nm);
}

pub(crate) fn read_virtio_disk_bytes(d: &Arc<crate::virtio_blk::VirtioBlk>, off: u64, out: &mut [u8]) -> vfs::Result<()> {
    let total = out.len();
    if total == 0 {
        return Ok(());
    }
    let disk = crate::virtio_blk::BlkDisk(d.clone());
    let cap_bytes = d.capacity.saturating_mul(512);
    if off.saturating_add(total as u64) > cap_bytes {
        return Err(EIO);
    }
    if (off & 511u64) == 0u64 && (total & 511usize) == 0usize && total <= 16_777_216usize {
        return match <crate::virtio_blk::BlkDisk as ext4::Disk>::read_at(&disk, off, out) {
            Ok(()) => Ok(()),
            Err(_) => Err(EIO),
        };
    }
    let start_aligned = off & !511u64;
    let end_raw = off.saturating_add(total as u64);
    let end_aligned = (end_raw.saturating_add(511)) & !511u64;
    if end_aligned < start_aligned {
        return Err(EIO);
    }
    let span = end_aligned - start_aligned;
    if span > 16_777_216 {
        return Err(EIO);
    }
    let span_usize = span as usize;
    let mut tmp = vec_zeroed(span_usize);
    match <crate::virtio_blk::BlkDisk as ext4::Disk>::read_at(&disk, start_aligned, tmp.as_mut_slice()) {
        Ok(()) => {}
        Err(_) => return Err(EIO),
    }
    let skip = (off.saturating_sub(start_aligned)) as usize;
    if total > tmp.len() || skip > tmp.len() - total {
        return Err(EIO);
    }
    slice_copy_range(out, 0, tmp.as_slice(), skip, total);
    Ok(())
}

fn resolve_rdev_part_off(rdev: u32) -> vfs::Result<u64> {
    let maj = dev_major(rdev);
    let min = dev_minor(rdev);
    if maj != 254 {
        return Ok(0u64);
    }
    let part = min % 16;
    if part == 0 {
        return Ok(0u64);
    }
    let idx = (min / 16) as usize;
    let disks = crate::virtio_blk::disks();
    let d = if idx < disks.len() { disks[idx].clone() } else { return Err(ENXIO); };
    let parts = crate::blk::scan_partitions(&crate::virtio_blk::BlkDisk(d.clone()), d.capacity);
    let mut pi: usize = 0;
    while pi < parts.len()
        invariant 0 <= pi <= parts@.len(),
        decreases parts@.len() - pi,
    {
        if parts[pi].index == part {
            return Ok(parts[pi].start_lba.saturating_mul(512));
        }
        pi += 1;
    }
    Err(ENXIO)
}

fn read_raw_rdev_part(rdev: u32, part_off: u64, off: u64, out: &mut [u8]) -> vfs::Result<()> {
    let maj = dev_major(rdev);
    let min = dev_minor(rdev);
    if maj == 7 {
        let d = match crate::loopdev::get(min) {
            Some(d) => d,
            None => return Err(ENXIO),
        };
        let mut done: usize = 0;
        let len = out.len();
        while done < len
            invariant 0 <= done <= len == out@.len(),
            decreases len - done,
        {
            let n = d.read_bytes(off.saturating_add(done as u64), &mut out[done..len])?;
            if n == 0 {
                return Err(EIO);
            }
            if n > len - done {
                done = len;
            } else {
                done += n;
            }
        }
        Ok(())
    } else if maj == 254 {
        let idx = (min / 16) as usize;
        let disks = crate::virtio_blk::disks();
        let d = if idx < disks.len() { disks[idx].clone() } else { return Err(ENXIO); };
        read_virtio_disk_bytes(&d, part_off.saturating_add(off), out)
    } else {
        Err(ENXIO)
    }
}

pub fn read_raw_rdev(rdev: u32, off: u64, out: &mut [u8]) -> vfs::Result<()> {
    let part_off = resolve_rdev_part_off(rdev)?;
    read_raw_rdev_part(rdev, part_off, off, out)
}

fn dm_verity_verify_block_hw(version: u32, salt: &[u8], block: &[u8], expected: &[u8; 32]) -> bool {
    if !crate::mmu::has_sha256_ce() {
        return image_fs::verity::dm_verity_verify_block(version, salt, block, expected);
    }
    let got = if version == 0 {
        crate::crypto::hw_sha256_two(block, salt)
    } else {
        crate::crypto::hw_sha256_two(salt, block)
    };
    let mut i: usize = 0;
    while i < 32
        invariant 0 <= i <= 32,
        decreases 32 - i,
    {
        if got[i] != expected[i] {
            return false;
        }
        i += 1;
    }
    true
}

fn extract_digest_at(hbuf: &[u8], slot_in_blk: usize) -> Option<[u8; 32]> {
    let hoff = slot_in_blk.saturating_mul(32);
    let _hmax = hbuf.len();
    if 32 > _hmax || hoff > _hmax - 32 {
        return None;
    }
    let mut nxt = [0u8; 32];
    let mut k: usize = 0;
    while k < 32
        invariant 0 <= k <= 32, hoff + 32 <= hbuf@.len() == _hmax,
        decreases 32 - k,
    {
        nxt[k] = hbuf[hoff + k];
        k += 1;
    }
    Some(nxt)
}

fn verify_data_block_merkle(
    tbl: &DmVerityTable,
    hash_cache: &Mutex<DmHashCache>,
    table_gen: u64,
    cur_gen: &AtomicU64Cell,
    data_blk: u64,
    data: &[u8],
    last_leaf: &mut Option<(u64, Arc<Vec<u8>>)>,
) -> bool {
    if data_blk >= tbl.num_data_blocks {
        return false;
    }
    let hbsz = tbl.hash_block_size;
    if hbsz < 32 || hbsz > 65536 {
        return false;
    }
    let hpb = (hbsz / 32) as u64;
    if hpb < 2 {
        return false;
    }
    let levels = tbl.levels.len();
    if levels == 0 {
        return dm_verity_verify_block_hw(tbl.version, tbl.salt.as_slice(), data, &tbl.root_hash);
    }
    // Fast path: check single-leaf caller cache first, then shared `hash_cache`.
    let leaf_hblk_in_lvl = data_blk / hpb;
    let (leaf_start_blk, leaf_cnt) = tbl.levels[0];
    if leaf_hblk_in_lvl >= leaf_cnt {
        return false;
    }
    let leaf_disk_hblk = leaf_start_blk.saturating_add(leaf_hblk_in_lvl);
    let cached_leaf: Option<Arc<Vec<u8>>> = {
        let mut hit: Option<Arc<Vec<u8>>> = None;
        if let Some((lblk, ref buf)) = *last_leaf {
            if lblk == leaf_disk_hblk {
                hit = Some(buf.clone());
            }
        }
        if hit.is_some() {
            hit
        } else {
            let g = hash_cache.lock();
            match g.map.get(&(table_gen, leaf_disk_hblk)) {
                Some(v) => Some(v.clone()),
                None => None,
            }
        }
    };
    if let Some(leaf_buf) = cached_leaf {
        let slot_in_blk = (data_blk % hpb) as usize;
        *last_leaf = Some((leaf_disk_hblk, leaf_buf.clone()));
        if let Some(exp) = extract_digest_at(leaf_buf.as_slice(), slot_in_blk) {
            return dm_verity_verify_block_hw(tbl.version, tbl.salt.as_slice(), data, &exp);
        }
        return false;
    }
    // Slow path: verify chain from root_hash down to leaf block, caching each verified hash block.
    let mut cur_expected = tbl.root_hash;
    let mut lvl_from_top = levels;
    while lvl_from_top > 0
        invariant
            0 <= lvl_from_top <= levels == tbl.levels@.len(),
            hpb >= 2,
            hbsz >= 32 && hbsz <= 65536,
        decreases lvl_from_top,
    {
        lvl_from_top -= 1;
        // Divide data_blk by hpb^(lvl_from_top + 1) to get index in this level
        let mut pow_idx = data_blk;
        let steps = lvl_from_top.saturating_add(1);
        let mut s: usize = 0;
        while s < steps
            invariant 0 <= s <= steps, hpb >= 2,
            decreases steps - s,
        {
            pow_idx /= hpb;
            s += 1;
        }
        let hash_blk_in_lvl = pow_idx;
        let (lvl_start_blk, lvl_cnt) = tbl.levels[lvl_from_top];
        if hash_blk_in_lvl >= lvl_cnt {
            return false;
        }
        let disk_hblk = lvl_start_blk.saturating_add(hash_blk_in_lvl);
        let hkey = (table_gen, disk_hblk);
        let cached_opt: Option<Arc<Vec<u8>>> = {
            let g = hash_cache.lock();
            match g.map.get(&hkey) {
                Some(v) => Some(v.clone()),
                None => None,
            }
        };
        let hbuf_arc: Arc<Vec<u8>> = match cached_opt {
            Some(v) => v,
            None => {
                let mut hbuf = vec_zeroed(hbsz);
                if read_raw_rdev_part(tbl.hash_rdev, tbl.hash_part_off, disk_hblk.saturating_mul(hbsz as u64), hbuf.as_mut_slice()).is_err() {
                    return false;
                }
                if !dm_verity_verify_block_hw(tbl.version, tbl.salt.as_slice(), hbuf.as_slice(), &cur_expected) {
                    return false;
                }
                let arc_v = Arc::new(hbuf);
                if cur_gen.load() == table_gen {
                    let mut g = hash_cache.lock();
                    if cur_gen.load() == table_gen && !g.map.contains_key(&hkey) {
                        let mut ev_lim: usize = DM_HASH_CACHE_MAX + 4;
                        while ev_lim > 0 && g.map.len() >= DM_HASH_CACHE_MAX
                            decreases ev_lim,
                        {
                            ev_lim -= 1;
                            let Some(old_k) = g.order.pop_front() else {
                                g.map.clear();
                                break;
                            };
                            g.map.remove(&old_k);
                        }
                        if g.map.len() >= DM_HASH_CACHE_MAX {
                            g.map.clear();
                            g.order.clear();
                        }
                        g.order.push_back(hkey);
                        g.map.insert(hkey, arc_v.clone());
                    }
                }
                arc_v
            }
        };
        // Extract expected digest for the child at (lvl_from_top)
        if lvl_from_top == 0 {
            *last_leaf = Some((disk_hblk, hbuf_arc.clone()));
        }
        let mut child_idx = data_blk;
        let mut cs: usize = 0;
        while cs < lvl_from_top
            invariant 0 <= cs <= lvl_from_top, hpb >= 2,
            decreases lvl_from_top - cs,
        {
            child_idx /= hpb;
            cs += 1;
        }
        let slot_in_blk = (child_idx % hpb) as usize;
        match extract_digest_at(hbuf_arc.as_slice(), slot_in_blk) {
            Some(nxt) => cur_expected = nxt,
            None => return false,
        }
    }
    dm_verity_verify_block_hw(tbl.version, tbl.salt.as_slice(), data, &cur_expected)
}

fn split_ws_tokens(s: &[u8]) -> Vec<String> {
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = 0;
    while i < s.len()
        invariant 0 <= i <= s@.len(),
        decreases s@.len() - i,
    {
        if s[i] == b' ' || s[i] == b'\t' || s[i] == 0 {
            if s[i] == 0 { break; }
            i += 1;
            continue;
        }
        let start = i;
        while i < s.len() && s[i] != b' ' && s[i] != b'\t' && s[i] != 0
            invariant start <= i <= s@.len(),
            decreases s@.len() - i,
        {
            i += 1;
        }
        if i > start {
            if let Ok(tok) = bytes_slice_to_utf8_string(&s[start..i]) {
                out.push(tok);
            }
        }
    }
    out
}

fn resolve_dm_dev_arg(tok: &str) -> Result<u32, i32> {
    let b = tok.as_bytes();
    let _bmax = b.len();
    let mut colon: Option<usize> = None;
    let mut i: usize = 0;
    while i < b.len()
        invariant 0 <= i <= b@.len() == _bmax, colon.is_some() ==> colon.unwrap() < b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == b':' {
            colon = Some(i);
            break;
        }
        i += 1;
    }
    if let Some(c) = colon {
        let maj_u = vfs::vops::parse_u64_dec(&b[..c]).ok_or(EINVAL)?;
        let min_u = vfs::vops::parse_u64_dec(&b[c + 1..]).ok_or(EINVAL)?;
        #[verifier::truncate]
        let maj32 = maj_u as u32;
        #[verifier::truncate]
        let min32 = min_u as u32;
        return Ok(mkdev(maj32, min32));
    }
    let v = crate::storage::ns();
    let cwd = v.root();
    let loc = v.resolve(cwd, tok, true).map_err(|_| ENODEV)?;
    let st = v.stat(loc)?;
    if (st.mode & vfs::S_IFMT) != S_IFBLK {
        return Err(crate::syscall::ENOTBLK);
    }
    Ok(st.rdev)
}

fn parse_verity_target(
    sector_start: u64,
    sector_count: u64,
    params: &str,
) -> Result<DmVerityTable, i32> {
    let toks = split_ws_tokens(params.as_bytes());
    if toks.len() < 10 {
        return Err(EINVAL);
    }
    let version = vfs::vops::parse_u64_dec(toks[0].as_str().as_bytes()).ok_or(EINVAL)? as u32;
    if version > 1 {
        return Err(EINVAL);
    }
    let data_rdev = resolve_dm_dev_arg(toks[1].as_str())?;
    let hash_rdev = resolve_dm_dev_arg(toks[2].as_str())?;
    let data_block_size = vfs::vops::parse_u64_dec(toks[3].as_str().as_bytes()).ok_or(EINVAL)? as usize;
    let hash_block_size = vfs::vops::parse_u64_dec(toks[4].as_str().as_bytes()).ok_or(EINVAL)? as usize;
    let num_data_blocks = vfs::vops::parse_u64_dec(toks[5].as_str().as_bytes()).ok_or(EINVAL)?;
    let hash_start_block = vfs::vops::parse_u64_dec(toks[6].as_str().as_bytes()).ok_or(EINVAL)?;
    if !vfs::vops::str_eq(toks[7].as_str(), "sha256") {
        return Err(EOPNOTSUPP);
    }
    let root_vec = image_fs::verity::parse_hex_bytes(toks[8].as_str().as_bytes()).ok_or(EINVAL)?;
    if root_vec.len() != 32 {
        return Err(EINVAL);
    }
    let mut root_hash = [0u8; 32];
    let mut k: usize = 0;
    while k < 32
        invariant 0 <= k <= 32, root_vec@.len() == 32,
        decreases 32 - k,
    {
        root_hash[k] = root_vec[k];
        k += 1;
    }
    let salt = image_fs::verity::parse_hex_bytes(toks[9].as_str().as_bytes()).ok_or(EINVAL)?;
    let levels = image_fs::verity::dm_verity_level_offsets(
        num_data_blocks,
        hash_start_block,
        hash_block_size,
    )?;
    let data_part_off = match resolve_rdev_part_off(data_rdev) {
        Ok(v) => v,
        Err(_) => 0u64,
    };
    let hash_part_off = match resolve_rdev_part_off(hash_rdev) {
        Ok(v) => v,
        Err(_) => 0u64,
    };
    Ok(DmVerityTable {
        sector_start,
        sector_count,
        version,
        is_linear: false,
        is_error: false,
        linear_start_sector: 0,
        data_rdev,
        hash_rdev,
        data_part_off,
        hash_part_off,
        data_block_size,
        hash_block_size,
        num_data_blocks,
        root_hash,
        salt,
        levels,
        raw_params: String::from(params),
    })
}

fn dm_block_path(minor: u32) -> String {
    let mut s = String::from("/dev/block/dm-");
    vfs::vops::push_dec_u64(&mut s, minor as u64);
    s
}

fn ensure_dm_dev_nodes(dev: &Arc<DmDevice>, name: &str, uuid: &str) {
    let ns = crate::storage::ns();
    let rdev = mkdev(253, dev.minor);
    ns.register_chrdev(
        rdev | 0x8000_0000,
        vfs::CharDeviceNodeHandle::new(Arc::new(DmNode(dev.clone()))),
    );
    if let Ok(dl) = ns.resolve(ns.root(), "/dev", true) {
        let fs = ns.fs(dl);
        let dm_nm = dm_minor_name(dev.minor);
        if fs.lookup(dl.ino, &dm_nm).is_err() {
            let _ = fs.create(dl.ino, &dm_nm, S_IFBLK | 0o660, rdev);
        }
        let mapper_ino = match fs.lookup(dl.ino, "mapper") {
            Ok(i) => Some(i),
            Err(_) => match fs.mkdir(dl.ino, "mapper", 0o755) {
                Ok(i) => Some(i),
                Err(_) => None,
            },
        };
        if let Some(mi) = mapper_ino {
            if !name.is_empty() {
                if fs.lookup(mi, name).is_err() {
                    let _ = fs.create(mi, name, S_IFBLK | 0o660, rdev);
                }
            }
        }
        // Android libdm / apexd paths: /dev/block/dm-<minor>, /dev/block/mapper/<name>,
        // and /dev/block/mapper/by-uuid/<uuid> (symlinks to /dev/block/dm-<minor>).
        let blk_ino = match fs.lookup(dl.ino, "block") {
            Ok(i) => Some(i),
            Err(_) => match fs.mkdir(dl.ino, "block", 0o755) {
                Ok(i) => Some(i),
                Err(_) => None,
            },
        };
        if let Some(bi) = blk_ino {
            if fs.lookup(bi, &dm_nm).is_err() {
                let _ = fs.create(bi, &dm_nm, S_IFBLK | 0o660, rdev);
            }
            let bmap_ino = match fs.lookup(bi, "mapper") {
                Ok(i) => Some(i),
                Err(_) => match fs.mkdir(bi, "mapper", 0o755) {
                    Ok(i) => Some(i),
                    Err(_) => None,
                },
            };
            if let Some(bmi) = bmap_ino {
                let target = dm_block_path(dev.minor);
                if !name.is_empty() {
                    let _ = fs.unlink(bmi, name);
                    let _ = fs.symlink(bmi, name, target.as_str());
                }
                if !uuid.is_empty() {
                    let uuid_ino = match fs.lookup(bmi, "by-uuid") {
                        Ok(i) => Some(i),
                        Err(_) => match fs.mkdir(bmi, "by-uuid", 0o755) {
                            Ok(i) => Some(i),
                            Err(_) => None,
                        },
                    };
                    if let Some(ui) = uuid_ino {
                        let _ = fs.unlink(ui, uuid);
                        let _ = fs.symlink(ui, uuid, target.as_str());
                    }
                }
            }
        }
    }
}

fn remove_dm_dev_nodes(minor: u32, name: &str, uuid: &str) {
    let ns = crate::storage::ns();
    ns.unregister_chrdev(mkdev(253, minor) | 0x8000_0000);
    if let Ok(dl) = ns.resolve(ns.root(), "/dev", true) {
        let fs = ns.fs(dl);
        let dm_nm = dm_minor_name(minor);
        let _ = fs.unlink(dl.ino, &dm_nm);
        if !name.is_empty() {
            if let Ok(mi) = fs.lookup(dl.ino, "mapper") {
                let _ = fs.unlink(mi, name);
            }
        }
        if let Ok(bi) = fs.lookup(dl.ino, "block") {
            let _ = fs.unlink(bi, &dm_nm);
            if let Ok(bmi) = fs.lookup(bi, "mapper") {
                if !name.is_empty() {
                    let _ = fs.unlink(bmi, name);
                }
                if !uuid.is_empty() {
                    if let Ok(ui) = fs.lookup(bmi, "by-uuid") {
                        let _ = fs.unlink(ui, uuid);
                    }
                }
            }
        }
    }
}

fn release_table_loops(tbl: &DmVerityTable) {
    if dev_major(tbl.data_rdev) == 7 {
        crate::loopdev::on_unmount(dev_minor(tbl.data_rdev));
    }
    if dev_major(tbl.hash_rdev) == 7 {
        crate::loopdev::on_unmount(dev_minor(tbl.hash_rdev));
    }
}

pub fn is_loop_in_use(idx: u32) -> bool {
    let devs: Vec<Arc<DmDevice>> = {
        let tbl = DM_DEVS.lock_irqsave();
        let keys = vfs::vops::btree_keys(&*tbl);
        let mut list: Vec<Arc<DmDevice>> = Vec::with_capacity(keys.len());
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            if let Some(d) = tbl.get(&keys[ki]) {
                list.push(d.clone());
            }
            ki += 1;
        }
        list
    };
    let target = mkdev(7, idx);
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        let st = devs[i].st.lock();
        if let Some(ref t) = st.active {
            if t.data_rdev == target || t.hash_rdev == target {
                return true;
            }
        }
        if let Some(ref t) = st.inactive {
            if t.data_rdev == target || t.hash_rdev == target {
                return true;
            }
        }
        i += 1;
    }
    false
}

fn find_device(name: &str, uuid: &str, dev_u64: u64) -> Option<Arc<DmDevice>> {
    let devs: Vec<Arc<DmDevice>> = {
        let tbl = DM_DEVS.lock_irqsave();
        if dev_u64 != 0 {
            let rdev = huge_decode_dev(dev_u64);
            if dev_major(rdev) == 253 {
                if let Some(d) = tbl.get(&dev_minor(rdev)) {
                    return Some(d.clone());
                }
            }
        }
        let keys = vfs::vops::btree_keys(&*tbl);
        let mut list: Vec<Arc<DmDevice>> = Vec::with_capacity(keys.len());
        let mut ki: usize = 0;
        while ki < keys.len()
            invariant 0 <= ki <= keys@.len(),
            decreases keys@.len() - ki,
        {
            if let Some(d) = tbl.get(&keys[ki]) {
                list.push(d.clone());
            }
            ki += 1;
        }
        list
    };
    let mut i: usize = 0;
    while i < devs.len()
        invariant 0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        let st = devs[i].st.lock();
        if (!name.is_empty() && vfs::vops::str_eq(st.name.as_str(), name))
            || (!uuid.is_empty() && vfs::vops::str_eq(st.uuid.as_str(), uuid))
        {
            return Some(devs[i].clone());
        }
        i += 1;
    }
    None
}

fn fill_header_from_device(buf: &mut Vec<u8>, d: &DmDevice) {
    let st = d.st.lock();
    let prev_flags = le32(buf.as_slice(), 28);
    let clear_mask = DM_READONLY_FLAG
        | DM_SUSPEND_FLAG
        | DM_ACTIVE_PRESENT_FLAG
        | DM_INACTIVE_PRESENT_FLAG
        | DM_BUFFER_FULL_FLAG
        | (1u32 << 13);
    let mut flags = prev_flags & !clear_mask;
    if st.active.is_some() || (prev_flags & DM_READONLY_FLAG) != 0 {
        flags |= DM_READONLY_FLAG;
    }
    if st.suspended { flags |= DM_SUSPEND_FLAG; }
    if st.active.is_some() { flags |= DM_ACTIVE_PRESENT_FLAG; }
    if st.inactive.is_some() { flags |= DM_INACTIVE_PRESENT_FLAG; }
    let tcnt = if st.active.is_some() { 1u32 } else { 0u32 };
    put_le32_vec(buf, 20, tcnt);
    put_le32_vec(buf, 24, 0); // open_count
    put_le32_vec(buf, 28, flags);
    put_le32_vec(buf, 32, st.event_nr);
    put_le64_vec(buf, 40, huge_encode_dev(253, st.minor));
    put_cstr_vec(buf, 48, 128, st.name.as_str());
    put_cstr_vec(buf, 176, 129, st.uuid.as_str());
}

struct DmControl;

impl CharDeviceNode for DmControl {}

impl CharDevice for DmControl {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let ioc_type = (cmd >> 8) & 0xff;
        if ioc_type != 0xfd {
            return Err(ENOTTY);
        }
        let nr = cmd & 0xff;
        let mut hdr = [0u8; DM_IOCTL_SIZE];
        if crate::uaccess::copy_from_user(&mut hdr, arg).is_err() {
            return Err(EFAULT);
        }
        let ver_maj = le32(&hdr, 0);
        if ver_maj != 4 {
            return Err(EINVAL);
        }
        let data_size = le32(&hdr, 12) as usize;
        if data_size < DM_IOCTL_SIZE || data_size > 1_048_576 {
            return Err(EINVAL);
        }
        let mut in_buf = vec_zeroed(data_size);
        if crate::uaccess::copy_from_user(in_buf.as_mut_slice(), arg).is_err() {
            return Err(EFAULT);
        }
        if in_buf.len() < DM_IOCTL_SIZE {
            return Err(EINVAL);
        }
        let mut out_buf = vec_zeroed(data_size);
        copy_vec_bytes(&mut out_buf, 0, &in_buf.as_slice()[..DM_IOCTL_SIZE]);
        put_le32_vec(&mut out_buf, 0, 4);
        put_le32_vec(&mut out_buf, 4, 48);
        put_le32_vec(&mut out_buf, 8, 0);

        let in_flags = le32(&hdr, 28);
        let in_dev = le64(&hdr, 40);
        let in_name = cstr_from_slice(&hdr[48..176]);
        let in_uuid = cstr_from_slice(&hdr[176..305]);

        match nr {
            DM_VERSION_CMD | DM_TARGET_MSG_CMD => {}
            DM_LIST_VERSIONS_CMD => {
                // struct dm_target_versions { next: u32, version: [u32; 3], name: ... }
                if data_size < DM_IOCTL_SIZE + 72 {
                    put_le32_vec(&mut out_buf, 28, in_flags | DM_BUFFER_FULL_FLAG);
                } else {
                    put_le32_vec(&mut out_buf, 16, DM_IOCTL_SIZE as u32);
                    put_le32_vec(&mut out_buf, DM_IOCTL_SIZE, 24);
                    put_le32_vec(&mut out_buf, DM_IOCTL_SIZE + 4, 1);
                    put_le32_vec(&mut out_buf, DM_IOCTL_SIZE + 8, 9);
                    put_le32_vec(&mut out_buf, DM_IOCTL_SIZE + 12, 0);
                    copy_vec_bytes(&mut out_buf, DM_IOCTL_SIZE + 16, b"verity\0");
                    let p2 = DM_IOCTL_SIZE + 24;
                    put_le32_vec(&mut out_buf, p2, 24);
                    put_le32_vec(&mut out_buf, p2 + 4, 1);
                    put_le32_vec(&mut out_buf, p2 + 8, 2);
                    put_le32_vec(&mut out_buf, p2 + 12, 1);
                    copy_vec_bytes(&mut out_buf, p2 + 16, b"linear\0");
                    let p3 = DM_IOCTL_SIZE + 48;
                    put_le32_vec(&mut out_buf, p3, 0);
                    put_le32_vec(&mut out_buf, p3 + 4, 1);
                    put_le32_vec(&mut out_buf, p3 + 8, 5);
                    put_le32_vec(&mut out_buf, p3 + 12, 0);
                    copy_vec_bytes(&mut out_buf, p3 + 16, b"error\0");
                    put_le32_vec(&mut out_buf, 12, (DM_IOCTL_SIZE + 72) as u32);
                }
            }
            DM_LIST_DEVICES_CMD => {
                let devs: Vec<Arc<DmDevice>> = {
                    let tbl = DM_DEVS.lock_irqsave();
                    let keys = vfs::vops::btree_keys(&*tbl);
                    let mut list: Vec<Arc<DmDevice>> = Vec::with_capacity(keys.len());
                    let mut ki: usize = 0;
                    while ki < keys.len()
                        invariant 0 <= ki <= keys@.len(),
                        decreases keys@.len() - ki,
                    {
                        if let Some(d) = tbl.get(&keys[ki]) {
                            list.push(d.clone());
                        }
                        ki += 1;
                    }
                    list
                };
                put_le32_vec(&mut out_buf, 16, DM_IOCTL_SIZE as u32);
                let mut pos = DM_IOCTL_SIZE;
                let mut prev_pos: Option<usize> = None;
                let mut di: usize = 0;
                while di < devs.len()
                    invariant 0 <= di <= devs@.len(), pos <= data_size,
                    decreases devs@.len() - di,
                {
                    let st = devs[di].st.lock();
                    let ent_sz = round_up_8(12usize.saturating_add(st.name.as_str().len()).saturating_add(1));
                    if ent_sz > data_size || pos > data_size - ent_sz {
                        put_le32_vec(&mut out_buf, 28, in_flags | DM_BUFFER_FULL_FLAG);
                        break;
                    }
                    if let Some(pp) = prev_pos {
                        if pos >= pp {
                            #[verifier::truncate]
                            let delta32 = (pos - pp) as u32;
                            put_le32_vec(&mut out_buf, pp.saturating_add(8), delta32);
                        }
                    }
                    put_le64_vec(&mut out_buf, pos, huge_encode_dev(253, st.minor));
                    put_le32_vec(&mut out_buf, pos.saturating_add(8), 0);
                    copy_vec_bytes(&mut out_buf, pos.saturating_add(12), st.name.as_str().as_bytes());
                    prev_pos = Some(pos);
                    pos += ent_sz;
                    di += 1;
                }
                #[verifier::truncate]
                let pos32 = pos as u32;
                put_le32_vec(&mut out_buf, 12, pos32);
            }
            DM_DEV_CREATE_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                if in_name.is_empty() {
                    return Err(EINVAL);
                }
                if find_device(in_name.as_str(), in_uuid.as_str(), 0).is_some() {
                    return Err(EBUSY);
                }
                let dev = {
                    let mut tbl = DM_DEVS.lock_irqsave();
                    let mut free_minor: Option<u32> = None;
                    let mut m: u32 = 0;
                    while m < DM_MAX_MINORS
                        invariant 0 <= m <= DM_MAX_MINORS,
                        decreases DM_MAX_MINORS - m,
                    {
                        if !tbl.contains_key(&m) {
                            free_minor = Some(m);
                            break;
                        }
                        m += 1;
                    }
                    let minor = match free_minor {
                        Some(m) => m,
                        None => return Err(ENOMEM),
                    };
                    let d = DmDevice::new(minor, in_name.clone(), in_uuid.clone());
                    tbl.insert(minor, d.clone());
                    d
                };
                ensure_dm_dev_nodes(&dev, in_name.as_str(), in_uuid.as_str());
                fill_header_from_device(&mut out_buf, &dev);
            }
            DM_DEV_REMOVE_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                let (minor, name, uuid) = {
                    let st = dev.st.lock();
                    (st.minor, st.name.clone(), st.uuid.clone())
                };
                fill_header_from_device(&mut out_buf, &dev);
                let removed = DM_DEVS.lock_irqsave().remove(&minor);
                vfs::vops::drop_val(removed);
                let (old_act, old_inact) = {
                    let mut st = dev.st.lock();
                    st.table_gen = DM_TABLE_GEN_SEQ.fetch_add(1);
                    dev.cur_gen.store(st.table_gen);
                    st.corrupted = false;
                    (st.active.take(), st.inactive.take())
                };
                dev.clear_hash_cache();
                remove_dm_dev_nodes(minor, name.as_str(), uuid.as_str());
                if let Some(t) = old_act {
                    release_table_loops(&t);
                }
                if let Some(t) = old_inact {
                    release_table_loops(&t);
                }
            }
            DM_REMOVE_ALL_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let removed: Vec<Arc<DmDevice>> = {
                    let mut tbl = DM_DEVS.lock_irqsave();
                    let keys = vfs::vops::btree_keys(&*tbl);
                    let mut list: Vec<Arc<DmDevice>> = Vec::with_capacity(keys.len());
                    let mut ki: usize = 0;
                    while ki < keys.len()
                        invariant 0 <= ki <= keys@.len(),
                        decreases keys@.len() - ki,
                    {
                        if let Some(d) = tbl.remove(&keys[ki]) {
                            list.push(d);
                        }
                        ki += 1;
                    }
                    list
                };
                let mut all: Vec<(u32, String, String)> = Vec::with_capacity(removed.len());
                let mut released: Vec<Arc<DmVerityTable>> = Vec::new();
                let mut ri: usize = 0;
                while ri < removed.len()
                    invariant
                        0 <= ri <= removed@.len(),
                        all@.len() == ri,
                    decreases removed@.len() - ri,
                {
                    let mut st = removed[ri].st.lock();
                    st.table_gen = DM_TABLE_GEN_SEQ.fetch_add(1);
                    removed[ri].cur_gen.store(st.table_gen);
                    st.corrupted = false;
                    all.push((st.minor, st.name.clone(), st.uuid.clone()));
                    if let Some(t) = st.active.take() {
                        released.push(t);
                    }
                    if let Some(t) = st.inactive.take() {
                        released.push(t);
                    }
                    ri += 1;
                }
                let mut ai: usize = 0;
                while ai < all.len()
                    invariant
                        0 <= ai <= all@.len(),
                        all@.len() == removed@.len(),
                    decreases all@.len() - ai,
                {
                    removed[ai].clear_hash_cache();
                    remove_dm_dev_nodes(all[ai].0, all[ai].1.as_str(), all[ai].2.as_str());
                    ai += 1;
                }
                let mut rti: usize = 0;
                while rti < released.len()
                    invariant 0 <= rti <= released@.len(),
                    decreases released@.len() - rti,
                {
                    release_table_loops(&released[rti]);
                    rti += 1;
                }
            }
            DM_DEV_RENAME_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                let dstart = le32(&hdr, 16) as usize;
                if dstart < DM_IOCTL_SIZE || dstart >= in_buf.len() {
                    return Err(EINVAL);
                }
                let new_name = cstr_from_slice(&in_buf.as_slice()[dstart..]);
                if new_name.is_empty() {
                    return Err(EINVAL);
                }
                let (minor, old_name) = {
                    let mut st = dev.st.lock();
                    let old_n = st.name.clone();
                    st.name = new_name.clone();
                    (st.minor, old_n)
                };
                let ns = crate::storage::ns();
                if let Ok(mi) = ns.resolve(ns.root(), "/dev/mapper", true) {
                    let fs = ns.fs(mi);
                    let _ = fs.unlink(mi.ino, old_name.as_str());
                    let _ = fs.create(mi.ino, new_name.as_str(), S_IFBLK | 0o660, mkdev(253, minor));
                }
                if let Ok(bmi) = ns.resolve(ns.root(), "/dev/block/mapper", true) {
                    let fs = ns.fs(bmi);
                    let target = dm_block_path(minor);
                    let _ = fs.unlink(bmi.ino, old_name.as_str());
                    let _ = fs.unlink(bmi.ino, new_name.as_str());
                    let _ = fs.symlink(bmi.ino, new_name.as_str(), target.as_str());
                }
                fill_header_from_device(&mut out_buf, &dev);
            }
            DM_DEV_SUSPEND_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                let want_susp = (in_flags & DM_SUSPEND_FLAG) != 0;
                let old_act = {
                    let mut st = dev.st.lock();
                    let mut prev: Option<Arc<DmVerityTable>> = None;
                    if !want_susp {
                        if let Some(inact) = st.inactive.take() {
                            prev = st.active.take();
                            st.active = Some(inact);
                            st.table_gen = DM_TABLE_GEN_SEQ.fetch_add(1);
                            dev.cur_gen.store(st.table_gen);
                            st.corrupted = false;
                        }
                        st.suspended = false;
                        st.event_nr = DM_EVENT_SEQ.fetch_add(1);
                    } else {
                        st.suspended = true;
                    }
                    prev
                };
                dev.clear_hash_cache();
                if let Some(t) = old_act {
                    release_table_loops(&t);
                }
                fill_header_from_device(&mut out_buf, &dev);
            }
            DM_DEV_STATUS_CMD | DM_DEV_WAIT_CMD => {
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                fill_header_from_device(&mut out_buf, &dev);
            }
            DM_TABLE_LOAD_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                let tcnt = le32(&hdr, 20);
                let dstart = le32(&hdr, 16) as usize;
                if tcnt != 1 || dstart < DM_IOCTL_SIZE || dstart + 40 > in_buf.len() {
                    return Err(EINVAL);
                }
                let spec_s = dstart;
                let s_start = le64(&in_buf, spec_s);
                let s_len = le64(&in_buf, spec_s + 8);
                let ttype = cstr_from_slice(&in_buf.as_slice()[spec_s + 24..spec_s + 40]);
                let params = cstr_from_slice(&in_buf.as_slice()[spec_s + 40..]);
                let parsed = Arc::new(if vfs::vops::str_eq(ttype.as_str(), "verity") {
                    parse_verity_target(s_start, s_len, params.as_str())?
                } else if vfs::vops::str_eq(ttype.as_str(), "linear") {
                    let toks = split_ws_tokens(params.as_str().as_bytes());
                    if toks.len() < 2 {
                        return Err(EINVAL);
                    }
                    let data_rdev = resolve_dm_dev_arg(toks[0].as_str())?;
                    let data_part_off = match resolve_rdev_part_off(data_rdev) {
                        Ok(v) => v,
                        Err(_) => 0u64,
                    };
                    let linear_start_sector = vfs::vops::parse_u64_dec(toks[1].as_str().as_bytes()).ok_or(EINVAL)?;
                    DmVerityTable {
                        sector_start: s_start,
                        sector_count: s_len,
                        version: 1,
                        is_linear: true,
                        is_error: false,
                        linear_start_sector,
                        data_rdev,
                        hash_rdev: 0,
                        data_part_off,
                        hash_part_off: 0,
                        data_block_size: 4096,
                        hash_block_size: 4096,
                        num_data_blocks: 0,
                        root_hash: [0u8; 32],
                        salt: Vec::new(),
                        levels: Vec::new(),
                        raw_params: params,
                    }
                } else if vfs::vops::str_eq(ttype.as_str(), "error") {
                    DmVerityTable {
                        sector_start: s_start,
                        sector_count: s_len,
                        version: 1,
                        is_linear: false,
                        is_error: true,
                        linear_start_sector: 0,
                        data_rdev: 0,
                        hash_rdev: 0,
                        data_part_off: 0,
                        hash_part_off: 0,
                        data_block_size: 4096,
                        hash_block_size: 4096,
                        num_data_blocks: 0,
                        root_hash: [0u8; 32],
                        salt: Vec::new(),
                        levels: Vec::new(),
                        raw_params: params,
                    }
                } else {
                    return Err(EOPNOTSUPP);
                });
                let old_inact = {
                    let mut st = dev.st.lock();
                    let prev = st.inactive.take();
                    st.inactive = Some(parsed);
                    prev
                };
                if let Some(t) = old_inact {
                    release_table_loops(&t);
                }
                fill_header_from_device(&mut out_buf, &dev);
            }
            DM_TABLE_CLEAR_CMD => {
                if !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EPERM);
                }
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                let old_inact = dev.st.lock().inactive.take();
                if let Some(t) = old_inact {
                    release_table_loops(&t);
                }
                fill_header_from_device(&mut out_buf, &dev);
            }
            DM_TABLE_DEPS_CMD => {
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                fill_header_from_device(&mut out_buf, &dev);
                let tbl = {
                    let st = dev.st.lock();
                    if (in_flags & (1 << 7)) != 0 {
                        st.inactive.clone()
                    } else {
                        st.active.clone()
                    }
                };
                if let Some(t) = tbl {
                    let dep_need = if t.is_error {
                        DM_IOCTL_SIZE + 8
                    } else if t.is_linear {
                        DM_IOCTL_SIZE + 16
                    } else {
                        DM_IOCTL_SIZE + 24
                    };
                    if data_size < dep_need {
                        let cur_f = le32(out_buf.as_slice(), 28);
                        put_le32_vec(&mut out_buf, 28, cur_f | DM_BUFFER_FULL_FLAG);
                    } else {
                        put_le32_vec(&mut out_buf, 16, DM_IOCTL_SIZE as u32);
                        let dcnt: u32 = if t.is_error { 0 } else if t.is_linear { 1 } else { 2 };
                        put_le32_vec(&mut out_buf, DM_IOCTL_SIZE, dcnt);
                        put_le32_vec(&mut out_buf, DM_IOCTL_SIZE + 4, 0);
                        if !t.is_error {
                            put_le64_vec(
                                &mut out_buf,
                                DM_IOCTL_SIZE + 8,
                                huge_encode_dev(dev_major(t.data_rdev), dev_minor(t.data_rdev)),
                            );
                            if !t.is_linear {
                                put_le64_vec(
                                    &mut out_buf,
                                    DM_IOCTL_SIZE + 16,
                                    huge_encode_dev(dev_major(t.hash_rdev), dev_minor(t.hash_rdev)),
                                );
                            }
                        }
                        put_le32_vec(&mut out_buf, 12, dep_need as u32);
                    }
                }
            }
            DM_TABLE_STATUS_CMD => {
                let dev = find_device(in_name.as_str(), in_uuid.as_str(), in_dev).ok_or(ENXIO)?;
                fill_header_from_device(&mut out_buf, &dev);
                let (tbl, corrupted) = {
                    let st = dev.st.lock();
                    let t = if (in_flags & (1 << 7)) != 0 {
                        st.inactive.clone()
                    } else {
                        st.active.clone()
                    };
                    (t, st.corrupted)
                };
                if let Some(t) = tbl {
                    let line = if (in_flags & DM_STATUS_TABLE_FLAG) != 0 {
                        t.raw_params.clone()
                    } else if t.is_linear || t.is_error {
                        String::new()
                    } else if corrupted {
                        String::from("C")
                    } else {
                        String::from("V")
                    };
                    let need = DM_IOCTL_SIZE
                        .saturating_add(40)
                        .saturating_add(round_up_8(line.as_str().len().saturating_add(1)));
                    if data_size < need {
                        let cur_f = le32(out_buf.as_slice(), 28);
                        put_le32_vec(&mut out_buf, 28, cur_f | DM_BUFFER_FULL_FLAG);
                    } else {
                        put_le32_vec(&mut out_buf, 16, DM_IOCTL_SIZE as u32);
                        put_le32_vec(&mut out_buf, 20, 1);
                        put_le64_vec(&mut out_buf, DM_IOCTL_SIZE, t.sector_start);
                        put_le64_vec(&mut out_buf, DM_IOCTL_SIZE + 8, t.sector_count);
                        put_le32_vec(&mut out_buf, DM_IOCTL_SIZE + 16, 0);
                        put_le32_vec(&mut out_buf, DM_IOCTL_SIZE + 20, 0);
                        let tname = if t.is_error {
                            "error"
                        } else if t.is_linear {
                            "linear"
                        } else {
                            "verity"
                        };
                        put_cstr_vec(&mut out_buf, DM_IOCTL_SIZE + 24, 16, tname);
                        copy_vec_bytes(&mut out_buf, DM_IOCTL_SIZE + 40, line.as_str().as_bytes());
                        put_le32_vec(&mut out_buf, 12, need as u32);
                    }
                }
            }
            _ => return Err(ENOTTY),
        }

        let _ = crate::uaccess::copy_to_user(arg, out_buf.as_slice()).map_err(|_| EFAULT)?;
        Ok(0)
    }
}

struct DmNode(pub Arc<DmDevice>);

impl CharDeviceNode for DmNode {}

impl CharDevice for DmNode {
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(self.0.size_bytes()) }

    fn read(&self, off: u64, buf: &mut [u8], _nb: bool) -> vfs::Result<usize> {
        self.0.read_verified(off, buf)
    }

    fn write(&self, _off: u64, _buf: &[u8]) -> vfs::Result<usize> {
        Err(EROFS)
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        match cmd {
            BLKGETSIZE64 => {
                let sz = self.0.size_bytes();
                crate::uaccess::write_val(arg, &sz).map_err(|_| EFAULT)?;
                Ok(0)
            }
            BLKGETSIZE => {
                let sects = self.0.size_bytes() / 512;
                crate::uaccess::write_val(arg, &sects).map_err(|_| EFAULT)?;
                Ok(0)
            }
            BLKSSZGET | BLKPBSZGET => {
                let bsz = self.0.block_size() as u32;
                crate::uaccess::write_val(arg, &bsz).map_err(|_| EFAULT)?;
                Ok(0)
            }
            BLKBSZGET => {
                let bsz = 4096usize;
                crate::uaccess::write_val(arg, &bsz).map_err(|_| EFAULT)?;
                Ok(0)
            }
            BLKROGET => {
                let ro = 1i32;
                crate::uaccess::write_val(arg, &ro).map_err(|_| EFAULT)?;
                Ok(0)
            }
            BLKRASET => Ok(0),
            BLKRAGET => {
                crate::uaccess::write_val(arg, &256u64).map_err(|_| EFAULT)?;
                Ok(0)
            }
            BLKFLSBUF => Ok(0),
            _ => Err(ENOTTY),
        }
    }
}

pub struct DmDisk(pub Arc<DmDevice>);

impl ext4::Disk for DmDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> ext4::Result<()> {
        if crate::cgroup::throttle_io(253, self.0.minor, false, buf.len() as u64).is_err() {
            return Err(ext4::Error::Io);
        }
        let mut done: usize = 0;
        let blen = buf.len();
        while done < blen
            invariant 0 <= done <= blen == buf@.len() == old(buf)@.len(),
            decreases blen - done,
        {
            let n = match self.0.read_verified(off.saturating_add(done as u64), &mut buf[done..blen]) {
                Ok(0) => return Err(ext4::Error::Io),
                Ok(v) => v,
                Err(_) => return Err(ext4::Error::Io),
            };
            if n > blen - done {
                done = blen;
            } else {
                done += n;
            }
        }
        Ok(())
    }

    fn write_at(&self, _off: u64, _buf: &[u8]) -> ext4::Result<()> {
        Err(ext4::Error::Io)
    }

    fn flush(&self) -> ext4::Result<()> {
        Ok(())
    }

    fn size_bytes(&self) -> u64 {
        self.0.size_bytes()
    }
}

pub fn register(ns: &Vfs) {
    ns.register_chrdev(mkdev(10, 236), vfs::CharDeviceNodeHandle::new(Arc::new(DmControl)));
}

pub fn get(minor: u32) -> Option<Arc<DmDevice>> {
    DM_DEVS.lock_irqsave().get(&minor).cloned()
}

pub fn minors() -> Vec<u32> {
    vfs::vops::btree_keys(&*DM_DEVS.lock_irqsave())
}

pub fn sysfs_info(minor: u32) -> Option<(String, String, u64, Vec<String>)> {
    let dev = get(minor)?;
    let st = dev.st.lock();
    let sectors = match &st.active {
        Some(t) => t.sector_count,
        None => 0,
    };
    let mut slaves: Vec<String> = Vec::new();
    if let Some(ref t) = st.active {
        if !t.is_error {
            push_dm_slave_name(&mut slaves, t.data_rdev);
            if !t.is_linear {
                push_dm_slave_name(&mut slaves, t.hash_rdev);
            }
        }
    }
    Some((st.name.clone(), st.uuid.clone(), sectors, slaves))
}

/// Non-blocking shrink of dm-verity verified-block and Merkle hash block caches under memory pressure.
pub fn shrink_caches(target_pages: usize) -> usize {
    if target_pages == 0 {
        return 0;
    }
    let mut freed: usize = shrink_dm_caches(target_pages);
    let mut minor: u32 = 0;
    while minor < DM_MAX_MINORS && freed < target_pages
        invariant 0 <= minor <= DM_MAX_MINORS,
        decreases DM_MAX_MINORS - minor,
    {
        let dev_opt = if let Some(tbl) = DM_DEVS.try_lock_irqsave() {
            match tbl.get(&minor) {
                Some(d) => Some(d.clone()),
                None => None,
            }
        } else {
            break;
        };
        if let Some(dev) = dev_opt {
            if let Some(mut g) = dev.hash_cache.try_lock() {
                let n = g.map.len();
                if n > 0 {
                    g.map.clear();
                    g.order.clear();
                    freed = freed.saturating_add(n);
                }
            }
        }
        minor += 1;
    }
    freed
}

} // verus!
