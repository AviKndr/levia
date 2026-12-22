// SPDX-License-Identifier: Apache-2.0
//! DRM core, KMS, GEM, dma-buf, syncobj, and virtio-gpu (`+virgl`) UAPI.
//! Compare drivers/gpu/drm/drm_ioctl.c, drm_mode_object.c, and virtio/virtgpu_ioctl.c.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::anon::{global_poll_hub, install_anon, AnonFile, AnonHandle, POLLIN, POLLOUT};
use crate::sched::WaitQueue;
use crate::uaccess::{copy_from_user, copy_to_user, read_val, write_val};
use crate::usermm::{Frame, PAGE};
use crate::virtio_gpu::{Box3d, Create3dParams, ScanoutInfo, VirtioGpu};
use alloc::collections::{BTreeMap, VecDeque};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_tty::drm::{
    self as tdrm, atomic_check, classify_kms_obj, conn_id_for, crtc_id_for, cursor_plane_id_for,
    enc_id_for, plan_crtc_queue_seq, plan_wait_vblank, primary_plane_id_for, syncobj_find_satisfied,
    syncobj_validate_wait_flags, validate_blob_create, validate_lease_request, vblank_seq_at,
    vblank_ts_for_seq, AtomicConnState, AtomicCrtcState, AtomicFbSpec, AtomicModeSpec,
    AtomicPlaneState, KmsObjClass, MAX_SCANOUTS, SYNCOBJ_WAIT_ALL, SYNCOBJ_WAIT_AVAILABLE,
    SYNCOBJ_WAIT_DEADLINE, SYNCOBJ_WAIT_FOR_SUBMIT,
};
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::mutex::{LockInv, Mutex};
use sync::shared::{Shared, WeakShared};
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{CharDevice, CharDeviceNode};


pub use image_io::drm::*;

verus! {

pub fn validate_virtgpu_transfer(
    bx: Box3d,
    obj_width: u32,
    obj_height: u32,
    off: u64,
    obj_size: u64,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() ==> (
            (bx.x as u64) + (bx.w as u64) <= (obj_width as u64)
            && (bx.y as u64) + (bx.h as u64) <= (obj_height as u64)
            && (bx.z as u64) + (bx.d as u64) <= (u32::MAX as u64)
            && off <= obj_size
        ),
{
    validate_rect_in_bounds(bx.x, bx.y, bx.w, bx.h, obj_width, obj_height)?;
    if bx.z.checked_add(bx.d).is_none() {
        return Err(EINVAL);
    }
    validate_span_in_obj(off, 0, obj_size)?;
    Ok(())
}

pub fn validate_cursor_rect(cw: u32, ch: u32, gem_w: u32, gem_h: u32) -> (res: Result<(u32, u32), i32>)
    ensures
        res.is_ok() ==> ({
            let (w, h) = res.unwrap();
            w >= 1u32
                && h >= 1u32
                && (gem_w > 0u32 ==> w <= gem_w)
                && (gem_h > 0u32 ==> h <= gem_h)
        }),
{
    let w = if cw == 0 { 1 } else { cw };
    let h = if ch == 0 { 1 } else { ch };
    if (gem_w > 0 && w > gem_w) || (gem_h > 0 && h > gem_h) {
        return Err(EINVAL);
    }
    Ok((w, h))
}

pub fn validate_execbuffer_args(
    num_handles: usize,
    cmd_size: usize,
    raw_stride: u32,
    num_out_syncobjs: usize,
) -> (res: Result<(usize, usize), i32>)
    ensures
        res.is_ok() ==> ({
            let (stride, out_cnt) = res.unwrap();
            num_handles <= 4096usize
                && cmd_size <= 2 * 1024 * 1024usize
                && 16usize <= stride
                && stride <= u32::MAX as usize
                && out_cnt <= 256usize
        }),
{
    if num_handles > 4096 || cmd_size > 2 * 1024 * 1024 {
        return Err(EINVAL);
    }
    let stride = if (raw_stride as usize) < 16 { 16usize } else { raw_stride as usize };
    let out_cnt = if num_out_syncobjs < 256 { num_out_syncobjs } else { 256usize };
    Ok((stride, out_cnt))
}

pub fn compute_flush_rect(fb_w: u32, fb_h: u32, mode_w: u32, mode_h: u32) -> (res: (u32, u32))
    ensures
        res.0 >= 1u32,
        res.1 >= 1u32,
        fb_w > 0u32 ==> res.0 <= fb_w,
        fb_h > 0u32 ==> res.1 <= fb_h,
        mode_w > 0u32 ==> res.0 <= mode_w,
        mode_h > 0u32 ==> res.1 <= mode_h,
{
    let w0 = if fb_w < mode_w { fb_w } else { mode_w };
    let h0 = if fb_h < mode_h { fb_h } else { mode_h };
    (if w0 == 0 { 1 } else { w0 }, if h0 == 0 { 1 } else { h0 })
}

#[derive(Clone, Copy)]
pub struct ModeInfo {
    pub clock: u32,
    pub hdisplay: u16,
    pub hsync_start: u16,
    pub hsync_end: u16,
    pub htotal: u16,
    pub hskew: u16,
    pub vdisplay: u16,
    pub vsync_start: u16,
    pub vsync_end: u16,
    pub vtotal: u16,
    pub vscan: u16,
    pub vrefresh: u32,
    pub flags: u32,
    pub ty: u32,
    pub name: [u8; 32],
}

impl ModeInfo {
    pub fn standard_with_name(w_raw: u16, h_raw: u16, preferred: bool, name: [u8; 32]) -> (m: Self) {
        let w = if w_raw > 16384 { 16384 } else { w_raw };
        let h = if h_raw > 16384 { 16384 } else { h_raw };
        let htotal = w + 160;
        let vtotal = h + 35;
        let h64 = htotal as u64;
        let v64 = vtotal as u64;
        proof {
            assert(h64 * v64 <= 271_635_936u64) by (nonlinear_arith)
                requires
                    h64 <= 16544u64,
                    v64 <= 16419u64;
        }
        let hv = h64 * v64;
        let hv60 = hv * 60u64;
        let clock64 = hv60 / 1000u64;
        proof {
            assert(clock64 <= 16_298_156u64) by (nonlinear_arith)
                requires
                    hv60 <= 16_298_156_160u64,
                    clock64 == hv60 / 1000u64;
        }
        let clock = clock64 as u32;
        Self {
            clock,
            hdisplay: w,
            hsync_start: w + 16,
            hsync_end: w + 80,
            htotal,
            hskew: 0,
            vdisplay: h,
            vsync_start: h + 3,
            vsync_end: h + 8,
            vtotal,
            vscan: 0,
            vrefresh: 60,
            flags: 0x05,
            ty: (1 << 6) | if preferred { 1 << 3 } else { 0 },
            name,
        }
    }

    pub fn standard(w: u16, h: u16, preferred: bool) -> (m: Self) {
        let mut v: Vec<u8> = Vec::with_capacity(32);
        let mut part: usize = 0;
        while part < 2
            invariant
                0 <= part <= 2,
                v@.len() <= (part * 7) as usize,
            decreases 2 - part,
        {
            if part == 1 {
                v.push(b'x');
            }
            let mut n = if part == 0 { w } else { h };
            if n == 0 {
                v.push(b'0');
            } else {
                let mut rev: Vec<u8> = Vec::with_capacity(5);
                while n > 0 && rev.len() < 5
                    invariant
                        rev@.len() <= 5usize,
                    decreases 5usize - rev@.len(),
                {
                    rev.push(b'0' + (n % 10) as u8);
                    n = n / 10;
                }
                while rev.len() > 0
                    invariant
                        v@.len() + rev@.len() <= ((part + 1) * 7) as usize,
                    decreases rev@.len(),
                {
                    if let Some(d) = rev.pop() {
                        v.push(d);
                    }
                }
            }
            part += 1;
        }
        while v.len() < 32
            invariant
                v@.len() <= 32usize,
            decreases 32usize - v@.len(),
        {
            v.push(0u8);
        }
        let name: [u8; 32] = [
            v[0], v[1], v[2], v[3], v[4], v[5], v[6], v[7],
            v[8], v[9], v[10], v[11], v[12], v[13], v[14], v[15],
            v[16], v[17], v[18], v[19], v[20], v[21], v[22], v[23],
            v[24], v[25], v[26], v[27], v[28], v[29], v[30], v[31],
        ];
        Self::standard_with_name(w, h, preferred, name)
    }

    pub fn to_bytes(&self) -> (b: [u8; 68])
        ensures
            b@.len() == 68,
    {
        let mut b = [0u8; 68];
        w32(&mut b, 0, self.clock);
        let hs = [
            self.hdisplay,
            self.hsync_start,
            self.hsync_end,
            self.htotal,
            self.hskew,
            self.vdisplay,
            self.vsync_start,
            self.vsync_end,
            self.vtotal,
            self.vscan,
        ];
        let mut i: usize = 0;
        while i < 10
            invariant
                0usize <= i <= 10usize,
                b@.len() == 68,
            decreases 10usize - i,
        {
            let v = hs[i];
            b[4 + i * 2] = (v & 0xff) as u8;
            b[5 + i * 2] = ((v >> 8) & 0xff) as u8;
            i += 1;
        }
        w32(&mut b, 24, self.vrefresh);
        w32(&mut b, 28, self.flags);
        w32(&mut b, 32, self.ty);
        let mut k: usize = 0;
        while k < 32
            invariant
                0usize <= k <= 32usize,
                b@.len() == 68,
            decreases 32usize - k,
        {
            b[36 + k] = self.name[k];
            k += 1;
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> (m: Self)
        requires
            b@.len() >= 68,
    {
        let mut name = [0u8; 32];
        let mut k: usize = 0;
        while k < 32
            invariant
                0usize <= k <= 32usize,
                b@.len() >= 68,
            decreases 32usize - k,
        {
            name[k] = b[36 + k];
            k += 1;
        }
        Self {
            clock: r32(b, 0),
            hdisplay: r16(b, 4),
            hsync_start: r16(b, 6),
            hsync_end: r16(b, 8),
            htotal: r16(b, 10),
            hskew: r16(b, 12),
            vdisplay: r16(b, 14),
            vsync_start: r16(b, 16),
            vsync_end: r16(b, 18),
            vtotal: r16(b, 20),
            vscan: r16(b, 22),
            vrefresh: r32(b, 24),
            flags: r32(b, 28),
            ty: r32(b, 32),
            name,
        }
    }
}

pub fn build_in_formats_blob(formats: &[u32]) -> (b: Vec<u8>)
    requires
        formats@.len() <= 64usize,
{
    let f_bytes = formats.len() * 4;
    let mod_off = (24 + f_bytes + 7) & !7;
    proof {
        assert(mod_off >= 24 + f_bytes && mod_off <= 24 + f_bytes + 7) by (bit_vector)
            requires
                f_bytes <= 256usize,
                mod_off == (((24usize + f_bytes + 7usize) as usize) & !7usize);
    }
    let total = mod_off + 24;
    let mut b: Vec<u8> = Vec::with_capacity(total);
    let mut zi: usize = 0;
    while zi < total
        invariant
            0usize <= zi <= total,
            b@.len() == zi as int,
        decreases total - zi,
    {
        b.push(0);
        zi += 1;
    }
    w32(&mut b, 0, 1); // version
    w32(&mut b, 4, 0); // flags
    w32(&mut b, 8, formats.len() as u32);
    w32(&mut b, 12, 24); // formats_offset
    w32(&mut b, 16, 1); // count_modifiers
    w32(&mut b, 20, mod_off as u32);
    let mut i: usize = 0;
    while i < formats.len()
        invariant
            0usize <= i <= formats@.len() <= 64usize,
            mod_off >= 24 + formats@.len() * 4,
            b@.len() == (mod_off + 24) as int,
        decreases formats@.len() - i,
    {
        w32(&mut b, 24 + i * 4, formats[i]);
        i += 1;
    }
    let mask = if formats.len() >= 64 {
        u64::MAX
    } else {
        let n = formats.len() as u64;
        let bit = 1u64 << n;
        proof {
            assert(bit >= 1u64) by (bit_vector)
                requires
                    n < 64u64,
                    bit == (1u64 << n);
        }
        bit - 1
    };
    w64(&mut b, mod_off, mask);
    w32(&mut b, mod_off + 8, 0);
    w64(&mut b, mod_off + 16, 0); // DRM_FORMAT_MOD_LINEAR
    b
}

pub fn prop_meta_spec(id: u32) -> (res: Option<(&'static str, u32, u8)>) {
    // range_kind: 0=none, 1=0..1, 2=dpms(0..3), 3=link(0..1), 4=crtc_obj, 5=fb_obj,
    // 6=u64_max, 7=s32, 8=0..i32_max, 9=0..u32_max, 10=in_fence, 11=plane_type
    if id == PROP_EDID { Some(("EDID", P_BLOB | P_IMMUTABLE, 0)) }
    else if id == PROP_DPMS { Some(("DPMS", P_ENUM, 2)) }
    else if id == PROP_LINK_STATUS { Some(("link-status", P_ENUM, 3)) }
    else if id == PROP_NON_DESKTOP { Some(("non-desktop", P_RANGE | P_IMMUTABLE, 1)) }
    else if id == PROP_CONN_CRTC_ID { Some(("CRTC_ID", P_OBJECT | P_ATOMIC, 4)) }
    else if id == PROP_CRTC_ACTIVE { Some(("ACTIVE", P_RANGE | P_ATOMIC, 1)) }
    else if id == PROP_CRTC_MODE_ID { Some(("MODE_ID", P_BLOB | P_ATOMIC, 0)) }
    else if id == PROP_CRTC_OUT_FENCE_PTR { Some(("OUT_FENCE_PTR", P_RANGE | P_ATOMIC, 6)) }
    else if id == PROP_PLANE_TYPE { Some(("type", P_ENUM | P_IMMUTABLE, 11)) }
    else if id == PROP_PLANE_FB_ID { Some(("FB_ID", P_OBJECT | P_ATOMIC, 5)) }
    else if id == PROP_PLANE_IN_FENCE_FD { Some(("IN_FENCE_FD", P_SRANGE | P_ATOMIC, 10)) }
    else if id == PROP_PLANE_CRTC_ID { Some(("CRTC_ID", P_OBJECT | P_ATOMIC, 4)) }
    else if id == PROP_PLANE_CRTC_X { Some(("CRTC_X", P_SRANGE | P_ATOMIC, 7)) }
    else if id == PROP_PLANE_CRTC_Y { Some(("CRTC_Y", P_SRANGE | P_ATOMIC, 7)) }
    else if id == PROP_PLANE_CRTC_W { Some(("CRTC_W", P_RANGE | P_ATOMIC, 8)) }
    else if id == PROP_PLANE_CRTC_H { Some(("CRTC_H", P_RANGE | P_ATOMIC, 8)) }
    else if id == PROP_PLANE_SRC_X { Some(("SRC_X", P_RANGE | P_ATOMIC, 9)) }
    else if id == PROP_PLANE_SRC_Y { Some(("SRC_Y", P_RANGE | P_ATOMIC, 9)) }
    else if id == PROP_PLANE_SRC_W { Some(("SRC_W", P_RANGE | P_ATOMIC, 9)) }
    else if id == PROP_PLANE_SRC_H { Some(("SRC_H", P_RANGE | P_ATOMIC, 9)) }
    else if id == PROP_PLANE_IN_FORMATS { Some(("IN_FORMATS", P_BLOB | P_IMMUTABLE, 0)) }
    else if id == PROP_PLANE_FB_DAMAGE { Some(("FB_DAMAGE_CLIPS", P_BLOB | P_ATOMIC, 0)) }
    else if id == PROP_CURSOR_HOTSPOT_X { Some(("HOTSPOT_X", P_SRANGE | P_ATOMIC, 7)) }
    else if id == PROP_CURSOR_HOTSPOT_Y { Some(("HOTSPOT_Y", P_SRANGE | P_ATOMIC, 7)) }
    else { None }
}

exec static DRM_CARD_CLASS: LockClass = LockClass::new("drm_card");
exec static DRM_KMS_CLASS: LockClass = LockClass::new("drm_kms");
exec static DRM_MMAP_CLASS: LockClass = LockClass::new("drm_mmap_idx");
exec static DRM_MMAP_ALLOC_CLASS: LockClass = LockClass::new("drm_mmap_alloc");
exec static DRM_FLINK_CLASS: LockClass = LockClass::new("drm_flink_idx");
exec static DRM_HANDLES_CLASS: LockClass = LockClass::new("drm_handles");
exec static DRM_SYNCOBJS_CLASS: LockClass = LockClass::new("drm_syncobjs");
exec static DRM_CTX_CLASS: LockClass = LockClass::new("drm_ctx");
exec static DRM_CTX_RES_CLASS: LockClass = LockClass::new("drm_ctx_res");
exec static DRM_EV_CLASS: LockClass = LockClass::new("drm_events");
exec static DRM_WQ_CLASS: LockClass = LockClass::new("drm_wq");
exec static DRM_FILES_CLASS: LockClass = LockClass::new("drm_files");
exec static DRM_FENCE_CLASS: LockClass = LockClass::new("drm_fence");
exec static DRM_FENCE_WQ_CLASS: LockClass = LockClass::new("drm_fence_wq");
exec static DRM_SYNCOBJ_CLASS: LockClass = LockClass::new("drm_syncobj_state");
exec static DRM_SYNCFILES_CLASS: LockClass = LockClass::new("drm_syncfiles");
exec static DRM_RESV_CLASS: LockClass = LockClass::new("drm_dmabuf_resv");
exec static DRM_VBLANKS_CLASS: LockClass = LockClass::new("drm_vblanks");
exec static DRM_CLIENT_META_CLASS: LockClass = LockClass::new("drm_client_meta");
exec static DRM_UEVENT_CLASS: LockClass = LockClass::new("drm_uevent_hook");
exec static ASHMEM_FILES_CLASS: LockClass = LockClass::new("ashmem_files");
exec static ASHMEM_STATE_CLASS: LockClass = LockClass::new("ashmem_state");
exec static HEAP_NAME_CLASS: LockClass = LockClass::new("dmabuf_heap_name");

pub trait DrmUeventHook: Send + Sync {
    fn call(&self, prop: &str);
}

exec static CARD: SpinLock<Option<Shared<DrmCard>>> = SpinLock::new(&DRM_CARD_CLASS, None);
exec static DRM_FILES: Mutex<BTreeMap<usize, WeakShared<DrmFile>>> = Mutex::new(&DRM_FILES_CLASS, BTreeMap::new());
exec static ASHMEM_FILES: Mutex<BTreeMap<usize, WeakShared<AshmemState>>> = Mutex::new(&ASHMEM_FILES_CLASS, BTreeMap::new());
exec static SYNC_FILES: Mutex<BTreeMap<usize, WeakShared<SyncFile>>> = Mutex::new(&DRM_SYNCFILES_CLASS, BTreeMap::new());
exec static SYNC_OBJ_FDS: Mutex<BTreeMap<usize, WeakShared<SyncObjFd>>> = Mutex::new(&DRM_SYNCFILES_CLASS, BTreeMap::new());
exec static NEXT_ASHMEM_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static NEXT_DMABUF_HEAP_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static DRM_UEVENT_HOOK: SpinLock<Option<&'static dyn DrmUeventHook>> = SpinLock::new(&DRM_UEVENT_CLASS, None);
exec static PENDING_VBLANKS: SpinLock<Vec<PendingVblank>> = SpinLock::new(&DRM_VBLANKS_CLASS, Vec::new());

exec static NEXT_RES_ID: AtomicU32Cell = AtomicU32Cell::new(1);
exec static NEXT_CTX_ID: AtomicU32Cell = AtomicU32Cell::new(1);
exec static NEXT_CLIENT_ID: AtomicU32Cell = AtomicU32Cell::new(1);
exec static NEXT_FLINK: AtomicU32Cell = AtomicU32Cell::new(1);
exec static NEXT_FB_ID: AtomicU32Cell = AtomicU32Cell::new(FB_ID_MIN);
exec static NEXT_BLOB_ID: AtomicU32Cell = AtomicU32Cell::new(BLOB_ID_MIN);
exec static NEXT_FENCE_SEQ: AtomicU64Cell = AtomicU64Cell::new(1);
exec static NEXT_GEM_OBJ_ID: AtomicU64Cell = AtomicU64Cell::new(1);
exec static DRM_STAT_OPENS: AtomicU64Cell = AtomicU64Cell::new(0);
exec static DRM_STAT_CLOSES: AtomicU64Cell = AtomicU64Cell::new(0);
exec static DRM_STAT_IOCTLS: AtomicU64Cell = AtomicU64Cell::new(0);

#[verifier::exec_allows_no_decreases_clause]
fn alloc_global_nonzero_id(counter: &AtomicU32Cell, min_val: u32) -> (next: u32)
    requires
        min_val >= 1u32,
    ensures
        next >= min_val,
        next >= 1u32,
{
    loop
        invariant
            min_val >= 1u32,
    {
        let cur = counter.load();
        let next = next_nonzero_id(cur, min_val);
        if counter.compare_exchange_weak(cur, next).is_ok() {
            return next;
        }
    }
}

#[verifier::exec_allows_no_decreases_clause]
fn alloc_global_nonzero_u64(counter: &AtomicU64Cell) -> (next: u64)
    ensures
        next >= 1u64,
{
    loop {
        let cur = counter.load();
        let next = if cur == 0 || cur == u64::MAX { 1 } else { cur + 1 };
        if counter.compare_exchange_weak(cur, next).is_ok() {
            return next;
        }
    }
}

fn copy_bytes_at(dst: &mut [u8], dst_off: usize, src: &[u8], len: usize)
    requires
        len <= src@.len(),
        dst_off + len <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dlen = dst.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0usize <= i <= len <= src@.len(),
            dst_off + len <= old(dst)@.len(),
            dst@.len() == old(dst)@.len(),
            dst@.len() == _dlen,
            _dlen <= usize::MAX,
        decreases len - i,
    {
        dst[dst_off + i] = src[i];
        i += 1;
    }
}

fn fill_bytes_at(dst: &mut [u8], dst_off: usize, val: u8, len: usize)
    requires
        dst_off + len <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _dlen = dst.len();
    let mut i: usize = 0;
    while i < len
        invariant
            0usize <= i <= len,
            dst_off + len <= old(dst)@.len(),
            dst@.len() == old(dst)@.len(),
            dst@.len() == _dlen,
            _dlen <= usize::MAX,
        decreases len - i,
    {
        dst[dst_off + i] = val;
        i += 1;
    }
}

fn drm_copy_from_user(dst: &mut [u8], ptr: u64) -> Result<(), i32>
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    match copy_from_user(dst, ptr) {
        Ok(()) => Ok(()),
        Err(_) => Err(EFAULT),
    }
}

fn drm_copy_to_user(ptr: u64, src: &[u8]) -> Result<(), i32> {
    match copy_to_user(ptr, src) {
        Ok(()) => Ok(()),
        Err(_) => Err(EFAULT),
    }
}

fn copy_u32_slice_to_user(ptr: u64, cap: usize, vals: &[u32]) -> Result<(), i32> {
    if ptr != 0 && cap >= vals.len() {
        let mut i: usize = 0;
        while i < vals.len()
            invariant
                0usize <= i <= vals@.len(),
            decreases vals@.len() - i,
        {
            let v = vals[i];
            if write_val(ptr.wrapping_add((i as u64).wrapping_mul(4)), &v).is_err() {
                return Err(EFAULT);
            }
            i += 1;
        }
    }
    Ok(())
}

fn vec_contains_u32(v: &Vec<u32>, x: u32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0usize <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_contains_usize(v: &Vec<usize>, x: usize) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0usize <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

fn bytes_contains_zero(b: &[u8]) -> bool {
    let mut i: usize = 0;
    while i < b.len()
        invariant
            0usize <= i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] == 0 {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_bool_false(n: usize) -> (v: Vec<bool>)
    ensures
        v@.len() == n,
{
    let mut v = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0usize <= i <= n,
            v@.len() == i,
        decreases n - i,
    {
        v.push(false);
        i += 1;
    }
    v
}

fn drm_file_weak(cid: u32) -> WeakShared<DrmFile> {
    let key = cid as usize;
    let df = DRM_FILES.lock();
    match df.get(&key) {
        Some(w) => w.clone(),
        None => WeakShared::new(),
    }
}

fn prune_dead_drm_files(df: &mut BTreeMap<usize, WeakShared<DrmFile>>) {
    let keys = vfs::vops::btree_keys(df);
    let mut dead = Vec::new();
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0usize <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if let Some(w) = df.get(&k) {
            if w.strong_count() == 0 {
                dead.push(k);
            }
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < dead.len()
        invariant
            0usize <= i <= dead@.len(),
        decreases dead@.len() - i,
    {
        let k = dead[i];
        df.remove(&k);
        i += 1;
    }
}

fn prune_dead_sync_files(map: &mut BTreeMap<usize, WeakShared<SyncFile>>) {
    let keys = vfs::vops::btree_keys(map);
    let mut dead = Vec::new();
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0usize <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if let Some(w) = map.get(&k) {
            if w.strong_count() == 0 {
                dead.push(k);
            }
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < dead.len()
        invariant
            0usize <= i <= dead@.len(),
        decreases dead@.len() - i,
    {
        let k = dead[i];
        map.remove(&k);
        i += 1;
    }
}

fn prune_dead_sync_obj_fds(map: &mut BTreeMap<usize, WeakShared<SyncObjFd>>) {
    let keys = vfs::vops::btree_keys(map);
    let mut dead = Vec::new();
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0usize <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if let Some(w) = map.get(&k) {
            if w.strong_count() == 0 {
                dead.push(k);
            }
        }
        ki += 1;
    }
    let mut i: usize = 0;
    while i < dead.len()
        invariant
            0usize <= i <= dead@.len(),
        decreases dead@.len() - i,
    {
        let k = dead[i];
        map.remove(&k);
        i += 1;
    }
}

// ============================================================================
// Verified DRM GEM Metadata, Handle Table, Flink Bijection & Named Theorem DrmGem
// ============================================================================

#[derive(Clone, Copy)]
pub struct GemMeta {
    pub obj_id: u64,
    pub res_id: u32,
    pub size: u64,
    pub mmap_offset: u64,
    pub npages: usize,
}

impl GemMeta {
    pub open spec fn wf(self) -> bool {
        self.obj_id >= 1u64
            && self.res_id >= 1u32
            && (self.mmap_offset % DRM_PAGE) == 0u64
            && self.mmap_offset >= MMAP_OFF_BASE
            && (self.size % DRM_PAGE) == 0u64
            && DRM_PAGE <= self.size
            && self.size <= MAX_GEM_SIZE
            && 1usize <= self.npages
            && self.npages <= MAX_GEM_PAGES
            && (self.npages as u64) * DRM_PAGE == self.size
    }

    pub fn check_wf(&self) -> (ok: bool)
        ensures
            ok <==> self.wf(),
    {
        if self.obj_id == 0 || self.res_id == 0 {
            return false;
        }
        let mo = self.mmap_offset;
        let sz = self.size;
        if (mo & 4095) != 0 {
            proof {
                assert((mo % 4096u64) != 0u64) by (bit_vector)
                    requires (mo & 4095u64) != 0u64;
            }
            return false;
        }
        if mo < MMAP_OFF_BASE {
            return false;
        }
        if (sz & 4095) != 0 {
            proof {
                assert((sz % 4096u64) != 0u64) by (bit_vector)
                    requires (sz & 4095u64) != 0u64;
            }
            return false;
        }
        if sz < DRM_PAGE || sz > MAX_GEM_SIZE {
            return false;
        }
        if self.npages == 0 || self.npages > MAX_GEM_PAGES || (self.npages as u64) * DRM_PAGE != sz {
            return false;
        }
        proof {
            assert((mo % 4096u64) == 0u64) by (bit_vector)
                requires (mo & 4095u64) == 0u64;
            assert((sz % 4096u64) == 0u64) by (bit_vector)
                requires (sz & 4095u64) == 0u64;
        }
        true
    }
}

pub struct GemMmapAllocInv;

impl LockInv<GemMmapAlloc> for GemMmapAllocInv {
    open spec fn inv(a: &GemMmapAlloc) -> bool {
        a.wf()
    }
}

pub struct GemHandleEntry {
    pub handle: u32,
    pub meta: GemMeta,
    pub gem: Shared<GemObj>,
}

pub struct GemHandleTable {
    pub entries: Vec<GemHandleEntry>,
    pub next_handle: u32,
}

pub struct GemHandleInv;

impl LockInv<GemHandleTable> for GemHandleInv {
    open spec fn inv(t: &GemHandleTable) -> bool {
        t.wf()
    }
}

impl GemHandleTable {
    pub open spec fn wf(&self) -> bool {
        self.next_handle >= 1u32
            && (forall|i: int| 0 <= i < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).handle >= 1u32
                && self.entries@[i].meta.wf())
            && (forall|i: int, j: int| 0 <= i < j < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).handle != (#[trigger] self.entries@[j]).handle)
    }

    pub open spec fn spec_has_handle(&self, h: u32) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].handle == h
    }

    pub open spec fn spec_has_obj(&self, obj_id: u64) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].meta.obj_id == obj_id
    }

    pub open spec fn spec_obj_count_seq(s: Seq<GemHandleEntry>, obj_id: u64) -> nat
        decreases s.len(),
    {
        if s.len() == 0 {
            0nat
        } else {
            let last_inc = if s.last().meta.obj_id == obj_id { 1nat } else { 0nat };
            last_inc + Self::spec_obj_count_seq(s.drop_last(), obj_id)
        }
    }

    pub proof fn lemma_obj_count_push(s: Seq<GemHandleEntry>, e: GemHandleEntry, obj_id: u64)
        ensures
            Self::spec_obj_count_seq(s.push(e), obj_id)
                == Self::spec_obj_count_seq(s, obj_id) + (if e.meta.obj_id == obj_id { 1nat } else { 0nat }),
    {
        let p = s.push(e);
        assert(p.drop_last() =~= s);
        assert(p.last() == e);
    }

    pub proof fn lemma_obj_count_remove(s: Seq<GemHandleEntry>, idx: int, obj_id: u64)
        requires
            0 <= idx < s.len(),
        ensures
            Self::spec_obj_count_seq(s.remove(idx), obj_id)
                + (if s[idx].meta.obj_id == obj_id { 1nat } else { 0nat })
                == Self::spec_obj_count_seq(s, obj_id),
        decreases s.len(),
    {
        if idx == s.len() - 1 {
            assert(s.remove(idx) =~= s.drop_last());
            assert(s[idx] == s.last());
        } else {
            let r = s.remove(idx);
            let dl = s.drop_last();
            assert(r.drop_last() =~= dl.remove(idx));
            assert(r.last() == s.last());
            Self::lemma_obj_count_remove(dl, idx, obj_id);
        }
    }

    pub proof fn lemma_obj_present_has_pos_count(s: Seq<GemHandleEntry>, idx: int, obj_id: u64)
        requires
            0 <= idx < s.len(),
            s[idx].meta.obj_id == obj_id,
        ensures
            Self::spec_obj_count_seq(s, obj_id) >= 1nat,
        decreases s.len(),
    {
        if idx < s.len() - 1 {
            Self::lemma_obj_present_has_pos_count(s.drop_last(), idx, obj_id);
        } else {
            assert(s.last() == s[idx]);
        }
    }

    /// This table's handles keyed as `DrmGemModel::handles` keys them, for
    /// the client `cid` that owns the table: (cid, handle) -> object id.
    pub open spec fn seq_handle_map(s: Seq<GemHandleEntry>, cid: u32) -> Map<(u32, u32), u64>
        decreases s.len(),
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            Self::seq_handle_map(s.drop_last(), cid).insert((cid, s.last().handle), s.last().meta.obj_id)
        }
    }

    pub proof fn lemma_handle_map_dom(s: Seq<GemHandleEntry>, cid: u32, k: (u32, u32))
        ensures
            Self::seq_handle_map(s, cid).contains_key(k)
                <==> (k.0 == cid && exists|i: int| 0 <= i < s.len() && s[i].handle == k.1),
        decreases s.len(),
    {
        if s.len() > 0 {
            let d = s.drop_last();
            Self::lemma_handle_map_dom(d, cid, k);
            assert(s[s.len() - 1] == s.last());
            if k.0 == cid && (exists|i: int| 0 <= i < s.len() && s[i].handle == k.1) {
                let i = choose|i: int| 0 <= i < s.len() && s[i].handle == k.1;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(d[i].handle == k.1);
                }
            }
            if exists|i: int| 0 <= i < d.len() && d[i].handle == k.1 {
                let j = choose|i: int| 0 <= i < d.len() && d[i].handle == k.1;
                assert(s[j] == d[j]);
                assert(s[j].handle == k.1);
            }
        }
    }

    pub proof fn lemma_handle_map_val(s: Seq<GemHandleEntry>, cid: u32, i: int)
        requires
            0 <= i < s.len(),
            forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).handle != (#[trigger] s[b]).handle,
        ensures
            Self::seq_handle_map(s, cid).contains_key((cid, s[i].handle)),
            Self::seq_handle_map(s, cid)[(cid, s[i].handle)] == s[i].meta.obj_id,
        decreases s.len(),
    {
        assert(s[s.len() - 1] == s.last());
        if i < s.len() - 1 {
            let d = s.drop_last();
            assert(d[i] == s[i]);
            assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).handle != (#[trigger] d[b]).handle by {
                assert(d[a] == s[a]);
                assert(d[b] == s[b]);
            };
            Self::lemma_handle_map_val(d, cid, i);
            assert(s[i].handle != s[s.len() - 1].handle);
        }
    }

    pub proof fn lemma_handle_map_remove(s: Seq<GemHandleEntry>, idx: int, cid: u32)
        requires
            0 <= idx < s.len(),
            forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).handle != (#[trigger] s[b]).handle,
        ensures
            Self::seq_handle_map(s.remove(idx), cid) == Self::seq_handle_map(s, cid).remove((cid, s[idx].handle)),
        decreases s.len(),
    {
        let d = s.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).handle != (#[trigger] d[b]).handle by {
            assert(d[a] == s[a]);
            assert(d[b] == s[b]);
        };
        assert(s[s.len() - 1] == s.last());
        if idx == s.len() - 1 {
            assert(s.remove(idx) =~= d);
            Self::lemma_handle_map_dom(d, cid, (cid, s[idx].handle));
            if exists|i: int| 0 <= i < d.len() && d[i].handle == s[idx].handle {
                let i = choose|i: int| 0 <= i < d.len() && d[i].handle == s[idx].handle;
                assert(d[i] == s[i]);
                assert(s[i].handle != s[idx].handle);
            }
            assert(!Self::seq_handle_map(d, cid).contains_key((cid, s[idx].handle)));
            assert(Self::seq_handle_map(s, cid).remove((cid, s[idx].handle)) =~= Self::seq_handle_map(d, cid));
        } else {
            let r = s.remove(idx);
            assert(r.len() == s.len() - 1);
            assert(r.drop_last() =~= d.remove(idx));
            assert(r.last() == s.last());
            assert(d[idx] == s[idx]);
            Self::lemma_handle_map_remove(d, idx, cid);
            assert(s[idx].handle != s[s.len() - 1].handle);
            assert(Self::seq_handle_map(r, cid) =~= Self::seq_handle_map(s, cid).remove((cid, s[idx].handle)));
        }
    }

    pub const fn new() -> (t: Self)
        ensures
            t.wf(),
            t.entries@.len() == 0,
    {
        GemHandleTable { entries: Vec::new(), next_handle: 1 }
    }

    fn find_idx(&self, h: u32) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (h != 0u32 && self.spec_has_handle(h)),
            res.is_some() ==> (
                (res.unwrap() as int) < self.entries@.len()
                && self.entries@[res.unwrap() as int].handle == h
            ),
    {
        if h == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].handle != h,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].handle == h {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    pub fn has_handle(&self, h: u32) -> (ok: bool)
        requires
            self.wf(),
        ensures
            ok <==> (h != 0u32 && self.spec_has_handle(h)),
    {
        self.find_idx(h).is_some()
    }

    pub fn lookup(&self, h: u32) -> (res: Option<(GemMeta, Shared<GemObj>)>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (h != 0u32 && self.spec_has_handle(h)),
            res.is_some() ==> res.unwrap().0.wf(),
    {
        let idx = match self.find_idx(h) {
            Some(i) => i,
            None => return None,
        };
        let e = &self.entries[idx];
        Some((e.meta, e.gem.clone()))
    }

    pub fn find_by_obj(&self, obj_id: u64) -> (res: Option<u32>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> self.spec_has_obj(obj_id),
            res.is_some() ==> (res.unwrap() >= 1u32 && self.spec_has_handle(res.unwrap())),
    {
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].meta.obj_id != obj_id,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].meta.obj_id == obj_id {
                return Some(self.entries[i].handle);
            }
            i += 1;
        }
        None
    }

    pub fn insert_new(&mut self, meta: GemMeta, gem: &Shared<GemObj>) -> (res: Result<u32, i32>)
        requires
            old(self).wf(),
            meta.wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> ({
                let h = res.unwrap();
                h >= 1u32
                    && !old(self).spec_has_handle(h)
                    && final(self).spec_has_handle(h)
                    && final(self).entries@.len() == old(self).entries@.len() + 1
                    && Self::spec_obj_count_seq(final(self).entries@, meta.obj_id)
                        == Self::spec_obj_count_seq(old(self).entries@, meta.obj_id) + 1nat
            }),
            res.is_ok() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).insert((cid, res.unwrap()), meta.obj_id),
            res.is_err() ==> final(self).entries@ == old(self).entries@,
    {
        let n = self.entries.len();
        let max_tries = if n < usize::MAX { n + 1 } else { usize::MAX };
        let mut h = self.next_handle;
        let mut step: usize = 0;
        let mut chosen: u32 = 0;
        let mut found = false;
        while step < max_tries
            invariant
                0usize <= step <= max_tries,
                self.wf(),
                self.entries@ == old(self).entries@,
                h >= 1u32,
                found ==> (chosen >= 1u32 && !self.spec_has_handle(chosen)),
                !found ==> true,
            decreases max_tries - step,
        {
            if !self.has_handle(h) {
                chosen = h;
                found = true;
                break;
            }
            h = next_nonzero_id(h, 1);
            step += 1;
        }
        if !found {
            return Err(ENOMEM);
        }
        self.next_handle = next_nonzero_id(chosen, 1);
        let entry = GemHandleEntry { handle: chosen, meta, gem: gem.clone() };
        proof {
            Self::lemma_obj_count_push(self.entries@, entry, meta.obj_id);
        }
        self.entries.push(entry);
        proof {
            let len = self.entries@.len();
            assert(self.entries@[len - 1].handle == chosen);
            assert(forall|i: int| 0 <= i < len - 1 ==> old(self).entries@[i] == self.entries@[i]);
            assert(!old(self).spec_has_handle(chosen));
            assert(forall|i: int, j: int| 0 <= i < j < len ==> self.entries@[i].handle != self.entries@[j].handle);
            assert(self.entries@.drop_last() =~= old(self).entries@);
            assert(self.entries@.last().handle == chosen && self.entries@.last().meta == meta);
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).insert((cid, chosen), meta.obj_id) by {};
        }
        Ok(chosen)
    }

    pub fn remove_handle(&mut self, h: u32) -> (res: Option<(GemMeta, Shared<GemObj>)>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() <==> (h != 0u32 && old(self).spec_has_handle(h)),
            !final(self).spec_has_handle(h),
            res.is_some() ==> ({
                let m = res.unwrap().0;
                m.wf()
                    && final(self).entries@.len() == old(self).entries@.len() - 1
                    && Self::spec_obj_count_seq(old(self).entries@, m.obj_id) >= 1nat
                    && Self::spec_obj_count_seq(final(self).entries@, m.obj_id)
                        == Self::spec_obj_count_seq(old(self).entries@, m.obj_id) - 1nat
            }),
            res.is_some() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).remove((cid, h)),
            res.is_some() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(old(self).entries@, cid).contains_key((cid, h))
                && Self::seq_handle_map(old(self).entries@, cid)[(cid, h)] == res.unwrap().0.obj_id,
            res.is_none() ==> final(self).entries@ == old(self).entries@,
    {
        let idx = match self.find_idx(h) {
            Some(i) => i,
            None => return None,
        };
        let ghost old_entries = self.entries@;
        let ghost obj_id = old_entries[idx as int].meta.obj_id;
        let removed = self.entries.remove(idx);
        proof {
            Self::lemma_obj_present_has_pos_count(old_entries, idx as int, obj_id);
            Self::lemma_obj_count_remove(old_entries, idx as int, obj_id);
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> (
                if i < (idx as int) { self.entries@[i] == old_entries[i] }
                else { self.entries@[i] == old_entries[i + 1] }
            ));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len() implies
                (#[trigger] self.entries@[i]).handle != (#[trigger] self.entries@[j]).handle
            by {
                let oi = if i < (idx as int) { i } else { i + 1 };
                let oj = if j < (idx as int) { j } else { j + 1 };
                assert(0 <= oi < oj < old_entries.len());
                assert(self.entries@[i] == old_entries[oi]);
                assert(self.entries@[j] == old_entries[oj]);
            };
            assert(!self.spec_has_handle(h)) by {
                if self.spec_has_handle(h) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].handle == h;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    assert(ok != (idx as int) && old_entries[ok].handle == h);
                    if ok < (idx as int) {
                        assert(old_entries[ok].handle != old_entries[idx as int].handle);
                    } else {
                        assert(old_entries[idx as int].handle != old_entries[ok].handle);
                    }
                }
            };
            assert(self.entries@ == old_entries.remove(idx as int));
            assert(old_entries[idx as int].handle == h);
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                == Self::seq_handle_map(old_entries, cid).remove((cid, h)) by {
                Self::lemma_handle_map_remove(old_entries, idx as int, cid);
            };
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(old_entries, cid).contains_key((cid, h))
                && Self::seq_handle_map(old_entries, cid)[(cid, h)] == obj_id by {
                Self::lemma_handle_map_val(old_entries, cid, idx as int);
            };
        }
        Some((removed.meta, removed.gem))
    }

    pub fn change_handle(&mut self, old_h: u32, new_h: u32) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> (
                new_h != 0u32
                && old(self).spec_has_handle(old_h)
                && final(self).spec_has_handle(new_h)
                && final(self).entries@.len() == old(self).entries@.len()
                && (old_h != new_h ==> !final(self).spec_has_handle(old_h))
            ),
            res.is_ok() ==> forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid)
                == Self::seq_handle_map(old(self).entries@, cid).remove((cid, old_h))
                    .insert((cid, new_h), Self::seq_handle_map(old(self).entries@, cid)[(cid, old_h)]),
            res.is_err() ==> final(self).entries@ == old(self).entries@,
    {
        if new_h == 0 {
            return Err(EINVAL);
        }
        let idx = match self.find_idx(old_h) {
            Some(i) => i,
            None => return Err(ENOENT),
        };
        if old_h == new_h {
            proof {
                assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                    == Self::seq_handle_map(self.entries@, cid).remove((cid, old_h))
                        .insert((cid, new_h), Self::seq_handle_map(self.entries@, cid)[(cid, old_h)]) by {
                    let v = Self::seq_handle_map(self.entries@, cid);
                    Self::lemma_handle_map_val(self.entries@, cid, idx as int);
                    assert(v =~= v.remove((cid, old_h)).insert((cid, new_h), v[(cid, old_h)]));
                };
            }
            return Ok(());
        }
        if self.has_handle(new_h) {
            return Err(EEXIST);
        }
        let ghost old_entries = self.entries@;
        let e = self.entries.remove(idx);
        proof {
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> (
                if i < (idx as int) { self.entries@[i] == old_entries[i] }
                else { self.entries@[i] == old_entries[i + 1] }
            ));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len() implies
                (#[trigger] self.entries@[i]).handle != (#[trigger] self.entries@[j]).handle
            by {
                let oi = if i < (idx as int) { i } else { i + 1 };
                let oj = if j < (idx as int) { j } else { j + 1 };
                assert(0 <= oi < oj < old_entries.len());
                assert(self.entries@[i] == old_entries[oi]);
                assert(self.entries@[j] == old_entries[oj]);
            };
            assert(!self.spec_has_handle(old_h)) by {
                if self.spec_has_handle(old_h) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].handle == old_h;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    if ok < (idx as int) {
                        assert(old_entries[ok].handle != old_entries[idx as int].handle);
                    } else {
                        assert(old_entries[idx as int].handle != old_entries[ok].handle);
                    }
                }
            };
            assert(!self.spec_has_handle(new_h)) by {
                if self.spec_has_handle(new_h) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].handle == new_h;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    assert(old_entries[ok].handle == new_h);
                }
            };
        }
        let ghost mid_entries = self.entries@;
        self.entries.push(GemHandleEntry { handle: new_h, meta: e.meta, gem: e.gem });
        proof {
            let len = self.entries@.len();
            assert(self.entries@[len - 1].handle == new_h);
            assert(forall|i: int| 0 <= i < len - 1 ==> self.entries@[i] == mid_entries[i]);
            assert(forall|i: int, j: int| 0 <= i < j < len ==> self.entries@[i].handle != self.entries@[j].handle);
            assert(mid_entries == old_entries.remove(idx as int));
            assert(self.entries@.drop_last() =~= mid_entries);
            assert(old_entries[idx as int].handle == old_h);
            assert forall|cid: u32| #[trigger] Self::seq_handle_map(self.entries@, cid)
                == Self::seq_handle_map(old_entries, cid).remove((cid, old_h))
                    .insert((cid, new_h), Self::seq_handle_map(old_entries, cid)[(cid, old_h)]) by {
                Self::lemma_handle_map_val(old_entries, cid, idx as int);
                Self::lemma_handle_map_remove(old_entries, idx as int, cid);
            };
        }
        Ok(())
    }

    pub fn drain_all(&mut self) -> (out: Vec<Shared<GemObj>>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).entries@.len() == 0,
            out@.len() == old(self).entries@.len(),
            // each entry's object is handed out once, so its reference is dropped once
            forall|i: int| 0 <= i < out@.len() ==>
                #[trigger] out@[i] == old(self).entries@[out@.len() - 1 - i].gem,
            forall|cid: u32| #[trigger] Self::seq_handle_map(final(self).entries@, cid) == Map::<(u32, u32), u64>::empty(),
    {
        let old_entries = vfs::vops::mem_replace(&mut self.entries, Vec::new());
        let mut out = Vec::with_capacity(old_entries.len());
        let mut rest = old_entries;
        while rest.len() > 0
            invariant
                out@.len() + rest@.len() == old(self).entries@.len(),
                rest@ == old(self).entries@.take(rest@.len() as int),
                forall|i: int| 0 <= i < out@.len() ==>
                    #[trigger] out@[i] == old(self).entries@[old(self).entries@.len() - 1 - i].gem,
            decreases rest@.len(),
        {
            if let Some(e) = rest.pop() {
                out.push(e.gem);
            }
        }
        out
    }
}

pub struct GemFlinkEntry {
    pub flink: u32,
    pub obj_id: u64,
    pub meta: GemMeta,
    pub gem: WeakShared<GemObj>,
}

pub struct DrmFlinkTable {
    pub entries: Vec<GemFlinkEntry>,
}

pub struct DrmFlinkInv;

impl LockInv<DrmFlinkTable> for DrmFlinkInv {
    open spec fn inv(t: &DrmFlinkTable) -> bool {
        t.wf()
    }
}

impl DrmFlinkTable {
    pub open spec fn wf(&self) -> bool {
        (forall|i: int| 0 <= i < self.entries@.len() ==>
            (#[trigger] self.entries@[i]).flink >= 1u32
            && self.entries@[i].obj_id >= 1u64
            && self.entries@[i].meta.wf()
            && self.entries@[i].meta.obj_id == self.entries@[i].obj_id)
            && (forall|i: int, j: int| 0 <= i < j < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).flink != (#[trigger] self.entries@[j]).flink)
            && (forall|i: int, j: int| 0 <= i < j < self.entries@.len() ==>
                (#[trigger] self.entries@[i]).obj_id != (#[trigger] self.entries@[j]).obj_id)
    }

    pub open spec fn spec_has_flink(&self, f: u32) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].flink == f
    }

    pub open spec fn spec_has_obj(&self, obj_id: u64) -> bool {
        exists|i: int| 0 <= i < self.entries@.len() && self.entries@[i].obj_id == obj_id
    }

    /// This table as `DrmGemModel::flinks` keys it: flink -> object id.
    pub open spec fn seq_flink_map(s: Seq<GemFlinkEntry>) -> Map<u32, u64>
        decreases s.len(),
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            Self::seq_flink_map(s.drop_last()).insert(s.last().flink, s.last().obj_id)
        }
    }

    /// This table as `DrmGemModel::obj_flink` keys it: object id -> flink.
    pub open spec fn seq_obj_flink_map(s: Seq<GemFlinkEntry>) -> Map<u64, u32>
        decreases s.len(),
    {
        if s.len() == 0 {
            Map::empty()
        } else {
            Self::seq_obj_flink_map(s.drop_last()).insert(s.last().obj_id, s.last().flink)
        }
    }

    pub open spec fn seq_unique(s: Seq<GemFlinkEntry>) -> bool {
        (forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).flink != (#[trigger] s[b]).flink)
            && (forall|a: int, b: int| 0 <= a < b < s.len() ==> (#[trigger] s[a]).obj_id != (#[trigger] s[b]).obj_id)
    }

    pub proof fn lemma_unique_drop_last(s: Seq<GemFlinkEntry>)
        requires
            s.len() > 0,
            Self::seq_unique(s),
        ensures
            Self::seq_unique(s.drop_last()),
    {
        let d = s.drop_last();
        assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).flink != (#[trigger] d[b]).flink by {
            assert(d[a] == s[a]);
            assert(d[b] == s[b]);
        };
        assert forall|a: int, b: int| 0 <= a < b < d.len() implies (#[trigger] d[a]).obj_id != (#[trigger] d[b]).obj_id by {
            assert(d[a] == s[a]);
            assert(d[b] == s[b]);
        };
    }

    pub proof fn lemma_obj_flink_dom(s: Seq<GemFlinkEntry>, o: u64)
        ensures
            Self::seq_obj_flink_map(s).contains_key(o) <==> exists|i: int| 0 <= i < s.len() && s[i].obj_id == o,
        decreases s.len(),
    {
        if s.len() > 0 {
            let d = s.drop_last();
            Self::lemma_obj_flink_dom(d, o);
            assert(s[s.len() - 1] == s.last());
            if exists|i: int| 0 <= i < s.len() && s[i].obj_id == o {
                let i = choose|i: int| 0 <= i < s.len() && s[i].obj_id == o;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(d[i].obj_id == o);
                }
            }
            if exists|i: int| 0 <= i < d.len() && d[i].obj_id == o {
                let j = choose|i: int| 0 <= i < d.len() && d[i].obj_id == o;
                assert(s[j] == d[j]);
                assert(s[j].obj_id == o);
            }
        }
    }

    pub proof fn lemma_flink_maps_val(s: Seq<GemFlinkEntry>, i: int)
        requires
            0 <= i < s.len(),
            Self::seq_unique(s),
        ensures
            Self::seq_flink_map(s).contains_key(s[i].flink),
            Self::seq_flink_map(s)[s[i].flink] == s[i].obj_id,
            Self::seq_obj_flink_map(s).contains_key(s[i].obj_id),
            Self::seq_obj_flink_map(s)[s[i].obj_id] == s[i].flink,
        decreases s.len(),
    {
        assert(s[s.len() - 1] == s.last());
        if i < s.len() - 1 {
            let d = s.drop_last();
            assert(d[i] == s[i]);
            Self::lemma_unique_drop_last(s);
            Self::lemma_flink_maps_val(d, i);
            assert(s[i].flink != s[s.len() - 1].flink);
            assert(s[i].obj_id != s[s.len() - 1].obj_id);
        }
    }

    pub proof fn lemma_flink_maps_remove(s: Seq<GemFlinkEntry>, idx: int)
        requires
            0 <= idx < s.len(),
            Self::seq_unique(s),
        ensures
            Self::seq_flink_map(s.remove(idx)) == Self::seq_flink_map(s).remove(s[idx].flink),
            Self::seq_obj_flink_map(s.remove(idx)) == Self::seq_obj_flink_map(s).remove(s[idx].obj_id),
        decreases s.len(),
    {
        let d = s.drop_last();
        Self::lemma_unique_drop_last(s);
        assert(s[s.len() - 1] == s.last());
        if idx == s.len() - 1 {
            assert(s.remove(idx) =~= d);
            // no earlier entry shares either key with the last one
            assert(!Self::seq_flink_map(d).contains_key(s[idx].flink)) by {
                Self::lemma_flink_dom(d, s[idx].flink);
                if exists|i: int| 0 <= i < d.len() && d[i].flink == s[idx].flink {
                    let i = choose|i: int| 0 <= i < d.len() && d[i].flink == s[idx].flink;
                    assert(d[i] == s[i]);
                    assert(s[i].flink != s[idx].flink);
                }
            };
            assert(!Self::seq_obj_flink_map(d).contains_key(s[idx].obj_id)) by {
                Self::lemma_obj_flink_dom(d, s[idx].obj_id);
                if exists|i: int| 0 <= i < d.len() && d[i].obj_id == s[idx].obj_id {
                    let i = choose|i: int| 0 <= i < d.len() && d[i].obj_id == s[idx].obj_id;
                    assert(d[i] == s[i]);
                    assert(s[i].obj_id != s[idx].obj_id);
                }
            };
            assert(Self::seq_flink_map(s).remove(s[idx].flink) =~= Self::seq_flink_map(d));
            assert(Self::seq_obj_flink_map(s).remove(s[idx].obj_id) =~= Self::seq_obj_flink_map(d));
        } else {
            let r = s.remove(idx);
            assert(r.len() == s.len() - 1);
            assert(r.drop_last() =~= d.remove(idx));
            assert(r.last() == s.last());
            assert(d[idx] == s[idx]);
            Self::lemma_flink_maps_remove(d, idx);
            assert(s[idx].flink != s[s.len() - 1].flink);
            assert(s[idx].obj_id != s[s.len() - 1].obj_id);
            assert(Self::seq_flink_map(r) =~= Self::seq_flink_map(s).remove(s[idx].flink));
            assert(Self::seq_obj_flink_map(r) =~= Self::seq_obj_flink_map(s).remove(s[idx].obj_id));
        }
    }

    pub proof fn lemma_flink_dom(s: Seq<GemFlinkEntry>, f: u32)
        ensures
            Self::seq_flink_map(s).contains_key(f) <==> exists|i: int| 0 <= i < s.len() && s[i].flink == f,
        decreases s.len(),
    {
        if s.len() > 0 {
            let d = s.drop_last();
            Self::lemma_flink_dom(d, f);
            assert(s[s.len() - 1] == s.last());
            if exists|i: int| 0 <= i < s.len() && s[i].flink == f {
                let i = choose|i: int| 0 <= i < s.len() && s[i].flink == f;
                if i < s.len() - 1 {
                    assert(d[i] == s[i]);
                    assert(d[i].flink == f);
                }
            }
            if exists|i: int| 0 <= i < d.len() && d[i].flink == f {
                let j = choose|i: int| 0 <= i < d.len() && d[i].flink == f;
                assert(s[j] == d[j]);
                assert(s[j].flink == f);
            }
        }
    }

    pub const fn new() -> (t: Self)
        ensures
            t.wf(),
            t.entries@.len() == 0,
    {
        DrmFlinkTable { entries: Vec::new() }
    }

    fn find_flink_idx(&self, f: u32) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (f != 0u32 && self.spec_has_flink(f)),
            res.is_some() ==> (
                (res.unwrap() as int) < self.entries@.len()
                && self.entries@[res.unwrap() as int].flink == f
            ),
    {
        if f == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].flink != f,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].flink == f {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn find_obj_idx(&self, obj_id: u64) -> (res: Option<usize>)
        requires
            self.wf(),
        ensures
            res.is_some() <==> (obj_id != 0u64 && self.spec_has_obj(obj_id)),
            res.is_some() ==> (
                (res.unwrap() as int) < self.entries@.len()
                && self.entries@[res.unwrap() as int].obj_id == obj_id
            ),
    {
        if obj_id == 0 {
            return None;
        }
        let mut i: usize = 0;
        while i < self.entries.len()
            invariant
                0usize <= i <= self.entries@.len(),
                self.wf(),
                forall|k: int| 0 <= k < i ==> self.entries@[k].obj_id != obj_id,
            decreases self.entries@.len() - i,
        {
            if self.entries[i].obj_id == obj_id {
                return Some(i);
            }
            i += 1;
        }
        None
    }

    fn remove_idx(&mut self, idx: usize)
        requires
            old(self).wf(),
            (idx as int) < old(self).entries@.len(),
        ensures
            final(self).wf(),
            final(self).entries@.len() == old(self).entries@.len() - 1,
            !final(self).spec_has_flink(old(self).entries@[idx as int].flink),
            !final(self).spec_has_obj(old(self).entries@[idx as int].obj_id),
            Self::seq_flink_map(final(self).entries@)
                == Self::seq_flink_map(old(self).entries@).remove(old(self).entries@[idx as int].flink),
            Self::seq_obj_flink_map(final(self).entries@)
                == Self::seq_obj_flink_map(old(self).entries@).remove(old(self).entries@[idx as int].obj_id),
    {
        let ghost old_entries = self.entries@;
        let ghost rm_f = old_entries[idx as int].flink;
        let ghost rm_o = old_entries[idx as int].obj_id;
        let _ = self.entries.remove(idx);
        proof {
            assert(forall|i: int| 0 <= i < self.entries@.len() ==> (
                if i < (idx as int) { self.entries@[i] == old_entries[i] }
                else { self.entries@[i] == old_entries[i + 1] }
            ));
            assert forall|i: int, j: int| 0 <= i < j < self.entries@.len() implies
                (#[trigger] self.entries@[i]).flink != (#[trigger] self.entries@[j]).flink
                && self.entries@[i].obj_id != self.entries@[j].obj_id
            by {
                let oi = if i < (idx as int) { i } else { i + 1 };
                let oj = if j < (idx as int) { j } else { j + 1 };
                assert(0 <= oi < oj < old_entries.len());
                assert(self.entries@[i] == old_entries[oi]);
                assert(self.entries@[j] == old_entries[oj]);
            };
            assert(!self.spec_has_flink(rm_f)) by {
                if self.spec_has_flink(rm_f) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].flink == rm_f;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    if ok < (idx as int) {
                        assert(old_entries[ok].flink != old_entries[idx as int].flink);
                    } else {
                        assert(old_entries[idx as int].flink != old_entries[ok].flink);
                    }
                }
            };
            assert(!self.spec_has_obj(rm_o)) by {
                if self.spec_has_obj(rm_o) {
                    let k = choose|k: int| 0 <= k < self.entries@.len() && self.entries@[k].obj_id == rm_o;
                    let ok = if k < (idx as int) { k } else { k + 1 };
                    if ok < (idx as int) {
                        assert(old_entries[ok].obj_id != old_entries[idx as int].obj_id);
                    } else {
                        assert(old_entries[idx as int].obj_id != old_entries[ok].obj_id);
                    }
                }
            };
            assert(self.entries@ == old_entries.remove(idx as int));
            assert(Self::seq_unique(old_entries));
            Self::lemma_flink_maps_remove(old_entries, idx as int);
        }
    }

    pub fn remove_by_flink(&mut self, flink: u32)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            !final(self).spec_has_flink(flink),
            Self::seq_flink_map(old(self).entries@).contains_key(flink) ==> (
                Self::seq_flink_map(final(self).entries@) == Self::seq_flink_map(old(self).entries@).remove(flink)
                && Self::seq_obj_flink_map(final(self).entries@)
                    == Self::seq_obj_flink_map(old(self).entries@).remove(Self::seq_flink_map(old(self).entries@)[flink])
            ),
            !Self::seq_flink_map(old(self).entries@).contains_key(flink) ==> final(self).entries@ == old(self).entries@,
    {
        proof {
            Self::lemma_flink_dom(self.entries@, flink);
        }
        if let Some(idx) = self.find_flink_idx(flink) {
            proof {
                assert(Self::seq_unique(self.entries@));
                Self::lemma_flink_maps_val(self.entries@, idx as int);
            }
            self.remove_idx(idx);
        } else {
            proof {
                if flink == 0u32 && Self::seq_flink_map(self.entries@).contains_key(flink) {
                    let i = choose|i: int| 0 <= i < self.entries@.len() && self.entries@[i].flink == flink;
                    assert(self.entries@[i].flink >= 1u32);
                }
            }
        }
    }

    pub fn assign_or_get(
        &mut self,
        meta: GemMeta,
        gem: &Shared<GemObj>,
        counter: &AtomicU32Cell,
    ) -> (res: Result<u32, i32>)
        requires
            old(self).wf(),
            meta.wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> (
                res.unwrap() >= 1u32
                && final(self).spec_has_flink(res.unwrap())
                && final(self).spec_has_obj(meta.obj_id)
            ),
            (res.is_ok() && Self::seq_obj_flink_map(old(self).entries@).contains_key(meta.obj_id)) ==> (
                final(self).entries@ == old(self).entries@
                && Self::seq_obj_flink_map(old(self).entries@)[meta.obj_id] == res.unwrap()
            ),
            (res.is_ok() && !Self::seq_obj_flink_map(old(self).entries@).contains_key(meta.obj_id)) ==> (
                Self::seq_flink_map(final(self).entries@)
                    == Self::seq_flink_map(old(self).entries@).insert(res.unwrap(), meta.obj_id)
                && Self::seq_obj_flink_map(final(self).entries@)
                    == Self::seq_obj_flink_map(old(self).entries@).insert(meta.obj_id, res.unwrap())
            ),
            res.is_err() ==> final(self).entries@ == old(self).entries@,
    {
        proof {
            Self::lemma_obj_flink_dom(self.entries@, meta.obj_id);
        }
        if let Some(idx) = self.find_obj_idx(meta.obj_id) {
            proof {
                assert(Self::seq_unique(self.entries@));
                Self::lemma_flink_maps_val(self.entries@, idx as int);
            }
            let existing = self.entries[idx].flink;
            let _ = gem.flink.compare_exchange(0, existing);
            return Ok(existing);
        }
        let n = self.entries.len();
        let max_tries = if n < usize::MAX { n + 1 } else { usize::MAX };
        let mut cand = alloc_global_nonzero_id(counter, 1);
        let mut step: usize = 0;
        let mut chosen: u32 = 0;
        let mut found = false;
        while step < max_tries
            invariant
                0usize <= step <= max_tries,
                self.wf(),
                self.entries@ == old(self).entries@,
                !self.spec_has_obj(meta.obj_id),
                cand >= 1u32,
                found ==> (chosen >= 1u32 && !self.spec_has_flink(chosen)),
                !found ==> true,
            decreases max_tries - step,
        {
            if self.find_flink_idx(cand).is_none() {
                chosen = cand;
                found = true;
                break;
            }
            cand = next_nonzero_id(cand, 1);
            step += 1;
        }
        if !found {
            return Err(ENOMEM);
        }
        let _ = gem.flink.compare_exchange(0, chosen);
        let entry = GemFlinkEntry {
            flink: chosen,
            obj_id: meta.obj_id,
            meta,
            gem: Shared::downgrade(gem),
        };
        let ghost pre_entries = self.entries@;
        self.entries.push(entry);
        proof {
            let len = self.entries@.len();
            assert(self.entries@[len - 1].flink == chosen);
            assert(self.entries@[len - 1].obj_id == meta.obj_id);
            assert(forall|i: int| 0 <= i < len - 1 ==> self.entries@[i] == pre_entries[i]);
            assert(forall|i: int, j: int| 0 <= i < j < len ==>
                self.entries@[i].flink != self.entries@[j].flink
                && self.entries@[i].obj_id != self.entries@[j].obj_id);
            assert(self.entries@.drop_last() =~= pre_entries);
            assert(self.entries@.last().flink == chosen && self.entries@.last().obj_id == meta.obj_id);
            assert(pre_entries == old(self).entries@);
        }
        Ok(chosen)
    }

    pub fn lookup_open(&mut self, flink: u32) -> (res: Option<(GemMeta, Shared<GemObj>)>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_some() ==> res.unwrap().0.wf(),
    {
        let idx = match self.find_flink_idx(flink) {
            Some(i) => i,
            None => return None,
        };
        let meta = self.entries[idx].meta;
        match self.entries[idx].gem.upgrade() {
            Some(g) => Some((meta, g)),
            None => {
                self.remove_idx(idx);
                None
            }
        }
    }
}

} // verus!

#[cfg(verus_keep_ghost)]
verus! {

pub ghost struct DrmGemModel {
    pub objs: Map<u64, GemMeta>,
    pub mmap_alloc: GemMmapAlloc,
    pub handles: Map<(u32, u32), u64>,
    pub handle_owners: Map<u64, Set<(u32, u32)>>,
    pub flinks: Map<u32, u64>,
    pub obj_flink: Map<u64, u32>,
    pub prime_fds: Map<i32, u64>,
    pub prime_owners: Map<u64, Set<i32>>,
    pub refs: Map<u64, nat>,
}

pub open spec fn drm_gem_inv(m: DrmGemModel) -> bool {
    m.mmap_alloc.wf()
        && (forall|id: u64| #[trigger] m.objs.contains_key(id) ==> (
            m.objs[id].wf()
            && m.objs[id].obj_id == id
            && m.objs[id].mmap_offset + m.objs[id].size < m.mmap_alloc.next_off
        ))
        && (forall|a: u64, b: u64|
            (#[trigger] m.objs.contains_key(a)) && (#[trigger] m.objs.contains_key(b)) && a != b ==>
            m.objs[a].mmap_offset + m.objs[a].size <= m.objs[b].mmap_offset
                || m.objs[b].mmap_offset + m.objs[b].size <= m.objs[a].mmap_offset)
        && (forall|k: (u32, u32)| #[trigger] m.handles.contains_key(k) ==> (
            k.1 >= 1u32
            && m.objs.contains_key(m.handles[k])
            && m.handle_owners.contains_key(m.handles[k])
            && m.handle_owners[m.handles[k]].contains(k)
        ))
        && (forall|id: u64| #[trigger] m.objs.contains_key(id) ==> (
            m.handle_owners.contains_key(id)
            && m.handle_owners[id].finite()
        ))
        && (forall|id: u64, k: (u32, u32)|
            m.handle_owners.contains_key(id) && (#[trigger] m.handle_owners[id].contains(k)) ==>
            m.objs.contains_key(id) && m.handles.contains_key(k) && m.handles[k] == id)
        && (forall|f: u32| #[trigger] m.flinks.contains_key(f) ==> (
            f >= 1u32
            && m.objs.contains_key(m.flinks[f])
            && m.obj_flink.contains_key(m.flinks[f])
            && m.obj_flink[m.flinks[f]] == f
        ))
        && (forall|id: u64| #[trigger] m.obj_flink.contains_key(id) ==> (
            m.objs.contains_key(id)
            && m.flinks.contains_key(m.obj_flink[id])
            && m.flinks[m.obj_flink[id]] == id
        ))
        && (forall|fd: i32| #[trigger] m.prime_fds.contains_key(fd) ==> (
            fd >= 0i32
            && m.objs.contains_key(m.prime_fds[fd])
            && m.prime_owners.contains_key(m.prime_fds[fd])
            && m.prime_owners[m.prime_fds[fd]].contains(fd)
        ))
        && (forall|id: u64| #[trigger] m.objs.contains_key(id) ==> (
            m.prime_owners.contains_key(id)
            && m.prime_owners[id].finite()
        ))
        && (forall|id: u64, fd: i32|
            m.prime_owners.contains_key(id) && (#[trigger] m.prime_owners[id].contains(fd)) ==>
            m.objs.contains_key(id) && m.prime_fds.contains_key(fd) && m.prime_fds[fd] == id)
        && (forall|id: u64| #[trigger] m.objs.contains_key(id) <==> #[trigger] m.refs.contains_key(id))
        && (forall|id: u64| #[trigger] m.refs.contains_key(id) ==> (
            m.refs[id] >= 1nat
            && m.refs[id] == m.handle_owners[id].len() + m.prime_owners[id].len()
        ))
}

pub open spec fn drm_gem_empty() -> DrmGemModel {
    DrmGemModel {
        objs: Map::empty(),
        mmap_alloc: GemMmapAlloc { next_off: MMAP_OFF_BASE },
        handles: Map::empty(),
        handle_owners: Map::empty(),
        flinks: Map::empty(),
        obj_flink: Map::empty(),
        prime_fds: Map::empty(),
        prime_owners: Map::empty(),
        refs: Map::empty(),
    }
}

pub open spec fn drm_gem_create_step(
    m: DrmGemModel,
    cid: u32,
    h: u32,
    meta: GemMeta,
    next_alloc: GemMmapAlloc,
) -> DrmGemModel {
    let id = meta.obj_id;
    let ho = Set::<(u32, u32)>::empty().insert((cid, h));
    let po = Set::<i32>::empty();
    DrmGemModel {
        objs: m.objs.insert(id, meta),
        mmap_alloc: next_alloc,
        handles: m.handles.insert((cid, h), id),
        handle_owners: m.handle_owners.insert(id, ho),
        flinks: m.flinks,
        obj_flink: m.obj_flink,
        prime_fds: m.prime_fds,
        prime_owners: m.prime_owners.insert(id, po),
        refs: m.refs.insert(id, 1nat),
    }
}

pub open spec fn drm_gem_flink_step(m: DrmGemModel, id: u64, flink: u32) -> DrmGemModel {
    if m.obj_flink.contains_key(id) {
        m
    } else {
        DrmGemModel {
            objs: m.objs,
            mmap_alloc: m.mmap_alloc,
            handles: m.handles,
            handle_owners: m.handle_owners,
            flinks: m.flinks.insert(flink, id),
            obj_flink: m.obj_flink.insert(id, flink),
            prime_fds: m.prime_fds,
            prime_owners: m.prime_owners,
            refs: m.refs,
        }
    }
}

pub open spec fn drm_gem_add_handle_step(m: DrmGemModel, cid: u32, h: u32, id: u64) -> DrmGemModel {
    let ho = m.handle_owners[id].insert((cid, h));
    DrmGemModel {
        objs: m.objs,
        mmap_alloc: m.mmap_alloc,
        handles: m.handles.insert((cid, h), id),
        handle_owners: m.handle_owners.insert(id, ho),
        flinks: m.flinks,
        obj_flink: m.obj_flink,
        prime_fds: m.prime_fds,
        prime_owners: m.prime_owners,
        refs: m.refs.insert(id, m.refs[id] + 1nat),
    }
}

pub open spec fn drm_gem_export_prime_step(m: DrmGemModel, id: u64, fd: i32) -> DrmGemModel {
    let po = m.prime_owners[id].insert(fd);
    DrmGemModel {
        objs: m.objs,
        mmap_alloc: m.mmap_alloc,
        handles: m.handles,
        handle_owners: m.handle_owners,
        flinks: m.flinks,
        obj_flink: m.obj_flink,
        prime_fds: m.prime_fds.insert(fd, id),
        prime_owners: m.prime_owners.insert(id, po),
        refs: m.refs.insert(id, m.refs[id] + 1nat),
    }
}

pub open spec fn drm_gem_gc_obj(
    objs: Map<u64, GemMeta>,
    handle_owners: Map<u64, Set<(u32, u32)>>,
    flinks: Map<u32, u64>,
    obj_flink: Map<u64, u32>,
    prime_owners: Map<u64, Set<i32>>,
    refs: Map<u64, nat>,
    handles: Map<(u32, u32), u64>,
    mmap_alloc: GemMmapAlloc,
    prime_fds: Map<i32, u64>,
    id: u64,
) -> DrmGemModel {
    if refs[id] == 0nat {
        let fl = if obj_flink.contains_key(id) { flinks.remove(obj_flink[id]) } else { flinks };
        let ofl = obj_flink.remove(id);
        DrmGemModel {
            objs: objs.remove(id),
            mmap_alloc,
            handles,
            handle_owners: handle_owners.remove(id),
            flinks: fl,
            obj_flink: ofl,
            prime_fds,
            prime_owners: prime_owners.remove(id),
            refs: refs.remove(id),
        }
    } else {
        DrmGemModel {
            objs,
            mmap_alloc,
            handles,
            handle_owners,
            flinks,
            obj_flink,
            prime_fds,
            prime_owners,
            refs,
        }
    }
}

/// GEM_CHANGE_HANDLE: the object is known by `h2` instead of `h`.
pub open spec fn drm_gem_change_handle_step(m: DrmGemModel, cid: u32, h: u32, h2: u32) -> DrmGemModel {
    let id = m.handles[(cid, h)];
    DrmGemModel {
        handles: m.handles.remove((cid, h)).insert((cid, h2), id),
        handle_owners: m.handle_owners.insert(id, m.handle_owners[id].remove((cid, h)).insert((cid, h2))),
        ..m
    }
}

pub open spec fn drm_gem_close_handle_step(m: DrmGemModel, cid: u32, h: u32) -> DrmGemModel {
    let id = m.handles[(cid, h)];
    let ho = m.handle_owners[id].remove((cid, h));
    let refs2 = m.refs.insert(id, (m.refs[id] - 1nat) as nat);
    drm_gem_gc_obj(
        m.objs,
        m.handle_owners.insert(id, ho),
        m.flinks,
        m.obj_flink,
        m.prime_owners,
        refs2,
        m.handles.remove((cid, h)),
        m.mmap_alloc,
        m.prime_fds,
        id,
    )
}

pub open spec fn drm_gem_close_prime_step(m: DrmGemModel, fd: i32) -> DrmGemModel {
    let id = m.prime_fds[fd];
    let po = m.prime_owners[id].remove(fd);
    let refs2 = m.refs.insert(id, (m.refs[id] - 1nat) as nat);
    drm_gem_gc_obj(
        m.objs,
        m.handle_owners,
        m.flinks,
        m.obj_flink,
        m.prime_owners.insert(id, po),
        refs2,
        m.handles,
        m.mmap_alloc,
        m.prime_fds.remove(fd),
        id,
    )
}

/// The handles the model gives client `cid`: what that client's
/// GemHandleTable holds, as GemHandleTable::seq_handle_map views it.
pub open spec fn drm_gem_client_handles(m: DrmGemModel, cid: u32) -> Map<(u32, u32), u64> {
    Map::new(m.handles.dom().filter(|k: (u32, u32)| k.0 == cid), |k: (u32, u32)| m.handles[k])
}

/// Exec-to-model link for handles. GEM_CREATE (drm_gem_create_step), and
/// GEM_OPEN and PRIME_FD_TO_HANDLE (drm_gem_add_handle_step), go through
/// GemHandleTable::insert_new, whose ensures say the table's view gains
/// exactly (cid, h) -> id; GEM_CLOSE (drm_gem_close_handle_step) goes through
/// remove_handle, whose ensures say the view loses exactly (cid, h). So if a
/// client's table view equals the model's handles for that client before an
/// operation, it equals them after the matching step, and no other client's
/// handles change. GEM_CHANGE_HANDLE (drm_gem_change_handle_step) goes through
/// change_handle in the same way, keeps the model's invariant and changes no
/// object's reference count.
pub proof fn theorem_handle_table_refines_model(
    m: DrmGemModel,
    cid: u32,
    h: u32,
    id: u64,
    meta: GemMeta,
    na: GemMmapAlloc,
    view: Map<(u32, u32), u64>,
    c: u32,
    h2: u32,
)
    requires
        drm_gem_client_handles(m, cid) == view,
    ensures
        view.contains_key((cid, h)) ==> drm_gem_client_handles(drm_gem_change_handle_step(m, cid, h, h2), cid)
            == view.remove((cid, h)).insert((cid, h2), view[(cid, h)]),
        c != cid ==> drm_gem_client_handles(drm_gem_change_handle_step(m, cid, h, h2), c) == drm_gem_client_handles(m, c),
        (drm_gem_inv(m) && view.contains_key((cid, h)) && !view.contains_key((cid, h2)) && h2 >= 1u32) ==> (
            drm_gem_inv(drm_gem_change_handle_step(m, cid, h, h2))
            && drm_gem_change_handle_step(m, cid, h, h2).refs == m.refs
        ),
        drm_gem_client_handles(drm_gem_add_handle_step(m, cid, h, id), cid) == view.insert((cid, h), id),
        drm_gem_client_handles(drm_gem_create_step(m, cid, h, meta, na), cid) == view.insert((cid, h), meta.obj_id),
        drm_gem_client_handles(drm_gem_close_handle_step(m, cid, h), cid) == view.remove((cid, h)),
        c != cid ==> drm_gem_client_handles(drm_gem_add_handle_step(m, cid, h, id), c) == drm_gem_client_handles(m, c),
        c != cid ==> drm_gem_client_handles(drm_gem_create_step(m, cid, h, meta, na), c) == drm_gem_client_handles(m, c),
        c != cid ==> drm_gem_client_handles(drm_gem_close_handle_step(m, cid, h), c) == drm_gem_client_handles(m, c),
{
    let ma = drm_gem_add_handle_step(m, cid, h, id);
    let mc = drm_gem_create_step(m, cid, h, meta, na);
    let mx = drm_gem_close_handle_step(m, cid, h);
    assert(ma.handles == m.handles.insert((cid, h), id));
    assert(mc.handles == m.handles.insert((cid, h), meta.obj_id));
    assert(mx.handles == m.handles.remove((cid, h)));
    assert(drm_gem_client_handles(ma, cid) =~= view.insert((cid, h), id));
    assert(drm_gem_client_handles(mc, cid) =~= view.insert((cid, h), meta.obj_id));
    assert(drm_gem_client_handles(mx, cid) =~= view.remove((cid, h)));
    let mh = drm_gem_change_handle_step(m, cid, h, h2);
    assert(view.contains_key((cid, h)) ==> m.handles.contains_key((cid, h)) && view[(cid, h)] == m.handles[(cid, h)]);
    if view.contains_key((cid, h)) {
        assert(drm_gem_client_handles(mh, cid) =~= view.remove((cid, h)).insert((cid, h2), view[(cid, h)]));
    }
    if c != cid {
        assert(drm_gem_client_handles(mh, c) =~= drm_gem_client_handles(m, c));
    }
    if drm_gem_inv(m) && view.contains_key((cid, h)) && !view.contains_key((cid, h2)) && h2 >= 1u32 {
        theorem_drm_gem_change_handle(m, cid, h, h2);
    }
    if c != cid {
        assert(drm_gem_client_handles(ma, c) =~= drm_gem_client_handles(m, c));
        assert(drm_gem_client_handles(mc, c) =~= drm_gem_client_handles(m, c));
        assert(drm_gem_client_handles(mx, c) =~= drm_gem_client_handles(m, c));
    }
}

/// Exec-to-model link for flinks. GEM_FLINK (drm_gem_flink_step) goes
/// through DrmFlinkTable::assign_or_get: an object that has a flink keeps it
/// and the table is unchanged, as the step leaves the model unchanged; else
/// both views gain the new pair, as the step adds it. When the last reference
/// to an object goes (drm_gem_gc_obj with refs 0), GemObj::drop_inner calls
/// remove_by_flink with the object's flink, which removes that flink and that
/// object from the views, as gc removes them from flinks and obj_flink.
pub proof fn theorem_flink_table_refines_model(
    m: DrmGemModel,
    id: u64,
    f: u32,
    fl: Map<u32, u64>,
    ofl: Map<u64, u32>,
    refs: Map<u64, nat>,
)
    requires
        m.flinks == fl,
        m.obj_flink == ofl,
        refs.contains_key(id) && refs[id] == 0nat,
    ensures
        ofl.contains_key(id) ==> drm_gem_flink_step(m, id, f) == m,
        !ofl.contains_key(id) ==> (
            drm_gem_flink_step(m, id, f).flinks == fl.insert(f, id)
            && drm_gem_flink_step(m, id, f).obj_flink == ofl.insert(id, f)
        ),
        ({
            let g = drm_gem_gc_obj(m.objs, m.handle_owners, fl, ofl, m.prime_owners, refs, m.handles,
                m.mmap_alloc, m.prime_fds, id);
            &&& g.obj_flink == ofl.remove(id)
            &&& (ofl.contains_key(id) ==> g.flinks == fl.remove(ofl[id]))
            &&& (!ofl.contains_key(id) ==> g.flinks == fl)
        }),
{
}

pub proof fn theorem_drm_gem_empty_wf()
    ensures
        drm_gem_inv(drm_gem_empty()),
{
}

pub proof fn theorem_drm_gem_create(
    m: DrmGemModel,
    cid: u32,
    h: u32,
    meta: GemMeta,
    next_alloc: GemMmapAlloc,
)
    requires
        drm_gem_inv(m),
        h >= 1u32,
        !m.handles.contains_key((cid, h)),
        !m.objs.contains_key(meta.obj_id),
        meta.wf(),
        next_alloc.wf(),
        meta.mmap_offset == m.mmap_alloc.next_off,
        meta.mmap_offset + meta.size + DRM_PAGE == next_alloc.next_off,
    ensures
        ({
            let m2 = drm_gem_create_step(m, cid, h, meta, next_alloc);
            drm_gem_inv(m2)
                && m2.objs.contains_key(meta.obj_id)
                && m2.refs[meta.obj_id] == 1nat
                && m2.handles[(cid, h)] == meta.obj_id
        }),
{
    let m2 = drm_gem_create_step(m, cid, h, meta, next_alloc);
    assert forall|a: u64, b: u64|
        m2.objs.contains_key(a) && m2.objs.contains_key(b) && a != b implies
        m2.objs[a].mmap_offset + m2.objs[a].size <= m2.objs[b].mmap_offset
            || m2.objs[b].mmap_offset + m2.objs[b].size <= m2.objs[a].mmap_offset
    by {
        if a == meta.obj_id {
            assert(m.objs.contains_key(b));
            assert(m.objs[b].mmap_offset + m.objs[b].size < m.mmap_alloc.next_off);
        } else if b == meta.obj_id {
            assert(m.objs.contains_key(a));
            assert(m.objs[a].mmap_offset + m.objs[a].size < m.mmap_alloc.next_off);
        }
    };
}

pub proof fn theorem_drm_gem_flink(m: DrmGemModel, id: u64, flink: u32)
    requires
        drm_gem_inv(m),
        m.objs.contains_key(id),
        flink >= 1u32,
        !m.flinks.contains_key(flink),
    ensures
        ({
            let m2 = drm_gem_flink_step(m, id, flink);
            drm_gem_inv(m2)
                && m2.obj_flink.contains_key(id)
                && m2.flinks.contains_key(m2.obj_flink[id])
                && m2.flinks[m2.obj_flink[id]] == id
                && (m.obj_flink.contains_key(id) ==> m2.obj_flink[id] == m.obj_flink[id])
        }),
{
}

pub proof fn theorem_drm_gem_change_handle(m: DrmGemModel, cid: u32, h: u32, h2: u32)
    requires
        drm_gem_inv(m),
        h2 >= 1u32,
        m.handles.contains_key((cid, h)),
        !m.handles.contains_key((cid, h2)),
    ensures
        drm_gem_inv(drm_gem_change_handle_step(m, cid, h, h2)),
{
    let m2 = drm_gem_change_handle_step(m, cid, h, h2);
    let id = m.handles[(cid, h)];
    let ho = m.handle_owners[id];
    assert(ho.contains((cid, h)));
    assert(!ho.contains((cid, h2))) by {
        if ho.contains((cid, h2)) {
            assert(m.handles.contains_key((cid, h2)));
        }
    };
    let ho2 = ho.remove((cid, h)).insert((cid, h2));
    assert(m2.handle_owners[id] == ho2);
    assert(ho2.len() == ho.len());
    assert forall|k: (u32, u32)| #[trigger] m2.handles.contains_key(k) implies (
        k.1 >= 1u32
        && m2.objs.contains_key(m2.handles[k])
        && m2.handle_owners.contains_key(m2.handles[k])
        && m2.handle_owners[m2.handles[k]].contains(k)
    ) by {
        if k != (cid, h2) {
            assert(m.handles.contains_key(k));
        }
    };
    assert forall|oid: u64, k: (u32, u32)|
        m2.handle_owners.contains_key(oid) && (#[trigger] m2.handle_owners[oid].contains(k)) implies
        m2.objs.contains_key(oid) && m2.handles.contains_key(k) && m2.handles[k] == oid
    by {
        if !(oid == id && k == (cid, h2)) {
            assert(m.handle_owners[oid].contains(k));
        }
    };
    assert forall|oid: u64| #[trigger] m2.refs.contains_key(oid) implies (
        m2.refs[oid] >= 1nat
        && m2.refs[oid] == m2.handle_owners[oid].len() + m2.prime_owners[oid].len()
    ) by {
        assert(m.refs.contains_key(oid));
    };
}

pub proof fn theorem_drm_gem_add_handle(m: DrmGemModel, cid: u32, h: u32, id: u64)
    requires
        drm_gem_inv(m),
        h >= 1u32,
        m.objs.contains_key(id),
        !m.handles.contains_key((cid, h)),
    ensures
        ({
            let m2 = drm_gem_add_handle_step(m, cid, h, id);
            drm_gem_inv(m2)
                && m2.handles[(cid, h)] == id
                && m2.refs[id] == m.refs[id] + 1nat
                && m2.objs[id].wf()
        }),
{
    let m2 = drm_gem_add_handle_step(m, cid, h, id);
    let ho = m.handle_owners[id];
    assert(m.refs.contains_key(id));
    assert(m.handle_owners.contains_key(id));
    assert(m.prime_owners.contains_key(id));
    assert(m.refs[id] == ho.len() + m.prime_owners[id].len());
    assert(!ho.contains((cid, h))) by {
        if ho.contains((cid, h)) {
            assert(m.handles.contains_key((cid, h)));
        }
    };
    assert(ho.insert((cid, h)).len() == ho.len() + 1nat);
    assert(m2.handle_owners[id] == ho.insert((cid, h)));
    assert(m2.prime_owners[id] == m.prime_owners[id]);
    assert(m2.objs[id].wf());
    assert(m2.refs[id] == m.refs[id] + 1nat);
    assert(m2.refs[id] == m2.handle_owners[id].len() + m2.prime_owners[id].len());
    assert forall|k: (u32, u32)| #[trigger] m2.handles.contains_key(k) implies (
        k.1 >= 1u32
        && m2.objs.contains_key(m2.handles[k])
        && m2.handle_owners.contains_key(m2.handles[k])
        && m2.handle_owners[m2.handles[k]].contains(k)
    ) by {
        if k != (cid, h) {
            assert(m.handles.contains_key(k));
        }
    };
    assert forall|oid: u64, k: (u32, u32)|
        m2.handle_owners.contains_key(oid) && (#[trigger] m2.handle_owners[oid].contains(k)) implies
        m2.objs.contains_key(oid) && m2.handles.contains_key(k) && m2.handles[k] == oid
    by {
        if oid == id {
            if k != (cid, h) {
                assert(m.handle_owners[id].contains(k));
            }
        } else {
            assert(m.handle_owners.contains_key(oid));
            assert(m.handle_owners[oid].contains(k));
        }
    };
    assert forall|oid: u64| #[trigger] m2.refs.contains_key(oid) implies (
        m2.refs[oid] >= 1nat
        && m2.refs[oid] == m2.handle_owners[oid].len() + m2.prime_owners[oid].len()
    ) by {
        if oid != id {
            assert(m.refs.contains_key(oid));
        }
    };
}

pub proof fn theorem_drm_gem_export_prime(m: DrmGemModel, id: u64, fd: i32)
    requires
        drm_gem_inv(m),
        fd >= 0i32,
        m.objs.contains_key(id),
        !m.prime_fds.contains_key(fd),
    ensures
        ({
            let m2 = drm_gem_export_prime_step(m, id, fd);
            drm_gem_inv(m2)
                && m2.prime_fds[fd] == id
                && m2.refs[id] == m.refs[id] + 1nat
        }),
{
    let m2 = drm_gem_export_prime_step(m, id, fd);
    let po = m.prime_owners[id];
    assert(m.refs.contains_key(id));
    assert(m.handle_owners.contains_key(id));
    assert(m.prime_owners.contains_key(id));
    assert(m.refs[id] == m.handle_owners[id].len() + po.len());
    assert(!po.contains(fd)) by {
        if po.contains(fd) {
            assert(m.prime_fds.contains_key(fd));
        }
    };
    assert(po.insert(fd).len() == po.len() + 1nat);
    assert(m2.prime_owners[id] == po.insert(fd));
    assert(m2.handle_owners[id] == m.handle_owners[id]);
    assert(m2.refs[id] == m.refs[id] + 1nat);
    assert(m2.refs[id] == m2.handle_owners[id].len() + m2.prime_owners[id].len());
    assert forall|pfd: i32| #[trigger] m2.prime_fds.contains_key(pfd) implies (
        pfd >= 0i32
        && m2.objs.contains_key(m2.prime_fds[pfd])
        && m2.prime_owners.contains_key(m2.prime_fds[pfd])
        && m2.prime_owners[m2.prime_fds[pfd]].contains(pfd)
    ) by {
        if pfd != fd {
            assert(m.prime_fds.contains_key(pfd));
        }
    };
    assert forall|oid: u64, pfd: i32|
        m2.prime_owners.contains_key(oid) && (#[trigger] m2.prime_owners[oid].contains(pfd)) implies
        m2.objs.contains_key(oid) && m2.prime_fds.contains_key(pfd) && m2.prime_fds[pfd] == oid
    by {
        if oid == id {
            if pfd != fd {
                assert(m.prime_owners[id].contains(pfd));
            }
        } else {
            assert(m.prime_owners.contains_key(oid));
            assert(m.prime_owners[oid].contains(pfd));
        }
    };
    assert forall|oid: u64| #[trigger] m2.refs.contains_key(oid) implies (
        m2.refs[oid] >= 1nat
        && m2.refs[oid] == m2.handle_owners[oid].len() + m2.prime_owners[oid].len()
    ) by {
        if oid != id {
            assert(m.refs.contains_key(oid));
        }
    };
}

pub proof fn theorem_drm_gem_close_handle(m: DrmGemModel, cid: u32, h: u32)
    requires
        drm_gem_inv(m),
        m.handles.contains_key((cid, h)),
    ensures
        ({
            let id = m.handles[(cid, h)];
            let prev_refs = m.refs[id];
            let m2 = drm_gem_close_handle_step(m, cid, h);
            drm_gem_inv(m2)
                && prev_refs >= 1nat
                && !m2.handles.contains_key((cid, h))
                && (prev_refs == 1nat ==> !m2.objs.contains_key(id) && !m2.refs.contains_key(id) && !m2.obj_flink.contains_key(id))
                && (prev_refs > 1nat ==> m2.objs.contains_key(id) && m2.refs[id] == prev_refs - 1nat)
        }),
{
    let id = m.handles[(cid, h)];
    assert(m.objs.contains_key(id));
    assert(m.refs.contains_key(id));
    assert(m.handle_owners.contains_key(id));
    assert(m.prime_owners.contains_key(id));
    let prev_refs = m.refs[id];
    let ho = m.handle_owners[id];
    let ho2 = ho.remove((cid, h));
    assert(ho.contains((cid, h)));
    assert(ho.len() >= 1nat);
    assert(ho2.len() == ho.len() - 1nat);
    assert(prev_refs == ho.len() + m.prime_owners[id].len());
    let m2 = drm_gem_close_handle_step(m, cid, h);
    if prev_refs == 1nat {
        assert(ho.len() == 1nat);
        assert(ho2.len() == 0nat);
        assert(m.prime_owners[id].len() == 0nat);
        assert forall|k: (u32, u32)| !(#[trigger] ho2.contains(k)) by {
            if ho2.contains(k) {
                assert(ho2.remove(k).len() + 1nat == ho2.len());
            }
        };
        assert forall|pfd: i32| !(#[trigger] m.prime_owners[id].contains(pfd)) by {
            if m.prime_owners[id].contains(pfd) {
                assert(m.prime_owners[id].remove(pfd).len() + 1nat == m.prime_owners[id].len());
            }
        };
        assert forall|k: (u32, u32)| #[trigger] m2.handles.contains_key(k) implies (
            k.1 >= 1u32
            && m2.objs.contains_key(m2.handles[k])
            && m2.handle_owners.contains_key(m2.handles[k])
            && m2.handle_owners[m2.handles[k]].contains(k)
        ) by {
            assert(m.handles.contains_key(k));
            let target = m.handles[k];
            if target == id {
                assert(ho.contains(k));
                assert(ho2.contains(k));
            }
        };
        assert forall|pfd: i32| #[trigger] m2.prime_fds.contains_key(pfd) implies (
            pfd >= 0i32
            && m2.objs.contains_key(m2.prime_fds[pfd])
            && m2.prime_owners.contains_key(m2.prime_fds[pfd])
            && m2.prime_owners[m2.prime_fds[pfd]].contains(pfd)
        ) by {
            assert(m.prime_fds.contains_key(pfd));
            if m.prime_fds[pfd] == id {
                assert(m.prime_owners[id].contains(pfd));
            }
        };
        assert forall|f: u32| #[trigger] m2.flinks.contains_key(f) implies (
            f >= 1u32
            && m2.objs.contains_key(m2.flinks[f])
            && m2.obj_flink.contains_key(m2.flinks[f])
            && m2.obj_flink[m2.flinks[f]] == f
        ) by {
            assert(m.flinks.contains_key(f));
            if m.flinks[f] == id {
                assert(m.obj_flink.contains_key(id));
                assert(m.obj_flink[id] == f);
            }
        };
        assert forall|oid: u64| #[trigger] m2.obj_flink.contains_key(oid) implies (
            m2.objs.contains_key(oid)
            && m2.flinks.contains_key(m2.obj_flink[oid])
            && m2.flinks[m2.obj_flink[oid]] == oid
        ) by {
            assert(m.obj_flink.contains_key(oid));
            assert(oid != id);
            if m.obj_flink.contains_key(id) && m.obj_flink[oid] == m.obj_flink[id] {
                assert(m.flinks[m.obj_flink[oid]] == oid);
                assert(m.flinks[m.obj_flink[id]] == id);
            }
        };
    } else {
        assert(m2.handle_owners[id] == ho2);
        assert(m2.prime_owners[id] == m.prime_owners[id]);
        assert(m2.refs[id] == ho2.len() + m2.prime_owners[id].len());
        assert forall|k: (u32, u32)| #[trigger] m2.handles.contains_key(k) implies (
            k.1 >= 1u32
            && m2.objs.contains_key(m2.handles[k])
            && m2.handle_owners.contains_key(m2.handles[k])
            && m2.handle_owners[m2.handles[k]].contains(k)
        ) by {
            assert(m.handles.contains_key(k));
            if m.handles[k] == id {
                assert(ho.contains(k));
                assert(ho2.contains(k));
            }
        };
        assert forall|oid: u64, k: (u32, u32)|
            m2.handle_owners.contains_key(oid) && (#[trigger] m2.handle_owners[oid].contains(k)) implies
            m2.objs.contains_key(oid) && m2.handles.contains_key(k) && m2.handles[k] == oid
        by {
            assert(m.handle_owners.contains_key(oid));
            assert(m.handle_owners[oid].contains(k));
        };
    }
}

pub proof fn theorem_drm_gem_close_prime(m: DrmGemModel, fd: i32)
    requires
        drm_gem_inv(m),
        m.prime_fds.contains_key(fd),
    ensures
        ({
            let id = m.prime_fds[fd];
            let prev_refs = m.refs[id];
            let m2 = drm_gem_close_prime_step(m, fd);
            drm_gem_inv(m2)
                && prev_refs >= 1nat
                && !m2.prime_fds.contains_key(fd)
                && (prev_refs == 1nat ==> !m2.objs.contains_key(id) && !m2.refs.contains_key(id) && !m2.obj_flink.contains_key(id))
                && (prev_refs > 1nat ==> m2.objs.contains_key(id) && m2.refs[id] == prev_refs - 1nat)
        }),
{
    let id = m.prime_fds[fd];
    assert(m.objs.contains_key(id));
    assert(m.refs.contains_key(id));
    assert(m.handle_owners.contains_key(id));
    assert(m.prime_owners.contains_key(id));
    let prev_refs = m.refs[id];
    let po = m.prime_owners[id];
    let po2 = po.remove(fd);
    assert(po.contains(fd));
    assert(po.len() >= 1nat);
    assert(po2.len() == po.len() - 1nat);
    assert(prev_refs == m.handle_owners[id].len() + po.len());
    let m2 = drm_gem_close_prime_step(m, fd);
    if prev_refs == 1nat {
        assert(po.len() == 1nat);
        assert(po2.len() == 0nat);
        assert(m.handle_owners[id].len() == 0nat);
        assert forall|pfd: i32| !(#[trigger] po2.contains(pfd)) by {
            if po2.contains(pfd) {
                assert(po2.remove(pfd).len() + 1nat == po2.len());
            }
        };
        assert forall|k: (u32, u32)| !(#[trigger] m.handle_owners[id].contains(k)) by {
            if m.handle_owners[id].contains(k) {
                assert(m.handle_owners[id].remove(k).len() + 1nat == m.handle_owners[id].len());
            }
        };
        assert forall|k: (u32, u32)| #[trigger] m2.handles.contains_key(k) implies (
            k.1 >= 1u32
            && m2.objs.contains_key(m2.handles[k])
            && m2.handle_owners.contains_key(m2.handles[k])
            && m2.handle_owners[m2.handles[k]].contains(k)
        ) by {
            assert(m.handles.contains_key(k));
            if m.handles[k] == id {
                assert(m.handle_owners[id].contains(k));
            }
        };
        assert forall|pfd: i32| #[trigger] m2.prime_fds.contains_key(pfd) implies (
            pfd >= 0i32
            && m2.objs.contains_key(m2.prime_fds[pfd])
            && m2.prime_owners.contains_key(m2.prime_fds[pfd])
            && m2.prime_owners[m2.prime_fds[pfd]].contains(pfd)
        ) by {
            assert(m.prime_fds.contains_key(pfd));
            if m.prime_fds[pfd] == id {
                assert(po.contains(pfd));
                assert(po2.contains(pfd));
            }
        };
        assert forall|f: u32| #[trigger] m2.flinks.contains_key(f) implies (
            f >= 1u32
            && m2.objs.contains_key(m2.flinks[f])
            && m2.obj_flink.contains_key(m2.flinks[f])
            && m2.obj_flink[m2.flinks[f]] == f
        ) by {
            assert(m.flinks.contains_key(f));
            if m.flinks[f] == id {
                assert(m.obj_flink.contains_key(id));
                assert(m.obj_flink[id] == f);
            }
        };
        assert forall|oid: u64| #[trigger] m2.obj_flink.contains_key(oid) implies (
            m2.objs.contains_key(oid)
            && m2.flinks.contains_key(m2.obj_flink[oid])
            && m2.flinks[m2.obj_flink[oid]] == oid
        ) by {
            assert(m.obj_flink.contains_key(oid));
            assert(oid != id);
            if m.obj_flink.contains_key(id) && m.obj_flink[oid] == m.obj_flink[id] {
                assert(m.flinks[m.obj_flink[oid]] == oid);
                assert(m.flinks[m.obj_flink[id]] == id);
            }
        };
    } else {
        assert(m2.prime_owners[id] == po2);
        assert(m2.handle_owners[id] == m.handle_owners[id]);
        assert(m2.refs[id] == m2.handle_owners[id].len() + po2.len());
        assert forall|pfd: i32| #[trigger] m2.prime_fds.contains_key(pfd) implies (
            pfd >= 0i32
            && m2.objs.contains_key(m2.prime_fds[pfd])
            && m2.prime_owners.contains_key(m2.prime_fds[pfd])
            && m2.prime_owners[m2.prime_fds[pfd]].contains(pfd)
        ) by {
            assert(m.prime_fds.contains_key(pfd));
            if m.prime_fds[pfd] == id {
                assert(po.contains(pfd));
                assert(po2.contains(pfd));
            }
        };
        assert forall|oid: u64, pfd: i32|
            m2.prime_owners.contains_key(oid) && (#[trigger] m2.prime_owners[oid].contains(pfd)) implies
            m2.objs.contains_key(oid) && m2.prime_fds.contains_key(pfd) && m2.prime_fds[pfd] == oid
        by {
            assert(m.prime_owners.contains_key(oid));
            assert(m.prime_owners[oid].contains(pfd));
        };
    }
}

/// Named Exit Theorem `DrmGem`: proves page-aligned mmap bounds & disjointness,
/// `handle` / `flink` / `prime_fd` bijective consistency, refcount safety without underflow
/// or premature/double free, and leak-free lifetime release across create -> flink -> open ->
/// PRIME export/import -> multi-client handle close -> prime fd close.
pub proof fn theorem_drm_gem(
    cid1: u32,
    cid2: u32,
    h1: u32,
    h2: u32,
    h2_prime: u32,
    flink: u32,
    prime_fd: i32,
    meta: GemMeta,
    next_alloc: GemMmapAlloc,
)
    requires
        h1 >= 1u32 && h2 >= 1u32 && h2_prime >= 1u32,
        (cid1, h1) != (cid2, h2),
        (cid1, h1) != (cid2, h2_prime),
        (cid2, h2) != (cid2, h2_prime),
        flink >= 1u32,
        prime_fd >= 0i32,
        meta.wf(),
        next_alloc.wf(),
        meta.mmap_offset == MMAP_OFF_BASE,
        meta.mmap_offset + meta.size + DRM_PAGE == next_alloc.next_off,
    ensures
        ({
            let m0 = drm_gem_empty();
            let m1 = drm_gem_create_step(m0, cid1, h1, meta, next_alloc);
            let m2 = drm_gem_flink_step(m1, meta.obj_id, flink);
            let m3 = drm_gem_add_handle_step(m2, cid2, h2, meta.obj_id);
            let m4 = drm_gem_export_prime_step(m3, meta.obj_id, prime_fd);
            let m5 = drm_gem_add_handle_step(m4, cid2, h2_prime, meta.obj_id);
            let m6 = drm_gem_close_handle_step(m5, cid1, h1);
            let m7 = drm_gem_close_handle_step(m6, cid2, h2);
            let m8 = drm_gem_close_handle_step(m7, cid2, h2_prime);
            let m9 = drm_gem_close_prime_step(m8, prime_fd);
            drm_gem_inv(m0)
                && drm_gem_inv(m1) && m1.refs[meta.obj_id] == 1nat
                && drm_gem_inv(m2) && m2.flinks[flink] == meta.obj_id && m2.obj_flink[meta.obj_id] == flink
                && drm_gem_inv(m3) && m3.refs[meta.obj_id] == 2nat
                && drm_gem_inv(m4) && m4.refs[meta.obj_id] == 3nat
                && drm_gem_inv(m5) && m5.refs[meta.obj_id] == 4nat
                && drm_gem_inv(m6) && m6.objs.contains_key(meta.obj_id) && m6.refs[meta.obj_id] == 3nat
                && drm_gem_inv(m7) && m7.objs.contains_key(meta.obj_id) && m7.refs[meta.obj_id] == 2nat
                && drm_gem_inv(m8) && m8.objs.contains_key(meta.obj_id) && m8.refs[meta.obj_id] == 1nat
                && drm_gem_inv(m9)
                && !m9.objs.contains_key(meta.obj_id)
                && !m9.refs.contains_key(meta.obj_id)
                && !m9.flinks.contains_key(flink)
                && m9.handles == Map::<(u32, u32), u64>::empty()
                && m9.prime_fds == Map::<i32, u64>::empty()
        }),
{
    let m0 = drm_gem_empty();
    theorem_drm_gem_empty_wf();
    let m1 = drm_gem_create_step(m0, cid1, h1, meta, next_alloc);
    theorem_drm_gem_create(m0, cid1, h1, meta, next_alloc);
    let m2 = drm_gem_flink_step(m1, meta.obj_id, flink);
    theorem_drm_gem_flink(m1, meta.obj_id, flink);
    let m3 = drm_gem_add_handle_step(m2, cid2, h2, meta.obj_id);
    theorem_drm_gem_add_handle(m2, cid2, h2, meta.obj_id);
    let m4 = drm_gem_export_prime_step(m3, meta.obj_id, prime_fd);
    theorem_drm_gem_export_prime(m3, meta.obj_id, prime_fd);
    let m5 = drm_gem_add_handle_step(m4, cid2, h2_prime, meta.obj_id);
    theorem_drm_gem_add_handle(m4, cid2, h2_prime, meta.obj_id);
    let m6 = drm_gem_close_handle_step(m5, cid1, h1);
    theorem_drm_gem_close_handle(m5, cid1, h1);
    let m7 = drm_gem_close_handle_step(m6, cid2, h2);
    theorem_drm_gem_close_handle(m6, cid2, h2);
    let m8 = drm_gem_close_handle_step(m7, cid2, h2_prime);
    theorem_drm_gem_close_handle(m7, cid2, h2_prime);
    let m9 = drm_gem_close_prime_step(m8, prime_fd);
    theorem_drm_gem_close_prime(m8, prime_fd);
    assert(m9.handles =~= Map::empty());
    assert(m9.prime_fds =~= Map::empty());
}

} // verus!

verus! {

struct PendingVblank {
    deadline_ns: u64,
    seq: u32,
    crtc_id: u32,
    event_type: u32,
    user_data: u64,
    file: WeakShared<DrmFile>,
    fence: Option<Shared<DmaFence>>,
}

fn build_vblank_event_bytes(event_type: u32, user_data: u64, seq: u64, crtc_id: u32, ts_ns: u64) -> Vec<u8> {
    let mut ev = vfs::vops::vec_zeroed(32);
    w32(&mut ev, 0, event_type);
    w32(&mut ev, 4, 32);
    w64(&mut ev, 8, user_data);
    if event_type == 3 {
        w64(&mut ev, 16, ts_ns);
        w64(&mut ev, 24, seq);
    } else {
        w32(&mut ev, 16, (ts_ns / 1_000_000_000) as u32);
        w32(&mut ev, 20, ((ts_ns % 1_000_000_000) / 1000) as u32);
        w32(&mut ev, 24, seq as u32);
        w32(&mut ev, 28, crtc_id);
    }
    ev
}

fn drm_vblank_tick() {
    let now = crate::time::now_ns();
    let ready: Vec<PendingVblank> = {
        let mut q = PENDING_VBLANKS.lock_irqsave();
        let all = vfs::vops::mem_replace(&mut *q, Vec::new());
        let mut out = Vec::new();
        let mut keep = Vec::new();
        let mut rev = all;
        let mut tmp: Vec<PendingVblank> = Vec::new();
        while rev.len() > 0
            decreases rev@.len(),
        {
            if let Some(item) = rev.pop() {
                tmp.push(item);
            }
        }
        while tmp.len() > 0
            decreases tmp@.len(),
        {
            if let Some(item) = tmp.pop() {
                if item.deadline_ns <= now { out.push(item); } else { keep.push(item); }
            }
        }
        *q = keep;
        out
    };
    if ready.is_empty() { return; }
    let mut rrev = Vec::with_capacity(ready.len());
    let mut src = ready;
    while src.len() > 0
        decreases src@.len(),
    {
        if let Some(item) = src.pop() {
            rrev.push(item);
        }
    }
    while rrev.len() > 0
        decreases rrev@.len(),
    {
        if let Some(item) = rrev.pop() {
            if let Some(f) = item.fence {
                f.signal_with(0);
            }
            if item.event_type != 0 {
                if let Some(file) = item.file.upgrade() {
                    let ev = build_vblank_event_bytes(
                        item.event_type, item.user_data, item.seq as u64, item.crtc_id, now,
                    );
                    file.events.lock_irqsave().push_back(ev);
                    file.wq.wake_all();
                }
            }
        }
    }
    global_poll_hub().notify();
}

pub struct DrmConnectorSysfs {
    pub name: String,
    pub connected: bool,
    pub enabled: bool,
    pub dpms: &'static str,
    pub modes: Vec<(u32, u32)>,
    pub edid: Vec<u8>,
}

pub fn set_drm_uevent_hook(cb: &'static dyn DrmUeventHook) {
    *DRM_UEVENT_HOOK.lock_irqsave() = Some(cb);
}

pub fn drm_sysfs_snapshot() -> Vec<DrmConnectorSysfs> {
    let card = match CARD.lock_irqsave().clone() {
        Some(c) => c,
        None => return Vec::new(),
    };
    let kg = card.kms.lock_inv();
    let k = kg.borrow();
    let out_len = k.outputs.len();
    let mut out = Vec::with_capacity(out_len);
    let mut s: usize = 0;
    while s < out_len
        invariant
            0usize <= s <= out_len,
            out_len == k.outputs@.len(),
        decreases out_len - s,
    {
        let o = &k.outputs[s];
        let dpms = match o.conn_dpms {
            0 => "On",
            1 => "Standby",
            2 => "Suspend",
            _ => "Off",
        };
        let edid = if o.edid_blob != 0 {
            match k.blobs.get(&o.edid_blob) {
                Some(b) => b.clone(),
                None => Vec::new(),
            }
        } else {
            Vec::new()
        };
        let mut modes = Vec::new();
        if o.connected {
            let mut mi: usize = 0;
            while mi < o.modes.len()
                invariant
                    0usize <= mi <= o.modes@.len(),
                decreases o.modes@.len() - mi,
            {
                let m = &o.modes[mi];
                modes.push((m.hdisplay as u32, m.vdisplay as u32));
                mi += 1;
            }
        }
        let mut name = String::from("Virtual-");
        vfs::vops::push_dec_u64(&mut name, (s as u64) + 1);
        out.push(DrmConnectorSysfs {
            name,
            connected: o.connected,
            enabled: o.crtc_active != 0,
            dpms,
            modes,
            edid,
        });
        s += 1;
    }
    out
}

pub struct GemObj {
    pub meta: GemMeta,
    pub res_id: u32,
    pub size: u64,
    pub width: u32,
    pub height: u32,
    pub is_3d: bool,
    pub is_blob: AtomicBoolCell,
    pub host_created: AtomicBoolCell,
    pub pages: Arc<Vec<Shared<Frame>>>,
    pub mmap_offset: u64,
    pub flink: AtomicU32Cell,
    /// Owning PID charged in memcg (`dmemcg`-style GEM memory pressure accounting).
    pub cg_pid: u32,
    resv: SpinLock<(Vec<Shared<DmaFence>>, Vec<Shared<DmaFence>>)>,
    gpu: Arc<VirtioGpu>,
    card: WeakShared<DrmCard>,
}

impl GemObj {
    fn ensure_2d_host(&self, fourcc: u32) -> Result<(), i32> {
        if self.host_created.load() {
            return Ok(());
        }
        let w = if self.width < 1 { 1 } else { self.width };
        let h = if self.height < 1 { 1 } else { self.height };
        self.gpu.resource_create_2d(self.res_id, fourcc_to_vg(fourcc), w, h)?;
        if let Err(e) = self.gpu.resource_attach_backing(self.res_id, &self.pages) {
            let _ = self.gpu.resource_unref(self.res_id);
            return Err(e);
        }
        self.host_created.store(true);
        Ok(())
    }

    fn drop_inner(&mut self) {
        if let Some(c) = self.card.upgrade() {
            c.mmap_index.lock().remove(&self.mmap_offset);
            let flink = self.flink.load();
            if flink != 0 {
                let mut fl = c.flinks.lock_inv();
                fl.borrow_mut().remove_by_flink(flink);
                fl.unlock();
            }
        }
        if self.host_created.load() {
            if self.is_blob.load() {
                let _ = self.gpu.resource_blob_ctl(self.res_id, 1, 0, None);
            } else {
                let _ = self.gpu.resource_detach_backing(self.res_id);
            }
            let _ = self.gpu.resource_unref(self.res_id);
        }
        if self.cg_pid != 0 && self.size > 0 {
            crate::cgroup::uncharge_anon(self.cg_pid, self.size);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for GemObj {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

struct FenceInner {
    status: i32, // 0=active, 1=signaled, <0=error
    timestamp_ns: u64,
    deadline_ns: Option<u64>,
    waiters: Vec<WeakShared<SyncObj>>,
}

pub struct DmaFence {
    #[allow(dead_code)]
    seqno: u64,
    obj_name: &'static str,
    driver_name: &'static str,
    inner: SpinLock<FenceInner>,
    wq: WaitQueue,
}

impl DmaFence {
    fn new(signaled: bool, obj_name: &'static str, driver_name: &'static str) -> Shared<Self> {
        let seqno = NEXT_FENCE_SEQ.fetch_add(1);
        Shared::new(Self {
            seqno,
            obj_name,
            driver_name,
            inner: SpinLock::new(
                &DRM_FENCE_CLASS,
                FenceInner {
                    status: if signaled { 1 } else { 0 },
                    timestamp_ns: if signaled { crate::time::now_ns() } else { 0 },
                    deadline_ns: None,
                    waiters: Vec::new(),
                },
            ),
            wq: WaitQueue::with_class(&DRM_FENCE_WQ_CLASS),
        })
    }

    fn signal_with(&self, err: i32) {
        let waiters = {
            let mut g = self.inner.lock_irqsave();
            if g.status != 0 { return; }
            g.status = if err < 0 { err } else { 1 };
            g.timestamp_ns = crate::time::now_ns();
            vfs::vops::mem_replace(&mut g.waiters, Vec::new())
        };
        self.wq.wake_all();
        let mut i: usize = 0;
        while i < waiters.len()
            invariant
                0usize <= i <= waiters@.len(),
            decreases waiters@.len() - i,
        {
            if let Some(so) = waiters[i].upgrade() {
                so.flush_eventfds();
                so.wq.wake_all();
            }
            i += 1;
        }
        global_poll_hub().notify();
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn wait(&self, deadline_ns: Option<u64>, interruptible: bool) -> Result<(), i32> {
        loop {
            let st = self.inner.lock_irqsave().status;
            if st < 0 { return Err(st); }
            if st > 0 { return Ok(()); }
            if interruptible && crate::signal::pending_for_current() {
                return Err(crate::signal::ERESTARTSYS);
            }
            if let Some(dl) = deadline_ns {
                if crate::time::now_ns() >= dl { return Err(ETIME); }
            }
            let ok = self.wq.wait_until_deadline(
                || {
                    self.inner.lock_irqsave().status != 0
                        || (interruptible && crate::signal::pending_for_current())
                },
                deadline_ns,
                interruptible,
            );
            if !ok && self.inner.lock_irqsave().status == 0 {
                if interruptible && crate::signal::pending_for_current() {
                    return Err(crate::signal::ERESTARTSYS);
                }
                return Err(ETIME);
            }
        }
    }
}

fn fences_all_signaled(v: &Vec<Shared<DmaFence>>) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0usize <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].inner.lock_irqsave().status == 0 {
            return false;
        }
        i += 1;
    }
    true
}

fn filter_active_fences(v: &mut Vec<Shared<DmaFence>>) {
    let old = vfs::vops::mem_replace(v, Vec::new());
    let mut i: usize = 0;
    while i < old.len()
        invariant
            0usize <= i <= old@.len(),
        decreases old@.len() - i,
    {
        if old[i].inner.lock_irqsave().status == 0 {
            v.push(old[i].clone());
        }
        i += 1;
    }
}

fn clone_fences_into(dst: &mut Vec<Shared<DmaFence>>, src: &Vec<Shared<DmaFence>>) {
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0usize <= i <= src@.len(),
        decreases src@.len() - i,
    {
        dst.push(src[i].clone());
        i += 1;
    }
}

fn vec_has_fence(v: &Vec<Shared<DmaFence>>, target: &Shared<DmaFence>) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0usize <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if Shared::ptr_eq(&v[i], target) {
            return true;
        }
        i += 1;
    }
    false
}

pub struct HeapBuf {
    pub size: u64,
    pub pages: Arc<Vec<Shared<Frame>>>,
    pub cg_pid: u32,
    resv: SpinLock<(Vec<Shared<DmaFence>>, Vec<Shared<DmaFence>>)>,
    name: Mutex<String>,
}

impl HeapBuf {
    fn drop_inner(&mut self) {
        if self.cg_pid != 0 && self.size > 0 {
            crate::cgroup::uncharge_anon(self.cg_pid, self.size);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for HeapBuf {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

enum DmaBufInner {
    Gem(Shared<GemObj>),
    Heap(Shared<HeapBuf>),
}

pub struct DmaBuf {
    inner: DmaBufInner,
}

impl DmaBuf {
    pub fn from_gem(gem: Shared<GemObj>) -> DmaBuf {
        DmaBuf { inner: DmaBufInner::Gem(gem) }
    }

    fn as_gem(&self) -> Option<&Shared<GemObj>> {
        match &self.inner {
            DmaBufInner::Gem(g) => Some(g),
            DmaBufInner::Heap(_) => None,
        }
    }

    fn resv_lock(&self) -> &SpinLock<(Vec<Shared<DmaFence>>, Vec<Shared<DmaFence>>)> {
        match &self.inner {
            DmaBufInner::Gem(g) => &g.resv,
            DmaBufInner::Heap(h) => &h.resv,
        }
    }

    fn raw_size(&self) -> u64 {
        match &self.inner {
            DmaBufInner::Gem(g) => g.size,
            DmaBufInner::Heap(h) => h.size,
        }
    }

    fn raw_pages(&self) -> &Arc<Vec<Shared<Frame>>> {
        match &self.inner {
            DmaBufInner::Gem(g) => &g.pages,
            DmaBufInner::Heap(h) => &h.pages,
        }
    }
}

impl AnonFile for DmaBuf {
    fn name(&self) -> &'static str { "dmabuf" }
    fn anon_id(&self) -> u64 {
        match &self.inner {
            DmaBufInner::Gem(g) => Shared::id(g),
            DmaBufInner::Heap(h) => Shared::id(h),
        }
    }
    fn poll(&self) -> u16 {
        let g = self.resv_lock().lock_irqsave();
        let w_done = fences_all_signaled(&g.0);
        let r_done = fences_all_signaled(&g.1);
        let mut ev = 0u16;
        if w_done { ev |= POLLIN; }
        if w_done && r_done { ev |= POLLOUT; }
        ev
    }
    fn seek_size(&self) -> Option<u64> { Some(self.size_aligned()) }
    fn ioctl(&self, cmd: u32, arg: u64) -> R {
        let ioc_type = (cmd >> 8) & 0xff;
        let nr = cmd & 0xff;
        if ioc_type != b'b' as u32 { return Err(ENOTTY); }
        match nr {
            0 => {
                // DMA_BUF_IOCTL_SYNC: flags(u64)
                let flags: u64 = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                if (flags & !7) != 0 || (flags & 3) == 0 { return Err(EINVAL); }
                if (flags & 4) == 0 {
                    let wait_list: Vec<Shared<DmaFence>> = {
                        let g = self.resv_lock().lock_irqsave();
                        let mut v = Vec::new();
                        clone_fences_into(&mut v, &g.0);
                        if (flags & 2) != 0 {
                            clone_fences_into(&mut v, &g.1);
                        }
                        v
                    };
                    let mut i: usize = 0;
                    while i < wait_list.len()
                        invariant
                            0usize <= i <= wait_list@.len(),
                        decreases wait_list@.len() - i,
                    {
                        wait_list[i].wait(None, true)?;
                        i += 1;
                    }
                }
                Ok(0)
            }
            1 => {
                // DMA_BUF_SET_NAME_A / _B
                if arg != 0 {
                    if let Ok(s) = crate::uaccess::read_cstr(arg, 32) {
                        if let DmaBufInner::Heap(ref h) = self.inner {
                            *h.name.lock() = s;
                        }
                    }
                }
                Ok(0)
            }
            2 => {
                // DMA_BUF_IOCTL_EXPORT_SYNC_FILE: flags(u32), fd(i32)
                let mut req = [0u8; 8];
                drm_copy_from_user(&mut req, arg)?;
                let flags = r32(&req, 0);
                if flags == 0 || (flags & !3) != 0 { return Err(EINVAL); }
                let mut fences = {
                    let mut g = self.resv_lock().lock_irqsave();
                    filter_active_fences(&mut g.0);
                    filter_active_fences(&mut g.1);
                    let mut out = Vec::new();
                    clone_fences_into(&mut out, &g.0);
                    if (flags & 2) != 0 {
                        clone_fences_into(&mut out, &g.1);
                    }
                    out
                };
                if fences.is_empty() {
                    fences.push(DmaFence::new(true, "dmabuf", "dma_heap"));
                }
                let mut nm = [0u8; 32];
                copy_bytes_at(&mut nm, 0, b"dmabuf\0", 7);
                let fd = SyncFile::new_fd(nm, fences)?;
                w32(&mut req, 4, fd as u32);
                drm_copy_to_user(arg, &req)?;
                Ok(0)
            }
            3 => {
                // DMA_BUF_IOCTL_IMPORT_SYNC_FILE: flags(u32), fd(i32)
                let mut req = [0u8; 8];
                drm_copy_from_user(&mut req, arg)?;
                let flags = r32(&req, 0);
                let fd = r32(&req, 4) as i32;
                if flags == 0 || (flags & !3) != 0 { return Err(EINVAL); }
                let f = crate::syscall::file(fd)?;
                let crate::process::Kind::Anon(a) = &f.kind else { return Err(EINVAL) };
                let Some(sf) = lookup_sync_file_from_anon(a) else { return Err(EINVAL) };
                let mut g = self.resv_lock().lock_irqsave();
                filter_active_fences(&mut g.0);
                filter_active_fences(&mut g.1);
                let sf_fences = &sf.fences;
                let n_fences = sf_fences.len();
                let mut i: usize = 0;
                while i < n_fences
                    invariant
                        0usize <= i <= n_fences,
                        n_fences == sf_fences@.len(),
                    decreases n_fences - i,
                {
                    let fc = sf_fences[i].clone();
                    if (flags & 2) != 0 { g.0.push(fc); } else { g.1.push(fc); }
                    i += 1;
                }
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

impl DmaBuf {
    pub fn size_aligned(&self) -> u64 {
        let count = match dmabuf_frame_bounds(self.raw_size(), self.raw_pages().len()) {
            Some(c) => c,
            None => 0,
        };
        (count as u64) * PAGE
    }
    pub fn frames(&self) -> Arc<Vec<Shared<Frame>>> {
        self.raw_pages().clone()
    }
}

fn alloc_zeroed_buf_pages(aligned: u64) -> Result<(Arc<Vec<Shared<Frame>>>, u32), i32> {
    if aligned == 0 || (aligned & (PAGE - 1)) != 0 || aligned > MAX_GEM_SIZE {
        return Err(EINVAL);
    }
    let cg_pid = match crate::process::current_process() {
        Some(p) => {
            crate::cgroup::charge_anon(p.pid, aligned)?;
            p.pid
        }
        None => 0u32,
    };
    let npages = (aligned / PAGE) as usize;
    let mut pages = Vec::with_capacity(npages);
    let mut pi: usize = 0;
    while pi < npages
        invariant
            0usize <= pi <= npages,
            pages@.len() == pi,
        decreases npages - pi,
    {
        let f = match Frame::new_zeroed() {
            Some(fr) => fr,
            None => {
                if cg_pid != 0 {
                    crate::cgroup::uncharge_anon(cg_pid, aligned);
                }
                return Err(ENOMEM);
            }
        };
        pages.push(Shared::new(f));
        pi += 1;
    }
    Ok((Arc::new(pages), cg_pid))
}

/// Allocate a system heap DMA-BUF FD (`/dev/dma_heap/system`).
pub fn alloc_system_dmabuf(len: u64, fd_flags: u32) -> Result<i32, i32> {
    if len == 0 {
        return Err(EINVAL);
    }
    if (fd_flags & !(crate::process::O_CLOEXEC | crate::process::O_ACCMODE)) != 0 {
        return Err(EINVAL);
    }
    let aligned = match checked_page_up(len) {
        Some(s) => s,
        None => return Err(ENOMEM),
    };
    if aligned > MAX_GEM_SIZE {
        return Err(ENOMEM);
    }
    let (pages, cg_pid) = alloc_zeroed_buf_pages(aligned)?;
    let _hid = NEXT_DMABUF_HEAP_ID.fetch_add(1);
    let hb = Shared::new(HeapBuf {
        size: aligned,
        pages,
        cg_pid,
        resv: SpinLock::new(&DRM_RESV_CLASS, (Vec::new(), Vec::new())),
        name: Mutex::new(&HEAP_NAME_CLASS, String::from("system")),
    });
    let db = Arc::new(DmaBuf { inner: DmaBufInner::Heap(hb) });
    Ok(install_anon(AnonHandle::DmaBuf(db), fd_flags)? as i32)
}

/// `/dev/dma_heap/system` character device (`DMA_HEAP_IOCTL_ALLOC`).
pub struct DmaHeapSystemDev;
impl CharDeviceNode for DmaHeapSystemDev {}
impl CharDevice for DmaHeapSystemDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        const DMA_HEAP_IOCTL_ALLOC: u32 = 0xc018_4800;
        if cmd != DMA_HEAP_IOCTL_ALLOC {
            return Err(ENOTTY);
        }
        let mut req = [0u8; 24];
        drm_copy_from_user(&mut req, arg)?;
        let len = r64(&req, 0);
        let fd_flags = r32(&req, 12);
        let heap_flags = r64(&req, 16);
        if heap_flags != 0 {
            return Err(EINVAL);
        }
        let fd = alloc_system_dmabuf(len, fd_flags)?;
        w32(&mut req, 8, fd as u32);
        drm_copy_to_user(arg, &req)?;
        Ok(0)
    }
}

const ASHMEM_DEV_ID_TAG: u64 = 1u64 << 61;

struct AshmemInner {
    name: [u8; 256],
    size: u64,
    prot_mask: u32,
    pages: Option<Arc<Vec<Shared<Frame>>>>,
    cg_pid: u32,
    unpinned: Vec<(u32, u32)>,
}

struct AshmemState {
    id: u64,
    st: Mutex<AshmemInner>,
}

impl AshmemState {
    fn drop_inner(&mut self) {
        let mut g = self.st.lock();
        if g.pages.is_some() && g.cg_pid != 0 && g.size > 0 {
            if let Some(aligned) = checked_page_up(g.size) {
                crate::cgroup::uncharge_anon(g.cg_pid, aligned);
            }
        }
        g.pages = None;
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for AshmemState {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

struct AshmemFile {
    state: Shared<AshmemState>,
}

fn ashmem_ensure_pages(state: &Shared<AshmemState>) -> Result<Arc<Vec<Shared<Frame>>>, i32> {
    let sz = {
        let g = state.st.lock();
        if let Some(ref p) = g.pages {
            return Ok(p.clone());
        }
        g.size
    };
    if sz == 0 {
        return Err(EINVAL);
    }
    let aligned = match checked_page_up(sz) {
        Some(s) => s,
        None => return Err(ENOMEM),
    };
    let (pages, cg_pid) = alloc_zeroed_buf_pages(aligned)?;
    let mut g = state.st.lock();
    if let Some(ref existing) = g.pages {
        if cg_pid != 0 {
            crate::cgroup::uncharge_anon(cg_pid, aligned);
        }
        return Ok(existing.clone());
    }
    g.pages = Some(pages.clone());
    g.cg_pid = cg_pid;
    Ok(pages)
}

fn ashmem_ranges_overlap(a0: u32, a1: u32, b0: u32, b1: u32) -> (r: bool)
    ensures r <==> (a0 < b1 && b0 < a1),
{
    a0 < b1 && b0 < a1
}

fn ashmem_update_unpinned(ranges: &mut Vec<(u32, u32)>, p0: u32, p1: u32, pin: bool) {
    let old = vfs::vops::mem_replace(ranges, Vec::new());
    let mut i: usize = 0;
    while i < old.len()
        invariant 0usize <= i <= old@.len(),
        decreases old@.len() - i,
    {
        let (s, e) = old[i];
        if pin {
            if !ashmem_ranges_overlap(s, e, p0, p1) {
                ranges.push((s, e));
            } else {
                if s < p0 { ranges.push((s, p0)); }
                if p1 < e { ranges.push((p1, e)); }
            }
        } else {
            ranges.push((s, e));
        }
        i += 1;
    }
    if !pin && p0 < p1 {
        ranges.push((p0, p1));
    }
}

/// `/dev/ashmem`: Android shared memory compatibility device.
pub struct AshmemDev;
impl CharDeviceNode for AshmemDev {
    fn open(&self, _flags: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        let id = NEXT_ASHMEM_ID.fetch_add(1);
        let mut nm = [0u8; 256];
        copy_bytes_at(&mut nm, 0, b"dev/ashmem\0", 11);
        let state = Shared::new(AshmemState {
            id,
            st: Mutex::new(&ASHMEM_STATE_CLASS, AshmemInner {
                name: nm,
                size: 0,
                prot_mask: 7,
                pages: None,
                cg_pid: 0,
                unpinned: Vec::new(),
            }),
        });
        {
            let mut m = ASHMEM_FILES.lock();
            let keys = vfs::vops::btree_keys(&*m);
            let mut dead = Vec::new();
            let mut ki: usize = 0;
            while ki < keys.len()
                invariant 0usize <= ki <= keys@.len(),
                decreases keys@.len() - ki,
            {
                let k = keys[ki];
                if let Some(w) = m.get(&k) {
                    if w.strong_count() == 0 { dead.push(k); }
                }
                ki += 1;
            }
            let mut di: usize = 0;
            while di < dead.len()
                invariant 0usize <= di <= dead@.len(),
                decreases dead@.len() - di,
            {
                m.remove(&dead[di]);
                di += 1;
            }
            m.insert(id as usize, Shared::downgrade(&state));
        }
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(AshmemFile { state }))))
    }
}

impl CharDevice for AshmemDev {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
}

impl CharDevice for AshmemFile {
    fn close(&self) {
        let mut m = ASHMEM_FILES.lock();
        m.remove(&(self.state.id as usize));
    }
    fn dev_id(&self) -> Option<u64> {
        Some(ASHMEM_DEV_ID_TAG | (self.state.id & 0x0fff_ffff_ffff_ffffu64))
    }
    fn seekable(&self) -> bool { true }
    fn seek_size(&self) -> Option<u64> { Some(self.state.st.lock().size) }
    fn read(&self, off: u64, buf: &mut [u8], _nonblock: bool) -> vfs::Result<usize> {
        let sz = self.state.st.lock().size;
        if sz == 0 || off >= sz || buf.is_empty() {
            return Ok(0);
        }
        let pages = ashmem_ensure_pages(&self.state)?;
        let avail = sz - off;
        let to_read = if (buf.len() as u64) < avail { buf.len() } else { avail as usize };
        let mut done: usize = 0;
        while done < to_read
            invariant
                0usize <= done <= to_read,
                to_read <= buf@.len(),
            decreases to_read - done,
        {
            let cur = off.saturating_add(done as u64);
            let pgoff = (cur / PAGE) as usize;
            if pgoff >= pages.len() { break; }
            let in_pg = (cur % PAGE) as usize;
            let room = (PAGE as usize) - in_pg;
            let take = if to_read - done < room { to_read - done } else { room };
            pages[pgoff].read_bytes(in_pg, &mut buf[done..done + take]);
            done += take;
        }
        Ok(done)
    }
    fn write(&self, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let sz = self.state.st.lock().size;
        if sz == 0 || off >= sz {
            return Err(EINVAL);
        }
        if buf.is_empty() {
            return Ok(0);
        }
        let pages = ashmem_ensure_pages(&self.state)?;
        let avail = sz - off;
        let to_write = if (buf.len() as u64) < avail { buf.len() } else { avail as usize };
        let mut done: usize = 0;
        while done < to_write
            invariant
                0usize <= done <= to_write,
                to_write <= buf@.len(),
            decreases to_write - done,
        {
            let cur = off.saturating_add(done as u64);
            let pgoff = (cur / PAGE) as usize;
            if pgoff >= pages.len() { break; }
            let in_pg = (cur % PAGE) as usize;
            let room = (PAGE as usize) - in_pg;
            let take = if to_write - done < room { to_write - done } else { room };
            pages[pgoff].write_bytes(in_pg, &buf[done..done + take]);
            done += take;
        }
        Ok(done)
    }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let ioc_type = (cmd >> 8) & 0xff;
        let nr = cmd & 0xff;
        if ioc_type != 0x77 {
            return Err(ENOTTY);
        }
        match nr {
            1 => { // ASHMEM_SET_NAME
                let mut tmp = [0u8; 256];
                drm_copy_from_user(&mut tmp, arg)?;
                tmp[255] = 0;
                let mut g = self.state.st.lock();
                if g.pages.is_some() { return Err(EINVAL); }
                g.name = tmp;
                Ok(0)
            }
            2 => { // ASHMEM_GET_NAME
                let nm = self.state.st.lock().name;
                drm_copy_to_user(arg, &nm)?;
                Ok(0)
            }
            3 => { // ASHMEM_SET_SIZE
                if arg == 0 || checked_page_up(arg).is_none() || arg > MAX_GEM_SIZE {
                    return Err(EINVAL);
                }
                let mut g = self.state.st.lock();
                if g.pages.is_some() { return Err(EINVAL); }
                g.size = arg;
                Ok(0)
            }
            4 => { // ASHMEM_GET_SIZE
                Ok(self.state.st.lock().size as i64)
            }
            5 => { // ASHMEM_SET_PROT_MASK
                let pm = (arg & 0xffff_ffffu64) as u32;
                let mut g = self.state.st.lock();
                if (pm & !7) != 0 || (pm & !g.prot_mask) != 0 {
                    return Err(EINVAL);
                }
                g.prot_mask = pm;
                Ok(0)
            }
            6 => { // ASHMEM_GET_PROT_MASK
                Ok(self.state.st.lock().prot_mask as i64)
            }
            7 | 8 | 9 => { // ASHMEM_PIN / ASHMEM_UNPIN / ASHMEM_GET_PIN_STATUS
                let g_sz = self.state.st.lock().size;
                if g_sz == 0 { return Err(EINVAL); }
                let aligned = match checked_page_up(g_sz) {
                    Some(s) => s,
                    None => return Err(EINVAL),
                };
                if nr == 9 && arg == 0 {
                    let g = self.state.st.lock();
                    return Ok(if g.unpinned.is_empty() { 1 } else { 0 });
                }
                let mut pin = [0u8; 8];
                drm_copy_from_user(&mut pin, arg)?;
                let po = r32(&pin, 0) as u64;
                let plen = r32(&pin, 4) as u64;
                if (po & (PAGE - 1)) != 0 || (plen & (PAGE - 1)) != 0 {
                    return Err(EINVAL);
                }
                let (s_pg, e_pg) = if po == 0 && plen == 0 {
                    (0u32, (aligned / PAGE) as u32)
                } else {
                    let end = match po.checked_add(plen) {
                        Some(v) if v <= aligned => v,
                        _ => return Err(EINVAL),
                    };
                    ((po / PAGE) as u32, (end / PAGE) as u32)
                };
                let mut g = self.state.st.lock();
                if nr == 9 {
                    let unp = &g.unpinned;
                    let n_unp = unp.len();
                    let mut i: usize = 0;
                    while i < n_unp
                        invariant
                            0usize <= i <= n_unp,
                            n_unp == unp@.len(),
                        decreases n_unp - i,
                    {
                        let (us, ue) = unp[i];
                        if ashmem_ranges_overlap(us, ue, s_pg, e_pg) {
                            return Ok(0); // ASHMEM_IS_UNPINNED
                        }
                        i += 1;
                    }
                    return Ok(1); // ASHMEM_IS_PINNED
                }
                ashmem_update_unpinned(&mut g.unpinned, s_pg, e_pg, nr == 7);
                Ok(0) // ASHMEM_NOT_PURGED
            }
            10 => Ok(0), // ASHMEM_PURGE_ALL_CACHES
            _ => Err(ENOTTY),
        }
    }
}

pub fn mmap_ashmem_chr(
    dev: &vfs::CharDeviceHandle,
    off: u64,
    len: u64,
    prot: u32,
) -> Option<Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize, bool), i32>> {
    let id = dev.dev_id()?;
    if (id & (0xfu64 << 60)) != ASHMEM_DEV_ID_TAG {
        return None;
    }
    let key = (id & 0x0fff_ffff_ffff_ffffu64) as usize;
    let state = {
        let m = ASHMEM_FILES.lock();
        match m.get(&key) {
            Some(w) => w.upgrade(),
            None => None,
        }
    }?;
    let (sz, pm) = {
        let g = state.st.lock();
        (g.size, g.prot_mask)
    };
    if sz == 0 || len == 0 || (off & (PAGE - 1)) != 0 {
        return Some(Err(EINVAL));
    }
    if (prot & !pm) != 0 {
        return Some(Err(EPERM));
    }
    let Some(aligned) = checked_page_up(sz) else { return Some(Err(EINVAL)); };
    let Some(end) = off.checked_add(len) else { return Some(Err(EINVAL)); };
    if end > aligned {
        return Some(Err(EINVAL));
    }
    let pages = match ashmem_ensure_pages(&state) {
        Ok(p) => p,
        Err(e) => return Some(Err(e)),
    };
    Some(Ok(("[ashmem]", pages, (off / PAGE) as usize, (pm & 2u32) != 0u32)))
}

struct SyncFile {
    name: [u8; 32],
    fences: Vec<Shared<DmaFence>>,
}

pub struct SyncFileHandle(Shared<SyncFile>);

fn lookup_sync_file_from_anon(a: &AnonHandle) -> Option<Shared<SyncFile>> {
    let key = match a {
        AnonHandle::SyncFile(h) => Shared::id(&h.0) as usize,
        _ => return None,
    };
    let m = SYNC_FILES.lock();
    match m.get(&key) {
        Some(w) => w.upgrade(),
        None => None,
    }
}

impl SyncFile {
    fn new_fd(name: [u8; 32], fences: Vec<Shared<DmaFence>>) -> Result<i32, i32> {
        let sf = Shared::new(Self { name, fences });
        let key = Shared::id(&sf) as usize;
        let h = AnonHandle::SyncFile(Arc::new(SyncFileHandle(sf.clone())));
        {
            let mut map = SYNC_FILES.lock();
            prune_dead_sync_files(&mut map);
            map.insert(key, Shared::downgrade(&sf));
        }
        Ok(install_anon(h, crate::process::O_CLOEXEC)? as i32)
    }

    fn poll_inner(&self) -> u16 {
        if fences_all_signaled(&self.fences) { POLLIN } else { 0 }
    }

    fn ioctl_inner(&self, cmd: u32, arg: u64) -> R {
        let ioc_type = (cmd >> 8) & 0xff;
        let nr = cmd & 0xff;
        if ioc_type != b'>' as u32 { return Err(ENOTTY); }
        match nr {
            3 => {
                // SYNC_IOC_MERGE: name[32], fd2(4), fence(4), flags(4), pad(4) -> 48 bytes
                let mut req = [0u8; 48];
                drm_copy_from_user(&mut req, arg)?;
                if r32(&req, 40) != 0 || r32(&req, 44) != 0 { return Err(EINVAL); }
                let fd2 = r32(&req, 32) as i32;
                let f2 = crate::syscall::file(fd2)?;
                let crate::process::Kind::Anon(a) = &f2.kind else { return Err(EINVAL) };
                let Some(other) = lookup_sync_file_from_anon(a) else { return Err(EINVAL) };
                let mut merged = Vec::new();
                clone_fences_into(&mut merged, &self.fences);
                let other_fences = &other.fences;
                let n_fences = other_fences.len();
                let mut i: usize = 0;
                while i < n_fences
                    invariant
                        0usize <= i <= n_fences,
                        n_fences == other_fences@.len(),
                    decreases n_fences - i,
                {
                    let fc = &other_fences[i];
                    if !vec_has_fence(&merged, fc) {
                        merged.push(fc.clone());
                    }
                    i += 1;
                }
                let mut nm = [0u8; 32];
                copy_bytes_at(&mut nm, 0, &req, 32);
                let new_fd = SyncFile::new_fd(nm, merged)?;
                w32(&mut req, 36, new_fd as u32);
                drm_copy_to_user(arg, &req)?;
                Ok(0)
            }
            4 => {
                // SYNC_IOC_FILE_INFO: name[32], status(4), flags(4), num_fences(4), pad(4), sync_fence_info(8) -> 56 bytes
                let mut req = [0u8; 56];
                drm_copy_from_user(&mut req, arg)?;
                if r32(&req, 44) != 0 { return Err(EINVAL); }
                let caller_num = r32(&req, 40) as usize;
                let info_ptr = r64(&req, 48);
                let mut agg_status = 1i32;
                let mut fi: usize = 0;
                while fi < self.fences.len()
                    invariant
                        0usize <= fi <= self.fences@.len(),
                    decreases self.fences@.len() - fi,
                {
                    let st = self.fences[fi].inner.lock_irqsave().status;
                    if st < 0 { agg_status = st; break; }
                    if st == 0 { agg_status = 0; }
                    fi += 1;
                }
                copy_bytes_at(&mut req, 0, &self.name, 32);
                w32(&mut req, 32, agg_status as u32);
                w32(&mut req, 36, 0);
                w32(&mut req, 40, self.fences.len() as u32);
                if caller_num > 0 && info_ptr != 0 {
                    let count = if caller_num < self.fences.len() { caller_num } else { self.fences.len() };
                    let mut i: usize = 0;
                    while i < count
                        invariant
                            0usize <= i <= count <= self.fences@.len(),
                        decreases count - i,
                    {
                        let f = &self.fences[i];
                        let (st, ts) = {
                            let g = f.inner.lock_irqsave();
                            (g.status, g.timestamp_ns)
                        };
                        let mut fb = [0u8; 80];
                        let on = f.obj_name.as_bytes();
                        let dn = f.driver_name.as_bytes();
                        let on_n = if on.len() < 31 { on.len() } else { 31 };
                        let dn_n = if dn.len() < 31 { dn.len() } else { 31 };
                        copy_bytes_at(&mut fb, 0, on, on_n);
                        copy_bytes_at(&mut fb, 32, dn, dn_n);
                        w32(&mut fb, 64, st as u32);
                        w32(&mut fb, 68, 0);
                        w64(&mut fb, 72, ts);
                        drm_copy_to_user(info_ptr.wrapping_add((i as u64).wrapping_mul(80)), &fb)?;
                        i += 1;
                    }
                }
                drm_copy_to_user(arg, &req)?;
                Ok(0)
            }
            5 => {
                // SYNC_IOC_SET_DEADLINE: deadline_ns(8), pad(8) -> 16 bytes
                let mut req = [0u8; 16];
                drm_copy_from_user(&mut req, arg)?;
                if r64(&req, 8) != 0 { return Err(EINVAL); }
                let dl = r64(&req, 0);
                let mut i: usize = 0;
                while i < self.fences.len()
                    invariant
                        0usize <= i <= self.fences@.len(),
                    decreases self.fences@.len() - i,
                {
                    let mut g = self.fences[i].inner.lock_irqsave();
                    g.deadline_ns = Some(match g.deadline_ns {
                        Some(old) => if old < dl { old } else { dl },
                        None => dl,
                    });
                    i += 1;
                }
                Ok(0)
            }
            _ => Err(ENOTTY),
        }
    }
}

impl AnonFile for SyncFileHandle {
    fn name(&self) -> &'static str { "sync_file" }
    fn anon_id(&self) -> u64 { Shared::id(&self.0) }
    fn poll(&self) -> u16 { self.0.poll_inner() }
    fn ioctl(&self, cmd: u32, arg: u64) -> R { self.0.ioctl_inner(cmd, arg) }
}

struct SyncObjInner {
    points: BTreeMap<u64, Shared<DmaFence>>,
    signaled_point: u64,
    last_submitted: u64,
    eventfds: Vec<(u64, bool, Shared<crate::process::File>)>,
}

struct SyncObj {
    inner: SpinLock<SyncObjInner>,
    wq: WaitQueue,
}

fn syncobj_first_key_ge(points: &BTreeMap<u64, Shared<DmaFence>>, min_k: u64) -> Option<(u64, Shared<DmaFence>)> {
    let keys = vfs::vops::btree_keys(points);
    let mut ki: usize = 0;
    while ki < keys.len()
        invariant 0usize <= ki <= keys@.len(),
        decreases keys@.len() - ki,
    {
        let k = keys[ki];
        if k >= min_k {
            if let Some(f) = points.get(&k) {
                return Some((k, f.clone()));
            }
        }
        ki += 1;
    }
    None
}

fn syncobj_last_fence(points: &BTreeMap<u64, Shared<DmaFence>>) -> Option<Shared<DmaFence>> {
    let keys = vfs::vops::btree_keys(points);
    if keys.is_empty() {
        None
    } else {
        match points.get(&keys[keys.len() - 1]) {
            Some(f) => Some(f.clone()),
            None => None,
        }
    }
}

fn syncobj_pick_fence(g: &SyncObjInner, pt: u64) -> Option<Shared<DmaFence>> {
    if pt == 0 {
        match g.points.get(&0) {
            Some(f) => Some(f.clone()),
            None => syncobj_last_fence(&g.points),
        }
    } else if pt <= g.signaled_point {
        Some(DmaFence::new(true, "syncobj", "drm"))
    } else {
        match syncobj_first_key_ge(&g.points, pt) {
            Some((_, f)) => Some(f),
            None => None,
        }
    }
}

impl SyncObj {
    fn check_point(&self, req_point: u64, wait_avail: bool) -> (bool /* submitted */, bool /* ready */, i32 /* err */) {
        let mut g = self.inner.lock_irqsave();
        let pt_keys = vfs::vops::btree_keys(&g.points);
        let mut done_keys: Vec<u64> = Vec::new();
        let mut pki: usize = 0;
        while pki < pt_keys.len()
            invariant 0usize <= pki <= pt_keys@.len(),
            decreases pt_keys@.len() - pki,
        {
            let k = pt_keys[pki];
            if k > 0 {
                if let Some(f) = g.points.get(&k) {
                    if f.inner.lock_irqsave().status != 0 {
                        done_keys.push(k);
                    }
                }
            }
            pki += 1;
        }
        let mut di: usize = 0;
        while di < done_keys.len()
            invariant 0usize <= di <= done_keys@.len(),
            decreases done_keys@.len() - di,
        {
            let k = done_keys[di];
            if let Some((first_k, _)) = syncobj_first_key_ge(&g.points, 1) {
                if k == first_k {
                    if k > g.signaled_point { g.signaled_point = k; }
                    g.points.remove(&k);
                }
            }
            di += 1;
        }
        if req_point == 0 {
            let f_opt = match g.points.get(&0) {
                Some(f) => Some(f.clone()),
                None => syncobj_last_fence(&g.points),
            };
            let Some(f) = f_opt else {
                return if g.signaled_point > 0 { (true, true, 0) } else { (false, false, 0) };
            };
            let st = f.inner.lock_irqsave().status;
            return (true, wait_avail || st != 0, if st < 0 { st } else { 0 });
        }
        if req_point <= g.signaled_point {
            return (true, true, 0);
        }
        let ge_opt = syncobj_first_key_ge(&g.points, req_point);
        let has_ge = g.last_submitted >= req_point || ge_opt.is_some();
        if !has_ge {
            return (false, false, 0);
        }
        if wait_avail {
            return (true, true, 0);
        }
        let target_key = match ge_opt {
            Some((k, _)) => k,
            None => req_point,
        };
        let rem_keys = vfs::vops::btree_keys(&g.points);
        let mut rki: usize = 0;
        while rki < rem_keys.len()
            invariant 0usize <= rki <= rem_keys@.len(),
            decreases rem_keys@.len() - rki,
        {
            let k = rem_keys[rki];
            if k >= 1 && k <= target_key {
                if let Some(f) = g.points.get(&k) {
                    let st = f.inner.lock_irqsave().status;
                    if st == 0 { return (true, false, 0); }
                    if st < 0 { return (true, true, st); }
                }
            }
            rki += 1;
        }
        if target_key > g.signaled_point { g.signaled_point = target_key; }
        (true, true, 0)
    }

    fn flush_eventfds(&self) {
        let pending = vfs::vops::mem_replace(&mut self.inner.lock_irqsave().eventfds, Vec::new());
        let mut keep = Vec::new();
        let mut to_sig = Vec::new();
        let mut rev = pending;
        let mut ordered = Vec::with_capacity(rev.len());
        while rev.len() > 0
            decreases rev@.len(),
        {
            if let Some(item) = rev.pop() {
                ordered.push(item);
            }
        }
        while ordered.len() > 0
            decreases ordered@.len(),
        {
            if let Some((pt, wait_avail, efd)) = ordered.pop() {
                let (_, ready, _) = self.check_point(pt, wait_avail);
                if ready { to_sig.push(efd); } else { keep.push((pt, wait_avail, efd)); }
            }
        }
        if !keep.is_empty() {
            let mut g = self.inner.lock_irqsave();
            let mut krev = Vec::with_capacity(keep.len());
            while keep.len() > 0
                decreases keep@.len(),
            {
                if let Some(item) = keep.pop() { krev.push(item); }
            }
            while krev.len() > 0
                decreases krev@.len(),
            {
                if let Some(item) = krev.pop() { g.eventfds.push(item); }
            }
        }
        let mut i: usize = 0;
        while i < to_sig.len()
            invariant
                0usize <= i <= to_sig@.len(),
            decreases to_sig@.len() - i,
        {
            if let crate::process::Kind::Anon(ref a) = to_sig[i].kind {
                if let Some(efd) = a.as_eventfd() {
                    efd.signal(1);
                }
            }
            i += 1;
        }
        self.wq.wake_all();
        global_poll_hub().notify();
    }

    fn set_point(so: &Shared<Self>, point: u64, fence: Shared<DmaFence>) {
        {
            let mut g = so.inner.lock_irqsave();
            g.points.insert(point, fence.clone());
            if point > g.last_submitted { g.last_submitted = point; }
        }
        if fence.inner.lock_irqsave().status == 0 {
            fence.inner.lock_irqsave().waiters.push(Shared::downgrade(so));
        }
        so.flush_eventfds();
    }
}

struct SyncObjFd(Shared<SyncObj>);

pub struct SyncObjFdHandle(Shared<SyncObjFd>);

impl AnonFile for SyncObjFdHandle {
    fn name(&self) -> &'static str { "drm_syncobj" }
    fn anon_id(&self) -> u64 { Shared::id(&self.0) }
    fn poll(&self) -> u16 {
        let (_, ready, _) = self.0 .0.check_point(0, false);
        if ready { POLLIN } else { 0 }
    }
}

fn lookup_sync_obj_fd_from_anon(a: &AnonHandle) -> Option<Shared<SyncObjFd>> {
    let key = match a {
        AnonHandle::SyncObjFd(h) => Shared::id(&h.0) as usize,
        _ => return None,
    };
    let m = SYNC_OBJ_FDS.lock();
    match m.get(&key) {
        Some(w) => w.upgrade(),
        None => None,
    }
}

#[derive(Clone)]
struct PlaneState {
    is_cursor: bool,
    crtc_id: u32,
    fb_id: u32,
    crtc_x: i32,
    crtc_y: i32,
    crtc_w: u32,
    crtc_h: u32,
    src_x: u32,
    src_y: u32,
    src_w: u32,
    src_h: u32,
    hotspot_x: i32,
    hotspot_y: i32,
    damage_blob: u32,
}

impl PlaneState {
    const fn zero(is_cursor: bool) -> Self {
        Self {
            is_cursor,
            crtc_id: 0,
            fb_id: 0,
            crtc_x: 0,
            crtc_y: 0,
            crtc_w: 0,
            crtc_h: 0,
            src_x: 0,
            src_y: 0,
            src_w: 0,
            src_h: 0,
            hotspot_x: 0,
            hotspot_y: 0,
            damage_blob: 0,
        }
    }
}

struct Framebuffer {
    id: u32,
    gem: Shared<GemObj>,
    width: u32,
    height: u32,
    pitch: u32,
    offset: u32,
    fourcc: u32,
    modifier: u64,
}

#[derive(Clone)]
struct ScanoutKms {
    connected: bool,
    conn_crtc_id: u32,
    conn_dpms: u64,
    crtc_active: u32,
    crtc_fb_id: u32,
    crtc_x: u32,
    crtc_y: u32,
    crtc_mode_blob: u32,
    mode: ModeInfo,
    modes: Vec<ModeInfo>,
    edid_blob: u32,
    gamma_r: Vec<u16>,
    gamma_g: Vec<u16>,
    gamma_b: Vec<u16>,
    primary: PlaneState,
    cursor: PlaneState,
    scanout_res: u32,
    scanout_w: u32,
    scanout_h: u32,
    cursor_res: u32,
}

struct LeaseRecord {
    owner_client: u32,
    objects: Vec<u32>,
    revoked: bool,
}

struct KmsState {
    num_scanouts: u32,
    outputs: Vec<ScanoutKms>,
    fbs: BTreeMap<u32, Arc<Framebuffer>>,
    blobs: BTreeMap<u32, Vec<u8>>,
    primary_fmt_blob: u32,
    cursor_fmt_blob: u32,
    master: Option<u32>,
    leases: BTreeMap<u32, LeaseRecord>,
    next_lease_id: u32,
}

impl KmsState {
    closed spec fn wf(&self) -> bool {
        1u32 <= self.num_scanouts
            && self.num_scanouts <= MAX_SCANOUTS
            && self.outputs@.len() == self.num_scanouts as int
            && self.next_lease_id >= 1u32
            && (forall|i: int| 0 <= i < self.outputs@.len() ==> (
                self.outputs@[i].gamma_r@.len() == 256usize
                && self.outputs@[i].gamma_g@.len() == 256usize
                && self.outputs@[i].gamma_b@.len() == 256usize
            ))
    }
}

struct KmsStateInv;
impl LockInv<KmsState> for KmsStateInv {
    closed spec fn inv(v: &KmsState) -> bool {
        v.wf()
    }
}

pub struct DrmCard {
    gpu: Arc<VirtioGpu>,
    kms: Mutex<KmsState, KmsStateInv>,
    mmap_index: Mutex<BTreeMap<u64, WeakShared<GemObj>>>,
    mmap_alloc: Mutex<GemMmapAlloc, GemMmapAllocInv>,
    flinks: Mutex<DrmFlinkTable, DrmFlinkInv>,
}

fn build_scanout_modes(pw: u16, ph: u16) -> Vec<ModeInfo> {
    let pref = ModeInfo::standard(pw, ph, true);
    let mut modes = Vec::new();
    modes.push(pref);
    let stds = [(1920u16, 1200u16), (1920, 1080), (1280, 800), (1024, 768), (800, 600), (640, 480)];
    let mut i: usize = 0;
    while i < 6
        invariant
            0usize <= i <= 6usize,
        decreases 6usize - i,
    {
        let (w, h) = stds[i];
        if w != pw || h != ph {
            modes.push(ModeInfo::standard(w, h, false));
        }
        i += 1;
    }
    modes
}

impl DrmCard {
    fn new(gpu: Arc<VirtioGpu>) -> Shared<Self> {
        let num_scanouts = if gpu.num_scanouts < 1 {
            1
        } else if gpu.num_scanouts > MAX_SCANOUTS {
            MAX_SCANOUTS
        } else {
            gpu.num_scanouts
        };
        let infos = gpu.scanouts_info();
        let mut blobs = BTreeMap::new();
        let primary_fmt_blob = alloc_global_nonzero_id(&NEXT_BLOB_ID, BLOB_ID_MIN);
        blobs.insert(
            primary_fmt_blob,
            build_in_formats_blob(&[DRM_FORMAT_XRGB8888, DRM_FORMAT_ARGB8888, DRM_FORMAT_XBGR8888, DRM_FORMAT_ABGR8888]),
        );
        let cursor_fmt_blob = alloc_global_nonzero_id(&NEXT_BLOB_ID, BLOB_ID_MIN);
        blobs.insert(cursor_fmt_blob, build_in_formats_blob(&[DRM_FORMAT_ARGB8888]));

        let mut default_gamma: Vec<u16> = Vec::with_capacity(256);
        let mut gi: usize = 0;
        while gi < 256
            invariant
                0usize <= gi <= 256usize,
                default_gamma@.len() == gi as int,
            decreases 256usize - gi,
        {
            default_gamma.push(((gi * 65535) / 255) as u16);
            gi += 1;
        }
        let mut outputs: Vec<ScanoutKms> = Vec::with_capacity(num_scanouts as usize);
        let mut s: u32 = 0;
        while s < num_scanouts
            invariant
                0u32 <= s <= num_scanouts,
                1u32 <= num_scanouts <= MAX_SCANOUTS,
                default_gamma@.len() == 256usize,
                outputs@.len() == s as int,
                forall|i: int| 0 <= i < outputs@.len() ==> (
                    outputs@[i].gamma_r@.len() == 256usize
                    && outputs@[i].gamma_g@.len() == 256usize
                    && outputs@[i].gamma_b@.len() == 256usize
                ),
            decreases num_scanouts - s,
        {
            let info = if (s as usize) < infos.len() {
                infos[s as usize]
            } else {
                ScanoutInfo {
                    x: 0,
                    y: 0,
                    width: if s == 0 { 1280 } else { 0 },
                    height: if s == 0 { 800 } else { 0 },
                    enabled: s == 0,
                    flags: 0,
                }
            };
            let (pw, ph) = if info.width > 0 && info.height > 0 { (info.width, info.height) } else { (1280, 800) };
            let pref = ModeInfo::standard(pw as u16, ph as u16, true);
            let modes = build_scanout_modes(pw as u16, ph as u16);
            let edid = gpu.edid_for(s);
            let edid_blob = if !edid.is_empty() {
                let id = alloc_global_nonzero_id(&NEXT_BLOB_ID, BLOB_ID_MIN);
                blobs.insert(id, edid);
                id
            } else {
                0
            };
            let crtc_mode_blob = alloc_global_nonzero_id(&NEXT_BLOB_ID, BLOB_ID_MIN);
            let mode_bytes_arr = pref.to_bytes();
            let mut mode_bytes_vec = Vec::with_capacity(68);
            let mut mbi: usize = 0;
            while mbi < 68
                invariant
                    0usize <= mbi <= 68usize,
                decreases 68usize - mbi,
            {
                mode_bytes_vec.push(mode_bytes_arr[mbi]);
                mbi += 1;
            }
            blobs.insert(crtc_mode_blob, mode_bytes_vec);
            outputs.push(ScanoutKms {
                connected: if s == 0 { true } else { info.enabled },
                conn_crtc_id: 0,
                conn_dpms: 0,
                crtc_active: 0,
                crtc_fb_id: 0,
                crtc_x: 0,
                crtc_y: 0,
                crtc_mode_blob,
                mode: pref,
                modes,
                edid_blob,
                gamma_r: default_gamma.clone(),
                gamma_g: default_gamma.clone(),
                gamma_b: default_gamma.clone(),
                primary: PlaneState::zero(false),
                cursor: PlaneState::zero(true),
                scanout_res: 0,
                scanout_w: 0,
                scanout_h: 0,
                cursor_res: 0,
            });
            s += 1;
        }

        let kms = KmsState {
            num_scanouts,
            outputs,
            fbs: BTreeMap::new(),
            blobs,
            primary_fmt_blob,
            cursor_fmt_blob,
            master: None,
            leases: BTreeMap::new(),
            next_lease_id: 1,
        };
        Shared::new(Self {
            gpu,
            kms: Mutex::new_inv(&DRM_KMS_CLASS, kms),
            mmap_index: Mutex::new(&DRM_MMAP_CLASS, BTreeMap::new()),
            mmap_alloc: Mutex::new_inv(&DRM_MMAP_ALLOC_CLASS, GemMmapAlloc::new()),
            flinks: Mutex::new_inv(&DRM_FLINK_CLASS, DrmFlinkTable::new()),
        })
    }

    fn alloc_gem(
        card: &Shared<Self>,
        width: u32,
        height: u32,
        _pitch: u32,
        size: u64,
        is_3d: bool,
    ) -> Result<Shared<GemObj>, i32> {
        let clamped_sz = if size < PAGE { PAGE } else { size };
        let aligned = match checked_page_up(clamped_sz) {
            Some(s) => s,
            None => return Err(ENOMEM),
        };
        if aligned > MAX_GEM_SIZE { return Err(ENOMEM); }
        let cg_pid = match crate::process::current_process() {
            Some(p) => {
                crate::cgroup::charge_anon(p.pid, aligned)?;
                p.pid
            }
            None => 0u32,
        };
        let npages = (aligned / PAGE) as usize;
        let mut pages = Vec::with_capacity(npages);
        let mut pi: usize = 0;
        while pi < npages
            invariant
                0usize <= pi <= npages,
                pages@.len() == pi,
            decreases npages - pi,
        {
            let f = match Frame::new_zeroed() {
                Some(fr) => fr,
                None => {
                    if cg_pid != 0 {
                        crate::cgroup::uncharge_anon(cg_pid, aligned);
                    }
                    return Err(ENOMEM);
                }
            };
            pages.push(Shared::new(f));
            pi += 1;
        }
        let mut ma = card.mmap_alloc.lock_inv();
        let alloc_res = ma.borrow_mut().alloc(aligned);
        ma.unlock();
        let (mmap_offset, alloc_sz, alloc_npages) = match alloc_res {
            Ok(v) => v,
            Err(e) => {
                if cg_pid != 0 {
                    crate::cgroup::uncharge_anon(cg_pid, aligned);
                }
                return Err(e);
            }
        };
        let res_id = alloc_global_nonzero_id(&NEXT_RES_ID, 1);
        let obj_id = alloc_global_nonzero_u64(&NEXT_GEM_OBJ_ID);
        let meta = GemMeta {
            obj_id,
            res_id,
            size: alloc_sz,
            mmap_offset,
            npages: alloc_npages,
        };
        proof {
            assert(meta.wf());
        }
        let gem = Shared::new(GemObj {
            meta,
            res_id,
            size: alloc_sz,
            width,
            height,
            is_3d,
            is_blob: AtomicBoolCell::new(false),
            host_created: AtomicBoolCell::new(false),
            pages: Arc::new(pages),
            mmap_offset,
            flink: AtomicU32Cell::new(0),
            cg_pid,
            resv: SpinLock::new(&DRM_RESV_CLASS, (Vec::new(), Vec::new())),
            gpu: card.gpu.clone(),
            card: Shared::downgrade(card),
        });
        card.mmap_index.lock().insert(mmap_offset, Shared::downgrade(&gem));
        Ok(gem)
    }
}

struct DrmHotplugHook;
impl crate::virtio_gpu::HotplugHook for DrmHotplugHook {
    fn on_hotplug(&self) {
        drm_hotplug_cb();
    }
}
exec static DRM_HOTPLUG_HOOK: DrmHotplugHook = DrmHotplugHook;

fn drm_hotplug_cb() {
    let Some(card) = CARD.lock_irqsave().clone() else { return };
    let infos = card.gpu.scanouts_info();
    {
        let mut kg = card.kms.lock_inv();
        let k = kg.borrow_mut();
        let mut s: usize = 0;
        while s < k.num_scanouts as usize && s < k.outputs.len()
            invariant
                0usize <= s <= k.outputs@.len(),
                k.wf(),
            decreases k.outputs@.len() - s,
        {
            if s >= infos.len() { break; }
            let info = infos[s];
            let connected = if s == 0 { true } else { info.enabled };
            let (pw, ph) = if info.width > 0 && info.height > 0 { (info.width, info.height) } else { (1280, 800) };
            let modes = build_scanout_modes(pw as u16, ph as u16);
            let edid = card.gpu.edid_for(s as u32);
            let new_edid_blob = if !edid.is_empty() {
                let id = alloc_global_nonzero_id(&NEXT_BLOB_ID, BLOB_ID_MIN);
                k.blobs.insert(id, edid);
                id
            } else { 0 };
            let mut o = k.outputs[s].clone();
            o.connected = connected;
            o.modes = modes;
            if new_edid_blob != 0 { o.edid_blob = new_edid_blob; }
            vfs::vops::vec_set(&mut k.outputs, s, o);
            s += 1;
        }
    }
    let hook = *DRM_UEVENT_HOOK.lock_irqsave();
    if let Some(cb) = hook {
        cb.call("HOTPLUG=1");
    }
}

pub fn init(gpu: Arc<VirtioGpu>) {
    let mut g = CARD.lock_irqsave();
    if g.is_none() {
        *g = Some(DrmCard::new(gpu));
    }
    vfs::vops::drop_val(g);
    crate::virtio_gpu::set_hotplug_hook(&DRM_HOTPLUG_HOOK);
}

pub struct DrmNode {
    pub is_render: bool,
}

impl CharDevice for DrmNode {
    fn read(&self, _: u64, _: &mut [u8], _: bool) -> vfs::Result<usize> { Err(EINVAL) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
}

const DRM_DEV_ID_TAG: u64 = 1u64 << 62;

impl CharDeviceNode for DrmNode {
    fn open(&self, _flags: u32) -> vfs::Result<Option<vfs::CharDeviceHandle>> {
        let Some(card) = CARD.lock_irqsave().clone() else { return Err(ENODEV) };
        let f = DrmFile::new(card, self.is_render, 0);
        DRM_STAT_OPENS.fetch_add(1);
        Ok(Some(vfs::CharDeviceHandle::new(Arc::new(DrmFileHandle(f)))))
    }
}

struct DrmFileHandle(Shared<DrmFile>);

pub struct DrmFile {
    client_id: u32,
    lessee_id: u32,
    is_render: bool,
    authenticated: AtomicBoolCell,
    pid: u64,
    uid: u64,
    client_name: Mutex<String>,
    card: Shared<DrmCard>,
    handles: Mutex<GemHandleTable, GemHandleInv>,
    syncobjs: Mutex<BTreeMap<u32, Shared<SyncObj>>>,
    next_syncobj: AtomicU32Cell,
    owned_fbs: Mutex<BTreeMap<u32, ()>>,
    ctx_id: Mutex<Option<u32>>,
    capset_id: AtomicU32Cell,
    num_rings: AtomicU32Cell,
    poll_rings_mask: AtomicU64Cell,
    client_caps: AtomicU32Cell,
    events: SpinLock<VecDeque<Vec<u8>>>,
    wq: WaitQueue,
    attached_res: Mutex<Vec<u32>>,
}

fn kms_clear_fb_refs(k: &mut KmsState, fb_id: u32)
    requires
        old(k).wf(),
    ensures
        final(k).wf(),
{
    let mut s: usize = 0;
    while s < k.outputs.len()
        invariant
            0usize <= s <= k.outputs@.len(),
            k.wf(),
        decreases k.outputs@.len() - s,
    {
        let mut o = k.outputs[s].clone();
        let mut dirty = false;
        if o.crtc_fb_id == fb_id { o.crtc_fb_id = 0; dirty = true; }
        if o.primary.fb_id == fb_id { o.primary.fb_id = 0; dirty = true; }
        if o.cursor.fb_id == fb_id { o.cursor.fb_id = 0; dirty = true; }
        if dirty { vfs::vops::vec_set(&mut k.outputs, s, o); }
        s += 1;
    }
}

fn drm_copy_version_field(buf: &mut [u8], len_off: usize, ptr_off: usize, val: &[u8]) -> Result<(), i32>
    requires
        len_off + 8usize <= old(buf)@.len(),
        ptr_off + 8usize <= old(buf)@.len(),
    ensures
        final(buf)@.len() == old(buf)@.len(),
{
    let caller_len = r64(buf, len_off) as usize;
    let ptr = r64(buf, ptr_off);
    let n = if val.len() < caller_len { val.len() } else { caller_len };
    w64(buf, len_off, val.len() as u64);
    if n > 0 && ptr != 0 {
        drm_copy_to_user(ptr, &val[..n])?;
    }
    Ok(())
}

fn make_syncobj(signaled: bool) -> Shared<SyncObj> {
    let mut points = BTreeMap::new();
    if signaled {
        points.insert(0, DmaFence::new(true, "syncobj", "drm"));
    }
    Shared::new(SyncObj {
        inner: SpinLock::new(&DRM_SYNCOBJ_CLASS, SyncObjInner {
            points,
            signaled_point: 0,
            last_submitted: 0,
            eventfds: Vec::new(),
        }),
        wq: WaitQueue::with_class(&DRM_WQ_CLASS),
    })
}

exec static DRM_OWNED_FBS_CLASS: LockClass = LockClass::new("drm_owned_fbs");

impl DrmFile {
    fn new(card: Shared<DrmCard>, is_render: bool, lessee_id: u32) -> Shared<Self> {
        let cid = alloc_global_nonzero_id(&NEXT_CLIENT_ID, 1);
        let (pid, uid) = match crate::process::current_process() {
            Some(p) => (p.pid as u64, crate::perm::current_euid() as u64),
            None => (0u64, 0u64),
        };
        let mut is_master_auth = is_render || lessee_id != 0;
        if !is_render && lessee_id == 0 {
            let mut kg = card.kms.lock_inv();
            let k = kg.borrow_mut();
            if k.master.is_none() {
                k.master = Some(cid);
                is_master_auth = true;
            }
        }
        let f = Shared::new(Self {
            client_id: cid,
            lessee_id,
            is_render,
            authenticated: AtomicBoolCell::new(is_master_auth),
            pid,
            uid,
            client_name: Mutex::new(&DRM_CLIENT_META_CLASS, String::new()),
            card,
            handles: Mutex::new_inv(&DRM_HANDLES_CLASS, GemHandleTable::new()),
            syncobjs: Mutex::new(&DRM_SYNCOBJS_CLASS, BTreeMap::new()),
            next_syncobj: AtomicU32Cell::new(1),
            owned_fbs: Mutex::new(&DRM_OWNED_FBS_CLASS, BTreeMap::new()),
            ctx_id: Mutex::new(&DRM_CTX_CLASS, None),
            capset_id: AtomicU32Cell::new(0),
            num_rings: AtomicU32Cell::new(1),
            poll_rings_mask: AtomicU64Cell::new(0),
            client_caps: AtomicU32Cell::new(0),
            events: SpinLock::new(&DRM_EV_CLASS, VecDeque::new()),
            wq: WaitQueue::with_class(&DRM_WQ_CLASS),
            attached_res: Mutex::new(&DRM_CTX_RES_CLASS, Vec::new()),
        });
        let key = cid as usize;
        let mut df = DRM_FILES.lock();
        prune_dead_drm_files(&mut df);
        df.insert(key, Shared::downgrade(&f));
        f
    }

    fn install_handle(&self, gem: Shared<GemObj>) -> Result<u32, i32> {
        let meta = gem.meta;
        if !meta.check_wf() {
            return Err(EINVAL);
        }
        let res = {
            let mut g = self.handles.lock_inv();
            let r = g.borrow_mut().insert_new(meta, &gem);
            g.unlock();
            r
        };
        vfs::vops::drop_val(gem);
        res
    }

    fn lookup_gem(&self, h: u32) -> Result<(GemMeta, Shared<GemObj>), i32> {
        let g = self.handles.lock_inv();
        let res = g.borrow().lookup(h);
        g.unlock();
        match res {
            Some(v) => Ok(v),
            None => Err(ENOENT),
        }
    }

    fn remove_gem_handle(&self, h: u32) -> Result<(GemMeta, Shared<GemObj>), i32> {
        let mut g = self.handles.lock_inv();
        let res = g.borrow_mut().remove_handle(h);
        g.unlock();
        match res {
            Some(v) => Ok(v),
            None => Err(EINVAL),
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn alloc_syncobj(&self, obj: Shared<SyncObj>) -> u32 {
        let mut syncobjs = self.syncobjs.lock();
        let mut h = self.next_syncobj.load();
        loop {
            if h != 0 && !syncobjs.contains_key(&h) {
                self.next_syncobj.store(next_nonzero_id(h, 1));
                syncobjs.insert(h, obj);
                return h;
            }
            h = next_nonzero_id(h, 1);
        }
    }

    fn set_client_cap_bit(&self, bit: u32, on: bool) {
        if on { self.client_caps.fetch_or(bit); }
        else { self.client_caps.fetch_and(!bit); }
    }

    fn ensure_ctx_res(&self, res_id: Option<u32>, context_init: u32, name: &str) -> Result<u32, i32> {
        let cid = {
            let mut g = self.ctx_id.lock();
            match *g {
                Some(id) => id,
                None => {
                    let id = alloc_global_nonzero_id(&NEXT_CTX_ID, 1);
                    self.card.gpu.ctx_create(id, context_init, name)?;
                    *g = Some(id);
                    id
                }
            }
        };
        if let Some(rid) = res_id {
            let mut att = self.attached_res.lock();
            if !vec_contains_u32(&att, rid) {
                self.card.gpu.ctx_attach_resource(cid, rid)?;
                att.push(rid);
            }
        }
        Ok(cid)
    }

    fn has_obj_access(&self, k: &KmsState, obj_id: u32) -> bool {
        if self.lessee_id != 0 {
            let Some(l) = k.leases.get(&self.lessee_id) else { return false };
            return !l.revoked && vec_contains_u32(&l.objects, obj_id);
        }
        let lids = vfs::vops::btree_keys(&k.leases);
        let mut li: usize = 0;
        while li < lids.len()
            invariant 0usize <= li <= lids@.len(),
            decreases lids@.len() - li,
        {
            if let Some(l) = k.leases.get(&lids[li]) {
                if !l.revoked && vec_contains_u32(&l.objects, obj_id) {
                    return false;
                }
            }
            li += 1;
        }
        true
    }
}

/// drm_gem_mmap()'s ownership test: an open DRM file maps a GEM object only
/// through a handle it holds for it (drm_vma_node_is_allowed()), else EACCES.
pub fn drm_mmap_owner_check(handles: &GemHandleTable, obj_id: u64) -> (r: Result<(), i32>)
    requires
        handles.wf(),
    ensures
        r.is_ok() <==> handles.spec_has_obj(obj_id),
        r.is_err() ==> r == Err::<(), i32>(vfs::errno::EACCES),
{
    match handles.find_by_obj(obj_id) {
        Some(_) => Ok(()),
        None => Err(vfs::errno::EACCES),
    }
}

pub fn mmap_chr(dev: &vfs::CharDeviceHandle, off: u64, len: u64) -> Option<Result<(&'static str, Arc<Vec<Shared<Frame>>>, usize), i32>> {
    let id = dev.dev_id()?;
    if id & DRM_DEV_ID_TAG == 0 { return None; }
    let key = (id & !DRM_DEV_ID_TAG) as usize;
    let f = {
        let df = DRM_FILES.lock();
        match df.get(&key) {
            Some(w) => w.upgrade(),
            None => None,
        }
    }?;
    let (best_k, w_opt) = {
        let idx = f.card.mmap_index.lock();
        let mut best_k: u64 = 0;
        let mut found_any = false;
        let idx_keys = vfs::vops::btree_keys(&*idx);
        let mut iki: usize = 0;
        while iki < idx_keys.len()
            invariant 0usize <= iki <= idx_keys@.len(),
            decreases idx_keys@.len() - iki,
        {
            let k = idx_keys[iki];
            if k <= off && (!found_any || k >= best_k) {
                found_any = true;
                best_k = k;
            }
            iki += 1;
        }
        if !found_any { return Some(Err(EINVAL)); }
        let w = match idx.get(&best_k) {
            Some(w) => Some(w.clone()),
            None => None,
        };
        (best_k, w)
    };
    let gem_opt = match w_opt {
        Some(w) => w.upgrade(),
        None => None,
    };
    let Some(gem) = gem_opt else { return Some(Err(EINVAL)); };
    if gem.mmap_offset != best_k {
        {
            let mut idx = f.card.mmap_index.lock();
            let dead = match idx.get(&best_k) {
                Some(w) => w.strong_count() == 0,
                None => false,
            };
            if dead {
                idx.remove(&best_k);
            }
        }
        return Some(Err(EINVAL));
    }
    let allowed = {
        let hg = f.handles.lock_inv();
        let ok = drm_mmap_owner_check(hg.borrow(), gem.meta.obj_id);
        hg.unlock();
        ok
    };
    if let Err(e) = allowed {
        return Some(Err(e));
    }
    Some(match validate_gem_mmap_range(gem.mmap_offset, gem.size, gem.pages.len(), off, len) {
        Ok(pfn_off) => Ok(("[drm]", gem.pages.clone(), pfn_off)),
        Err(e) => Err(e),
    })
}

impl DrmFile {
    fn dev_id_inner(&self) -> Option<u64> {
        Some(DRM_DEV_ID_TAG | self.client_id as u64)
    }

    fn close_inner(&self) {
        DRM_STAT_CLOSES.fetch_add(1);
        let key = self.client_id as usize;
        DRM_FILES.lock().remove(&key);
        let fbs = vfs::vops::mem_replace(&mut *self.owned_fbs.lock(), BTreeMap::new());
        let mut dropped_fbs: Vec<Arc<Framebuffer>> = Vec::new();
        {
            let mut kg = self.card.kms.lock_inv();
            let k = kg.borrow_mut();
            if self.lessee_id != 0 {
                k.leases.remove(&self.lessee_id);
            } else if k.master == Some(self.client_id) {
                k.master = None;
            }
            let fb_ids = vfs::vops::btree_keys(&fbs);
            let mut fbi: usize = 0;
            while fbi < fb_ids.len()
                invariant
                    0usize <= fbi <= fb_ids@.len(),
                    k.wf(),
                decreases fb_ids@.len() - fbi,
            {
                let fb_id = fb_ids[fbi];
                if let Some(old_fb) = k.fbs.remove(&fb_id) {
                    dropped_fbs.push(old_fb);
                }
                kms_clear_fb_refs(k, fb_id);
                fbi += 1;
            }
            kg.unlock();
        }
        vfs::vops::drop_val(dropped_fbs);
        let res_list = vfs::vops::mem_replace(&mut *self.attached_res.lock(), Vec::new());
        if let Some(cid) = *self.ctx_id.lock() {
            let mut ri: usize = 0;
            while ri < res_list.len()
                invariant
                    0usize <= ri <= res_list@.len(),
                decreases res_list@.len() - ri,
            {
                let _ = self.card.gpu.ctx_detach_resource(cid, res_list[ri]);
                ri += 1;
            }
            let _ = self.card.gpu.ctx_destroy(cid);
        }
        let mut g = self.handles.lock_inv();
        let owned = g.borrow_mut().drain_all();
        g.unlock();
        vfs::vops::drop_val(owned);
    }

    fn poll_inner(&self) -> u16 {
        if self.events.lock_irqsave().len() == 0 { 0 } else { POLLIN }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn read_inner(&self, _off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> {
        loop
            invariant
                buf@.len() == old(buf)@.len(),
        {
            {
                let mut qg = self.events.lock_irqsave();
                let q = qg.borrow_mut();
                let first_len = match vfs::vops::vecdeque_front(q) {
                    Some(f) => Some(f.len()),
                    None => None,
                };
                if let Some(flen) = first_len {
                    if flen > buf.len() { return Err(EINVAL); }
                    let mut total = 0usize;
                    loop
                        invariant
                            0usize <= total <= buf@.len(),
                            buf@.len() == old(buf)@.len(),
                    {
                        let ev_len = match vfs::vops::vecdeque_front(q) {
                            Some(ev) => ev.len(),
                            None => break,
                        };
                        if ev_len > buf.len() - total { break; }
                        let Some(ev) = q.pop_front() else { break };
                        copy_bytes_at(buf, total, &ev, ev.len());
                        total += ev.len();
                    }
                    return Ok(total);
                }
            }
            if nonblock { return Err(EAGAIN); }
            if crate::signal::pending_for_current() { return Err(crate::signal::ERESTARTSYS); }
            self.wq.wait_until_interruptible(|| (self.events.lock_irqsave().len() != 0) || crate::signal::pending_for_current());
        }
    }

    fn ioctl_inner(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let ioc_type = (cmd >> 8) & 0xff;
        if ioc_type != b'd' as u32 { return Err(ENOTTY); }
        DRM_STAT_IOCTLS.fetch_add(1);
        let nr = cmd & 0xff;
        match nr {
            0x00 => { // VERSION
                let mut req = [0u8; 64];
                drm_copy_from_user(&mut req, arg)?;
                w32(&mut req, 0, 0); w32(&mut req, 4, 1); w32(&mut req, 8, 0);
                drm_copy_version_field(&mut req, 16, 24, b"virtio_gpu")?;
                drm_copy_version_field(&mut req, 32, 40, b"0")?;
                drm_copy_version_field(&mut req, 48, 56, b"virtio GPU")?;
                drm_copy_to_user(arg, &req)?;
                Ok(0)
            }
            0x01 => { // GET_UNIQUE
                let mut req = [0u8; 16];
                drm_copy_from_user(&mut req, arg)?;
                let mut unique = String::from("pci:");
                unique.push_str(self.card.gpu.bdf.as_str());
                let ub = unique.as_str().as_bytes();
                let caller_len = r64(&req, 0) as usize;
                let ptr = r64(&req, 8);
                if caller_len >= ub.len() && ptr != 0 { drm_copy_to_user(ptr, ub)?; }
                w64(&mut req, 0, ub.len() as u64);
                drm_copy_to_user(arg, &req)?;
                Ok(0)
            }
            0x02 => {
                if write_val(arg, &self.client_id).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x05 => { // GET_CLIENT (40 bytes)
                let mut b = [0u8; 40];
                drm_copy_from_user(&mut b, arg)?;
                let idx = r32(&b, 0) as i32;
                if idx < 0 { return Err(EINVAL); }
                let live: Vec<Shared<DrmFile>> = {
                    let mut df = DRM_FILES.lock();
                    prune_dead_drm_files(&mut df);
                    let mut list = Vec::new();
                    let df_keys = vfs::vops::btree_keys(&df);
                    let mut dki: usize = 0;
                    while dki < df_keys.len()
                        invariant 0usize <= dki <= df_keys@.len(),
                        decreases df_keys@.len() - dki,
                    {
                        if let Some(w) = df.get(&df_keys[dki]) {
                            if let Some(c) = w.upgrade() {
                                list.push(c);
                            }
                        }
                        dki += 1;
                    }
                    list
                };
                if (idx as usize) >= live.len() { return Err(EINVAL); }
                let c = &live[idx as usize];
                w32(&mut b, 4, c.authenticated.load() as u32);
                w64(&mut b, 8, c.pid);
                w64(&mut b, 16, c.uid);
                w64(&mut b, 24, c.client_id as u64);
                w64(&mut b, 32, 0);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x06 => { // GET_STATS (248 bytes)
                let mut b = [0u8; 248];
                w64(&mut b, 0, 3); // count
                w64(&mut b, 8, DRM_STAT_OPENS.load()); w32(&mut b, 16, 1);
                w64(&mut b, 24, DRM_STAT_CLOSES.load()); w32(&mut b, 32, 2);
                w64(&mut b, 40, DRM_STAT_IOCTLS.load()); w32(&mut b, 48, 3);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x07 => { // SET_VERSION
                let mut sv = [0i32; 4];
                let mut i: usize = 0;
                while i < 4
                    invariant
                        0usize <= i <= 4usize,
                    decreases 4usize - i,
                {
                    sv[i] = match read_val::<i32>(arg.wrapping_add((i as u64) * 4)) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    i += 1;
                }
                if sv[0] != -1 && (sv[0] != 1 || sv[1] < 0 || sv[1] > 4) { return Err(EINVAL); }
                if sv[2] != -1 && (sv[2] != 0 || sv[3] < 0 || sv[3] > 1) { return Err(EINVAL); }
                if write_val(arg, &[1i32, 4, 0, 1]).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x09 => { // GEM_CLOSE
                let handle = match read_val::<u32>(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let removed = self.remove_gem_handle(handle)?;
                vfs::vops::drop_val(removed);
                Ok(0)
            }
            0x0a => { // GEM_FLINK
                let mut req: [u32; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let (meta, gem) = self.lookup_gem(req[0])?;
                let cur = gem.flink.load();
                req[1] = if cur != 0 {
                    cur
                } else {
                    if !meta.check_wf() { return Err(EINVAL); }
                    let mut fl = self.card.flinks.lock_inv();
                    let res = fl.borrow_mut().assign_or_get(meta, &gem, &NEXT_FLINK);
                    fl.unlock();
                    res?
                };
                if write_val(arg, &req).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x0b => { // GEM_OPEN
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                let mut fl = self.card.flinks.lock_inv();
                let open_res = fl.borrow_mut().lookup_open(r32(&b, 0));
                fl.unlock();
                let (meta, gem) = match open_res {
                    Some(v) => v,
                    None => return Err(ENOENT),
                };
                let size = meta.size;
                let h = self.install_handle(gem)?;
                w32(&mut b, 4, h);
                w64(&mut b, 8, size);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x0c => { // GET_CAP
                let mut req: [u64; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                req[1] = match req[0] {
                    1 => 1, 2 => 1, 3 => 24, 4 => 0, 5 => 3, 6 => 1, 7 => 0,
                    8 | 9 => 64, 0x10 => 1, 0x11 => 0, 0x12 => 1, 0x13 => 1, 0x14 => 1, 0x15 => 0,
                    _ => return Err(EINVAL),
                };
                if write_val(arg, &req).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x0d => { // SET_CLIENT_CAP
                let req: [u64; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let cap = req[0];
                let val = req[1];
                match cap {
                    1 => { if val > 1 { return Err(EINVAL); } self.set_client_cap_bit(CCAP_STEREO_3D, val != 0); }
                    2 => { if val > 1 { return Err(EINVAL); } self.set_client_cap_bit(CCAP_UNIVERSAL_PLANES, val != 0); }
                    3 => {
                        if self.is_render { return Err(EOPNOTSUPP); }
                        if val > 2 { return Err(EINVAL); }
                        self.set_client_cap_bit(CCAP_ATOMIC | CCAP_UNIVERSAL_PLANES | CCAP_ASPECT_RATIO, val != 0);
                    }
                    4 => { if val > 1 { return Err(EINVAL); } self.set_client_cap_bit(CCAP_ASPECT_RATIO, val != 0); }
                    6 => {
                        if val > 1 || (self.client_caps.load() & CCAP_ATOMIC == 0) { return Err(EINVAL); }
                        self.set_client_cap_bit(CCAP_CURSOR_HOTSPOT, val != 0);
                    }
                    _ => return Err(EINVAL),
                }
                Ok(0)
            }
            0x10 => Err(EINVAL),
            0x11 => { // AUTH_MAGIC
                let magic: u32 = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    if k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                        return Err(EACCES);
                    }
                }
                let mut df = DRM_FILES.lock();
                prune_dead_drm_files(&mut df);
                let df_keys = vfs::vops::btree_keys(&df);
                let mut dki: usize = 0;
                while dki < df_keys.len()
                    invariant 0usize <= dki <= df_keys@.len(),
                    decreases df_keys@.len() - dki,
                {
                    if let Some(w) = df.get(&df_keys[dki]) {
                        if let Some(c) = w.upgrade() {
                            if c.client_id == magic {
                                c.authenticated.store(true);
                                return Ok(0);
                            }
                        }
                    }
                    dki += 1;
                }
                Err(EINVAL)
            }
            0x1e => { // SET_MASTER
                if self.is_render || self.lessee_id != 0 { return Err(EINVAL); }
                let mut kg = self.card.kms.lock_inv();
                let k = kg.borrow_mut();
                if let Some(cur) = k.master {
                    if cur != self.client_id && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) { return Err(EACCES); }
                }
                k.master = Some(self.client_id);
                self.authenticated.store(true);
                Ok(0)
            }
            0x1f => { // DROP_MASTER
                if self.is_render || self.lessee_id != 0 { return Err(EINVAL); }
                let mut kg = self.card.kms.lock_inv();
                let k = kg.borrow_mut();
                if k.master == Some(self.client_id) { k.master = None; }
                Ok(0)
            }
            0x2d => { // PRIME_HANDLE_TO_FD
                let mut req: [u32; 3] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                if req[1] & !(crate::process::O_CLOEXEC | crate::process::O_RDWR) != 0 { return Err(EINVAL); }
                let (_, gem) = self.lookup_gem(req[0])?;
                req[2] = install_anon(AnonHandle::DmaBuf(Arc::new(DmaBuf::from_gem(gem))), req[1])? as u32;
                if write_val(arg, &req).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x2e => { // PRIME_FD_TO_HANDLE
                let mut req: [u32; 3] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let f = crate::syscall::file(req[2] as i32)?;
                let crate::process::Kind::Anon(a) = &f.kind else { return Err(EINVAL) };
                let Some(db) = a.as_dmabuf() else { return Err(EINVAL) };
                let Some(gem) = db.as_gem() else { return Err(EINVAL) };
                let target_obj_id = gem.meta.obj_id;
                let g = self.handles.lock_inv();
                let existing = g.borrow().find_by_obj(target_obj_id);
                g.unlock();
                req[0] = match existing {
                    Some(h) => h,
                    None => self.install_handle(gem.clone())?,
                };
                if write_val(arg, &req).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x3a..=0x3c => self.ioctl_vblank_seq(nr, arg),
            0xd1 => { // SET_CLIENT_NAME
                let req: [u64; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let len = req[0] as usize;
                if len > 64 { return Err(EINVAL); }
                let mut buf = vfs::vops::vec_zeroed(len);
                if len > 0 {
                    drm_copy_from_user(&mut buf, req[1])?;
                    if bytes_contains_zero(&buf) { return Err(EINVAL); }
                }
                let Ok(nm) = vfs::vops::bytes_to_utf8_string(buf) else { return Err(EINVAL) };
                *self.client_name.lock() = nm;
                Ok(0)
            }
            0xd2 => { // GEM_CHANGE_HANDLE
                let req: [u32; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let mut g = self.handles.lock_inv();
                let res = g.borrow_mut().change_handle(req[0], req[1]);
                g.unlock();
                res?;
                Ok(0)
            }
            0xbf..=0xc5 | 0xca..=0xcd | 0xcf => self.ioctl_syncobj(nr, arg),
            0xc7..=0xc9 => self.ioctl_lease(nr, arg),
            0x41..=0x4b => self.ioctl_virtgpu(nr - 0x40, arg),
            0xa0..=0xbe | 0xce | 0xd0 => {
                if self.is_render && nr != 0xb2 && nr != 0xb3 && nr != 0xb4 { return Err(EACCES); }
                self.ioctl_kms(nr, arg)
            }
            _ => Err(EINVAL),
        }
    }
}

impl CharDevice for DrmFileHandle {
    fn dev_id(&self) -> Option<u64> { self.0.dev_id_inner() }
    fn close(&self) { self.0.close_inner(); }
    fn poll(&self) -> u16 { self.0.poll_inner() }
    fn read(&self, off: u64, buf: &mut [u8], nonblock: bool) -> vfs::Result<usize> { self.0.read_inner(off, buf, nonblock) }
    fn write(&self, _: u64, _: &[u8]) -> vfs::Result<usize> { Err(EINVAL) }
    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> { self.0.ioctl_inner(cmd, arg) }
}

impl DrmFile {
    fn ioctl_vblank_seq(&self, nr: u32, arg: u64) -> R {
        let now = crate::time::now_ns();
        let cur_seq = vblank_seq_at(now);
        match nr {
            0x3a => { // WAIT_VBLANK
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                let ty = r32(&b, 0);
                let req_seq = r32(&b, 4);
                let user_data = r64(&b, 8);
                let num_sc = self.card.kms.lock_inv().borrow().num_scanouts;
                let (crtc_idx, target, want_event) = plan_wait_vblank(ty, req_seq, cur_seq, num_sc)?;
                let cid = crtc_id_for(crtc_idx);
                let deadline = vblank_ts_for_seq(target);
                if want_event {
                    let item = PendingVblank {
                        deadline_ns: deadline, seq: target as u32, crtc_id: cid, event_type: 1,
                        user_data,
                        file: drm_file_weak(self.client_id),
                        fence: None,
                    };
                    if now >= deadline {
                        let ev = build_vblank_event_bytes(1, user_data, target, cid, now);
                        self.events.lock_irqsave().push_back(ev);
                        self.wq.wake_all();
                        global_poll_hub().notify();
                    } else {
                        PENDING_VBLANKS.lock_irqsave().push(item);
                        crate::time::start_timer(deadline - now, crate::time::Action::call(drm_vblank_tick));
                    }
                    w32(&mut b, 0, ty);
                    w32(&mut b, 4, target as u32);
                    drm_copy_to_user(arg, &b)?;
                    return Ok(0);
                }
                if deadline > now {
                    if !crate::time::sleep_until_interruptible(deadline) {
                        return Err(crate::signal::ERESTARTSYS);
                    }
                }
                let fin = crate::time::now_ns();
                w32(&mut b, 0, ty);
                w32(&mut b, 4, vblank_seq_at(fin) as u32);
                w64(&mut b, 8, fin / 1_000_000_000);
                w64(&mut b, 16, (fin % 1_000_000_000) / 1000);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x3b => { // CRTC_GET_SEQUENCE
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                let cid = r32(&b, 0);
                let active = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let Some(KmsObjClass::Crtc(s)) = classify_kms_obj(cid, k.num_scanouts) else { return Err(ENOENT) };
                    k.outputs[s as usize].crtc_active
                };
                w32(&mut b, 4, active);
                w64(&mut b, 8, cur_seq);
                w64(&mut b, 16, vblank_ts_for_seq(cur_seq));
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            _ => { // 0x3c CRTC_QUEUE_SEQUENCE
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                let cid = r32(&b, 0);
                {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    if !matches!(classify_kms_obj(cid, k.num_scanouts), Some(KmsObjClass::Crtc(_))) {
                        return Err(ENOENT);
                    }
                }
                let flags = r32(&b, 4);
                let target = plan_crtc_queue_seq(flags, r64(&b, 8), cur_seq)?;
                let user_data = r64(&b, 16);
                let deadline = vblank_ts_for_seq(target);
                w64(&mut b, 8, target);
                drm_copy_to_user(arg, &b)?;
                if now >= deadline {
                    let ev = build_vblank_event_bytes(3, user_data, target, cid, now);
                    self.events.lock_irqsave().push_back(ev);
                    self.wq.wake_all();
                    global_poll_hub().notify();
                } else {
                    let item = PendingVblank {
                        deadline_ns: deadline, seq: target as u32, crtc_id: cid, event_type: 3,
                        user_data,
                        file: drm_file_weak(self.client_id),
                        fence: None,
                    };
                    PENDING_VBLANKS.lock_irqsave().push(item);
                    crate::time::start_timer(deadline - now, crate::time::Action::call(drm_vblank_tick));
                }
                Ok(0)
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn ioctl_syncobj(&self, nr: u32, arg: u64) -> R {
        match nr {
            0xbf => {
                // CREATE
                let mut req: [u32; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                if (req[1] & !1) != 0 { return Err(EINVAL); }
                req[0] = self.alloc_syncobj(make_syncobj(req[1] & 1 != 0));
                if write_val(arg, &req).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0xc0 => {
                // DESTROY
                let req: [u32; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                if req[1] != 0 { return Err(EINVAL); }
                if self.syncobjs.lock().remove(&req[0]).is_none() { return Err(ENOENT); }
                Ok(0)
            }
            0xc1 => {
                // HANDLE_TO_FD: handle(4), flags(4), fd(4), pad(4), point(8)
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                if r32(&b, 12) != 0 { return Err(EINVAL); }
                let flags = r32(&b, 4);
                if (flags & !3) != 0 { return Err(EINVAL); }
                let pt = if (flags & 2) != 0 { r64(&b, 16) } else { 0 };
                let obj = match self.syncobjs.lock().get(&r32(&b, 0)) {
                    Some(o) => o.clone(),
                    None => return Err(ENOENT),
                };
                let fd = if (flags & 1) != 0 {
                    let f_opt = {
                        let g = obj.inner.lock_irqsave();
                        syncobj_pick_fence(&g, pt)
                    };
                    let Some(f) = f_opt else { return Err(EINVAL) };
                    let mut nm = [0u8; 32];
                    copy_bytes_at(&mut nm, 0, b"syncobj\0", 8);
                    let mut fvec = Vec::new();
                    fvec.push(f);
                    SyncFile::new_fd(nm, fvec)?
                } else {
                    if r64(&b, 16) != 0 { return Err(EINVAL); }
                    let sfd = Shared::new(SyncObjFd(obj));
                    let key = Shared::id(&sfd) as usize;
                    let h = AnonHandle::SyncObjFd(Arc::new(SyncObjFdHandle(sfd.clone())));
                    {
                        let mut m = SYNC_OBJ_FDS.lock();
                        prune_dead_sync_obj_fds(&mut m);
                        m.insert(key, Shared::downgrade(&sfd));
                    }
                    install_anon(h, crate::process::O_CLOEXEC)? as i32
                };
                w32(&mut b, 8, fd as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xc2 => {
                // FD_TO_HANDLE: handle(4), flags(4), fd(4), pad(4), point(8)
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                if r32(&b, 12) != 0 { return Err(EINVAL); }
                let flags = r32(&b, 4);
                if (flags & !3) != 0 { return Err(EINVAL); }
                let fd = r32(&b, 8) as i32;
                let f = crate::syscall::file(fd)?;
                let crate::process::Kind::Anon(a) = &f.kind else { return Err(EINVAL) };
                if (flags & 1) != 0 {
                    let pt = if (flags & 2) != 0 { r64(&b, 16) } else { 0 };
                    let Some(sf) = lookup_sync_file_from_anon(a) else { return Err(EINVAL) };
                    let obj = match self.syncobjs.lock().get(&r32(&b, 0)) {
                        Some(o) => o.clone(),
                        None => return Err(ENOENT),
                    };
                    let sf_fences = &sf.fences;
                    let fence = if sf_fences.len() == 1 {
                        sf_fences[0].clone()
                    } else {
                        let sig = fences_all_signaled(sf_fences);
                        DmaFence::new(sig, "sync_file", "drm")
                    };
                    SyncObj::set_point(&obj, pt, fence);
                    return Ok(0);
                }
                if r64(&b, 16) != 0 { return Err(EINVAL); }
                let Some(sfd) = lookup_sync_obj_fd_from_anon(a) else { return Err(EINVAL) };
                w32(&mut b, 0, self.alloc_syncobj(sfd.0.clone()));
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xc3 | 0xca => {
                // WAIT / TIMELINE_WAIT
                let timeline = nr == 0xca;
                let mut b = [0u8; 48];
                let sz = if timeline { 48usize } else { 40usize };
                if timeline {
                    drm_copy_from_user(&mut b, arg)?;
                } else {
                    let mut b40 = [0u8; 40];
                    drm_copy_from_user(&mut b40, arg)?;
                    copy_bytes_at(&mut b, 0, &b40, 40);
                }
                let hptr = r64(&b, 0);
                let pptr = if timeline { r64(&b, 8) } else { 0 };
                let timeout_ns = if timeline { r64(&b, 16) as i64 } else { r64(&b, 8) as i64 };
                let count = (if timeline { r32(&b, 24) } else { r32(&b, 16) }) as usize;
                let flags = if timeline { r32(&b, 28) } else { r32(&b, 20) };
                let deadline_hint = if timeline { r64(&b, 40) } else { r64(&b, 32) };
                syncobj_validate_wait_flags(flags, timeline)?;
                if count == 0 { return Ok(0); }
                if count > 256 { return Err(EINVAL); }
                let wait_all = (flags & SYNCOBJ_WAIT_ALL) != 0;
                let wait_for_submit = (flags & SYNCOBJ_WAIT_FOR_SUBMIT) != 0;
                let wait_avail = (flags & SYNCOBJ_WAIT_AVAILABLE) != 0;
                let mut objs = Vec::with_capacity(count);
                let mut pts = Vec::with_capacity(count);
                {
                    let s = self.syncobjs.lock();
                    let mut i: usize = 0;
                    while i < count
                        invariant
                            0usize <= i <= count,
                            count <= 256usize,
                            objs@.len() == i as int,
                            pts@.len() == i as int,
                        decreases count - i,
                    {
                        let h = match read_val::<u32>(hptr.wrapping_add((i as u64) * 4)) {
                            Ok(v) => v,
                            Err(_) => return Err(EFAULT),
                        };
                        let pt = if timeline && pptr != 0 {
                            match read_val::<u64>(pptr.wrapping_add((i as u64) * 8)) {
                                Ok(v) => v,
                                Err(_) => return Err(EFAULT),
                            }
                        } else { 0 };
                        let obj = match s.get(&h) {
                            Some(o) => o.clone(),
                            None => return Err(ENOENT),
                        };
                        if (flags & SYNCOBJ_WAIT_DEADLINE) != 0 {
                            let g = obj.inner.lock_irqsave();
                            if let Some(f) = g.points.get(&pt) {
                                let mut fg = f.inner.lock_irqsave();
                                fg.deadline_ns = Some(match fg.deadline_ns {
                                    Some(old) => if old < deadline_hint { old } else { deadline_hint },
                                    None => deadline_hint,
                                });
                            }
                        }
                        objs.push(obj);
                        pts.push(pt);
                        i += 1;
                    }
                }
                let wait_wq = Shared::new(WaitQueue::with_class(&DRM_WQ_CLASS));
                global_poll_hub().set_sub(&wait_wq, true);
                #[allow(unused_assignments)]
                let mut res: Result<i64, i32> = Err(EINVAL);
                loop
                    invariant
                        1usize <= count <= 256usize,
                        objs@.len() == count as int,
                        pts@.len() == count as int,
                        sz <= 48usize,
                        b@.len() == 48usize,
                {
                    let mut ready_vec = Vec::with_capacity(count);
                    let mut missing_err = false;
                    let mut fence_err = 0i32;
                    let mut i: usize = 0;
                    while i < count
                        invariant
                            0usize <= i <= count,
                            objs@.len() == count as int,
                            pts@.len() == count as int,
                        decreases count - i,
                    {
                        let (sub, rdy, err) = objs[i].check_point(pts[i], wait_avail);
                        if !sub && !wait_for_submit && !wait_avail { missing_err = true; }
                        if err < 0 { fence_err = err; }
                        ready_vec.push(rdy);
                        i += 1;
                    }
                    if missing_err { res = Err(EINVAL); break; }
                    if fence_err < 0 { res = Err(fence_err); break; }
                    let (satisfied, first_opt) = syncobj_find_satisfied(&ready_vec, wait_all);
                    if satisfied {
                        let first = match first_opt { Some(v) => v, None => 0 };
                        if timeline { w32(&mut b, 32, first); } else { w32(&mut b, 24, first); }
                        res = match drm_copy_to_user(arg, &b[..sz]) {
                            Ok(()) => Ok(0),
                            Err(e) => Err(e),
                        };
                        break;
                    }
                    if timeout_ns <= 0 || crate::time::now_ns() >= timeout_ns as u64 {
                        res = Err(ETIME);
                        break;
                    }
                    if crate::signal::pending_for_current() {
                        res = Err(crate::signal::ERESTARTSYS);
                        break;
                    }
                    let dl = Some(timeout_ns as u64);
                    wait_wq.wait_until_deadline(
                        || {
                            if crate::signal::pending_for_current() { return true; }
                            let mut rv = Vec::with_capacity(count);
                            let mut ri: usize = 0;
                            while ri < count
                                invariant
                                    0usize <= ri <= count,
                                    objs@.len() == count as int,
                                    pts@.len() == count as int,
                                decreases count - ri,
                            {
                                rv.push(objs[ri].check_point(pts[ri], wait_avail).1);
                                ri += 1;
                            }
                            syncobj_find_satisfied(&rv, wait_all).0
                        },
                        dl,
                        true,
                    );
                }
                global_poll_hub().set_sub(&wait_wq, false);
                res
            }
            0xc4 | 0xc5 => {
                // RESET / SIGNAL
                let b: [u64; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let cnt = (b[1] & 0xffff_ffff) as usize;
                let max_cnt = if cnt < 256 { cnt } else { 256 };
                let sig = nr == 0xc5;
                let s = self.syncobjs.lock();
                let mut i: usize = 0;
                while i < max_cnt
                    invariant
                        0usize <= i <= max_cnt,
                        max_cnt <= 256usize,
                    decreases max_cnt - i,
                {
                    let h = match read_val::<u32>(b[0].wrapping_add((i as u64) * 4)) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    let obj = match s.get(&h) {
                        Some(o) => o.clone(),
                        None => return Err(ENOENT),
                    };
                    if sig {
                        SyncObj::set_point(&obj, 0, DmaFence::new(true, "syncobj", "drm"));
                    } else {
                        let mut g = obj.inner.lock_irqsave();
                        g.points.clear();
                        g.signaled_point = 0;
                        g.last_submitted = 0;
                    }
                    i += 1;
                }
                Ok(0)
            }
            0xcb => {
                // QUERY: handles(8), points(8), count(4), flags(4)
                let b: [u64; 3] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let cnt = (b[2] & 0xffff_ffff) as usize;
                let max_cnt = if cnt < 256 { cnt } else { 256 };
                let last_sub = ((b[2] >> 32) as u32 & 1) != 0;
                let s = self.syncobjs.lock();
                let mut i: usize = 0;
                while i < max_cnt
                    invariant
                        0usize <= i <= max_cnt,
                        max_cnt <= 256usize,
                    decreases max_cnt - i,
                {
                    let h = match read_val::<u32>(b[0].wrapping_add((i as u64) * 4)) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    let obj = match s.get(&h) {
                        Some(o) => o.clone(),
                        None => return Err(ENOENT),
                    };
                    let _ = obj.check_point(u64::MAX, false);
                    let g = obj.inner.lock_irqsave();
                    let pt = if last_sub { g.last_submitted } else { g.signaled_point };
                    vfs::vops::drop_val(g);
                    if write_val(b[1].wrapping_add((i as u64) * 8), &pt).is_err() { return Err(EFAULT); }
                    i += 1;
                }
                Ok(0)
            }
            0xcc => {
                // TRANSFER: src_handle(4), dst_handle(4), src_point(8), dst_point(8), flags(4), pad(4) -> 32 bytes
                let mut b = [0u8; 32];
                drm_copy_from_user(&mut b, arg)?;
                if r32(&b, 28) != 0 { return Err(EINVAL); }
                let (src_h, dst_h) = (r32(&b, 0), r32(&b, 4));
                let (src_p, dst_p) = (r64(&b, 8), r64(&b, 16));
                let (src, dst) = {
                    let s = self.syncobjs.lock();
                    let s_obj = match s.get(&src_h) { Some(o) => o.clone(), None => return Err(ENOENT) };
                    let d_obj = match s.get(&dst_h) { Some(o) => o.clone(), None => return Err(ENOENT) };
                    (s_obj, d_obj)
                };
                let fence_opt = {
                    let g = src.inner.lock_irqsave();
                    syncobj_pick_fence(&g, src_p)
                };
                let Some(fence) = fence_opt else { return Err(EINVAL) };
                SyncObj::set_point(&dst, dst_p, fence);
                Ok(0)
            }
            0xcd => {
                // TIMELINE_SIGNAL
                let b: [u64; 3] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let cnt = (b[2] & 0xffff_ffff) as usize;
                let max_cnt = if cnt < 256 { cnt } else { 256 };
                let s = self.syncobjs.lock();
                let mut i: usize = 0;
                while i < max_cnt
                    invariant
                        0usize <= i <= max_cnt,
                        max_cnt <= 256usize,
                    decreases max_cnt - i,
                {
                    let h = match read_val::<u32>(b[0].wrapping_add((i as u64) * 4)) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    let pt = match read_val::<u64>(b[1].wrapping_add((i as u64) * 8)) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    let obj = match s.get(&h) {
                        Some(o) => o.clone(),
                        None => return Err(ENOENT),
                    };
                    let f = DmaFence::new(true, "syncobj_tl", "drm");
                    SyncObj::set_point(&obj, pt, f);
                    i += 1;
                }
                Ok(0)
            }
            0xcf => {
                // EVENTFD: handle(4), flags(4), point(8), fd(4), pad(4) -> 24 bytes
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                if r32(&b, 20) != 0 { return Err(EINVAL); }
                let flags = r32(&b, 4);
                if (flags & !SYNCOBJ_WAIT_AVAILABLE) != 0 { return Err(EINVAL); }
                let wait_avail = (flags & SYNCOBJ_WAIT_AVAILABLE) != 0;
                let pt = r64(&b, 8);
                let fd = r32(&b, 16) as i32;
                let f = crate::syscall::file(fd)?;
                {
                    let crate::process::Kind::Anon(ref a) = f.kind else { return Err(EINVAL) };
                    if a.as_eventfd().is_none() { return Err(EINVAL); }
                }
                let obj = match self.syncobjs.lock().get(&r32(&b, 0)) {
                    Some(o) => o.clone(),
                    None => return Err(ENOENT),
                };
                {
                    let mut g = obj.inner.lock_irqsave();
                    g.eventfds.push((pt, wait_avail, f));
                }
                obj.flush_eventfds();
                Ok(0)
            }
            _ => Err(EINVAL),
        }
    }
}

fn copy_bytes_to_atomic_snapshots(
    outputs: &Vec<ScanoutKms>,
    fbs_map: &BTreeMap<u32, Arc<Framebuffer>>,
    extra_modes: &Vec<AtomicModeSpec>,
) -> (res: (Vec<AtomicCrtcState>, Vec<AtomicConnState>, Vec<AtomicFbSpec>, Vec<AtomicModeSpec>))
    ensures
        res.0@.len() == outputs@.len(),
        res.1@.len() == outputs@.len(),
{
    let mut crtcs = Vec::with_capacity(outputs.len());
    let mut conns = Vec::with_capacity(outputs.len());
    let mut modes = Vec::with_capacity(outputs.len().saturating_add(extra_modes.len()));
    let mut i: usize = 0;
    while i < outputs.len()
        invariant
            0usize <= i <= outputs@.len(),
            crtcs@.len() == i as int,
            conns@.len() == i as int,
        decreases outputs@.len() - i,
    {
        let o = &outputs[i];
        crtcs.push(AtomicCrtcState { active: o.crtc_active != 0, mode_id: o.crtc_mode_blob });
        conns.push(AtomicConnState { connected: o.connected, crtc_id: o.conn_crtc_id });
        modes.push(AtomicModeSpec { id: o.crtc_mode_blob, w: o.mode.hdisplay as u32, h: o.mode.vdisplay as u32 });
        i += 1;
    }
    let mut ei: usize = 0;
    while ei < extra_modes.len()
        invariant
            0usize <= ei <= extra_modes@.len(),
        decreases extra_modes@.len() - ei,
    {
        modes.push(extra_modes[ei]);
        ei += 1;
    }
    let fbs = drm_collect_fb_specs(fbs_map);
    (crtcs, conns, fbs, modes)
}

fn drm_collect_fb_specs(fbs_map: &BTreeMap<u32, Arc<Framebuffer>>) -> Vec<AtomicFbSpec> {
    let mut fbs = Vec::new();
    let fb_keys = vfs::vops::btree_keys(fbs_map);
    let mut ki: usize = 0;
    while ki < fb_keys.len()
        invariant 0usize <= ki <= fb_keys@.len(),
        decreases fb_keys@.len() - ki,
    {
        if let Some(f) = fbs_map.get(&fb_keys[ki]) {
            fbs.push(AtomicFbSpec { id: f.id, width: f.width, height: f.height, fourcc: f.fourcc });
        }
        ki += 1;
    }
    fbs
}

fn kms_scanout_obj_ids(s: u32) -> [u32; 5]
    requires
        s < MAX_SCANOUTS,
{
    [conn_id_for(s), enc_id_for(s), crtc_id_for(s), primary_plane_id_for(s), cursor_plane_id_for(s)]
}

fn u32_min(a: u32, b: u32) -> (r: u32)
    ensures r <= a, r <= b, r == a || r == b,
{ if a < b { a } else { b } }
fn u32_max(a: u32, b: u32) -> (r: u32)
    ensures r >= a, r >= b, r == a || r == b,
{ if a > b { a } else { b } }
fn i32_nonneg_u32(v: i32) -> (r: u32)
    ensures v >= 0 ==> r == v, v < 0 ==> r == 0,
{ if v < 0 { 0 } else { v as u32 } }

impl DrmFile {
    fn ioctl_virtgpu(&self, sub: u32, arg: u64) -> R {
        let gpu = &self.card.gpu;
        match sub {
            0x01 => {
                // VIRTGPU_MAP: offset(8), handle(4), pad(4)
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                let (meta, _) = self.lookup_gem(r32(&b, 8))?;
                w64(&mut b, 0, meta.mmap_offset);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x02 => {
                // VIRTGPU_EXECBUFFER
                if !gpu.has_virgl && !gpu.has_context_init { return Err(ENOSYS); }
                let mut b = [0u8; 64];
                drm_copy_from_user(&mut b, arg)?;
                let flags = r32(&b, 0);
                let size = r32(&b, 4) as usize;
                let cmd_ptr = r64(&b, 8);
                let handles_ptr = r64(&b, 16);
                let num_handles = r32(&b, 24) as usize;
                let in_fd = r32(&b, 28) as i32;
                let ring_idx = r32(&b, 32);
                let (syncobj_stride, out_cnt) =
                    validate_execbuffer_args(num_handles, size, r32(&b, 36), r32(&b, 44) as usize)?;
                let in_cnt = r32(&b, 40) as usize;
                let in_syncobjs_ptr = r64(&b, 48);
                let out_syncobjs_ptr = r64(&b, 56);
                let use_ring_idx = (flags & 0x04) != 0;
                if use_ring_idx {
                    let nr = self.num_rings.load();
                    let lim = if nr == 0 { 1 } else { nr };
                    if ring_idx >= 64 || ring_idx >= lim {
                        return Err(EINVAL);
                    }
                }
                if in_cnt > 64 {
                    return Err(EINVAL);
                }

                if flags & 0x01 != 0 && in_fd >= 0 {
                    let f = crate::syscall::file(in_fd)?;
                    if let crate::process::Kind::Anon(a) = &f.kind {
                        if let Some(sf) = lookup_sync_file_from_anon(a) {
                            let sf_fences = &sf.fences;
                            let n_fences = sf_fences.len();
                            let mut fi: usize = 0;
                            while fi < n_fences
                                invariant
                                    0usize <= fi <= n_fences,
                                    n_fences == sf_fences@.len(),
                                decreases n_fences - fi,
                            {
                                sf_fences[fi].wait(None, true)?;
                                fi += 1;
                            }
                        }
                    }
                }
                if in_cnt > 0 && in_syncobjs_ptr != 0 {
                    let mut in_objs: Vec<(Shared<SyncObj>, u64)> = Vec::with_capacity(in_cnt);
                    {
                        let s = self.syncobjs.lock();
                        let mut ii: usize = 0;
                        while ii < in_cnt
                            invariant 0usize <= ii <= in_cnt,
                            decreases in_cnt - ii,
                        {
                            let Some(off) = (ii as u64).checked_mul(syncobj_stride as u64) else { return Err(EFAULT) };
                            let Some(base) = in_syncobjs_ptr.checked_add(off) else { return Err(EFAULT) };
                            let Some(base8) = base.checked_add(8) else { return Err(EFAULT) };
                            let h = match read_val::<u32>(base) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                            let pt = match read_val::<u64>(base8) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                            if let Some(o) = s.get(&h) {
                                in_objs.push((o.clone(), pt));
                            } else {
                                return Err(ENOENT);
                            }
                            ii += 1;
                        }
                    }
                    let mut ii: usize = 0;
                    while ii < in_objs.len()
                        invariant 0usize <= ii <= in_objs@.len(),
                        decreases in_objs@.len() - ii,
                    {
                        let f_opt = {
                            let g = in_objs[ii].0.inner.lock_irqsave();
                            syncobj_pick_fence(&g, in_objs[ii].1)
                        };
                        if let Some(f) = f_opt {
                            f.wait(None, true)?;
                        }
                        ii += 1;
                    }
                }
                let ctx_init = self.capset_id.load() & 0xff;
                let ctx_id = self.ensure_ctx_res(None, ctx_init, "mesa")?;
                let mut hi: usize = 0;
                while hi < num_handles
                    invariant
                        0usize <= hi <= num_handles,
                    decreases num_handles - hi,
                {
                    let Some(off) = (hi as u64).checked_mul(4) else { return Err(EFAULT) };
                    let Some(ptr) = handles_ptr.checked_add(off) else { return Err(EFAULT) };
                    let h = match read_val::<u32>(ptr) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    let (_, gem) = self.lookup_gem(h)?;
                    self.ensure_ctx_res(Some(gem.res_id), ctx_init, "mesa")?;
                    hi += 1;
                }
                let mut cmd = vfs::vops::vec_zeroed(size);
                if size > 0 { drm_copy_from_user(&mut cmd, cmd_ptr)?; }
                gpu.submit_3d_ring(ctx_id, ring_idx as u8, use_ring_idx, &cmd)?;
                if flags & 0x02 != 0 {
                    let mut nm = [0u8; 32];
                    copy_bytes_at(&mut nm, 0, b"virgl3d\0", 8);
                    let mut fv = Vec::new();
                    fv.push(DmaFence::new(true, "virgl", "virtio_gpu"));
                    let out_fd = SyncFile::new_fd(nm, fv)?;
                    w32(&mut b, 28, out_fd as u32);
                    drm_copy_to_user(arg, &b)?;
                }
                if out_cnt > 0 && out_syncobjs_ptr != 0 {
                    let s = self.syncobjs.lock();
                    let mut oi: usize = 0;
                    while oi < out_cnt
                        invariant
                            0usize <= oi <= out_cnt,
                        decreases out_cnt - oi,
                    {
                        let Some(off) = (oi as u64).checked_mul(syncobj_stride as u64) else { return Err(EFAULT) };
                        let Some(base) = out_syncobjs_ptr.checked_add(off) else { return Err(EFAULT) };
                        let Some(base8) = base.checked_add(8) else { return Err(EFAULT) };
                        let h = match read_val::<u32>(base) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                        let pt = match read_val::<u64>(base8) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                        if let Some(o) = s.get(&h) {
                            SyncObj::set_point(o, pt, DmaFence::new(true, "virgl", "virtio_gpu"));
                        }
                        oi += 1;
                    }
                }
                Ok(0)
            }
            0x03 => {
                // VIRTGPU_GETPARAM
                let req: [u64; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let val: i32 = match req[0] {
                    1 => gpu.has_virgl as i32,
                    2 => 1,
                    3 => gpu.has_blob as i32,
                    4 => 0,
                    5 => gpu.has_uuid as i32,
                    6 => gpu.has_context_init as i32,
                    7 => gpu.capset_mask() as i32,
                    8 => gpu.has_context_init as i32,
                    _ => return Err(EINVAL),
                };
                if write_val(req[1], &val).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x04 => {
                // VIRTGPU_RESOURCE_CREATE (56 bytes)
                let mut b = [0u8; 56];
                drm_copy_from_user(&mut b, arg)?;
                let target = r32(&b, 0);
                let format = r32(&b, 4);
                let bind = r32(&b, 8);
                let width = r32(&b, 12);
                let height = r32(&b, 16);
                let depth = r32(&b, 20);
                let array_size = r32(&b, 24);
                let last_level = r32(&b, 28);
                let nr_samples = r32(&b, 32);
                let flags = r32(&b, 36);
                let req_size = r32(&b, 48) as u64;
                let stride = r32(&b, 52);

                let init_sz = if req_size < PAGE { PAGE } else { req_size };
                let gem = DrmCard::alloc_gem(&self.card, width, height, stride, init_sz, gpu.has_virgl)?;
                if gpu.has_virgl {
                    let _ = self.ensure_ctx_res(None, 0, "mesa")?;
                    gpu.resource_create_3d(
                        gem.res_id,
                        &Create3dParams {
                            target, format, bind, width, height, depth, array_size, last_level, nr_samples, flags,
                        },
                    )?;
                    if let Err(e) = gpu.resource_attach_backing(gem.res_id, &gem.pages) {
                        let _ = gpu.resource_unref(gem.res_id);
                        return Err(e);
                    }
                    gem.host_created.store(true);
                    self.ensure_ctx_res(Some(gem.res_id), 0, "mesa")?;
                } else {
                    if depth > 1 || nr_samples > 1 || last_level > 1 || target != 2 || array_size > 1 {
                        return Err(EINVAL);
                    }
                    gem.ensure_2d_host(DRM_FORMAT_XRGB8888)?;
                }
                let res_id = gem.res_id;
                let handle = self.install_handle(gem)?;
                w32(&mut b, 40, handle);
                w32(&mut b, 44, res_id);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x05 => {
                // VIRTGPU_RESOURCE_INFO
                let mut b: [u32; 4] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let (meta, _) = self.lookup_gem(b[0])?;
                b[1] = meta.res_id;
                b[2] = meta.size as u32;
                b[3] = 0;
                if write_val(arg, &b).is_err() { return Err(EFAULT); }
                Ok(0)
            }
            0x06 | 0x07 => {
                // VIRTGPU_TRANSFER_FROM_HOST / TO_HOST
                let to_host = sub == 0x07;
                if !to_host && !gpu.has_virgl { return Err(ENOSYS); }
                let mut b = [0u8; 44];
                drm_copy_from_user(&mut b, arg)?;
                let (_, gem) = self.lookup_gem(r32(&b, 0))?;
                let bx = Box3d { x: r32(&b, 4), y: r32(&b, 8), z: r32(&b, 12), w: r32(&b, 16), h: r32(&b, 20), d: r32(&b, 24) };
                let level = r32(&b, 28);
                let offset = r32(&b, 32) as u64;
                let stride = r32(&b, 36);
                let layer_stride = r32(&b, 40);
                validate_virtgpu_transfer(bx, gem.width, gem.height, offset, gem.size)?;
                if gpu.has_virgl {
                    let ctx_id = self.ensure_ctx_res(Some(gem.res_id), 0, "mesa")?;
                    gpu.transfer_host_3d(to_host, ctx_id, gem.res_id, bx, offset, level, stride, layer_stride)?;
                } else {
                    gpu.transfer_to_host_2d(gem.res_id, bx.x, bx.y, bx.w, bx.h, offset)?;
                }
                Ok(0)
            }
            0x08 => {
                // VIRTGPU_WAIT
                let b: [u32; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let g = self.handles.lock_inv();
                let found = g.borrow().has_handle(b[0]);
                g.unlock();
                if !found { return Err(ENOENT); }
                Ok(0)
            }
            0x09 => {
                // VIRTGPU_GET_CAPS
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                let id = r32(&b, 0);
                let ver = r32(&b, 4);
                let addr = r64(&b, 8);
                let size = r32(&b, 16) as usize;
                if size == 0 { return Err(EINVAL); }
                let data = gpu.get_capset(id, ver)?;
                let n = if size < data.len() { size } else { data.len() };
                drm_copy_to_user(addr, &data[..n])?;
                Ok(0)
            }
            0x0a => {
                // VIRTGPU_RESOURCE_CREATE_BLOB (56 bytes)
                if !gpu.has_blob { return Err(EINVAL); }
                let mut b = [0u8; 56];
                drm_copy_from_user(&mut b, arg)?;
                let blob_mem = r32(&b, 0);
                let blob_flags = r32(&b, 4);
                let size = r64(&b, 16);
                let cmd_size = r32(&b, 28);
                let cmd_ptr = r64(&b, 32);
                let blob_id = r64(&b, 40);
                let _blob_hints = r32(&b, 48);
                let ctx_opt = *self.ctx_id.lock();
                let aligned = validate_blob_create(
                    blob_mem, blob_flags, size, cmd_size, gpu.blob_alignment, ctx_opt.is_some(),
                )?;
                let ctx_id = match ctx_opt { Some(v) => v, None => 0 };
                if cmd_size > 0 {
                    let mut cmd = vfs::vops::vec_zeroed(cmd_size as usize);
                    drm_copy_from_user(&mut cmd, cmd_ptr)?;
                    gpu.submit_3d_ring(ctx_id, 0, false, &cmd)?;
                }
                let gem = DrmCard::alloc_gem(&self.card, 1, 1, 0, aligned, blob_mem != tdrm::VIRTGPU_BLOB_MEM_GUEST)?;
                let pgs = if blob_mem == tdrm::VIRTGPU_BLOB_MEM_HOST3D { None } else { Some(gem.pages.as_slice()) };
                gpu.resource_create_blob(gem.res_id, ctx_id, blob_mem, blob_flags, blob_id, aligned, pgs)?;
                gem.is_blob.store(true);
                gem.host_created.store(true);
                if ctx_id != 0 {
                    let _ = self.ensure_ctx_res(Some(gem.res_id), 0, "mesa");
                }
                let res_id = gem.res_id;
                let handle = self.install_handle(gem)?;
                w32(&mut b, 8, handle);
                w32(&mut b, 12, res_id);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0x0b => {
                // VIRTGPU_CONTEXT_INIT
                if !gpu.has_context_init { return Err(EINVAL); }
                let b: [u64; 2] = match read_val(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let n = (b[0] & 0xffff_ffff) as usize;
                if n > 4 { return Err(EINVAL); }
                if self.ctx_id.lock().is_some() { return Err(EEXIST); }
                let mut capset_id = 0u32;
                let mut num_rings = 1u32;
                let mut poll_mask = 0u64;
                let mut dbg_name = String::from("mesa");
                let mut i: usize = 0;
                while i < n
                    invariant
                        0usize <= i <= n,
                        n <= 4usize,
                    decreases n - i,
                {
                    let kv: [u64; 2] = match read_val(b[1].wrapping_add((i as u64) * 16)) {
                        Ok(v) => v,
                        Err(_) => return Err(EFAULT),
                    };
                    match kv[0] {
                        1 => {
                            if kv[1] >= 64 || gpu.capset_mask() & (1u64 << kv[1]) == 0 { return Err(EINVAL); }
                            capset_id = kv[1] as u32;
                        }
                        2 => {
                            if kv[1] == 0 || kv[1] > 64 { return Err(EINVAL); }
                            num_rings = kv[1] as u32;
                        }
                        3 => {
                            poll_mask = kv[1];
                        }
                        4 => {
                            if let Ok(s) = crate::uaccess::read_cstr(kv[1], 64) { dbg_name = s; }
                        }
                        _ => return Err(EINVAL),
                    }
                    i += 1;
                }
                self.capset_id.store(capset_id);
                self.num_rings.store(num_rings);
                self.poll_rings_mask.store(poll_mask);
                self.ensure_ctx_res(None, capset_id & 0xff, dbg_name.as_str())?;
                Ok(0)
            }
            _ => Err(EINVAL),
        }
    }

    fn flush_fb(
        &self,
        scanout_id: u32,
        fb: &Framebuffer,
        mode_w: u32,
        mode_h: u32,
        do_scanout: bool,
        clip: Option<(u32, u32, u32, u32)>,
    ) -> Result<(), i32> {
        let (max_w, max_h) = compute_flush_rect(fb.width, fb.height, mode_w, mode_h);
        let (fx, fy, fw, fh) = if let Some((x1, y1, x2, y2)) = clip {
            let cx = u32_min(x1, max_w);
            let cy = u32_min(y1, max_h);
            let x2c = u32_min(x2, max_w);
            let y2c = u32_min(y2, max_h);
            let cw = u32_max(if x2c > cx { x2c - cx } else { 0 }, 1);
            let ch = u32_max(if y2c > cy { y2c - cy } else { 0 }, 1);
            (cx, cy, cw, ch)
        } else {
            (0, 0, max_w, max_h)
        };
        let is_blob = fb.gem.is_blob.load();
        if !fb.gem.is_3d && !is_blob {
            fb.gem.ensure_2d_host(fb.fourcc)?;
            let off = (fy as u64).saturating_mul(fb.pitch as u64).saturating_add((fx as u64) * 4);
            self.card.gpu.transfer_to_host_2d(fb.gem.res_id, fx, fy, fw, fh, off)?;
        }
        if do_scanout {
            if is_blob && self.card.gpu.has_blob {
                if self.card.gpu.set_scanout_blob(
                    scanout_id,
                    fb.gem.res_id,
                    max_w,
                    max_h,
                    fourcc_to_vg(fb.fourcc),
                    fb.pitch,
                    fb.offset,
                ).is_err() {
                    self.card.gpu.set_scanout(scanout_id, fb.gem.res_id, 0, 0, max_w, max_h)?;
                }
            } else {
                self.card.gpu.set_scanout(scanout_id, fb.gem.res_id, 0, 0, max_w, max_h)?;
            }
        }
        self.card.gpu.resource_flush(fb.gem.res_id, fx, fy, fw, fh)?;
        Ok(())
    }

    fn ioctl_kms(&self, nr: u32, arg: u64) -> R {
        match nr {
            0xa0 => {
                // GETRESOURCES (64 bytes)
                let mut b = [0u8; 64];
                drm_copy_from_user(&mut b, arg)?;
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let mut fbs = Vec::new();
                let mut crtcs = Vec::new();
                let mut conns = Vec::new();
                let mut encs = Vec::new();
                let mut s: u32 = 0;
                while s < k.num_scanouts
                    invariant
                        0u32 <= s <= k.num_scanouts,
                        k.wf(),
                    decreases k.num_scanouts - s,
                {
                    let cid = crtc_id_for(s);
                    let cnid = conn_id_for(s);
                    let eid = enc_id_for(s);
                    if self.has_obj_access(k, cid) {
                        crtcs.push(cid);
                        let fb = k.outputs[s as usize].crtc_fb_id;
                        if fb != 0 && !vec_contains_u32(&fbs, fb) { fbs.push(fb); }
                    }
                    if self.has_obj_access(k, cnid) { conns.push(cnid); }
                    if self.has_obj_access(k, eid) || self.has_obj_access(k, cnid) { encs.push(eid); }
                    s += 1;
                }
                vfs::vops::drop_val(kg);
                copy_u32_slice_to_user(r64(&b, 0), r32(&b, 32) as usize, &fbs)?;
                copy_u32_slice_to_user(r64(&b, 8), r32(&b, 36) as usize, &crtcs)?;
                copy_u32_slice_to_user(r64(&b, 16), r32(&b, 40) as usize, &conns)?;
                copy_u32_slice_to_user(r64(&b, 24), r32(&b, 44) as usize, &encs)?;
                w32(&mut b, 32, fbs.len() as u32);
                w32(&mut b, 36, crtcs.len() as u32);
                w32(&mut b, 40, conns.len() as u32);
                w32(&mut b, 44, encs.len() as u32);
                w32(&mut b, 48, 32); w32(&mut b, 52, 8192);
                w32(&mut b, 56, 32); w32(&mut b, 60, 8192);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xa1 => {
                // GETCRTC (104 bytes)
                let mut b = [0u8; 104];
                drm_copy_from_user(&mut b, arg)?;
                let cid = r32(&b, 12);
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let Some(KmsObjClass::Crtc(s)) = classify_kms_obj(cid, k.num_scanouts) else { return Err(ENOENT) };
                if !self.has_obj_access(k, cid) { return Err(ENOENT); }
                let o = &k.outputs[s as usize];
                w32(&mut b, 16, o.crtc_fb_id);
                w32(&mut b, 20, o.crtc_x);
                w32(&mut b, 24, o.crtc_y);
                w32(&mut b, 28, o.gamma_r.len() as u32);
                w32(&mut b, 32, if o.crtc_active != 0 { 1 } else { 0 });
                let mb = o.mode.to_bytes();
                copy_bytes_at(&mut b, 36, &mb, 68);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xa2 => {
                // SETCRTC (104 bytes)
                let mut b = [0u8; 104];
                drm_copy_from_user(&mut b, arg)?;
                let cid = r32(&b, 12);
                let fb_id = r32(&b, 16);
                let x = r32(&b, 20);
                let y = r32(&b, 24);
                let mode_valid = r32(&b, 32) != 0;
                let (s_idx, fb_opt, w, h, need_scanout) = {
                    let mut kg = self.card.kms.lock_inv();
                    let k = kg.borrow_mut();
                    if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                        return Err(EACCES);
                    }
                    let Some(KmsObjClass::Crtc(s)) = classify_kms_obj(cid, k.num_scanouts) else { return Err(ENOENT) };
                    if !self.has_obj_access(k, cid) { return Err(EACCES); }
                    let fb = if fb_id != 0 {
                        match k.fbs.get(&fb_id) { Some(v) => Some(v.clone()), None => return Err(ENOENT) }
                    } else { None };
                    let mut o = k.outputs[s as usize].clone();
                    o.crtc_fb_id = fb_id;
                    o.crtc_x = x;
                    o.crtc_y = y;
                    if mode_valid {
                        o.mode = ModeInfo::from_bytes(&b[36..104]);
                        o.crtc_active = 1;
                        o.conn_crtc_id = cid;
                        o.primary.crtc_id = cid;
                        o.primary.fb_id = fb_id;
                    } else if fb_id == 0 {
                        o.crtc_active = 0;
                        o.primary.fb_id = 0;
                    }
                    let w = o.mode.hdisplay as u32;
                    let h = o.mode.vdisplay as u32;
                    let res = match fb { Some(ref f) => f.gem.res_id, None => 0 };
                    let changed = o.scanout_res != res || o.scanout_w != w || o.scanout_h != h;
                    o.scanout_res = res; o.scanout_w = w; o.scanout_h = h;
                    vfs::vops::vec_set(&mut k.outputs, s as usize, o);
                    (s, fb, w, h, changed)
                };
                if let Some(fb) = fb_opt {
                    self.flush_fb(s_idx, &fb, w, h, need_scanout, None)?;
                } else if need_scanout {
                    let _ = self.card.gpu.set_scanout(s_idx, 0, 0, 0, 0, 0);
                }
                Ok(0)
            }
            0xa3 | 0xbb => {
                // CURSOR / CURSOR2
                let is2 = nr == 0xbb;
                let mut b = [0u8; 36];
                if is2 {
                    drm_copy_from_user(&mut b, arg)?;
                } else {
                    let mut b28 = [0u8; 28];
                    drm_copy_from_user(&mut b28, arg)?;
                    copy_bytes_at(&mut b, 0, &b28, 28);
                }
                let flags = r32(&b, 0);
                let cid = r32(&b, 4);
                let s_idx = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let Some(KmsObjClass::Crtc(s)) = classify_kms_obj(cid, k.num_scanouts) else { return Err(ENOENT) };
                    if !self.has_obj_access(k, cid) { return Err(EACCES); }
                    s
                };
                let x = r32(&b, 8); let y = r32(&b, 12);
                let handle = r32(&b, 24);
                let hot_x = if is2 { r32(&b, 28) } else { 0 };
                let hot_y = if is2 { r32(&b, 32) } else { 0 };
                if flags & 0x01 != 0 {
                    let res_id = if handle != 0 {
                        let (_, gem) = self.lookup_gem(handle)?;
                        if !gem.is_3d {
                            let (cw, ch) = validate_cursor_rect(r32(&b, 16), r32(&b, 20), gem.width, gem.height)?;
                            gem.ensure_2d_host(DRM_FORMAT_ARGB8888)?;
                            self.card.gpu.transfer_to_host_2d(gem.res_id, 0, 0, cw, ch, 0)?;
                        }
                        gem.res_id
                    } else { 0 };
                    {
                        let mut kg = self.card.kms.lock_inv();
                        let k = kg.borrow_mut();
                        if (s_idx as usize) < k.outputs.len() {
                            let mut o = k.outputs[s_idx as usize].clone();
                            o.cursor_res = res_id;
                            vfs::vops::vec_set(&mut k.outputs, s_idx as usize, o);
                        }
                    }
                    self.card.gpu.cursor_cmd(false, s_idx, res_id, x, y, hot_x, hot_y);
                } else if flags & 0x02 != 0 {
                    let res_id = {
                        let kg = self.card.kms.lock_inv();
                        let k = kg.borrow();
                        if (s_idx as usize) < k.outputs.len() {
                            k.outputs[s_idx as usize].cursor_res
                        } else { 0 }
                    };
                    self.card.gpu.cursor_cmd(true, s_idx, res_id, x, y, 0, 0);
                }
                Ok(0)
            }
            0xa4 | 0xa5 => {
                // GETGAMMA / SETGAMMA: crtc_id(4), gamma_size(4), red(8), green(8), blue(8) -> 32 bytes
                let mut b = [0u8; 32];
                drm_copy_from_user(&mut b, arg)?;
                let cid = r32(&b, 0);
                let gsz = r32(&b, 4) as usize;
                let (rp, gp, bp) = (r64(&b, 8), r64(&b, 16), r64(&b, 24));
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let Some(KmsObjClass::Crtc(s)) = classify_kms_obj(cid, k.num_scanouts) else { return Err(ENOENT) };
                if !self.has_obj_access(k, cid) { return Err(EACCES); }
                let s_us = s as usize;
                let o_ref = &k.outputs[s_us];
                if gsz == 0 || gsz > 4096 || gsz != o_ref.gamma_r.len() || gsz != o_ref.gamma_g.len() || gsz != o_ref.gamma_b.len() {
                    return Err(EINVAL);
                }
                let nbytes = gsz * 2;
                if nr == 0xa4 {
                    let o = &k.outputs[s_us];
                    let mut rbuf = Vec::with_capacity(nbytes);
                    let mut gbuf = Vec::with_capacity(nbytes);
                    let mut bbuf = Vec::with_capacity(nbytes);
                    let mut i: usize = 0;
                    while i < gsz
                        invariant
                            0usize <= i <= gsz,
                            gsz <= 4096usize,
                            o.gamma_r@.len() == gsz,
                            o.gamma_g@.len() == gsz,
                            o.gamma_b@.len() == gsz,
                        decreases gsz - i,
                    {
                        let rb = vfs::vops::u16_to_le(o.gamma_r[i]);
                        let gb = vfs::vops::u16_to_le(o.gamma_g[i]);
                        let bb = vfs::vops::u16_to_le(o.gamma_b[i]);
                        rbuf.push(rb[0]); rbuf.push(rb[1]);
                        gbuf.push(gb[0]); gbuf.push(gb[1]);
                        bbuf.push(bb[0]); bbuf.push(bb[1]);
                        i += 1;
                    }
                    vfs::vops::drop_val(kg);
                    drm_copy_to_user(rp, &rbuf)?;
                    drm_copy_to_user(gp, &gbuf)?;
                    drm_copy_to_user(bp, &bbuf)?;
                } else {
                    if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                        return Err(EACCES);
                    }
                    vfs::vops::drop_val(kg);
                    let mut rbuf = vfs::vops::vec_zeroed(nbytes);
                    let mut gbuf = vfs::vops::vec_zeroed(nbytes);
                    let mut bbuf = vfs::vops::vec_zeroed(nbytes);
                    drm_copy_from_user(&mut rbuf, rp)?;
                    drm_copy_from_user(&mut gbuf, gp)?;
                    drm_copy_from_user(&mut bbuf, bp)?;
                    let mut kg2 = self.card.kms.lock_inv();
                    let k2 = kg2.borrow_mut();
                    if s_us >= k2.outputs.len() { return Err(ENOENT); }
                    let mut o = k2.outputs[s_us].clone();
                    if o.gamma_r.len() != gsz || o.gamma_g.len() != gsz || o.gamma_b.len() != gsz {
                        return Err(EINVAL);
                    }
                    let mut i: usize = 0;
                    while i < gsz
                        invariant
                            0usize <= i <= gsz,
                            gsz <= 4096usize,
                            nbytes == gsz * 2,
                            rbuf@.len() == nbytes,
                            gbuf@.len() == nbytes,
                            bbuf@.len() == nbytes,
                            o.gamma_r@.len() == gsz,
                            o.gamma_g@.len() == gsz,
                            o.gamma_b@.len() == gsz,
                        decreases gsz - i,
                    {
                        vfs::vops::vec_set(&mut o.gamma_r, i, r16(&rbuf, i * 2));
                        vfs::vops::vec_set(&mut o.gamma_g, i, r16(&gbuf, i * 2));
                        vfs::vops::vec_set(&mut o.gamma_b, i, r16(&bbuf, i * 2));
                        i += 1;
                    }
                    vfs::vops::vec_set(&mut k2.outputs, s_us, o);
                }
                Ok(0)
            }
            0xa6 => {
                // GETENCODER
                let mut b = [0u8; 20];
                drm_copy_from_user(&mut b, arg)?;
                let eid = r32(&b, 0);
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let Some(KmsObjClass::Encoder(s)) = classify_kms_obj(eid, k.num_scanouts) else { return Err(ENOENT) };
                w32(&mut b, 4, 5); // VIRTUAL
                w32(&mut b, 8, k.outputs[s as usize].conn_crtc_id);
                w32(&mut b, 12, 1u32 << s);
                w32(&mut b, 16, 0);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xa7 => {
                // GETCONNECTOR (80 bytes)
                let mut b = [0u8; 80];
                drm_copy_from_user(&mut b, arg)?;
                let cnid = r32(&b, 48);
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let Some(KmsObjClass::Connector(s)) = classify_kms_obj(cnid, k.num_scanouts) else { return Err(ENOENT) };
                if !self.has_obj_access(k, cnid) { return Err(ENOENT); }
                let o = &k.outputs[s as usize];
                let eid = enc_id_for(s);
                let props = [PROP_EDID, PROP_DPMS, PROP_LINK_STATUS, PROP_NON_DESKTOP, PROP_CONN_CRTC_ID];
                let pvals = [o.edid_blob as u64, o.conn_dpms, 0, 0, o.conn_crtc_id as u64];
                let cm = r32(&b, 32) as usize;
                let cp = r32(&b, 36) as usize;
                let ce = r32(&b, 40) as usize;
                if r64(&b, 0) != 0 && ce >= 1 {
                    if write_val(r64(&b, 0), &eid).is_err() { return Err(EFAULT); }
                }
                let modes_len = if o.connected { o.modes.len() } else { 0 };
                if r64(&b, 8) != 0 && cm >= modes_len && modes_len > 0 {
                    let mut mi: usize = 0;
                    while mi < o.modes.len()
                        invariant
                            0usize <= mi <= o.modes@.len(),
                        decreases o.modes@.len() - mi,
                    {
                        drm_copy_to_user(r64(&b, 8).wrapping_add((mi as u64).wrapping_mul(68)), &o.modes[mi].to_bytes())?;
                        mi += 1;
                    }
                }
                if r64(&b, 16) != 0 && r64(&b, 24) != 0 && cp >= props.len() {
                    let mut pi: usize = 0;
                    while pi < props.len()
                        invariant
                            0usize <= pi <= 5usize,
                        decreases 5usize - pi,
                    {
                        if write_val(r64(&b, 16).wrapping_add((pi as u64) * 4), &props[pi]).is_err() { return Err(EFAULT); }
                        if write_val(r64(&b, 24).wrapping_add((pi as u64) * 8), &pvals[pi]).is_err() { return Err(EFAULT); }
                        pi += 1;
                    }
                }
                let (pw, ph) = (o.mode.hdisplay as u32, o.mode.vdisplay as u32);
                w32(&mut b, 32, modes_len as u32);
                w32(&mut b, 36, props.len() as u32);
                w32(&mut b, 40, 1);
                w32(&mut b, 44, eid);
                w32(&mut b, 52, 15); // VIRTUAL
                w32(&mut b, 56, s + 1);
                w32(&mut b, 60, if o.connected { 1 } else { 2 });
                w32(&mut b, 64, (pw * 254) / 960);
                w32(&mut b, 68, (ph * 254) / 960);
                w32(&mut b, 72, 1);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xaa => {
                // GETPROPERTY (64 bytes)
                let mut b = [0u8; 64];
                drm_copy_from_user(&mut b, arg)?;
                let pid = r32(&b, 16);
                let Some((name, flags, rk)) = prop_meta_spec(pid) else { return Err(ENOENT) };
                let mut values: Vec<u64> = Vec::new();
                match rk {
                    1 | 3 => { values.push(0); values.push(1); }
                    2 => { values.push(0); values.push(1); values.push(2); values.push(3); }
                    4 => { values.push(DRM_MODE_OBJECT_CRTC as u64); }
                    5 => { values.push(DRM_MODE_OBJECT_FB as u64); }
                    6 => { values.push(0); values.push(u64::MAX); }
                    7 => { values.push(i32::MIN as i64 as u64); values.push(i32::MAX as u64); }
                    8 => { values.push(0); values.push(i32::MAX as u64); }
                    9 => { values.push(0); values.push(u32::MAX as u64); }
                    10 => { values.push(u64::MAX); values.push(i32::MAX as u64); }
                    11 => { values.push(0); values.push(1); values.push(2); }
                    _ => {}
                }
                let mut enums: Vec<(u64, &'static str)> = Vec::new();
                match rk {
                    2 => {
                        enums.push((0, "On"));
                        enums.push((1, "Standby"));
                        enums.push((2, "Suspend"));
                        enums.push((3, "Off"));
                    }
                    3 => {
                        enums.push((0, "Good"));
                        enums.push((1, "Bad"));
                    }
                    11 => {
                        enums.push((0, "Overlay"));
                        enums.push((1, "Primary"));
                        enums.push((2, "Cursor"));
                    }
                    _ => {}
                }
                let (vptr, eptr) = (r64(&b, 0), r64(&b, 8));
                let (cv, ce) = (r32(&b, 56) as usize, r32(&b, 60) as usize);
                w32(&mut b, 20, flags);
                fill_bytes_at(&mut b, 24, 0, 32);
                let nb = name.as_bytes();
                let nb_n = if nb.len() < 31 { nb.len() } else { 31 };
                copy_bytes_at(&mut b, 24, nb, nb_n);
                if vptr != 0 && cv >= values.len() {
                    let mut vi: usize = 0;
                    while vi < values.len()
                        invariant
                            0usize <= vi <= values@.len(),
                        decreases values@.len() - vi,
                    {
                        if write_val(vptr.wrapping_add((vi as u64).wrapping_mul(8)), &values[vi]).is_err() { return Err(EFAULT); }
                        vi += 1;
                    }
                }
                if eptr != 0 && ce >= enums.len() {
                    let mut ei: usize = 0;
                    while ei < enums.len()
                        invariant
                            0usize <= ei <= enums@.len(),
                        decreases enums@.len() - ei,
                    {
                        let (v, ename) = enums[ei];
                        let mut eb = [0u8; 40];
                        w64(&mut eb, 0, v);
                        let en = ename.as_bytes();
                        let en_n = if en.len() < 31 { en.len() } else { 31 };
                        copy_bytes_at(&mut eb, 8, en, en_n);
                        drm_copy_to_user(eptr.wrapping_add((ei as u64).wrapping_mul(40)), &eb)?;
                        ei += 1;
                    }
                }
                w32(&mut b, 56, values.len() as u32);
                w32(&mut b, 60, enums.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xab | 0xba => {
                // SETPROPERTY / OBJ_SETPROPERTY
                let is_obj = nr == 0xba;
                let mut b = [0u8; 24];
                if is_obj {
                    let mut b20 = [0u8; 20];
                    drm_copy_from_user(&mut b20, arg)?;
                    copy_bytes_at(&mut b, 0, &b20, 20);
                } else {
                    let mut b16 = [0u8; 16];
                    drm_copy_from_user(&mut b16, arg)?;
                    copy_bytes_at(&mut b, 0, &b16, 16);
                }
                let val = r64(&b, 0);
                let pid = r32(&b, 8);
                let oid = r32(&b, 12);
                let otype = if is_obj { r32(&b, 16) } else { DRM_MODE_OBJECT_CONNECTOR };
                let Some((_, pflags, _)) = prop_meta_spec(pid) else { return Err(EINVAL) };
                if (pflags & P_IMMUTABLE) != 0 { return Err(EINVAL); }
                let mut kg = self.card.kms.lock_inv();
                let k = kg.borrow_mut();
                if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EACCES);
                }
                if !self.has_obj_access(k, oid) { return Err(EACCES); }
                let Some(cls) = classify_kms_obj(oid, k.num_scanouts) else { return Err(ENOENT) };
                match cls {
                    KmsObjClass::Connector(s) if otype == 0 || otype == DRM_MODE_OBJECT_CONNECTOR => {
                        let mut o = k.outputs[s as usize].clone();
                        match pid {
                            PROP_DPMS => {
                                if val > 3 { return Err(EINVAL); }
                                o.conn_dpms = val;
                                o.crtc_active = if val == 0 { 1 } else { 0 };
                            }
                            PROP_CONN_CRTC_ID => {
                                if val != 0 && val != crtc_id_for(s) as u64 { return Err(EINVAL); }
                                o.conn_crtc_id = val as u32;
                            }
                            _ => return Err(EINVAL),
                        }
                        vfs::vops::vec_set(&mut k.outputs, s as usize, o);
                    }
                    KmsObjClass::Crtc(s) if otype == 0 || otype == DRM_MODE_OBJECT_CRTC => {
                        let mut o = k.outputs[s as usize].clone();
                        match pid {
                            PROP_CRTC_ACTIVE => o.crtc_active = (val != 0) as u32,
                            PROP_CRTC_MODE_ID => {
                                let bid = val as u32;
                                if bid != 0 {
                                    let Some(bytes) = k.blobs.get(&bid) else { return Err(ENOENT) };
                                    if bytes.len() < 68 { return Err(EINVAL); }
                                    o.mode = ModeInfo::from_bytes(bytes);
                                }
                                o.crtc_mode_blob = bid;
                            }
                            _ => return Err(EINVAL),
                        }
                        vfs::vops::vec_set(&mut k.outputs, s as usize, o);
                    }
                    KmsObjClass::Plane { scanout, is_cursor } if otype == 0 || otype == DRM_MODE_OBJECT_PLANE => {
                        if pid == PROP_PLANE_FB_ID && val != 0 && !k.fbs.contains_key(&(val as u32)) {
                            return Err(ENOENT);
                        }
                        let mut o = k.outputs[scanout as usize].clone();
                        let mut p = if is_cursor { o.cursor.clone() } else { o.primary.clone() };
                        match pid {
                            PROP_PLANE_FB_ID => p.fb_id = val as u32,
                            PROP_PLANE_CRTC_ID => {
                                if val != 0 && val != crtc_id_for(scanout) as u64 { return Err(EINVAL); }
                                p.crtc_id = val as u32;
                            }
                            PROP_PLANE_CRTC_X => p.crtc_x = val as i64 as i32,
                            PROP_PLANE_CRTC_Y => p.crtc_y = val as i64 as i32,
                            PROP_PLANE_CRTC_W => p.crtc_w = val as u32,
                            PROP_PLANE_CRTC_H => p.crtc_h = val as u32,
                            PROP_PLANE_SRC_X => p.src_x = val as u32,
                            PROP_PLANE_SRC_Y => p.src_y = val as u32,
                            PROP_PLANE_SRC_W => p.src_w = val as u32,
                            PROP_PLANE_SRC_H => p.src_h = val as u32,
                            PROP_CURSOR_HOTSPOT_X => p.hotspot_x = val as i64 as i32,
                            PROP_CURSOR_HOTSPOT_Y => p.hotspot_y = val as i64 as i32,
                            _ => return Err(EINVAL),
                        }
                        if is_cursor { o.cursor = p; } else { o.primary = p; }
                        vfs::vops::vec_set(&mut k.outputs, scanout as usize, o);
                    }
                    _ => return Err(ENOENT),
                }
                Ok(0)
            }
            0xac => {
                // GETPROPBLOB
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                let data = match self.card.kms.lock_inv().borrow().blobs.get(&r32(&b, 0)) {
                    Some(v) => v.clone(),
                    None => return Err(ENOENT),
                };
                let clen = r32(&b, 4) as usize;
                let ptr = r64(&b, 8);
                if clen >= data.len() && ptr != 0 && !data.is_empty() {
                    drm_copy_to_user(ptr, &data)?;
                }
                w32(&mut b, 4, data.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xad => {
                // GETFB
                let mut b = [0u8; 28];
                drm_copy_from_user(&mut b, arg)?;
                let (fb, is_master) = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let fbo = match k.fbs.get(&r32(&b, 0)) {
                        Some(v) => Some(v.clone()),
                        None => None,
                    };
                    let im = k.master == Some(self.client_id);
                    kg.unlock();
                    match fbo {
                        Some(v) => (v, im),
                        None => return Err(ENOENT),
                    }
                };
                let handle = if is_master || crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    self.install_handle(fb.gem.clone())?
                } else { 0 };
                w32(&mut b, 4, fb.width); w32(&mut b, 8, fb.height); w32(&mut b, 12, fb.pitch);
                w32(&mut b, 16, 32); w32(&mut b, 20, 24); w32(&mut b, 24, handle);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xae => {
                // ADDFB
                let mut b = [0u8; 28];
                drm_copy_from_user(&mut b, arg)?;
                let (w, h, pitch, depth, handle) = (r32(&b, 4), r32(&b, 8), r32(&b, 12), r32(&b, 20), r32(&b, 24));
                let (meta, gem) = self.lookup_gem(handle)?;
                validate_addfb_bounds(w, h, pitch, 0, meta.size)?;
                let id = alloc_global_nonzero_id(&NEXT_FB_ID, FB_ID_MIN);
                let fourcc = if depth == 32 { DRM_FORMAT_ARGB8888 } else { DRM_FORMAT_XRGB8888 };
                let old_fb = {
                    let mut kg = self.card.kms.lock_inv();
                    let prev = kg.borrow_mut().fbs.insert(id, Arc::new(Framebuffer { id, gem, width: w, height: h, pitch, offset: 0, fourcc, modifier: 0 }));
                    kg.unlock();
                    prev
                };
                vfs::vops::drop_val(old_fb);
                self.owned_fbs.lock().insert(id, ());
                w32(&mut b, 0, id);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xaf | 0xd0 => {
                // RMFB / CLOSEFB
                let fb_id = match read_val::<u32>(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                self.owned_fbs.lock().remove(&fb_id);
                let mut kg = self.card.kms.lock_inv();
                let k = kg.borrow_mut();
                let Some(removed) = k.fbs.remove(&fb_id) else { return Err(ENOENT) };
                kms_clear_fb_refs(k, fb_id);
                vfs::vops::drop_val(kg);
                vfs::vops::drop_val(removed);
                Ok(0)
            }
            0xb0 => {
                // PAGE_FLIP
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                let cid = r32(&b, 0);
                let fb_id = r32(&b, 4);
                let flags = r32(&b, 8);
                let user_data = r64(&b, 16);
                let now = crate::time::now_ns();
                let cur_seq = vblank_seq_at(now);
                let (s_idx, fb, w, h, need_scanout) = {
                    let mut kg = self.card.kms.lock_inv();
                    let k = kg.borrow_mut();
                    if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                        return Err(EACCES);
                    }
                    let Some(KmsObjClass::Crtc(s)) = classify_kms_obj(cid, k.num_scanouts) else { return Err(ENOENT) };
                    if !self.has_obj_access(k, cid) { return Err(EACCES); }
                    let Some(fb) = k.fbs.get(&fb_id) else { return Err(ENOENT) };
                    let fb = fb.clone();
                    let mut o = k.outputs[s as usize].clone();
                    o.crtc_fb_id = fb_id;
                    o.primary.fb_id = fb_id;
                    let w = o.mode.hdisplay as u32;
                    let h = o.mode.vdisplay as u32;
                    let need_scanout = o.scanout_res != fb.gem.res_id || o.scanout_w != w || o.scanout_h != h;
                    o.scanout_res = fb.gem.res_id; o.scanout_w = w; o.scanout_h = h;
                    vfs::vops::vec_set(&mut k.outputs, s as usize, o);
                    (s, fb, w, h, need_scanout)
                };
                self.flush_fb(s_idx, &fb, w, h, need_scanout, None)?;
                if flags & DRM_MODE_PAGE_FLIP_EVENT != 0 {
                    let target = if (flags & DRM_MODE_PAGE_FLIP_ASYNC) != 0 { cur_seq } else { cur_seq.saturating_add(1) };
                    let deadline = vblank_ts_for_seq(target);
                    if now >= deadline {
                        let ev = build_vblank_event_bytes(2, user_data, target, cid, now);
                        self.events.lock_irqsave().push_back(ev);
                        self.wq.wake_all();
                        global_poll_hub().notify();
                    } else {
                        let item = PendingVblank {
                            deadline_ns: deadline, seq: target as u32, crtc_id: cid, event_type: 2,
                            user_data,
                            file: drm_file_weak(self.client_id),
                            fence: None,
                        };
                        PENDING_VBLANKS.lock_irqsave().push(item);
                        crate::time::start_timer(deadline - now, crate::time::Action::call(drm_vblank_tick));
                    }
                }
                Ok(0)
            }
            0xb1 => {
                // DIRTYFB
                let mut b = [0u8; 24];
                drm_copy_from_user(&mut b, arg)?;
                let fb_id = r32(&b, 0);
                let (s_idx, fb, w, h) = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let Some(fb) = k.fbs.get(&fb_id) else { return Err(ENOENT) };
                    let fb = fb.clone();
                    let mut hit = 0u32;
                    let mut s: usize = 0;
                    let out_len = k.outputs.len();
                    while s < out_len
                        invariant
                            0usize <= s <= out_len,
                            out_len == k.outputs@.len(),
                            k.wf(),
                            (hit as usize) < out_len,
                        decreases out_len - s,
                    {
                        let o = &k.outputs[s];
                        if o.primary.fb_id == fb_id || o.crtc_fb_id == fb_id { hit = s as u32; break; }
                        s += 1;
                    }
                    let o = &k.outputs[hit as usize];
                    (hit, fb, o.mode.hdisplay as u32, o.mode.vdisplay as u32)
                };
                self.flush_fb(s_idx, &fb, w, h, false, None)?;
                Ok(0)
            }
            0xb2 => {
                // CREATE_DUMB
                let mut b = [0u8; 32];
                drm_copy_from_user(&mut b, arg)?;
                let dumb = compute_dumb_buffer(r32(&b, 4), r32(&b, 0), r32(&b, 8))?;
                let gem = DrmCard::alloc_gem(&self.card, dumb.width, dumb.height, dumb.pitch, dumb.size, false)?;
                let handle = self.install_handle(gem)?;
                w32(&mut b, 16, handle);
                w32(&mut b, 20, dumb.pitch);
                w64(&mut b, 24, dumb.size);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xb3 => {
                // MAP_DUMB
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                let (meta, _) = self.lookup_gem(r32(&b, 0))?;
                w64(&mut b, 8, meta.mmap_offset);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xb4 => {
                // DESTROY_DUMB
                let handle = match read_val::<u32>(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let removed = self.remove_gem_handle(handle)?;
                vfs::vops::drop_val(removed);
                Ok(0)
            }
            0xb5 => {
                // GETPLANERESOURCES
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                let univ = self.client_caps.load() & CCAP_UNIVERSAL_PLANES != 0;
                let mut planes = Vec::new();
                if univ {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let mut s: u32 = 0;
                    while s < k.num_scanouts
                        invariant
                            0u32 <= s <= k.num_scanouts,
                            k.wf(),
                        decreases k.num_scanouts - s,
                    {
                        let pp = primary_plane_id_for(s);
                        let cp = cursor_plane_id_for(s);
                        if self.has_obj_access(k, pp) { planes.push(pp); }
                        if self.has_obj_access(k, cp) { planes.push(cp); }
                        s += 1;
                    }
                }
                copy_u32_slice_to_user(r64(&b, 0), r32(&b, 8) as usize, &planes)?;
                w32(&mut b, 8, planes.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xb6 => {
                // GETPLANE
                let mut b = [0u8; 32];
                drm_copy_from_user(&mut b, arg)?;
                let pid = r32(&b, 0);
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let Some(KmsObjClass::Plane { scanout, is_cursor }) = classify_kms_obj(pid, k.num_scanouts) else { return Err(ENOENT) };
                if !self.has_obj_access(k, pid) { return Err(ENOENT); }
                let o = &k.outputs[scanout as usize];
                let st = if is_cursor { &o.cursor } else { &o.primary };
                let fmts: &[u32] = if st.is_cursor {
                    &[DRM_FORMAT_ARGB8888]
                } else {
                    &[DRM_FORMAT_XRGB8888, DRM_FORMAT_ARGB8888, DRM_FORMAT_XBGR8888, DRM_FORMAT_ABGR8888]
                };
                copy_u32_slice_to_user(r64(&b, 24), r32(&b, 20) as usize, fmts)?;
                w32(&mut b, 4, st.crtc_id);
                w32(&mut b, 8, st.fb_id);
                w32(&mut b, 12, 1u32 << scanout);
                w32(&mut b, 16, 0);
                w32(&mut b, 20, fmts.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xb7 => {
                // SETPLANE (48 bytes)
                let mut b = [0u8; 48];
                drm_copy_from_user(&mut b, arg)?;
                let pid = r32(&b, 0);
                let cid = r32(&b, 4);
                let fbid = r32(&b, 8);
                let (cx, cy, cw, ch) = (r32(&b, 16) as i32, r32(&b, 20) as i32, r32(&b, 24), r32(&b, 28));
                let (sx, sy, sh, sw) = (r32(&b, 32), r32(&b, 36), r32(&b, 40), r32(&b, 44));
                let (scanout, is_cursor, fb_opt, mw, mh, need_scanout, c_res, h_x, h_y) = {
                    let mut kg = self.card.kms.lock_inv();
                    let k = kg.borrow_mut();
                    if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                        return Err(EACCES);
                    }
                    if !self.has_obj_access(k, pid) { return Err(EACCES); }
                    let Some(KmsObjClass::Plane { scanout, is_cursor }) = classify_kms_obj(pid, k.num_scanouts) else { return Err(ENOENT) };
                    let np = AtomicPlaneState { scanout, is_cursor, crtc_id: cid, fb_id: fbid, src_x: sx, src_y: sy, src_w: sw, src_h: sh, crtc_x: cx, crtc_y: cy, crtc_w: cw, crtc_h: ch };
                    let empty_extra: Vec<AtomicModeSpec> = Vec::new();
                    let (crtcs, conns, fbs, modes) = copy_bytes_to_atomic_snapshots(&k.outputs, &k.fbs, &empty_extra);
                    let mut nps = Vec::new();
                    nps.push(np);
                    atomic_check(0, k.num_scanouts, &crtcs, &crtcs, &conns, &conns, &nps, &fbs, &modes)?;
                    let fb_opt = if fbid != 0 {
                        match k.fbs.get(&fbid) { Some(v) => Some(v.clone()), None => None }
                    } else { None };
                    let mut o = k.outputs[scanout as usize].clone();
                    let mut p = if is_cursor { o.cursor.clone() } else { o.primary.clone() };
                    p.crtc_id = cid; p.fb_id = fbid; p.crtc_x = cx; p.crtc_y = cy; p.crtc_w = cw; p.crtc_h = ch;
                    p.src_x = sx; p.src_y = sy; p.src_w = sw; p.src_h = sh;
                    if is_cursor { o.cursor = p; } else { o.primary = p; o.crtc_fb_id = fbid; }
                    let mw = o.mode.hdisplay as u32; let mh = o.mode.vdisplay as u32;
                    let res = match fb_opt { Some(ref f) => f.gem.res_id, None => 0 };
                    let need_sc = !is_cursor && (o.scanout_res != res || o.scanout_w != mw || o.scanout_h != mh);
                    if !is_cursor { o.scanout_res = res; o.scanout_w = mw; o.scanout_h = mh; }
                    let hx = o.cursor.hotspot_x;
                    let hy = o.cursor.hotspot_y;
                    vfs::vops::vec_set(&mut k.outputs, scanout as usize, o);
                    (scanout, is_cursor, fb_opt, mw, mh, need_sc, res, hx, hy)
                };
                if is_cursor {
                    if let Some(cfb) = fb_opt {
                        if !cfb.gem.is_3d {
                            cfb.gem.ensure_2d_host(cfb.fourcc)?;
                            self.card.gpu.transfer_to_host_2d(cfb.gem.res_id, 0, 0, u32_max(cfb.width, 1), u32_max(cfb.height, 1), 0)?;
                        }
                        self.card.gpu.cursor_cmd(false, scanout, c_res, i32_nonneg_u32(cx), i32_nonneg_u32(cy), i32_nonneg_u32(h_x), i32_nonneg_u32(h_y));
                    } else {
                        self.card.gpu.cursor_cmd(false, scanout, 0, 0, 0, 0, 0);
                    }
                } else if let Some(fb) = fb_opt {
                    self.flush_fb(scanout, &fb, mw, mh, need_scanout, None)?;
                } else if need_scanout {
                    let _ = self.card.gpu.set_scanout(scanout, 0, 0, 0, 0, 0);
                }
                Ok(0)
            }
            0xb8 => {
                // ADDFB2
                let mut b = [0u8; 104];
                drm_copy_from_user(&mut b, arg)?;
                let (w, h, fourcc, flags, handle, pitch, offset) = (r32(&b, 4), r32(&b, 8), r32(&b, 12), r32(&b, 16), r32(&b, 20), r32(&b, 36), r32(&b, 52));
                if !tdrm::is_supported_fourcc(fourcc) { return Err(EINVAL); }
                let modifier = if flags & 2 != 0 { r64(&b, 72) } else { 0 };
                let (meta, gem) = self.lookup_gem(handle)?;
                validate_addfb_bounds(w, h, pitch, offset, meta.size)?;
                let id = alloc_global_nonzero_id(&NEXT_FB_ID, FB_ID_MIN);
                let old_fb = {
                    let mut kg = self.card.kms.lock_inv();
                    let prev = kg.borrow_mut().fbs.insert(id, Arc::new(Framebuffer { id, gem, width: w, height: h, pitch, offset, fourcc, modifier }));
                    kg.unlock();
                    prev
                };
                vfs::vops::drop_val(old_fb);
                self.owned_fbs.lock().insert(id, ());
                w32(&mut b, 0, id);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xb9 => {
                // OBJ_GETPROPERTIES
                let mut b = [0u8; 32];
                drm_copy_from_user(&mut b, arg)?;
                let (pptr, vptr, cap, obj_id, obj_type) = (r64(&b, 0), r64(&b, 8), r32(&b, 16) as usize, r32(&b, 20), r32(&b, 24));
                let kg = self.card.kms.lock_inv();
                let k = kg.borrow();
                let props = self.obj_props(k, obj_id, obj_type)?;
                if pptr != 0 && vptr != 0 && cap >= props.len() {
                    let mut i: usize = 0;
                    while i < props.len()
                        invariant
                            0usize <= i <= props@.len(),
                        decreases props@.len() - i,
                    {
                        let (pid, val) = props[i];
                        if write_val(pptr.wrapping_add((i as u64).wrapping_mul(4)), &pid).is_err() { return Err(EFAULT); }
                        if write_val(vptr.wrapping_add((i as u64).wrapping_mul(8)), &val).is_err() { return Err(EFAULT); }
                        i += 1;
                    }
                }
                w32(&mut b, 16, props.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xbc => self.ioctl_atomic(arg),
            0xbd => {
                // CREATEPROPBLOB
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                let ptr = r64(&b, 0);
                let len = r32(&b, 8) as usize;
                if len == 0 || len > 16384 { return Err(EINVAL); }
                let mut data = vfs::vops::vec_zeroed(len);
                drm_copy_from_user(&mut data, ptr)?;
                let id = alloc_global_nonzero_id(&NEXT_BLOB_ID, BLOB_ID_MIN);
                self.card.kms.lock_inv().borrow_mut().blobs.insert(id, data);
                w32(&mut b, 12, id);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xbe => {
                let id = match read_val::<u32>(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                self.card.kms.lock_inv().borrow_mut().blobs.remove(&id);
                Ok(0)
            }
            0xce => {
                // GETFB2
                let mut b = [0u8; 104];
                drm_copy_from_user(&mut b, arg)?;
                let (fb, is_master) = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let fbo = match k.fbs.get(&r32(&b, 0)) {
                        Some(v) => Some(v.clone()),
                        None => None,
                    };
                    let im = k.master == Some(self.client_id);
                    kg.unlock();
                    match fbo {
                        Some(v) => (v, im),
                        None => return Err(ENOENT),
                    }
                };
                let handle = if is_master || crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    self.install_handle(fb.gem.clone())?
                } else { 0 };
                fill_bytes_at(&mut b, 0, 0, 104);
                w32(&mut b, 0, fb.id); w32(&mut b, 4, fb.width); w32(&mut b, 8, fb.height);
                w32(&mut b, 12, fb.fourcc); w32(&mut b, 16, 2); w32(&mut b, 20, handle);
                w32(&mut b, 36, fb.pitch); w64(&mut b, 72, fb.modifier);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            _ => Err(EINVAL),
        }
    }

    fn obj_props(&self, k: &KmsState, obj_id: u32, obj_type: u32) -> Result<Vec<(u32, u64)>, i32>
        requires
            k.wf(),
    {
        let atomic = self.client_caps.load() & CCAP_ATOMIC != 0;
        let hotspot = self.client_caps.load() & CCAP_CURSOR_HOTSPOT != 0;
        if !self.has_obj_access(k, obj_id) { return Err(ENOENT); }
        let Some(cls) = classify_kms_obj(obj_id, k.num_scanouts) else { return Err(ENOENT) };
        let mut list: Vec<(u32, u64)> = Vec::new();
        match cls {
            KmsObjClass::Connector(s) if obj_type == 0 || obj_type == DRM_MODE_OBJECT_CONNECTOR => {
                let o = &k.outputs[s as usize];
                list.push((PROP_EDID, o.edid_blob as u64));
                list.push((PROP_DPMS, o.conn_dpms));
                list.push((PROP_LINK_STATUS, 0));
                list.push((PROP_NON_DESKTOP, 0));
                list.push((PROP_CONN_CRTC_ID, o.conn_crtc_id as u64));
            }
            KmsObjClass::Crtc(s) if obj_type == 0 || obj_type == DRM_MODE_OBJECT_CRTC => {
                let o = &k.outputs[s as usize];
                list.push((PROP_CRTC_ACTIVE, o.crtc_active as u64));
                list.push((PROP_CRTC_MODE_ID, o.crtc_mode_blob as u64));
                list.push((PROP_CRTC_OUT_FENCE_PTR, 0));
            }
            KmsObjClass::Plane { scanout, is_cursor } if obj_type == 0 || obj_type == DRM_MODE_OBJECT_PLANE => {
                let o = &k.outputs[scanout as usize];
                let p = if is_cursor { &o.cursor } else { &o.primary };
                let fmt_blob = if is_cursor { k.cursor_fmt_blob } else { k.primary_fmt_blob };
                list.push((PROP_PLANE_TYPE, if is_cursor { 2 } else { 1 }));
                list.push((PROP_PLANE_FB_ID, p.fb_id as u64));
                list.push((PROP_PLANE_IN_FENCE_FD, u64::MAX));
                list.push((PROP_PLANE_CRTC_ID, p.crtc_id as u64));
                list.push((PROP_PLANE_CRTC_X, p.crtc_x as i64 as u64));
                list.push((PROP_PLANE_CRTC_Y, p.crtc_y as i64 as u64));
                list.push((PROP_PLANE_CRTC_W, p.crtc_w as u64));
                list.push((PROP_PLANE_CRTC_H, p.crtc_h as u64));
                list.push((PROP_PLANE_SRC_X, p.src_x as u64));
                list.push((PROP_PLANE_SRC_Y, p.src_y as u64));
                list.push((PROP_PLANE_SRC_W, p.src_w as u64));
                list.push((PROP_PLANE_SRC_H, p.src_h as u64));
                list.push((PROP_PLANE_IN_FORMATS, fmt_blob as u64));
                list.push((PROP_PLANE_FB_DAMAGE, p.damage_blob as u64));
                if is_cursor && hotspot {
                    list.push((PROP_CURSOR_HOTSPOT_X, p.hotspot_x as i64 as u64));
                    list.push((PROP_CURSOR_HOTSPOT_Y, p.hotspot_y as i64 as u64));
                }
            }
            _ => return Err(ENOENT),
        }
        if !atomic {
            let mut filtered = Vec::with_capacity(list.len());
            let mut i: usize = 0;
            while i < list.len()
                invariant
                    0usize <= i <= list@.len(),
                decreases list@.len() - i,
            {
                let (id, v) = list[i];
                if let Some((_, fl, _)) = prop_meta_spec(id) {
                    if fl & P_ATOMIC == 0 {
                        filtered.push((id, v));
                    }
                }
                i += 1;
            }
            list = filtered;
        }
        Ok(list)
    }

    fn ioctl_atomic(&self, arg: u64) -> R {
        let mut b = [0u8; 56];
        drm_copy_from_user(&mut b, arg)?;
        let flags = r32(&b, 0);
        let count_objs = r32(&b, 4) as usize;
        let (objs_ptr, cprops_ptr, props_ptr, pvals_ptr, user_data) =
            (r64(&b, 8), r64(&b, 16), r64(&b, 24), r64(&b, 32), r64(&b, 48));
        let test_only = validate_atomic_limits(flags, count_objs)?;

        let mut updates: Vec<(u32, u32, u64)> = Vec::new();
        let mut prop_cursor = 0u64;
        let mut i: usize = 0;
        while i < count_objs
            invariant
                0usize <= i <= count_objs,
            decreases count_objs - i,
        {
            let Some(op) = objs_ptr.checked_add((i as u64).wrapping_mul(4)) else { return Err(EFAULT) };
            let oid = match read_val::<u32>(op) { Ok(v) => v, Err(_) => return Err(EFAULT) };
            let Some(cp) = cprops_ptr.checked_add((i as u64).wrapping_mul(4)) else { return Err(EFAULT) };
            let nprops = match read_val::<u32>(cp) { Ok(v) => v as usize, Err(_) => return Err(EFAULT) };
            if nprops > 64 { return Err(EINVAL); }
            let mut j: usize = 0;
            while j < nprops
                invariant
                    0usize <= j <= nprops,
                decreases nprops - j,
            {
                let Some(pp) = props_ptr.checked_add(prop_cursor.wrapping_mul(4)) else { return Err(EFAULT) };
                let Some(vp) = pvals_ptr.checked_add(prop_cursor.wrapping_mul(8)) else { return Err(EFAULT) };
                let pid = match read_val::<u32>(pp) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                let val = match read_val::<u64>(vp) { Ok(v) => v, Err(_) => return Err(EFAULT) };
                updates.push((oid, pid, val));
                prop_cursor = prop_cursor.wrapping_add(1);
                j += 1;
            }
            i += 1;
        }

        let mut out_fence_ptrs: Vec<(usize, u64)> = Vec::new();
        let mut in_fence_fds: Vec<i32> = Vec::new();
        let mut touched_crtcs: Vec<usize> = Vec::new();
        let mut flush_jobs: Vec<(u32, Option<Arc<Framebuffer>>, u32, u32, bool, Option<(u32, u32, u32, u32)>)> = Vec::new();
        let mut cursor_jobs: Vec<(u32, Option<Arc<Framebuffer>>, PlaneState, bool, bool)> = Vec::new();
        let emit_vblank = flags & DRM_MODE_PAGE_FLIP_EVENT != 0;
        let nonblock = flags & DRM_MODE_ATOMIC_NONBLOCK != 0;

        {
            let mut kg = self.card.kms.lock_inv();
            let mut k = kg.borrow_mut();
            if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(EACCES);
            }
            let num_sc = k.num_scanouts;
            let mut new_outputs = k.outputs.clone();
            let mut cur_fb_chg = vec_bool_false(num_sc as usize);
            let mut cur_pos_chg = vec_bool_false(num_sc as usize);
            let mut extra_modes: Vec<AtomicModeSpec> = Vec::new();

            let mut ui: usize = 0;
            while ui < updates.len()
                invariant
                    0usize <= ui <= updates@.len(),
                    k.wf(),
                    1u32 <= num_sc <= MAX_SCANOUTS,
                    new_outputs@.len() == num_sc as int,
                    cur_fb_chg@.len() == num_sc as int,
                    cur_pos_chg@.len() == num_sc as int,
                    forall|ti_k: int| 0 <= ti_k < touched_crtcs@.len() ==> touched_crtcs@[ti_k] < MAX_SCANOUTS as usize,
                    forall|oi: int| 0 <= oi < new_outputs@.len() ==> (
                        new_outputs@[oi].gamma_r@.len() == 256usize
                        && new_outputs@[oi].gamma_g@.len() == 256usize
                        && new_outputs@[oi].gamma_b@.len() == 256usize
                    ),
                decreases updates@.len() - ui,
            {
                let (oid, pid, val) = updates[ui];
                if !self.has_obj_access(k, oid) { return Err(EACCES); }
                let Some(cls) = classify_kms_obj(oid, num_sc) else { return Err(ENOENT) };
                let Some((_, pflags, _)) = prop_meta_spec(pid) else { return Err(EINVAL) };
                if (pflags & P_IMMUTABLE) != 0 { return Err(EINVAL); }

                match cls {
                    KmsObjClass::Connector(s) => {
                        let mut o = new_outputs[s as usize].clone();
                        match pid {
                            PROP_CONN_CRTC_ID => {
                                if val != 0 && val != crtc_id_for(s) as u64 { return Err(EINVAL); }
                                o.conn_crtc_id = val as u32;
                            }
                            PROP_DPMS => {
                                if val > 3 { return Err(EINVAL); }
                                o.conn_dpms = val;
                            }
                            _ => return Err(EINVAL),
                        }
                        vfs::vops::vec_set(&mut new_outputs, s as usize, o);
                    }
                    KmsObjClass::Crtc(s) => {
                        if !vec_contains_usize(&touched_crtcs, s as usize) { touched_crtcs.push(s as usize); }
                        let mut o = new_outputs[s as usize].clone();
                        match pid {
                            PROP_CRTC_ACTIVE => o.crtc_active = (val != 0) as u32,
                            PROP_CRTC_MODE_ID => {
                                let bid = val as u32;
                                o.crtc_mode_blob = bid;
                                if bid != 0 {
                                    let Some(bytes) = k.blobs.get(&bid) else { return Err(ENOENT) };
                                    if bytes.len() < 68 { return Err(EINVAL); }
                                    let m = ModeInfo::from_bytes(bytes);
                                    o.mode = m;
                                    extra_modes.push(AtomicModeSpec { id: bid, w: m.hdisplay as u32, h: m.vdisplay as u32 });
                                }
                            }
                            PROP_CRTC_OUT_FENCE_PTR => if val != 0 { out_fence_ptrs.push((s as usize, val)); }
                            _ => return Err(EINVAL),
                        }
                        vfs::vops::vec_set(&mut new_outputs, s as usize, o);
                    }
                    KmsObjClass::Plane { scanout, is_cursor } => {
                        let s = scanout as usize;
                        let mut o = new_outputs[s].clone();
                        let mut p = if is_cursor { o.cursor.clone() } else { o.primary.clone() };
                        match pid {
                            PROP_PLANE_FB_ID => {
                                let fb_id = val as u32;
                                if fb_id != 0 && !k.fbs.contains_key(&fb_id) { return Err(ENOENT); }
                                if is_cursor && p.fb_id != fb_id { vfs::vops::vec_set(&mut cur_fb_chg, s, true); }
                                p.fb_id = fb_id;
                            }
                            PROP_PLANE_IN_FENCE_FD => {
                                let fd = val as i64 as i32;
                                if fd >= 0 { in_fence_fds.push(fd); }
                            }
                            PROP_PLANE_CRTC_ID => {
                                if val != 0 && val != crtc_id_for(scanout) as u64 { return Err(EINVAL); }
                                p.crtc_id = val as u32;
                            }
                            PROP_PLANE_CRTC_X => {
                                if is_cursor { vfs::vops::vec_set(&mut cur_pos_chg, s, true); }
                                p.crtc_x = val as i64 as i32;
                            }
                            PROP_PLANE_CRTC_Y => {
                                if is_cursor { vfs::vops::vec_set(&mut cur_pos_chg, s, true); }
                                p.crtc_y = val as i64 as i32;
                            }
                            PROP_PLANE_CRTC_W => p.crtc_w = val as u32,
                            PROP_PLANE_CRTC_H => p.crtc_h = val as u32,
                            PROP_PLANE_SRC_X => p.src_x = val as u32,
                            PROP_PLANE_SRC_Y => p.src_y = val as u32,
                            PROP_PLANE_SRC_W => p.src_w = val as u32,
                            PROP_PLANE_SRC_H => p.src_h = val as u32,
                            PROP_PLANE_FB_DAMAGE => {
                                let bid = val as u32;
                                if bid != 0 {
                                    let Some(bytes) = k.blobs.get(&bid) else { return Err(ENOENT) };
                                    if bytes.len() % 16 != 0 { return Err(EINVAL); }
                                }
                                p.damage_blob = bid;
                            }
                            PROP_CURSOR_HOTSPOT_X => p.hotspot_x = val as i64 as i32,
                            PROP_CURSOR_HOTSPOT_Y => p.hotspot_y = val as i64 as i32,
                            _ => return Err(EINVAL),
                        }
                        if is_cursor { o.cursor = p; } else { o.primary = p; }
                        vfs::vops::vec_set(&mut new_outputs, s, o);
                    }
                    KmsObjClass::Encoder(_) => return Err(ENOENT),
                }
                ui += 1;
            }

            let empty_extra: Vec<AtomicModeSpec> = Vec::new();
            let (old_crtcs, _, old_conns, _) = {
                let (oc, ocn, _, _) = copy_bytes_to_atomic_snapshots(&k.outputs, &k.fbs, &empty_extra);
                (oc, 0u8, ocn, 0u8)
            };
            let (new_crtcs, new_conns, fbs, modes) = copy_bytes_to_atomic_snapshots(&new_outputs, &k.fbs, &extra_modes);
            let mut plane_snaps = Vec::with_capacity(new_outputs.len().saturating_mul(2));
            let mut si: usize = 0;
            while si < new_outputs.len()
                invariant
                    0usize <= si <= new_outputs@.len(),
                decreases new_outputs@.len() - si,
            {
                let o = &new_outputs[si];
                plane_snaps.push(AtomicPlaneState {
                    scanout: si as u32, is_cursor: false, crtc_id: o.primary.crtc_id, fb_id: o.primary.fb_id,
                    src_x: o.primary.src_x, src_y: o.primary.src_y, src_w: o.primary.src_w, src_h: o.primary.src_h,
                    crtc_x: o.primary.crtc_x, crtc_y: o.primary.crtc_y, crtc_w: o.primary.crtc_w, crtc_h: o.primary.crtc_h,
                });
                plane_snaps.push(AtomicPlaneState {
                    scanout: si as u32, is_cursor: true, crtc_id: o.cursor.crtc_id, fb_id: o.cursor.fb_id,
                    src_x: o.cursor.src_x, src_y: o.cursor.src_y, src_w: o.cursor.src_w, src_h: o.cursor.src_h,
                    crtc_x: o.cursor.crtc_x, crtc_y: o.cursor.crtc_y, crtc_w: o.cursor.crtc_w, crtc_h: o.cursor.crtc_h,
                });
                si += 1;
            }
            atomic_check(flags, num_sc, &old_crtcs, &new_crtcs, &old_conns, &new_conns, &plane_snaps, &fbs, &modes)?;

            let mut in_fences = Vec::with_capacity(in_fence_fds.len());
            let mut fi: usize = 0;
            while fi < in_fence_fds.len()
                invariant
                    0usize <= fi <= in_fence_fds@.len(),
                decreases in_fence_fds@.len() - fi,
            {
                let f = crate::syscall::file(in_fence_fds[fi])?;
                let crate::process::Kind::Anon(a) = &f.kind else { return Err(EINVAL) };
                let Some(sf) = lookup_sync_file_from_anon(a) else { return Err(EINVAL) };
                clone_fences_into(&mut in_fences, &sf.fences);
                fi += 1;
            }

            if test_only { return Ok(0); }

            if !in_fences.is_empty() {
                vfs::vops::drop_val(kg);
                let mut wi: usize = 0;
                while wi < in_fences.len()
                    invariant
                        0usize <= wi <= in_fences@.len(),
                    decreases in_fences@.len() - wi,
                {
                    in_fences[wi].wait(None, true)?;
                    wi += 1;
                }
                kg = self.card.kms.lock_inv();
                k = kg.borrow_mut();
            }

            let mut s: usize = 0;
            let n_out = new_outputs.len();
            while s < n_out
                invariant
                    0usize <= s <= n_out,
                    n_out == new_outputs@.len(),
                    n_out == num_sc as int,
                    cur_fb_chg@.len() == num_sc as int,
                    cur_pos_chg@.len() == num_sc as int,
                    1u32 <= num_sc <= MAX_SCANOUTS,
                    k.wf(),
                    forall|oi: int| 0 <= oi < new_outputs@.len() ==> (
                        new_outputs@[oi].gamma_r@.len() == 256usize
                        && new_outputs@[oi].gamma_g@.len() == 256usize
                        && new_outputs@[oi].gamma_b@.len() == 256usize
                    ),
                decreases n_out - s,
            {
                let mut o = new_outputs[s].clone();
                o.crtc_fb_id = o.primary.fb_id;
                let active_fb = if o.crtc_active != 0 && o.primary.crtc_id == crtc_id_for(s as u32) && o.primary.fb_id != 0 {
                    match k.fbs.get(&o.primary.fb_id) { Some(v) => Some(v.clone()), None => None }
                } else { None };
                let cur_fb = if o.cursor.fb_id != 0 {
                    match k.fbs.get(&o.cursor.fb_id) { Some(v) => Some(v.clone()), None => None }
                } else { None };
                let w = o.mode.hdisplay as u32; let h = o.mode.vdisplay as u32;
                let res = match active_fb { Some(ref f) => f.gem.res_id, None => 0 };
                let need_sc = o.scanout_res != res || o.scanout_w != w || o.scanout_h != h;
                o.scanout_res = res; o.scanout_w = w; o.scanout_h = h;
                o.cursor_res = match cur_fb { Some(ref f) => f.gem.res_id, None => 0 };

                let clip = if o.primary.damage_blob != 0 && !need_sc {
                    if let Some(bytes) = k.blobs.get(&o.primary.damage_blob) {
                        let blen = bytes.len();
                        if blen == 0 {
                            None
                        } else {
                            let mut min_x = u32::MAX; let mut min_y = u32::MAX;
                            let mut max_x = 0u32; let mut max_y = 0u32;
                            let mut boff: usize = 0;
                            while boff <= blen && blen - boff >= 16
                                invariant
                                    0usize <= boff <= blen,
                                    blen == bytes@.len(),
                                    blen <= usize::MAX,
                                decreases blen - boff,
                            {
                                let x1 = i32_nonneg_u32(r32(bytes, boff) as i32);
                                let y1 = i32_nonneg_u32(r32(bytes, boff + 4) as i32);
                                let x2 = i32_nonneg_u32(r32(bytes, boff + 8) as i32);
                                let y2 = i32_nonneg_u32(r32(bytes, boff + 12) as i32);
                                if x2 > x1 && y2 > y1 {
                                    min_x = u32_min(min_x, x1); min_y = u32_min(min_y, y1);
                                    max_x = u32_max(max_x, x2); max_y = u32_max(max_y, y2);
                                }
                                boff += 16;
                            }
                            if max_x > min_x && max_y > min_y { Some((min_x, min_y, max_x, max_y)) } else { None }
                        }
                    } else { None }
                } else { None };
                o.primary.damage_blob = 0;

                if active_fb.is_some() || need_sc {
                    flush_jobs.push((s as u32, active_fb, w, h, need_sc, clip));
                }
                if cur_fb_chg[s] || (cur_fb.is_some() && cur_pos_chg[s]) {
                    cursor_jobs.push((s as u32, cur_fb, o.cursor.clone(), cur_fb_chg[s], cur_pos_chg[s]));
                }
                vfs::vops::vec_set(&mut new_outputs, s, o);
                s += 1;
            }
            if new_outputs.len() == k.num_scanouts as usize {
                k.outputs = new_outputs;
            }
        }

        let mut fji: usize = 0;
        while fji < flush_jobs.len()
            invariant
                0usize <= fji <= flush_jobs@.len(),
            decreases flush_jobs@.len() - fji,
        {
            let (s, ref fb_opt, w, h, need_sc, clip) = flush_jobs[fji];
            if let Some(ref fb) = *fb_opt {
                self.flush_fb(s, fb, w, h, need_sc, clip)?;
            } else if need_sc {
                let _ = self.card.gpu.set_scanout(s, 0, 0, 0, 0, 0);
            }
            fji += 1;
        }
        let mut cji: usize = 0;
        while cji < cursor_jobs.len()
            invariant
                0usize <= cji <= cursor_jobs@.len(),
            decreases cursor_jobs@.len() - cji,
        {
            let (s, ref cur_fb_opt, ref cursor_st, fchg, pchg) = cursor_jobs[cji];
            if let Some(ref cfb) = *cur_fb_opt {
                if !cfb.gem.is_3d {
                    cfb.gem.ensure_2d_host(cfb.fourcc)?;
                    self.card.gpu.transfer_to_host_2d(cfb.gem.res_id, 0, 0, u32_max(cfb.width, 1), u32_max(cfb.height, 1), 0)?;
                }
                self.card.gpu.cursor_cmd(
                    !fchg && pchg,
                    s,
                    cfb.gem.res_id,
                    i32_nonneg_u32(cursor_st.crtc_x),
                    i32_nonneg_u32(cursor_st.crtc_y),
                    i32_nonneg_u32(cursor_st.hotspot_x),
                    i32_nonneg_u32(cursor_st.hotspot_y),
                );
            } else if fchg {
                self.card.gpu.cursor_cmd(false, s, 0, 0, 0, 0, 0);
            }
            cji += 1;
        }

        let now = crate::time::now_ns();
        let target_seq = vblank_seq_at(now).saturating_add(1);
        let deadline = vblank_ts_for_seq(target_seq);
        let pace_async = nonblock || emit_vblank;
        let out_fence = if !out_fence_ptrs.is_empty() {
            let f = DmaFence::new(!pace_async, "crtc_commit", "virtio_gpu");
            let mut nm = [0u8; 32];
            copy_bytes_at(&mut nm, 0, b"atomic\0", 7);
            let mut oi: usize = 0;
            while oi < out_fence_ptrs.len()
                invariant
                    0usize <= oi <= out_fence_ptrs@.len(),
                decreases out_fence_ptrs@.len() - oi,
            {
                let (_, ptr) = out_fence_ptrs[oi];
                let mut fv = Vec::new();
                fv.push(f.clone());
                let fd = SyncFile::new_fd(nm, fv)?;
                if write_val(ptr, &fd).is_err() { return Err(EFAULT); }
                oi += 1;
            }
            Some(f)
        } else { None };

        if pace_async {
            if touched_crtcs.is_empty() { touched_crtcs.push(0); }
            let fw = drm_file_weak(self.client_id);
            let mut ti: usize = 0;
            while ti < touched_crtcs.len()
                invariant
                    0usize <= ti <= touched_crtcs@.len(),
                    forall|tk: int| 0 <= tk < touched_crtcs@.len() ==> touched_crtcs@[tk] < MAX_SCANOUTS as usize,
                decreases touched_crtcs@.len() - ti,
            {
                let s = touched_crtcs[ti];
                let f_opt = if ti == 0 { out_fence.clone() } else { None };
                let item = PendingVblank {
                    deadline_ns: deadline, seq: target_seq as u32, crtc_id: crtc_id_for(s as u32),
                    event_type: if emit_vblank { 2 } else { 0 },
                    user_data,
                    file: fw.clone(),
                    fence: f_opt,
                };
                PENDING_VBLANKS.lock_irqsave().push(item);
                ti += 1;
            }
            crate::time::start_timer(deadline.saturating_sub(now), crate::time::Action::call(drm_vblank_tick));
        } else if let Some(f) = out_fence {
            f.signal_with(0);
        }
        Ok(0)
    }

    fn ioctl_lease(&self, nr: u32, arg: u64) -> R {
        if self.is_render { return Err(EACCES); }
        match nr {
            0xc7 => {
                // LIST_LESSEES: count_lessees(4), pad(4), lessees_ptr(8) -> 16 bytes
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                if r32(&b, 4) != 0 { return Err(EINVAL); }
                let cap = r32(&b, 0) as usize;
                let ptr = r64(&b, 8);
                let ids: Vec<u32> = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let mut out = Vec::new();
                    let lids = vfs::vops::btree_keys(&k.leases);
                    let mut li: usize = 0;
                    while li < lids.len()
                        invariant 0usize <= li <= lids@.len(),
                        decreases lids@.len() - li,
                    {
                        let id = lids[li];
                        if let Some(l) = k.leases.get(&id) {
                            if !l.revoked { out.push(id); }
                        }
                        li += 1;
                    }
                    out
                };
                if ptr != 0 && cap > 0 {
                    let n = if ids.len() < cap { ids.len() } else { cap };
                    copy_u32_slice_to_user(ptr, n, &ids[..n])?;
                }
                w32(&mut b, 0, ids.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xc8 => {
                // GET_LEASE: count_objects(4), pad(4), objects_ptr(8) -> 16 bytes
                let mut b = [0u8; 16];
                drm_copy_from_user(&mut b, arg)?;
                if r32(&b, 4) != 0 { return Err(EINVAL); }
                let cap = r32(&b, 0) as usize;
                let ptr = r64(&b, 8);
                let objs: Vec<u32> = {
                    let kg = self.card.kms.lock_inv();
                    let k = kg.borrow();
                    let mut out = Vec::new();
                    let mut s: u32 = 0;
                    while s < k.num_scanouts
                        invariant
                            0u32 <= s <= k.num_scanouts,
                            k.wf(),
                        decreases k.num_scanouts - s,
                    {
                        let ids = kms_scanout_obj_ids(s);
                        let mut j: usize = 0;
                        while j < 5
                            invariant
                                0usize <= j <= 5usize,
                            decreases 5usize - j,
                        {
                            let id = ids[j];
                            if self.has_obj_access(k, id) { out.push(id); }
                            j += 1;
                        }
                        s += 1;
                    }
                    out
                };
                if ptr != 0 && cap > 0 {
                    let n = if objs.len() < cap { objs.len() } else { cap };
                    copy_u32_slice_to_user(ptr, n, &objs[..n])?;
                }
                w32(&mut b, 0, objs.len() as u32);
                drm_copy_to_user(arg, &b)?;
                Ok(0)
            }
            0xc9 => {
                // REVOKE_LEASE: lessee_id(4)
                let lid = match read_val::<u32>(arg) {
                    Ok(v) => v,
                    Err(_) => return Err(EFAULT),
                };
                let mut kg = self.card.kms.lock_inv();
                let k = kg.borrow_mut();
                if self.lessee_id == 0 && k.master != Some(self.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EACCES);
                }
                let Some(l) = k.leases.get_mut(&lid) else { return Err(ENOENT) };
                if l.owner_client != self.client_id && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                    return Err(EACCES);
                }
                l.revoked = true;
                Ok(0)
            }
            _ => Err(EINVAL),
        }
    }
}

fn drm_create_lease_inner(f: &DrmFile, arg: u64, ns: &Arc<vfs::Vfs>, loc: vfs::Loc) -> R {
    if f.is_render { return Err(EACCES); }
    // CREATE_LEASE: object_ids(8), object_count(4), flags(4), lessee_id(4), fd(4) -> 24 bytes
    let mut b = [0u8; 24];
    drm_copy_from_user(&mut b, arg)?;
    let obj_ptr = r64(&b, 0);
    let obj_cnt = r32(&b, 8) as usize;
    let flags = r32(&b, 12);
    if (flags & !(crate::process::O_CLOEXEC | crate::process::O_RDWR)) != 0 || obj_cnt > 256 {
        return Err(EINVAL);
    }
    let mut req_objs = Vec::with_capacity(obj_cnt);
    let mut i: usize = 0;
    while i < obj_cnt
        invariant
            0usize <= i <= obj_cnt,
            obj_cnt <= 256usize,
        decreases obj_cnt - i,
    {
        let v = match read_val::<u32>(obj_ptr.wrapping_add((i as u64) * 4)) {
            Ok(x) => x,
            Err(_) => return Err(EFAULT),
        };
        req_objs.push(v);
        i += 1;
    }
    let lessee_id = {
        let mut kg = f.card.kms.lock_inv();
        let k = kg.borrow_mut();
        if f.lessee_id == 0 && k.master != Some(f.client_id) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
            return Err(EACCES);
        }
        let mut master_objs = Vec::new();
        let mut s: u32 = 0;
        while s < k.num_scanouts
            invariant
                0u32 <= s <= k.num_scanouts,
                k.wf(),
            decreases k.num_scanouts - s,
        {
            let ids = kms_scanout_obj_ids(s);
            let mut j: usize = 0;
            while j < 5
                invariant
                    0usize <= j <= 5usize,
                decreases 5usize - j,
            {
                let id = ids[j];
                if f.has_obj_access(k, id) { master_objs.push(id); }
                j += 1;
            }
            s += 1;
        }
        let mut already = Vec::new();
        let lids = vfs::vops::btree_keys(&k.leases);
        let mut lki: usize = 0;
        while lki < lids.len()
            invariant 0usize <= lki <= lids@.len(),
            decreases lids@.len() - lki,
        {
            if let Some(l) = k.leases.get(&lids[lki]) {
                if !l.revoked {
                    let mut li: usize = 0;
                    while li < l.objects.len()
                        invariant
                            0usize <= li <= l.objects@.len(),
                        decreases l.objects@.len() - li,
                    {
                        already.push(l.objects[li]);
                        li += 1;
                    }
                }
            }
            lki += 1;
        }
        let univ = f.client_caps.load() & CCAP_UNIVERSAL_PLANES != 0;
        validate_lease_request(&master_objs, &already, &req_objs, k.num_scanouts, univ)?;
        let lid = k.next_lease_id;
        let next_lid = lid.wrapping_add(1);
        k.next_lease_id = if next_lid < 1 { 1 } else { next_lid };
        k.leases.insert(lid, LeaseRecord { owner_client: f.client_id, objects: req_objs, revoked: false });
        lid
    };
    let ft = crate::syscall::files()?;
    let lessee_df = DrmFile::new(f.card.clone(), false, lessee_id);
    let lessee_file = vfs::CharDeviceHandle::new(Arc::new(DrmFileHandle(lessee_df)));
    let file = crate::process::File::new_with_path(
        crate::process::Kind::Chr { dev: lessee_file, ns: ns.clone(), loc },
        flags & !crate::process::O_CLOEXEC,
        Some(String::from("/dev/dri/card0")),
    );
    let fd = ft.alloc(0, crate::process::Fd { file, cloexec: (flags & crate::process::O_CLOEXEC) != 0 })?;
    w32(&mut b, 16, lessee_id);
    w32(&mut b, 20, fd as u32);
    drm_copy_to_user(arg, &b)?;
    Ok(0)
}

pub fn try_ioctl_create_lease(
    dev: &vfs::CharDeviceHandle,
    cmd: u32,
    arg: u64,
    ns: &Arc<vfs::Vfs>,
    loc: vfs::Loc,
) -> Option<vfs::Result<i64>> {
    let ioc_type = (cmd >> 8) & 0xff;
    let nr = cmd & 0xff;
    if ioc_type != b'd' as u32 || nr != 0xc6 {
        return None;
    }
    let id = dev.dev_id()?;
    if id & DRM_DEV_ID_TAG == 0 {
        return None;
    }
    let key = (id & !DRM_DEV_ID_TAG) as usize;
    let f = {
        let df = DRM_FILES.lock();
        match df.get(&key) {
            Some(w) => w.upgrade(),
            None => None,
        }
    }?;
    DRM_STAT_IOCTLS.fetch_add(1);
    Some(drm_create_lease_inner(&f, arg, ns, loc))
}

} // verus!
