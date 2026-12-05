// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified DRM multi-scanout ID algebra, atomic check validator, vblank pacing,
//! syncobj readiness logic, DRM lease validation, and virtio-gpu blob validation.
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MAX_SCANOUTS: u32 = 16;
pub const KMS_BASE_ID: u32 = 31;
pub const KMS_STRIDE: u32 = 5;
pub const BLOB_ID_MIN_MULTI: u32 = 200;
pub const FB_ID_MIN_MULTI: u32 = 1000;

pub const DRM_MODE_OBJECT_CRTC: u32 = 0xcccccccc;
pub const DRM_MODE_OBJECT_CONNECTOR: u32 = 0xc0c0c0c0;
pub const DRM_MODE_OBJECT_ENCODER: u32 = 0xe0e0e0e0;
pub const DRM_MODE_OBJECT_FB: u32 = 0xfbfbfbfb;
pub const DRM_MODE_OBJECT_PLANE: u32 = 0xeeeeeeee;
pub const DRM_MODE_OBJECT_ANY: u32 = 0;

pub const DRM_MODE_PAGE_FLIP_EVENT: u32 = 0x01;
pub const DRM_MODE_PAGE_FLIP_ASYNC: u32 = 0x02;
pub const DRM_MODE_ATOMIC_TEST_ONLY: u32 = 0x0100;
pub const DRM_MODE_ATOMIC_NONBLOCK: u32 = 0x0200;
pub const DRM_MODE_ATOMIC_ALLOW_MODESET: u32 = 0x0400;

pub const DRM_FORMAT_XRGB8888: u32 = 0x3432_5258;
pub const DRM_FORMAT_ARGB8888: u32 = 0x3432_5241;
pub const DRM_FORMAT_XBGR8888: u32 = 0x3432_4258;
pub const DRM_FORMAT_ABGR8888: u32 = 0x3432_4241;
pub const DRM_FORMAT_BGRX8888: u32 = 0x3432_5842;
pub const DRM_FORMAT_BGRA8888: u32 = 0x3432_4142;
pub const DRM_FORMAT_RGBX8888: u32 = 0x3432_5852;
pub const DRM_FORMAT_RGBA8888: u32 = 0x3432_4152;

pub const VBLANK_PERIOD_NS: u64 = 16_666_667;
pub const DRM_VBLANK_RELATIVE: u32 = 0x0000_0001;
pub const DRM_VBLANK_HIGH_CRTC_MASK: u32 = 0x0000_003e;
pub const DRM_VBLANK_HIGH_CRTC_SHIFT: u32 = 1;
pub const DRM_VBLANK_EVENT: u32 = 0x0400_0000;
pub const DRM_VBLANK_FLIP: u32 = 0x0800_0000;
pub const DRM_VBLANK_NEXTONMISS: u32 = 0x1000_0000;
pub const DRM_VBLANK_SECONDARY: u32 = 0x2000_0000;
pub const DRM_VBLANK_SIGNAL: u32 = 0x4000_0000;

pub const DRM_CRTC_SEQUENCE_RELATIVE: u32 = 0x0000_0001;
pub const DRM_CRTC_SEQUENCE_NEXT_ON_MISS: u32 = 0x0000_0002;

pub const SYNCOBJ_WAIT_ALL: u32 = 1u32 << 0;
pub const SYNCOBJ_WAIT_FOR_SUBMIT: u32 = 1u32 << 1;
pub const SYNCOBJ_WAIT_AVAILABLE: u32 = 1u32 << 2;
pub const SYNCOBJ_WAIT_DEADLINE: u32 = 1u32 << 3;

pub const VIRTGPU_BLOB_MEM_GUEST: u32 = 1;
pub const VIRTGPU_BLOB_MEM_HOST3D: u32 = 2;
pub const VIRTGPU_BLOB_MEM_HOST3D_GUEST: u32 = 3;
pub const VIRTGPU_BLOB_FLAG_USE_MAPPABLE: u32 = 1;
pub const VIRTGPU_BLOB_FLAG_USE_SHAREABLE: u32 = 2;
pub const VIRTGPU_BLOB_FLAG_USE_CROSS_DEVICE: u32 = 4;
pub const MAX_BLOB_SIZE: u64 = 256 * 1024 * 1024;
pub const DRM_PAGE_SIZE: u64 = 4096;

pub open spec fn spec_conn_id(s: u32) -> u32 { (KMS_BASE_ID + s * KMS_STRIDE) as u32 }
pub open spec fn spec_enc_id(s: u32) -> u32 { (KMS_BASE_ID + s * KMS_STRIDE + 1) as u32 }
pub open spec fn spec_crtc_id(s: u32) -> u32 { (KMS_BASE_ID + s * KMS_STRIDE + 2) as u32 }
pub open spec fn spec_primary_plane_id(s: u32) -> u32 { (KMS_BASE_ID + s * KMS_STRIDE + 3) as u32 }
pub open spec fn spec_cursor_plane_id(s: u32) -> u32 { (KMS_BASE_ID + s * KMS_STRIDE + 4) as u32 }

pub const fn conn_id_for(s: u32) -> (id: u32)
    requires
        s < MAX_SCANOUTS,
    ensures
        id == spec_conn_id(s),
        KMS_BASE_ID <= id && id < BLOB_ID_MIN_MULTI,
        (id - KMS_BASE_ID) % (KMS_STRIDE as int) == 0,
        (id - KMS_BASE_ID) / (KMS_STRIDE as int) == s as int,
{
    KMS_BASE_ID + s * KMS_STRIDE
}

pub const fn enc_id_for(s: u32) -> (id: u32)
    requires
        s < MAX_SCANOUTS,
    ensures
        id == spec_enc_id(s),
        KMS_BASE_ID < id && id < BLOB_ID_MIN_MULTI,
        (id - KMS_BASE_ID) % (KMS_STRIDE as int) == 1,
        (id - KMS_BASE_ID) / (KMS_STRIDE as int) == s as int,
{
    KMS_BASE_ID + s * KMS_STRIDE + 1
}

pub const fn crtc_id_for(s: u32) -> (id: u32)
    requires
        s < MAX_SCANOUTS,
    ensures
        id == spec_crtc_id(s),
        KMS_BASE_ID < id && id < BLOB_ID_MIN_MULTI,
        (id - KMS_BASE_ID) % (KMS_STRIDE as int) == 2,
        (id - KMS_BASE_ID) / (KMS_STRIDE as int) == s as int,
{
    KMS_BASE_ID + s * KMS_STRIDE + 2
}

pub const fn primary_plane_id_for(s: u32) -> (id: u32)
    requires
        s < MAX_SCANOUTS,
    ensures
        id == spec_primary_plane_id(s),
        KMS_BASE_ID < id && id < BLOB_ID_MIN_MULTI,
        (id - KMS_BASE_ID) % (KMS_STRIDE as int) == 3,
        (id - KMS_BASE_ID) / (KMS_STRIDE as int) == s as int,
{
    KMS_BASE_ID + s * KMS_STRIDE + 3
}

pub const fn cursor_plane_id_for(s: u32) -> (id: u32)
    requires
        s < MAX_SCANOUTS,
    ensures
        id == spec_cursor_plane_id(s),
        KMS_BASE_ID < id && id < BLOB_ID_MIN_MULTI,
        (id - KMS_BASE_ID) % (KMS_STRIDE as int) == 4,
        (id - KMS_BASE_ID) / (KMS_STRIDE as int) == s as int,
{
    KMS_BASE_ID + s * KMS_STRIDE + 4
}

pub proof fn lemma_multi_kms_ids_distinct(s1: u32, s2: u32)
    requires
        s1 < MAX_SCANOUTS,
        s2 < MAX_SCANOUTS,
    ensures
        spec_conn_id(0) == 31u32,
        spec_enc_id(0) == 32u32,
        spec_crtc_id(0) == 33u32,
        spec_primary_plane_id(0) == 34u32,
        spec_cursor_plane_id(0) == 35u32,
        s1 != s2 ==> spec_conn_id(s1) != spec_conn_id(s2),
        s1 != s2 ==> spec_crtc_id(s1) != spec_crtc_id(s2),
        spec_conn_id(s1) != spec_enc_id(s2),
        spec_conn_id(s1) != spec_crtc_id(s2),
        spec_conn_id(s1) != spec_primary_plane_id(s2),
        spec_conn_id(s1) != spec_cursor_plane_id(s2),
        spec_crtc_id(s1) != spec_primary_plane_id(s2),
        spec_primary_plane_id(s1) != spec_cursor_plane_id(s2),
        spec_cursor_plane_id(s1) < BLOB_ID_MIN_MULTI,
        BLOB_ID_MIN_MULTI < FB_ID_MIN_MULTI,
{
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KmsObjClass {
    Connector(u32),
    Encoder(u32),
    Crtc(u32),
    Plane { scanout: u32, is_cursor: bool },
}

pub fn classify_kms_obj(id: u32, num_scanouts: u32) -> (res: Option<KmsObjClass>)
    requires
        1 <= num_scanouts && num_scanouts <= MAX_SCANOUTS,
    ensures
        res.is_some() ==> ({
            let c = res.unwrap();
            match c {
                KmsObjClass::Connector(s) => s < num_scanouts && id == spec_conn_id(s),
                KmsObjClass::Encoder(s) => s < num_scanouts && id == spec_enc_id(s),
                KmsObjClass::Crtc(s) => s < num_scanouts && id == spec_crtc_id(s),
                KmsObjClass::Plane { scanout, is_cursor } => scanout < num_scanouts
                    && (if is_cursor { id == spec_cursor_plane_id(scanout) } else { id == spec_primary_plane_id(scanout) }),
            }
        }),
{
    if id < KMS_BASE_ID {
        return None;
    }
    let rel = id - KMS_BASE_ID;
    let s = rel / KMS_STRIDE;
    let rem = rel % KMS_STRIDE;
    if s >= num_scanouts {
        return None;
    }
    if rem == 0 {
        Some(KmsObjClass::Connector(s))
    } else if rem == 1 {
        Some(KmsObjClass::Encoder(s))
    } else if rem == 2 {
        Some(KmsObjClass::Crtc(s))
    } else if rem == 3 {
        Some(KmsObjClass::Plane { scanout: s, is_cursor: false })
    } else {
        Some(KmsObjClass::Plane { scanout: s, is_cursor: true })
    }
}

pub const fn is_supported_fourcc(fourcc: u32) -> (ok: bool) {
    fourcc == DRM_FORMAT_XRGB8888
        || fourcc == DRM_FORMAT_ARGB8888
        || fourcc == DRM_FORMAT_XBGR8888
        || fourcc == DRM_FORMAT_ABGR8888
        || fourcc == DRM_FORMAT_BGRX8888
        || fourcc == DRM_FORMAT_BGRA8888
        || fourcc == DRM_FORMAT_RGBX8888
        || fourcc == DRM_FORMAT_RGBA8888
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AtomicCrtcState {
    pub active: bool,
    pub mode_id: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AtomicConnState {
    pub connected: bool,
    pub crtc_id: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AtomicPlaneState {
    pub scanout: u32,
    pub is_cursor: bool,
    pub crtc_id: u32,
    pub fb_id: u32,
    pub src_x: u32,
    pub src_y: u32,
    pub src_w: u32,
    pub src_h: u32,
    pub crtc_x: i32,
    pub crtc_y: i32,
    pub crtc_w: u32,
    pub crtc_h: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AtomicFbSpec {
    pub id: u32,
    pub width: u32,
    pub height: u32,
    pub fourcc: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct AtomicModeSpec {
    pub id: u32,
    pub w: u32,
    pub h: u32,
}

pub fn find_mode(modes: &Vec<AtomicModeSpec>, id: u32) -> (res: Option<(u32, u32)>) {
    let mut i: usize = 0;
    while i < modes.len()
        invariant
            0 <= i <= modes@.len(),
        decreases modes@.len() - i,
    {
        if modes[i].id == id {
            return Some((modes[i].w, modes[i].h));
        }
        i += 1;
    }
    None
}

pub fn find_fb(fbs: &Vec<AtomicFbSpec>, id: u32) -> (res: Option<AtomicFbSpec>) {
    let mut i: usize = 0;
    while i < fbs.len()
        invariant
            0 <= i <= fbs@.len(),
        decreases fbs@.len() - i,
    {
        if fbs[i].id == id {
            return Some(fbs[i]);
        }
        i += 1;
    }
    None
}

pub fn atomic_check(
    flags: u32,
    num_scanouts: u32,
    old_crtcs: &Vec<AtomicCrtcState>,
    new_crtcs: &Vec<AtomicCrtcState>,
    old_conns: &Vec<AtomicConnState>,
    new_conns: &Vec<AtomicConnState>,
    planes: &Vec<AtomicPlaneState>,
    fbs: &Vec<AtomicFbSpec>,
    modes: &Vec<AtomicModeSpec>,
) -> (res: Result<(), i32>)
    requires
        1 <= num_scanouts && num_scanouts <= MAX_SCANOUTS,
        old_crtcs@.len() == num_scanouts as usize,
        new_crtcs@.len() == num_scanouts as usize,
        old_conns@.len() == num_scanouts as usize,
        new_conns@.len() == num_scanouts as usize,
{
    let allowed = DRM_MODE_PAGE_FLIP_EVENT
        | DRM_MODE_PAGE_FLIP_ASYNC
        | DRM_MODE_ATOMIC_TEST_ONLY
        | DRM_MODE_ATOMIC_NONBLOCK
        | DRM_MODE_ATOMIC_ALLOW_MODESET;
    if (flags & !allowed) != 0 {
        return Err(EINVAL);
    }
    let allow_modeset = (flags & DRM_MODE_ATOMIC_ALLOW_MODESET) != 0;

    let mut s: usize = 0;
    let n = num_scanouts as usize;
    while s < n
        invariant
            0 <= s <= n,
            n == num_scanouts as usize,
            n <= MAX_SCANOUTS as usize,
            old_crtcs@.len() == n,
            new_crtcs@.len() == n,
            old_conns@.len() == n,
            new_conns@.len() == n,
        decreases n - s,
    {
        let oc = old_crtcs[s];
        let nc = new_crtcs[s];
        let ocn = old_conns[s];
        let ncn = new_conns[s];
        let modeset_changed = oc.active != nc.active
            || oc.mode_id != nc.mode_id
            || ocn.crtc_id != ncn.crtc_id;
        if modeset_changed && !allow_modeset {
            return Err(EINVAL);
        }
        let cid = crtc_id_for(s as u32);
        if ncn.crtc_id != 0 && ncn.crtc_id != cid {
            return Err(EINVAL);
        }
        if nc.active {
            if nc.mode_id == 0 || ncn.crtc_id != cid || !ncn.connected {
                return Err(EINVAL);
            }
            match find_mode(modes, nc.mode_id) {
                Some((mw, mh)) => {
                    if mw == 0 || mh == 0 {
                        return Err(EINVAL);
                    }
                }
                None => return Err(ENOENT),
            }
        }
        s += 1;
    }

    let mut p_idx: usize = 0;
    while p_idx < planes.len()
        invariant
            0 <= p_idx <= planes@.len(),
            new_crtcs@.len() == num_scanouts as usize,
            1 <= num_scanouts && num_scanouts <= MAX_SCANOUTS,
        decreases planes@.len() - p_idx,
    {
        let p = planes[p_idx];
        if p.scanout >= num_scanouts {
            return Err(EINVAL);
        }
        if p.crtc_id == 0 && p.fb_id == 0 {
            p_idx += 1;
            continue;
        }
        if p.crtc_id == 0 || p.fb_id == 0 {
            return Err(EINVAL);
        }
        let expected_crtc = crtc_id_for(p.scanout);
        if p.crtc_id != expected_crtc {
            return Err(EINVAL);
        }
        let fb = match find_fb(fbs, p.fb_id) {
            Some(f) => f,
            None => return Err(ENOENT),
        };
        if !is_supported_fourcc(fb.fourcc) || fb.width == 0 || fb.height == 0 {
            return Err(EINVAL);
        }
        if p.src_w == 0 || p.src_h == 0 || p.crtc_w == 0 || p.crtc_h == 0 {
            return Err(EINVAL);
        }
        // Source rectangle in 16.16 fixed point must fit inside framebuffer.
        let sx = (p.src_x >> 16u32) as u64;
        let sy = (p.src_y >> 16u32) as u64;
        let sw_ceil = ((p.src_w as u64) + 0xffffu64) >> 16u64;
        let sh_ceil = ((p.src_h as u64) + 0xffffu64) >> 16u64;
        let sx_end = match sx.checked_add(sw_ceil) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        let sy_end = match sy.checked_add(sh_ceil) {
            Some(v) => v,
            None => return Err(EINVAL),
        };
        if sx_end > (fb.width as u64) || sy_end > (fb.height as u64) {
            return Err(ENOSPC);
        }
        // Reject unsupported scaling (non-1:1 or fractional scale).
        let req_sw = (p.crtc_w as u64) << 16u64;
        let req_sh = (p.crtc_h as u64) << 16u64;
        if (p.src_w as u64) != req_sw || (p.src_h as u64) != req_sh {
            return Err(ERANGE);
        }
        // Check CRTC active destination bounds on primary plane.
        let crtc_state = new_crtcs[p.scanout as usize];
        if !p.is_cursor {
            if !crtc_state.active {
                return Err(EINVAL);
            }
            let (mw, mh) = match find_mode(modes, crtc_state.mode_id) {
                Some(dim) => dim,
                None => return Err(ENOENT),
            };
            if p.crtc_x < 0 || p.crtc_y < 0 {
                return Err(ERANGE);
            }
            let dx_end = (p.crtc_x as u64) + (p.crtc_w as u64);
            let dy_end = (p.crtc_y as u64) + (p.crtc_h as u64);
            if dx_end > (mw as u64) || dy_end > (mh as u64) {
                return Err(ERANGE);
            }
        }
        p_idx += 1;
    }

    Ok(())
}

pub const fn vblank_seq_at(now_ns: u64) -> (seq: u64) {
    now_ns / VBLANK_PERIOD_NS
}

pub const fn vblank_ts_for_seq(seq: u64) -> (ns: u64) {
    seq.saturating_mul(VBLANK_PERIOD_NS)
}

pub fn plan_wait_vblank(
    req_type: u32,
    req_seq: u32,
    cur_seq: u64,
    num_scanouts: u32,
) -> (res: Result<(u32, u64, bool), i32>)
    requires
        1 <= num_scanouts && num_scanouts <= MAX_SCANOUTS,
    ensures
        res.is_ok() ==> res.unwrap().0 < num_scanouts,
{
    if (req_type & DRM_VBLANK_SIGNAL) != 0 {
        return Err(EINVAL);
    }
    let allowed = DRM_VBLANK_RELATIVE
        | DRM_VBLANK_HIGH_CRTC_MASK
        | DRM_VBLANK_EVENT
        | DRM_VBLANK_FLIP
        | DRM_VBLANK_NEXTONMISS
        | DRM_VBLANK_SECONDARY;
    if (req_type & !allowed) != 0 {
        return Err(EINVAL);
    }
    let high_crtc = (req_type & DRM_VBLANK_HIGH_CRTC_MASK) >> DRM_VBLANK_HIGH_CRTC_SHIFT;
    let crtc_idx = if high_crtc != 0 {
        high_crtc
    } else if (req_type & DRM_VBLANK_SECONDARY) != 0 {
        1u32
    } else {
        0u32
    };
    if crtc_idx >= num_scanouts {
        return Err(EINVAL);
    }
    let is_rel = (req_type & DRM_VBLANK_RELATIVE) != 0;
    let next_on_miss = (req_type & DRM_VBLANK_NEXTONMISS) != 0;
    let want_event = (req_type & DRM_VBLANK_EVENT) != 0;
    let target = if is_rel {
        let base = cur_seq.saturating_add(req_seq as u64);
        if req_seq == 0 && next_on_miss {
            base.saturating_add(1)
        } else {
            base
        }
    } else {
        let abs = req_seq as u64;
        if abs <= cur_seq && next_on_miss {
            cur_seq.saturating_add(1)
        } else {
            abs
        }
    };
    Ok((crtc_idx, target, want_event))
}

pub fn plan_crtc_queue_seq(flags: u32, req_seq: u64, cur_seq: u64) -> (res: Result<u64, i32>) {
    let allowed = DRM_CRTC_SEQUENCE_RELATIVE | DRM_CRTC_SEQUENCE_NEXT_ON_MISS;
    if (flags & !allowed) != 0 {
        return Err(EINVAL);
    }
    let rel = (flags & DRM_CRTC_SEQUENCE_RELATIVE) != 0;
    let next_miss = (flags & DRM_CRTC_SEQUENCE_NEXT_ON_MISS) != 0;
    if rel {
        let target = cur_seq.saturating_add(req_seq);
        if req_seq == 0 && next_miss {
            Ok(target.saturating_add(1))
        } else {
            Ok(target)
        }
    } else if req_seq <= cur_seq && next_miss {
        Ok(cur_seq.saturating_add(1))
    } else {
        Ok(req_seq)
    }
}

pub const fn syncobj_validate_wait_flags(flags: u32, timeline: bool) -> (res: Result<(), i32>) {
    let allowed = if timeline {
        SYNCOBJ_WAIT_ALL | SYNCOBJ_WAIT_FOR_SUBMIT | SYNCOBJ_WAIT_AVAILABLE | SYNCOBJ_WAIT_DEADLINE
    } else {
        SYNCOBJ_WAIT_ALL | SYNCOBJ_WAIT_FOR_SUBMIT | SYNCOBJ_WAIT_DEADLINE
    };
    if (flags & !allowed) != 0 {
        Err(EINVAL)
    } else {
        Ok(())
    }
}

pub fn syncobj_find_satisfied(ready: &Vec<bool>, wait_all: bool) -> (res: (bool, Option<u32>)) {
    if ready.len() == 0 {
        return (true, Some(0));
    }
    let mut first: Option<u32> = None;
    let mut all_ok = true;
    let mut i: usize = 0;
    while i < ready.len()
        invariant
            0 <= i <= ready@.len(),
        decreases ready@.len() - i,
    {
        if ready[i] {
            if first.is_none() {
                first = Some(i as u32);
            }
        } else {
            all_ok = false;
        }
        i += 1;
    }
    if wait_all {
        (all_ok, first)
    } else {
        (first.is_some(), first)
    }
}

pub fn contains_u32(hay: &Vec<u32>, needle: u32) -> (found: bool) {
    let mut i: usize = 0;
    while i < hay.len()
        invariant
            0 <= i <= hay@.len(),
        decreases hay@.len() - i,
    {
        if hay[i] == needle {
            return true;
        }
        i += 1;
    }
    false
}

pub fn validate_lease_request(
    master_objs: &Vec<u32>,
    already_leased: &Vec<u32>,
    req_objs: &Vec<u32>,
    num_scanouts: u32,
    universal_planes: bool,
) -> (res: Result<(), i32>)
    requires
        1 <= num_scanouts && num_scanouts <= MAX_SCANOUTS,
{
    if req_objs.len() == 0 {
        return Ok(());
    }
    if req_objs.len() > 256 {
        return Err(EINVAL);
    }
    let mut crtc_cnt: u32 = 0;
    let mut conn_cnt: u32 = 0;
    let mut plane_cnt: u32 = 0;
    let mut i: usize = 0;
    while i < req_objs.len()
        invariant
            0 <= i <= req_objs@.len(),
            req_objs@.len() <= 256usize,
            1 <= num_scanouts && num_scanouts <= MAX_SCANOUTS,
            crtc_cnt <= i as u32,
            conn_cnt <= i as u32,
            plane_cnt <= i as u32,
        decreases req_objs@.len() - i,
    {
        let id = req_objs[i];
        // Duplicate check
        let mut j: usize = 0;
        while j < i
            invariant
                0 <= j <= i,
                i < req_objs@.len(),
            decreases i - j,
        {
            if req_objs[j] == id {
                return Err(EINVAL);
            }
            j += 1;
        }
        if !contains_u32(master_objs, id) {
            return Err(EACCES);
        }
        if contains_u32(already_leased, id) {
            return Err(EBUSY);
        }
        match classify_kms_obj(id, num_scanouts) {
            Some(KmsObjClass::Crtc(_)) => crtc_cnt += 1,
            Some(KmsObjClass::Connector(_)) => conn_cnt += 1,
            Some(KmsObjClass::Plane { .. }) => plane_cnt += 1,
            Some(KmsObjClass::Encoder(_)) => {}
            None => return Err(EINVAL),
        }
        i += 1;
    }
    if crtc_cnt == 0 || conn_cnt == 0 {
        return Err(EINVAL);
    }
    if universal_planes && plane_cnt == 0 {
        return Err(EINVAL);
    }
    Ok(())
}

pub const fn validate_blob_create(
    blob_mem: u32,
    blob_flags: u32,
    size: u64,
    cmd_size: u32,
    blob_align: u64,
    has_ctx: bool,
) -> (res: Result<u64, i32>)
    ensures
        res.is_ok() ==> (
            res.unwrap() >= DRM_PAGE_SIZE
            && res.unwrap() <= MAX_BLOB_SIZE
            && (res.unwrap() % DRM_PAGE_SIZE) == 0u64
        ),
{
    if blob_mem < VIRTGPU_BLOB_MEM_GUEST || blob_mem > VIRTGPU_BLOB_MEM_HOST3D_GUEST {
        return Err(EINVAL);
    }
    let valid_flags = VIRTGPU_BLOB_FLAG_USE_MAPPABLE
        | VIRTGPU_BLOB_FLAG_USE_SHAREABLE
        | VIRTGPU_BLOB_FLAG_USE_CROSS_DEVICE;
    if (blob_flags & !valid_flags) != 0 {
        return Err(EINVAL);
    }
    if size == 0 || size > MAX_BLOB_SIZE {
        return Err(EINVAL);
    }
    if blob_mem == VIRTGPU_BLOB_MEM_GUEST && cmd_size != 0 {
        return Err(EINVAL);
    }
    if (blob_mem == VIRTGPU_BLOB_MEM_HOST3D || blob_mem == VIRTGPU_BLOB_MEM_HOST3D_GUEST) && !has_ctx {
        return Err(EINVAL);
    }
    if cmd_size > 2 * 1024 * 1024 {
        return Err(EINVAL);
    }
    let align = if blob_align >= DRM_PAGE_SIZE && (blob_align & (blob_align - 1)) == 0 {
        blob_align
    } else {
        DRM_PAGE_SIZE
    };
    if align > MAX_BLOB_SIZE {
        return Err(EINVAL);
    }
    let rem = size % align;
    let aligned = if rem == 0 {
        size
    } else {
        match size.checked_add(align - rem) {
            Some(v) => v,
            None => return Err(EINVAL),
        }
    };
    if aligned > MAX_BLOB_SIZE {
        return Err(EINVAL);
    }
    if (aligned % DRM_PAGE_SIZE) != 0 {
        return Err(EINVAL);
    }
    Ok(aligned)
}

} // verus!
