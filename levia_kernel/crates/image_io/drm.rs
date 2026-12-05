// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified DRM GEM/syncobj/property constants, format validators, and dumb-buffer geometry math.
extern crate alloc;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


pub const ETIME: i32 = 62;

pub type R = Result<i64, i32>;

#[allow(dead_code)]
pub const CONNECTOR_ID: u32 = 31;
#[allow(dead_code)]
pub const ENCODER_ID: u32 = 32;
#[allow(dead_code)]
pub const CRTC_ID: u32 = 33;
#[allow(dead_code)]
pub const PRIMARY_PLANE_ID: u32 = 34;
#[allow(dead_code)]
pub const CURSOR_PLANE_ID: u32 = 35;

pub const DRM_MODE_OBJECT_CRTC: u32 = 0xcccccccc;
pub const DRM_MODE_OBJECT_CONNECTOR: u32 = 0xc0c0c0c0;
#[allow(dead_code)]
pub const DRM_MODE_OBJECT_ENCODER: u32 = 0xe0e0e0e0;
pub const DRM_MODE_OBJECT_FB: u32 = 0xfbfbfbfb;
pub const DRM_MODE_OBJECT_PLANE: u32 = 0xeeeeeeee;
#[allow(dead_code)]
pub const DRM_MODE_OBJECT_ANY: u32 = 0;

// DRM fourcc format codes (LE ASCII: XR24, AR24, XB24, AB24, BX24, BA24)
pub const DRM_FORMAT_XRGB8888: u32 = 0x3432_5258;
pub const DRM_FORMAT_ARGB8888: u32 = 0x3432_5241;
pub const DRM_FORMAT_XBGR8888: u32 = 0x3432_4258;
pub const DRM_FORMAT_ABGR8888: u32 = 0x3432_4241;
pub const DRM_FORMAT_BGRX8888: u32 = 0x3432_5842;
pub const DRM_FORMAT_BGRA8888: u32 = 0x3432_4142;

// virtio_gpu_formats
pub const VG_FMT_BGRA: u32 = 1;
pub const VG_FMT_BGRX: u32 = 2;
pub const VG_FMT_RGBA: u32 = 67;
pub const VG_FMT_BGRX_ALT: u32 = 4; // X8R8G8B8
pub const VG_FMT_RGBX: u32 = 134;

// Properties
pub const PROP_EDID: u32 = 1;
pub const PROP_DPMS: u32 = 2;
pub const PROP_LINK_STATUS: u32 = 3;
pub const PROP_NON_DESKTOP: u32 = 4;
pub const PROP_CONN_CRTC_ID: u32 = 5;
pub const PROP_CRTC_ACTIVE: u32 = 6;
pub const PROP_CRTC_MODE_ID: u32 = 7;
pub const PROP_CRTC_OUT_FENCE_PTR: u32 = 8;
pub const PROP_PLANE_TYPE: u32 = 9;
pub const PROP_PLANE_FB_ID: u32 = 10;
pub const PROP_PLANE_IN_FENCE_FD: u32 = 11;
pub const PROP_PLANE_CRTC_ID: u32 = 12;
pub const PROP_PLANE_CRTC_X: u32 = 13;
pub const PROP_PLANE_CRTC_Y: u32 = 14;
pub const PROP_PLANE_CRTC_W: u32 = 15;
pub const PROP_PLANE_CRTC_H: u32 = 16;
pub const PROP_PLANE_SRC_X: u32 = 17;
pub const PROP_PLANE_SRC_Y: u32 = 18;
pub const PROP_PLANE_SRC_W: u32 = 19;
pub const PROP_PLANE_SRC_H: u32 = 20;
pub const PROP_PLANE_IN_FORMATS: u32 = 21;
pub const PROP_PLANE_FB_DAMAGE: u32 = 22;
pub const PROP_CURSOR_HOTSPOT_X: u32 = 23;
pub const PROP_CURSOR_HOTSPOT_Y: u32 = 24;

// Property flags
pub const P_RANGE: u32 = 1 << 1;
pub const P_IMMUTABLE: u32 = 1 << 2;
pub const P_ENUM: u32 = 1 << 3;
pub const P_BLOB: u32 = 1 << 4;
pub const P_OBJECT: u32 = 1 << 6;
pub const P_SRANGE: u32 = 2 << 6;
pub const P_ATOMIC: u32 = 0x8000_0000;

// Client capability bits
pub const CCAP_STEREO_3D: u32 = 1 << 0;
pub const CCAP_UNIVERSAL_PLANES: u32 = 1 << 1;
pub const CCAP_ATOMIC: u32 = 1 << 2;
pub const CCAP_ASPECT_RATIO: u32 = 1 << 3;
pub const CCAP_CURSOR_HOTSPOT: u32 = 1 << 4;

// Atomic flags
pub const DRM_MODE_PAGE_FLIP_EVENT: u32 = 0x01;
pub const DRM_MODE_PAGE_FLIP_ASYNC: u32 = 0x02;
pub const DRM_MODE_ATOMIC_TEST_ONLY: u32 = 0x0100;
pub const DRM_MODE_ATOMIC_NONBLOCK: u32 = 0x0200;
pub const DRM_MODE_ATOMIC_ALLOW_MODESET: u32 = 0x0400;

pub const DRM_PAGE: u64 = 4096;
pub const MAX_GEM_SIZE: u64 = 256 * 1024 * 1024;
pub const MAX_GEM_PAGES: usize = 65536;
pub const MMAP_OFF_BASE: u64 = 0x1_0000_0000;
pub const FB_ID_MIN: u32 = 1000;
pub const BLOB_ID_MIN: u32 = 200;

pub fn r32(b: &[u8], o: usize) -> (v: u32)
    requires
        o + 4usize <= b@.len(),
{
    (b[o] as u32)
        | ((b[o + 1] as u32) << 8)
        | ((b[o + 2] as u32) << 16)
        | ((b[o + 3] as u32) << 24)
}

pub fn r16(b: &[u8], o: usize) -> (v: u16)
    requires
        o + 2usize <= b@.len(),
{
    (b[o] as u16) | ((b[o + 1] as u16) << 8)
}

pub fn r64(b: &[u8], o: usize) -> (v: u64)
    requires
        o + 8usize <= b@.len(),
{
    let _len = b.len();
    (r32(b, o) as u64) | ((r32(b, o + 4) as u64) << 32)
}

pub fn w32(b: &mut [u8], o: usize, v: u32)
    requires
        o + 4usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let _len = b.len();
    proof {
        assert(
            (v & 0xffu32) <= 255u32
                && ((v >> 8u32) & 0xffu32) <= 255u32
                && ((v >> 16u32) & 0xffu32) <= 255u32
                && ((v >> 24u32) & 0xffu32) <= 255u32
        ) by (bit_vector);
    }
    b[o] = (v & 0xff) as u8;
    b[o + 1] = ((v >> 8) & 0xff) as u8;
    b[o + 2] = ((v >> 16) & 0xff) as u8;
    b[o + 3] = ((v >> 24) & 0xff) as u8;
}

pub fn w64(b: &mut [u8], o: usize, v: u64)
    requires
        o + 8usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let _len = b.len();
    proof {
        assert(
            (v & 0xffff_ffffu64) <= 0xffff_ffffu64
                && ((v >> 32u64) & 0xffff_ffffu64) <= 0xffff_ffffu64
        ) by (bit_vector);
    }
    w32(b, o, (v & 0xffff_ffffu64) as u32);
    w32(b, o + 4, ((v >> 32) & 0xffff_ffffu64) as u32);
}

pub fn fourcc_to_vg(fourcc: u32) -> (fmt: u32) {
    match fourcc {
        DRM_FORMAT_ARGB8888 => VG_FMT_BGRA,
        DRM_FORMAT_XRGB8888 => VG_FMT_BGRX,
        DRM_FORMAT_ABGR8888 => VG_FMT_RGBA,
        DRM_FORMAT_XBGR8888 => VG_FMT_RGBX,
        DRM_FORMAT_BGRA8888 | DRM_FORMAT_BGRX8888 => VG_FMT_BGRX_ALT,
        _ => VG_FMT_BGRX,
    }
}

pub fn checked_page_up(n: u64) -> (res: Option<u64>)
    ensures
        res.is_some() <==> (n as nat) + 4095nat <= (u64::MAX as nat),
        res.is_some() ==> ({
            let p = res.unwrap();
            p >= n && (p % DRM_PAGE) == 0u64 && p - n < DRM_PAGE
        }),
{
    let sum = match n.checked_add(DRM_PAGE - 1) {
        Some(s) => s,
        None => return None,
    };
    let p = sum & !(DRM_PAGE - 1);
    proof {
        assert(p >= n && (p % 4096u64) == 0u64 && p - n < 4096u64) by (bit_vector)
            requires
                (n as u128) + 4095u128 <= 0xffff_ffff_ffff_ffffu128,
                sum == (n + 4095u64) as u64,
                p == (sum & !4095u64);
    }
    Some(p)
}

pub fn next_nonzero_id(cur: u32, min_val: u32) -> (next: u32)
    requires
        1u32 <= min_val,
    ensures
        min_val <= next,
        next >= 1u32,
        (min_val <= cur && cur < u32::MAX) ==> next == cur + 1u32,
        cur >= u32::MAX ==> next == min_val,
{
    if cur < min_val || cur == u32::MAX { min_val } else { cur + 1 }
}

#[derive(Clone, Copy)]
pub struct GemMmapAlloc {
    pub next_off: u64,
}

impl GemMmapAlloc {
    pub open spec fn wf(self) -> bool {
        self.next_off >= MMAP_OFF_BASE && (self.next_off % DRM_PAGE) == 0u64
    }

    pub const fn new() -> (a: Self)
        ensures
            a.wf(),
            a.next_off == MMAP_OFF_BASE,
    {
        GemMmapAlloc { next_off: MMAP_OFF_BASE }
    }

    pub fn alloc(&mut self, raw_size: u64) -> (res: Result<(u64, u64, usize), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> ({
                let (off, sz, npages) = res.unwrap();
                (off % DRM_PAGE) == 0u64
                    && (sz % DRM_PAGE) == 0u64
                    && DRM_PAGE <= sz
                    && sz <= MAX_GEM_SIZE
                    && 1usize <= npages
                    && npages <= MAX_GEM_PAGES
                    && (npages as u64) * DRM_PAGE == sz
                    && off == old(self).next_off
                    && off + sz + DRM_PAGE == final(self).next_off
                    && off + sz < final(self).next_off
            }),
            res.is_err() ==> final(self).next_off == old(self).next_off,
    {
        let sz_in = if raw_size < DRM_PAGE { DRM_PAGE } else { raw_size };
        let aligned = match checked_page_up(sz_in) {
            Some(s) => s,
            None => return Err(ENOMEM),
        };
        if aligned > MAX_GEM_SIZE {
            return Err(ENOMEM);
        }
        let guard_span = aligned + DRM_PAGE;
        let new_next = match self.next_off.checked_add(guard_span) {
            Some(n) => n,
            None => return Err(ENOMEM),
        };
        let off = self.next_off;
        self.next_off = new_next;
        let npages = (aligned / DRM_PAGE) as usize;
        proof {
            assert((new_next % 4096u64) == 0u64) by (nonlinear_arith)
                requires
                    (off % 4096u64) == 0u64,
                    (aligned % 4096u64) == 0u64,
                    guard_span == aligned + 4096u64,
                    new_next == off + guard_span;
        }
        Ok((off, aligned, npages))
    }
}

pub proof fn lemma_mmap_alloc_disjoint(
    a0: GemMmapAlloc,
    a1: GemMmapAlloc,
    off1: u64,
    sz1: u64,
    off2: u64,
    sz2: u64,
)
    requires
        a0.wf(),
        a1.wf(),
        DRM_PAGE <= sz1 && sz1 <= MAX_GEM_SIZE,
        DRM_PAGE <= sz2 && sz2 <= MAX_GEM_SIZE,
        off1 == a0.next_off,
        off1 + sz1 + DRM_PAGE == a1.next_off,
        off2 >= a1.next_off,
    ensures
        off1 != off2,
        off1 + sz1 < off2,
{
}

pub fn validate_gem_mmap_range(
    mmap_offset: u64,
    gem_size: u64,
    frames_len: usize,
    off: u64,
    len: u64,
) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() ==> ({
            let p = res.unwrap();
            (mmap_offset % DRM_PAGE) == 0u64
                && (gem_size % DRM_PAGE) == 0u64
                && DRM_PAGE <= gem_size
                && gem_size <= MAX_GEM_SIZE
                && (frames_len as u64) * DRM_PAGE == gem_size
                && off >= mmap_offset
                && (((off - mmap_offset) as u64) % DRM_PAGE) == 0u64
                && len > 0u64
                && (off - mmap_offset) + len <= gem_size
                && p < frames_len
                && (p as u64) * DRM_PAGE == off - mmap_offset
        }),
{
    if (mmap_offset & 4095) != 0 || (gem_size & 4095) != 0 || gem_size < DRM_PAGE || gem_size > MAX_GEM_SIZE {
        return Err(EINVAL);
    }
    if frames_len > MAX_GEM_PAGES || (frames_len as u64) * DRM_PAGE != gem_size {
        return Err(EINVAL);
    }
    let rel = match off.checked_sub(mmap_offset) {
        Some(r) => r,
        None => return Err(EINVAL),
    };
    if (rel & 4095) != 0 || len == 0 {
        return Err(EINVAL);
    }
    let end = match rel.checked_add(len) {
        Some(e) => e,
        None => return Err(EINVAL),
    };
    if end > gem_size {
        return Err(EINVAL);
    }
    proof {
        assert((mmap_offset % 4096u64) == 0u64) by (bit_vector) requires (mmap_offset & 4095u64) == 0u64;
        assert((gem_size % 4096u64) == 0u64) by (bit_vector) requires (gem_size & 4095u64) == 0u64;
        assert((rel % 4096u64) == 0u64) by (bit_vector) requires (rel & 4095u64) == 0u64;
    }
    Ok((rel / DRM_PAGE) as usize)
}

pub fn dmabuf_frame_bounds(gem_size: u64, frames_len: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> (
            res.unwrap() == frames_len
            && 1usize <= frames_len
            && frames_len <= MAX_GEM_PAGES
            && (frames_len as u64) * DRM_PAGE == gem_size
        ),
{
    if frames_len == 0 || frames_len > MAX_GEM_PAGES {
        return None;
    }
    if (frames_len as u64) * DRM_PAGE != gem_size {
        return None;
    }
    Some(frames_len)
}

#[derive(Clone, Copy)]
pub struct DumbBufferSpec {
    pub width: u32,
    pub height: u32,
    #[allow(dead_code)]
    pub bpp: u32,
    pub pitch: u32,
    pub size: u64,
}

pub fn compute_dumb_buffer(w: u32, h: u32, bpp: u32) -> (res: Result<DumbBufferSpec, i32>)
    ensures
        res.is_ok() ==> ({
            let d = res.unwrap();
            d.width == w
                && d.height == h
                && d.bpp == bpp
                && w > 0u32
                && h > 0u32
                && 1u32 <= bpp && bpp <= 64u32
                && (d.pitch % 64u32) == 0u32
                && (d.pitch as u64) >= (w as u64) * ((((bpp + 7u32) as u32) / 8u32) as u64)
                && d.size >= (d.pitch as u64) * (h as u64)
                && (d.size % DRM_PAGE) == 0u64
                && DRM_PAGE <= d.size
                && d.size <= MAX_GEM_SIZE
        }),
{
    if w == 0 || h == 0 || bpp == 0 || bpp > 64 {
        return Err(EINVAL);
    }
    let bytes_per_px = (bpp + 7) / 8;
    let raw_pitch = match w.checked_mul(bytes_per_px) {
        Some(p) => p,
        None => return Err(EINVAL),
    };
    let pitch_sum = match raw_pitch.checked_add(63) {
        Some(s) => s,
        None => return Err(EINVAL),
    };
    let pitch = pitch_sum & !63u32;
    let raw_size = match (pitch as u64).checked_mul(h as u64) {
        Some(s) => s,
        None => return Err(EINVAL),
    };
    let size = match checked_page_up(raw_size) {
        Some(s) => s,
        None => return Err(ENOMEM),
    };
    if size < DRM_PAGE || size > MAX_GEM_SIZE {
        return Err(ENOMEM);
    }
    proof {
        assert(pitch >= raw_pitch && (pitch % 64u32) == 0u32) by (bit_vector)
            requires
                (raw_pitch as u64) + 63u64 <= 0xffff_ffffu64,
                pitch_sum == (raw_pitch + 63u32) as u32,
                pitch == (pitch_sum & !63u32);
    }
    Ok(DumbBufferSpec { width: w, height: h, bpp, pitch, size })
}

pub fn validate_addfb_bounds(w: u32, h: u32, pitch: u32, offset: u32, gem_size: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            w > 0u32
            && h > 0u32
            && pitch > 0u32
            && (offset as nat) + (pitch as nat) * (h as nat) <= (gem_size as nat)
        ),
{
    if w == 0 || h == 0 || pitch == 0 {
        return Err(EINVAL);
    }
    let span = match (pitch as u64).checked_mul(h as u64) {
        Some(s) => s,
        None => return Err(EINVAL),
    };
    let end = match (offset as u64).checked_add(span) {
        Some(e) => e,
        None => return Err(EINVAL),
    };
    if end > gem_size {
        return Err(EINVAL);
    }
    Ok(())
}

#[allow(dead_code)]
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KmsObjKind {
    Connector,
    Encoder,
    Crtc,
    PrimaryPlane,
    CursorPlane,
}

pub proof fn lemma_kms_ids_distinct()
    ensures
        CONNECTOR_ID != 0u32 && ENCODER_ID != 0u32 && CRTC_ID != 0u32
            && PRIMARY_PLANE_ID != 0u32 && CURSOR_PLANE_ID != 0u32,
        CONNECTOR_ID < BLOB_ID_MIN && ENCODER_ID < BLOB_ID_MIN && CRTC_ID < BLOB_ID_MIN
            && PRIMARY_PLANE_ID < BLOB_ID_MIN && CURSOR_PLANE_ID < BLOB_ID_MIN,
        BLOB_ID_MIN < FB_ID_MIN,
        CONNECTOR_ID != ENCODER_ID && CONNECTOR_ID != CRTC_ID
            && CONNECTOR_ID != PRIMARY_PLANE_ID && CONNECTOR_ID != CURSOR_PLANE_ID
            && ENCODER_ID != CRTC_ID && ENCODER_ID != PRIMARY_PLANE_ID
            && ENCODER_ID != CURSOR_PLANE_ID && CRTC_ID != PRIMARY_PLANE_ID
            && CRTC_ID != CURSOR_PLANE_ID && PRIMARY_PLANE_ID != CURSOR_PLANE_ID,
{
}

pub fn validate_atomic_limits(flags: u32, count_objs: usize) -> (res: Result<bool, i32>)
    ensures
        res.is_ok() ==> count_objs <= 64usize,
{
    let allowed = DRM_MODE_PAGE_FLIP_EVENT | DRM_MODE_PAGE_FLIP_ASYNC | DRM_MODE_ATOMIC_TEST_ONLY
        | DRM_MODE_ATOMIC_NONBLOCK | DRM_MODE_ATOMIC_ALLOW_MODESET;
    if (flags & !allowed) != 0 || count_objs > 64 {
        return Err(EINVAL);
    }
    Ok((flags & DRM_MODE_ATOMIC_TEST_ONLY) != 0)
}

pub fn validate_rect_in_bounds(
    x: u32,
    y: u32,
    w: u32,
    h: u32,
    width: u32,
    height: u32,
) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            (x as u64) + (w as u64) <= (width as u64)
            && (y as u64) + (h as u64) <= (height as u64)
        ),
{
    let x_end = match x.checked_add(w) {
        Some(xe) => xe,
        None => return Err(EINVAL),
    };
    let y_end = match y.checked_add(h) {
        Some(ye) => ye,
        None => return Err(EINVAL),
    };
    if x_end > width || y_end > height {
        return Err(EINVAL);
    }
    Ok(())
}

pub fn validate_span_in_obj(off: u64, size: u64, obj_size: u64) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> ((off as nat) + (size as nat) <= (obj_size as nat)),
{
    let end = match off.checked_add(size) {
        Some(e) => e,
        None => return Err(EINVAL),
    };
    if end > obj_size {
        return Err(EINVAL);
    }
    Ok(())
}

} // verus!
