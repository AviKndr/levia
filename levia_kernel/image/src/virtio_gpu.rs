// SPDX-License-Identifier: Apache-2.0
//! Virtio GPU device (`0x1af4:0x1050`): 2D scanout + virgl 3D command transport.
//! Compare drivers/gpu/drm/virtio/virtgpu_vq.c and virtgpu_kms.c.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::sched::WaitQueue;
use crate::sysreg::mmio_read8;
use crate::usermm::Frame;
use crate::virtio::{Queue, Transport};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::shared::Shared;
use sync::spin::{LockInv, SpinLock};
use vfs::errno::*;

verus! {

// Virtio-GPU feature bits
const F_VIRGL: u64 = 1 << 0;
const F_EDID: u64 = 1 << 1;
const F_RESOURCE_UUID: u64 = 1 << 2;
const F_RESOURCE_BLOB: u64 = 1 << 3;
const F_CONTEXT_INIT: u64 = 1 << 4;
const F_BLOB_ALIGNMENT: u64 = 1 << 5;

// Virtio-GPU control command types
const CMD_GET_DISPLAY_INFO: u32 = 0x0100;
const CMD_RESOURCE_CREATE_2D: u32 = 0x0101;
const CMD_RESOURCE_UNREF: u32 = 0x0102;
const CMD_SET_SCANOUT: u32 = 0x0103;
const CMD_RESOURCE_FLUSH: u32 = 0x0104;
const CMD_TRANSFER_TO_HOST_2D: u32 = 0x0105;
const CMD_RESOURCE_ATTACH_BACKING: u32 = 0x0106;
const CMD_RESOURCE_DETACH_BACKING: u32 = 0x0107;
const CMD_GET_CAPSET_INFO: u32 = 0x0108;
const CMD_GET_CAPSET: u32 = 0x0109;
const CMD_GET_EDID: u32 = 0x010a;
const CMD_RESOURCE_ASSIGN_UUID: u32 = 0x010b;
const CMD_RESOURCE_CREATE_BLOB: u32 = 0x010c;
pub const CMD_SET_SCANOUT_BLOB: u32 = 0x010d;

#[allow(dead_code)]
pub const CAPSET_VIRGL: u32 = 1;
#[allow(dead_code)]
pub const CAPSET_VIRGL2: u32 = 2;
#[allow(dead_code)]
pub const CAPSET_GFXSTREAM: u32 = 3;
#[allow(dead_code)]
pub const CAPSET_VENUS: u32 = 4;
#[allow(dead_code)]
pub const CAPSET_CROSS_DOMAIN: u32 = 5;

const CMD_CTX_CREATE: u32 = 0x0200;
const CMD_CTX_DESTROY: u32 = 0x0201;
const CMD_CTX_ATTACH_RESOURCE: u32 = 0x0202;
const CMD_CTX_DETACH_RESOURCE: u32 = 0x0203;
const CMD_RESOURCE_CREATE_3D: u32 = 0x0204;
const CMD_TRANSFER_TO_HOST_3D: u32 = 0x0205;
const CMD_TRANSFER_FROM_HOST_3D: u32 = 0x0206;
const CMD_SUBMIT_3D: u32 = 0x0207;
const CMD_RESOURCE_MAP_BLOB: u32 = 0x0208;
const CMD_RESOURCE_UNMAP_BLOB: u32 = 0x0209;

const CMD_UPDATE_CURSOR: u32 = 0x0300;
const CMD_MOVE_CURSOR: u32 = 0x0301;

pub const RESP_OK_NODATA: u32 = 0x1100;
const RESP_OK_DISPLAY_INFO: u32 = 0x1101;
const RESP_OK_CAPSET_INFO: u32 = 0x1102;
const RESP_OK_CAPSET: u32 = 0x1103;
const RESP_OK_EDID: u32 = 0x1104;
const RESP_OK_RESOURCE_UUID: u32 = 0x1105;
const RESP_OK_MAP_INFO: u32 = 0x1106;
pub const RESP_ERR_UNSPEC: u32 = 0x1200;
pub const RESP_ERR_OUT_OF_MEMORY: u32 = 0x1201;

const FLAG_FENCE: u32 = 1 << 0;
const FLAG_INFO_RING_IDX: u32 = 1 << 1;

pub const CTRL_HDR_SIZE: usize = 24;
pub const MAX_CTRL_DMA: usize = 2 * 1024 * 1024;
pub const MAX_BACKING_PAGES: usize = MAX_CTRL_DMA / 16;
pub const MAX_EDID_SIZE: usize = 1024;
pub const MAX_CAPSET_SIZE: usize = 65536;

#[derive(Clone, Copy, Default)]
pub struct Box3d {
    pub x: u32,
    pub y: u32,
    pub z: u32,
    pub w: u32,
    pub h: u32,
    pub d: u32,
}

#[derive(Clone, Copy, Default)]
pub struct Create3dParams {
    pub target: u32,
    pub format: u32,
    pub bind: u32,
    pub width: u32,
    pub height: u32,
    pub depth: u32,
    pub array_size: u32,
    pub last_level: u32,
    pub nr_samples: u32,
    pub flags: u32,
}

#[derive(Clone, Copy, Default)]
pub struct CapsetInfo {
    pub id: u32,
    pub max_version: u32,
    pub max_size: u32,
}

pub fn put32(b: &mut [u8], off: usize, v: u32)
    requires
        off + 4usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
        final(b)@[off as int] == (v & 0xffu32) as u8,
        final(b)@[off as int + 1] == ((v >> 8u32) & 0xffu32) as u8,
        final(b)@[off as int + 2] == ((v >> 16u32) & 0xffu32) as u8,
        final(b)@[off as int + 3] == ((v >> 24u32) & 0xffu32) as u8,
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
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
}

pub fn put64(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8usize <= old(b)@.len(),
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
    put32(b, off, (v & 0xffff_ffffu64) as u32);
    put32(b, off + 4, ((v >> 32) & 0xffff_ffffu64) as u32);
}

pub fn get32(b: &[u8], off: usize) -> (v: u32)
    requires
        off + 4usize <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub fn write_hdr(b: &mut [u8], ty: u32, flags: u32, fence_id: u64, ctx_id: u32)
    requires
        CTRL_HDR_SIZE <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    put32(b, 0, ty);
    put32(b, 4, flags);
    put64(b, 8, fence_id);
    put32(b, 16, ctx_id);
    put32(b, 20, 0);
}

pub fn write_hdr_ring(b: &mut [u8], ty: u32, flags: u32, fence_id: u64, ctx_id: u32, ring_idx: u8)
    requires
        old(b)@.len() >= CTRL_HDR_SIZE,
    ensures
        final(b)@.len() == old(b)@.len(),
{
    put32(b, 0, ty);
    put32(b, 4, flags);
    put64(b, 8, fence_id);
    put32(b, 16, ctx_id);
    put32(b, 20, ring_idx as u32);
}

pub fn encode_set_scanout_blob(
    scanout_id: u32,
    res_id: u32,
    w: u32,
    h: u32,
    fmt: u32,
    stride: u32,
    offset: u32,
) -> (res: Result<[u8; 96], i32>)
    ensures
        res.is_ok() ==> res.unwrap()@.len() == 96,
{
    if res_id == 0 || !validate_rect_bounds(0, 0, w, h) {
        return Err(EINVAL);
    }
    let mut req = [0u8; 96];
    write_hdr(&mut req, CMD_SET_SCANOUT_BLOB, 0, 0, 0);
    put32(&mut req, 24, 0);
    put32(&mut req, 28, 0);
    put32(&mut req, 32, w);
    put32(&mut req, 36, h);
    put32(&mut req, 40, scanout_id);
    put32(&mut req, 44, res_id);
    put32(&mut req, 48, w);
    put32(&mut req, 52, h);
    put32(&mut req, 56, fmt);
    put32(&mut req, 60, 0);
    put32(&mut req, 64, stride);
    put32(&mut req, 80, offset);
    Ok(req)
}

pub fn ctrl_hdr(ty: u32, flags: u32, fence_id: u64, ctx_id: u32) -> (b: [u8; 24])
    ensures
        b@.len() == CTRL_HDR_SIZE,
{
    let mut b = [0u8; 24];
    put32(&mut b, 0, ty);
    put32(&mut b, 4, flags);
    put64(&mut b, 8, fence_id);
    put32(&mut b, 16, ctx_id);
    b
}

pub fn resp_err(ty: u32) -> (res: Result<u32, i32>)
    ensures
        res.is_ok() <==> (RESP_OK_NODATA <= ty && ty < RESP_ERR_UNSPEC),
        ty == RESP_ERR_OUT_OF_MEMORY ==> res == Err::<u32, i32>(ENOMEM),
{
    if ty >= RESP_OK_NODATA && ty < RESP_ERR_UNSPEC {
        Ok(ty)
    } else if ty == RESP_ERR_OUT_OF_MEMORY {
        Err(ENOMEM)
    } else {
        Err(EINVAL)
    }
}

pub fn validate_ctrl_dma_lens(req_len: usize, extra_len: usize, resp_len: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() ==> (
            req_len >= CTRL_HDR_SIZE
            && req_len <= MAX_CTRL_DMA
            && extra_len <= MAX_CTRL_DMA
            && resp_len <= MAX_CTRL_DMA
            && CTRL_HDR_SIZE <= res.unwrap()
            && res.unwrap() >= resp_len
            && res.unwrap() <= MAX_CTRL_DMA
        ),
{
    if req_len < CTRL_HDR_SIZE || req_len > MAX_CTRL_DMA || extra_len > MAX_CTRL_DMA || resp_len > MAX_CTRL_DMA {
        return Err(EINVAL);
    }
    Ok(if resp_len < CTRL_HDR_SIZE { CTRL_HDR_SIZE } else { resp_len })
}

pub fn validate_rect_bounds(x: u32, y: u32, w: u32, h: u32) -> (ok: bool)
    ensures
        ok <==> ((x as u64) + (w as u64) <= (u32::MAX as u64) && (y as u64) + (h as u64) <= (u32::MAX as u64)),
{
    x.checked_add(w).is_some() && y.checked_add(h).is_some()
}

pub fn validate_box3d_bounds(b: Box3d) -> (ok: bool)
    ensures
        ok <==> (
            (b.x as u64) + (b.w as u64) <= (u32::MAX as u64)
            && (b.y as u64) + (b.h as u64) <= (u32::MAX as u64)
            && (b.z as u64) + (b.d as u64) <= (u32::MAX as u64)
        ),
{
    b.x.checked_add(b.w).is_some() && b.y.checked_add(b.h).is_some() && b.z.checked_add(b.d).is_some()
}

pub fn encode_get_edid(scanout: u32) -> (req: [u8; 32])
    ensures
        req@.len() == 32,
{
    let mut req = [0u8; 32];
    write_hdr(&mut req, CMD_GET_EDID, 0, 0, 0);
    put32(&mut req, 24, scanout);
    req
}

pub fn encode_get_capset_info(index: u32) -> (req: [u8; 32])
    ensures
        req@.len() == 32,
{
    let mut req = [0u8; 32];
    write_hdr(&mut req, CMD_GET_CAPSET_INFO, 0, 0, 0);
    put32(&mut req, 24, index);
    req
}

pub fn encode_get_capset(id: u32, ver: u32) -> (req: [u8; 32])
    ensures
        req@.len() == 32,
{
    let mut req = [0u8; 32];
    write_hdr(&mut req, CMD_GET_CAPSET, 0, 0, 0);
    put32(&mut req, 24, id);
    put32(&mut req, 28, ver);
    req
}

pub fn encode_resource_create_2d(res_id: u32, format: u32, width: u32, height: u32) -> (res: Result<[u8; 40], i32>)
    ensures
        res.is_ok() ==> (res_id != 0u32 && width > 0u32 && height > 0u32 && (width as u64) * (height as u64) * 4u64 <= u64::MAX as u64),
{
    if res_id == 0 || width == 0 || height == 0 {
        return Err(EINVAL);
    }
    let px = (width as u64).checked_mul(height as u64).ok_or(EINVAL)?;
    if px.checked_mul(4).is_none() {
        return Err(EINVAL);
    }
    let mut req = [0u8; 40];
    write_hdr(&mut req, CMD_RESOURCE_CREATE_2D, 0, 0, 0);
    put32(&mut req, 24, res_id);
    put32(&mut req, 28, format);
    put32(&mut req, 32, width);
    put32(&mut req, 36, height);
    Ok(req)
}

pub fn encode_resource_create_3d(res_id: u32, fence_id: u64, p: &Create3dParams) -> (res: Result<[u8; 72], i32>)
    ensures
        res.is_ok() <==> res_id != 0u32,
{
    if res_id == 0 {
        return Err(EINVAL);
    }
    let mut req = [0u8; 72];
    write_hdr(&mut req, CMD_RESOURCE_CREATE_3D, FLAG_FENCE, fence_id, 0);
    put32(&mut req, 24, res_id);
    put32(&mut req, 28, p.target);
    put32(&mut req, 32, p.format);
    put32(&mut req, 36, p.bind);
    put32(&mut req, 40, p.width);
    put32(&mut req, 44, p.height);
    put32(&mut req, 48, p.depth);
    put32(&mut req, 52, p.array_size);
    put32(&mut req, 56, p.last_level);
    put32(&mut req, 60, p.nr_samples);
    put32(&mut req, 64, p.flags);
    Ok(req)
}

pub fn encode_attach_backing_hdr(res_id: u32, npages: usize) -> (res: Result<([u8; 32], usize), i32>)
    ensures
        res.is_ok() <==> (res_id != 0u32 && 1usize <= npages && npages <= MAX_BACKING_PAGES),
        res.is_ok() ==> (res.unwrap().1 == npages * 16usize && res.unwrap().1 <= MAX_CTRL_DMA),
{
    if res_id == 0 || npages == 0 || npages > MAX_BACKING_PAGES {
        return Err(EINVAL);
    }
    let mut req = [0u8; 32];
    write_hdr(&mut req, CMD_RESOURCE_ATTACH_BACKING, 0, 0, 0);
    put32(&mut req, 24, res_id);
    put32(&mut req, 28, npages as u32);
    Ok((req, npages * 16))
}

pub fn write_backing_entry(entries: &mut [u8], idx: usize, pa: u64)
    requires
        idx < MAX_BACKING_PAGES,
        (idx + 1usize) * 16usize <= old(entries)@.len(),
    ensures
        final(entries)@.len() == old(entries)@.len(),
{
    let off = idx * 16;
    put64(entries, off, pa);
    put32(entries, off + 8, 4096);
    put32(entries, off + 12, 0);
}

pub fn encode_resource_simple(ty: u32, ctx_id: u32, res_id: u32) -> (req: [u8; 32])
    ensures
        req@.len() == 32,
{
    let mut req = [0u8; 32];
    write_hdr(&mut req, ty, 0, 0, ctx_id);
    put32(&mut req, 24, res_id);
    req
}

pub fn encode_set_scanout(scanout_id: u32, res_id: u32, x: u32, y: u32, w: u32, h: u32) -> (res: Result<[u8; 48], i32>)
    ensures
        res.is_ok() <==> ((x as u64) + (w as u64) <= (u32::MAX as u64) && (y as u64) + (h as u64) <= (u32::MAX as u64)),
{
    if !validate_rect_bounds(x, y, w, h) {
        return Err(EINVAL);
    }
    let mut req = [0u8; 48];
    write_hdr(&mut req, CMD_SET_SCANOUT, 0, 0, 0);
    put32(&mut req, 24, x);
    put32(&mut req, 28, y);
    put32(&mut req, 32, w);
    put32(&mut req, 36, h);
    put32(&mut req, 40, scanout_id);
    put32(&mut req, 44, res_id);
    Ok(req)
}

pub fn encode_transfer_to_host_2d(res_id: u32, x: u32, y: u32, w: u32, h: u32, offset: u64) -> (res: Result<[u8; 56], i32>)
    ensures
        res.is_ok() <==> (res_id != 0u32 && (x as u64) + (w as u64) <= (u32::MAX as u64) && (y as u64) + (h as u64) <= (u32::MAX as u64)),
{
    if res_id == 0 || !validate_rect_bounds(x, y, w, h) {
        return Err(EINVAL);
    }
    let mut req = [0u8; 56];
    write_hdr(&mut req, CMD_TRANSFER_TO_HOST_2D, 0, 0, 0);
    put32(&mut req, 24, x);
    put32(&mut req, 28, y);
    put32(&mut req, 32, w);
    put32(&mut req, 36, h);
    put64(&mut req, 40, offset);
    put32(&mut req, 48, res_id);
    Ok(req)
}

pub fn encode_resource_flush(res_id: u32, x: u32, y: u32, w: u32, h: u32) -> (res: Result<[u8; 48], i32>)
    ensures
        res.is_ok() <==> (res_id != 0u32 && (x as u64) + (w as u64) <= (u32::MAX as u64) && (y as u64) + (h as u64) <= (u32::MAX as u64)),
{
    if res_id == 0 || !validate_rect_bounds(x, y, w, h) {
        return Err(EINVAL);
    }
    let mut req = [0u8; 48];
    write_hdr(&mut req, CMD_RESOURCE_FLUSH, 0, 0, 0);
    put32(&mut req, 24, x);
    put32(&mut req, 28, y);
    put32(&mut req, 32, w);
    put32(&mut req, 36, h);
    put32(&mut req, 40, res_id);
    Ok(req)
}

pub fn encode_ctx_create(ctx_id: u32, context_init: u32, bytes: &[u8]) -> (req: [u8; 96])
    ensures
        req@.len() == 96,
{
    let mut req = [0u8; 96];
    write_hdr(&mut req, CMD_CTX_CREATE, 0, 0, ctx_id);
    let nlen = if bytes.len() < 63 { bytes.len() } else { 63usize };
    put32(&mut req, 24, nlen as u32);
    put32(&mut req, 28, context_init);
    let mut i: usize = 0;
    while i < nlen
        invariant
            0usize <= i <= nlen <= 63usize,
            nlen <= bytes@.len(),
            req@.len() == 96,
        decreases nlen - i,
    {
        req[32 + i] = bytes[i];
        i += 1;
    }
    req
}

pub fn encode_transfer_3d(
    to_host: bool,
    fence_id: u64,
    ctx_id: u32,
    res_id: u32,
    b: Box3d,
    offset: u64,
    level: u32,
    stride: u32,
    layer_stride: u32,
) -> (res: Result<[u8; 72], i32>)
    ensures
        res.is_ok() <==> (
            res_id != 0u32
            && (b.x as u64) + (b.w as u64) <= (u32::MAX as u64)
            && (b.y as u64) + (b.h as u64) <= (u32::MAX as u64)
            && (b.z as u64) + (b.d as u64) <= (u32::MAX as u64)
        ),
{
    if res_id == 0 || !validate_box3d_bounds(b) {
        return Err(EINVAL);
    }
    let ty = if to_host { CMD_TRANSFER_TO_HOST_3D } else { CMD_TRANSFER_FROM_HOST_3D };
    let mut req = [0u8; 72];
    write_hdr(&mut req, ty, FLAG_FENCE, fence_id, ctx_id);
    put32(&mut req, 24, b.x);
    put32(&mut req, 28, b.y);
    put32(&mut req, 32, b.z);
    put32(&mut req, 36, b.w);
    put32(&mut req, 40, b.h);
    put32(&mut req, 44, b.d);
    put64(&mut req, 48, offset);
    put32(&mut req, 56, res_id);
    put32(&mut req, 60, level);
    put32(&mut req, 64, stride);
    put32(&mut req, 68, layer_stride);
    Ok(req)
}

pub fn encode_submit_3d_hdr(fence_id: u64, ctx_id: u32, ring_idx: u8, use_ring_idx: bool, cmd_len: usize) -> (res: Result<[u8; 32], i32>)
    ensures
        res.is_ok() <==> cmd_len <= MAX_CTRL_DMA,
{
    if cmd_len > MAX_CTRL_DMA {
        return Err(EINVAL);
    }
    let mut req = [0u8; 32];
    let fl = FLAG_FENCE | if use_ring_idx { FLAG_INFO_RING_IDX } else { 0 };
    write_hdr_ring(&mut req, CMD_SUBMIT_3D, fl, fence_id, ctx_id, if use_ring_idx { ring_idx } else { 0 });
    put32(&mut req, 24, cmd_len as u32);
    Ok(req)
}

pub fn encode_cursor_cmd(
    move_only: bool,
    scanout_id: u32,
    res_id: u32,
    x: u32,
    y: u32,
    hot_x: u32,
    hot_y: u32,
) -> (req: [u8; 56])
    ensures
        req@.len() == 56,
{
    let req_ty = if move_only { CMD_MOVE_CURSOR } else { CMD_UPDATE_CURSOR };
    let mut req = [0u8; 56];
    write_hdr(&mut req, req_ty, 0, 0, 0);
    put32(&mut req, 24, scanout_id);
    put32(&mut req, 28, x);
    put32(&mut req, 32, y);
    put32(&mut req, 40, res_id);
    put32(&mut req, 44, hot_x);
    put32(&mut req, 48, hot_y);
    req
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ScanoutInfo {
    pub x: u32,
    pub y: u32,
    pub width: u32,
    pub height: u32,
    pub enabled: bool,
    pub flags: u32,
}

pub fn parse_display_info_all(resp: &[u8], count: u32) -> (res: Result<Vec<ScanoutInfo>, i32>)
    requires
        resp@.len() >= 24 + 16 * 24,
        1 <= count && count <= 16u32,
    ensures
        res.is_ok() ==> res.unwrap()@.len() == count as int,
{
    if get32(resp, 0) != RESP_OK_DISPLAY_INFO {
        return Err(EIO);
    }
    let n = count as usize;
    let mut out: Vec<ScanoutInfo> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n <= 16usize,
            resp@.len() >= 24 + 16 * 24,
            out@.len() == i as int,
        decreases n - i,
    {
        let off = 24 + i * 24;
        let x = get32(resp, off);
        let y = get32(resp, off + 4);
        let w = get32(resp, off + 8);
        let h = get32(resp, off + 12);
        let en = get32(resp, off + 16) != 0 && w > 0 && h > 0;
        let flags = get32(resp, off + 20);
        out.push(ScanoutInfo {
            x,
            y,
            width: if i == 0 && w == 0 { 1280 } else { w },
            height: if i == 0 && h == 0 { 800 } else { h },
            enabled: if i == 0 { true } else { en },
            flags,
        });
        i += 1;
    }
    Ok(out)
}

pub fn encode_resource_create_blob(
    res_id: u32,
    ctx_id: u32,
    blob_mem: u32,
    blob_flags: u32,
    nr_entries: u32,
    blob_id: u64,
    size: u64,
) -> (req: [u8; 56])
    ensures
        req@.len() == 56,
{
    let mut req = [0u8; 56];
    write_hdr(&mut req, CMD_RESOURCE_CREATE_BLOB, 0, 0, ctx_id);
    put32(&mut req, 24, res_id);
    put32(&mut req, 28, blob_mem);
    put32(&mut req, 32, blob_flags);
    put32(&mut req, 36, nr_entries);
    put64(&mut req, 40, blob_id);
    put64(&mut req, 48, size);
    req
}

pub fn encode_resource_map_blob(res_id: u32, offset: u64) -> (req: [u8; 40])
    ensures
        req@.len() == 40,
{
    let mut req = [0u8; 40];
    write_hdr(&mut req, CMD_RESOURCE_MAP_BLOB, 0, 0, 0);
    put32(&mut req, 24, res_id);
    put64(&mut req, 32, offset);
    req
}

pub fn encode_resource_unmap_blob(res_id: u32) -> (req: [u8; 32])
    ensures
        req@.len() == 32,
{
    encode_resource_simple(CMD_RESOURCE_UNMAP_BLOB, 0, res_id)
}

pub fn encode_resource_assign_uuid(res_id: u32) -> (req: [u8; 32])
    ensures
        req@.len() == 32,
{
    encode_resource_simple(CMD_RESOURCE_ASSIGN_UUID, 0, res_id)
}

pub fn parse_map_info_resp(resp: &[u8]) -> (res: Result<u32, i32>)
    requires
        resp@.len() >= 32,
{
    if get32(resp, 0) != RESP_OK_MAP_INFO {
        return Err(EIO);
    }
    Ok(get32(resp, 24))
}

pub fn parse_uuid_resp(resp: &[u8]) -> (res: Result<[u8; 16], i32>)
    requires
        resp@.len() >= 40,
{
    if get32(resp, 0) != RESP_OK_RESOURCE_UUID {
        return Err(EIO);
    }
    Ok([
        resp[24], resp[25], resp[26], resp[27],
        resp[28], resp[29], resp[30], resp[31],
        resp[32], resp[33], resp[34], resp[35],
        resp[36], resp[37], resp[38], resp[39],
    ])
}

pub fn parse_edid_resp(resp: &[u8]) -> (res: Result<Vec<u8>, i32>)
    requires
        resp@.len() >= 32 + MAX_EDID_SIZE,
    ensures
        res.is_ok() ==> res.unwrap()@.len() <= MAX_EDID_SIZE,
{
    if get32(resp, 0) != RESP_OK_EDID {
        return Err(EIO);
    }
    let raw_sz = get32(resp, 24) as usize;
    let size = if raw_sz < MAX_EDID_SIZE { raw_sz } else { MAX_EDID_SIZE };
    let mut out: Vec<u8> = Vec::with_capacity(size);
    let mut i: usize = 0;
    while i < size
        invariant
            0usize <= i <= size <= MAX_EDID_SIZE,
            resp@.len() >= 32 + MAX_EDID_SIZE,
            out@.len() == i as int,
        decreases size - i,
    {
        out.push(resp[32 + i]);
        i += 1;
    }
    Ok(out)
}

pub fn parse_capset_info_resp(resp: &[u8]) -> (res: Result<CapsetInfo, i32>)
    requires
        resp@.len() >= 40,
{
    if get32(resp, 0) != RESP_OK_CAPSET_INFO {
        return Err(EIO);
    }
    Ok(CapsetInfo {
        id: get32(resp, 24),
        max_version: get32(resp, 28),
        max_size: get32(resp, 32),
    })
}

pub fn parse_capset_resp(resp: &[u8], max_sz: usize) -> (res: Result<Vec<u8>, i32>)
    requires
        max_sz <= MAX_CAPSET_SIZE,
        resp@.len() >= 24 + max_sz,
    ensures
        res.is_ok() ==> res.unwrap()@.len() == max_sz,
{
    if get32(resp, 0) != RESP_OK_CAPSET {
        return Err(EIO);
    }
    let mut out: Vec<u8> = Vec::with_capacity(max_sz);
    let mut i: usize = 0;
    while i < max_sz
        invariant
            0usize <= i <= max_sz,
            resp@.len() >= 24 + max_sz,
            out@.len() == i as int,
        decreases max_sz - i,
    {
        out.push(resp[24 + i]);
        i += 1;
    }
    Ok(out)
}

exec static GPU_DEV_CLASS: LockClass = LockClass::new("virtio_gpu_dev");
exec static GPU_CMD_CLASS: LockClass = LockClass::new("virtio_gpu_cmd");
exec static GPU_VQ_CLASS: LockClass = LockClass::new("virtio_gpu_vq");
exec static GPU_CURSOR_CLASS: LockClass = LockClass::new("virtio_gpu_cursor");
exec static GPU_WQ_CLASS: LockClass = LockClass::new("virtio_gpu_wq");
exec static GPU_CAP_CLASS: LockClass = LockClass::new("virtio_gpu_caps");
exec static GPU_META_CLASS: LockClass = LockClass::new("virtio_gpu_meta");

pub struct CtrlInflight {
    req_va: u64,
    req_ord: usize,
    ex_va: u64,
    ex_ord: usize,
    has_ex: bool,
    resp_va: u64,
    resp_ord: usize,
    resp_len: usize,
}

pub struct CtrlQueue {
    pub vq: Queue,
    pub inflight: BTreeMap<u16, CtrlInflight>,
    pub completed: BTreeMap<u16, Vec<u8>>,
    pub abandoned: BTreeMap<u16, bool>,
}

pub struct CursorQueue {
    pub vq: Queue,
    pub inflight: BTreeMap<u16, u64>,
}

pub(crate) struct GpuCtrlInv;
impl LockInv<CtrlQueue> for GpuCtrlInv {
    open spec fn inv(c: &CtrlQueue) -> bool {
        c.vq.spec_wf()
    }
}

pub(crate) struct GpuCursorInv;
impl LockInv<CursorQueue> for GpuCursorInv {
    open spec fn inv(c: &CursorQueue) -> bool {
        c.vq.spec_wf()
    }
}

pub struct VirtioGpu {
    pub bdf: String,
    pub has_virgl: bool,
    pub has_edid: bool,
    pub has_blob: bool,
    pub has_uuid: bool,
    pub has_context_init: bool,
    pub num_scanouts: u32,
    pub blob_alignment: u64,
    pub(crate) capsets: SpinLock<Vec<CapsetInfo>>,
    pub(crate) capset_mask: AtomicU64Cell,
    pub(crate) scanouts: SpinLock<Vec<ScanoutInfo>>,
    pub(crate) edids: SpinLock<Vec<Vec<u8>>>,
    pub(crate) t: Transport,
    pub(crate) using_msix: AtomicBoolCell,
    pub(crate) cmd_lock: Mutex<()>,
    pub(crate) ctrl: SpinLock<CtrlQueue, GpuCtrlInv>,
    pub(crate) cursor: SpinLock<CursorQueue, GpuCursorInv>,
    pub(crate) wq: WaitQueue,
    pub(crate) cap_cache: Mutex<BTreeMap<(u32, u32), Vec<u8>>>,
    pub(crate) fence_seq: AtomicU64Cell,
    pub(crate) display_w: AtomicU32Cell,
    pub(crate) display_h: AtomicU32Cell,
}

pub trait HotplugHook: Send + Sync {
    fn on_hotplug(&self);
}

exec static GPU: SpinLock<Option<Arc<VirtioGpu>>> = SpinLock::new(&GPU_DEV_CLASS, None);
exec static HOTPLUG_HOOK: SpinLock<Option<&'static dyn HotplugHook>> = SpinLock::new(&GPU_META_CLASS, None);

pub fn get() -> Option<Arc<VirtioGpu>> {
    GPU.lock_irqsave().clone()
}

pub fn set_hotplug_hook(cb: &'static dyn HotplugHook) {
    *HOTPLUG_HOOK.lock_irqsave() = Some(cb);
}

fn gpu_dma_order(n: usize) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() <= 11usize,
{
    let mut ord: usize = 0;
    let mut cap: usize = 4096;
    proof {
        assert((4096usize << 0usize) == 4096usize) by (bit_vector);
    }
    while ord <= 11
        invariant
            0 <= ord <= 11,
            cap == (4096usize << ord),
        decreases 12 - ord,
    {
        if n <= cap {
            return Some(ord);
        }
        if ord == 11 {
            return None;
        }
        proof {
            assert((4096usize << ord) <= 4_194_304usize && (4096usize << ord) * 2usize == (4096usize << add(ord, 1usize))) by (bit_vector)
                requires 0 <= ord < 11usize;
        }
        ord += 1;
        cap = cap * 2;
    }
    None
}

fn write_virt_bytes_gpu(va: u64, src: &[u8]) {
    let mut i: usize = 0;
    while i < src.len()
        invariant
            0 <= i <= src@.len(),
        decreases src@.len() - i,
    {
        crate::sysreg::mmio_write8(va.wrapping_add(i as u64), src[i]);
        i += 1;
    }
}

fn zero_virt_bytes_gpu(va: u64, n: usize) {
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
        decreases n - i,
    {
        crate::sysreg::mmio_write8(va.wrapping_add(i as u64), 0);
        i += 1;
    }
}

fn free_ctrl_inflight(inf: &CtrlInflight) {
    crate::memory::free_pages(inf.req_va, inf.req_ord);
    if inf.has_ex {
        crate::memory::free_pages(inf.ex_va, inf.ex_ord);
    }
    crate::memory::free_pages(inf.resp_va, inf.resp_ord);
}

fn reap_ctrl_queue(c: &mut CtrlQueue)
    requires
        old(c).vq.spec_wf(),
    ensures
        final(c).vq.spec_wf(),
{
    let used = c.vq.poll();
    let mut ui: usize = 0;
    while ui < used.len()
        invariant
            0 <= ui <= used@.len(),
        decreases used@.len() - ui,
    {
        let id = used[ui].0;
        if let Some(inf) = c.inflight.remove(&id) {
            if c.abandoned.remove(&id).is_none() {
                let mut resp = vfs::vops::vec_zeroed(inf.resp_len);
                if inf.resp_len > 0 {
                    crate::memory::read_virt_bytes(inf.resp_va, resp.as_mut_slice());
                }
                c.completed.insert(id, resp);
            }
            free_ctrl_inflight(&inf);
        }
        ui += 1;
    }
}

fn pci_bdf_leaf(pci_dp: &str) -> String {
    let b = pci_dp.as_bytes();
    let mut i = b.len();
    while i > 0
        invariant
            0 <= i <= b@.len(),
        decreases i,
    {
        i -= 1;
        if b[i] == b'/' {
            let tail = &b[i + 1..];
            if !tail.is_empty() {
                if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(tail) {
                    return s;
                }
            }
            return String::from("0000:00:03.0");
        }
    }
    if pci_dp.is_empty() {
        String::from("0000:00:03.0")
    } else {
        String::from(pci_dp)
    }
}

impl VirtioGpu {
    pub fn probe(d: &crate::pci::Dev, pci_dp: &str) -> Option<Arc<VirtioGpu>> {
        let mut t = Transport::new(d)?;
        let wanted = F_VIRGL | F_EDID | F_RESOURCE_UUID | F_RESOURCE_BLOB | F_CONTEXT_INIT | F_BLOB_ALIGNMENT;
        let feats = t.negotiate(wanted)?;
        let has_virgl = feats & F_VIRGL != 0;
        let has_edid = feats & F_EDID != 0;
        let has_uuid = feats & F_RESOURCE_UUID != 0;
        let has_blob = feats & F_RESOURCE_BLOB != 0;
        let has_context_init = feats & F_CONTEXT_INIT != 0;
        let ctrlq = Queue::new(&t, 0, 256)?;
        let cursorq = Queue::new(&t, 1, 64)?;
        let raw_sc = t.device_read32(8);
        let num_scanouts = if raw_sc < 1 { 1 } else if raw_sc > 16 { 16 } else { raw_sc };
        let raw_cs = t.device_read32(12);
        let num_capsets = if raw_cs < 16 { raw_cs } else { 16 };
        let blob_alignment = if feats & F_BLOB_ALIGNMENT != 0 {
            let v = t.device_read32(16) as u64;
            if v < 4096 { 4096 } else { v }
        } else {
            4096
        };
        let msix = t.enable_msix(d, 0, &[0, 0]);
        let irq = if msix && !t.msix_irqs.is_empty() { t.msix_irqs[0] } else { t.irq };
        t.driver_ok();

        let bdf = pci_bdf_leaf(pci_dp);
        let mut default_scanouts: Vec<ScanoutInfo> = Vec::with_capacity(num_scanouts as usize);
        let mut edids_init: Vec<Vec<u8>> = Vec::with_capacity(num_scanouts as usize);
        let mut si: u32 = 0;
        while si < num_scanouts
            invariant
                0 <= si <= num_scanouts,
            decreases num_scanouts - si,
        {
            default_scanouts.push(ScanoutInfo { x: 0, y: 0, width: 1280, height: 800, enabled: true, flags: 0 });
            edids_init.push(Vec::new());
            si += 1;
        }
        let gpu = Arc::new(VirtioGpu {
            bdf,
            has_virgl,
            has_edid,
            has_blob,
            has_uuid,
            has_context_init,
            num_scanouts,
            blob_alignment,
            capsets: SpinLock::new(&GPU_META_CLASS, Vec::new()),
            capset_mask: AtomicU64Cell::new(0),
            scanouts: SpinLock::new(&GPU_META_CLASS, default_scanouts),
            edids: SpinLock::new(&GPU_META_CLASS, edids_init),
            t,
            using_msix: AtomicBoolCell::new(msix),
            cmd_lock: Mutex::new(&GPU_CMD_CLASS, ()),
            ctrl: SpinLock::new_inv(
                &GPU_VQ_CLASS,
                CtrlQueue {
                    vq: ctrlq,
                    inflight: BTreeMap::new(),
                    completed: BTreeMap::new(),
                    abandoned: BTreeMap::new(),
                },
            ),
            cursor: SpinLock::new_inv(&GPU_CURSOR_CLASS, CursorQueue { vq: cursorq, inflight: BTreeMap::new() }),
            wq: WaitQueue::with_class(&GPU_WQ_CLASS),
            cap_cache: Mutex::new(&GPU_CAP_CLASS, BTreeMap::new()),
            fence_seq: AtomicU64Cell::new(1),
            display_w: AtomicU32Cell::new(1280),
            display_h: AtomicU32Cell::new(800),
        });
        *GPU.lock_irqsave() = Some(gpu.clone());
        crate::gic::register_irq(irq, "virtio_gpu", &GPU_IRQ);

        let _ = gpu.refresh_displays();
        let (dw, dh) = gpu.display_size();
        let mut cap_cnt = 0usize;
        if has_virgl || has_context_init {
            let mut cs = Vec::new();
            let mut mask = 0u64;
            let mut idx: u32 = 0;
            while idx < num_capsets
                invariant
                    0 <= idx <= num_capsets,
                decreases num_capsets - idx,
            {
                let req = encode_get_capset_info(idx);
                if let Ok(resp) = gpu.ctrl_exec(&req, None, 40) {
                    if let Ok(info) = parse_capset_info_resp(resp.as_slice()) {
                        if info.id < 64 {
                            mask |= 1u64 << info.id;
                        }
                        cs.push(info);
                    }
                }
                idx += 1;
            }
            cap_cnt = cs.len();
            *gpu.capsets.lock_irqsave() = cs;
            gpu.capset_mask.store(mask);
        }

        let mut kl = crate::console::KLine::new();
        kl.push_str("virtio-gpu: pci ");
        kl.push_str(&gpu.bdf);
        kl.push_str(" scanouts=");
        kl.push_dec_u64(num_scanouts as u64);
        kl.push_str(" (");
        kl.push_dec_u64(dw as u64);
        kl.push_str("x");
        kl.push_dec_u64(dh as u64);
        kl.push_str("), virgl=");
        kl.push_dec_u64(if has_virgl { 1 } else { 0 });
        kl.push_str(", blob=");
        kl.push_dec_u64(if has_blob { 1 } else { 0 });
        kl.push_str(", uuid=");
        kl.push_dec_u64(if has_uuid { 1 } else { 0 });
        kl.push_str(", capsets=");
        kl.push_dec_u64(cap_cnt as u64);
        kl.push_str(", irq ");
        kl.push_dec_u64(irq as u64);
        kl.push_str(if msix { " (MSI-X)" } else { " (INTx)" });
        kl.print_line();
        if gpu.has_virgl {
            let mut kl2 = crate::console::KLine::new();
            kl2.push_str("[drm] features: +virgl");
            kl2.print_line();
        }
        Some(gpu)
    }

    pub fn display_size(&self) -> (u32, u32) {
        (self.display_w.load(), self.display_h.load())
    }

    pub fn scanouts_info(&self) -> Vec<ScanoutInfo> {
        self.scanouts.lock_irqsave().clone()
    }

    pub fn edid(&self) -> Vec<u8> {
        self.edid_for(0)
    }

    pub fn edid_for(&self, scanout: u32) -> Vec<u8> {
        let g = self.edids.lock_irqsave();
        match g.get(scanout as usize) {
            Some(v) => v.clone(),
            None => Vec::new(),
        }
    }

    pub fn capset_mask(&self) -> u64 {
        self.capset_mask.load()
    }

    pub fn refresh_displays(&self) -> bool {
        let Ok(infos) = self.query_display_info_all() else { return false };
        let changed = {
            let mut g = self.scanouts.lock_irqsave();
            let chg = *g != infos;
            *g = infos.clone();
            chg
        };
        if !infos.is_empty() {
            let s0 = &infos[0];
            let dw = if s0.width == 0 { 1280 } else { s0.width };
            let dh = if s0.height == 0 { 800 } else { s0.height };
            self.display_w.store(dw);
            self.display_h.store(dh);
        }
        if self.has_edid {
            let mut new_edids: Vec<Vec<u8>> = Vec::with_capacity(self.num_scanouts as usize);
            let mut s: u32 = 0;
            while s < self.num_scanouts
                invariant
                    0 <= s <= self.num_scanouts,
                decreases self.num_scanouts - s,
            {
                let en = match infos.get(s as usize) {
                    Some(i) => i.enabled,
                    None => false,
                };
                if en {
                    let ed = match self.query_edid(s) {
                        Ok(v) => v,
                        Err(_) => Vec::new(),
                    };
                    new_edids.push(ed);
                } else {
                    new_edids.push(Vec::new());
                }
                s += 1;
            }
            *self.edids.lock_irqsave() = new_edids;
        }
        changed
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn ctrl_exec(&self, req: &[u8], extra: Option<&[u8]>, resp_len: usize) -> (res: Result<Vec<u8>, i32>)
        ensures
            res.is_ok() ==> res.unwrap()@.len() >= (if resp_len < CTRL_HDR_SIZE { CTRL_HDR_SIZE } else { resp_len }),
    {
        let extra_len = match extra {
            Some(e) => e.len(),
            None => 0,
        };
        let rlen = validate_ctrl_dma_lens(req.len(), extra_len, resp_len)?;
        let Some(req_ord) = gpu_dma_order(req.len()) else { return Err(ENOMEM); };
        let Some(resp_ord) = gpu_dma_order(rlen) else { return Err(ENOMEM); };
        let Some(req_va) = crate::memory::alloc_pages(req_ord) else { return Err(ENOMEM); };
        write_virt_bytes_gpu(req_va, req);

        let (has_ex, ex_va, ex_ord) = if let Some(ex) = extra {
            if !ex.is_empty() {
                let Some(eo) = gpu_dma_order(ex.len()) else {
                    crate::memory::free_pages(req_va, req_ord);
                    return Err(ENOMEM);
                };
                let Some(eva) = crate::memory::alloc_pages(eo) else {
                    crate::memory::free_pages(req_va, req_ord);
                    return Err(ENOMEM);
                };
                write_virt_bytes_gpu(eva, ex);
                (true, eva, eo)
            } else {
                (false, 0, 0)
            }
        } else {
            (false, 0, 0)
        };
        let Some(resp_va) = crate::memory::alloc_pages(resp_ord) else {
            crate::memory::free_pages(req_va, req_ord);
            if has_ex {
                crate::memory::free_pages(ex_va, ex_ord);
            }
            return Err(ENOMEM);
        };
        zero_virt_bytes_gpu(resp_va, rlen);

        let _cmd_guard = self.cmd_lock.lock();
        let mut bufs: Vec<(u64, u32, bool)> = Vec::with_capacity(3);
        bufs.push((crate::memory::v2p(req_va), req.len() as u32, false));
        if has_ex {
            bufs.push((crate::memory::v2p(ex_va), extra_len as u32, false));
        }
        bufs.push((crate::memory::v2p(resp_va), rlen as u32, true));

        let head = {
            let mut cg = self.ctrl.lock_irqsave_inv();
            let c = cg.borrow_mut();
            reap_ctrl_queue(c);
            let sub = c.vq.submit(bufs.as_slice());
            let Some(id) = sub else {
                cg.unlock();
                crate::memory::free_pages(req_va, req_ord);
                if has_ex {
                    crate::memory::free_pages(ex_va, ex_ord);
                }
                crate::memory::free_pages(resp_va, resp_ord);
                return Err(ENOMEM);
            };
            c.inflight.insert(id, CtrlInflight {
                req_va,
                req_ord,
                ex_va,
                ex_ord,
                has_ex,
                resp_va,
                resp_ord,
                resp_len: rlen,
            });
            cg.unlock();
            id
        };

        let total_deadline = crate::time::now_ns().saturating_add(5_000_000_000);
        let out_resp: Vec<u8>;
        loop {
            let now = crate::time::now_ns();
            let n1 = now.saturating_add(10_000_000);
            let step = if n1 < total_deadline { n1 } else { total_deadline };
            let done = self.wq.wait_until_deadline(
                || {
                    let mut cg = self.ctrl.lock_irqsave_inv();
                    let c = cg.borrow_mut();
                    reap_ctrl_queue(c);
                    let res = c.completed.contains_key(&head);
                    cg.unlock();
                    res
                },
                Some(step),
                false,
            );
            if done {
                let mut cg = self.ctrl.lock_irqsave_inv();
                let c = cg.borrow_mut();
                reap_ctrl_queue(c);
                let removed = c.completed.remove(&head);
                cg.unlock();
                if let Some(v) = removed {
                    out_resp = v;
                    break;
                }
            }
            if crate::time::now_ns() >= total_deadline {
                let mut cg = self.ctrl.lock_irqsave_inv();
                let c = cg.borrow_mut();
                if let Some(r) = c.completed.remove(&head) {
                    cg.unlock();
                    out_resp = r;
                    break;
                }
                c.abandoned.insert(head, true);
                cg.unlock();
                return Err(ETIMEDOUT);
            }
        }
        if out_resp.len() < rlen {
            return Err(EIO);
        }
        let rtype = get32(out_resp.as_slice(), 0);
        resp_err(rtype)?;
        Ok(out_resp)
    }

    fn query_display_info_all(&self) -> Result<Vec<ScanoutInfo>, i32> {
        if self.num_scanouts < 1 || self.num_scanouts > 16 {
            return Err(EINVAL);
        }
        let req = ctrl_hdr(CMD_GET_DISPLAY_INFO, 0, 0, 0);
        let resp = self.ctrl_exec(&req, None, 24 + 16 * 24)?;
        parse_display_info_all(resp.as_slice(), self.num_scanouts)
    }

    fn query_edid(&self, scanout: u32) -> Result<Vec<u8>, i32> {
        let req = encode_get_edid(scanout);
        let resp = self.ctrl_exec(&req, None, 32 + MAX_EDID_SIZE)?;
        parse_edid_resp(resp.as_slice())
    }

    pub fn get_capset(&self, capset_id: u32, capset_ver: u32) -> Result<Vec<u8>, i32> {
        let info_opt = {
            let csg = self.capsets.lock_irqsave();
            let cs = csg.borrow();
            let mut found: Option<CapsetInfo> = None;
            let mut i: usize = 0;
            while i < cs.len()
                invariant
                    0 <= i <= cs@.len(),
                decreases cs@.len() - i,
            {
                let c = cs[i];
                if c.id == capset_id && c.max_version >= capset_ver {
                    found = Some(c);
                    break;
                }
                i += 1;
            }
            found
        };
        let Some(info) = info_opt else {
            return Err(EINVAL);
        };
        if let Some(cached) = self.cap_cache.lock().get(&(capset_id, capset_ver)) {
            return Ok(cached.clone());
        }
        let req = encode_get_capset(capset_id, capset_ver);
        let raw_ms = info.max_size as usize;
        let max_sz = if raw_ms < MAX_CAPSET_SIZE { raw_ms } else { MAX_CAPSET_SIZE };
        let resp = self.ctrl_exec(&req, None, 24 + max_sz)?;
        let data = parse_capset_resp(resp.as_slice(), max_sz)?;
        self.cap_cache.lock().insert((capset_id, capset_ver), data.clone());
        Ok(data)
    }

    pub fn resource_create_2d(&self, res_id: u32, format: u32, width: u32, height: u32) -> Result<(), i32> {
        let req = encode_resource_create_2d(res_id, format, width, height)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn resource_create_3d(&self, res_id: u32, p: &Create3dParams) -> Result<(), i32> {
        if !self.has_virgl {
            return Err(ENOSYS);
        }
        let f = self.fence_seq.fetch_add(1);
        let req = encode_resource_create_3d(res_id, f, p)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn resource_attach_backing(&self, res_id: u32, pages: &[Shared<Frame>]) -> Result<(), i32> {
        let (req, entries_bytes) = encode_attach_backing_hdr(res_id, pages.len())?;
        let mut entries = vfs::vops::vec_zeroed(entries_bytes);
        let mut i: usize = 0;
        while i < pages.len()
            invariant
                0 <= i <= pages@.len(),
                pages@.len() <= MAX_BACKING_PAGES,
                entries_bytes == pages@.len() * 16usize,
                entries@.len() == entries_bytes,
            decreases pages@.len() - i,
        {
            write_backing_entry(entries.as_mut_slice(), i, pages[i].pa());
            i += 1;
        }
        self.ctrl_exec(&req, Some(entries.as_slice()), 24)?;
        Ok(())
    }

    pub fn resource_detach_backing(&self, res_id: u32) -> Result<(), i32> {
        let req = encode_resource_simple(CMD_RESOURCE_DETACH_BACKING, 0, res_id);
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn resource_unref(&self, res_id: u32) -> Result<(), i32> {
        let req = encode_resource_simple(CMD_RESOURCE_UNREF, 0, res_id);
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn set_scanout_blob(
        &self,
        scanout_id: u32,
        res_id: u32,
        w: u32,
        h: u32,
        fmt: u32,
        stride: u32,
        offset: u32,
    ) -> Result<(), i32> {
        let req = encode_set_scanout_blob(scanout_id, res_id, w, h, fmt, stride, offset)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn set_scanout(&self, scanout_id: u32, res_id: u32, x: u32, y: u32, w: u32, h: u32) -> Result<(), i32> {
        let req = encode_set_scanout(scanout_id, res_id, x, y, w, h)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn transfer_to_host_2d(&self, res_id: u32, x: u32, y: u32, w: u32, h: u32, offset: u64) -> Result<(), i32> {
        let req = encode_transfer_to_host_2d(res_id, x, y, w, h, offset)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn resource_flush(&self, res_id: u32, x: u32, y: u32, w: u32, h: u32) -> Result<(), i32> {
        let req = encode_resource_flush(res_id, x, y, w, h)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn ctx_create(&self, ctx_id: u32, context_init: u32, debug_name: &str) -> Result<(), i32> {
        let req = encode_ctx_create(ctx_id, context_init, debug_name.as_bytes());
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn ctx_destroy(&self, ctx_id: u32) -> Result<(), i32> {
        let req = ctrl_hdr(CMD_CTX_DESTROY, 0, 0, ctx_id);
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn ctx_attach_resource(&self, ctx_id: u32, res_id: u32) -> Result<(), i32> {
        let req = encode_resource_simple(CMD_CTX_ATTACH_RESOURCE, ctx_id, res_id);
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn ctx_detach_resource(&self, ctx_id: u32, res_id: u32) -> Result<(), i32> {
        let req = encode_resource_simple(CMD_CTX_DETACH_RESOURCE, ctx_id, res_id);
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn transfer_host_3d(
        &self,
        to_host: bool,
        ctx_id: u32,
        res_id: u32,
        b: Box3d,
        offset: u64,
        level: u32,
        stride: u32,
        layer_stride: u32,
    ) -> Result<(), i32> {
        let f = self.fence_seq.fetch_add(1);
        let req = encode_transfer_3d(to_host, f, ctx_id, res_id, b, offset, level, stride, layer_stride)?;
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn submit_3d_ring(&self, ctx_id: u32, ring_idx: u8, use_ring_idx: bool, cmd: &[u8]) -> Result<(), i32> {
        let f = self.fence_seq.fetch_add(1);
        let req = encode_submit_3d_hdr(f, ctx_id, ring_idx, use_ring_idx, cmd.len())?;
        self.ctrl_exec(&req, Some(cmd), 24)?;
        Ok(())
    }

    pub fn resource_create_blob(
        &self,
        res_id: u32,
        ctx_id: u32,
        blob_mem: u32,
        blob_flags: u32,
        blob_id: u64,
        size: u64,
        pages: Option<&[Shared<Frame>]>,
    ) -> Result<(), i32> {
        if !self.has_blob {
            return Err(ENOSYS);
        }
        let nr_entries = match pages {
            Some(p) => {
                if p.len() > MAX_BACKING_PAGES {
                    return Err(EINVAL);
                }
                p.len()
            }
            None => 0,
        };
        let req = encode_resource_create_blob(res_id, ctx_id, blob_mem, blob_flags, nr_entries as u32, blob_id, size);
        if let Some(pgs) = pages {
            if !pgs.is_empty() {
                let (_, entries_bytes) = encode_attach_backing_hdr(res_id, pgs.len())?;
                let mut entries = vfs::vops::vec_zeroed(entries_bytes);
                let mut i: usize = 0;
                while i < pgs.len()
                    invariant
                        0 <= i <= pgs@.len(),
                        pgs@.len() <= MAX_BACKING_PAGES,
                        entries_bytes == pgs@.len() * 16usize,
                        entries@.len() == entries_bytes,
                    decreases pgs@.len() - i,
                {
                    write_backing_entry(entries.as_mut_slice(), i, pgs[i].pa());
                    i += 1;
                }
                self.ctrl_exec(&req, Some(entries.as_slice()), 24)?;
                return Ok(());
            }
        }
        self.ctrl_exec(&req, None, 24)?;
        Ok(())
    }

    pub fn resource_blob_ctl(&self, res_id: u32, op: u8, offset: u64, uuid_out: Option<&mut [u8; 16]>) -> Result<u32, i32> {
        match op {
            0 => { // map_blob
                if !self.has_blob { return Err(ENOSYS); }
                let req = encode_resource_map_blob(res_id, offset);
                let resp = self.ctrl_exec(&req, None, 32)?;
                parse_map_info_resp(resp.as_slice())
            }
            1 => { // unmap_blob
                if !self.has_blob { return Err(ENOSYS); }
                let req = encode_resource_unmap_blob(res_id);
                self.ctrl_exec(&req, None, 24)?;
                Ok(0)
            }
            _ => { // assign_uuid
                if !self.has_uuid { return Err(ENOSYS); }
                let req = encode_resource_assign_uuid(res_id);
                let resp = self.ctrl_exec(&req, None, 40)?;
                let u = parse_uuid_resp(resp.as_slice())?;
                if let Some(out) = uuid_out { *out = u; }
                Ok(0)
            }
        }
    }

    pub fn cursor_cmd(&self, move_only: bool, scanout_id: u32, res_id: u32, x: u32, y: u32, hot_x: u32, hot_y: u32) {
        let req = encode_cursor_cmd(move_only, scanout_id, res_id, x, y, hot_x, hot_y);
        let Some(cur_va) = crate::memory::alloc_pages(0) else { return };
        write_virt_bytes_gpu(cur_va, &req);
        let resp_va = cur_va.wrapping_add(64);
        zero_virt_bytes_gpu(resp_va, 24);
        let mut cg = self.cursor.lock_irqsave_inv();
        let cur = cg.borrow_mut();
        let used = cur.vq.poll();
        let mut ui: usize = 0;
        while ui < used.len()
            invariant
                0 <= ui <= used@.len(),
            decreases used@.len() - ui,
        {
            if let Some(old_va) = cur.inflight.remove(&used[ui].0) {
                crate::memory::free_pages(old_va, 0);
            }
            ui += 1;
        }
        let sub = cur.vq.submit(&[
            (crate::memory::v2p(cur_va), req.len() as u32, false),
            (crate::memory::v2p(resp_va), 24, true),
        ]);
        let Some(head) = sub else {
            cg.unlock();
            crate::memory::free_pages(cur_va, 0);
            return;
        };
        cur.inflight.insert(head, cur_va);
        cg.unlock();
        let mut tries: usize = 0;
        while tries < 5000
            invariant
                0 <= tries <= 5000,
            decreases 5000 - tries,
        {
            let mut cg2 = self.cursor.lock_irqsave_inv();
            let c = cg2.borrow_mut();
            let used2 = c.vq.poll();
            let mut finished = false;
            let mut ui2: usize = 0;
            while ui2 < used2.len()
                invariant
                    0 <= ui2 <= used2@.len(),
                decreases used2@.len() - ui2,
            {
                let id = used2[ui2].0;
                if let Some(old_va) = c.inflight.remove(&id) {
                    crate::memory::free_pages(old_va, 0);
                }
                if id == head { finished = true; }
                ui2 += 1;
            }
            cg2.unlock();
            if finished { break; }
            crate::sysreg::spin_loop_hint();
            tries += 1;
        }
    }
}

struct VirtioGpuIrq;
exec static GPU_IRQ: VirtioGpuIrq = VirtioGpuIrq;

impl crate::gic::IrqHandler for VirtioGpuIrq {
fn handle(&self) {
    let Some(gpu) = get() else { return };
    if !gpu.using_msix.load() && gpu.t.ack_irq() == 0 {
        return;
    }
    if mmio_read8(gpu.t.common.wrapping_add(0x14)) & 4 == 0 {
        return;
    }
    let ev = gpu.t.device_read32(0);
    if (ev & 1) != 0 {
        gpu.t.device_write32(4, ev & 1);
        crate::workqueue::schedule_work(|| {
            if let Some(g) = get() {
                let _ = g.refresh_displays();
                let hook = *HOTPLUG_HOOK.lock_irqsave();
                if let Some(cb) = hook {
                    cb.on_hotplug();
                }
            }
        });
    }
    let woke = {
        let mut cg = gpu.ctrl.lock_irqsave_inv();
        let c = cg.borrow_mut();
        let used = c.vq.poll();
        let any = !used.is_empty();
        let mut ui: usize = 0;
        while ui < used.len()
            invariant
                0 <= ui <= used@.len(),
            decreases used@.len() - ui,
        {
            let id = used[ui].0;
            if let Some(inf) = c.inflight.remove(&id) {
                if c.abandoned.remove(&id).is_none() {
                    let mut resp = vfs::vops::vec_zeroed(inf.resp_len);
                    if inf.resp_len > 0 {
                        crate::memory::read_virt_bytes(inf.resp_va, resp.as_mut_slice());
                    }
                    c.completed.insert(id, resp);
                }
                free_ctrl_inflight(&inf);
            }
            ui += 1;
        }
        cg.unlock();
        any
    };
    if woke {
        gpu.wq.wake_all();
    }
}
}

} // verus!
