// SPDX-License-Identifier: Apache-2.0
//! OverlayFS (fs/overlayfs/): union mount of lowerdir(s) + upperdir with copy-up and whiteouts.
extern crate alloc;
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::AtomicU64Cell;
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use vfs::errno::*;
use vfs::vops::{bytes_eq, bytes_slice_to_utf8_string, bytes_trim, push_dec_u64, vec_zeroed};
use vfs::{
    alloc_sb_id, Attr, AttrExt, DirEntry, FileSystem, FsHandle, FsOp, FsOpReply, Ino, Loc, SetAttr,
    SetAttrExt, StatFs, Vfs, S_IFCHR, S_IFDIR, S_IFLNK, S_IFMT, S_IFREG,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const OVERLAYFS_SUPER_MAGIC: u64 = 0x794c_7630;
pub const OVL_COPY_UP_BUF_SIZE: usize = 4096;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LayerSlot {
    Absent,
    Whiteout,
    Present(u64),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ResolveOutcome {
    NotFound,
    FromUpper(u64),
    FromLower(usize, u64),
}

pub open spec fn spec_is_whiteout_attr(mode: u32, rdev: u32) -> bool {
    (mode & S_IFMT) == S_IFCHR && rdev == 0u32
}

pub open spec fn spec_is_dot_wh_name(b: Seq<u8>) -> bool {
    b.len() >= 4 && b[0] == b'.' && b[1] == b'w' && b[2] == b'h' && b[3] == b'.'
}

pub open spec fn spec_is_opaque_wh_name(b: Seq<u8>) -> bool {
    b.len() == 12
        && b[0] == b'.' && b[1] == b'w' && b[2] == b'h' && b[3] == b'.'
        && b[4] == b'.' && b[5] == b'w' && b[6] == b'h' && b[7] == b'.'
        && b[8] == b'.' && b[9] == b'o' && b[10] == b'p' && b[11] == b'q'
}

pub open spec fn spec_resolve_lowers_from(lowers: Seq<LayerSlot>, idx: int) -> ResolveOutcome
    recommends
        0 <= idx <= lowers.len(),
    decreases (if idx <= lowers.len() { lowers.len() - idx } else { 0 }),
{
    if idx < 0 || idx >= lowers.len() {
        ResolveOutcome::NotFound
    } else {
        match lowers[idx] {
            LayerSlot::Whiteout => ResolveOutcome::NotFound,
            LayerSlot::Present(ino) => ResolveOutcome::FromLower(idx as usize, ino),
            LayerSlot::Absent => spec_resolve_lowers_from(lowers, idx + 1),
        }
    }
}

pub open spec fn spec_resolve_precedence(
    upper: LayerSlot,
    ancestor_whiteout: bool,
    dir_opaque: bool,
    lowers: Seq<LayerSlot>,
) -> ResolveOutcome {
    if ancestor_whiteout {
        ResolveOutcome::NotFound
    } else {
        match upper {
            LayerSlot::Whiteout => ResolveOutcome::NotFound,
            LayerSlot::Present(ino) => ResolveOutcome::FromUpper(ino),
            LayerSlot::Absent => {
                if dir_opaque {
                    ResolveOutcome::NotFound
                } else {
                    spec_resolve_lowers_from(lowers, 0)
                }
            }
        }
    }
}

pub proof fn lemma_upper_shadows_lower(u_ino: u64, dir_opaque: bool, lowers: Seq<LayerSlot>)
    ensures
        spec_resolve_precedence(LayerSlot::Present(u_ino), false, dir_opaque, lowers)
            == ResolveOutcome::FromUpper(u_ino),
{
}

pub proof fn lemma_whiteout_hides_lower(
    ancestor_whiteout: bool,
    dir_opaque: bool,
    lowers: Seq<LayerSlot>,
)
    ensures
        spec_resolve_precedence(LayerSlot::Whiteout, ancestor_whiteout, dir_opaque, lowers)
            == ResolveOutcome::NotFound,
{
}

pub proof fn lemma_ancestor_whiteout_hides_all(
    upper: LayerSlot,
    dir_opaque: bool,
    lowers: Seq<LayerSlot>,
)
    ensures
        spec_resolve_precedence(upper, true, dir_opaque, lowers)
            == ResolveOutcome::NotFound,
{
}

pub proof fn lemma_opaque_hides_lowers(lowers: Seq<LayerSlot>)
    ensures
        spec_resolve_precedence(LayerSlot::Absent, false, true, lowers)
            == ResolveOutcome::NotFound,
{
}

proof fn lemma_resolve_lowers_first_non_absent(lowers: Seq<LayerSlot>, start: int, k: int)
    requires
        0 <= start <= k < lowers.len(),
        forall|j: int| start <= j < k ==> lowers[j] == LayerSlot::Absent,
        lowers[k] != LayerSlot::Absent,
    ensures
        spec_resolve_lowers_from(lowers, start) == (match lowers[k] {
            LayerSlot::Present(ino) => ResolveOutcome::FromLower(k as usize, ino),
            LayerSlot::Whiteout => ResolveOutcome::NotFound,
            LayerSlot::Absent => ResolveOutcome::NotFound,
        }),
    decreases k - start,
{
    if start < k {
        lemma_resolve_lowers_first_non_absent(lowers, start + 1, k);
    }
}

pub proof fn lemma_lower_layer_priority(lowers: Seq<LayerSlot>, k: int)
    requires
        0 <= k < lowers.len(),
        forall|j: int| 0 <= j < k ==> lowers[j] == LayerSlot::Absent,
        lowers[k] != LayerSlot::Absent,
    ensures
        spec_resolve_precedence(LayerSlot::Absent, false, false, lowers) == (match lowers[k] {
            LayerSlot::Present(ino) => ResolveOutcome::FromLower(k as usize, ino),
            LayerSlot::Whiteout => ResolveOutcome::NotFound,
            LayerSlot::Absent => ResolveOutcome::NotFound,
        }),
{
    lemma_resolve_lowers_first_non_absent(lowers, 0, k);
}

pub fn is_whiteout_attr(mode: u32, rdev: u32) -> (ok: bool)
    ensures
        ok == spec_is_whiteout_attr(mode, rdev),
{
    (mode & S_IFMT == S_IFCHR) && rdev == 0
}

#[allow(dead_code)]
pub fn is_whiteout_name(b: &[u8]) -> (ok: bool)
    ensures
        ok == spec_is_dot_wh_name(b@),
{
    b.len() >= 4 && b[0] == b'.' && b[1] == b'w' && b[2] == b'h' && b[3] == b'.'
}

#[allow(dead_code)]
pub fn is_opaque_whiteout_name(b: &[u8]) -> (ok: bool)
    ensures
        ok == spec_is_opaque_wh_name(b@),
{
    b.len() == 12
        && b[0] == b'.' && b[1] == b'w' && b[2] == b'h' && b[3] == b'.'
        && b[4] == b'.' && b[5] == b'w' && b[6] == b'h' && b[7] == b'.'
        && b[8] == b'.' && b[9] == b'o' && b[10] == b'p' && b[11] == b'q'
}

#[allow(dead_code)]
pub fn whiteout_target_bounds(b: &[u8]) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() ==> ({
            let (s, e) = res.unwrap();
            s == 4usize && e == b@.len() && s < e && spec_is_dot_wh_name(b@) && !spec_is_opaque_wh_name(b@)
        }),
{
    if !is_whiteout_name(b) || b.len() <= 4 || is_opaque_whiteout_name(b) {
        return None;
    }
    if b.len() >= 8 && b[4] == b'.' && b[5] == b'w' && b[6] == b'h' && b[7] == b'.' {
        return None;
    }
    Some((4, b.len()))
}

pub fn resolve_layer_precedence(
    upper: LayerSlot,
    ancestor_whiteout: bool,
    dir_opaque: bool,
    lowers: &[LayerSlot],
) -> (out: ResolveOutcome)
    ensures
        out == spec_resolve_precedence(upper, ancestor_whiteout, dir_opaque, lowers@),
{
    if ancestor_whiteout {
        return ResolveOutcome::NotFound;
    }
    match upper {
        LayerSlot::Whiteout => return ResolveOutcome::NotFound,
        LayerSlot::Present(ino) => return ResolveOutcome::FromUpper(ino),
        LayerSlot::Absent => {}
    }
    if dir_opaque {
        return ResolveOutcome::NotFound;
    }
    let mut i: usize = 0;
    while i < lowers.len()
        invariant
            0 <= i <= lowers@.len(),
            !ancestor_whiteout,
            !dir_opaque,
            upper == LayerSlot::Absent,
            spec_resolve_lowers_from(lowers@, 0) == spec_resolve_lowers_from(lowers@, i as int),
        decreases lowers@.len() - i,
    {
        match lowers[i] {
            LayerSlot::Whiteout => return ResolveOutcome::NotFound,
            LayerSlot::Present(ino) => return ResolveOutcome::FromLower(i, ino),
            LayerSlot::Absent => {}
        }
        i += 1;
    }
    ResolveOutcome::NotFound
}

pub fn readdir_should_emit_lower(seen_or_wh: bool, is_wh: bool, opaque: bool) -> (emit: bool)
    ensures
        emit <==> (!opaque && !seen_or_wh && !is_wh),
{
    !opaque && !seen_or_wh && !is_wh
}

pub fn copy_up_needs_copy(has_upper: bool, upper_slot: LayerSlot) -> (res: Result<Option<u64>, i32>)
    ensures
        !has_upper ==> res == Err::<Option<u64>, i32>(EROFS),
        (has_upper && matches!(upper_slot, LayerSlot::Present(_))) ==> ({
            match upper_slot {
                LayerSlot::Present(ino) => res == Ok::<Option<u64>, i32>(Some(ino)),
                _ => true,
            }
        }),
        (has_upper && !matches!(upper_slot, LayerSlot::Present(_))) ==> res == Ok::<Option<u64>, i32>(None),
{
    if !has_upper {
        return Err(EROFS);
    }
    match upper_slot {
        LayerSlot::Present(ino) => Ok(Some(ino)),
        LayerSlot::Absent | LayerSlot::Whiteout => Ok(None),
    }
}

pub fn copy_up_advance(off: u64, n: usize, buf_len: usize) -> (res: Result<(usize, u64), i32>)
    ensures
        res.is_ok() ==> ({
            let (take, next_off) = res.unwrap();
            take <= buf_len
                && take <= n
                && (n > 0 && buf_len > 0 ==> take >= 1)
                && next_off == off + (take as u64)
                && next_off >= off
        }),
        res.is_err() ==> res.unwrap_err() == EFBIG,
{
    let take = if n < buf_len { n } else { buf_len };
    match off.checked_add(take as u64) {
        Some(next_off) => Ok((take, next_off)),
        None => Err(EFBIG),
    }
}

#[allow(dead_code)]
pub fn copy_up_chunk_bounds(off: u64, file_size: u64, buf_len: usize) -> (take: usize)
    requires
        buf_len <= OVL_COPY_UP_BUF_SIZE,
    ensures
        off >= file_size ==> take == 0usize,
        off < file_size ==> (
            take <= buf_len
                && (take as u64) <= file_size - off
                && (off as int) + (take as int) <= (file_size as int)
        ),
{
    if off >= file_size {
        return 0;
    }
    let rem = file_size - off;
    if rem < buf_len as u64 {
        rem as usize
    } else {
        buf_len
    }
}

pub fn alloc_ovl_ino(next_ino: u64) -> (res: Result<(u64, u64), i32>)
    requires
        next_ino >= 2u64,
    ensures
        res.is_ok() ==> ({
            let (ino, next) = res.unwrap();
            ino == next_ino && next == ino + 1 && ino >= 2u64 && next >= 3u64
        }),
        res.is_err() ==> res.unwrap_err() == ENOSPC,
{
    match next_ino.checked_add(1) {
        Some(next) => Ok((next_ino, next)),
        None => Err(ENOSPC),
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct OvlMountConfig {
    pub redirect_dir: u8,
    pub index: Option<bool>,
    pub metacopy: Option<bool>,
    pub xino: u8,
    pub ovl_volatile: bool,
    pub user_xattr: bool,
    pub has_upper: bool,
    pub verity: u8,
}

fn parse_overlay_opts_inner(opts: &str, allow_missing_lower: bool) -> (res: Result<OvlMountConfig, i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    let mo = vfs::parse_mount_opts("overlay", opts)?;
    if (!allow_missing_lower && !mo.has_lowerdir) || mo.has_upperdir != mo.has_workdir {
        return Err(EINVAL);
    }
    Ok(OvlMountConfig {
        redirect_dir: mo.ovl_redirect_dir,
        index: mo.ovl_index,
        metacopy: mo.ovl_metacopy,
        xino: mo.ovl_xino,
        ovl_volatile: mo.ovl_volatile,
        user_xattr: mo.user_xattr,
        has_upper: mo.has_upperdir,
        verity: mo.ovl_verity,
    })
}

pub fn is_ovl_private_xattr(name: &str) -> (priv_xattr: bool) {
    let b = name.as_bytes();
    vfs::bytes_starts_with_range(b, 0, b.len(), b"trusted.overlay.")
}

pub fn is_ovl_opaque_value(val: &[u8]) -> (opaque: bool)
    ensures
        opaque <==> (val@.len() == 1 && val@[0] == b'y'),
{
    val.len() == 1 && val[0] == b'y'
}

struct Layer {
    fs: FsHandle,
    root: Ino,
}

struct OvlNode {
    path: Vec<String>,
    opaque: bool,
    open_refs: usize,
    pinned_upper: Option<Ino>,
    unlinked_upper: Option<Ino>,
}

fn clone_path_range(parts: &[String], start: usize, end: usize) -> (out: Vec<String>)
    requires
        start <= end <= parts@.len(),
{
    let mut out: Vec<String> = Vec::new();
    let mut i: usize = start;
    while i < end
        invariant
            start <= i <= end <= parts@.len(),
        decreases end - i,
    {
        out.push(parts[i].clone());
        i += 1;
    }
    out
}

fn clone_prefix(parts: &[String], len: usize) -> (out: Vec<String>)
    requires
        len <= parts@.len(),
{
    clone_path_range(parts, 0, len)
}

fn clone_node(n: &OvlNode) -> OvlNode {
    OvlNode {
        path: clone_path_range(n.path.as_slice(), 0, n.path.len()),
        opaque: n.opaque,
        open_refs: n.open_refs,
        pinned_upper: n.pinned_upper,
        unlinked_upper: n.unlinked_upper,
    }
}

fn is_dot_or_dotdot(s: &str) -> bool {
    let b = s.as_bytes();
    bytes_eq(b, b".") || bytes_eq(b, b"..")
}

fn path_eq(a: &[String], b: &[String]) -> bool {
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
        decreases n - i,
    {
        if !bytes_eq(a[i].as_str().as_bytes(), b[i].as_str().as_bytes()) {
            return false;
        }
        i += 1;
    }
    true
}

fn path_starts_with(p: &[String], pfx: &[String]) -> (ok: bool)
    ensures
        ok ==> p@.len() >= pfx@.len(),
{
    if pfx.len() > p.len() {
        return false;
    }
    let mut i: usize = 0;
    let n = pfx.len();
    while i < n
        invariant
            n == pfx@.len(),
            n <= p@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        if !bytes_eq(p[i].as_str().as_bytes(), pfx[i].as_str().as_bytes()) {
            return false;
        }
        i += 1;
    }
    true
}

struct OvlState {
    next_ino: Ino,
    nodes: BTreeMap<Ino, OvlNode>,
    path_to_ino: BTreeMap<Vec<String>, Ino>,
}

pub exec static OVL_CLASS: LockClass = LockClass::new("overlayfs");

pub struct OverlayFs {
    sb_id: usize,
    upper: Option<Layer>,
    workdir: Option<Layer>,
    lowers: Vec<Layer>,
    data_lowers: Vec<Layer>,
    #[allow(dead_code)]
    config: OvlMountConfig,
    work_seq: AtomicU64Cell,
    state: Mutex<OvlState>,
}

fn resolve_in_layer(layer: &Layer, parts: &[String]) -> Result<Ino, i32> {
    let mut cur = layer.root;
    let mut i: usize = 0;
    while i < parts.len()
        invariant
            0 <= i <= parts@.len(),
        decreases parts@.len() - i,
    {
        cur = layer.fs.lookup(cur, parts[i].as_str())?;
        i += 1;
    }
    Ok(cur)
}

fn split_colon_layers(
    v: &Vfs,
    cwd: Loc,
    slice: &[u8],
    out: &mut Vec<Layer>,
) -> Result<(), i32> {
    let mut lpos: usize = 0;
    while lpos < slice.len()
        invariant lpos <= slice@.len(),
        decreases slice@.len() - lpos,
    {
        let mut colon = lpos;
        while colon < slice.len() && slice[colon] != b':'
            invariant lpos <= colon <= slice@.len(),
            decreases slice@.len() - colon,
        {
            colon += 1;
        }
        if colon > lpos {
            let p_str = bytes_slice_to_utf8_string(&slice[lpos..colon])?;
            let loc = v.resolve(cwd, p_str.as_str(), true)?;
            let a = v.stat(loc)?;
            if !vfs::is_dir(a.mode) {
                return Err(ENOTDIR);
            }
            out.push(Layer { fs: v.fs_handle(loc), root: loc.ino });
        }
        if colon < slice.len() {
            lpos = colon + 1;
        } else {
            lpos = colon;
        }
    }
    Ok(())
}

pub fn mount_overlay(v: &Vfs, cwd: Loc, opts: &str) -> Result<Arc<OverlayFs>, i32> {
    mount_overlay_with_locs(v, cwd, opts, &[], &[], None, None)
}

pub fn mount_overlay_with_locs(
    v: &Vfs,
    cwd: Loc,
    opts: &str,
    extra_lowers: &[Loc],
    extra_data: &[Loc],
    upper_loc_opt: Option<Loc>,
    work_loc_opt: Option<Loc>,
) -> Result<Arc<OverlayFs>, i32> {
    let config = parse_overlay_opts_inner(opts, !extra_lowers.is_empty())?;
    let ob = opts.as_bytes();
    let mut lower_opt: Option<String> = None;
    let mut upper_opt: Option<String> = None;
    let mut work_opt: Option<String> = None;
    let mut pos: usize = 0;
    while pos < ob.len()
        invariant
            pos <= ob@.len(),
        decreases ob@.len() - pos,
    {
        let mut comma = pos;
        while comma < ob.len() && ob[comma] != b','
            invariant
                pos <= comma <= ob@.len(),
            decreases ob@.len() - comma,
        {
            comma += 1;
        }
        let part = &ob[pos..comma];
        if part.len() > 0 {
            let mut eq_idx: Option<usize> = None;
            let mut j: usize = 0;
            while j < part.len()
                invariant
                    0 <= j <= part@.len(),
                    eq_idx.is_some() ==> eq_idx.unwrap() < part@.len(),
                decreases part@.len() - j,
            {
                if part[j] == b'=' {
                    eq_idx = Some(j);
                    break;
                }
                j += 1;
            }
            if let Some(eq) = eq_idx {
                if eq < part.len() {
                    let k = bytes_trim(&part[0..eq]);
                    let val = bytes_trim(&part[eq + 1..part.len()]);
                    let vs = bytes_slice_to_utf8_string(val)?;
                    if bytes_eq(k, b"lowerdir") {
                        lower_opt = Some(vs);
                    } else if bytes_eq(k, b"upperdir") {
                        upper_opt = Some(vs);
                    } else if bytes_eq(k, b"workdir") {
                        work_opt = Some(vs);
                    }
                }
            }
        }
        if comma < ob.len() {
            pos = comma + 1;
        } else {
            pos = comma;
        }
    }
    let mut lowers: Vec<Layer> = Vec::new();
    let mut data_lowers: Vec<Layer> = Vec::new();
    let mut ei: usize = 0;
    while ei < extra_lowers.len()
        invariant 0 <= ei <= extra_lowers@.len(),
        decreases extra_lowers@.len() - ei,
    {
        let loc = extra_lowers[ei];
        let a = v.stat(loc)?;
        if !vfs::is_dir(a.mode) {
            return Err(ENOTDIR);
        }
        lowers.push(Layer { fs: v.fs_handle(loc), root: loc.ino });
        ei += 1;
    }
    let mut di: usize = 0;
    while di < extra_data.len()
        invariant 0 <= di <= extra_data@.len(),
        decreases extra_data@.len() - di,
    {
        let loc = extra_data[di];
        let a = v.stat(loc)?;
        if !vfs::is_dir(a.mode) {
            return Err(ENOTDIR);
        }
        data_lowers.push(Layer { fs: v.fs_handle(loc), root: loc.ino });
        di += 1;
    }
    if let Some(lower_str) = lower_opt {
        let lb = lower_str.as_str().as_bytes();
        let mut dcolon: Option<usize> = None;
        let mut s: usize = 0;
        while lb.len() >= 2 && s < lb.len() - 1
            invariant 0 <= s <= lb@.len(), dcolon.is_some() ==> dcolon.unwrap() + 1 < lb@.len(),
            decreases lb@.len() - s,
        {
            if lb[s] == b':' && lb[s + 1] == b':' {
                dcolon = Some(s);
                break;
            }
            s += 1;
        }
        match dcolon {
            Some(dc) => {
                split_colon_layers(v, cwd, &lb[..dc], &mut lowers)?;
                if lb.len() >= 2 && dc <= lb.len() - 2 {
                    split_colon_layers(v, cwd, &lb[dc + 2..], &mut data_lowers)?;
                }
            }
            None => {
                split_colon_layers(v, cwd, lb, &mut lowers)?;
            }
        }
    }
    if lowers.is_empty() {
        return Err(EINVAL);
    }

    let (upper, workdir) = match (upper_loc_opt, work_loc_opt, upper_opt, work_opt) {
        (Some(uloc), Some(wloc), _, _) => {
            let ua = v.stat(uloc)?;
            if !vfs::is_dir(ua.mode) { return Err(ENOTDIR); }
            let wa = v.stat(wloc)?;
            if !vfs::is_dir(wa.mode) { return Err(ENOTDIR); }
            let ufs = v.fs_handle(uloc);
            let wfs = v.fs_handle(wloc);
            if ufs.sb_id() != wfs.sb_id() || uloc.ino == wloc.ino { return Err(EINVAL); }
            (Some(Layer { fs: ufs, root: uloc.ino }), Some(Layer { fs: wfs, root: wloc.ino }))
        }
        (None, None, Some(up), Some(wk)) => {
            let uloc = v.resolve(cwd, up.as_str(), true)?;
            let ua = v.stat(uloc)?;
            if !vfs::is_dir(ua.mode) { return Err(ENOTDIR); }
            let wloc = v.resolve(cwd, wk.as_str(), true)?;
            let wa = v.stat(wloc)?;
            if !vfs::is_dir(wa.mode) { return Err(ENOTDIR); }
            let ufs = v.fs_handle(uloc);
            let wfs = v.fs_handle(wloc);
            if ufs.sb_id() != wfs.sb_id() || uloc.ino == wloc.ino { return Err(EINVAL); }
            (Some(Layer { fs: ufs, root: uloc.ino }), Some(Layer { fs: wfs, root: wloc.ino }))
        }
        (None, None, None, None) => (None, None),
        _ => return Err(EINVAL),
    };

    let mut nodes: BTreeMap<Ino, OvlNode> = BTreeMap::new();
    nodes.insert(1, OvlNode {
        path: Vec::new(),
        opaque: false,
        open_refs: 0,
        pinned_upper: None,
        unlinked_upper: None,
    });
    let mut path_to_ino: BTreeMap<Vec<String>, Ino> = BTreeMap::new();
    path_to_ino.insert(Vec::new(), 1);
    Ok(Arc::new(OverlayFs {
        sb_id: alloc_sb_id(),
        upper,
        workdir,
        lowers,
        data_lowers,
        config,
        work_seq: AtomicU64Cell::new(1),
        state: Mutex::new(&OVL_CLASS, OvlState { next_ino: 2, nodes, path_to_ino }),
    }))
}

impl OverlayFs {
    fn intern_path(&self, st: &mut OvlState, path: Vec<String>, opaque: bool) -> Ino {
        if let Some(&ino) = st.path_to_ino.get(&path) {
            if opaque {
                if let Some(n) = st.nodes.get_mut(&ino) {
                    n.opaque = true;
                }
            }
            return ino;
        }
        let nxt = if st.next_ino < 2 { 2 } else { st.next_ino };
        let (ino, next) = match alloc_ovl_ino(nxt) {
            Ok(v) => v,
            Err(_) => (st.next_ino, st.next_ino.saturating_add(1)),
        };
        st.next_ino = next;
        st.path_to_ino.insert(clone_path_range(path.as_slice(), 0, path.len()), ino);
        st.nodes.insert(ino, OvlNode {
            path,
            opaque,
            open_refs: 0,
            pinned_upper: None,
            unlinked_upper: None,
        });
        ino
    }

    fn ensure_upper_dir(&self, up: &Layer, parts: &[String]) -> Result<Ino, i32> {
        let mut cur = up.root;
        let mut i: usize = 0;
        while i < parts.len()
            invariant
                0 <= i <= parts@.len(),
            decreases parts@.len() - i,
        {
            let name = parts[i].as_str();
            if let Ok(child) = up.fs.lookup(cur, name) {
                let a = up.fs.getattr(child)?;
                if is_whiteout_attr(a.mode, a.rdev) {
                    let _ = up.fs.unlink(cur, name);
                    cur = up.fs.mkdir(cur, name, S_IFDIR | 0o755)?;
                    let _ = up.fs.fs_ctl(
                        cur,
                        FsOp::SetXattr { name: "trusted.overlay.opaque", val: b"y", flags: 0 },
                    );
                } else {
                    cur = child;
                }
            } else {
                let mut mode: u32 = 0o755;
                let pfx = clone_prefix(parts, i + 1);
                let mut li: usize = 0;
                while li < self.lowers.len()
                    invariant
                        0 <= li <= self.lowers@.len(),
                    decreases self.lowers@.len() - li,
                {
                    let l = &self.lowers[li];
                    if let Ok(ino) = resolve_in_layer(l, pfx.as_slice()) {
                        if let Ok(a) = l.fs.getattr(ino) {
                            mode = a.mode & 0o7777;
                            break;
                        }
                    }
                    li += 1;
                }
                cur = up.fs.mkdir(cur, name, S_IFDIR | mode)?;
            }
            i += 1;
        }
        Ok(cur)
    }

    fn find_lower(&self, parts: &[String], opaque_stop: bool) -> Option<(&Layer, Ino, Attr)> {
        if opaque_stop {
            return None;
        }
        let mut i: usize = 0;
        while i < self.lowers.len()
            invariant
                0 <= i <= self.lowers@.len(),
            decreases self.lowers@.len() - i,
        {
            let l = &self.lowers[i];
            if let Ok(ino) = resolve_in_layer(l, parts) {
                if let Ok(attr) = l.fs.getattr(ino) {
                    if !is_whiteout_attr(attr.mode, attr.rdev) {
                        return Some((l, ino, attr));
                    }
                    return None;
                }
            }
            i += 1;
        }
        None
    }

    /// Resolve a path in upper or first matching lower; returns (is_upper, fs, backing_ino, attr).
    fn resolve_backing(&self, parts: &[String]) -> Result<(bool, FsHandle, Ino, Attr), i32> {
        let mut upper_slot = LayerSlot::Absent;
        let mut upper_attr: Option<Attr> = None;
        let mut ancestor_whiteout = false;
        let mut ancestor_opaque = false;
        if let Some(up) = &self.upper {
            if let Ok(uino) = resolve_in_layer(up, parts) {
                let a = up.fs.getattr(uino)?;
                if is_whiteout_attr(a.mode, a.rdev) {
                    upper_slot = LayerSlot::Whiteout;
                } else {
                    upper_slot = LayerSlot::Present(uino);
                    upper_attr = Some(a);
                }
            } else {
                let mut i: usize = 0;
                while i < parts.len()
                    invariant
                        0 <= i <= parts@.len(),
                    decreases parts@.len() - i,
                {
                    let pfx_len = i + 1;
                    let pfx = clone_prefix(parts, pfx_len);
                    if let Ok(uino) = resolve_in_layer(up, pfx.as_slice()) {
                        if let Ok(a) = up.fs.getattr(uino) {
                            if is_whiteout_attr(a.mode, a.rdev) {
                                ancestor_whiteout = true;
                                break;
                            }
                        }
                        if pfx_len < parts.len() {
                            if let Ok(FsOpReply::Bytes(b)) =
                                up.fs.fs_ctl(uino, FsOp::GetXattr("trusted.overlay.opaque"))
                            {
                                if is_ovl_opaque_value(b.as_slice()) {
                                    ancestor_opaque = true;
                                    break;
                                }
                            }
                        }
                    }
                    i += 1;
                }
            }
        }
        let mut lower_slots: Vec<LayerSlot> = Vec::with_capacity(self.lowers.len());
        let mut lower_attrs: Vec<Option<Attr>> = Vec::with_capacity(self.lowers.len());
        let mut li: usize = 0;
        while li < self.lowers.len()
            invariant
                0 <= li <= self.lowers@.len(),
            decreases self.lowers@.len() - li,
        {
            let l = &self.lowers[li];
            let mut pushed = false;
            if let Ok(ino) = resolve_in_layer(l, parts) {
                if let Ok(attr) = l.fs.getattr(ino) {
                    if is_whiteout_attr(attr.mode, attr.rdev) {
                        lower_slots.push(LayerSlot::Whiteout);
                        lower_attrs.push(None);
                    } else {
                        lower_slots.push(LayerSlot::Present(ino));
                        lower_attrs.push(Some(attr));
                    }
                    pushed = true;
                }
            }
            if !pushed {
                lower_slots.push(LayerSlot::Absent);
                lower_attrs.push(None);
            }
            li += 1;
        }
        match resolve_layer_precedence(
            upper_slot,
            ancestor_whiteout,
            ancestor_opaque,
            lower_slots.as_slice(),
        ) {
            ResolveOutcome::FromUpper(uino) => {
                let up = match &self.upper {
                    Some(u) => u,
                    None => return Err(ENOENT),
                };
                let a = match upper_attr {
                    Some(attr) => attr,
                    None => return Err(ENOENT),
                };
                Ok((true, up.fs.clone_ref(), uino, a))
            }
            ResolveOutcome::FromLower(idx, lino) => {
                if idx >= self.lowers.len() || idx >= lower_attrs.len() {
                    return Err(ENOENT);
                }
                let l = &self.lowers[idx];
                let la = match lower_attrs[idx] {
                    Some(attr) => attr,
                    None => return Err(ENOENT),
                };
                Ok((false, l.fs.clone_ref(), lino, la))
            }
            ResolveOutcome::NotFound => Err(ENOENT),
        }
    }

    fn copy_up(&self, parts: &[String]) -> Result<(FsHandle, Ino), i32> {
        let upper_slot = if let Some(up) = &self.upper {
            if parts.is_empty() {
                LayerSlot::Present(up.root)
            } else if let Ok(uino) = resolve_in_layer(up, parts) {
                let a = up.fs.getattr(uino)?;
                if is_whiteout_attr(a.mode, a.rdev) {
                    LayerSlot::Whiteout
                } else {
                    LayerSlot::Present(uino)
                }
            } else {
                LayerSlot::Absent
            }
        } else {
            LayerSlot::Absent
        };
        if let Some(existing_ino) = copy_up_needs_copy(self.upper.is_some(), upper_slot)? {
            let up = match &self.upper {
                Some(u) => u,
                None => return Err(EROFS),
            };
            return Ok((up.fs.clone_ref(), existing_ino));
        }
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let wk = match &self.workdir {
            Some(w) => w,
            None => return Err(EROFS),
        };
        if parts.is_empty() {
            return Err(ENOENT);
        }
        let (low, lino, la) = match self.find_lower(parts, false) {
            Some(v) => v,
            None => return Err(ENOENT),
        };
        let (read_fs, read_ino, read_size) = if la.mode & S_IFMT == S_IFREG {
            match Self::resolve_data_lower_redirect(&low.fs, lino, &self.data_lowers)? {
                Some((dl_fs, dl_ino)) => {
                    Self::verify_ovl_verity_digest(&low.fs, lino, &dl_fs, dl_ino, self.config.verity)?;
                    let da = dl_fs.getattr(dl_ino)?;
                    (dl_fs, dl_ino, da.size)
                }
                None => {
                    if self.config.verity != vfs::OVL_VERITY_OFF {
                        Self::check_lower_metacopy_verity(&low.fs, lino)?;
                    }
                    (low.fs.clone_ref(), lino, la.size)
                }
            }
        } else {
            (low.fs.clone_ref(), lino, la.size)
        };
        let la_ext = match low.fs.fs_ctl(lino, FsOp::GetAttrExt) {
            Ok(FsOpReply::Attr(ae)) => ae,
            _ => AttrExt {
                attr: la,
                atime_ns: 0,
                mtime_ns: 0,
                ctime_ns: 0,
                btime: 0,
                btime_ns: 0,
            },
        };
        let is_directory = vfs::is_dir(la.mode);
        let seq = self.work_seq.fetch_add(1);
        let mut tmp_name = String::from("#ovl_");
        push_dec_u64(&mut tmp_name, seq);

        let tmp_ino = match la.mode & S_IFMT {
            S_IFDIR => up.fs.mkdir(wk.root, tmp_name.as_str(), la.mode & 0o7777)?,
            S_IFLNK => {
                let target = low.fs.readlink(lino)?;
                up.fs.symlink(wk.root, tmp_name.as_str(), target.as_str())?
            }
            S_IFREG => {
                let ni = up.fs.create(wk.root, tmp_name.as_str(), la.mode, 0)?;
                let mut off = 0u64;
                let mut buf = vec_zeroed(OVL_COPY_UP_BUF_SIZE);
                while off < read_size
                    invariant
                        off <= read_size,
                        buf@.len() == OVL_COPY_UP_BUF_SIZE,
                    decreases read_size - off,
                {
                    let req = copy_up_chunk_bounds(off, read_size, buf.len());
                    if req == 0 || req > buf.len() {
                        break;
                    }
                    let n = match read_fs.read(read_ino, off, &mut buf.as_mut_slice()[0..req]) {
                        Ok(n) => n,
                        Err(e) => {
                            let _ = up.fs.unlink(wk.root, tmp_name.as_str());
                            return Err(e);
                        }
                    };
                    if n == 0 {
                        break;
                    }
                    let (take, next_off) = match copy_up_advance(off, n, req) {
                        Ok(v) => v,
                        Err(e) => {
                            let _ = up.fs.unlink(wk.root, tmp_name.as_str());
                            return Err(e);
                        }
                    };
                    if take > buf.len() {
                        let _ = up.fs.unlink(wk.root, tmp_name.as_str());
                        return Err(EIO);
                    }
                    let mut done = 0usize;
                    while done < take
                        invariant
                            0 <= done <= take <= buf@.len(),
                            (off as int) + (take as int) <= u64::MAX,
                        decreases take - done,
                    {
                        match up.fs.write(ni, off + done as u64, &buf.as_slice()[done..take]) {
                            Ok(0) => {
                                let _ = up.fs.unlink(wk.root, tmp_name.as_str());
                                return Err(ENOSPC);
                            }
                            Ok(w) => {
                                if w > take - done {
                                    done = take;
                                } else {
                                    done += w;
                                }
                            }
                            Err(e) => {
                                let _ = up.fs.unlink(wk.root, tmp_name.as_str());
                                return Err(e);
                            }
                        }
                    }
                    off = next_off;
                }
                ni
            }
            _ => up.fs.create(wk.root, tmp_name.as_str(), la.mode, la.rdev)?,
        };

        let capped_atime_ns = if la_ext.atime_ns > 999_999_999 {
            999_999_999
        } else {
            la_ext.atime_ns
        };
        let capped_mtime_ns = if la_ext.mtime_ns > 999_999_999 {
            999_999_999
        } else {
            la_ext.mtime_ns
        };
        let meta_res = up.fs.fs_ctl(
            tmp_ino,
            FsOp::SetAttrExt(SetAttrExt {
                base: SetAttr {
                    mode: if (la.mode & S_IFMT) == S_IFLNK {
                        None
                    } else {
                        Some(la.mode & 0o7777)
                    },
                    uid: Some(la.uid),
                    gid: Some(la.gid),
                    atime: Some(la.atime),
                    mtime: Some(la.mtime),
                    size: None,
                },
                atime_ns: Some(capped_atime_ns),
                mtime_ns: Some(capped_mtime_ns),
            }),
        );
        if let Err(e) = meta_res {
            let _ = if is_directory {
                up.fs.rmdir(wk.root, tmp_name.as_str())
            } else {
                up.fs.unlink(wk.root, tmp_name.as_str())
            };
            return Err(e);
        }

        if let Ok(FsOpReply::Names(xnames)) = low.fs.fs_ctl(lino, FsOp::ListXattr) {
            let mut xi: usize = 0;
            while xi < xnames.len()
                invariant
                    0 <= xi <= xnames@.len(),
                decreases xnames@.len() - xi,
            {
                let xn = xnames[xi].as_str();
                xi += 1;
                if is_ovl_private_xattr(xn) {
                    continue;
                }
                if let Ok(FsOpReply::Bytes(val)) = low.fs.fs_ctl(lino, FsOp::GetXattr(xn)) {
                    match up.fs.fs_ctl(
                        tmp_ino,
                        FsOp::SetXattr { name: xn, val: val.as_slice(), flags: 0 },
                    ) {
                        Ok(_) | Err(EOPNOTSUPP) => {}
                        Err(e) => {
                            let _ = if is_directory {
                                up.fs.rmdir(wk.root, tmp_name.as_str())
                            } else {
                                up.fs.unlink(wk.root, tmp_name.as_str())
                            };
                            return Err(e);
                        }
                    }
                }
            }
        }
        if let Ok(FsOpReply::U32(fl)) = low.fs.fs_ctl(lino, FsOp::GetIflags) {
            if fl != 0 {
                let _ = up.fs.fs_ctl(tmp_ino, FsOp::SetIflags(fl));
            }
        }

        let parent_parts = clone_prefix(parts, parts.len() - 1);
        let parent_ino = match self.ensure_upper_dir(up, parent_parts.as_slice()) {
            Ok(p) => p,
            Err(e) => {
                let _ = if is_directory {
                    up.fs.rmdir(wk.root, tmp_name.as_str())
                } else {
                    up.fs.unlink(wk.root, tmp_name.as_str())
                };
                return Err(e);
            }
        };
        let name = parts[parts.len() - 1].as_str();
        if let Ok(c) = up.fs.lookup(parent_ino, name) {
            if let Ok(ca) = up.fs.getattr(c) {
                if is_whiteout_attr(ca.mode, ca.rdev) {
                    let _ = up.fs.unlink(parent_ino, name);
                }
            }
        }
        if let Err(e) = up.fs.rename(wk.root, tmp_name.as_str(), parent_ino, name) {
            let _ = if is_directory {
                up.fs.rmdir(wk.root, tmp_name.as_str())
            } else {
                up.fs.unlink(wk.root, tmp_name.as_str())
            };
            return Err(e);
        }
        let final_ino = match up.fs.lookup(parent_ino, name) {
            Ok(i) => i,
            Err(_) => tmp_ino,
        };
        Ok((up.fs.clone_ref(), final_ino))
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn copy_up_subtree(&self, st: &OvlState, up: &Layer, root_path: &[String]) -> Result<(), i32> {
        let mut work: Vec<Vec<String>> = Vec::new();
        work.push(clone_path_range(root_path, 0, root_path.len()));
        while let Some(cur_path) = work.pop() {
            if self.has_lower_ancestors_opaque(st, cur_path.as_slice()) {
                continue;
            }
            let mut up_seen: BTreeSet<String> = BTreeSet::new();
            let mut whiteouts: BTreeSet<String> = BTreeSet::new();
            if let Ok(udir) = resolve_in_layer(up, cur_path.as_slice()) {
                if let Ok(ents) = up.fs.readdir(udir) {
                    let mut ei: usize = 0;
                    while ei < ents.len()
                        invariant
                            0 <= ei <= ents@.len(),
                    {
                        let e_ino = ents[ei].ino;
                        let e_name = ents[ei].name.clone();
                        ei += 1;
                        if is_dot_or_dotdot(e_name.as_str()) {
                            continue;
                        }
                        if let Ok(ua) = up.fs.getattr(e_ino) {
                            if is_whiteout_attr(ua.mode, ua.rdev) {
                                whiteouts.insert(e_name);
                                continue;
                            }
                            up_seen.insert(e_name.clone());
                            if vfs::is_dir(ua.mode) {
                                let mut cp = clone_path_range(cur_path.as_slice(), 0, cur_path.len());
                                cp.push(e_name);
                                work.push(cp);
                            }
                        }
                    }
                }
            }
            let mut li: usize = 0;
            while li < self.lowers.len()
                invariant
                    0 <= li <= self.lowers@.len(),
            {
                let l = &self.lowers[li];
                li += 1;
                if let Ok(lino) = resolve_in_layer(l, cur_path.as_slice()) {
                    if let Ok(ents) = l.fs.readdir(lino) {
                        let mut ei: usize = 0;
                        while ei < ents.len()
                            invariant
                                0 <= ei <= ents@.len(),
                        {
                            let e_ino = ents[ei].ino;
                            let e_name = ents[ei].name.clone();
                            ei += 1;
                            if is_dot_or_dotdot(e_name.as_str()) {
                                continue;
                            }
                            let seen_or_wh = up_seen.contains(&e_name) || whiteouts.contains(&e_name);
                            let is_wh = match l.fs.getattr(e_ino) {
                                Ok(la) => is_whiteout_attr(la.mode, la.rdev),
                                Err(_) => false,
                            };
                            if is_wh {
                                whiteouts.insert(e_name);
                                continue;
                            }
                            if !readdir_should_emit_lower(seen_or_wh, is_wh, false) {
                                continue;
                            }
                            up_seen.insert(e_name.clone());
                            let mut cp = clone_path_range(cur_path.as_slice(), 0, cur_path.len());
                            cp.push(e_name);
                            let (_, cino) = self.copy_up(cp.as_slice())?;
                            let c_is_dir = match up.fs.getattr(cino) {
                                Ok(ca) => vfs::is_dir(ca.mode),
                                Err(_) => false,
                            };
                            if c_is_dir {
                                work.push(cp);
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn has_lower_ancestors_opaque(&self, st: &OvlState, parts: &[String]) -> bool {
        let mut len: usize = 0;
        loop
            invariant
                0 <= len <= parts@.len(),
            decreases parts@.len() - len,
        {
            let pfx = clone_prefix(parts, len);
            if let Some(&ino) = st.path_to_ino.get(&pfx) {
                let is_opq = match st.nodes.get(&ino) {
                    Some(n) => n.opaque,
                    None => false,
                };
                if is_opq {
                    return true;
                }
            }
            if let Some(up) = &self.upper {
                if let Ok(uino) = resolve_in_layer(up, pfx.as_slice()) {
                    if let Ok(FsOpReply::Bytes(b)) =
                        up.fs.fs_ctl(uino, FsOp::GetXattr("trusted.overlay.opaque"))
                    {
                        if is_ovl_opaque_value(b.as_slice()) {
                            return true;
                        }
                    }
                }
            }
            if len == parts.len() {
                break;
            }
            len += 1;
        }
        false
    }

    fn resolve_data_lower_redirect(
        meta_fs: &FsHandle,
        meta_ino: Ino,
        data_lowers: &[Layer],
    ) -> vfs::Result<Option<(FsHandle, Ino)>> {
        if data_lowers.is_empty() {
            return Ok(None);
        }
        let rb = match meta_fs.fs_ctl(meta_ino, FsOp::GetXattr("trusted.overlay.redirect")) {
            Ok(FsOpReply::Bytes(b)) => b,
            Ok(_) => return Err(EIO),
            Err(e) if e == ENODATA || e == EOPNOTSUPP => return Ok(None),
            Err(_) => return Err(EIO),
        };
        let rstr_bytes = rb.as_slice();
        let mut parts: Vec<String> = Vec::new();
        let mut p0: usize = 0;
        while p0 < rstr_bytes.len()
            invariant p0 <= rstr_bytes@.len(),
            decreases rstr_bytes@.len() - p0,
        {
            if rstr_bytes[p0] == 0 || rstr_bytes[p0] == b'/' {
                p0 += 1;
                continue;
            }
            let mut p1 = p0;
            while p1 < rstr_bytes.len() && rstr_bytes[p1] != b'/' && rstr_bytes[p1] != 0
                invariant p0 <= p1 <= rstr_bytes@.len(),
                decreases rstr_bytes@.len() - p1,
            {
                p1 += 1;
            }
            if p1 > p0 {
                let comp = bytes_slice_to_utf8_string(&rstr_bytes[p0..p1])?;
                parts.push(comp);
            }
            p0 = p1;
        }
        if parts.is_empty() {
            return Err(EIO);
        }
        let mut di: usize = 0;
        while di < data_lowers.len()
            invariant 0 <= di <= data_lowers@.len(),
            decreases data_lowers@.len() - di,
        {
            let dl = &data_lowers[di];
            if let Ok(dino) = resolve_in_layer(dl, parts.as_slice()) {
                return Ok(Some((dl.fs.clone_ref(), dino)));
            }
            di += 1;
        }
        Err(ENOENT)
    }

    fn verify_ovl_verity_digest(
        meta_fs: &FsHandle,
        meta_ino: Ino,
        data_fs: &FsHandle,
        data_ino: Ino,
        verity_mode: u8,
    ) -> vfs::Result<()> {
        if verity_mode == vfs::OVL_VERITY_OFF {
            return Ok(());
        }
        let vb = match meta_fs.fs_ctl(meta_ino, FsOp::GetXattr("trusted.overlay.verity")) {
            Ok(FsOpReply::Bytes(v)) => v,
            Ok(_) => return Err(EIO),
            Err(e) => {
                if verity_mode == vfs::OVL_VERITY_REQUIRE || (e != ENODATA && e != EOPNOTSUPP) {
                    return Err(EIO);
                }
                return Ok(());
            }
        };
        let mut expected = [0u8; 32];
        if vb.len() == 36 {
            vfs::vops::slice_copy(&mut expected, &vb.as_slice()[4..36]);
        } else if vb.len() == 32 {
            vfs::vops::slice_copy(&mut expected, vb.as_slice());
        } else {
            return Err(EIO);
        }
        let da = match data_fs.getattr(data_ino) {
            Ok(a) => a,
            Err(_) => return Err(EIO),
        };
        if da.size > 128u64 * 1024u64 * 1024u64 {
            return Err(EIO);
        }
        let sz = da.size as usize;
        let mut fdata: Vec<u8> = Vec::new();
        if sz > 0 && fdata.try_reserve_exact(sz).is_err() {
            return Err(EIO);
        }
        let mut zi: usize = 0;
        while zi < sz
            invariant 0 <= zi <= sz, fdata@.len() == zi,
            decreases sz - zi,
        {
            fdata.push(0u8);
            zi += 1;
        }
        let mut got: usize = 0;
        while got < sz
            invariant 0 <= got <= sz, fdata@.len() == sz,
            decreases sz - got,
        {
            let gn = match data_fs.read(data_ino, got as u64, &mut fdata.as_mut_slice()[got..sz]) {
                Ok(n) => n,
                Err(_) => return Err(EIO),
            };
            if gn == 0 || gn > sz - got {
                return Err(EIO);
            }
            got += gn;
        }
        let (root_h, _) = match crate::verity::fsverity_compute_merkle_sha256(fdata.as_slice(), 4096, &[]) {
            Ok(v) => v,
            Err(_) => return Err(EIO),
        };
        let (_, got_digest) = crate::verity::fsverity_build_descriptor_and_digest(sz as u64, 12, root_h, &[]);
        if !crate::verity::bytes_eq_32(&got_digest, &expected) {
            return Err(EIO);
        }
        Ok(())
    }

    fn check_lower_metacopy_verity(meta_fs: &FsHandle, meta_ino: Ino) -> vfs::Result<()> {
        match meta_fs.fs_ctl(meta_ino, FsOp::GetXattr("trusted.overlay.metacopy")) {
            Ok(_) => return Err(EIO),
            Err(e) if e == ENODATA || e == EOPNOTSUPP => {}
            Err(_) => return Err(EIO),
        }
        Self::verify_ovl_verity_digest(meta_fs, meta_ino, meta_fs, meta_ino, vfs::OVL_VERITY_ON)
    }
}

impl FileSystem for OverlayFs {
    fn name(&self) -> &'static str { "overlay" }
    fn root(&self) -> Ino { 1 }
    fn sb_id(&self) -> usize { self.sb_id }

    fn lookup(&self, dir: Ino, name: &str) -> vfs::Result<Ino> {
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        if bytes_eq(name.as_bytes(), b".") {
            return Ok(dir);
        }
        if bytes_eq(name.as_bytes(), b"..") {
            if node.path.is_empty() {
                return Ok(1);
            }
            let parent_path = clone_prefix(node.path.as_slice(), node.path.len() - 1);
            return Ok(self.intern_path(st, parent_path, false));
        }
        let mut child_path = clone_path_range(node.path.as_slice(), 0, node.path.len());
        child_path.push(String::from(name));

        if let Some(up) = &self.upper {
            if let Ok(uino) = resolve_in_layer(up, child_path.as_slice()) {
                let a = up.fs.getattr(uino)?;
                if is_whiteout_attr(a.mode, a.rdev) {
                    return Err(ENOENT);
                }
                let opaque = match up.fs.fs_ctl(uino, FsOp::GetXattr("trusted.overlay.opaque")) {
                    Ok(FsOpReply::Bytes(b)) => is_ovl_opaque_value(b.as_slice()),
                    _ => false,
                };
                return Ok(self.intern_path(st, child_path, opaque));
            }
        }
        if node.opaque || self.has_lower_ancestors_opaque(st, node.path.as_slice()) {
            return Err(ENOENT);
        }
        if self.find_lower(child_path.as_slice(), false).is_some() {
            return Ok(self.intern_path(st, child_path, false));
        }
        Err(ENOENT)
    }

    fn getattr(&self, ino: Ino) -> vfs::Result<Attr> {
        let (path, unlinked_u) = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => (clone_path_range(n.path.as_slice(), 0, n.path.len()), n.unlinked_upper),
                None => return Err(ENOENT),
            }
        };
        if let (Some(uino), Some(up)) = (unlinked_u, &self.upper) {
            let mut a = up.fs.getattr(uino)?;
            a.ino = ino;
            return Ok(a);
        }
        let (_, _, _, mut a) = self.resolve_backing(path.as_slice())?;
        a.ino = ino;
        Ok(a)
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> {
        let (path, unlinked_u) = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => (clone_path_range(n.path.as_slice(), 0, n.path.len()), n.unlinked_upper),
                None => return Err(ENOENT),
            }
        };
        if let (Some(uino), Some(up)) = (unlinked_u, &self.upper) {
            return up.fs.read(uino, off, buf);
        }
        let (is_upper, fs, bino, _) = self.resolve_backing(path.as_slice())?;
        if !is_upper {
            if let Some((dl_fs, dl_ino)) = Self::resolve_data_lower_redirect(&fs, bino, &self.data_lowers)? {
                Self::verify_ovl_verity_digest(&fs, bino, &dl_fs, dl_ino, self.config.verity)?;
                return dl_fs.read(dl_ino, off, buf);
            }
            if self.config.verity != vfs::OVL_VERITY_OFF {
                Self::check_lower_metacopy_verity(&fs, bino)?;
            }
        }
        fs.read(bino, off, buf)
    }

    fn write(&self, ino: Ino, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let (path, unlinked_u) = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => (clone_path_range(n.path.as_slice(), 0, n.path.len()), n.unlinked_upper),
                None => return Err(ENOENT),
            }
        };
        if let (Some(uino), Some(up)) = (unlinked_u, &self.upper) {
            return up.fs.write(uino, off, buf);
        }
        let (fs, uino) = self.copy_up(path.as_slice())?;
        fs.write(uino, off, buf)
    }

    fn readdir(&self, dir: Ino) -> vfs::Result<Vec<DirEntry>> {
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let parent_ino = if node.path.is_empty() {
            1
        } else {
            let pp = clone_prefix(node.path.as_slice(), node.path.len() - 1);
            self.intern_path(st, pp, false)
        };
        let mut out: Vec<DirEntry> = Vec::new();
        out.push(DirEntry { ino: dir, name: String::from("."), dtype: vfs::dtype_of(S_IFDIR) });
        out.push(DirEntry { ino: parent_ino, name: String::from(".."), dtype: vfs::dtype_of(S_IFDIR) });
        let mut seen: BTreeSet<String> = BTreeSet::new();
        let mut whiteouts: BTreeSet<String> = BTreeSet::new();

        if let Some(up) = &self.upper {
            if let Ok(uino) = resolve_in_layer(up, node.path.as_slice()) {
                if let Ok(ents) = up.fs.readdir(uino) {
                    let mut ei: usize = 0;
                    while ei < ents.len()
                        invariant
                            0 <= ei <= ents@.len(),
                        decreases ents@.len() - ei,
                    {
                        let e_ino = ents[ei].ino;
                        let e_dtype = ents[ei].dtype;
                        let e_name = ents[ei].name.clone();
                        ei += 1;
                        if is_dot_or_dotdot(e_name.as_str()) {
                            continue;
                        }
                        if let Ok(ua) = up.fs.getattr(e_ino) {
                            if is_whiteout_attr(ua.mode, ua.rdev) {
                                whiteouts.insert(e_name);
                                continue;
                            }
                        }
                        seen.insert(e_name.clone());
                        let mut cp = clone_path_range(node.path.as_slice(), 0, node.path.len());
                        cp.push(e_name.clone());
                        let opaque = match up.fs.fs_ctl(e_ino, FsOp::GetXattr("trusted.overlay.opaque")) {
                            Ok(FsOpReply::Bytes(b)) => is_ovl_opaque_value(b.as_slice()),
                            _ => false,
                        };
                        let cino = self.intern_path(st, cp, opaque);
                        out.push(DirEntry { ino: cino, name: e_name, dtype: e_dtype });
                    }
                }
            }
        }

        if !node.opaque && !self.has_lower_ancestors_opaque(st, node.path.as_slice()) {
            let mut li: usize = 0;
            while li < self.lowers.len()
                invariant
                    0 <= li <= self.lowers@.len(),
                decreases self.lowers@.len() - li,
            {
                let l = &self.lowers[li];
                li += 1;
                if let Ok(lino) = resolve_in_layer(l, node.path.as_slice()) {
                    if let Ok(ents) = l.fs.readdir(lino) {
                        let mut ei: usize = 0;
                        while ei < ents.len()
                            invariant
                                0 <= ei <= ents@.len(),
                            decreases ents@.len() - ei,
                        {
                            let e_ino = ents[ei].ino;
                            let e_dtype = ents[ei].dtype;
                            let e_name = ents[ei].name.clone();
                            ei += 1;
                            if is_dot_or_dotdot(e_name.as_str()) {
                                continue;
                            }
                            let seen_or_wh = seen.contains(&e_name) || whiteouts.contains(&e_name);
                            let is_wh = match l.fs.getattr(e_ino) {
                                Ok(la) => is_whiteout_attr(la.mode, la.rdev),
                                Err(_) => false,
                            };
                            if is_wh {
                                whiteouts.insert(e_name);
                                continue;
                            }
                            if !readdir_should_emit_lower(seen_or_wh, is_wh, false) {
                                continue;
                            }
                            seen.insert(e_name.clone());
                            let mut cp = clone_path_range(node.path.as_slice(), 0, node.path.len());
                            cp.push(e_name.clone());
                            let cino = self.intern_path(st, cp, false);
                            out.push(DirEntry { ino: cino, name: e_name, dtype: e_dtype });
                        }
                    }
                }
            }
        }
        Ok(out)
    }

    fn create(&self, dir: Ino, name: &str, mode: u32, rdev: u32) -> vfs::Result<Ino> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let parent_ino = self.ensure_upper_dir(up, node.path.as_slice())?;
        if let Ok(c) = up.fs.lookup(parent_ino, name) {
            let wh = match up.fs.getattr(c) {
                Ok(a) => is_whiteout_attr(a.mode, a.rdev),
                Err(_) => false,
            };
            if wh {
                let _ = up.fs.unlink(parent_ino, name);
            }
        }
        let _ = up.fs.create(parent_ino, name, mode, rdev)?;
        let mut cp = node.path;
        cp.push(String::from(name));
        Ok(self.intern_path(st, cp, false))
    }

    fn mkdir(&self, dir: Ino, name: &str, mode: u32) -> vfs::Result<Ino> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let mut cp = clone_path_range(node.path.as_slice(), 0, node.path.len());
        cp.push(String::from(name));
        let mut opaque = false;
        let parent_ino = self.ensure_upper_dir(up, node.path.as_slice())?;
        if let Ok(existing) = up.fs.lookup(parent_ino, name) {
            if let Ok(a) = up.fs.getattr(existing) {
                if is_whiteout_attr(a.mode, a.rdev) {
                    let _ = up.fs.unlink(parent_ino, name);
                    opaque = true;
                }
            }
        }
        let new_ino = up.fs.mkdir(parent_ino, name, mode)?;
        if opaque {
            let _ = up.fs.fs_ctl(
                new_ino,
                FsOp::SetXattr { name: "trusted.overlay.opaque", val: b"y", flags: 0 },
            );
        }
        Ok(self.intern_path(st, cp, opaque))
    }

    fn unlink(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let mut cp = clone_path_range(node.path.as_slice(), 0, node.path.len());
        cp.push(String::from(name));
        let mut unlinked_uino: Option<Ino> = None;
        let in_upper = if let Ok(up_dir) = resolve_in_layer(up, node.path.as_slice()) {
            if let Ok(uino) = up.fs.lookup(up_dir, name) {
                let a = up.fs.getattr(uino)?;
                if is_whiteout_attr(a.mode, a.rdev) {
                    return Err(ENOENT);
                }
                up.fs.unlink(up_dir, name)?;
                unlinked_uino = Some(uino);
                true
            } else {
                false
            }
        } else {
            false
        };
        let in_lower = !node.opaque
            && !self.has_lower_ancestors_opaque(st, node.path.as_slice())
            && self.find_lower(cp.as_slice(), false).is_some();
        if !in_upper && !in_lower {
            return Err(ENOENT);
        }
        if in_lower {
            let up_dir = self.ensure_upper_dir(up, node.path.as_slice())?;
            let _ = up.fs.create(up_dir, name, S_IFCHR | 0o000, 0)?;
        }
        if let Some(ino) = st.path_to_ino.remove(&cp) {
            let keep_open = match st.nodes.get(&ino) {
                Some(n) => n.open_refs > 0 && unlinked_uino.is_some(),
                None => false,
            };
            if keep_open {
                if let Some(n) = st.nodes.get_mut(&ino) {
                    n.unlinked_upper = unlinked_uino;
                }
            } else {
                st.nodes.remove(&ino);
            }
        }
        Ok(())
    }

    fn rmdir(&self, dir: Ino, name: &str) -> vfs::Result<()> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let (node, cp, target_ino) = {
            let mut st_guard = self.state.lock();
            let st = &mut *st_guard;
            let node = match st.nodes.get(&dir) {
                Some(n) => clone_node(n),
                None => return Err(ENOENT),
            };
            let mut cp = clone_path_range(node.path.as_slice(), 0, node.path.len());
            cp.push(String::from(name));
            let target_ino = match st.path_to_ino.get(&cp) {
                Some(&i) => i,
                None => self.intern_path(st, clone_path_range(cp.as_slice(), 0, cp.len()), false),
            };
            (node, cp, target_ino)
        };
        let ents = self.readdir(target_ino)?;
        if ents.len() > 2 {
            return Err(ENOTEMPTY);
        }

        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let in_upper = if let Ok(up_dir) = resolve_in_layer(up, node.path.as_slice()) {
            if let Ok(udir_target) = up.fs.lookup(up_dir, name) {
                if let Ok(uents) = up.fs.readdir(udir_target) {
                    let mut wi: usize = 0;
                    while wi < uents.len()
                        invariant
                            0 <= wi <= uents@.len(),
                        decreases uents@.len() - wi,
                    {
                        let we_ino = uents[wi].ino;
                        let we_name = uents[wi].name.as_str();
                        if !is_dot_or_dotdot(we_name) {
                            let wh = match up.fs.getattr(we_ino) {
                                Ok(wa) => is_whiteout_attr(wa.mode, wa.rdev),
                                Err(_) => false,
                            };
                            if wh {
                                let _ = up.fs.unlink(udir_target, we_name);
                            }
                        }
                        wi += 1;
                    }
                }
                up.fs.rmdir(up_dir, name)?;
                true
            } else {
                false
            }
        } else {
            false
        };
        let in_lower = !node.opaque
            && !self.has_lower_ancestors_opaque(st, node.path.as_slice())
            && self.find_lower(cp.as_slice(), false).is_some();
        if !in_upper && !in_lower {
            return Err(ENOENT);
        }
        if in_lower {
            let up_dir = self.ensure_upper_dir(up, node.path.as_slice())?;
            let _ = up.fs.create(up_dir, name, S_IFCHR | 0o000, 0)?;
        }
        st.path_to_ino.remove(&cp);
        st.nodes.remove(&target_ino);
        Ok(())
    }

    fn rename(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> vfs::Result<()> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let (op, np, o_full, n_full, moving_dir, dst_dir_ino) = {
            let mut st_guard = self.state.lock();
            let st = &mut *st_guard;
            let op = match st.nodes.get(&odir) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            };
            let np = match st.nodes.get(&ndir) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            };
            let mut o_full = clone_path_range(op.as_slice(), 0, op.len());
            o_full.push(String::from(oname));
            let mut n_full = clone_path_range(np.as_slice(), 0, np.len());
            n_full.push(String::from(nname));
            if path_eq(o_full.as_slice(), n_full.as_slice()) {
                return Ok(());
            }
            if path_starts_with(n_full.as_slice(), o_full.as_slice()) {
                return Err(EINVAL);
            }

            let (_, _, _, src_attr) = self.resolve_backing(o_full.as_slice())?;
            let moving_dir = vfs::is_dir(src_attr.mode);
            let dst_dir_ino = match self.resolve_backing(n_full.as_slice()) {
                Ok((_, _, _, dst_attr)) => {
                    let dst_dir = vfs::is_dir(dst_attr.mode);
                    if dst_dir != moving_dir {
                        return Err(if dst_dir { EISDIR } else { ENOTDIR });
                    }
                    if dst_dir {
                        let di = self.intern_path(
                            st,
                            clone_path_range(n_full.as_slice(), 0, n_full.len()),
                            false,
                        );
                        Some(di)
                    } else {
                        None
                    }
                }
                Err(_) => None,
            };
            (op, np, o_full, n_full, moving_dir, dst_dir_ino)
        };
        if let Some(dst_ino) = dst_dir_ino {
            let ents = self.readdir(dst_ino)?;
            if ents.len() > 2 {
                return Err(ENOTEMPTY);
            }
        }

        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        if dst_dir_ino.is_some() {
            if let Ok(up_dst) = resolve_in_layer(up, n_full.as_slice()) {
                if let Ok(uents) = up.fs.readdir(up_dst) {
                    let mut wi: usize = 0;
                    while wi < uents.len()
                        invariant
                            0 <= wi <= uents@.len(),
                        decreases uents@.len() - wi,
                    {
                        let we_ino = uents[wi].ino;
                        let we_name = uents[wi].name.as_str();
                        if !is_dot_or_dotdot(we_name) {
                            let wh = match up.fs.getattr(we_ino) {
                                Ok(wa) => is_whiteout_attr(wa.mode, wa.rdev),
                                Err(_) => false,
                            };
                            if wh {
                                let _ = up.fs.unlink(up_dst, we_name);
                            }
                        }
                        wi += 1;
                    }
                }
            }
        }

        let _ = self.copy_up(o_full.as_slice())?;
        if moving_dir {
            self.copy_up_subtree(st, up, o_full.as_slice())?;
        }
        let up_odir = self.ensure_upper_dir(up, op.as_slice())?;
        let up_ndir = self.ensure_upper_dir(up, np.as_slice())?;
        if let Ok(c) = up.fs.lookup(up_ndir, nname) {
            let wh = match up.fs.getattr(c) {
                Ok(a) => is_whiteout_attr(a.mode, a.rdev),
                Err(_) => false,
            };
            if wh {
                let _ = up.fs.unlink(up_ndir, nname);
            }
        }
        up.fs.rename(up_odir, oname, up_ndir, nname)?;
        if moving_dir {
            if let Ok(moved_ino) = up.fs.lookup(up_ndir, nname) {
                let _ = up.fs.fs_ctl(
                    moved_ino,
                    FsOp::SetXattr { name: "trusted.overlay.opaque", val: b"y", flags: 0 },
                );
            }
        }
        if !self.has_lower_ancestors_opaque(st, op.as_slice())
            && self.find_lower(o_full.as_slice(), false).is_some()
        {
            let _ = up.fs.create(up_odir, oname, S_IFCHR | 0o000, 0);
        }

        let mut stale_dst: Vec<(Vec<String>, Ino)> = Vec::new();
        {
            let pkeys = vfs::vops::btree_keys(&st.path_to_ino);
            let mut pki: usize = 0;
            while pki < pkeys.len()
                invariant
                    0 <= pki <= pkeys@.len(),
                decreases pkeys@.len() - pki,
            {
                let p = clone_path_range(pkeys[pki].as_slice(), 0, pkeys[pki].len());
                pki += 1;
                if path_starts_with(p.as_slice(), n_full.as_slice()) {
                    if let Some(&i) = st.path_to_ino.get(&p) {
                        stale_dst.push((p, i));
                    }
                }
            }
        }
        let mut si: usize = 0;
        while si < stale_dst.len()
            invariant
                0 <= si <= stale_dst@.len(),
            decreases stale_dst@.len() - si,
        {
            let p = clone_path_range(stale_dst[si].0.as_slice(), 0, stale_dst[si].0.len());
            let i = stale_dst[si].1;
            st.path_to_ino.remove(&p);
            st.nodes.remove(&i);
            si += 1;
        }
        let mut moved: Vec<(Vec<String>, Ino)> = Vec::new();
        {
            let pkeys = vfs::vops::btree_keys(&st.path_to_ino);
            let mut pki: usize = 0;
            while pki < pkeys.len()
                invariant
                    0 <= pki <= pkeys@.len(),
                decreases pkeys@.len() - pki,
            {
                let p = clone_path_range(pkeys[pki].as_slice(), 0, pkeys[pki].len());
                pki += 1;
                if path_starts_with(p.as_slice(), o_full.as_slice()) {
                    if let Some(&i) = st.path_to_ino.get(&p) {
                        moved.push((p, i));
                    }
                }
            }
        }
        let mut mi: usize = 0;
        while mi < moved.len()
            invariant
                0 <= mi <= moved@.len(),
            decreases moved@.len() - mi,
        {
            let old_p = clone_path_range(moved[mi].0.as_slice(), 0, moved[mi].0.len());
            let ino = moved[mi].1;
            st.path_to_ino.remove(&old_p);
            let mut new_p = clone_path_range(n_full.as_slice(), 0, n_full.len());
            let mut k: usize = if old_p.len() >= o_full.len() { o_full.len() } else { old_p.len() };
            while k < old_p.len()
                invariant
                    k <= old_p@.len(),
                decreases old_p@.len() - k,
            {
                new_p.push(old_p[k].clone());
                k += 1;
            }
            if let Some(node) = st.nodes.get_mut(&ino) {
                node.path = clone_path_range(new_p.as_slice(), 0, new_p.len());
                if old_p.len() == o_full.len() && moving_dir {
                    node.opaque = true;
                }
            }
            st.path_to_ino.insert(new_p, ino);
            mi += 1;
        }
        if !st.path_to_ino.contains_key(&n_full) {
            self.intern_path(st, n_full, moving_dir);
        }
        Ok(())
    }

    fn rename_exchange(&self, odir: Ino, oname: &str, ndir: Ino, nname: &str) -> vfs::Result<()> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let (op, np, o_full, n_full) = {
            let st_guard = self.state.lock();
            let st = &*st_guard;
            let op = match st.nodes.get(&odir) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            };
            let np = match st.nodes.get(&ndir) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            };
            let mut o_full = clone_path_range(op.as_slice(), 0, op.len());
            o_full.push(String::from(oname));
            let mut n_full = clone_path_range(np.as_slice(), 0, np.len());
            n_full.push(String::from(nname));
            if path_eq(o_full.as_slice(), n_full.as_slice()) {
                return Ok(());
            }
            if path_starts_with(n_full.as_slice(), o_full.as_slice())
                || path_starts_with(o_full.as_slice(), n_full.as_slice())
            {
                return Err(EINVAL);
            }
            (op, np, o_full, n_full)
        };
        let (_, _) = self.copy_up(o_full.as_slice())?;
        let (_, _) = self.copy_up(n_full.as_slice())?;
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let up_odir = self.ensure_upper_dir(up, op.as_slice())?;
        let up_ndir = self.ensure_upper_dir(up, np.as_slice())?;
        up.fs.rename_exchange(up_odir, oname, up_ndir, nname)?;
        let o_ino_opt = st.path_to_ino.remove(&o_full);
        let n_ino_opt = st.path_to_ino.remove(&n_full);
        if let Some(oi) = o_ino_opt {
            if let Some(node) = st.nodes.get_mut(&oi) {
                node.path = clone_path_range(n_full.as_slice(), 0, n_full.len());
            }
            st.path_to_ino.insert(clone_path_range(n_full.as_slice(), 0, n_full.len()), oi);
        }
        if let Some(ni) = n_ino_opt {
            if let Some(node) = st.nodes.get_mut(&ni) {
                node.path = clone_path_range(o_full.as_slice(), 0, o_full.len());
            }
            st.path_to_ino.insert(clone_path_range(o_full.as_slice(), 0, o_full.len()), ni);
        }
        Ok(())
    }

    fn symlink(&self, dir: Ino, name: &str, target: &str) -> vfs::Result<Ino> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let parent_ino = self.ensure_upper_dir(up, node.path.as_slice())?;
        if let Ok(c) = up.fs.lookup(parent_ino, name) {
            let wh = match up.fs.getattr(c) {
                Ok(a) => is_whiteout_attr(a.mode, a.rdev),
                Err(_) => false,
            };
            if wh {
                let _ = up.fs.unlink(parent_ino, name);
            }
        }
        let _ = up.fs.symlink(parent_ino, name, target)?;
        let mut cp = node.path;
        cp.push(String::from(name));
        Ok(self.intern_path(st, cp, false))
    }

    fn readlink(&self, ino: Ino) -> vfs::Result<String> {
        let path = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            }
        };
        let (_, fs, bino, _) = self.resolve_backing(path.as_slice())?;
        fs.readlink(bino)
    }

    fn link(&self, ino: Ino, dir: Ino, name: &str) -> vfs::Result<()> {
        let up = match &self.upper {
            Some(u) => u,
            None => return Err(EROFS),
        };
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let node = match st.nodes.get(&ino) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let dnode = match st.nodes.get(&dir) {
            Some(n) => clone_node(n),
            None => return Err(ENOENT),
        };
        let (_, uino) = self.copy_up(node.path.as_slice())?;
        let parent_ino = self.ensure_upper_dir(up, dnode.path.as_slice())?;
        if let Ok(c) = up.fs.lookup(parent_ino, name) {
            let wh = match up.fs.getattr(c) {
                Ok(a) => is_whiteout_attr(a.mode, a.rdev),
                Err(_) => false,
            };
            if wh {
                let _ = up.fs.unlink(parent_ino, name);
            }
        }
        up.fs.link(uino, parent_ino, name)?;
        let mut cp = dnode.path;
        cp.push(String::from(name));
        self.intern_path(st, cp, false);
        Ok(())
    }

    fn setattr(&self, ino: Ino, a: &SetAttr) -> vfs::Result<()> {
        let path = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            }
        };
        let (fs, uino) = self.copy_up(path.as_slice())?;
        fs.setattr(uino, a)
    }

    fn statfs(&self) -> StatFs {
        StatFs {
            fs_type: OVERLAYFS_SUPER_MAGIC,
            bsize: 4096,
            blocks: 1024,
            bfree: 1024,
            files: 1024,
            ffree: 1024,
            namelen: 255,
        }
    }

    fn backing_fs(&self, ino: Ino) -> Option<(usize, Ino)> {
        let path = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return None,
            }
        };
        let (_, fs, bino, _) = match self.resolve_backing(path.as_slice()) {
            Ok(v) => v,
            Err(_) => return None,
        };
        Some((fs.sb_id(), bino))
    }

    fn open_ref(&self, ino: Ino) {
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        if let Some(n) = st.nodes.get_mut(&ino) {
            n.open_refs = n.open_refs.saturating_add(1);
            if n.pinned_upper.is_none() {
                if let Some(up) = &self.upper {
                    if let Ok(uino) = resolve_in_layer(up, n.path.as_slice()) {
                        up.fs.open_ref(uino);
                        n.pinned_upper = Some(uino);
                    }
                }
            }
        }
    }

    fn release(&self, ino: Ino) {
        let mut st_guard = self.state.lock();
        let st = &mut *st_guard;
        let mut evict = false;
        let mut release_uino: Option<Ino> = None;
        if let Some(n) = st.nodes.get_mut(&ino) {
            if n.open_refs > 0 {
                n.open_refs -= 1;
            }
            if n.open_refs == 0 {
                release_uino = n.pinned_upper.take();
                if n.unlinked_upper.is_some() {
                    evict = true;
                }
            }
        }
        if evict {
            st.nodes.remove(&ino);
        }
        if let (Some(uino), Some(up)) = (release_uino, &self.upper) {
            up.fs.release(uino);
        }
    }

    fn fs_ctl(&self, ino: Ino, op: FsOp<'_>) -> vfs::Result<FsOpReply> {
        let path = {
            let st = self.state.lock();
            match st.nodes.get(&ino) {
                Some(n) => clone_path_range(n.path.as_slice(), 0, n.path.len()),
                None => return Err(ENOENT),
            }
        };
        match op {
            FsOp::GetXattr(name) => {
                if is_ovl_private_xattr(name) {
                    return Err(ENODATA);
                }
                let (_, fs, bino, _) = self.resolve_backing(path.as_slice())?;
                fs.fs_ctl(bino, FsOp::GetXattr(name))
            }
            FsOp::ListXattr => {
                let (_, fs, bino, _) = self.resolve_backing(path.as_slice())?;
                match fs.fs_ctl(bino, FsOp::ListXattr)? {
                    FsOpReply::Names(names) => {
                        let mut visible: Vec<String> = Vec::new();
                        let mut i: usize = 0;
                        while i < names.len()
                            invariant
                                0 <= i <= names@.len(),
                            decreases names@.len() - i,
                        {
                            if !is_ovl_private_xattr(names[i].as_str()) {
                                visible.push(names[i].clone());
                            }
                            i += 1;
                        }
                        Ok(FsOpReply::Names(visible))
                    }
                    other => Ok(other),
                }
            }
            FsOp::SetXattr { name, val, flags } => {
                if is_ovl_private_xattr(name) {
                    return Err(EPERM);
                }
                let (fs, uino) = self.copy_up(path.as_slice())?;
                fs.fs_ctl(uino, FsOp::SetXattr { name, val, flags })
            }
            FsOp::RemoveXattr(name) => {
                if is_ovl_private_xattr(name) {
                    return Err(EPERM);
                }
                let (fs, uino) = self.copy_up(path.as_slice())?;
                fs.fs_ctl(uino, FsOp::RemoveXattr(name))
            }
            FsOp::GetIflags | FsOp::FlushFile(_) | FsOp::LinkFollowed { .. } => {
                let (_, fs, bino, _) = self.resolve_backing(path.as_slice())?;
                fs.fs_ctl(bino, op)
            }
            FsOp::FsyncFile(datasync) => {
                let (is_upper, fs, bino, _) = self.resolve_backing(path.as_slice())?;
                if is_upper {
                    fs.fs_ctl(bino, FsOp::FsyncFile(datasync))
                } else {
                    Ok(FsOpReply::Ok)
                }
            }
            FsOp::GetAttrExt => {
                let (_, fs, bino, _) = self.resolve_backing(path.as_slice())?;
                match fs.fs_ctl(bino, FsOp::GetAttrExt)? {
                    FsOpReply::Attr(mut ae) => {
                        ae.attr.ino = ino;
                        Ok(FsOpReply::Attr(ae))
                    }
                    other => Ok(other),
                }
            }
            FsOp::SetAttrExt(se) => {
                let (fs, uino) = self.copy_up(path.as_slice())?;
                fs.fs_ctl(uino, FsOp::SetAttrExt(se))
            }
            FsOp::SetIflags(fl) => {
                let (fs, uino) = self.copy_up(path.as_slice())?;
                fs.fs_ctl(uino, FsOp::SetIflags(fl))
            }
            FsOp::Fallocate { mode, off, len } => {
                let (fs, uino) = self.copy_up(path.as_slice())?;
                fs.fs_ctl(uino, FsOp::Fallocate { mode, off, len })
            }
            FsOp::Forget(_) => Ok(FsOpReply::Ok),
        }
    }
}

} // verus!
