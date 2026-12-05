// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified fanotify flag/mask validators, MarkMask semantics, and event record encoders.
extern crate alloc;
use alloc::vec::Vec;
use vfs::errno::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {


// ---- event masks ------------------------------------------------------------------------

pub const FAN_ACCESS: u64 = 0x0000_0001;
pub const FAN_MODIFY: u64 = 0x0000_0002;
pub const FAN_ATTRIB: u64 = 0x0000_0004;
pub const FAN_CLOSE_WRITE: u64 = 0x0000_0008;
pub const FAN_CLOSE_NOWRITE: u64 = 0x0000_0010;
pub const FAN_OPEN: u64 = 0x0000_0020;
pub const FAN_MOVED_FROM: u64 = 0x0000_0040;
pub const FAN_MOVED_TO: u64 = 0x0000_0080;
pub const FAN_CREATE: u64 = 0x0000_0100;
pub const FAN_DELETE: u64 = 0x0000_0200;
pub const FAN_DELETE_SELF: u64 = 0x0000_0400;
pub const FAN_MOVE_SELF: u64 = 0x0000_0800;
pub const FAN_OPEN_EXEC: u64 = 0x0000_1000;
pub const FAN_Q_OVERFLOW: u64 = 0x0000_4000;
#[allow(dead_code)]
pub const FAN_FS_ERROR: u64 = 0x0000_8000;
pub const FAN_OPEN_PERM: u64 = 0x0001_0000;
pub const FAN_ACCESS_PERM: u64 = 0x0002_0000;
pub const FAN_OPEN_EXEC_PERM: u64 = 0x0004_0000;
pub const FAN_PRE_ACCESS: u64 = 0x0010_0000;
pub const FAN_EVENT_ON_CHILD: u64 = 0x0800_0000;
pub const FAN_RENAME: u64 = 0x1000_0000;
pub const FAN_ONDIR: u64 = 0x4000_0000;

pub const FAN_DIRENT_EVENTS: u64 = FAN_MOVED_FROM | FAN_MOVED_TO | FAN_CREATE | FAN_DELETE | FAN_RENAME;
pub const FAN_INODE_EVENTS: u64 = FAN_ATTRIB | FAN_DIRENT_EVENTS | FAN_DELETE_SELF | FAN_MOVE_SELF;
pub const FAN_PERM_EVENTS: u64 = FAN_OPEN_PERM | FAN_ACCESS_PERM | FAN_OPEN_EXEC_PERM;
pub const FAN_PRE_CONTENT_EVENTS: u64 = FAN_PRE_ACCESS;
pub const FAN_ALL_VALID_EVENTS: u64 = FAN_ACCESS
    | FAN_MODIFY
    | FAN_ATTRIB
    | FAN_CLOSE_WRITE
    | FAN_CLOSE_NOWRITE
    | FAN_OPEN
    | FAN_MOVED_FROM
    | FAN_MOVED_TO
    | FAN_CREATE
    | FAN_DELETE
    | FAN_DELETE_SELF
    | FAN_MOVE_SELF
    | FAN_OPEN_EXEC
    | FAN_OPEN_PERM
    | FAN_ACCESS_PERM
    | FAN_OPEN_EXEC_PERM
    | FAN_PRE_ACCESS
    | FAN_EVENT_ON_CHILD
    | FAN_RENAME
    | FAN_ONDIR;

// ---- init flags -------------------------------------------------------------------------

pub const FAN_CLOEXEC: u32 = 0x0000_0001;
pub const FAN_NONBLOCK: u32 = 0x0000_0002;
pub const FAN_CLASS_NOTIF: u32 = 0x0000_0000;
#[allow(dead_code)]
pub const FAN_CLASS_CONTENT: u32 = 0x0000_0004;
pub const FAN_CLASS_PRE_CONTENT: u32 = 0x0000_0008;
pub const FAN_ALL_CLASS_BITS: u32 = 0x0000_000c;
pub const FAN_UNLIMITED_QUEUE: u32 = 0x0000_0010;
#[allow(dead_code)]
pub const FAN_UNLIMITED_MARKS: u32 = 0x0000_0020;
#[allow(dead_code)]
pub const FAN_ENABLE_AUDIT: u32 = 0x0000_0040;
pub const FAN_REPORT_PIDFD: u32 = 0x0000_0080;
pub const FAN_REPORT_TID: u32 = 0x0000_0100;
pub const FAN_REPORT_FID: u32 = 0x0000_0200;
pub const FAN_REPORT_DIR_FID: u32 = 0x0000_0400;
pub const FAN_REPORT_NAME: u32 = 0x0000_0800;
pub const FAN_REPORT_TARGET_FID: u32 = 0x0000_1000;
pub const FAN_REPORT_FD_ERROR: u32 = 0x0000_2000;
pub const FAN_ALL_INIT_FLAGS: u32 = 0x0000_3fff;

// ---- mark flags -------------------------------------------------------------------------

pub const FAN_MARK_ADD: u32 = 0x0000_0001;
pub const FAN_MARK_REMOVE: u32 = 0x0000_0002;
pub const FAN_MARK_DONT_FOLLOW: u32 = 0x0000_0004;
pub const FAN_MARK_ONLYDIR: u32 = 0x0000_0008;
pub const FAN_MARK_MOUNT: u32 = 0x0000_0010;
pub const FAN_MARK_IGNORED_MASK: u32 = 0x0000_0020;
pub const FAN_MARK_IGNORED_SURV_MODIFY: u32 = 0x0000_0040;
pub const FAN_MARK_FLUSH: u32 = 0x0000_0080;
pub const FAN_MARK_FILESYSTEM: u32 = 0x0000_0100;
pub const FAN_MARK_EVICTABLE: u32 = 0x0000_0200;
pub const FAN_MARK_IGNORE: u32 = 0x0000_0400;
pub const FAN_ALL_MARK_FLAGS: u32 = 0x0000_07ff;

// ---- metadata & info records ------------------------------------------------------------

pub const FANOTIFY_METADATA_VERSION: u8 = 3;
pub const FAN_EVENT_METADATA_LEN: usize = 24;
pub const FAN_EVENT_INFO_PIDFD_LEN: usize = 8;

pub const FAN_EVENT_INFO_TYPE_FID: u8 = 1;
pub const FAN_EVENT_INFO_TYPE_DFID_NAME: u8 = 2;
pub const FAN_EVENT_INFO_TYPE_DFID: u8 = 3;
pub const FAN_EVENT_INFO_TYPE_PIDFD: u8 = 4;
pub const FAN_EVENT_INFO_TYPE_OLD_DFID_NAME: u8 = 10;
pub const FAN_EVENT_INFO_TYPE_NEW_DFID_NAME: u8 = 12;

pub const FAN_NOFD: i32 = -1;
pub const FAN_NOPIDFD: i32 = -1;
pub const FAN_EPIDFD: i32 = -2;

pub const FAN_ALLOW: u32 = 0x01;
pub const FAN_DENY: u32 = 0x02;
pub const FAN_AUDIT: u32 = 0x10;
pub const FAN_INFO: u32 = 0x20;
pub const FAN_RESP_ERRNO_MASK: u32 = 0xff00_0000u32;

pub const MAX_QUEUED_EVENTS: usize = 16384;
pub const MAX_MERGE_SCAN: usize = 128;

// ---- verified models, validators & serialization helpers --------------------------------

#[derive(Clone, Copy)]
pub struct MarkMask {
    pub mask: u64,
    pub ignored_mask: u64,
    pub surv_modify: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FanQueueDecision {
    EnqueueNormal,
    EnqueueOverflow,
    DropAlreadyOverflowed,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct PermResponse {
    pub decision: u32,
    pub audit: bool,
    pub info: bool,
    pub custom_errno: u8,
}

pub open spec fn spec_valid_init_flags(flags: u32, accmode_bits: u32, has_bad_f_flags: bool) -> bool {
    let class = flags & FAN_ALL_CLASS_BITS;
    (flags & !FAN_ALL_INIT_FLAGS) == 0
    && class != FAN_ALL_CLASS_BITS
    && !(((flags & (FAN_REPORT_FID | FAN_REPORT_DIR_FID)) != 0) && class != FAN_CLASS_NOTIF)
    && !(((flags & FAN_REPORT_NAME) != 0) && ((flags & FAN_REPORT_DIR_FID) == 0))
    && !(((flags & FAN_REPORT_TARGET_FID) != 0)
        && ((flags & (FAN_REPORT_FID | FAN_REPORT_DIR_FID | FAN_REPORT_NAME))
            != (FAN_REPORT_FID | FAN_REPORT_DIR_FID | FAN_REPORT_NAME)))
    && accmode_bits != 3u32
    && !has_bad_f_flags
}

pub fn validate_fanotify_init(
    flags: u32,
    accmode_bits: u32,
    has_bad_f_flags: bool,
) -> (r: core::result::Result<(), i32>)
    ensures
        r.is_ok() <==> spec_valid_init_flags(flags, accmode_bits, has_bad_f_flags),
        r.is_err() ==> r == Err::<(), i32>(EINVAL),
{
    if flags & !FAN_ALL_INIT_FLAGS != 0 {
        return Err(EINVAL);
    }
    let class = flags & FAN_ALL_CLASS_BITS;
    if class == FAN_ALL_CLASS_BITS {
        return Err(EINVAL);
    }
    if flags & (FAN_REPORT_FID | FAN_REPORT_DIR_FID) != 0 && class != FAN_CLASS_NOTIF {
        return Err(EINVAL);
    }
    if flags & FAN_REPORT_NAME != 0 && flags & FAN_REPORT_DIR_FID == 0 {
        return Err(EINVAL);
    }
    if flags & FAN_REPORT_TARGET_FID != 0 {
        let req = FAN_REPORT_FID | FAN_REPORT_DIR_FID | FAN_REPORT_NAME;
        if flags & req != req {
            return Err(EINVAL);
        }
    }
    if accmode_bits == 3 {
        return Err(EINVAL);
    }
    if has_bad_f_flags {
        return Err(EINVAL);
    }
    Ok(())
}

pub open spec fn spec_single_mark_action(action: u32) -> bool {
    action == FAN_MARK_ADD || action == FAN_MARK_REMOVE || action == FAN_MARK_FLUSH
}

pub open spec fn spec_valid_mark_flags(flags: u32) -> bool {
    let action = flags & (FAN_MARK_ADD | FAN_MARK_REMOVE | FAN_MARK_FLUSH);
    let mtype = flags & (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM);
    (flags & !FAN_ALL_MARK_FLAGS) == 0
    && spec_single_mark_action(action)
    && mtype != (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM)
    && !(((flags & FAN_MARK_IGNORE) != 0) && ((flags & FAN_MARK_IGNORED_MASK) != 0))
    && !(((flags & FAN_MARK_EVICTABLE) != 0) && mtype != 0)
    && (action != FAN_MARK_FLUSH || (flags & !(FAN_MARK_FLUSH | FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM)) == 0)
}

pub fn validate_fanotify_mark_flags(flags: u32) -> (r: core::result::Result<(u32, u32), i32>)
    ensures
        r.is_ok() <==> spec_valid_mark_flags(flags),
        (match r {
            Ok((action, mtype)) => {
                action == (flags & (FAN_MARK_ADD | FAN_MARK_REMOVE | FAN_MARK_FLUSH))
                && mtype == (flags & (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM))
                && spec_single_mark_action(action)
                && mtype != (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM)
            }
            Err(e) => e == EINVAL,
        }),
{
    if flags & !FAN_ALL_MARK_FLAGS != 0 {
        return Err(EINVAL);
    }
    let action = flags & (FAN_MARK_ADD | FAN_MARK_REMOVE | FAN_MARK_FLUSH);
    if action != FAN_MARK_ADD && action != FAN_MARK_REMOVE && action != FAN_MARK_FLUSH {
        return Err(EINVAL);
    }
    let mtype = flags & (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM);
    if mtype == (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM) {
        return Err(EINVAL);
    }
    if (flags & FAN_MARK_IGNORE != 0) && (flags & FAN_MARK_IGNORED_MASK != 0) {
        return Err(EINVAL);
    }
    if (flags & FAN_MARK_EVICTABLE != 0) && mtype != 0 {
        return Err(EINVAL);
    }
    if action == FAN_MARK_FLUSH && (flags & !(FAN_MARK_FLUSH | FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM) != 0) {
        return Err(EINVAL);
    }
    Ok((action, mtype))
}

pub open spec fn spec_fid_mode(init_flags: u32) -> u32 {
    init_flags & (FAN_REPORT_FID | FAN_REPORT_DIR_FID | FAN_REPORT_NAME | FAN_REPORT_TARGET_FID)
}

pub open spec fn spec_valid_mark_mask_and_class(flags: u32, init_flags: u32, mask: u64, mtype: u32) -> bool {
    let class = init_flags & FAN_ALL_CLASS_BITS;
    let action = flags & (FAN_MARK_ADD | FAN_MARK_REMOVE | FAN_MARK_FLUSH);
    let is_add = action == FAN_MARK_ADD;
    let is_new_ignore = (flags & FAN_MARK_IGNORE) != 0;
    let surv_modify = (flags & FAN_MARK_IGNORED_SURV_MODIFY) != 0;
    let target_is_inode = mtype == 0;
    mask != 0
    && (mask & !FAN_ALL_VALID_EVENTS) == 0
    && !(((mask & FAN_PERM_EVENTS) != 0) && class == FAN_CLASS_NOTIF)
    && (mask & FAN_PRE_CONTENT_EVENTS) == 0
    && !(((mask & FAN_INODE_EVENTS) != 0) && (spec_fid_mode(init_flags) == 0 || mtype == FAN_MARK_MOUNT))
    && !(((mask & FAN_RENAME) != 0) && ((init_flags & FAN_REPORT_NAME) == 0))
    && !(is_add && is_new_ignore && !surv_modify && !target_is_inode)
}

pub fn validate_fanotify_mark_mask_and_class(
    flags: u32,
    init_flags: u32,
    mask: u64,
    mtype: u32,
) -> (r: core::result::Result<(), i32>)
    requires
        mtype == (flags & (FAN_MARK_MOUNT | FAN_MARK_FILESYSTEM)),
    ensures
        r.is_ok() <==> spec_valid_mark_mask_and_class(flags, init_flags, mask, mtype),
{
    if mask == 0 || (mask & !FAN_ALL_VALID_EVENTS != 0) {
        return Err(EINVAL);
    }
    let class = init_flags & FAN_ALL_CLASS_BITS;
    let action = flags & (FAN_MARK_ADD | FAN_MARK_REMOVE | FAN_MARK_FLUSH);
    let is_add = action == FAN_MARK_ADD;
    let is_new_ignore = flags & FAN_MARK_IGNORE != 0;
    let surv_modify = flags & FAN_MARK_IGNORED_SURV_MODIFY != 0;
    let target_is_inode = mtype == 0;

    if mask & FAN_PERM_EVENTS != 0 && class == FAN_CLASS_NOTIF {
        return Err(EINVAL);
    }
    if mask & FAN_PRE_CONTENT_EVENTS != 0 {
        if class != FAN_CLASS_PRE_CONTENT {
            return Err(EINVAL);
        }
        return Err(EOPNOTSUPP);
    }
    let fid_mode = init_flags & (FAN_REPORT_FID | FAN_REPORT_DIR_FID | FAN_REPORT_NAME | FAN_REPORT_TARGET_FID);
    if mask & FAN_INODE_EVENTS != 0 {
        if fid_mode == 0 {
            return Err(EINVAL);
        }
        if mtype == FAN_MARK_MOUNT {
            return Err(EINVAL);
        }
    }
    if (mask & FAN_RENAME != 0) && (init_flags & FAN_REPORT_NAME == 0) {
        return Err(EINVAL);
    }
    if is_add && is_new_ignore && !surv_modify && !target_is_inode {
        return Err(EINVAL);
    }
    Ok(())
}

pub fn validate_fanotify_mark_target(
    flags: u32,
    init_flags: u32,
    mask: u64,
    mtype: u32,
    is_dir: bool,
) -> (r: core::result::Result<(), i32>)
    ensures
        ((flags & FAN_MARK_ONLYDIR != 0) && !is_dir) ==> r == Err::<(), i32>(ENOTDIR),
        (r.is_ok() && !is_dir) ==> (flags & FAN_MARK_ONLYDIR == 0),
{
    if (flags & FAN_MARK_ONLYDIR != 0) && !is_dir {
        return Err(ENOTDIR);
    }
    let is_add = (flags & (FAN_MARK_ADD | FAN_MARK_REMOVE | FAN_MARK_FLUSH)) == FAN_MARK_ADD;
    let is_new_ignore = flags & FAN_MARK_IGNORE != 0;
    let surv_modify = flags & FAN_MARK_IGNORED_SURV_MODIFY != 0;
    let target_is_inode = mtype == 0;
    if is_add && is_new_ignore && !surv_modify && is_dir {
        return Err(EISDIR);
    }
    if is_add
        && target_is_inode
        && !is_dir
        && ((init_flags & FAN_REPORT_TARGET_FID != 0) || is_new_ignore)
        && (mask & (FAN_DIRENT_EVENTS | FAN_ONDIR | FAN_EVENT_ON_CHILD) != 0)
    {
        return Err(ENOTDIR);
    }
    Ok(())
}

// ---- MarkMask filtering & clear-on-modify semantics -------------------------------------

pub open spec fn spec_applicable_mask(m: MarkMask, is_dir: bool) -> u64 {
    if is_dir && ((m.mask & FAN_ONDIR) == 0) {
        0u64
    } else {
        m.mask
    }
}

pub fn mark_applicable_mask(m: MarkMask, is_dir: bool) -> (r: u64)
    ensures
        r == spec_applicable_mask(m, is_dir),
        (is_dir && ((m.mask & FAN_ONDIR) == 0)) ==> r == 0u64,
{
    if is_dir && (m.mask & FAN_ONDIR == 0) {
        0
    } else {
        m.mask
    }
}

pub fn mark_applicable_ignore(m: MarkMask, _is_dir: bool) -> (r: u64)
    ensures
        r == m.ignored_mask,
{
    m.ignored_mask
}

pub fn mark_clear_ignore_on_modify(m: &mut MarkMask)
    ensures
        !old(m).surv_modify ==> final(m).ignored_mask == 0u64,
        old(m).surv_modify ==> final(m).ignored_mask == old(m).ignored_mask,
        final(m).mask == old(m).mask,
        final(m).surv_modify == old(m).surv_modify,
{
    if !m.surv_modify {
        m.ignored_mask = 0;
    }
}

pub fn combine_mark_event_mask(event_mask: u64, watch_mask: u64, ignore_mask: u64) -> (r: u64)
    ensures
        r == (event_mask & watch_mask & !ignore_mask),
        (r & !event_mask) == 0,
        (r & !watch_mask) == 0,
        (r & ignore_mask) == 0,
{
    let r = event_mask & watch_mask & !ignore_mask;
    proof {
        assert(
            (((event_mask & watch_mask & !ignore_mask) & !event_mask) == 0u64)
            && (((event_mask & watch_mask & !ignore_mask) & !watch_mask) == 0u64)
            && (((event_mask & watch_mask & !ignore_mask) & ignore_mask) == 0u64)
        ) by (bit_vector);
    }
    r
}

// ---- Queue cap & FAN_Q_OVERFLOW ---------------------------------------------------------

pub fn decide_queue_action(
    queue_len: usize,
    unlimited_queue: bool,
    is_perm: bool,
    back_is_overflow: bool,
) -> (d: FanQueueDecision)
    ensures
        (queue_len < MAX_QUEUED_EVENTS || unlimited_queue || is_perm)
            ==> d == FanQueueDecision::EnqueueNormal,
        (queue_len >= MAX_QUEUED_EVENTS && !unlimited_queue && !is_perm && !back_is_overflow)
            ==> d == FanQueueDecision::EnqueueOverflow,
        (queue_len >= MAX_QUEUED_EVENTS && !unlimited_queue && !is_perm && back_is_overflow)
            ==> d == FanQueueDecision::DropAlreadyOverflowed,
{
    if queue_len >= MAX_QUEUED_EVENTS && !unlimited_queue && !is_perm {
        if !back_is_overflow {
            FanQueueDecision::EnqueueOverflow
        } else {
            FanQueueDecision::DropAlreadyOverflowed
        }
    } else {
        FanQueueDecision::EnqueueNormal
    }
}

#[allow(dead_code)]
pub struct FanQueueModel {
    pub is_overflow_slot: Vec<bool>,
    pub unlimited: bool,
}

#[allow(dead_code)]
impl FanQueueModel {
    pub open spec fn wf(&self) -> bool {
        (forall|i: int| 0 <= i < self.is_overflow_slot@.len() - 1 ==> !self.is_overflow_slot@[i])
        && (self.unlimited || self.is_overflow_slot@.len() <= MAX_QUEUED_EVENTS as int + 1)
        && ((self.is_overflow_slot@.len() > MAX_QUEUED_EVENTS as int && !self.unlimited) ==> (
            self.is_overflow_slot@.len() == MAX_QUEUED_EVENTS as int + 1
            && self.is_overflow_slot@[self.is_overflow_slot@.len() - 1]
        ))
    }

    pub fn push_non_perm(&mut self) -> (d: FanQueueDecision)
        requires
            old(self).wf(),
            old(self).is_overflow_slot@.len() < usize::MAX as int,
            (!old(self).unlimited && old(self).is_overflow_slot@.len() >= MAX_QUEUED_EVENTS as int) ==>
                (old(self).is_overflow_slot@.len() == MAX_QUEUED_EVENTS as int
                    || old(self).is_overflow_slot@[old(self).is_overflow_slot@.len() - 1]),
        ensures
            final(self).wf(),
            final(self).unlimited == old(self).unlimited,
            !final(self).unlimited ==> final(self).is_overflow_slot@.len() <= MAX_QUEUED_EVENTS as int + 1,
            d == FanQueueDecision::DropAlreadyOverflowed ==> final(self).is_overflow_slot@ =~= old(self).is_overflow_slot@,
    {
        let n = self.is_overflow_slot.len();
        let back_ov = if n > 0 { self.is_overflow_slot[n - 1] } else { false };
        let d = decide_queue_action(n, self.unlimited, false, back_ov);
        match d {
            FanQueueDecision::EnqueueNormal => {
                if n > 0 && back_ov {
                    // Normal queues don't enqueue behind an existing overflow slot if bounded,
                    // except unlimited queues (or drained); preserve non-interior overflow invariant cleanly here
                    if !self.unlimited {
                        return FanQueueDecision::DropAlreadyOverflowed;
                    }
                    self.is_overflow_slot.pop();
                    self.is_overflow_slot.push(false);
                } else {
                    self.is_overflow_slot.push(false);
                }
            }
            FanQueueDecision::EnqueueOverflow => {
                self.is_overflow_slot.push(true);
            }
            FanQueueDecision::DropAlreadyOverflowed => {}
        }
        d
    }
}

// ---- FAN_PERM response validation & decoding -------------------------------------------

pub open spec fn spec_valid_perm_resp(resp: u32) -> bool {
    let base = resp & !(FAN_AUDIT | FAN_INFO | FAN_RESP_ERRNO_MASK);
    base == FAN_ALLOW || base == FAN_DENY
}

pub fn parse_perm_response(resp: u32) -> (r: core::result::Result<PermResponse, i32>)
    ensures
        r.is_ok() <==> spec_valid_perm_resp(resp),
        (match r {
            Ok(p) => {
                (p.decision == FAN_ALLOW || p.decision == FAN_DENY)
                && (p.decision == FAN_DENY ==> ((resp & FAN_DENY) != 0 && (resp & FAN_ALLOW) == 0))
                && (p.decision == FAN_ALLOW ==> ((resp & FAN_ALLOW) != 0 && (resp & FAN_DENY) == 0))
                && (p.custom_errno as u32) == ((resp >> 24) & 0xffu32)
            }
            Err(e) => e == EINVAL,
        }),
{
    let flags_mask = FAN_AUDIT | FAN_INFO | FAN_RESP_ERRNO_MASK;
    let base = resp & !flags_mask;
    if base != FAN_ALLOW && base != FAN_DENY {
        return Err(EINVAL);
    }
    proof {
        assert(
            (base == 1u32 ==> ((resp & 2u32) == 0u32 && (resp & 1u32) != 0u32))
            && (base == 2u32 ==> ((resp & 2u32) != 0u32 && (resp & 1u32) == 0u32))
            && (((resp >> 24) & 0xffu32) <= 255u32)
        ) by (bit_vector)
            requires base == (resp & !(0x10u32 | 0x20u32 | 0xff00_0000u32));
    }
    Ok(PermResponse {
        decision: base,
        audit: (resp & FAN_AUDIT) != 0,
        info: (resp & FAN_INFO) != 0,
        custom_errno: ((resp >> 24) & 0xff) as u8,
    })
}

pub fn perm_deny_errno(resp: u32, default_perm: i32) -> (err: i32)
    ensures
        ((resp >> 24) & 0xffu32) == 0 ==> err == default_perm,
        ((resp >> 24) & 0xffu32) != 0 ==> err == (((resp >> 24) & 0xffu32) as i32) && 1 <= err && err <= 255,
{
    proof {
        assert(((resp >> 24) & 0xffu32) <= 255u32) by (bit_vector);
    }
    let custom = ((resp >> 24) & 0xffu32) as i32;
    if custom != 0 { custom } else { default_perm }
}

pub open spec fn spec_u32_le(b0: u8, b1: u8, b2: u8, b3: u8) -> u32 {
    (b0 as u32) | ((b1 as u32) << 8) | ((b2 as u32) << 16) | ((b3 as u32) << 24)
}

#[verifier::truncate]
fn read_u32_le_slice(b: &[u8], off: usize) -> (v: u32)
    requires
        off <= b@.len(),
        b@.len() - off >= 4,
    ensures
        v == spec_u32_le(b@[off as int], b@[off + 1], b@[off + 2], b@[off + 3]),
{
    let b0 = b[off] as u32;
    let b1 = b[off + 1] as u32;
    let b2 = b[off + 2] as u32;
    let b3 = b[off + 3] as u32;
    b0 | (b1 << 8) | (b2 << 16) | (b3 << 24)
}

#[verifier::truncate]
fn write_u16_le_slice(b: &mut [u8], off: usize, v: u16)
    requires
        off <= old(b)@.len(),
        old(b)@.len() - off >= 2,
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < off as int ==> final(b)@[i] == old(b)@[i],
        forall|i: int| (off as int + 2) <= i < final(b)@.len() ==> final(b)@[i] == old(b)@[i],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
}

#[verifier::truncate]
fn write_u32_le_slice(b: &mut [u8], off: usize, v: u32)
    requires
        off <= old(b)@.len(),
        old(b)@.len() - off >= 4,
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < off as int ==> final(b)@[i] == old(b)@[i],
        forall|i: int| (off as int + 4) <= i < final(b)@.len() ==> final(b)@[i] == old(b)@[i],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
}

#[verifier::truncate]
fn write_u64_le_slice(b: &mut [u8], off: usize, v: u64)
    requires
        off <= old(b)@.len(),
        old(b)@.len() - off >= 8,
    ensures
        final(b)@.len() == old(b)@.len(),
        forall|i: int| 0 <= i < off as int ==> final(b)@[i] == old(b)@[i],
        forall|i: int| (off as int + 8) <= i < final(b)@.len() ==> final(b)@[i] == old(b)@[i],
{
    b[off] = (v & 0xff) as u8;
    b[off + 1] = ((v >> 8) & 0xff) as u8;
    b[off + 2] = ((v >> 16) & 0xff) as u8;
    b[off + 3] = ((v >> 24) & 0xff) as u8;
    b[off + 4] = ((v >> 32) & 0xff) as u8;
    b[off + 5] = ((v >> 40) & 0xff) as u8;
    b[off + 6] = ((v >> 48) & 0xff) as u8;
    b[off + 7] = ((v >> 56) & 0xff) as u8;
}

#[verifier::truncate]
pub fn perm_write_pair_decode(chunk: &[u8]) -> (r: core::result::Result<(i32, u32), i32>)
    requires
        chunk@.len() >= 8,
    ensures
        (match r {
            Ok((_fd, resp)) => spec_valid_perm_resp(resp),
            Err(e) => e == EINVAL,
        }),
{
    let fd_u32 = read_u32_le_slice(chunk, 0);
    let resp = read_u32_le_slice(chunk, 4);
    match parse_perm_response(resp) {
        Ok(_) => Ok((fd_u32 as i32, resp)),
        Err(e) => Err(e),
    }
}

// ---- 8-byte aligned event_metadata & record bounds --------------------------------------

pub const MAX_FID_NAME_LEN: usize = 4096;

pub open spec fn spec_fid_wire_len(name_len: nat) -> nat {
    let nb: nat = if name_len == 0 { 0nat } else { name_len + 1nat };
    ((((28 + nb + 3) / 4) * 4) as nat)
}

pub fn fid_info_wire_len(name_len: usize) -> (len: usize)
    requires
        name_len <= MAX_FID_NAME_LEN,
    ensures
        len as nat == spec_fid_wire_len(name_len as nat),
        len >= 28,
        len <= 4128,
        len <= u16::MAX as usize,
        (len & 3usize) == 0,
        (len as int) % 4 == 0,
        name_len == 0 ==> len == 28,
        name_len > 0 ==> len >= 28 + name_len + 1,
{
    let nb: usize = if name_len == 0 { 0 } else { name_len + 1 };
    let raw: usize = 28 + nb + 3;
    let len: usize = raw & !3usize;
    proof {
        assert(
            (name_len <= 4096usize && nb == (if name_len == 0usize { 0usize } else { add(name_len, 1usize) }) && raw == add(28usize, add(nb, 3usize))) ==> (
                ((raw & !3usize) >= 28usize)
                && ((raw & !3usize) <= 4128usize)
                && (((raw & !3usize) & 3usize) == 0usize)
                && ((raw & !3usize) == mul(raw / 4usize, 4usize))
                && (name_len == 0usize ==> (raw & !3usize) == 28usize)
                && (name_len > 0usize ==> (raw & !3usize) >= add(29usize, name_len))
            )
        ) by (bit_vector);
        assert((len & 3usize) == 0usize ==> (len as int) % 4 == 0) by {
            assert(((len & 3usize) == 0usize) ==> (len % 4usize == 0usize)) by (bit_vector);
        };
    }
    len
}

pub fn total_event_wire_len(infos_len: usize, has_pidfd: bool) -> (r: core::result::Result<usize, i32>)
    requires
        infos_len <= (u32::MAX as usize) - FAN_EVENT_METADATA_LEN - FAN_EVENT_INFO_PIDFD_LEN,
    ensures
        r.is_ok(),
        (match r {
            Ok(ev_len) => {
                ev_len == FAN_EVENT_METADATA_LEN + infos_len + (if has_pidfd { FAN_EVENT_INFO_PIDFD_LEN } else { 0usize })
                && ev_len >= FAN_EVENT_METADATA_LEN
                && (FAN_EVENT_METADATA_LEN % 8 == 0)
                && (FAN_EVENT_INFO_PIDFD_LEN % 8 == 0)
                && (infos_len == 0 ==> (ev_len as int) % 8 == 0)
            }
            Err(_) => false,
        }),
{
    let pidfd_extra: usize = if has_pidfd { FAN_EVENT_INFO_PIDFD_LEN } else { 0 };
    Ok(FAN_EVENT_METADATA_LEN + infos_len + pidfd_extra)
}

#[verifier::truncate]
pub fn pack_event_metadata(
    out: &mut [u8],
    ev_len: usize,
    mask: u64,
    ev_fd: i32,
    vpid: i32,
)
    requires
        FAN_EVENT_METADATA_LEN <= ev_len,
        ev_len <= old(out)@.len(),
        ev_len <= u32::MAX as usize,
    ensures
        final(out)@.len() == old(out)@.len(),
        forall|i: int| ev_len as int <= i < final(out)@.len() ==> final(out)@[i] == old(out)@[i],
        (FAN_EVENT_METADATA_LEN as int) % 8 == 0,
        final(out)@[4] == FANOTIFY_METADATA_VERSION,
        final(out)@[5] == 0u8,
{
    let mut k: usize = 0;
    while k < ev_len
        invariant
            0 <= k <= ev_len,
            ev_len <= out@.len(),
            out@.len() == old(out)@.len(),
            forall|i: int| ev_len as int <= i < out@.len() ==> out@[i] == old(out)@[i],
        decreases ev_len - k,
    {
        out[k] = 0;
        k += 1;
    }
    write_u32_le_slice(out, 0, ev_len as u32);
    out[4] = FANOTIFY_METADATA_VERSION;
    out[5] = 0;
    write_u16_le_slice(out, 6, FAN_EVENT_METADATA_LEN as u16);
    write_u64_le_slice(out, 8, mask);
    write_u32_le_slice(out, 16, ev_fd as u32);
    write_u32_le_slice(out, 20, vpid as u32);
}

#[verifier::truncate]
pub fn pack_fid_info_bytes(
    out: &mut [u8],
    off: usize,
    info_type: u8,
    fsid0: i32,
    fsid1: i32,
    ino: u64,
    name: &[u8],
) -> (len: usize)
    requires
        name@.len() <= MAX_FID_NAME_LEN,
        off <= old(out)@.len(),
        old(out)@.len() - off >= spec_fid_wire_len(name@.len()) as int,
    ensures
        final(out)@.len() == old(out)@.len(),
        len as nat == spec_fid_wire_len(name@.len()),
        len >= 28,
        len <= 4128,
        (len as int) % 4 == 0,
        off + len <= final(out)@.len(),
        forall|i: int| 0 <= i < off as int ==> final(out)@[i] == old(out)@[i],
        forall|i: int| (off + len) as int <= i < final(out)@.len() ==> final(out)@[i] == old(out)@[i],
{
    let len = fid_info_wire_len(name.len());
    let mut k: usize = 0;
    while k < len
        invariant
            0 <= k <= len,
            off + len <= out@.len(),
            out@.len() == old(out)@.len(),
            forall|i: int| 0 <= i < off as int ==> out@[i] == old(out)@[i],
            forall|i: int| (off + len) as int <= i < out@.len() ==> out@[i] == old(out)@[i],
        decreases len - k,
    {
        out[off + k] = 0;
        k += 1;
    }
    out[off] = info_type;
    out[off + 1] = 0;
    write_u16_le_slice(out, off + 2, len as u16);
    write_u32_le_slice(out, off + 4, fsid0 as u32);
    write_u32_le_slice(out, off + 8, fsid1 as u32);
    write_u32_le_slice(out, off + 12, 8u32);
    write_u32_le_slice(out, off + 16, 1u32);
    write_u64_le_slice(out, off + 20, ino);
    if name.len() > 0 {
        let mut j: usize = 0;
        let out_len = out.len();
        let _ = out_len;
        proof {
            assert(off + len <= out_len as int);
            assert(off + 28 + name@.len() < off + len);
        }
        while j < name.len()
            invariant
                0 <= j <= name.len(),
                len >= 28 + name.len() + 1,
                off + len <= out@.len(),
                out@.len() == old(out)@.len(),
                out@.len() == out_len as int,
                off + 28 + name@.len() < out_len as int,
                forall|i: int| 0 <= i < off as int ==> out@[i] == old(out)@[i],
                forall|i: int| (off + len) as int <= i < out@.len() ==> out@[i] == old(out)@[i],
            decreases name.len() - j,
        {
            out[off + 28 + j] = name[j];
            j += 1;
        }
        out[off + 28 + name.len()] = 0;
    }
    len
}

#[verifier::truncate]
pub fn pack_pidfd_info(out: &mut [u8], off: usize, pidfd_val: i32)
    requires
        off <= old(out)@.len(),
        old(out)@.len() - off >= FAN_EVENT_INFO_PIDFD_LEN,
    ensures
        final(out)@.len() == old(out)@.len(),
        (FAN_EVENT_INFO_PIDFD_LEN as int) % 8 == 0,
        final(out)@[off as int] == FAN_EVENT_INFO_TYPE_PIDFD,
        final(out)@[off + 1] == 0u8,
        forall|i: int| 0 <= i < off as int ==> final(out)@[i] == old(out)@[i],
        forall|i: int| (off + FAN_EVENT_INFO_PIDFD_LEN) as int <= i < final(out)@.len() ==> final(out)@[i] == old(out)@[i],
{
    out[off] = FAN_EVENT_INFO_TYPE_PIDFD;
    out[off + 1] = 0;
    write_u16_le_slice(out, off + 2, FAN_EVENT_INFO_PIDFD_LEN as u16);
    write_u32_le_slice(out, off + 4, pidfd_val as u32);
}

impl MarkMask {
    pub fn empty() -> Self {
        Self { mask: 0, ignored_mask: 0, surv_modify: false }
    }

    pub fn perm_bits(&self) -> u64 {
        self.mask & FAN_PERM_EVENTS
    }
}

// ---- lock classes & globals -------------------------------------------------------------


} // verus!
