// SPDX-License-Identifier: Apache-2.0
//! SELinux runtime, `/sys/fs/selinux` (`selinuxfs`), live mmap status page,
//! transaction files (`/sys/fs/selinux/{access,create,context,member,relabel}`),
//! `/proc/<pid>/attr/*` backing state, and enforcing TE checks.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use crate::anon::AnonFile;
use crate::process::current_process;
use crate::usermm::Frame;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicU32Cell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::{Attr, DirEntry, FileSystem, FsOp, FsOpReply, Ino, Result as VfsResult, SetAttr, StatFs, S_IFDIR, S_IFREG};

pub use image_sec::selinux::*;

verus! {

const INO_ROOT: Ino = 1;
const INO_ENFORCE: Ino = 2;
const INO_MLS: Ino = 3;
const INO_POLICYVERS: Ino = 4;
const INO_DENY_UNKNOWN: Ino = 5;
const INO_REJECT_UNKNOWN: Ino = 6;
const INO_CHECKREQPROT: Ino = 7;
const INO_STATUS: Ino = 8;
const INO_LOAD: Ino = 9;
const INO_POLICY: Ino = 10;
const INO_ACCESS: Ino = 11;
const INO_CREATE: Ino = 12;
const INO_CONTEXT: Ino = 13;
const INO_MEMBER: Ino = 14;
const INO_RELABEL: Ino = 15;
const INO_INIT_CTX_DIR: Ino = 16;
const INO_INIT_KERNEL: Ino = 17;
const INO_INIT_FILE: Ino = 18;
const INO_INIT_UNLABELED: Ino = 19;
const INO_CLASS_DIR: Ino = 20;
const INO_NULL: Ino = 21;
const INO_CLASS_BASE: Ino = 1000;
const INO_CLASS_STRIDE: Ino = 100;

exec static SE_POLICY_CLASS: LockClass = LockClass::new("selinux_policy");
exec static SE_STATUS_CLASS: LockClass = LockClass::new("selinux_status");
exec static SE_TX_CLASS: LockClass = LockClass::new("selinux_tx");
exec static NEXT_TX_ID: AtomicU64Cell = AtomicU64Cell::new(1);

exec static ENFORCING: AtomicU32Cell = AtomicU32Cell::new(0);
exec static POLICYLOAD: AtomicU32Cell = AtomicU32Cell::new(0);
exec static DENY_UNKNOWN: AtomicU32Cell = AtomicU32Cell::new(1);
exec static REJECT_UNKNOWN: AtomicU32Cell = AtomicU32Cell::new(0);
exec static CHECKREQPROT: AtomicU32Cell = AtomicU32Cell::new(0);
exec static SEQ_NO: AtomicU32Cell = AtomicU32Cell::new(0);

exec static STATUS_FRAMES: Mutex<Option<Arc<Vec<Shared<Frame>>>>> =
    Mutex::new(&SE_STATUS_CLASS, None);
exec static SE_POLICY: Mutex<Option<Arc<SePolicy>>> =
    Mutex::new(&SE_POLICY_CLASS, None);

use sync::shared::Shared;

#[derive(Clone)]
pub struct ProcSecAttr {
    pub current: String,
    pub exec: String,
    pub fscreate: String,
    pub sockcreate: String,
    pub keycreate: String,
    pub prev: String,
}

impl ProcSecAttr {
    pub fn new() -> Self {
        ProcSecAttr {
            current: String::from("u:r:kernel:s0"),
            exec: String::new(),
            fscreate: String::new(),
            sockcreate: String::new(),
            keycreate: String::new(),
            prev: String::from("u:r:kernel:s0"),
        }
    }
}

pub fn is_enforcing() -> bool {
    ENFORCING.load_relaxed() != 0
}

pub fn is_status_ino(ino: Ino) -> bool {
    ino == INO_STATUS
}

fn ensure_policy_loaded() -> Arc<SePolicy> {
    let existing = {
        let g = SE_POLICY.lock();
        match &*g {
            Some(p) => Some(p.clone()),
            None => None,
        }
    };
    match existing {
        Some(p) => p,
        None => Arc::new(empty_policy()),
    }
}

pub fn init() {
    {
        let mut g = STATUS_FRAMES.lock();
        if g.is_none() {
            if let Some(fr) = Frame::new_zeroed() {
                fr.store_u32_release(0, 1); // version = SELINUX_STATUS_VERSION (1)
                fr.store_u32_release(4, 0); // sequence = 0
                fr.store_u32_release(8, ENFORCING.load());
                fr.store_u32_release(12, POLICYLOAD.load());
                fr.store_u32_release(16, DENY_UNKNOWN.load());
                let mut v = Vec::with_capacity(1);
                v.push(Shared::new(fr));
                *g = Some(Arc::new(v));
            }
        }
    }
    let need_pol = SE_POLICY.lock().is_none();
    if need_pol {
        let ep = Arc::new(empty_policy());
        let mut pg = SE_POLICY.lock();
        if pg.is_none() {
            *pg = Some(ep);
        }
    }
}

fn bump_status_page() {
    let f_opt = STATUS_FRAMES.lock().clone();
    let Some(frames) = f_opt else { return; };
    if frames.is_empty() { return; }
    let fr = &frames[0];
    let old = SEQ_NO.load();
    let odd = old.wrapping_add(1) | 1;
    let even = odd.wrapping_add(1);
    fr.store_u32_release(4, odd);
    fr.store_u32_release(8, ENFORCING.load());
    fr.store_u32_release(12, POLICYLOAD.load());
    fr.store_u32_release(16, DENY_UNKNOWN.load());
    fr.store_u32_release(4, even);
    SEQ_NO.store(even);
}

pub fn status_mmap_frames() -> Option<Arc<Vec<Shared<Frame>>>> {
    STATUS_FRAMES.lock().clone()
}

pub fn current_proc_ctx() -> String {
    match current_process() {
        Some(p) => {
            let s = p.selinux.lock_irqsave().current.clone();
            if s.is_empty() { String::from("u:r:kernel:s0") } else { s }
        }
        None => String::from("u:r:kernel:s0"),
    }
}

pub fn current_proc_ctx_nul() -> Vec<u8> {
    let s = current_proc_ctx();
    let mut v = vfs::vops::vec_from_slice(s.as_str().as_bytes());
    v.push(0);
    v
}

pub fn copy_current_proc_ctx_nul(dst: &mut [u8]) -> (res: Option<usize>)
    ensures
        res.is_some() ==> res.unwrap() <= old(dst)@.len(),
{
    if let Some(p) = current_process() {
        let se = p.selinux.lock_irqsave();
        if !se.current.is_empty() {
            let b = se.current.as_str().as_bytes();
            let blen = b.len();
            if blen >= dst.len() {
                return None;
            }
            vfs::vops::slice_copy(&mut dst[..blen], b);
            dst[blen] = 0u8;
            return Some(blen + 1usize);
        }
    }
    let fb = b"u:r:kernel:s0";
    if fb.len() >= dst.len() {
        return None;
    }
    vfs::vops::slice_copy(&mut dst[..fb.len()], fb);
    dst[fb.len()] = 0u8;
    Some(fb.len() + 1usize)
}

pub fn current_sock_ctx() -> String {
    match current_process() {
        Some(p) => {
            let se = p.selinux.lock_irqsave();
            if !se.sockcreate.is_empty() {
                se.sockcreate.clone()
            } else if !se.current.is_empty() {
                se.current.clone()
            } else {
                String::from("u:r:kernel:s0")
            }
        }
        None => String::from("u:r:kernel:s0"),
    }
}

exec static FSCREATE_ACTIVE: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);

pub fn current_fscreate() -> Option<String> {
    if !FSCREATE_ACTIVE.load_relaxed() {
        return None;
    }
    let p = current_process()?;
    let fc = p.selinux.lock_irqsave().fscreate.clone();
    if fc.is_empty() { None } else { Some(fc) }
}

exec static GENFS_ACTIVE: sync::hooks::AtomicBoolCell = sync::hooks::AtomicBoolCell::new(false);

pub fn genfs_ctx(fs_name: &str, rel_path: Option<&str>) -> String {
    if GENFS_ACTIVE.load_relaxed() {
        if let Some(rp) = rel_path {
            let pol = ensure_policy_loaded();
            if let Some(ctx) = image_sec::selinux::lookup_genfs(&*pol, fs_name, rp) {
                return ctx;
            }
        }
    }
    String::from(default_fs_ctx(fs_name))
}

pub fn default_fs_ctx(fs_name: &str) -> &'static str {
    if vfs::vops::str_eq(fs_name, "proc") {
        "u:object_r:proc:s0"
    } else if vfs::vops::str_eq(fs_name, "sysfs") {
        "u:object_r:sysfs:s0"
    } else if vfs::vops::str_eq(fs_name, "tmpfs") || vfs::vops::str_eq(fs_name, "ramfs") {
        "u:object_r:tmpfs:s0"
    } else if vfs::vops::str_eq(fs_name, "devtmpfs") || vfs::vops::str_eq(fs_name, "devpts") {
        "u:object_r:device:s0"
    } else if vfs::vops::str_eq(fs_name, "cgroup") || vfs::vops::str_eq(fs_name, "cgroup2") {
        "u:object_r:cgroup:s0"
    } else if vfs::vops::str_eq(fs_name, "selinuxfs") {
        "u:object_r:selinuxfs:s0"
    } else if vfs::vops::str_eq(fs_name, "binder") {
        "u:object_r:binder_device:s0"
    } else if vfs::vops::str_eq(fs_name, "bpf") {
        "u:object_r:fs_bpf:s0"
    } else {
        "u:object_r:unlabeled:s0"
    }
}

fn policy_regulates_domain(pol: &SePolicy, src_ty: &str, class_id: u16) -> bool {
    let mut i: usize = 0;
    while i < pol.rules.len()
        invariant 0usize <= i <= pol.rules@.len(),
        decreases pol.rules@.len() - i,
    {
        let r = &pol.rules[i];
        if r.class_id == class_id && (vfs::vops::str_eq(r.src_type.as_str(), src_ty) || vfs::vops::str_eq(r.src_type.as_str(), "*")) {
            return true;
        }
        i += 1;
    }
    false
}

pub fn is_binary_policy_loaded() -> bool {
    ensure_policy_loaded().is_binary
}

pub fn check_access_ctx(src_ctx: &str, dst_ctx: &str, class_id: u16, perm_bit: u32) -> Result<(), i32> {
    if !is_enforcing() {
        return Ok(());
    }
    let Ok(s) = validate_sec_context(src_ctx.as_bytes()) else { return Err(EACCES); };
    let Ok(d) = validate_sec_context(dst_ctx.as_bytes()) else { return Err(EACCES); };
    let pol = ensure_policy_loaded();
    if !pol.is_binary && !pol.rules.is_empty() && !policy_regulates_domain(&*pol, s.ty.as_str(), class_id) {
        return Ok(());
    }
    let av = compute_kernel_access(
        &*pol,
        true,
        DENY_UNKNOWN.load() != 0,
        s.ty.as_str(),
        d.ty.as_str(),
        class_id,
        perm_bit,
        SEQ_NO.load(),
    );
    if (av.allowed & perm_bit) != perm_bit {
        crate::perm::audit_log(crate::perm::AUDIT_AVC, 0, -EACCES, class_id as u64, perm_bit as u64);
        return Err(EACCES);
    }
    Ok(())
}

/// avc_has_perm() for a class and permission named in the loaded binary
/// policy. Ok(true): the policy allows. Ok(false): the policy does not allow
/// (or no binary policy is loaded) but the denial is not enforced, because
/// SELinux or the source domain is permissive; the caller keeps its pre-policy
/// rules as a floor. Err(EACCES): denied while enforcing. Every denial is
/// logged ("avc:  denied" in kmsg plus the audit ring), as Linux logs denials
/// in permissive mode.
pub fn check_named(src_ctx: &str, dst_ctx: &str, cname: &str, pname: &str) -> (r: Result<bool, i32>)
    ensures
        match r { Ok(_) => true, Err(e) => e == EACCES },
{
    let pol = ensure_policy_loaded();
    if !pol.is_binary {
        return Ok(false);
    }
    let enforcing = is_enforcing();
    let s = match validate_sec_context(src_ctx.as_bytes()) {
        Ok(v) => v,
        Err(_) => return if enforcing { Err(EACCES) } else { Ok(false) },
    };
    let d = match validate_sec_context(dst_ctx.as_bytes()) {
        Ok(v) => v,
        Err(_) => return if enforcing { Err(EACCES) } else { Ok(false) },
    };
    let (cls, bit) = lookup_bin_class_perm(&*pol, cname, pname);
    let deny_unknown = DENY_UNKNOWN.load() != 0 || pol.bin_deny_unknown;
    let mut permissive_domain = false;
    let allowed = if cls == 0 || bit == 0 {
        !(deny_unknown || pol.bin_reject_unknown)
    } else {
        let av = compute_access(&*pol, true, deny_unknown, s.ty.as_str(), d.ty.as_str(), cls, bit, SEQ_NO.load());
        permissive_domain = (av.flags & SELINUX_AVD_FLAGS_PERMISSIVE) != 0;
        (av.allowed & bit) == bit
    };
    if allowed {
        return Ok(true);
    }
    let denies = enforcing && !permissive_domain;
    crate::perm::audit_log(crate::perm::AUDIT_AVC, 0, if denies { -EACCES } else { 0 }, cls as u64, bit as u64);
    let mut msg: Vec<u8> = Vec::new();
    vfs::vops::vec_extend_from_slice(&mut msg, b"avc:  denied  { ");
    vfs::vops::vec_extend_from_slice(&mut msg, pname.as_bytes());
    vfs::vops::vec_extend_from_slice(&mut msg, b" } scontext=");
    vfs::vops::vec_extend_from_slice(&mut msg, src_ctx.as_bytes());
    vfs::vops::vec_extend_from_slice(&mut msg, b" tcontext=");
    vfs::vops::vec_extend_from_slice(&mut msg, dst_ctx.as_bytes());
    vfs::vops::vec_extend_from_slice(&mut msg, b" tclass=");
    vfs::vops::vec_extend_from_slice(&mut msg, cname.as_bytes());
    vfs::vops::vec_extend_from_slice(&mut msg, if denies { b" permissive=0" } else { b" permissive=1" });
    crate::devices::kmsg_push(5, crate::time::now_ns() / 1000, msg.as_slice());
    if denies { Err(EACCES) } else { Ok(false) }
}

/// security_bprm_creds_for_exec(): with attr/exec set, the domain change at
/// execve needs process:transition (old -> new) and file:entrypoint
/// (new -> executable). Checked before the point of no return.
pub fn check_exec_transition(cur: &str, next: &str, file_ctx: &str) -> (r: Result<(), i32>)
    ensures
        match r { Ok(_) => true, Err(e) => e == EACCES },
{
    if next.is_empty() || vfs::vops::str_eq(cur, next) {
        return Ok(());
    }
    match check_named(cur, next, "process", "transition") {
        Err(e) => return Err(e),
        Ok(_) => {}
    }
    match check_named(next, file_ctx, "file", "entrypoint") {
        Err(e) => return Err(e),
        Ok(_) => {}
    }
    Ok(())
}

pub fn check_binder_call(src_ctx: &str, dst_ctx: &str) -> Result<(), i32> {
    check_access_ctx(src_ctx, dst_ctx, SECCLASS_BINDER, BINDER_PERM_CALL)
}

pub fn check_unix_connect(src_ctx: &str, dst_ctx: &str, is_stream: bool) -> Result<(), i32> {
    check_access_ctx(
        src_ctx,
        dst_ctx,
        if is_stream { SECCLASS_UNIX_STREAM_SOCKET } else { SECCLASS_UNIX_DGRAM_SOCKET },
        SOCK_PERM_CONNECTTO,
    )
}

pub fn proc_attr_read(pid: u32, attr_name: &str) -> Option<String> {
    let p = crate::process::find_process(pid)?;
    let se = p.selinux.lock_irqsave();
    let s = if vfs::vops::str_eq(attr_name, "current") {
        se.current.clone()
    } else if vfs::vops::str_eq(attr_name, "exec") {
        se.exec.clone()
    } else if vfs::vops::str_eq(attr_name, "fscreate") {
        se.fscreate.clone()
    } else if vfs::vops::str_eq(attr_name, "sockcreate") {
        se.sockcreate.clone()
    } else if vfs::vops::str_eq(attr_name, "keycreate") {
        se.keycreate.clone()
    } else if vfs::vops::str_eq(attr_name, "prev") {
        se.prev.clone()
    } else {
        return None;
    };
    Some(s)
}

pub fn proc_attr_write(pid: u32, attr_name: &str, data: &[u8]) -> Result<usize, i32> {
    let me = crate::process::current_process().ok_or(ESRCH)?;
    if me.pid != pid && !crate::perm::has(crate::perm::CAP_MAC_ADMIN) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
        return Err(EACCES);
    }
    let p = crate::process::find_process(pid).ok_or(ESRCH)?;
    let clear = data.is_empty()
        || (data.len() == 1 && (data[0] == 0 || data[0] == b'\n'));
    let val = if clear {
        if vfs::vops::str_eq(attr_name, "current") || vfs::vops::str_eq(attr_name, "prev") {
            return Err(EINVAL);
        }
        String::new()
    } else {
        let mut trim = data.len();
        while trim > 0 && (data[trim - 1] == 0 || data[trim - 1] == b'\n')
            invariant 0usize <= trim <= data@.len(),
            decreases trim,
        {
            trim -= 1;
        }
        let parts = validate_sec_context(&data[..trim])?;
        parts.canonical
    };
    let priv_ok = crate::perm::has(crate::perm::CAP_MAC_ADMIN)
        || crate::perm::has(crate::perm::CAP_SYS_ADMIN)
        || crate::perm::current_euid() == 0;
    let is_init_child_pre_exec = !me.did_exec.load()
        && *me.parent.lock_irqsave() == 1
        && {
            let exe = me.exe.lock_irqsave().clone();
            vfs::vops::str_eq(&exe, "/system/bin/init") || vfs::vops::str_eq(&exe, "/init")
        };
    let (is_app_process, parent_is_root) = if !priv_ok && !me.did_exec.load() {
        let exe = me.exe.lock_irqsave().clone();
        let app_proc = vfs::vops::str_eq(&exe, "/system/bin/app_process64")
            || vfs::vops::str_eq(&exe, "/system/bin/app_process32")
            || vfs::vops::str_eq(&exe, "/system/bin/app_process")
            || vfs::vops::str_eq(&exe, "/system/bin/zygote_next");
        let par_root = if app_proc {
            let par_pid = *me.parent.lock_irqsave();
            match crate::process::find_process(par_pid) {
                Some(pp) => pp.cred().euid == 0,
                None => false,
            }
        } else {
            false
        };
        (app_proc, par_root)
    } else {
        (false, false)
    };
    if is_binary_policy_loaded() {
        // selinux_setprocattr(): only a task may set its own attributes, and
        // when enforcing the policy (not euid or capabilities) decides.
        if me.pid != pid {
            return Err(EACCES);
        }
        let cur = p.selinux.lock_irqsave().current.clone();
        let perm = if vfs::vops::str_eq(attr_name, "current") {
            "setcurrent"
        } else if vfs::vops::str_eq(attr_name, "exec") {
            "setexec"
        } else if vfs::vops::str_eq(attr_name, "fscreate") {
            "setfscreate"
        } else if vfs::vops::str_eq(attr_name, "sockcreate") {
            "setsockcreate"
        } else if vfs::vops::str_eq(attr_name, "keycreate") {
            "setkeycreate"
        } else {
            return Err(EACCES);
        };
        let by_self = check_named(&cur, &cur, "process", perm)?;
        let by_trans = if vfs::vops::str_eq(attr_name, "current") && !vfs::vops::str_eq(&val, &cur) {
            check_named(&cur, &val, "process", "dyntransition")?
        } else {
            true
        };
        if by_self && by_trans {
            let mut se = p.selinux.lock_irqsave();
            if vfs::vops::str_eq(attr_name, "current") {
                se.prev = se.current.clone();
                se.current = val;
            } else if vfs::vops::str_eq(attr_name, "exec") {
                se.exec = val;
            } else if vfs::vops::str_eq(attr_name, "fscreate") {
                if !val.is_empty() {
                    FSCREATE_ACTIVE.store(true);
                }
                se.fscreate = val;
            } else if vfs::vops::str_eq(attr_name, "sockcreate") {
                se.sockcreate = val;
            } else {
                se.keycreate = val;
            }
            return Ok(data.len());
        }
        // Not allowed by the policy, but not enforced because SELinux (or this
        // domain) is permissive: the denial was logged and the pre-policy rules
        // below still decide. Deliberately stricter than Linux, which allows
        // the change, so a permissive boot cannot be used to self-label as an
        // arbitrary domain.
    }
    let mut se = p.selinux.lock_irqsave();
    if vfs::vops::str_eq(attr_name, "current") {
        let zygote_ok = !is_enforcing()
            && is_app_process
            && (vfs::vops::str_starts_with(&se.current, "u:r:zygote:")
                || vfs::vops::str_starts_with(&se.current, "u:r:webview_zygote:")
                || vfs::vops::str_starts_with(&se.current, "u:r:app_zygote:")
                || vfs::vops::str_starts_with(&se.current, "u:r:native_app_zygote:")
                || vfs::vops::str_starts_with(&se.current, "u:r:zygote_next:")
                || (parent_is_root && vfs::vops::str_eq(&se.current, "u:r:kernel:s0")))
            && !vfs::vops::str_starts_with(&val, "u:r:init:")
            && !vfs::vops::str_starts_with(&val, "u:r:kernel:")
            && !vfs::vops::str_starts_with(&val, "u:r:su:")
            && !vfs::vops::str_starts_with(&val, "u:r:servicemanager:")
            && !vfs::vops::str_starts_with(&val, "u:r:hwservicemanager:")
            && !vfs::vops::str_starts_with(&val, "u:r:vndservicemanager:");
        if !priv_ok && !zygote_ok && !vfs::vops::str_eq(&val, &se.current) {
            return Err(EACCES);
        }
        se.prev = se.current.clone();
        se.current = val;
    } else if vfs::vops::str_eq(attr_name, "exec") {
        if !clear && !priv_ok && !is_init_child_pre_exec && !vfs::vops::str_eq(&val, &se.current) {
            return Err(EACCES);
        }
        se.exec = val;
    } else if vfs::vops::str_eq(attr_name, "fscreate") {
        if !clear && !priv_ok && !vfs::vops::str_eq(&val, &se.current) {
            return Err(EACCES);
        }
        if !val.is_empty() {
            FSCREATE_ACTIVE.store(true);
        }
        se.fscreate = val;
    } else if vfs::vops::str_eq(attr_name, "sockcreate") {
        if !clear && !priv_ok && !vfs::vops::str_eq(&val, &se.current) {
            return Err(EACCES);
        }
        se.sockcreate = val;
    } else if vfs::vops::str_eq(attr_name, "keycreate") {
        if !clear && !priv_ok && !vfs::vops::str_eq(&val, &se.current) {
            return Err(EACCES);
        }
        se.keycreate = val;
    } else {
        return Err(EACCES);
    }
    Ok(data.len())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum SelinuxTxKind {
    Access,
    Create,
    Context,
    Member,
    Relabel,
}

pub struct SelinuxTx {
    id: u64,
    kind: SelinuxTxKind,
    resp: SpinLock<Vec<u8>>,
}

impl SelinuxTx {
    pub fn new(kind: SelinuxTxKind) -> Arc<Self> {
        Arc::new(SelinuxTx {
            id: NEXT_TX_ID.fetch_add(1),
            kind,
            resp: SpinLock::new(&SE_TX_CLASS, Vec::new()),
        })
    }

    pub fn eval_write(&self, data: &[u8]) -> Result<usize, i32> {
        let mut trim = data.len();
        while trim > 0 && (data[trim - 1] == 0 || data[trim - 1] == b'\n')
            invariant 0usize <= trim <= data@.len(),
            decreases trim,
        {
            trim -= 1;
        }
        let s = vfs::vops::bytes_slice_to_utf8_string(&data[..trim])?;
        let out_bytes: Vec<u8> = match self.kind {
            SelinuxTxKind::Context => {
                let parts = validate_sec_context(&data[..trim])?;
                let mut v = vfs::vops::vec_from_slice(parts.canonical.as_str().as_bytes());
                v.push(0);
                v
            }
            SelinuxTxKind::Access => {
                let toks = split_simple_ws(s.as_str().as_bytes());
                if toks.len() < 3 {
                    return Err(EINVAL);
                }
                let src = validate_sec_context(toks[0].as_str().as_bytes())?;
                let dst = validate_sec_context(toks[1].as_str().as_bytes())?;
                let cls_id = match vfs::vops::parse_u64_dec(toks[2].as_str().as_bytes()) {
                    Some(v) if v >= 1 && v <= u16::MAX as u64 => v as u16,
                    _ => return Err(EINVAL),
                };
                let req = if toks.len() >= 4 {
                    match vfs::vops::parse_u64_hex(toks[3].as_str().as_bytes()) {
                        Some(v) => v as u32,
                        None => u32::MAX,
                    }
                } else {
                    u32::MAX
                };
                let pol = ensure_policy_loaded();
                let av = compute_access(
                    &*pol,
                    pol.is_binary || is_enforcing(),
                    DENY_UNKNOWN.load() != 0,
                    src.ty.as_str(),
                    dst.ty.as_str(),
                    cls_id,
                    req,
                    SEQ_NO.load(),
                );
                let mut out_s = String::new();
                vfs::vops::push_hex_u64(&mut out_s, av.allowed as u64);
                out_s.push(' ');
                vfs::vops::push_hex_u64(&mut out_s, av.decided as u64);
                out_s.push(' ');
                vfs::vops::push_hex_u64(&mut out_s, av.auditallow as u64);
                out_s.push(' ');
                vfs::vops::push_hex_u64(&mut out_s, av.auditdeny as u64);
                out_s.push(' ');
                vfs::vops::push_dec_u64(&mut out_s, av.seqno as u64);
                out_s.push(' ');
                vfs::vops::push_hex_u64(&mut out_s, av.flags as u64);
                let mut v = vfs::vops::vec_from_slice(out_s.as_str().as_bytes());
                v.push(0);
                v
            }
            SelinuxTxKind::Create => {
                let toks = split_simple_ws(s.as_str().as_bytes());
                if toks.len() < 3 {
                    return Err(EINVAL);
                }
                let cls_id = match vfs::vops::parse_u64_dec(toks[2].as_str().as_bytes()) {
                    Some(v) if v >= 1 && v <= u16::MAX as u64 => v as u16,
                    _ => return Err(EINVAL),
                };
                let pol = ensure_policy_loaded();
                let newc = compute_create_context(&*pol, toks[0].as_str(), toks[1].as_str(), cls_id)?;
                let mut v = vfs::vops::vec_from_slice(newc.as_str().as_bytes());
                v.push(0);
                v
            }
            SelinuxTxKind::Member | SelinuxTxKind::Relabel => {
                let toks = split_simple_ws(s.as_str().as_bytes());
                if toks.len() < 3 {
                    return Err(EINVAL);
                }
                let _ = validate_sec_context(toks[0].as_str().as_bytes())?;
                let dst = validate_sec_context(toks[1].as_str().as_bytes())?;
                let mut v = vfs::vops::vec_from_slice(dst.canonical.as_str().as_bytes());
                v.push(0);
                v
            }
        };
        *self.resp.lock_irqsave() = out_bytes;
        Ok(data.len())
    }

    pub fn eval_read(&self, off: u64, buf: &mut [u8]) -> usize {
        let g = self.resp.lock_irqsave();
        let bytes = g.as_slice();
        if off >= bytes.len() as u64 || buf.is_empty() {
            return 0;
        }
        let s = off as usize;
        let avail = bytes.len() - s;
        let n = if buf.len() < avail { buf.len() } else { avail };
        vfs::vops::slice_copy(&mut buf[..n], &bytes[s..s + n]);
        n
    }
}

impl AnonFile for SelinuxTx {
    fn name(&self) -> &'static str { "[selinuxfs-tx]" }
    fn anon_id(&self) -> u64 { self.id }
    fn poll(&self) -> u16 { crate::anon::POLLIN | crate::anon::POLLOUT }
    fn seek_size(&self) -> Option<u64> { Some(self.resp.lock_irqsave().len() as u64) }
    fn read(&self, _buf: &mut [u8], _nonblock: bool) -> Result<i64, i32> { Err(EINVAL) }
    fn write(&self, _buf: &[u8], _nonblock: bool) -> Result<i64, i32> { Err(EINVAL) }
}

pub fn open_tx_ino(ino: Ino) -> Option<Arc<SelinuxTx>> {
    match ino {
        INO_ACCESS => Some(SelinuxTx::new(SelinuxTxKind::Access)),
        INO_CREATE => Some(SelinuxTx::new(SelinuxTxKind::Create)),
        INO_CONTEXT => Some(SelinuxTx::new(SelinuxTxKind::Context)),
        INO_MEMBER => Some(SelinuxTx::new(SelinuxTxKind::Member)),
        INO_RELABEL => Some(SelinuxTx::new(SelinuxTxKind::Relabel)),
        _ => None,
    }
}

fn split_simple_ws(b: &[u8]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i: usize = 0;
    let mut start: Option<usize> = None;
    let len = b.len();
    while i < len
        invariant
            0usize <= i <= len,
            len == b@.len(),
            start.is_some() ==> start.unwrap() < i,
        decreases len - i,
    {
        if b[i] == b' ' || b[i] == b'\t' {
            if let Some(s) = start {
                if let Ok(st) = vfs::vops::bytes_slice_to_utf8_string(&b[s..i]) {
                    out.push(st);
                }
                start = None;
            }
        } else if start.is_none() {
            start = Some(i);
        }
        i += 1;
    }
    if let Some(s) = start {
        if let Ok(st) = vfs::vops::bytes_slice_to_utf8_string(&b[s..len]) {
            out.push(st);
        }
    }
    out
}

pub struct SelinuxFs {
    sb_id: usize,
}

pub fn new_selinuxfs() -> Arc<SelinuxFs> {
    init();
    Arc::new(SelinuxFs {
        sb_id: vfs::alloc_sb_id(),
    })
}

fn se_attr(ino: Ino, mode: u32, nlink: u32, size: u64) -> Attr {
    Attr {
        ino,
        mode,
        nlink,
        uid: 0,
        gid: 0,
        size,
        blksize: 4096,
        blocks: 0,
        atime: 0,
        mtime: 0,
        ctime: 0,
        rdev: 0,
    }
}

fn dec_class_ino(ino: Ino, pol: &SePolicy) -> (res: Option<(usize, usize)>)
    ensures
        res.is_some() ==> res.unwrap().0 < (if pol.is_binary && pol.bin_classes@.len() > 0 { pol.bin_classes@.len() } else { SE_CLASSES@.len() }),
{
    if ino < INO_CLASS_BASE {
        return None;
    }
    let rel = ino - INO_CLASS_BASE;
    let ci = (rel / INO_CLASS_STRIDE) as usize;
    let sub = (rel % INO_CLASS_STRIDE) as usize;
    let cnt = if pol.is_binary && !pol.bin_classes.is_empty() {
        pol.bin_classes.len()
    } else {
        SE_CLASSES.len()
    };
    if ci < cnt {
        Some((ci, sub))
    } else {
        None
    }
}

fn enc_class_ino(ci: usize, sub: usize) -> Ino {
    INO_CLASS_BASE.saturating_add((ci as u64).saturating_mul(INO_CLASS_STRIDE)).saturating_add(sub as u64)
}

fn se_read_static_bytes(ino: Ino) -> Option<Vec<u8>> {
    let mut s = String::new();
    match ino {
        INO_ENFORCE => { vfs::vops::push_dec_u64(&mut s, ENFORCING.load() as u64); }
        INO_MLS => { s.push('1'); }
        INO_POLICYVERS => { vfs::vops::push_dec_u64(&mut s, SELINUX_POLICY_VERS as u64); }
        INO_DENY_UNKNOWN => { vfs::vops::push_dec_u64(&mut s, DENY_UNKNOWN.load() as u64); }
        INO_REJECT_UNKNOWN => { vfs::vops::push_dec_u64(&mut s, REJECT_UNKNOWN.load() as u64); }
        INO_CHECKREQPROT => { vfs::vops::push_dec_u64(&mut s, CHECKREQPROT.load() as u64); }
        INO_INIT_KERNEL => { s.push_str("u:r:kernel:s0\0"); }
        INO_INIT_FILE => { s.push_str("u:object_r:labeledfs:s0\0"); }
        INO_INIT_UNLABELED => { s.push_str("u:object_r:unlabeled:s0\0"); }
        INO_STATUS => {
            let mut b = [0u8; 20];
            if let Some(frames) = status_mmap_frames() {
                if !frames.is_empty() {
                    frames[0].read_bytes(0, &mut b);
                }
            }
            return Some(vfs::vops::vec_from_slice(&b));
        }
        _ => {
            let pol = ensure_policy_loaded();
            if let Some((ci, sub)) = dec_class_ino(ino, &*pol) {
                if pol.is_binary && !pol.bin_classes.is_empty() {
                    let bc = &pol.bin_classes[ci];
                    if sub == 1 {
                        vfs::vops::push_dec_u64(&mut s, bc.id as u64);
                    } else if sub >= 10 {
                        let pi = sub - 10;
                        if pi < bc.perms.len() {
                            let bit_val = bc.perms[pi].1;
                            let mut bit_idx: u32 = 1;
                            let mut b = bit_val;
                            while b > 1
                                decreases b,
                            {
                                b = b / 2;
                                bit_idx = bit_idx.saturating_add(1);
                            }
                            vfs::vops::push_dec_u64(&mut s, bit_idx as u64);
                        } else {
                            return None;
                        }
                    } else {
                        return None;
                    }
                } else {
                    let cid = SE_CLASSES[ci].1;
                    if sub == 1 {
                        vfs::vops::push_dec_u64(&mut s, cid as u64);
                    } else if sub >= 10 {
                        let plist = class_perms_list(cid);
                        let pi = sub - 10;
                        if pi < plist.len() {
                            let bit_val = plist[pi].1;
                            let mut bit_idx: u32 = 1;
                            let mut b = bit_val;
                            while b > 1
                                decreases b,
                            {
                                b = b / 2;
                                bit_idx = bit_idx.saturating_add(1);
                            }
                            vfs::vops::push_dec_u64(&mut s, bit_idx as u64);
                        } else {
                            return None;
                        }
                    } else {
                        return None;
                    }
                }
            } else {
                return None;
            }
        }
    }
    Some(vfs::vops::vec_from_slice(s.as_str().as_bytes()))
}

impl FileSystem for SelinuxFs {
    fn name(&self) -> &'static str { "selinuxfs" }
    fn sb_id(&self) -> usize { self.sb_id }
    fn root(&self) -> Ino { INO_ROOT }
    fn has_atime(&self) -> bool { false }
    fn lookup(&self, dir: Ino, name: &str) -> VfsResult<Ino> {
        if vfs::vops::str_eq(name, ".") {
            return Ok(dir);
        }
        if vfs::vops::str_eq(name, "..") {
            let pol = ensure_policy_loaded();
            if let Some((ci, sub)) = dec_class_ino(dir, &*pol) {
                return if sub == 0 { Ok(INO_CLASS_DIR) } else { Ok(enc_class_ino(ci, 0)) };
            }
            return Ok(INO_ROOT);
        }
        match dir {
            INO_ROOT => {
                if vfs::vops::str_eq(name, "enforce") { Ok(INO_ENFORCE) }
                else if vfs::vops::str_eq(name, "mls") { Ok(INO_MLS) }
                else if vfs::vops::str_eq(name, "policyvers") { Ok(INO_POLICYVERS) }
                else if vfs::vops::str_eq(name, "deny_unknown") { Ok(INO_DENY_UNKNOWN) }
                else if vfs::vops::str_eq(name, "reject_unknown") { Ok(INO_REJECT_UNKNOWN) }
                else if vfs::vops::str_eq(name, "checkreqprot") { Ok(INO_CHECKREQPROT) }
                else if vfs::vops::str_eq(name, "status") { Ok(INO_STATUS) }
                else if vfs::vops::str_eq(name, "load") { Ok(INO_LOAD) }
                else if vfs::vops::str_eq(name, "policy") { Ok(INO_POLICY) }
                else if vfs::vops::str_eq(name, "access") { Ok(INO_ACCESS) }
                else if vfs::vops::str_eq(name, "create") { Ok(INO_CREATE) }
                else if vfs::vops::str_eq(name, "context") { Ok(INO_CONTEXT) }
                else if vfs::vops::str_eq(name, "member") { Ok(INO_MEMBER) }
                else if vfs::vops::str_eq(name, "relabel") { Ok(INO_RELABEL) }
                else if vfs::vops::str_eq(name, "initial_contexts") { Ok(INO_INIT_CTX_DIR) }
                else if vfs::vops::str_eq(name, "class") { Ok(INO_CLASS_DIR) }
                else if vfs::vops::str_eq(name, "null") { Ok(INO_NULL) }
                else { Err(ENOENT) }
            }
            INO_INIT_CTX_DIR => {
                if vfs::vops::str_eq(name, "kernel") { Ok(INO_INIT_KERNEL) }
                else if vfs::vops::str_eq(name, "file") { Ok(INO_INIT_FILE) }
                else if vfs::vops::str_eq(name, "unlabeled") { Ok(INO_INIT_UNLABELED) }
                else { Err(ENOENT) }
            }
            INO_CLASS_DIR => {
                let pol = ensure_policy_loaded();
                if pol.is_binary && !pol.bin_classes.is_empty() {
                    let mut i: usize = 0;
                    while i < pol.bin_classes.len()
                        invariant 0usize <= i <= pol.bin_classes@.len(),
                        decreases pol.bin_classes@.len() - i,
                    {
                        if vfs::vops::str_eq(name, pol.bin_classes[i].name.as_str()) {
                            return Ok(enc_class_ino(i, 0));
                        }
                        i += 1;
                    }
                    Err(ENOENT)
                } else {
                    let mut i: usize = 0;
                    while i < SE_CLASSES.len()
                        invariant 0usize <= i <= SE_CLASSES@.len(),
                        decreases SE_CLASSES@.len() - i,
                    {
                        if vfs::vops::str_eq(name, SE_CLASSES[i].0) {
                            return Ok(enc_class_ino(i, 0));
                        }
                        i += 1;
                    }
                    Err(ENOENT)
                }
            }
            _ => {
                let pol = ensure_policy_loaded();
                let Some((ci, sub)) = dec_class_ino(dir, &*pol) else { return Err(ENOTDIR); };
                if sub == 0 {
                    if vfs::vops::str_eq(name, "index") { Ok(enc_class_ino(ci, 1)) }
                    else if vfs::vops::str_eq(name, "perms") { Ok(enc_class_ino(ci, 2)) }
                    else { Err(ENOENT) }
                } else if sub == 2 {
                    if pol.is_binary && !pol.bin_classes.is_empty() {
                        let perms = &pol.bin_classes[ci].perms;
                        let mut pi: usize = 0;
                        while pi < perms.len()
                            invariant 0usize <= pi <= perms@.len(),
                            decreases perms@.len() - pi,
                        {
                            if vfs::vops::str_eq(name, perms[pi].0.as_str()) {
                                return Ok(enc_class_ino(ci, 10usize.saturating_add(pi)));
                            }
                            pi += 1;
                        }
                        Err(ENOENT)
                    } else {
                        let plist = class_perms_list(SE_CLASSES[ci].1);
                        let mut pi: usize = 0;
                        while pi < plist.len()
                            invariant 0usize <= pi <= plist@.len(),
                            decreases plist@.len() - pi,
                        {
                            if vfs::vops::str_eq(name, plist[pi].0) {
                                return Ok(enc_class_ino(ci, 10usize.saturating_add(pi)));
                            }
                            pi += 1;
                        }
                        Err(ENOENT)
                    }
                } else {
                    Err(ENOTDIR)
                }
            }
        }
    }

    fn getattr(&self, ino: Ino) -> VfsResult<Attr> {
        if ino == INO_ROOT || ino == INO_INIT_CTX_DIR || ino == INO_CLASS_DIR {
            return Ok(se_attr(ino, S_IFDIR | 0o555, 2, 0));
        }
        let pol = ensure_policy_loaded();
        if let Some((ci, sub)) = dec_class_ino(ino, &*pol) {
            if sub == 0 || sub == 2 {
                return Ok(se_attr(ino, S_IFDIR | 0o555, 2, 0));
            }
            let plen = if pol.is_binary && !pol.bin_classes.is_empty() {
                pol.bin_classes[ci].perms.len()
            } else {
                class_perms_list(SE_CLASSES[ci].1).len()
            };
            if sub != 1 && (sub < 10 || sub - 10 >= plen) {
                return Err(ENOENT);
            }
            let sz = match se_read_static_bytes(ino) {
                Some(v) => v.len() as u64,
                None => 0,
            };
            return Ok(se_attr(ino, S_IFREG | 0o444, 1, sz));
        }
        let mode = match ino {
            INO_ENFORCE | INO_CHECKREQPROT => S_IFREG | 0o644,
            INO_LOAD => S_IFREG | 0o600,
            INO_ACCESS | INO_CREATE | INO_CONTEXT | INO_MEMBER | INO_RELABEL | INO_NULL => S_IFREG | 0o666,
            INO_MLS | INO_POLICYVERS | INO_DENY_UNKNOWN | INO_REJECT_UNKNOWN
            | INO_STATUS | INO_POLICY | INO_INIT_KERNEL | INO_INIT_FILE | INO_INIT_UNLABELED => S_IFREG | 0o444,
            _ => return Err(ENOENT),
        };
        let sz = if ino == INO_POLICY {
            ensure_policy_loaded().raw_blob.len() as u64
        } else {
            match se_read_static_bytes(ino) {
                Some(v) => v.len() as u64,
                None => 0,
            }
        };
        Ok(se_attr(ino, mode, 1, sz))
    }

    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> VfsResult<usize> {
        if ino == INO_POLICY {
            let pol = ensure_policy_loaded();
            let bytes = pol.raw_blob.as_slice();
            if off >= bytes.len() as u64 || buf.is_empty() {
                return Ok(0);
            }
            let s = off as usize;
            let avail = bytes.len() - s;
            let n = if buf.len() < avail { buf.len() } else { avail };
            vfs::vops::slice_copy(&mut buf[..n], &bytes[s..s + n]);
            return Ok(n);
        }
        let Some(bytes) = se_read_static_bytes(ino) else {
            if ino == INO_LOAD || ino == INO_NULL {
                return Ok(0);
            }
            return Err(EINVAL);
        };
        if off >= bytes.len() as u64 || buf.is_empty() {
            return Ok(0);
        }
        let s = off as usize;
        let avail = bytes.len() - s;
        let n = if buf.len() < avail { buf.len() } else { avail };
        vfs::vops::slice_copy(&mut buf[..n], &bytes[s..s + n]);
        Ok(n)
    }

    fn write(&self, ino: Ino, _off: u64, buf: &[u8]) -> VfsResult<usize> {
        if ino == INO_NULL {
            return Ok(buf.len());
        }
        if ino == INO_ENFORCE {
            if !crate::perm::has(crate::perm::CAP_MAC_ADMIN) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(EACCES);
            }
            let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(buf) else { return Err(EINVAL); };
            let t = vfs::vops::str_trim(s.as_str());
            let v = match vfs::vops::parse_u64_dec(t.as_bytes()) {
                Some(x) if x == 0 || x == 1 => x as u32,
                _ => return Err(EINVAL),
            };
            ENFORCING.store(v);
            bump_status_page();
            return Ok(buf.len());
        }
        if ino == INO_CHECKREQPROT {
            let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(buf) else { return Err(EINVAL); };
            let t = vfs::vops::str_trim(s.as_str());
            let v = match vfs::vops::parse_u64_dec(t.as_bytes()) {
                Some(x) if x == 0 || x == 1 => x as u32,
                _ => return Err(EINVAL),
            };
            CHECKREQPROT.store(v);
            return Ok(buf.len());
        }
        if ino == INO_LOAD {
            if !crate::perm::has(crate::perm::CAP_MAC_ADMIN) && !crate::perm::has(crate::perm::CAP_SYS_ADMIN) {
                return Err(EACCES);
            }
            let pol = Arc::new(parse_policy_load(buf)?);
            GENFS_ACTIVE.store(!pol.genfs.is_empty());
            if pol.is_binary {
                DENY_UNKNOWN.store(if pol.bin_deny_unknown { 1 } else { 0 });
                REJECT_UNKNOWN.store(if pol.bin_reject_unknown { 1 } else { 0 });
            } else {
                DENY_UNKNOWN.store(1);
                REJECT_UNKNOWN.store(0);
            }
            let _old = {
                let mut g = SE_POLICY.lock();
                let prev = match &*g {
                    Some(p) => Some(p.clone()),
                    None => None,
                };
                *g = Some(pol);
                prev
            };
            let _ = POLICYLOAD.fetch_add(1);
            bump_status_page();
            return Ok(buf.len());
        }
        Err(EACCES)
    }

    fn readdir(&self, dir: Ino) -> VfsResult<Vec<DirEntry>> {
        let mut v = Vec::new();
        v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        v.push(DirEntry { ino: INO_ROOT, name: String::from(".."), dtype: 4 });
        if dir == INO_ROOT {
            let items: [(&str, Ino, u8); 16] = [
                ("enforce", INO_ENFORCE, 8),
                ("mls", INO_MLS, 8),
                ("policyvers", INO_POLICYVERS, 8),
                ("deny_unknown", INO_DENY_UNKNOWN, 8),
                ("reject_unknown", INO_REJECT_UNKNOWN, 8),
                ("checkreqprot", INO_CHECKREQPROT, 8),
                ("status", INO_STATUS, 8),
                ("load", INO_LOAD, 8),
                ("policy", INO_POLICY, 8),
                ("access", INO_ACCESS, 8),
                ("create", INO_CREATE, 8),
                ("context", INO_CONTEXT, 8),
                ("member", INO_MEMBER, 8),
                ("relabel", INO_RELABEL, 8),
                ("null", INO_NULL, 8),
                ("initial_contexts", INO_INIT_CTX_DIR, 4),
            ];
            let mut i: usize = 0;
            while i < items.len()
                invariant 0usize <= i <= items@.len(),
                decreases items@.len() - i,
            {
                v.push(DirEntry { ino: items[i].1, name: String::from(items[i].0), dtype: items[i].2 });
                i += 1;
            }
            v.push(DirEntry { ino: INO_CLASS_DIR, name: String::from("class"), dtype: 4 });
            Ok(v)
        } else if dir == INO_INIT_CTX_DIR {
            v.push(DirEntry { ino: INO_INIT_KERNEL, name: String::from("kernel"), dtype: 8 });
            v.push(DirEntry { ino: INO_INIT_FILE, name: String::from("file"), dtype: 8 });
            v.push(DirEntry { ino: INO_INIT_UNLABELED, name: String::from("unlabeled"), dtype: 8 });
            Ok(v)
        } else if dir == INO_CLASS_DIR {
            let pol = ensure_policy_loaded();
            if pol.is_binary && !pol.bin_classes.is_empty() {
                let mut i: usize = 0;
                while i < pol.bin_classes.len()
                    invariant 0usize <= i <= pol.bin_classes@.len(),
                    decreases pol.bin_classes@.len() - i,
                {
                    v.push(DirEntry { ino: enc_class_ino(i, 0), name: pol.bin_classes[i].name.clone(), dtype: 4 });
                    i += 1;
                }
            } else {
                let mut i: usize = 0;
                while i < SE_CLASSES.len()
                    invariant 0usize <= i <= SE_CLASSES@.len(),
                    decreases SE_CLASSES@.len() - i,
                {
                    v.push(DirEntry { ino: enc_class_ino(i, 0), name: String::from(SE_CLASSES[i].0), dtype: 4 });
                    i += 1;
                }
            }
            Ok(v)
        } else {
            let pol = ensure_policy_loaded();
            let Some((ci, sub)) = dec_class_ino(dir, &*pol) else {
                return Err(ENOTDIR);
            };
            if sub == 0 {
                v.push(DirEntry { ino: enc_class_ino(ci, 1), name: String::from("index"), dtype: 8 });
                v.push(DirEntry { ino: enc_class_ino(ci, 2), name: String::from("perms"), dtype: 4 });
                Ok(v)
            } else if sub == 2 {
                if pol.is_binary && !pol.bin_classes.is_empty() {
                    let perms = &pol.bin_classes[ci].perms;
                    let mut pi: usize = 0;
                    while pi < perms.len()
                        invariant 0usize <= pi <= perms@.len(),
                        decreases perms@.len() - pi,
                    {
                        v.push(DirEntry { ino: enc_class_ino(ci, 10usize.saturating_add(pi)), name: perms[pi].0.clone(), dtype: 8 });
                        pi += 1;
                    }
                } else {
                    let plist = class_perms_list(SE_CLASSES[ci].1);
                    let mut pi: usize = 0;
                    while pi < plist.len()
                        invariant 0usize <= pi <= plist@.len(),
                        decreases plist@.len() - pi,
                    {
                        v.push(DirEntry { ino: enc_class_ino(ci, 10usize.saturating_add(pi)), name: String::from(plist[pi].0), dtype: 8 });
                        pi += 1;
                    }
                }
                Ok(v)
            } else {
                Err(ENOTDIR)
            }
        }
    }

    fn setattr(&self, _ino: Ino, a: &SetAttr) -> VfsResult<()> {
        if a.mode.is_none() && a.uid.is_none() && a.gid.is_none() {
            Ok(())
        } else {
            Err(EPERM)
        }
    }

    fn statfs(&self) -> StatFs {
        StatFs { fs_type: SELINUX_MAGIC, bsize: 4096, blocks: 0, bfree: 0, files: 0, ffree: 0, namelen: 255 }
    }

    fn fs_ctl(&self, _ino: Ino, _op: FsOp<'_>) -> VfsResult<FsOpReply> {
        Err(EOPNOTSUPP)
    }
}

} // verus!
