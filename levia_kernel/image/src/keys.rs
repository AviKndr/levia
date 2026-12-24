// SPDX-License-Identifier: Apache-2.0
//! Kernel Keyring service (security/keys/): add_key, request_key, keyctl, /proc/keys.
extern crate alloc;
use crate::process;
use crate::uaccess::{copy_from_user, copy_to_user, read_cstr};
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicU32Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::vops::{push_dec_u64, push_dec_u64_padded, push_hex_u64_padded, str_eq, vec_from_slice};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_sec::keys::*;
use image_sec::keys::EKEYEXPIRED;

verus! {

pub(crate) exec static KEY_MAXKEYS: AtomicU32Cell = AtomicU32Cell::new(200);
pub(crate) exec static KEY_MAXBYTES: AtomicU32Cell = AtomicU32Cell::new(20000);
pub(crate) exec static KEY_ROOT_MAXKEYS: AtomicU32Cell = AtomicU32Cell::new(1_000_000);
pub(crate) exec static KEY_ROOT_MAXBYTES: AtomicU32Cell = AtomicU32Cell::new(25_000_000);

fn copy_key_payload_user(plen: usize, payload_ptr: u64) -> (res: Result<Vec<u8>, i32>)
    requires
        plen <= KEY_MAX_PAYLOAD_LEN,
    ensures
        (plen > 0 && payload_ptr == 0u64) ==> res == Err::<Vec<u8>, i32>(EFAULT),
        res.is_ok() ==> res.unwrap()@.len() == plen,
{
    let mut payload: Vec<u8> = Vec::with_capacity(plen);
    if plen == 0 {
        return Ok(payload);
    }
    if payload_ptr == 0 {
        return Err(EFAULT);
    }
    let mut i: usize = 0;
    while i < plen
        invariant
            0 <= i <= plen <= KEY_MAX_PAYLOAD_LEN,
            payload@.len() == i,
        decreases plen - i,
    {
        payload.push(0u8);
        i += 1;
    }
    if copy_from_user(payload.as_mut_slice(), payload_ptr).is_err() {
        return Err(EFAULT);
    }
    Ok(payload)
}

fn copy_keyctl_out(uaddr: u64, data: &[u8], buflen: usize) -> (res: Result<i64, i32>)
    requires
        data@.len() <= i64::MAX as nat,
    ensures
        res.is_ok() ==> res.unwrap() == data@.len() as i64,
{
    if uaddr != 0 && buflen > 0 {
        let n = bounded_copy_len(data.len(), buflen);
        let mut out: Vec<u8> = Vec::with_capacity(n);
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n <= data@.len(),
                out@.len() == i,
            decreases n - i,
        {
            out.push(data[i]);
            i += 1;
        }
        if copy_to_user(uaddr, out.as_slice()).is_err() {
            return Err(EFAULT);
        }
    }
    Ok(data.len() as i64)
}

#[derive(Clone)]
struct KeyObj {
    serial: i32,
    key_type: String,
    desc: String,
    payload: Vec<u8>,
    children: Vec<i32>,
    key: Key,
    usage: u32,
}

struct KeyStore {
    next_serial: i32,
    keys: BTreeMap<i32, KeyObj>,
    uid_quota: Vec<(u32, usize, usize)>,
    /// tid -> thread keyring
    thread_rings: Vec<(u32, i32)>,
    /// pid -> process keyring
    proc_rings: Vec<(u32, i32)>,
    /// pid -> session keyring. Linux keeps it in the task's credentials
    /// (inherited at fork, replaced for the caller alone by
    /// KEYCTL_JOIN_SESSION_KEYRING), not per POSIX session.
    session_rings: Vec<(u32, i32)>,
    user_rings: Vec<(u32, i32)>,
    user_ses_rings: Vec<(u32, i32)>,
    named_ses_rings: Vec<(String, i32)>,
    persistent_rings: Vec<(u32, i32)>,
    reqkey_defl: Vec<(u32, i32)>,
}

pub open spec fn spec_vec_has_key(v: Seq<(u32, i32)>, k: u32) -> bool {
    exists|i: int| 0 <= i < v.len() && #[trigger] v[i].0 == k
}

fn vec_u32_i32_get(v: &Vec<(u32, i32)>, k: u32) -> (r: Option<i32>)
    ensures
        r.is_some() <==> spec_vec_has_key(v@, k),
        r.is_some() ==> exists|i: int| 0 <= i < v@.len() && #[trigger] v@[i] == (k, r.unwrap()),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).0 != k,
        decreases v@.len() - i,
    {
        if v[i].0 == k {
            return Some(v[i].1);
        }
        i += 1;
    }
    None
}

fn vec_u32_i32_set(v: &mut Vec<(u32, i32)>, k: u32, val: i32)
    ensures spec_vec_has_key(final(v)@, k),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].0 == k {
            v[i].1 = val;
            proof {
                assert(v@[i as int].0 == k);
            }
            return;
        }
        i += 1;
    }
    v.push((k, val));
    proof {
        assert(v@[v@.len() - 1].0 == k);
    }
}

/// Remove every binding for `k`.
fn vec_u32_i32_remove(v: &mut Vec<(u32, i32)>, k: u32)
    ensures
        !spec_vec_has_key(final(v)@, k),
        final(v)@.len() <= old(v)@.len(),
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            v@.len() <= old(v)@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).0 != k,
        decreases v@.len() - i,
    {
        if v[i].0 == k {
            let _ = v.remove(i);
        } else {
            i += 1;
        }
    }
}

fn vec_u32_i32_has_val(v: &Vec<(u32, i32)>, target: i32) -> (r: bool)
    ensures r <==> exists|i: int| 0 <= i < v@.len() && #[trigger] v@[i].1 == target,
{
    let mut i: usize = 0;
    while i < v.len()
        invariant
            0 <= i <= v@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] v@[j]).1 != target,
        decreases v@.len() - i,
    {
        if v[i].1 == target {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_str_i32_get(v: &Vec<(String, i32)>, k: &str) -> Option<i32> {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if str_eq(v[i].0.as_str(), k) {
            return Some(v[i].1);
        }
        i += 1;
    }
    None
}

fn vec_str_i32_has_val(v: &Vec<(String, i32)>, target: i32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].1 == target {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_i32_contains(v: &Vec<i32>, val: i32) -> bool {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == val {
            return true;
        }
        i += 1;
    }
    false
}

fn vec_i32_remove_val(v: &mut Vec<i32>, target: i32) {
    let mut i: usize = 0;
    while i < v.len()
        invariant 0 <= i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i] == target {
            let _ = v.remove(i);
        } else {
            i += 1;
        }
    }
}

fn format_uid_name(pfx: &str, uid: u32) -> String {
    let mut s = String::from(pfx);
    push_dec_u64(&mut s, uid as u64);
    s
}

fn push_padded_str_right(out: &mut String, s: &str, width: usize) {
    let sl = s.len();
    let mut pad = if width > sl { width - sl } else { 0 };
    while pad > 0
        decreases pad,
    {
        out.push(' ');
        pad -= 1;
    }
    out.push_str(s);
}

fn push_padded_str_left(out: &mut String, s: &str, width: usize) {
    out.push_str(s);
    let sl = s.len();
    let mut pad = if width > sl { width - sl } else { 0 };
    while pad > 0
        decreases pad,
    {
        out.push(' ');
        pad -= 1;
    }
}

impl KeyStore {
    const fn new() -> Self {
        KeyStore {
            next_serial: 3,
            keys: BTreeMap::new(),
            uid_quota: Vec::new(),
            thread_rings: Vec::new(),
            proc_rings: Vec::new(),
            session_rings: Vec::new(),
            user_rings: Vec::new(),
            user_ses_rings: Vec::new(),
            named_ses_rings: Vec::new(),
            persistent_rings: Vec::new(),
            reqkey_defl: Vec::new(),
        }
    }

    /// Linux copy_creds: the child starts with the parent's session keyring,
    /// and with no thread keyring (and, for a new process, no process
    /// keyring). Bindings left by an exited task with the same id go first.
    fn fork_bindings(&mut self, parent_pid: u32, child_pid: u32, child_tid: u32, new_proc: bool)
        ensures
            !spec_vec_has_key(final(self).thread_rings@, child_tid),
            new_proc ==> !spec_vec_has_key(final(self).proc_rings@, child_pid),
            new_proc ==> (spec_vec_has_key(final(self).session_rings@, child_pid)
                <==> spec_vec_has_key(old(self).session_rings@, parent_pid)),
    {
        vec_u32_i32_remove(&mut self.thread_rings, child_tid);
        if new_proc {
            vec_u32_i32_remove(&mut self.proc_rings, child_pid);
            match vec_u32_i32_get(&self.session_rings, parent_pid) {
                Some(r) => vec_u32_i32_set(&mut self.session_rings, child_pid, r),
                None => vec_u32_i32_remove(&mut self.session_rings, child_pid),
            }
        }
    }

    /// Drop a task's bindings: its thread keyring; with `process_too` the
    /// process keyring (exit, and execve as in prepare_exec_creds); with
    /// `session_too` the session keyring (exit only).
    fn drop_bindings(&mut self, pid: u32, tid: u32, process_too: bool, session_too: bool)
        ensures
            !spec_vec_has_key(final(self).thread_rings@, tid),
            process_too ==> !spec_vec_has_key(final(self).proc_rings@, pid),
            session_too ==> !spec_vec_has_key(final(self).session_rings@, pid),
    {
        vec_u32_i32_remove(&mut self.thread_rings, tid);
        if process_too {
            vec_u32_i32_remove(&mut self.proc_rings, pid);
        }
        if session_too {
            vec_u32_i32_remove(&mut self.session_rings, pid);
        }
    }

    fn get_key(&self, serial: i32) -> Option<&KeyObj> {
        self.keys.get(&serial)
    }

    fn has_key(&self, serial: i32) -> bool {
        self.keys.contains_key(&serial)
    }

    fn get_quota(&self, uid: u32) -> (usize, usize) {
        let mut i: usize = 0;
        while i < self.uid_quota.len()
            invariant 0 <= i <= self.uid_quota@.len(),
            decreases self.uid_quota@.len() - i,
        {
            if self.uid_quota[i].0 == uid {
                return (self.uid_quota[i].1, self.uid_quota[i].2);
            }
            i += 1;
        }
        (0, 0)
    }

    fn set_quota(&mut self, uid: u32, ck: usize, cb: usize) {
        let mut i: usize = 0;
        while i < self.uid_quota.len()
            invariant 0 <= i <= self.uid_quota@.len(),
            decreases self.uid_quota@.len() - i,
        {
            if self.uid_quota[i].0 == uid {
                self.uid_quota[i].1 = ck;
                self.uid_quota[i].2 = cb;
                return;
            }
            i += 1;
        }
        self.uid_quota.push((uid, ck, cb));
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn alloc_serial(&mut self) -> i32 {
        loop {
            if self.next_serial < 3 || self.next_serial > i32::MAX - 1 {
                self.next_serial = 3;
            }
            let s = self.next_serial;
            self.next_serial = next_serial_step(s);
            if !self.has_key(s) {
                return s;
            }
        }
    }

    fn create_keyring(&mut self, desc: &str, uid: u32, gid: u32) -> Result<i32, i32> {
        let (ck, cb) = self.get_quota(uid);
        let (q_keys, q_bytes) = if uid == 0 {
            (KEY_ROOT_MAXKEYS.load() as usize, KEY_ROOT_MAXBYTES.load() as usize)
        } else {
            (KEY_MAXKEYS.load() as usize, KEY_MAXBYTES.load() as usize)
        };
        let (nk, nb) = check_quota_charge(ck, cb, 0, q_keys, q_bytes)?;
        let serial = self.alloc_serial();
        self.set_quota(uid, nk, nb);
        self.keys.insert(
            serial,
            KeyObj {
                serial,
                key_type: String::from("keyring"),
                desc: String::from(desc),
                payload: Vec::new(),
                children: Vec::new(),
                key: Key {
                    kind: KeyKind::Keyring,
                    uid,
                    gid,
                    perm: DEFAULT_PERM,
                    flags: KEY_FLAG_INSTANTIATED,
                    expiry: 0,
                },
                usage: 1,
            },
        );
        Ok(serial)
    }

    fn resolve_keyring(&mut self, id: i32, create: bool, tid: u32, pid: u32, uid: u32, gid: u32) -> Result<i32, i32> {
        match id {
            KEY_SPEC_THREAD_KEYRING => {
                if let Some(s) = vec_u32_i32_get(&self.thread_rings, tid) {
                    if self.has_key(s) { return Ok(s); }
                }
                if !create { return Err(ENOKEY); }
                let s = self.create_keyring("_tid", uid, gid)?;
                vec_u32_i32_set(&mut self.thread_rings, tid, s);
                KEY_BINDINGS_USED.store(true);
                Ok(s)
            }
            KEY_SPEC_PROCESS_KEYRING => {
                if let Some(s) = vec_u32_i32_get(&self.proc_rings, pid) {
                    if self.has_key(s) { return Ok(s); }
                }
                if !create { return Err(ENOKEY); }
                let s = self.create_keyring("_pid", uid, gid)?;
                vec_u32_i32_set(&mut self.proc_rings, pid, s);
                KEY_BINDINGS_USED.store(true);
                Ok(s)
            }
            KEY_SPEC_SESSION_KEYRING => {
                if let Some(s) = vec_u32_i32_get(&self.session_rings, pid) {
                    if self.has_key(s) { return Ok(s); }
                }
                let uses = if let Some(s) = vec_u32_i32_get(&self.user_ses_rings, uid) {
                    s
                } else {
                    let u_ring = if let Some(u) = vec_u32_i32_get(&self.user_rings, uid) {
                        u
                    } else {
                        let uname = format_uid_name("_uid.", uid);
                        let u = self.create_keyring(uname.as_str(), uid, gid)?;
                        vec_u32_i32_set(&mut self.user_rings, uid, u);
                        u
                    };
                    let usname = format_uid_name("_uid_ses.", uid);
                    let us = self.create_keyring(usname.as_str(), uid, gid)?;
                    if let Some(uk) = self.keys.get_mut(&us) {
                        uk.children.push(u_ring);
                    }
                    vec_u32_i32_set(&mut self.user_ses_rings, uid, us);
                    us
                };
                vec_u32_i32_set(&mut self.session_rings, pid, uses);
                KEY_BINDINGS_USED.store(true);
                Ok(uses)
            }
            KEY_SPEC_USER_KEYRING => {
                if let Some(s) = vec_u32_i32_get(&self.user_rings, uid) {
                    if self.has_key(s) { return Ok(s); }
                }
                let uname = format_uid_name("_uid.", uid);
                let s = self.create_keyring(uname.as_str(), uid, gid)?;
                vec_u32_i32_set(&mut self.user_rings, uid, s);
                Ok(s)
            }
            KEY_SPEC_USER_SESSION_KEYRING => {
                if let Some(s) = vec_u32_i32_get(&self.user_ses_rings, uid) {
                    if self.has_key(s) { return Ok(s); }
                }
                let u_ring = match vec_u32_i32_get(&self.user_rings, uid) {
                    Some(s) if self.has_key(s) => s,
                    _ => {
                        let uname = format_uid_name("_uid.", uid);
                        let u = self.create_keyring(uname.as_str(), uid, gid)?;
                        vec_u32_i32_set(&mut self.user_rings, uid, u);
                        u
                    }
                };
                let usname = format_uid_name("_uid_ses.", uid);
                let s = self.create_keyring(usname.as_str(), uid, gid)?;
                if let Some(sk) = self.keys.get_mut(&s) {
                    sk.children.push(u_ring);
                }
                vec_u32_i32_set(&mut self.user_ses_rings, uid, s);
                Ok(s)
            }
            KEY_SPEC_GROUP_KEYRING | KEY_SPEC_REQKEY_AUTH_KEY => Err(EINVAL),
            s if s <= 0 => Err(EINVAL),
            s => {
                let now = crate::time::realtime_ns() / 1_000_000_000;
                let Some(k) = self.get_key(s) else { return Err(ENOKEY) };
                check_key_state_bits(k.key.flags, k.key.expiry, now)?;
                Ok(s)
            }
        }
    }

    #[verifier::exec_allows_no_decreases_clause]
    fn is_possessed(&self, target: i32, tid: u32, pid: u32, uid: u32, gid: u32) -> bool {
        let now = crate::time::realtime_ns() / 1_000_000_000;
        let mut stack: Vec<(i32, usize)> = Vec::new();
        if let Some(r) = vec_u32_i32_get(&self.thread_rings, tid) { stack.push((r, 0)); }
        if let Some(r) = vec_u32_i32_get(&self.proc_rings, pid) { stack.push((r, 0)); }
        if let Some(r) = vec_u32_i32_get(&self.session_rings, pid) { stack.push((r, 0)); }
        if let Some(r) = vec_u32_i32_get(&self.user_rings, uid) { stack.push((r, 0)); }
        if let Some(r) = vec_u32_i32_get(&self.user_ses_rings, uid) { stack.push((r, 0)); }
        while !stack.is_empty() {
            let (ring, depth) = stack.pop().unwrap();
            if ring == target {
                return true;
            }
            if depth > KEY_MAX_RING_DEPTH {
                continue;
            }
            let Some(r) = self.get_key(ring) else { continue };
            if !r.key.check_possession_node(uid, gid, now) {
                continue;
            }
            let mut ci: usize = 0;
            while ci < r.children.len()
                decreases r.children@.len() - ci,
            {
                let cid = r.children[ci];
                if cid == target {
                    if let Some(tk) = self.get_key(cid) {
                        if tk.key.check_possession_node(uid, gid, now) {
                            return true;
                        }
                    }
                } else if depth < usize::MAX {
                    stack.push((cid, depth + 1));
                }
                ci += 1;
            }
        }
        false
    }

    fn link_child(&mut self, parent_id: i32, child_id: i32) -> Result<(), i32> {
        if !self.has_key(child_id) { return Err(ENOKEY); }
        let Some(pk) = self.keys.get_mut(&parent_id) else { return Err(ENOKEY) };
        if !pk.key.is_keyring() { return Err(ENOTDIR); }
        if !vec_i32_contains(&pk.children, child_id) {
            pk.children.push(child_id);
        }
        Ok(())
    }

    fn search_ring(&self, ring: i32, ktype: &str, desc: &str, depth: usize, now: u64, uid: u32, gid: u32, pos: bool) -> Result<i32, i32>
        decreases (if depth <= KEY_MAX_RING_DEPTH { (KEY_MAX_RING_DEPTH as int) + 1 - (depth as int) } else { 0int }),
    {
        if depth > KEY_MAX_RING_DEPTH || depth == usize::MAX { return Err(ENOKEY); }
        let Some(r) = self.get_key(ring) else { return Err(ENOKEY) };
        r.key.check_perm(uid, gid, pos, KEY_NEED_SEARCH, now)?;
        let mut best_err = ENOKEY;
        let mut ci: usize = 0;
        while ci < r.children.len()
            invariant
                0 <= ci <= r.children@.len(),
                depth <= KEY_MAX_RING_DEPTH,
                depth < usize::MAX,
            decreases r.children@.len() - ci,
        {
            let cid = r.children[ci];
            if let Some(k) = self.get_key(cid) {
                if str_eq(k.key_type.as_str(), ktype) && str_eq(k.desc.as_str(), desc) {
                    match k.key.check_search_candidate(uid, gid, pos, now) {
                        Ok(()) => return Ok(cid),
                        Err(EKEYREVOKED) => {
                            best_err = EKEYREVOKED;
                            ci += 1;
                            continue;
                        }
                        Err(EKEYEXPIRED) => {
                            if best_err == ENOKEY { best_err = EKEYEXPIRED; }
                            ci += 1;
                            continue;
                        }
                        Err(EACCES) => {
                            if best_err == ENOKEY { best_err = EACCES; }
                            ci += 1;
                            continue;
                        }
                        Err(_) => {
                            ci += 1;
                            continue;
                        }
                    }
                }
                if k.key.check_search_keyring(uid, gid, pos, now) {
                    match self.search_ring(cid, ktype, desc, depth + 1, now, uid, gid, pos) {
                        Ok(hit) => return Ok(hit),
                        Err(e) => {
                            if e != ENOKEY && best_err == ENOKEY {
                                best_err = e;
                            }
                        }
                    }
                }
            }
            ci += 1;
        }
        Err(best_err)
    }

    fn key_is_referenced(&self, cid: i32) -> bool {
        let k_ids = vfs::vops::btree_keys(&self.keys);
        let mut ki: usize = 0;
        while ki < k_ids.len()
            invariant 0 <= ki <= k_ids@.len(),
            decreases k_ids@.len() - ki,
        {
            if let Some(ko) = self.keys.get(&k_ids[ki]) {
                if vec_i32_contains(&ko.children, cid) {
                    return true;
                }
            }
            ki += 1;
        }
        vec_u32_i32_has_val(&self.thread_rings, cid)
            || vec_u32_i32_has_val(&self.proc_rings, cid)
            || vec_u32_i32_has_val(&self.session_rings, cid)
            || vec_u32_i32_has_val(&self.user_rings, cid)
            || vec_u32_i32_has_val(&self.user_ses_rings, cid)
            || vec_str_i32_has_val(&self.named_ses_rings, cid)
            || vec_u32_i32_has_val(&self.persistent_rings, cid)
    }

    fn unlink_everywhere(&mut self, target: i32) {
        let k_ids = vfs::vops::btree_keys(&self.keys);
        let mut parents: Vec<i32> = Vec::new();
        let mut ki: usize = 0;
        while ki < k_ids.len()
            invariant 0 <= ki <= k_ids@.len(),
            decreases k_ids@.len() - ki,
        {
            let k = k_ids[ki];
            if let Some(ko) = self.keys.get(&k) {
                if vec_i32_contains(&ko.children, target) {
                    parents.push(k);
                }
            }
            ki += 1;
        }
        let mut pi: usize = 0;
        while pi < parents.len()
            invariant 0 <= pi <= parents@.len(),
            decreases parents@.len() - pi,
        {
            if let Some(pk) = self.keys.get_mut(&parents[pi]) {
                vec_i32_remove_val(&mut pk.children, target);
            }
            pi += 1;
        }
    }
}

exec static KEYS_CLASS: LockClass = LockClass::new("keys_store");
exec static STORE: SpinLock<KeyStore> = SpinLock::new(&KEYS_CLASS, KeyStore::new());

/// Set once any thread, process or session keyring binding exists, so clone,
/// exec and exit skip the store lock on systems that never use keyrings.
exec static KEY_BINDINGS_USED: AtomicBoolCell = AtomicBoolCell::new(false);

/// Keyring bindings for a new task (see `KeyStore::fork_bindings`).
pub fn on_clone(parent_pid: u32, child_pid: u32, child_tid: u32, new_proc: bool) {
    if !KEY_BINDINGS_USED.load() {
        return;
    }
    let mut sg = STORE.lock_irqsave();
    let st = &mut *sg;
    st.fork_bindings(parent_pid, child_pid, child_tid, new_proc);
}

/// Drop a task's bindings at exit or execve (see `KeyStore::drop_bindings`).
pub fn drop_task_bindings(pid: u32, tid: u32, process_too: bool, session_too: bool) {
    if !KEY_BINDINGS_USED.load() {
        return;
    }
    let mut sg = STORE.lock_irqsave();
    let st = &mut *sg;
    st.drop_bindings(pid, tid, process_too, session_too);
}

fn caller_ids() -> (u32, u32, u32, u32) {
    let tid = match process::current_thread() {
        Some(t) => t.tid,
        None => 1,
    };
    let pid = match process::current_process() {
        Some(ref x) => x.pid,
        None => 1,
    };
    let cr = crate::perm::current();
    (tid, pid, cr.fsuid, cr.fsgid)
}

pub fn sys_add_key(type_ptr: u64, desc_ptr: u64, payload_ptr: u64, plen: usize, ringid: i32) -> Result<i64, i32> {
    if plen > KEY_MAX_PAYLOAD_LEN { return Err(EINVAL); }
    let ktype = read_cstr(type_ptr, KEY_TYPE_MAX_LEN)?;
    let kind = Key::parse_kind(ktype.as_str().as_bytes())?;
    let desc = read_cstr(desc_ptr, KEY_DESC_MAX_LEN)?;
    if desc.is_empty() { return Err(EINVAL); }
    validate_payload_len(kind, plen)?;
    let payload = copy_key_payload_user(plen, payload_ptr)?;
    let (tid, pid, uid, gid) = caller_ids();
    let now = crate::time::realtime_ns() / 1_000_000_000;
    let mut sg = STORE.lock_irqsave();
    let st = &mut *sg;
    let dest = st.resolve_keyring(ringid, true, tid, pid, uid, gid)?;
    let dest_pos = st.is_possessed(dest, tid, pid, uid, gid);
    let dest_children = {
        let Some(dk) = st.get_key(dest) else { return Err(ENOKEY) };
        if !dk.key.is_keyring() { return Err(ENOTDIR); }
        dk.key.check_perm(uid, gid, dest_pos, KEY_NEED_WRITE, now)?;
        let mut copy_c: Vec<i32> = Vec::with_capacity(dk.children.len());
        let mut i: usize = 0;
        while i < dk.children.len()
            invariant 0 <= i <= dk.children@.len(),
            decreases dk.children@.len() - i,
        {
            copy_c.push(dk.children[i]);
            i += 1;
        }
        copy_c
    };

    // Update existing key of same type & desc if linked in dest keyring
    let mut existing_hit: Option<i32> = None;
    let mut ci: usize = 0;
    while ci < dest_children.len()
        invariant 0 <= ci <= dest_children@.len(),
        decreases dest_children@.len() - ci,
    {
        let cid = dest_children[ci];
        if let Some(k) = st.get_key(cid) {
            if str_eq(k.key_type.as_str(), ktype.as_str())
                && str_eq(k.desc.as_str(), desc.as_str())
                && (k.key.flags & KEY_FLAG_REVOKED) == 0
            {
                existing_hit = Some(cid);
                break;
            }
        }
        ci += 1;
    }
    if let Some(existing) = existing_hit {
        let existing_pos = st.is_possessed(existing, tid, pid, uid, gid);
        let (kuid, old_len) = {
            let Some(k) = st.get_key(existing) else { return Err(ENOKEY) };
            k.key.check_perm(uid, gid, existing_pos, KEY_NEED_WRITE, now)?;
            (k.key.uid, k.payload.len())
        };
        let (ck, cb) = st.get_quota(kuid);
        let q_bytes = if kuid == 0 {
            KEY_ROOT_MAXBYTES.load() as usize
        } else {
            KEY_MAXBYTES.load() as usize
        };
        let nb = delta_quota_charge(cb, old_len, payload.len(), q_bytes)?;
        st.set_quota(kuid, ck, nb);
        if let Some(ek) = st.keys.get_mut(&existing) {
            ek.payload = payload;
        }
        return Ok(existing as i64);
    }

    // Reclaim revoked keys of the same (type, desc) replaced in `dest` (keyctl02 GC check).
    let mut revoked_ids: Vec<i32> = Vec::new();
    let mut ri: usize = 0;
    while ri < dest_children.len()
        invariant 0 <= ri <= dest_children@.len(),
        decreases dest_children@.len() - ri,
    {
        let cid = dest_children[ri];
        if let Some(k) = st.get_key(cid) {
            if str_eq(k.key_type.as_str(), ktype.as_str())
                && str_eq(k.desc.as_str(), desc.as_str())
                && (k.key.flags & KEY_FLAG_REVOKED) != 0
            {
                revoked_ids.push(cid);
            }
        }
        ri += 1;
    }
    if !revoked_ids.is_empty() {
        if let Some(dk) = st.keys.get_mut(&dest) {
            let mut j: usize = 0;
            while j < dk.children.len()
                invariant 0 <= j <= dk.children@.len(),
                decreases dk.children@.len() - j,
            {
                let cid = dk.children[j];
                if vec_i32_contains(&revoked_ids, cid) {
                    let _ = dk.children.remove(j);
                } else {
                    j += 1;
                }
            }
        }
        let mut rvi: usize = 0;
        while rvi < revoked_ids.len()
            invariant 0 <= rvi <= revoked_ids@.len(),
            decreases revoked_ids@.len() - rvi,
        {
            let cid = revoked_ids[rvi];
            if !st.key_is_referenced(cid) {
                if let Some(rk) = st.keys.remove(&cid) {
                    let (ck, cb) = st.get_quota(rk.key.uid);
                    let next_q = release_quota_charge(ck, cb, rk.payload.len());
                    st.set_quota(rk.key.uid, next_q.0, next_q.1);
                }
            }
            rvi += 1;
        }
    }

    let (ck, cb) = st.get_quota(uid);
    let (q_keys, q_bytes) = if uid == 0 {
        (KEY_ROOT_MAXKEYS.load() as usize, KEY_ROOT_MAXBYTES.load() as usize)
    } else {
        (KEY_MAXKEYS.load() as usize, KEY_MAXBYTES.load() as usize)
    };
    let (nk, nb) = check_quota_charge(ck, cb, payload.len(), q_keys, q_bytes)?;
    st.set_quota(uid, nk, nb);
    let serial = st.alloc_serial();
    st.keys.insert(
        serial,
        KeyObj {
            serial,
            key_type: ktype,
            desc,
            payload,
            children: Vec::new(),
            key: Key {
                kind,
                uid,
                gid,
                perm: DEFAULT_PERM,
                flags: KEY_FLAG_INSTANTIATED,
                expiry: 0,
            },
            usage: 1,
        },
    );
    st.link_child(dest, serial)?;
    Ok(serial as i64)
}

pub fn sys_request_key(type_ptr: u64, desc_ptr: u64, callout_ptr: u64, dest_ringid: i32) -> Result<i64, i32> {
    let ktype = read_cstr(type_ptr, 32)?;
    if ktype.is_empty() { return Err(EINVAL); }
    let kind = match Key::parse_kind(ktype.as_str().as_bytes()) {
        Ok(k) => k,
        Err(EPERM) => return Err(EPERM),
        Err(_) => KeyKind::User,
    };
    let desc = read_cstr(desc_ptr, 4096)?;
    if desc.is_empty() { return Err(EINVAL); }
    if callout_ptr != 0 {
        let _ = read_cstr(callout_ptr, 4096)?;
    }
    let (tid, pid, uid, gid) = caller_ids();
    let now = crate::time::realtime_ns() / 1_000_000_000;
    let mut sg = STORE.lock_irqsave();
    let st = &mut *sg;
    let explicit_dest = if dest_ringid != 0 {
        let d = st.resolve_keyring(dest_ringid, true, tid, pid, uid, gid)?;
        let Some(dk) = st.get_key(d) else { return Err(ENOKEY) };
        if !dk.key.is_keyring() { return Err(ENOTDIR); }
        Some(d)
    } else {
        None
    };
    let mut best_err = ENOKEY;
    let specs: [i32; 4] = [
        KEY_SPEC_THREAD_KEYRING,
        KEY_SPEC_PROCESS_KEYRING,
        KEY_SPEC_SESSION_KEYRING,
        KEY_SPEC_USER_KEYRING,
    ];
    let mut si: usize = 0;
    while si < 4
        invariant 0 <= si <= 4usize,
        decreases 4usize - si,
    {
        let spec = specs[si];
        if let Ok(ring) = st.resolve_keyring(spec, false, tid, pid, uid, gid) {
            match st.search_ring(ring, ktype.as_str(), desc.as_str(), 0, now, uid, gid, true) {
                Ok(found) => {
                    if let Some(dest) = explicit_dest {
                        let found_pos = st.is_possessed(found, tid, pid, uid, gid);
                        let Some(fk) = st.get_key(found) else { return Err(ENOKEY) };
                        fk.key.check_perm(uid, gid, found_pos, KEY_NEED_LINK, now)?;
                        let dest_pos = st.is_possessed(dest, tid, pid, uid, gid);
                        let Some(dk) = st.get_key(dest) else { return Err(ENOKEY) };
                        dk.key.check_perm(uid, gid, dest_pos, KEY_NEED_WRITE, now)?;
                        st.link_child(dest, found)?;
                    }
                    return Ok(found as i64);
                }
                Err(e) => {
                    if e != ENOKEY && best_err == ENOKEY {
                        best_err = e;
                    }
                }
            }
        }
        si += 1;
    }
    if best_err != ENOKEY {
        return Err(best_err);
    }
    if callout_ptr != 0 {
        let dest = if let Some(d) = explicit_dest {
            d
        } else {
            let defl = match vec_u32_i32_get(&st.reqkey_defl, tid) {
                Some(v) => v,
                None => 0,
            };
            match defl {
                1 => st.resolve_keyring(KEY_SPEC_THREAD_KEYRING, true, tid, pid, uid, gid)?,
                2 => st.resolve_keyring(KEY_SPEC_PROCESS_KEYRING, true, tid, pid, uid, gid)?,
                3 | 7 => st.resolve_keyring(KEY_SPEC_SESSION_KEYRING, true, tid, pid, uid, gid)?,
                4 => st.resolve_keyring(KEY_SPEC_USER_KEYRING, true, tid, pid, uid, gid)?,
                5 => st.resolve_keyring(KEY_SPEC_USER_SESSION_KEYRING, true, tid, pid, uid, gid)?,
                _ => {
                    let mut hit: Option<i32> = None;
                    let mut sj: usize = 0;
                    while sj < 4
                        invariant 0 <= sj <= 4usize,
                        decreases 4usize - sj,
                    {
                        if let Ok(r) = st.resolve_keyring(specs[sj], false, tid, pid, uid, gid) {
                            hit = Some(r);
                            break;
                        }
                        sj += 1;
                    }
                    match hit {
                        Some(r) => r,
                        None => st.resolve_keyring(KEY_SPEC_SESSION_KEYRING, true, tid, pid, uid, gid)?,
                    }
                }
            }
        };
        let dest_pos = st.is_possessed(dest, tid, pid, uid, gid);
        {
            let Some(dk) = st.get_key(dest) else { return Err(ENOKEY) };
            if !dk.key.is_keyring() { return Err(ENOTDIR); }
            dk.key.check_perm(uid, gid, dest_pos, KEY_NEED_WRITE, now)?;
        }
        let (ck, cb) = st.get_quota(uid);
        let (q_keys, q_bytes) = if uid == 0 {
            (KEY_ROOT_MAXKEYS.load() as usize, KEY_ROOT_MAXBYTES.load() as usize)
        } else {
            (KEY_MAXKEYS.load() as usize, KEY_MAXBYTES.load() as usize)
        };
        if let Ok((nk, nb)) = check_quota_charge(ck, cb, 0, q_keys, q_bytes) {
            st.set_quota(uid, nk, nb);
            let serial = st.alloc_serial();
            st.keys.insert(
                serial,
                KeyObj {
                    serial,
                    key_type: ktype,
                    desc,
                    payload: Vec::new(),
                    children: Vec::new(),
                    key: Key {
                        kind,
                        uid,
                        gid,
                        perm: DEFAULT_PERM,
                        flags: KEY_FLAG_INSTANTIATED | KEY_FLAG_NEGATIVE,
                        expiry: now.saturating_add(60),
                    },
                    usage: 1,
                },
            );
            st.link_child(dest, serial)?;
        }
    }
    Err(ENOKEY)
}

pub fn sys_keyctl(cmd: u32, arg2: u64, arg3: u64, arg4: u64, arg5: u64) -> Result<i64, i32> {
    let cmd = validate_keyctl_cmd(cmd)?;
    let (tid, pid, uid, gid) = caller_ids();
    let now = crate::time::realtime_ns() / 1_000_000_000;
    match cmd {
        KEYCTL_GET_KEYRING_ID => {
            let id = arg2 as i32;
            let create = arg3 != 0;
            let mut sg = STORE.lock_irqsave();
            Ok(sg.resolve_keyring(id, create, tid, pid, uid, gid)? as i64)
        }
        KEYCTL_JOIN_SESSION_KEYRING => {
            let name = if arg2 != 0 { Some(read_cstr(arg2, KEY_DESC_MAX_LEN)?) } else { None };
            if let Some(ref n) = name {
                let nb = n.as_str().as_bytes();
                if nb.len() > 0 && nb[0] == b'.' {
                    return Err(EPERM);
                }
            }
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let ring = match name {
                Some(n) => {
                    if let Some(existing) = vec_str_i32_get(&st.named_ses_rings, n.as_str()) {
                        let pos = st.is_possessed(existing, tid, pid, uid, gid);
                        let Some(ek) = st.get_key(existing) else { return Err(ENOKEY) };
                        ek.key.check_perm(uid, gid, pos, KEY_NEED_SEARCH, now)?;
                        existing
                    } else {
                        let s = st.create_keyring(n.as_str(), uid, gid)?;
                        st.named_ses_rings.push((n, s));
                        s
                    }
                }
                None => st.create_keyring("_ses", uid, gid)?,
            };
            vec_u32_i32_set(&mut st.session_rings, pid, ring);
            KEY_BINDINGS_USED.store(true);
            Ok(ring as i64)
        }
        KEYCTL_UPDATE => {
            let id = arg2 as i32;
            let plen = arg4 as usize;
            validate_update_payload_len(plen)?;
            let data = copy_key_payload_user(plen, arg3)?;
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(id, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(target, tid, pid, uid, gid);
            let (kuid, old_len) = {
                let Some(k) = st.get_key(target) else { return Err(ENOKEY) };
                if k.key.is_keyring() { return Err(EOPNOTSUPP); }
                k.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
                (k.key.uid, k.payload.len())
            };
            let (ck, cb) = st.get_quota(kuid);
            let q_bytes = if kuid == 0 {
                KEY_ROOT_MAXBYTES.load() as usize
            } else {
                KEY_MAXBYTES.load() as usize
            };
            let nb = delta_quota_charge(cb, old_len, data.len(), q_bytes)?;
            st.set_quota(kuid, ck, nb);
            if let Some(tk) = st.keys.get_mut(&target) {
                tk.payload = data;
            }
            Ok(0)
        }
        KEYCTL_REVOKE => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(target, tid, pid, uid, gid);
            let Some(tk) = st.keys.get_mut(&target) else { return Err(ENOKEY) };
            tk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
            tk.key.flags |= KEY_FLAG_REVOKED;
            Ok(0)
        }
        KEYCTL_CHOWN => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            check_chown_access(uid)?;
            let (old_uid, plen) = {
                let Some(k) = st.get_key(target) else { return Err(ENOKEY) };
                (k.key.uid, k.payload.len())
            };
            let nuid = arg3 as i32;
            let ngid = arg4 as i32;
            if nuid != -1 && (nuid as u32) != old_uid {
                let nu = nuid as u32;
                let (nk, nb) = st.get_quota(nu);
                let (q_keys, q_bytes) = if nu == 0 {
                    (KEY_ROOT_MAXKEYS.load() as usize, KEY_ROOT_MAXBYTES.load() as usize)
                } else {
                    (KEY_MAXKEYS.load() as usize, KEY_MAXBYTES.load() as usize)
                };
                let next_new = check_quota_charge(nk, nb, plen, q_keys, q_bytes)?;
                let (ok, ob) = st.get_quota(old_uid);
                let next_old = release_quota_charge(ok, ob, plen);
                st.set_quota(old_uid, next_old.0, next_old.1);
                st.set_quota(nu, next_new.0, next_new.1);
            }
            let Some(tk) = st.keys.get_mut(&target) else { return Err(ENOKEY) };
            if nuid != -1 { tk.key.uid = nuid as u32; }
            if ngid != -1 { tk.key.gid = ngid as u32; }
            Ok(0)
        }
        KEYCTL_SETPERM => {
            let new_perm = arg3 as u32;
            if (new_perm & !KEY_PERM_MASK) != 0 { return Err(EINVAL); }
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(target, tid, pid, uid, gid);
            let has_admin = crate::perm::has(crate::perm::CAP_SYS_ADMIN);
            let Some(tk) = st.keys.get_mut(&target) else { return Err(ENOKEY) };
            check_setperm_access(&tk.key, uid, gid, pos, new_perm, has_admin, now)?;
            tk.key.perm = new_perm;
            Ok(0)
        }
        KEYCTL_DESCRIBE => {
            let desc_str = {
                let mut sg = STORE.lock_irqsave();
                let st = &mut *sg;
                let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
                let pos = st.is_possessed(target, tid, pid, uid, gid);
                let Some(k) = st.get_key(target) else { return Err(ENOKEY) };
                k.key.check_perm(uid, gid, pos, KEY_NEED_VIEW, now)?;
                let mut out = String::from(k.key_type.as_str());
                out.push(';');
                push_dec_u64(&mut out, k.key.uid as u64);
                out.push(';');
                push_dec_u64(&mut out, k.key.gid as u64);
                out.push(';');
                push_hex_u64_padded(&mut out, k.key.perm as u64, 8, false);
                out.push(';');
                out.push_str(k.desc.as_str());
                out.push('\0');
                out
            };
            let bs = desc_str.as_str().as_bytes();
            if bs.len() > (i64::MAX as usize) {
                return Err(EINVAL);
            }
            copy_keyctl_out(arg3, bs, arg4 as usize)
        }
        KEYCTL_CLEAR => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(target, tid, pid, uid, gid);
            let Some(tk) = st.keys.get_mut(&target) else { return Err(ENOKEY) };
            if !tk.key.is_keyring() { return Err(ENOTDIR); }
            tk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
            tk.children.clear();
            Ok(0)
        }
        KEYCTL_LINK => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let key_id = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let ring_id = st.resolve_keyring(arg3 as i32, true, tid, pid, uid, gid)?;
            if key_id == ring_id { return Err(EDEADLK_OR_EINVAL); }
            let spos = st.is_possessed(key_id, tid, pid, uid, gid);
            {
                let Some(sk) = st.get_key(key_id) else { return Err(ENOKEY) };
                sk.key.check_perm(uid, gid, spos, KEY_NEED_LINK, now)?;
            }
            let pos = st.is_possessed(ring_id, tid, pid, uid, gid);
            {
                let Some(dk) = st.get_key(ring_id) else { return Err(ENOKEY) };
                if !dk.key.is_keyring() { return Err(ENOTDIR); }
                dk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
            }
            st.link_child(ring_id, key_id)?;
            Ok(0)
        }
        KEYCTL_UNLINK => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let key_id = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let ring_id = st.resolve_keyring(arg3 as i32, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(ring_id, tid, pid, uid, gid);
            let Some(rk) = st.keys.get_mut(&ring_id) else { return Err(ENOKEY) };
            if !rk.key.is_keyring() { return Err(ENOTDIR); }
            rk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
            vec_i32_remove_val(&mut rk.children, key_id);
            Ok(0)
        }
        KEYCTL_SEARCH => {
            let ktype = read_cstr(arg3, 32)?;
            let desc = read_cstr(arg4, 4096)?;
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let ring_id = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let ring_pos = st.is_possessed(ring_id, tid, pid, uid, gid);
            let found = st.search_ring(ring_id, ktype.as_str(), desc.as_str(), 0, now, uid, gid, ring_pos)?;
            let dest_id = arg5 as i32;
            if dest_id != 0 {
                let dest = st.resolve_keyring(dest_id, true, tid, pid, uid, gid)?;
                let found_pos = st.is_possessed(found, tid, pid, uid, gid);
                {
                    let Some(fk) = st.get_key(found) else { return Err(ENOKEY) };
                    fk.key.check_perm(uid, gid, found_pos, KEY_NEED_LINK, now)?;
                }
                let pos = st.is_possessed(dest, tid, pid, uid, gid);
                {
                    let Some(dk) = st.get_key(dest) else { return Err(ENOKEY) };
                    if !dk.key.is_keyring() { return Err(ENOTDIR); }
                    dk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
                }
                st.link_child(dest, found)?;
            }
            Ok(found as i64)
        }
        KEYCTL_READ => {
            let data = {
                let mut sg = STORE.lock_irqsave();
                let st = &mut *sg;
                let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
                let pos = st.is_possessed(target, tid, pid, uid, gid);
                let Some(k) = st.get_key(target) else { return Err(ENOKEY) };
                k.key.check_perm(uid, gid, pos, KEY_NEED_READ, now)?;
                if k.key.is_keyring() {
                    let cs = k.children.as_slice();
                    if cs.len() > usize::MAX / 4 {
                        return Err(EINVAL);
                    }
                    encode_children_serials(cs)
                } else {
                    vec_from_slice(k.payload.as_slice())
                }
            };
            if data.len() > (i64::MAX as usize) {
                return Err(EINVAL);
            }
            copy_keyctl_out(arg3, data.as_slice(), arg4 as usize)
        }
        KEYCTL_SET_TIMEOUT => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(target, tid, pid, uid, gid);
            let Some(tk) = st.keys.get_mut(&target) else { return Err(ENOKEY) };
            tk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
            tk.key.expiry = if arg3 == 0 { 0 } else { now.saturating_add(arg3) };
            Ok(0)
        }
        KEYCTL_INVALIDATE => {
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let target = st.resolve_keyring(arg2 as i32, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(target, tid, pid, uid, gid);
            let mut rel: Option<(u32, usize)> = None;
            if let Some(tk) = st.keys.get_mut(&target) {
                tk.key.check_perm(uid, gid, pos, KEY_NEED_WRITE, now)?;
                tk.key.flags |= KEY_FLAG_INVALIDATED;
                rel = Some((tk.key.uid, tk.payload.len()));
            }
            st.unlink_everywhere(target);
            let _ = st.keys.remove(&target);
            if let Some((kuid, plen)) = rel {
                let (ck, cb) = st.get_quota(kuid);
                let next_q = release_quota_charge(ck, cb, plen);
                st.set_quota(kuid, next_q.0, next_q.1);
            }
            Ok(0)
        }
        KEYCTL_GET_PERSISTENT => {
            let target_uid = if arg2 as i32 == -1 { uid } else { arg2 as u32 };
            check_get_persistent_access(target_uid, uid)?;
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let dest = st.resolve_keyring(arg3 as i32, true, tid, pid, uid, gid)?;
            let ring = if let Some(p) = vec_u32_i32_get(&st.persistent_rings, target_uid) {
                p
            } else {
                let pdesc = format_uid_name("_persistent.", target_uid);
                let p = st.create_keyring(pdesc.as_str(), target_uid, gid)?;
                vec_u32_i32_set(&mut st.persistent_rings, target_uid, p);
                p
            };
            st.link_child(dest, ring)?;
            Ok(ring as i64)
        }
        KEYCTL_SET_REQKEY_KEYRING => {
            let req = arg2 as i32;
            validate_reqkey_default(req)?;
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let old = match vec_u32_i32_get(&st.reqkey_defl, tid) {
                Some(v) => v,
                None => 0,
            };
            match req {
                -1 => return Ok(old as i64),
                0 | 4 | 5 | 7 => {}
                1 => { let _ = st.resolve_keyring(KEY_SPEC_THREAD_KEYRING, true, tid, pid, uid, gid)?; }
                2 => { let _ = st.resolve_keyring(KEY_SPEC_PROCESS_KEYRING, true, tid, pid, uid, gid)?; }
                3 => { let _ = st.resolve_keyring(KEY_SPEC_SESSION_KEYRING, true, tid, pid, uid, gid)?; }
                _ => return Err(EINVAL),
            }
            vec_u32_i32_set(&mut st.reqkey_defl, tid, req);
            Ok(old as i64)
        }
        KEYCTL_INSTANTIATE | KEYCTL_NEGATE | KEYCTL_ASSUME_AUTHORITY => Err(EINVAL),
        KEYCTL_SESSION_TO_PARENT => {
            // keyctl_session_to_parent(): the caller's session keyring, which it
            // must be able to link, becomes its parent's. The parent must not be
            // init, must be single-threaded, and must have the caller's effective
            // ids as its real, effective and saved ids; both keyrings must belong
            // to the caller's euid. Linux applies it when the parent next returns
            // to user space; here it applies at once. Nothing else in the parent's
            // credentials (its Landlock domain included) changes.
            let me = match process::current_process() {
                Some(p) => p,
                None => return Err(EPERM),
            };
            let ppid = *me.parent.lock_irqsave();
            let parent = if ppid > 1 { process::find_process(ppid) } else { None };
            let (p_single, pc) = match parent {
                Some(ref pp) => (pp.threads.lock_irqsave().len() == 1, Some(pp.cred())),
                None => (false, None),
            };
            let cr = crate::perm::current();
            let mut sg = STORE.lock_irqsave();
            let st = &mut *sg;
            let ring = st.resolve_keyring(KEY_SPEC_SESSION_KEYRING, false, tid, pid, uid, gid)?;
            let pos = st.is_possessed(ring, tid, pid, uid, gid);
            let ring_uid = {
                let Some(k) = st.get_key(ring) else { return Err(ENOKEY) };
                k.key.check_perm(uid, gid, pos, KEY_NEED_LINK, now)?;
                k.key.uid
            };
            let Some(pc) = pc else { return Err(EPERM) };
            if !p_single {
                return Err(EPERM);
            }
            let p_ring = vec_u32_i32_get(&st.session_rings, ppid);
            if p_ring == Some(ring) {
                return Ok(0);
            }
            if pc.uid != cr.euid || pc.euid != cr.euid || pc.suid != cr.euid
                || pc.gid != cr.egid || pc.egid != cr.egid || pc.sgid != cr.egid
            {
                return Err(EPERM);
            }
            if ring_uid != cr.euid {
                return Err(EPERM);
            }
            if let Some(pr) = p_ring {
                if let Some(pk) = st.get_key(pr) {
                    if pk.key.uid != cr.euid {
                        return Err(EPERM);
                    }
                }
            }
            vec_u32_i32_set(&mut st.session_rings, ppid, ring);
            KEY_BINDINGS_USED.store(true);
            Ok(0)
        }
        _ => Err(EOPNOTSUPP),
    }
}

const EDEADLK_OR_EINVAL: i32 = 35;

pub fn proc_keys() -> String {
    let sg_g = STORE.lock_irqsave();
    let sg = &*sg_g;
    let mut s = String::new();
    let k_ids = vfs::vops::btree_keys(&sg.keys);
    let mut ki: usize = 0;
    while ki < k_ids.len()
        invariant 0 <= ki <= k_ids@.len(),
        decreases k_ids@.len() - ki,
    {
        let k_opt = sg.keys.get(&k_ids[ki]);
        ki += 1;
        let Some(k) = k_opt else { continue; };
        let mut fl = String::new();
        fl.push(if (k.key.flags & KEY_FLAG_INSTANTIATED) != 0 { 'I' } else { ' ' });
        fl.push(if (k.key.flags & KEY_FLAG_REVOKED) != 0 { 'R' } else { ' ' });
        fl.push(if (k.key.flags & KEY_FLAG_DEAD) != 0 { 'D' } else { ' ' });
        let exp = if k.key.expiry == 0 { "perm" } else { "10m" };
        let dlen = if k.key.is_keyring() { k.children.len() } else { k.payload.len() };
        push_hex_u64_padded(&mut s, (k.serial as u32) as u64, 8, false);
        s.push(' ');
        s.push_str(fl.as_str());
        s.push_str("--- ");
        push_dec_u64_padded(&mut s, k.usage as u64, 5, ' ');
        s.push(' ');
        push_padded_str_right(&mut s, exp, 4);
        s.push(' ');
        push_hex_u64_padded(&mut s, k.key.perm as u64, 8, false);
        s.push(' ');
        push_dec_u64_padded(&mut s, k.key.uid as u64, 5, ' ');
        s.push(' ');
        push_dec_u64_padded(&mut s, k.key.gid as u64, 5, ' ');
        s.push(' ');
        push_padded_str_left(&mut s, k.key_type.as_str(), 10);
        s.push(' ');
        s.push_str(k.desc.as_str());
        s.push_str(": ");
        push_dec_u64(&mut s, dlen as u64);
        s.push('\n');
    }
    s
}

pub fn proc_key_users() -> String {
    let sg_g = STORE.lock_irqsave();
    let sg = &*sg_g;
    let mut by_uid: Vec<(u32, usize, usize)> = Vec::new();
    let k_ids = vfs::vops::btree_keys(&sg.keys);
    let mut ki: usize = 0;
    while ki < k_ids.len()
        invariant 0 <= ki <= k_ids@.len(),
        decreases k_ids@.len() - ki,
    {
        let k_opt = sg.keys.get(&k_ids[ki]);
        ki += 1;
        let Some(k) = k_opt else { continue; };
        let uid = k.key.uid;
        let plen = k.payload.len();
        let mut found = false;
        let mut j: usize = 0;
        while j < by_uid.len()
            invariant 0 <= j <= by_uid@.len(),
            decreases by_uid@.len() - j,
        {
            if by_uid[j].0 == uid {
                by_uid[j].1 = by_uid[j].1.saturating_add(1);
                by_uid[j].2 = by_uid[j].2.saturating_add(plen);
                found = true;
                break;
            }
            j += 1;
        }
        if !found {
            by_uid.push((uid, 1, plen));
        }
    }
    let mut s = String::new();
    let mut ui: usize = 0;
    while ui < by_uid.len()
        invariant 0 <= ui <= by_uid@.len(),
        decreases by_uid@.len() - ui,
    {
        let (uid, cnt, bytes) = by_uid[ui];
        let (q_keys, q_bytes) = if uid == 0 {
            (KEY_ROOT_MAXKEYS.load() as usize, KEY_ROOT_MAXBYTES.load() as usize)
        } else {
            (KEY_MAXKEYS.load() as usize, KEY_MAXBYTES.load() as usize)
        };
        push_dec_u64_padded(&mut s, uid as u64, 5, ' ');
        s.push_str(": ");
        push_dec_u64_padded(&mut s, cnt as u64, 5, ' ');
        s.push(' ');
        push_dec_u64(&mut s, cnt as u64);
        s.push('/');
        push_dec_u64(&mut s, cnt as u64);
        s.push(' ');
        push_dec_u64(&mut s, cnt as u64);
        s.push('/');
        push_dec_u64(&mut s, q_keys as u64);
        s.push(' ');
        push_dec_u64(&mut s, bytes as u64);
        s.push('/');
        push_dec_u64(&mut s, q_bytes as u64);
        s.push('\n');
        ui += 1;
    }
    s
}

} // verus!
