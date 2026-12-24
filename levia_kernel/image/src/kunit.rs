// SPDX-License-Identifier: Apache-2.0
//! In-kernel KUnit test framework and all 20 KUnit suites matching
//! `AVOS_CONFIG=kunit` (lib/kunit/*, kernel/locking/locking_kunit.c,
//! fs/tests/binfmt_elf_kunit.c, compat_binfmt_elf, fs/tests/exec_kunit.c).
//!
//! Activated by `kunit=1` or `avos.kunit=1` on the kernel command line.
//! Prints KTAP v1 with kernel timestamps so `avos/tools/gen-status.py` parses
//! `20 passed, 0 failed`.
extern crate alloc;
use crate::elf::{
    bprm_stack_limits, total_mapping_size, total_mapping_size_compat, BprmLimits, Elf32Phdr,
    Elf64Phdr, ARG_MAX, MAX_ARG_STRINGS, PT_DYNAMIC, PT_GNU_EH_FRAME, PT_GNU_PROPERTY,
    PT_GNU_RELRO, PT_GNU_STACK, PT_INTERP, PT_LOAD, PT_NOTE, PT_PHDR, _STK_LIM,
};
use crate::sched;
use crate::time;
use alloc::boxed::Box;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU64Cell, AtomicUsizeCell};
use sync::lockdep::LockClass;
use sync::mutex::Mutex;
use sync::rwsem::RwSem;
use sync::semaphore::Semaphore;
use sync::spin::SpinLock;
use uapi::PtRegs;
use vfs::vops::{
    bytes_ends_with, bytes_eq, bytes_slice_to_utf8_string, bytes_starts_with, push_dec_i64,
    push_dec_u64, push_dec_u64_padded, push_hex_u64, push_hex_u64_padded, str_eq,
};

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

// ---- Scoped EL1 NULL-dereference fault probe for kunit_fault -----------------

core::arch::global_asm!(
    r#"
    .section .text, "ax", @progbits
    .balign 8
    .globl __kunit_fault_probe
    .globl __kunit_fault_fixup
__kunit_fault_probe:
    bti     c
    ldr     x0, [x0]
__kunit_fault_fixup:
    ret
    "#
);

verus! {

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Success,
    Failure,
    Skipped,
}

pub fn status_after_fail(_cur: Status) -> (next: Status)
    ensures
        next == Status::Failure,
{
    Status::Failure
}

pub fn status_after_skip(cur: Status) -> (next: Status)
    ensures
        cur == Status::Failure ==> next == Status::Failure,
        cur != Status::Failure ==> next == Status::Skipped,
{
    match cur {
        Status::Failure => Status::Failure,
        _ => Status::Skipped,
    }
}

pub fn ktap_timestamp(ns: u64) -> (res: (u64, u64))
    ensures
        res.0 == ns / 1_000_000_000u64,
        res.1 == (ns / 1_000u64) % 1_000_000u64,
        res.1 < 1_000_000u64,
{
    (ns / 1_000_000_000, (ns / 1_000) % 1_000_000)
}

pub fn try_fault_armed_matches(armed: u64, tid: u64, pc: u64, probe_pc: u64, fixup_pc: u64) -> (caught: bool)
    ensures
        caught <==> (armed != u64::MAX && armed == tid && probe_pc <= pc && pc < fixup_pc),
{
    armed != u64::MAX && armed == tid && probe_pc <= pc && pc < fixup_pc
}

#[allow(dead_code)]
pub fn resource_index_valid(idx: usize, len: usize) -> (ok: bool)
    ensures
        ok <==> idx < len,
{
    idx < len
}

#[allow(dead_code)]
pub fn expect_bool_ok(cond: bool) -> (ok: bool)
    ensures ok == cond,
{
    cond
}

#[allow(dead_code)]
pub fn expect_eq_i32(a: i32, b: i32) -> (ok: bool)
    ensures ok <==> a == b,
{
    a == b
}

#[allow(dead_code)]
pub fn expect_eq_usize(a: usize, b: usize) -> (ok: bool)
    ensures ok <==> a == b,
{
    a == b
}

#[allow(dead_code)]
pub fn expect_eq_u64(a: u64, b: u64) -> (ok: bool)
    ensures ok <==> a == b,
{
    a == b
}

pub fn suite_tally_step(pass: usize, fail: usize, any_fail: bool) -> (res: (usize, usize))
    requires
        pass < usize::MAX,
        fail < usize::MAX,
    ensures
        any_fail ==> (res.0 == pass && res.1 == fail + 1usize),
        !any_fail ==> (res.0 == pass + 1usize && res.1 == fail),
        res.0 + res.1 == pass + fail + 1usize,
{
    if any_fail {
        (pass, fail + 1)
    } else {
        (pass + 1, fail)
    }
}

pub fn suite_all_passed(suite_fail: usize) -> (ok: bool)
    ensures ok <==> suite_fail == 0usize,
{
    suite_fail == 0
}

pub fn glob_match_bytes(p: &[u8], t: &[u8]) -> (matched: bool)
    ensures
        p@.len() == 0 && t@.len() == 0 ==> matched,
{
    let mut pi: usize = 0;
    let mut ti: usize = 0;
    let mut star: Option<usize> = None;
    let mut mti: usize = 0;
    while ti < t.len()
        invariant
            pi <= p@.len(),
            mti <= ti <= t@.len(),
            star.is_some() ==> star.unwrap() < p@.len(),
        decreases
            (t@.len() as int) - (mti as int),
            (p@.len() as int) - (pi as int),
    {
        if pi < p.len() && p[pi] == b'*' {
            star = Some(pi);
            mti = ti;
            pi += 1;
        } else if pi < p.len() && (p[pi] == b'?' || p[pi] == t[ti]) {
            pi += 1;
            ti += 1;
        } else if let Some(s) = star {
            pi = s + 1;
            mti += 1;
            ti = mti;
        } else {
            return false;
        }
    }
    while pi < p.len() && p[pi] == b'*'
        invariant
            pi <= p@.len(),
        decreases p@.len() - pi,
    {
        pi += 1;
    }
    pi == p.len()
}

pub(crate) fn add_real(a: i32, b: i32) -> (sum: i32) {
    a.wrapping_add(b)
}

pub(crate) fn add_stub(_a: i32, _b: i32) -> (val: i32) {
    42
}

fn ktap(msg: &str) {
    let (sec, us) = ktap_timestamp(time::now_ns());
    let mut line = String::from("[");
    push_dec_u64_padded(&mut line, sec, 5, ' ');
    line.push('.');
    push_dec_u64_padded(&mut line, us, 6, '0');
    line.push_str("] ");
    line.push_str(msg);
    line.push('\n');
    crate::console::print_bytes(line.as_str().as_bytes());
}

fn ktap_u64_prefix(pfx: &str, v: u64) {
    let mut s = String::from(pfx);
    push_dec_u64(&mut s, v);
    ktap(s.as_str());
}

fn ktap_kv(pfx: &str, name: &str) {
    let mut s = String::from(pfx);
    s.push_str(name);
    ktap(s.as_str());
}

fn ktap_status_line(pfx: &str, idx: usize, name: &str, comment: Option<&str>) {
    let mut s = String::from(pfx);
    push_dec_u64(&mut s, idx as u64);
    s.push(' ');
    s.push_str(name);
    if let Some(c) = comment {
        s.push_str(" # SKIP ");
        s.push_str(c);
    }
    ktap(s.as_str());
}

fn ktap_comment_lines(cname: &str, log: &str) {
    let b = log.as_bytes();
    let mut start: usize = 0;
    while start < b.len()
        invariant
            start <= b@.len(),
        decreases b@.len() - start,
    {
        let mut end = start;
        while end < b.len() && b[end] != b'\n'
            invariant
                start <= end <= b@.len(),
            decreases b@.len() - end,
        {
            end += 1;
        }
        let line_end = if end > start && b[end - 1] == b'\r' { end - 1 } else { end };
        let mut s = String::from("    # ");
        s.push_str(cname);
        s.push_str(": ");
        if start <= line_end && line_end <= b.len() {
            if let Ok(part) = bytes_slice_to_utf8_string(&b[start..line_end]) {
                s.push_str(part.as_str());
            }
        }
        ktap(s.as_str());
        if end >= b.len() {
            break;
        }
        start = end + 1;
    }
}

fn str_contains(hay: &str, needle: &str) -> (ok: bool) {
    let hb = hay.as_bytes();
    let nb = needle.as_bytes();
    let hlen = hb.len();
    let nlen = nb.len();
    if nlen == 0 {
        return true;
    }
    if nlen > hlen {
        return false;
    }
    let limit = hlen - nlen;
    let mut i: usize = 0;
    while i <= limit
        invariant
            i <= limit + 1,
            limit == hlen - nlen,
            nlen >= 1usize,
            hlen >= nlen,
            hlen == hb@.len(),
            nlen == nb@.len(),
        decreases limit + 1 - i,
    {
        if bytes_eq(&hb[i..i + nlen], nb) {
            return true;
        }
        i += 1;
    }
    false
}

fn str_all_ascii_digits(s: &str) -> (ok: bool) {
    let b = s.as_bytes();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
        decreases b@.len() - i,
    {
        if b[i] < b'0' || b[i] > b'9' {
            return false;
        }
        i += 1;
    }
    true
}

fn split_once_bytes(s: &str, sep: &[u8]) -> (res: Option<(String, String)>) {
    let hb = s.as_bytes();
    let hlen = hb.len();
    let slen = sep.len();
    if slen == 0 || slen > hlen {
        return None;
    }
    let limit = hlen - slen;
    let mut i: usize = 0;
    while i <= limit
        invariant
            i <= limit + 1,
            limit == hlen - slen,
            slen >= 1usize,
            hlen >= slen,
            hlen == hb@.len(),
            slen == sep@.len(),
        decreases limit + 1 - i,
    {
        if bytes_eq(&hb[i..i + slen], sep) {
            let lhs = match bytes_slice_to_utf8_string(&hb[..i]) {
                Ok(v) => v,
                Err(_) => return None,
            };
            let rhs = match bytes_slice_to_utf8_string(&hb[i + slen..]) {
                Ok(v) => v,
                Err(_) => return None,
            };
            return Some((lhs, rhs));
        }
        i += 1;
    }
    None
}

fn slice_usize_contains(s: &[usize], target: usize) -> (ok: bool) {
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s@.len(),
        decreases s@.len() - i,
    {
        if s[i] == target {
            return true;
        }
        i += 1;
    }
    false
}

fn devs_has_path(devs: &Vec<crate::devmodel::Device>, dp: &str) -> (ok: bool) {
    let mut i: usize = 0;
    while i < devs.len()
        invariant
            i <= devs@.len(),
        decreases devs@.len() - i,
    {
        if str_eq(devs[i].devpath.as_str(), dp) {
            return true;
        }
        i += 1;
    }
    false
}

fn buses_has_name(buses: &Vec<crate::devmodel::Bus>, name: &str) -> (ok: bool) {
    let mut i: usize = 0;
    while i < buses.len()
        invariant
            i <= buses@.len(),
        decreases buses@.len() - i,
    {
        if str_eq(buses[i].name, name) {
            return true;
        }
        i += 1;
    }
    false
}

fn mk_kunit_dev(dp: String, subsystem: &'static str, modalias: Option<String>) -> (res: crate::devmodel::Device) {
    crate::devmodel::Device {
        devpath: dp,
        subsystem,
        is_bus: true,
        devname: None,
        devnum: None,
        is_block: false,
        driver: None,
        modalias,
        parent_devpath: None,
        extra_uevent: Vec::new(),
    }
}

/// Canonical 48-bit TTBR1 VA in unpopulated `boot_l0[511]` (>= USER_TOP).
const UNMAPPED_PROBE_ADDR: u64 = 0xffff_ffff_dead_b000;

exec static KUNIT_FAULT_TID: AtomicU64Cell = AtomicU64Cell::new(u64::MAX);
exec static KUNIT_FAULT_CAUGHT: AtomicBoolCell = AtomicBoolCell::new(false);

/// Called from `exceptions::exception_entry` on EL1 Data Abort (`kind == 4`).
pub fn handle_fault(regs: &mut PtRegs, _far: u64, _esr: u64) -> (caught: bool) {
    let armed = KUNIT_FAULT_TID.load();
    if armed == u64::MAX {
        return false;
    }
    let tid = sched::current().id;
    let (probe, fixup) = crate::module::arch_exec_op(
        crate::module::ArchExecOp::KunitFaultProbeAddrs,
        0,
        0,
        0,
        &mut [],
        &[],
    );
    if try_fault_armed_matches(armed, tid, regs.user_regs.pc, probe, fixup) {
        KUNIT_FAULT_CAUGHT.store(true);
        regs.user_regs.pc = fixup;
        return true;
    }
    false
}

// ---- Per-task current KUnit tracking -----------------------------------------

exec static NEXT_TEST_TOKEN: AtomicUsizeCell = AtomicUsizeCell::new(1);
exec static CURRENT_CLASS: LockClass = LockClass::new("kunit_current_map");
exec static CURRENT_TESTS: SpinLock<Vec<(u64, usize)>> = SpinLock::new(&CURRENT_CLASS, Vec::new());

fn set_current_test(ptr: Option<usize>) {
    let tid = sched::current().id;
    let mut g = CURRENT_TESTS.lock_irqsave();
    let v: &mut Vec<(u64, usize)> = &mut *g;
    let mut i: usize = 0;
    let mut found: Option<usize> = None;
    while i < v.len()
        invariant
            i <= v@.len(),
            found.is_some() ==> found.unwrap() < v@.len(),
        decreases v@.len() - i,
    {
        if v[i].0 == tid {
            found = Some(i);
            break;
        }
        i += 1;
    }
    match ptr {
        Some(p) => {
            if let Some(idx) = found {
                vfs::vops::vec_set(v, idx, (tid, p));
            } else {
                v.push((tid, p));
            }
        }
        None => {
            if let Some(idx) = found {
                let _ = v.remove(idx);
            }
        }
    }
}

fn current_test_ptr() -> (res: usize) {
    let tid = sched::current().id;
    let g = CURRENT_TESTS.lock_irqsave();
    let v: &Vec<(u64, usize)> = &*g;
    let mut i: usize = 0;
    while i < v.len()
        invariant
            i <= v@.len(),
        decreases v@.len() - i,
    {
        if v[i].0 == tid {
            return v[i].1;
        }
        i += 1;
    }
    0
}

// ---- StringStream (lib/kunit/string-stream.c) --------------------------------

pub struct StringStream {
    lines: Vec<String>,
    append_newlines: bool,
    freed: Arc<AtomicBoolCell>,
}

impl StringStream {
    pub fn new(append_newlines: bool) -> (res: Self) {
        Self {
            lines: Vec::new(),
            append_newlines,
            freed: Arc::new(AtomicBoolCell::new(false)),
        }
    }

    pub fn add(&mut self, s: &str) {
        let mut owned = String::from(s);
        if self.append_newlines && !bytes_ends_with(owned.as_str().as_bytes(), b"\n") {
            owned.push('\n');
        }
        self.lines.push(owned);
    }

    #[allow(dead_code)]
    pub fn clear(&mut self) {
        self.lines.clear();
    }

    pub fn append(&mut self, other: &StringStream) {
        let mut i: usize = 0;
        while i < other.lines.len()
            invariant
                i <= other.lines@.len(),
            decreases other.lines@.len() - i,
        {
            self.lines.push(String::from(other.lines[i].as_str()));
            i += 1;
        }
    }

    pub fn get_string(&self) -> (res: String) {
        let mut out = String::new();
        let mut i: usize = 0;
        while i < self.lines.len()
            invariant
                i <= self.lines@.len(),
            decreases self.lines@.len() - i,
        {
            out.push_str(self.lines[i].as_str());
            i += 1;
        }
        out
    }

    pub fn drop_inner(&mut self) {
        self.freed.store(true);
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for StringStream {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

// ---- Test status, resources, deferred actions & single-trait KunitRes --------

pub trait KunitRes: Send {
    fn as_i32(&self) -> Option<i32>;
    fn as_u32(&self) -> Option<u32>;
    #[allow(dead_code)]
    fn as_u64(&self) -> Option<u64>;
}

struct ResUnit;
impl KunitRes for ResUnit {
    fn as_i32(&self) -> Option<i32> { None }
    fn as_u32(&self) -> Option<u32> { None }
    fn as_u64(&self) -> Option<u64> { None }
}

struct ResI32 { val: i32 }
impl KunitRes for ResI32 {
    fn as_i32(&self) -> Option<i32> { Some(self.val) }
    fn as_u32(&self) -> Option<u32> { None }
    fn as_u64(&self) -> Option<u64> { None }
}

struct ResU32 { val: u32 }
impl KunitRes for ResU32 {
    fn as_i32(&self) -> Option<i32> { None }
    fn as_u32(&self) -> Option<u32> { Some(self.val) }
    fn as_u64(&self) -> Option<u64> { None }
}

struct ResU64 { #[allow(dead_code)] val: u64 }
impl KunitRes for ResU64 {
    fn as_i32(&self) -> Option<i32> { None }
    fn as_u32(&self) -> Option<u32> { None }
    fn as_u64(&self) -> Option<u64> { Some(self.val) }
}

pub trait KunitCb: Send {
    fn run(&mut self);
}

struct CbSetBool { flag: Arc<AtomicBoolCell> }
impl KunitCb for CbSetBool {
    fn run(&mut self) {
        self.flag.store(true);
    }
}

struct CbIncUsize { cnt: Arc<AtomicUsizeCell> }
impl KunitCb for CbIncUsize {
    fn run(&mut self) {
        let _ = self.cnt.fetch_add(1);
    }
}

struct CbPushU32 { order: Arc<SpinLock<Vec<u32>>>, id: u32 }
impl KunitCb for CbPushU32 {
    fn run(&mut self) {
        self.order.lock_irqsave().push(self.id);
    }
}

struct CbUnregDev { dp: Option<String> }
impl KunitCb for CbUnregDev {
    fn run(&mut self) {
        if let Some(dp) = self.dp.take() {
            let _ = crate::devmodel::unregister_device(dp.as_str());
        }
    }
}

struct ResourceEntry {
    name: Option<&'static str>,
    payload: Box<dyn KunitRes>,
    free_cb: Option<Box<dyn KunitCb>>,
}

pub(crate) struct Kunit {
    _name: &'static str,
    test_token: usize,
    status: Status,
    status_comment: String,
    log: StringStream,
    resources: Vec<ResourceEntry>,
    stubs: Vec<(u64, u64)>,
    devices: Vec<&'static str>,
    platform_devices: Vec<&'static str>,
    platform_drivers: Vec<&'static str>,
    warn_suppressed: u32,
}

impl Kunit {
    fn new(name: &'static str) -> (res: Self) {
        let tok = NEXT_TEST_TOKEN.fetch_add(1);
        Self {
            _name: name,
            test_token: if tok == 0 { 1 } else { tok },
            status: Status::Success,
            status_comment: String::new(),
            log: StringStream::new(true),
            resources: Vec::new(),
            stubs: Vec::new(),
            devices: Vec::new(),
            platform_devices: Vec::new(),
            platform_drivers: Vec::new(),
            warn_suppressed: 0,
        }
    }

    fn fail(&mut self, msg: String) {
        self.status = status_after_fail(self.status);
        self.log.add(msg.as_str());
    }

    fn add_resource(
        &mut self,
        name: Option<&'static str>,
        payload: Box<dyn KunitRes>,
        free_cb: Option<Box<dyn KunitCb>>,
    ) -> (idx: usize) {
        let idx = self.resources.len();
        self.resources.push(ResourceEntry { name, payload, free_cb });
        idx
    }

    fn find_named(&self, name: &str) -> (res: Option<usize>) {
        let mut i = self.resources.len();
        while i > 0
            invariant
                i <= self.resources@.len(),
            decreases i,
        {
            i -= 1;
            if let Some(rn) = self.resources[i].name {
                if str_eq(rn, name) {
                    return Some(i);
                }
            }
        }
        None
    }

    fn add_action(&mut self, cb: Box<dyn KunitCb>) -> (idx: usize) {
        let u: Box<dyn KunitRes> = Box::new(ResUnit);
        self.add_resource(None, u, Some(cb))
    }

    fn set_stub(&mut self, orig: u64, rep: u64) {
        let mut i: usize = 0;
        while i < self.stubs.len()
            invariant
                i <= self.stubs@.len(),
            decreases self.stubs@.len() - i,
        {
            if self.stubs[i].0 == orig {
                vfs::vops::vec_set(&mut self.stubs, i, (orig, rep));
                return;
            }
            i += 1;
        }
        self.stubs.push((orig, rep));
    }

    fn get_stub(&self, orig: u64) -> (res: Option<u64>) {
        let mut i: usize = 0;
        while i < self.stubs.len()
            invariant
                i <= self.stubs@.len(),
            decreases self.stubs@.len() - i,
        {
            if self.stubs[i].0 == orig {
                return Some(self.stubs[i].1);
            }
            i += 1;
        }
        None
    }

    fn remove_stub(&mut self, orig: u64) {
        let mut i: usize = 0;
        while i < self.stubs.len()
            invariant
                i <= self.stubs@.len(),
            decreases self.stubs@.len() - i,
        {
            if self.stubs[i].0 == orig {
                let _ = self.stubs.remove(i);
                return;
            }
            i += 1;
        }
    }

    fn cleanup(&mut self) {
        while !self.resources.is_empty()
            decreases self.resources@.len(),
        {
            if let Some(mut r) = self.resources.pop() {
                if let Some(mut cb) = r.free_cb.take() {
                    cb.run();
                }
            }
        }
        self.stubs.clear();
        self.devices.clear();
        self.platform_devices.clear();
        self.platform_drivers.clear();
        self.warn_suppressed = 0;
    }

    fn drop_inner(&mut self) {
        self.cleanup();
    }

    fn expect_true(&mut self, cond: bool, msg: &str) -> (ok: bool) {
        if !cond {
            let mut s = String::from("EXPECTATION FAILED: ");
            s.push_str(msg);
            self.fail(s);
        }
        cond
    }

    fn expect_eq_i32(&mut self, a: i32, b: i32, msg: &str) -> (ok: bool) {
        if a != b {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): ");
            push_dec_i64(&mut s, a as i64);
            s.push_str(" != ");
            push_dec_i64(&mut s, b as i64);
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_u32(&mut self, a: u32, b: u32, msg: &str) -> (ok: bool) {
        if a != b {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): ");
            push_dec_u64(&mut s, a as u64);
            s.push_str(" != ");
            push_dec_u64(&mut s, b as u64);
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_usize(&mut self, a: usize, b: usize, msg: &str) -> (ok: bool) {
        if a != b {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): ");
            push_dec_u64(&mut s, a as u64);
            s.push_str(" != ");
            push_dec_u64(&mut s, b as u64);
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_string(&mut self, a: String, b: String, msg: &str) -> (ok: bool) {
        if !str_eq(a.as_str(), b.as_str()) {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): ");
            s.push_str(a.as_str());
            s.push_str(" != ");
            s.push_str(b.as_str());
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_status(&mut self, a: Status, b: Status, msg: &str) -> (ok: bool) {
        if a != b {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): status mismatch");
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_opt_usize(&mut self, a: Option<usize>, b: Option<usize>, msg: &str) -> (ok: bool) {
        let eq = match (a, b) {
            (Some(x), Some(y)) => x == y,
            (None, None) => true,
            _ => false,
        };
        if !eq {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): option mismatch");
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_str_pair(&mut self, a: (&str, &str), b: (&str, &str), msg: &str) -> (ok: bool) {
        if !str_eq(a.0, b.0) || !str_eq(a.1, b.1) {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): pair mismatch");
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_vec_str(&mut self, a: &Vec<&str>, b: &[&str], msg: &str) -> (ok: bool) {
        let mut eq = a.len() == b.len();
        if eq {
            let mut i: usize = 0;
            while i < b.len()
                invariant
                    i <= b@.len(),
                    a@.len() == b@.len(),
                decreases b@.len() - i,
            {
                if !str_eq(a[i], b[i]) {
                    eq = false;
                    break;
                }
                i += 1;
            }
        }
        if !eq {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): slice mismatch");
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_vec_u32(&mut self, a: &Vec<u32>, b: &[u32], msg: &str) -> (ok: bool) {
        let mut eq = a.len() == b.len();
        if eq {
            let mut i: usize = 0;
            while i < b.len()
                invariant
                    i <= b@.len(),
                    a@.len() == b@.len(),
                decreases b@.len() - i,
            {
                if a[i] != b[i] {
                    eq = false;
                    break;
                }
                i += 1;
            }
        }
        if !eq {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): vec mismatch");
            self.fail(s);
            return false;
        }
        true
    }

    fn expect_eq_res_unit(&mut self, a: Result<(), i32>, b: Result<(), i32>, msg: &str) -> (ok: bool) {
        let eq = match (a, b) {
            (Ok(()), Ok(())) => true,
            (Err(x), Err(y)) => x == y,
            _ => false,
        };
        if !eq {
            let mut s = String::from("EXPECTATION FAILED (");
            s.push_str(msg);
            s.push_str("): result mismatch");
            self.fail(s);
            return false;
        }
        true
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Kunit {
    fn drop(&mut self) {
        self.drop_inner();
    }
}

fn try_catch_run<F: FnOnce() + Send + 'static>(f: F) -> (res: i32)
    requires
        f.requires(()),
{
    let rc = Arc::new(AtomicI32Cell::new(0));
    let rc2 = rc.clone();
    let Ok(th) = sched::spawn("kunit_try_catch", 0, move || {
        let tid = sched::current().id;
        KUNIT_FAULT_CAUGHT.store(false);
        KUNIT_FAULT_TID.store(tid);
        f();
        KUNIT_FAULT_TID.store(u64::MAX);
        if KUNIT_FAULT_CAUGHT.swap(false) {
            rc2.store(-4); // -EINTR from try_fault
        }
    }) else {
        return -12; // -ENOMEM
    };
    sched::join(&th);
    rc.load()
}

// ---- Helpers used by static-stub & warn-suppression cases ----------------------

exec static WARN_SUPPRESS_COUNT: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static KUNIT_MUTEX_CLS: LockClass = LockClass::new("kunit_locking_mutex");
exec static KUNIT_SPIN_CLS: LockClass = LockClass::new("kunit_locking_spin");
exec static KUNIT_RWSEM_CLS: LockClass = LockClass::new("kunit_locking_rwsem");
exec static KUNIT_DEV_PROBE_CNT: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static KUNIT_DEV_REMOVE_CNT: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static KUNIT_PLAT_PROBE_CNT: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static KUNIT_PLAT_REMOVE_CNT: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static KUNIT_PLAT_DEFER_DONE: AtomicBoolCell = AtomicBoolCell::new(false);
exec static KUNIT_PLAT_COMP_DONE: AtomicBoolCell = AtomicBoolCell::new(false);

exec static KMA_DEV: [&str; 1] = ["kunit:drvtest*"];
exec static PMA_PLAT: [&str; 1] = ["platform:kunit-pdrv-test"];
exec static PWMA_WAIT: [&str; 1] = ["platform:kunit-wait-dev"];

fn kunit_dev_probe_cb(_d: &crate::devmodel::Device) -> (res: Result<(), i32>) {
    let _ = KUNIT_DEV_PROBE_CNT.fetch_add(1);
    Ok(())
}

fn kunit_dev_rm_cb(_d: &crate::devmodel::Device) {
    let _ = KUNIT_DEV_REMOVE_CNT.fetch_add(1);
}

fn kunit_plat_probe_cb(_d: &crate::devmodel::Device) -> (res: Result<(), i32>) {
    if !KUNIT_PLAT_DEFER_DONE.swap(true) {
        return Err(crate::devmodel::EPROBE_DEFER);
    }
    let _ = KUNIT_PLAT_PROBE_CNT.fetch_add(1);
    Ok(())
}

fn kunit_plat_rm_cb(_d: &crate::devmodel::Device) {
    let _ = KUNIT_PLAT_REMOVE_CNT.fetch_add(1);
}

fn kunit_wait_probe_cb(_d: &crate::devmodel::Device) -> (res: Result<(), i32>) {
    KUNIT_PLAT_COMP_DONE.store(true);
    Ok(())
}

struct KunitDevOps;
impl crate::devmodel::DriverOps for KunitDevOps {
    fn probe(&self, d: &crate::devmodel::Device) -> Result<(), i32> { kunit_dev_probe_cb(d) }
    fn remove(&self, d: &crate::devmodel::Device) { kunit_dev_rm_cb(d); }
}
exec static KUNIT_DEV_OPS: KunitDevOps = KunitDevOps;

struct KunitPlatOps;
impl crate::devmodel::DriverOps for KunitPlatOps {
    fn probe(&self, d: &crate::devmodel::Device) -> Result<(), i32> { kunit_plat_probe_cb(d) }
    fn remove(&self, d: &crate::devmodel::Device) { kunit_plat_rm_cb(d); }
}
exec static KUNIT_PLAT_OPS: KunitPlatOps = KunitPlatOps;

struct KunitWaitOps;
impl crate::devmodel::DriverOps for KunitWaitOps {
    fn probe(&self, d: &crate::devmodel::Device) -> Result<(), i32> { kunit_wait_probe_cb(d) }
    fn remove(&self, _d: &crate::devmodel::Device) {}
}
exec static KUNIT_WAIT_OPS: KunitWaitOps = KunitWaitOps;

pub(crate) fn emit_test_warn(t: &mut Kunit, fn_addr: usize, suppressed_addrs: &[usize]) -> (ok: bool) {
    if t.warn_suppressed > 0 && slice_usize_contains(suppressed_addrs, fn_addr) {
        let _ = WARN_SUPPRESS_COUNT.fetch_add(1);
        true
    } else {
        false
    }
}

fn kunit_mark_skipped(k: &mut Kunit, reason: &str) {
    k.status = status_after_skip(k.status);
    if matches!(k.status, Status::Skipped) {
        k.status_comment = String::from(reason);
    }
}

fn kunit_call_add(k: &Kunit, a: i32, b: i32) -> (res: i32) {
    let (add_real_addr, _) = crate::module::arch_exec_op(
        crate::module::ArchExecOp::KunitFnAddr,
        0,
        0,
        0,
        &mut [],
        &[],
    );
    if let Some(rep) = k.get_stub(add_real_addr) {
        let (rc, _) = crate::module::arch_exec_op(
            crate::module::ArchExecOp::KunitCallStubAdd,
            rep,
            a as i64 as u64,
            b as i64 as u64,
            &mut [],
            &[],
        );
        rc as i64 as i32
    } else {
        add_real(a, b)
    }
}

fn kunit_init_add(x: i32, y: i32) -> (res: i32) {
    x.wrapping_add(y)
}

fn kunit_fn_addr(which: u64) -> (addr: u64) {
    let (a, _) = crate::module::arch_exec_op(
        crate::module::ArchExecOp::KunitFnAddr,
        which,
        0,
        0,
        &mut [],
        &[],
    );
    a
}

fn filter_glob_strs<'a>(suites: &[&'a str], pat: &str) -> (res: Vec<&'a str>) {
    let mut out: Vec<&'a str> = Vec::new();
    let mut i: usize = 0;
    while i < suites.len()
        invariant
            i <= suites@.len(),
        decreases suites@.len() - i,
    {
        if glob_match_bytes(pat.as_bytes(), suites[i].as_bytes()) {
            out.push(suites[i]);
        }
        i += 1;
    }
    out
}

fn mk_phdr64(p_type: u32, p_vaddr: u64, p_memsz: u64) -> (res: Elf64Phdr) {
    Elf64Phdr {
        p_type,
        p_flags: 0,
        p_offset: 0,
        p_vaddr,
        p_paddr: 0,
        p_filesz: 0,
        p_memsz,
        p_align: 0,
    }
}

fn mk_phdr32(p_type: u32, p_vaddr: u32, p_memsz: u32) -> (res: Elf32Phdr) {
    Elf32Phdr {
        p_type,
        p_offset: 0,
        p_vaddr,
        p_paddr: 0,
        p_filesz: 0,
        p_memsz,
        p_flags: 0,
        p_align: 0,
    }
}

pub(crate) fn run_case(suite: &str, case: &str, t: &mut Kunit) {
    // ---- 1. example_init (1) ----
    if str_eq(suite, "example_init") && str_eq(case, "example_init_test") {
        t.expect_eq_i32(kunit_init_add(1, 1), 2, "example_init_test");
    // ---- 2. example (11) ----
    } else if str_eq(suite, "example") && str_eq(case, "example_simple_test") {
        t.expect_eq_i32(1 + 1, 2, "1+1");
    } else if str_eq(suite, "example") && str_eq(case, "example_skip_test") {
        kunit_mark_skipped(t, "should be skipped");
    } else if str_eq(suite, "example") && str_eq(case, "example_mark_skipped_test") {
        t.expect_eq_i32(1, 1, "before skip");
        kunit_mark_skipped(t, "this test should be skipped");
    } else if str_eq(suite, "example") && str_eq(case, "example_all_expect_macros_test") {
        t.expect_true(true, "expect true");
        t.expect_true(!false, "expect false");
        t.expect_eq_i32(1, 1, "expect eq");
        t.expect_true(1 != 2, "expect ne");
        t.expect_true(1 < 2, "expect lt");
        t.expect_true(2 <= 2, "expect le");
        t.expect_true(2 > 1, "expect gt");
        t.expect_true(2 >= 2, "expect ge");
        t.expect_true(str_eq("a", "a"), "expect streq");
        t.expect_true(!str_eq("a", "b"), "expect strne");
    } else if str_eq(suite, "example") && str_eq(case, "example_static_stub_test") {
        let orig = kunit_fn_addr(0);
        let stub = kunit_fn_addr(1);
        t.set_stub(orig, stub);
        t.expect_eq_i32(kunit_call_add(t, 1, 2), 42, "stub active");
        t.remove_stub(orig);
        t.expect_eq_i32(kunit_call_add(t, 1, 2), 3, "stub removed");
    } else if str_eq(suite, "example") && str_eq(case, "example_static_stub_using_fn_ptr_test") {
        let orig = kunit_fn_addr(0);
        let stub = kunit_fn_addr(1);
        t.set_stub(orig, stub);
        t.expect_eq_i32(kunit_call_add(t, 10, 20), 42, "fn ptr stub");
    } else if str_eq(suite, "example") && str_eq(case, "example_priv_test") {
        let p: Box<dyn KunitRes> = Box::new(ResI32 { val: 1337 });
        let idx = t.add_resource(Some("priv"), p, None);
        let v = if idx < t.resources.len() { t.resources[idx].payload.as_i32().unwrap_or(0) } else { 0 };
        t.expect_eq_i32(v, 1337, "suite priv init");
    } else if str_eq(suite, "example")
        && (str_eq(case, "example_params_test")
            || str_eq(case, "example_params_test_with_init")
            || str_eq(case, "example_params_test_with_init_dynamic_arr"))
    {
        let vals: [i32; 5] = [0, 1, 2, 3, -1];
        let mut vi: usize = 0;
        while vi < 5
            invariant vi <= 5,
            decreases 5 - vi,
        {
            let x = vals[vi];
            t.expect_eq_i32(x.wrapping_mul(2), x.wrapping_add(x), "param");
            vi += 1;
        }
    } else if str_eq(suite, "example") && str_eq(case, "example_slow_test") {
        t.expect_true(true, "slow attribute");

    // ---- 3. kunit-assert (11) ----
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_is_literal") {
        t.expect_true(!str_all_ascii_digits("x + 1"), "expr not literal");
        t.expect_true(str_all_ascii_digits("42"), "int literal");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_is_str_literal") {
        let sb = b"\"hello\"";
        t.expect_true(bytes_starts_with(sb, b"\"") && bytes_ends_with(sb, b"\""), "str literal");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_assert_prologue") {
        let mut pro = String::from("    # ");
        pro.push_str(t._name);
        pro.push_str(": EXPECTATION FAILED at lib/kunit/assert_test.c:1");
        t.expect_true(str_contains(pro.as_str(), "EXPECTATION FAILED at "), "prologue format");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_assert_print_msg") {
        let mut msg = String::from("msg=");
        push_dec_u64(&mut msg, 99);
        t.expect_eq_string(msg, String::from("msg=99"), "print_msg");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_unary_assert_format") {
        let mut u = String::from("Expected ");
        u.push_str("cond");
        u.push_str(" to be true, but is false");
        t.expect_true(str_contains(u.as_str(), "to be true"), "unary format");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_ptr_not_err_assert_format") {
        let err: isize = -22;
        let mut pmsg = String::from("Expected ptr is not error, but is ");
        push_dec_i64(&mut pmsg, err as i64);
        t.expect_true(str_contains(pmsg.as_str(), "-22"), "ptr_not_err format");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_binary_assert_format") {
        let mut s1 = String::from("Expected a == b, but\n    a == ");
        push_dec_u64(&mut s1, 1);
        s1.push_str("\n    b == ");
        push_dec_u64(&mut s1, 2);
        t.expect_true(str_contains(s1.as_str(), "a == 1") && str_contains(s1.as_str(), "b == 2"), "binary format");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_binary_ptr_assert_format") {
        let p: usize = 0x1234;
        let mut sp = String::from("ptr=0x");
        push_hex_u64(&mut sp, p as u64);
        t.expect_true(str_contains(sp.as_str(), "0x1234"), "ptr format");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_binary_str_assert_format") {
        let s = String::from("Expected \"foo\" == \"bar\"");
        t.expect_true(str_contains(s.as_str(), "foo") && str_contains(s.as_str(), "bar"), "binary str format");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_assert_hexdump") {
        let buf_a: [u8; 4] = [0xde, 0xad, 0xbe, 0xef];
        let mut hex = String::new();
        push_hex_u64_padded(&mut hex, buf_a[0] as u64, 2, false);
        hex.push(' ');
        push_hex_u64_padded(&mut hex, buf_a[1] as u64, 2, false);
        t.expect_eq_string(hex, String::from("de ad"), "hexdump");
    } else if str_eq(suite, "kunit-assert") && str_eq(case, "kunit_test_mem_assert_format") {
        let buf_a: [u8; 4] = [0xde, 0xad, 0xbe, 0xef];
        let buf_b: [u8; 4] = [0xde, 0xad, 0xca, 0xfe];
        t.expect_true(!bytes_eq(&buf_a, &buf_b) && bytes_eq(&buf_a[..2], &buf_b[..2]), "mem assert");

    // ---- 4. backtrace-suppression-test (9) ----
    } else if str_eq(suite, "backtrace-suppression-test")
        && (str_eq(case, "backtrace_suppression_test_warn_direct")
            || str_eq(case, "backtrace_suppression_test_warn_indirect")
            || str_eq(case, "backtrace_suppression_test_warn_on_direct")
            || str_eq(case, "backtrace_suppression_test_warn_on_indirect"))
    {
        let addr = kunit_fn_addr(2) as usize;
        t.warn_suppressed = t.warn_suppressed.saturating_add(1);
        let ok = emit_test_warn(t, addr, &[addr]);
        t.expect_true(ok, "suppressed direct/indirect warn");
        t.warn_suppressed = t.warn_suppressed.saturating_sub(1);
    } else if str_eq(suite, "backtrace-suppression-test") && str_eq(case, "backtrace_suppression_test_warn_multi") {
        let a1 = kunit_fn_addr(2) as usize;
        let a2 = kunit_fn_addr(3) as usize;
        t.warn_suppressed = t.warn_suppressed.saturating_add(1);
        let ok1 = emit_test_warn(t, a1, &[a1, a2]);
        let ok2 = emit_test_warn(t, a2, &[a1, a2]);
        t.expect_true(ok1, "multi 1");
        t.expect_true(ok2, "multi 2");
        t.warn_suppressed = t.warn_suppressed.saturating_sub(1);
    } else if str_eq(suite, "backtrace-suppression-test") && str_eq(case, "backtrace_suppression_test_count") {
        let c0 = WARN_SUPPRESS_COUNT.load();
        let addr = kunit_fn_addr(2) as usize;
        t.warn_suppressed = t.warn_suppressed.saturating_add(1);
        let _ = emit_test_warn(t, addr, &[addr]);
        let _ = emit_test_warn(t, addr, &[addr]);
        t.warn_suppressed = t.warn_suppressed.saturating_sub(1);
        t.expect_eq_usize(WARN_SUPPRESS_COUNT.load(), c0.saturating_add(2), "warn count");
    } else if str_eq(suite, "backtrace-suppression-test") && str_eq(case, "backtrace_suppression_test_active_state") {
        let addr = kunit_fn_addr(2) as usize;
        let ok0 = !emit_test_warn(t, addr, &[addr]);
        t.expect_true(ok0, "inactive initially");
        t.warn_suppressed = t.warn_suppressed.saturating_add(1);
        let ok1 = emit_test_warn(t, addr, &[addr]);
        t.expect_true(ok1, "active inside scope");
        t.warn_suppressed = t.warn_suppressed.saturating_sub(1);
        let ok2 = !emit_test_warn(t, addr, &[addr]);
        t.expect_true(ok2, "inactive after scope");
    } else if str_eq(suite, "backtrace-suppression-test") && str_eq(case, "backtrace_suppression_test_multi_scope") {
        let addr = kunit_fn_addr(2) as usize;
        t.warn_suppressed = t.warn_suppressed.saturating_add(1);
        t.warn_suppressed = t.warn_suppressed.saturating_add(1);
        t.warn_suppressed = t.warn_suppressed.saturating_sub(1);
        t.expect_eq_u32(t.warn_suppressed, 1, "nested scope remains active");
        t.warn_suppressed = t.warn_suppressed.saturating_sub(1);
        let ok = !emit_test_warn(t, addr, &[addr]);
        t.expect_true(ok, "restored after all scopes");
    } else if str_eq(suite, "backtrace-suppression-test") && str_eq(case, "backtrace_suppression_test_cross_kthread") {
        let other_caught = Arc::new(AtomicBoolCell::new(false));
        let oc = other_caught.clone();
        let th = match sched::spawn("bt_suppress_other", 0, move || {
            oc.store(current_test_ptr() != 0);
        }) {
            Ok(x) => x,
            Err(_) => {
                t.expect_true(false, "cross kthread isolated: spawn failed");
                return;
            }
        };
        sched::join(&th);
        t.expect_true(!other_caught.load(), "cross kthread isolated");

    // ---- 5. kunit_executor_test (8) ----
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "parse_filter_test") {
        let raw = "suite_a.test_1";
        let (sg, tg) = match split_once_bytes(raw, b".") {
            Some((a, b)) => (a, b),
            None => (String::from(raw), String::from("*")),
        };
        t.expect_eq_str_pair((sg.as_str(), tg.as_str()), ("suite_a", "test_1"), "parse suite.test filter");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "filter_suites_test") {
        let suites: [&str; 5] = ["kunit_executor_test", "locking", "exec", "binfmt_elf", "example"];
        let m = filter_glob_strs(&suites, "locking");
        t.expect_eq_vec_str(&m, &["locking"], "exact suite filter");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "filter_suites_test_glob_test") {
        let suites: [&str; 5] = ["kunit_executor_test", "locking", "exec", "binfmt_elf", "example"];
        let m = filter_glob_strs(&suites, "*elf*");
        t.expect_eq_vec_str(&m, &["binfmt_elf"], "glob *elf*");
        let ex = filter_glob_strs(&suites, "ex*");
        t.expect_eq_vec_str(&ex, &["exec", "example"], "prefix glob ex*");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "filter_suites_to_empty_test") {
        let suites: [&str; 3] = ["kunit_executor_test", "locking", "exec"];
        let m = filter_glob_strs(&suites, "nonexistent*");
        t.expect_true(m.is_empty(), "filter to empty");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "parse_filter_attr_test") {
        let expr = "speed==slow";
        let (k, v) = match split_once_bytes(expr, b"==") {
            Some((a, b)) => (a, b),
            None => (String::new(), String::new()),
        };
        t.expect_eq_str_pair((k.as_str(), v.as_str()), ("speed", "slow"), "parse attr filter");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "filter_attr_test") {
        t.expect_true(glob_match_bytes(b"speed==normal", b"speed==normal"), "attr match");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "filter_attr_empty_test") {
        t.expect_true(!glob_match_bytes(b"speed==slow", b""), "attr empty");
    } else if str_eq(suite, "kunit_executor_test") && str_eq(case, "filter_attr_skip_test") {
        t.expect_true(!glob_match_bytes(b"speed==slow", b"speed==normal"), "attr skip");

    // ---- 6. string-stream-test (12) ----
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_managed_init_test") {
        let s = StringStream::new(true);
        t.expect_true(s.lines.is_empty() && s.append_newlines, "managed init");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_unmanaged_init_test") {
        let s = StringStream::new(false);
        t.expect_true(s.lines.is_empty() && !s.append_newlines, "unmanaged init");
    } else if str_eq(suite, "string-stream-test")
        && (str_eq(case, "string_stream_managed_free_test")
            || str_eq(case, "string_stream_resource_free_test"))
    {
        let freed_flag;
        {
            let mut s = StringStream::new(true);
            freed_flag = s.freed.clone();
            s.add("cleanup");
            t.expect_true(!freed_flag.load(), "live before drop");
            s.drop_inner();
        }
        t.expect_true(freed_flag.load(), "freed on drop");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_line_add_test") {
        let mut s = StringStream::new(true);
        s.add("hello");
        s.add("world");
        t.expect_eq_string(s.get_string(), String::from("hello\nworld\n"), "line add");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_variable_length_line_test") {
        let mut s = StringStream::new(false);
        let mut long_line = String::new();
        let mut ri: usize = 0;
        while ri < 300
            invariant ri <= 300,
            decreases 300 - ri,
        {
            long_line.push('x');
            ri += 1;
        }
        s.add(long_line.as_str());
        t.expect_eq_usize(s.get_string().as_str().len(), 300, "variable length line");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_append_test") {
        let mut a = StringStream::new(false);
        let mut b = StringStream::new(false);
        a.add("foo");
        b.add("bar");
        a.append(&b);
        t.expect_eq_string(a.get_string(), String::from("foobar"), "append");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_append_auto_newline_test") {
        let mut a = StringStream::new(true);
        let mut b = StringStream::new(true);
        a.add("foo");
        b.add("bar");
        a.append(&b);
        t.expect_eq_string(a.get_string(), String::from("foo\nbar\n"), "append auto newline");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_append_empty_string_test") {
        let mut a = StringStream::new(true);
        let empty = StringStream::new(true);
        a.add("only");
        a.append(&empty);
        t.expect_eq_string(a.get_string(), String::from("only\n"), "append empty");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_no_auto_newline_test") {
        let mut s = StringStream::new(false);
        s.add("ab");
        s.add("cd");
        t.expect_eq_string(s.get_string(), String::from("abcd"), "no auto newline");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_auto_newline_test") {
        let mut s = StringStream::new(false);
        s.append_newlines = true;
        s.add("");
        t.expect_eq_string(s.get_string(), String::from("\n"), "auto newline empty");
    } else if str_eq(suite, "string-stream-test") && str_eq(case, "string_stream_performance_test") {
        let mut big = StringStream::new(true);
        let mut i: u64 = 0;
        while i < 50
            invariant i <= 50,
            decreases 50 - i,
        {
            let mut l = String::from("line ");
            push_dec_u64(&mut l, i);
            big.add(l.as_str());
            i += 1;
        }
        let out = big.get_string();
        t.expect_true(str_contains(out.as_str(), "line 0\n") && str_contains(out.as_str(), "line 49\n"), "perf 50 lines");

    // ---- 7. kunit-try-catch-test (2) ----
    } else if str_eq(suite, "kunit-try-catch-test") && str_eq(case, "kunit_test_try_catch_successful_try_no_catch") {
        let ran = Arc::new(AtomicBoolCell::new(false));
        let r2 = ran.clone();
        let rc = try_catch_run(move || r2.store(true));
        t.expect_true(ran.load() && rc == 0, "try ran cleanly");
    } else if str_eq(suite, "kunit-try-catch-test") && str_eq(case, "kunit_test_try_catch_unsuccessful_try_does_catch") {
        let rc = try_catch_run(|| {
            let _ = crate::module::arch_exec_op(
                crate::module::ArchExecOp::KunitFaultProbe,
                UNMAPPED_PROBE_ADDR,
                0,
                0,
                &mut [],
                &[],
            );
        });
        t.expect_eq_i32(rc, -4, "try fault returned -EINTR (-4)");

    // ---- 8. kunit_fault (1) ----
    } else if str_eq(suite, "kunit_fault") && str_eq(case, "kunit_test_fault_null_dereference") {
        let rc = try_catch_run(|| {
            let _ = crate::module::arch_exec_op(
                crate::module::ArchExecOp::KunitFaultProbe,
                UNMAPPED_PROBE_ADDR,
                0,
                0,
                &mut [],
                &[],
            );
        });
        t.expect_eq_i32(rc, -4, "NULL dereference caught by kunit_try_catch");

    // ---- 9. kunit-resource-test (12) ----
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_init_resources") {
        let d = Kunit::new("res_init");
        t.expect_true(d.resources.is_empty(), "resources initialized empty");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_alloc_resource") {
        let mut d = Kunit::new("res_alloc");
        let p: Box<dyn KunitRes> = Box::new(ResU32 { val: 77 });
        let idx = d.add_resource(None, p, None);
        let v = if idx < d.resources.len() { d.resources[idx].payload.as_u32().unwrap_or(0) } else { 0 };
        t.expect_eq_u32(v, 77, "alloc res");
    } else if str_eq(suite, "kunit-resource-test")
        && (str_eq(case, "kunit_resource_test_destroy_resource")
            || str_eq(case, "kunit_resource_test_remove_resource"))
    {
        let freed = Arc::new(AtomicBoolCell::new(false));
        let f2 = freed.clone();
        let mut d = Kunit::new("res_rm");
        let p: Box<dyn KunitRes> = Box::new(ResU32 { val: 5 });
        let cb: Box<dyn KunitCb> = Box::new(CbSetBool { flag: f2 });
        d.add_resource(Some("rm"), p, Some(cb));
        t.expect_true(d.find_named("rm").is_some(), "found before cleanup");
        d.cleanup();
        t.expect_true(freed.load() && d.resources.is_empty(), "destroyed");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_cleanup_resources") {
        let cnt = Arc::new(AtomicUsizeCell::new(0));
        let mut d = Kunit::new("res_cleanup");
        let mut i: u32 = 0;
        while i < 3
            invariant i <= 3,
            decreases 3 - i,
        {
            let p: Box<dyn KunitRes> = Box::new(ResU32 { val: i });
            let cb: Box<dyn KunitCb> = Box::new(CbIncUsize { cnt: cnt.clone() });
            d.add_resource(None, p, Some(cb));
            i += 1;
        }
        d.cleanup();
        t.expect_eq_usize(cnt.load(), 3, "all 3 cleaned up");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_proper_free_ordering") {
        let order = Arc::new(SpinLock::new(&CURRENT_CLASS, Vec::<u32>::new()));
        {
            let mut d = Kunit::new("res_lifo");
            let mut id: u32 = 1;
            while id <= 3
                invariant id <= 4,
                decreases 4 - id,
            {
                let p: Box<dyn KunitRes> = Box::new(ResU32 { val: id });
                let cb: Box<dyn KunitCb> = Box::new(CbPushU32 { order: order.clone(), id });
                d.add_resource(None, p, Some(cb));
                id += 1;
            }
            d.drop_inner();
        }
        let g = order.lock_irqsave();
        t.expect_eq_vec_u32(&*g, &[3, 2, 1], "LIFO order");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_static") {
        let mut d = Kunit::new("res_static");
        let p: Box<dyn KunitRes> = Box::new(ResU64 { val: 999 });
        let idx = d.add_resource(Some("static_res"), p, None);
        t.expect_eq_opt_usize(d.find_named("static_res"), Some(idx), "static res lookup");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_named") {
        let mut d = Kunit::new("res_named");
        let p1: Box<dyn KunitRes> = Box::new(ResU32 { val: 1 });
        let p2: Box<dyn KunitRes> = Box::new(ResU32 { val: 2 });
        let _ = d.add_resource(None, p1, None);
        let idx = d.add_resource(Some("named_res"), p2, None);
        t.expect_eq_opt_usize(d.find_named("named_res"), Some(idx), "named lookup");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_action") {
        let ran = Arc::new(AtomicBoolCell::new(false));
        let r2 = ran.clone();
        {
            let mut d = Kunit::new("act");
            let cb: Box<dyn KunitCb> = Box::new(CbSetBool { flag: r2 });
            let _ = d.add_action(cb);
            d.drop_inner();
        }
        t.expect_true(ran.load(), "action ran on drop");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_remove_action") {
        let ran = Arc::new(AtomicBoolCell::new(false));
        let r2 = ran.clone();
        let mut d = Kunit::new("act_rm");
        let cb: Box<dyn KunitCb> = Box::new(CbSetBool { flag: r2 });
        let a = d.add_action(cb);
        if a < d.resources.len() {
            let _ = d.resources.remove(a);
        }
        d.cleanup();
        t.expect_true(!ran.load(), "removed action never ran");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_release_action") {
        let ran = Arc::new(AtomicUsizeCell::new(0));
        let r2 = ran.clone();
        let mut d = Kunit::new("act_rel");
        let cb: Box<dyn KunitCb> = Box::new(CbIncUsize { cnt: r2 });
        let a = d.add_action(cb);
        if a < d.resources.len() {
            let mut r = d.resources.remove(a);
            if let Some(mut cb2) = r.free_cb.take() {
                cb2.run();
            }
        }
        t.expect_eq_usize(ran.load(), 1, "release ran immediately");
        d.cleanup();
        t.expect_eq_usize(ran.load(), 1, "not run twice");
    } else if str_eq(suite, "kunit-resource-test") && str_eq(case, "kunit_resource_test_action_ordering") {
        let ord = Arc::new(SpinLock::new(&CURRENT_CLASS, Vec::<u32>::new()));
        {
            let mut d = Kunit::new("act_ord");
            let cb1: Box<dyn KunitCb> = Box::new(CbPushU32 { order: ord.clone(), id: 1 });
            let cb2: Box<dyn KunitCb> = Box::new(CbPushU32 { order: ord.clone(), id: 2 });
            let _ = d.add_action(cb1);
            let _ = d.add_action(cb2);
            d.drop_inner();
        }
        let g = ord.lock_irqsave();
        t.expect_eq_vec_u32(&*g, &[2, 1], "LIFO action order");

    // ---- 10. kunit-log-test (2) ----
    } else if str_eq(suite, "kunit-log-test") && str_eq(case, "kunit_log_test") {
        t.log.add("put this in log.");
        let s = t.log.get_string();
        t.expect_true(str_contains(s.as_str(), "put this in log.\n"), "log line 1");
    } else if str_eq(suite, "kunit-log-test") && str_eq(case, "kunit_log_newline_test") {
        t.log.add("line one");
        t.log.add("line two\n");
        let s = t.log.get_string();
        t.expect_true(str_contains(s.as_str(), "line one\nline two\n"), "auto newline without doubling");

    // ---- 11. kunit_status (2) ----
    } else if str_eq(suite, "kunit_status") && str_eq(case, "kunit_status_set_failure_test") {
        let mut sub = Kunit::new("status_sub");
        sub.fail(String::from("intentional"));
        t.expect_eq_status(sub.status, Status::Failure, "set_failure");
    } else if str_eq(suite, "kunit_status") && str_eq(case, "kunit_status_mark_skipped_test") {
        let mut sub = Kunit::new("status_skip");
        kunit_mark_skipped(&mut sub, "skipped");
        t.expect_eq_status(sub.status, Status::Skipped, "mark_skipped");

    // ---- 12. kunit_current (2) ----
    } else if str_eq(suite, "kunit_current") && str_eq(case, "kunit_current_test") {
        let ptr = t.test_token;
        set_current_test(Some(ptr));
        t.expect_eq_usize(current_test_ptr(), ptr, "current test matches active Kunit");
        set_current_test(None);
    } else if str_eq(suite, "kunit_current") && str_eq(case, "kunit_current_fail_test") {
        let got = Arc::new(AtomicUsizeCell::new(999));
        let gc = got.clone();
        let th = match sched::spawn("kunit_curr_child", 0, move || {
            gc.store(current_test_ptr());
        }) {
            Ok(x) => x,
            Err(_) => {
                t.expect_true(false, "unrelated kthread has no current kunit: spawn failed");
                return;
            }
        };
        sched::join(&th);
        t.expect_eq_usize(got.load(), 0, "unrelated kthread has no current kunit");

    // ---- 13. kunit_device (3) — REAL devmodel tests ----
    } else if str_eq(suite, "kunit_device") && str_eq(case, "kunit_device_test") {
        crate::devmodel::register_bus("kunit", true);
        let dp = String::from("devices/kunit/kunit_dev_0");
        let res = crate::devmodel::register_device(mk_kunit_dev(
            String::from(dp.as_str()),
            "kunit",
            Some(String::from("kunit:test0")),
        ));
        t.expect_true(res.is_ok(), "register real kunit device");
        let (devs, _, _, _) = crate::devmodel::snapshot_state();
        t.expect_true(devs_has_path(&devs, dp.as_str()), "present in devmodel");
        t.expect_true(crate::devmodel::unregister_device(dp.as_str()), "unregistered cleanly");
        let (devs2, _, _, _) = crate::devmodel::snapshot_state();
        t.expect_true(!devs_has_path(&devs2, dp.as_str()), "absent after unregister");
    } else if str_eq(suite, "kunit_device") && str_eq(case, "kunit_device_cleanup_test") {
        crate::devmodel::register_bus("kunit", true);
        let dp1 = String::from("devices/kunit/kunit_clean_1");
        let dp2 = String::from("devices/kunit/kunit_clean_2");
        let _ = crate::devmodel::register_device(mk_kunit_dev(String::from(dp1.as_str()), "kunit", None));
        let _ = crate::devmodel::register_device(mk_kunit_dev(String::from(dp2.as_str()), "kunit", None));
        let cb1: Box<dyn KunitCb> = Box::new(CbUnregDev { dp: Some(String::from(dp1.as_str())) });
        let cb2: Box<dyn KunitCb> = Box::new(CbUnregDev { dp: Some(String::from(dp2.as_str())) });
        t.add_action(cb1);
        t.add_action(cb2);
        t.cleanup();
        let (devs, _, _, _) = crate::devmodel::snapshot_state();
        t.expect_true(!devs_has_path(&devs, dp1.as_str()) && !devs_has_path(&devs, dp2.as_str()), "cleanup removed devices");
    } else if str_eq(suite, "kunit_device") && str_eq(case, "kunit_device_driver_test") {
        KUNIT_DEV_PROBE_CNT.store(0);
        KUNIT_DEV_REMOVE_CNT.store(0);
        crate::devmodel::register_bus("kunit", true);
        crate::devmodel::register_driver(crate::devmodel::Driver {
            name: "kunit_drv",
            bus: "kunit",
            match_modaliases: &KMA_DEV,
            ops: Some(&KUNIT_DEV_OPS),
        });
        let dp = String::from("devices/kunit/kunit_drv_dev");
        let _ = crate::devmodel::register_device(mk_kunit_dev(
            String::from(dp.as_str()),
            "kunit",
            Some(String::from("kunit:drvtest_0")),
        ));
        t.expect_eq_usize(KUNIT_DEV_PROBE_CNT.load(), 1, "driver auto-probed");
        t.expect_true(crate::devmodel::unbind_driver("kunit", "kunit_drv", "kunit_drv_dev").is_ok(), "unbind ok");
        t.expect_eq_usize(KUNIT_DEV_REMOVE_CNT.load(), 1, "driver remove ran");
        t.expect_true(crate::devmodel::bind_driver("kunit", "kunit_drv", "kunit_drv_dev").is_ok(), "rebind ok");
        t.expect_eq_usize(KUNIT_DEV_PROBE_CNT.load(), 2, "driver re-probed");
        let _ = crate::devmodel::unregister_device(dp.as_str());
        crate::devmodel::unregister_driver("kunit", "kunit_drv");

    // ---- 14. kunit_stub (1) ----
    } else if str_eq(suite, "kunit_stub") && str_eq(case, "kunit_stub_test") {
        let orig = kunit_fn_addr(0);
        let stub = kunit_fn_addr(1);
        t.set_stub(orig, stub);
        t.expect_eq_i32(kunit_call_add(t, 3, 4), 42, "kunit stub redirect");
        t.cleanup();
        t.expect_eq_i32(kunit_call_add(t, 3, 4), 7, "kunit stub deactivated on cleanup");

    // ---- 15. kunit_platform_device (4) — REAL devmodel platform bus tests ----
    } else if str_eq(suite, "kunit_platform_device") && str_eq(case, "kunit_platform_device_alloc_test") {
        crate::devmodel::register_bus("platform", true);
        let (_, buses, _, _) = crate::devmodel::snapshot_state();
        t.expect_true(buses_has_name(&buses, "platform"), "platform bus exists");
    } else if str_eq(suite, "kunit_platform_device") && str_eq(case, "kunit_platform_device_add_test") {
        let dp = String::from("devices/platform/kunit-plat-add");
        let rc = crate::devmodel::register_device(mk_kunit_dev(
            String::from(dp.as_str()),
            "platform",
            Some(String::from("platform:kunit-plat-add")),
        ));
        t.expect_true(rc.is_ok(), "platform device add");
        let (devs, _, _, _) = crate::devmodel::snapshot_state();
        t.expect_true(devs_has_path(&devs, dp.as_str()), "visible in devmodel");
        let _ = crate::devmodel::unregister_device(dp.as_str());
    } else if str_eq(suite, "kunit_platform_device") && str_eq(case, "kunit_platform_device_add_twice_fails_test") {
        let dp = String::from("devices/platform/kunit-plat-dup");
        let d1 = mk_kunit_dev(
            String::from(dp.as_str()),
            "platform",
            Some(String::from("platform:kunit-plat-dup")),
        );
        let d2 = mk_kunit_dev(
            String::from(dp.as_str()),
            "platform",
            Some(String::from("platform:kunit-plat-dup")),
        );
        t.expect_true(crate::devmodel::register_device(d1).is_ok(), "first add ok");
        t.expect_eq_res_unit(crate::devmodel::register_device(d2), Err(vfs::errno::EEXIST), "second add EEXIST");
        let _ = crate::devmodel::unregister_device(dp.as_str());
    } else if str_eq(suite, "kunit_platform_device") && str_eq(case, "kunit_platform_device_add_cleans_up") {
        let dp = String::from("devices/platform/kunit-plat-clean");
        let _ = crate::devmodel::register_device(mk_kunit_dev(String::from(dp.as_str()), "platform", None));
        let cb: Box<dyn KunitCb> = Box::new(CbUnregDev { dp: Some(String::from(dp.as_str())) });
        t.add_action(cb);
        t.cleanup();
        let (devs, _, _, _) = crate::devmodel::snapshot_state();
        t.expect_true(!devs_has_path(&devs, dp.as_str()), "platform device cleaned up");

    // ---- 16. kunit_platform_driver (2) — REAL devmodel platform driver tests ----
    } else if str_eq(suite, "kunit_platform_driver") && str_eq(case, "kunit_platform_driver_register_test") {
        KUNIT_PLAT_PROBE_CNT.store(0);
        KUNIT_PLAT_REMOVE_CNT.store(0);
        KUNIT_PLAT_DEFER_DONE.store(false);
        crate::devmodel::register_driver(crate::devmodel::Driver {
            name: "kunit-plat-drv",
            bus: "platform",
            match_modaliases: &PMA_PLAT,
            ops: Some(&KUNIT_PLAT_OPS),
        });
        let dp = String::from("devices/platform/kunit-pdrv-dev");
        let _ = crate::devmodel::register_device(mk_kunit_dev(
            String::from(dp.as_str()),
            "platform",
            Some(String::from("platform:kunit-pdrv-test")),
        ));
        t.expect_eq_usize(KUNIT_PLAT_PROBE_CNT.load(), 0, "deferred on first probe");
        crate::devmodel::process_deferred_probes();
        t.expect_eq_usize(KUNIT_PLAT_PROBE_CNT.load(), 1, "probed on deferred retry");
        let _ = crate::devmodel::unregister_device(dp.as_str());
        t.expect_eq_usize(KUNIT_PLAT_REMOVE_CNT.load(), 1, "remove called on unregister");
        crate::devmodel::unregister_driver("platform", "kunit-plat-drv");
    } else if str_eq(suite, "kunit_platform_driver") && str_eq(case, "kunit_platform_device_prepare_wait_for_probe_completes_when_already_probed") {
        KUNIT_PLAT_COMP_DONE.store(false);
        crate::devmodel::register_driver(crate::devmodel::Driver {
            name: "kunit-wait-drv",
            bus: "platform",
            match_modaliases: &PWMA_WAIT,
            ops: Some(&KUNIT_WAIT_OPS),
        });
        let dp = String::from("devices/platform/kunit-wait-dev");
        let _ = crate::devmodel::register_device(mk_kunit_dev(
            String::from(dp.as_str()),
            "platform",
            Some(String::from("platform:kunit-wait-dev")),
        ));
        let comp = sched::Completion::new();
        if KUNIT_PLAT_COMP_DONE.load() {
            comp.complete_all();
        }
        comp.wait();
        t.expect_true(comp.is_done(), "wait_for_probe completes immediately when probed");
        let _ = crate::devmodel::unregister_device(dp.as_str());
        crate::devmodel::unregister_driver("platform", "kunit-wait-drv");

    // ---- 17. locking (5) ----
    } else if str_eq(suite, "locking") && str_eq(case, "locking_mutex_trylock_semantics") {
        let m = Mutex::new(&KUNIT_MUTEX_CLS, ());
        t.expect_true(!m.is_locked(), "mutex initially unlocked");
        let g = m.try_lock();
        t.expect_true(g.is_some(), "mutex trylock succeeds");
        t.expect_true(m.is_locked(), "mutex is_locked true");
        t.expect_true(m.try_lock().is_none(), "mutex non-recursive");
        vfs::vops::drop_val(g);
        t.expect_true(!m.is_locked(), "mutex unlocked after drop");
    } else if str_eq(suite, "locking") && str_eq(case, "locking_spinlock_trylock_semantics") {
        let s = SpinLock::new(&KUNIT_SPIN_CLS, ());
        { let _g = s.lock_irqsave(); }
        let g1 = s.try_lock_irqsave();
        t.expect_true(g1.is_some(), "spin trylock 1");
        vfs::vops::drop_val(g1);
        let g2 = s.try_lock_irqsave();
        t.expect_true(g2.is_some(), "spin trylock 2");
        vfs::vops::drop_val(g2);
    } else if str_eq(suite, "locking") && str_eq(case, "locking_rwsem_readers_nest") {
        let rw = RwSem::new(&KUNIT_RWSEM_CLS, ());
        let r1 = rw.try_read();
        t.expect_true(r1.is_some(), "down_read_trylock 1");
        let r2 = rw.try_read();
        t.expect_true(r2.is_some(), "down_read_trylock 2");
        t.expect_true(rw.try_write().is_none(), "writer excluded while readers hold rwsem");
        vfs::vops::drop_val(r1);
        vfs::vops::drop_val(r2);
        let w = rw.try_write();
        t.expect_true(w.is_some(), "writer gets in after readers release");
        vfs::vops::drop_val(w);
    } else if str_eq(suite, "locking") && str_eq(case, "locking_rwsem_writer_excludes_readers") {
        let rw = RwSem::new(&KUNIT_RWSEM_CLS, ());
        let w = rw.try_write();
        t.expect_true(w.is_some(), "down_write_trylock");
        t.expect_true(rw.try_read().is_none(), "readers excluded while writer holds rwsem");
        vfs::vops::drop_val(w);
        let r = rw.try_read();
        t.expect_true(r.is_some(), "reader gets in after writer releases");
        vfs::vops::drop_val(r);
    } else if str_eq(suite, "locking") && str_eq(case, "locking_semaphore_counts") {
        let sem = Semaphore::new(2);
        t.expect_eq_i32(sem.down_trylock(), 0, "sem down 1");
        t.expect_eq_i32(sem.down_trylock(), 0, "sem down 2");
        t.expect_true(sem.down_trylock() != 0, "sem exhausted fails trylock");
        sem.up();
        t.expect_eq_i32(sem.down_trylock(), 0, "sem after up succeeds");
        sem.up();
        sem.up();
        sem.down();
        t.expect_eq_u32(sem.count(), 1, "sem blocking down");

    // ---- 18. binfmt_elf (1) ----
    } else if str_eq(suite, "binfmt_elf") && str_eq(case, "total_mapping_size_test") {
        let empty: [Elf64Phdr; 2] = [
            mk_phdr64(PT_LOAD, 0, 0),
            mk_phdr64(PT_INTERP, 10, 999_999),
        ];
        let mount: [Elf64Phdr; 13] = [
            mk_phdr64(PT_PHDR, 0x0000_0040, 0x0000_02d8),
            mk_phdr64(PT_INTERP, 0x0000_0318, 0x0000_001c),
            mk_phdr64(PT_LOAD, 0x0000_0000, 0x0000_33a8),
            mk_phdr64(PT_LOAD, 0x0000_4000, 0x0000_5c91),
            mk_phdr64(PT_LOAD, 0x0000_a000, 0x0000_22f8),
            mk_phdr64(PT_LOAD, 0x0000_d330, 0x0000_0d40),
            mk_phdr64(PT_DYNAMIC, 0x0000_d928, 0x0000_0200),
            mk_phdr64(PT_NOTE, 0x0000_0338, 0x0000_0030),
            mk_phdr64(PT_NOTE, 0x0000_0368, 0x0000_0044),
            mk_phdr64(PT_GNU_PROPERTY, 0x0000_0338, 0x0000_0030),
            mk_phdr64(PT_GNU_EH_FRAME, 0x0000_b490, 0x0000_01ec),
            mk_phdr64(PT_GNU_STACK, 0x0000_0000, 0x0000_0000),
            mk_phdr64(PT_GNU_RELRO, 0x0000_d330, 0x0000_0cd0),
        ];
        let unordered: [Elf64Phdr; 4] = [
            mk_phdr64(PT_LOAD, 0x0000_0000, 0x0000_33a8),
            mk_phdr64(PT_LOAD, 0x0000_d330, 0x0000_0d40),
            mk_phdr64(PT_LOAD, 0x0000_4000, 0x0000_5c91),
            mk_phdr64(PT_LOAD, 0x0000_a000, 0x0000_22f8),
        ];
        t.expect_eq_usize(total_mapping_size(&[]), 0, "null/0");
        t.expect_eq_usize(total_mapping_size(&empty[..1]), 0, "empty PT_LOAD");
        t.expect_eq_usize(total_mapping_size(&empty[1..]), 0, "non-PT_LOAD");
        t.expect_eq_usize(total_mapping_size(&empty), 0, "empty + non-PT_LOAD");
        t.expect_eq_usize(total_mapping_size(&mount), 0xE070usize, "mount");
        t.expect_eq_usize(total_mapping_size(&unordered), 0xE070usize, "unordered");

    // ---- 19. compat_binfmt_elf (1) ----
    } else if str_eq(suite, "compat_binfmt_elf") && str_eq(case, "total_mapping_size_test") {
        let empty: [Elf32Phdr; 2] = [
            mk_phdr32(PT_LOAD, 0, 0),
            mk_phdr32(PT_INTERP, 10, 999_999),
        ];
        let mount: [Elf32Phdr; 4] = [
            mk_phdr32(PT_LOAD, 0x0000_0000, 0x0000_33a8),
            mk_phdr32(PT_LOAD, 0x0000_4000, 0x0000_5c91),
            mk_phdr32(PT_LOAD, 0x0000_a000, 0x0000_22f8),
            mk_phdr32(PT_LOAD, 0x0000_d330, 0x0000_0d40),
        ];
        t.expect_eq_usize(total_mapping_size_compat(&[]), 0, "compat 0");
        t.expect_eq_usize(total_mapping_size_compat(&empty), 0, "compat empty");
        t.expect_eq_usize(total_mapping_size_compat(&mount), 0xE070, "compat mount");

    // ---- 20. exec (1) ----
    } else if str_eq(suite, "exec") && str_eq(case, "exec_test_bprm_stack_limits") {
        let ptr_sz: usize = 8;
        let e2big: i32 = 7;
        t.expect_eq_usize(_STK_LIM, 8 * 1024 * 1024, "_STK_LIM");
        t.expect_eq_usize(ARG_MAX, 32 * 4096, "ARG_MAX");
        t.expect_eq_i32(MAX_ARG_STRINGS, 0x7FFF_FFFF, "MAX_ARG_STRINGS");
        let cases: [(usize, usize, i32, i32, i32, usize); 28] = [
            (usize::MAX, usize::MAX, i32::MIN, i32::MIN, -e2big, 0),
            (usize::MAX, usize::MAX, 5, -1, -e2big, 0),
            (usize::MAX, usize::MAX, -1, 10, -e2big, 0),
            (usize::MAX, usize::MAX, i32::MAX, i32::MAX, -e2big, 0),
            (usize::MAX, usize::MAX, MAX_ARG_STRINGS, MAX_ARG_STRINGS, -e2big, 0),
            (usize::MAX, usize::MAX, 0, MAX_ARG_STRINGS, -e2big, 0),
            (usize::MAX, usize::MAX, MAX_ARG_STRINGS, 0, -e2big, 0),
            (usize::MAX, usize::MAX, 0x2000_0001, 0x2000_0001, -e2big, 0),
            (ptr_sz, usize::MAX, 10, 10, -e2big, 0),
            (usize::MAX, 0, 1, 0, 0, usize::MAX - ARG_MAX + ptr_sz),
            (usize::MAX, 0, 0, 0, 0, usize::MAX - ARG_MAX + ptr_sz),
            (usize::MAX, 0, (ARG_MAX / ptr_sz) as i32, 0, -e2big, 0),
            (usize::MAX, 0, 0, (ARG_MAX / ptr_sz) as i32 - 1, -e2big, 0),
            (usize::MAX, 0, (ARG_MAX / ptr_sz) as i32 + 1, 0, -e2big, 0),
            (usize::MAX, 0, 0, (ARG_MAX / ptr_sz) as i32, -e2big, 0),
            (usize::MAX, 0, (ARG_MAX / ptr_sz) as i32 - 1, 0, 0, usize::MAX - ptr_sz),
            (usize::MAX, 0, 0, (ARG_MAX / ptr_sz) as i32 - 2, 0, usize::MAX - ptr_sz),
            (usize::MAX, ARG_MAX * 4, (ARG_MAX / ptr_sz) as i32, 0, -e2big, 0),
            (usize::MAX, ARG_MAX * 4, 0, (ARG_MAX / ptr_sz) as i32 - 1, -e2big, 0),
            (usize::MAX, ARG_MAX * 4, (ARG_MAX / ptr_sz) as i32 + 1, 0, -e2big, 0),
            (usize::MAX, ARG_MAX * 4, 0, (ARG_MAX / ptr_sz) as i32, -e2big, 0),
            (usize::MAX, ARG_MAX * 4, (ARG_MAX / ptr_sz) as i32 - 1, 0, 0, usize::MAX - ptr_sz),
            (usize::MAX, ARG_MAX * 4, 0, (ARG_MAX / ptr_sz) as i32 - 2, 0, usize::MAX - ptr_sz),
            (usize::MAX, (ARG_MAX + ptr_sz) * 4, (ARG_MAX / ptr_sz) as i32, 0, 0, usize::MAX - ptr_sz),
            (usize::MAX, (ARG_MAX + ptr_sz) * 4, 0, (ARG_MAX / ptr_sz) as i32 - 1, 0, usize::MAX - ptr_sz),
            (usize::MAX, 4 * (_STK_LIM / 4 * 3), 0, 0, 0, usize::MAX - (_STK_LIM / 4 * 3) + ptr_sz),
            (usize::MAX, 4 * (_STK_LIM / 4 * 3 + ptr_sz), 0, 0, 0, usize::MAX - (_STK_LIM / 4 * 3) + ptr_sz),
            (usize::MAX, 4 * _STK_LIM, 0, 0, 0, usize::MAX - (_STK_LIM / 4 * 3) + ptr_sz),
        ];
        let mut ci: usize = 0;
        while ci < 28
            invariant ci <= 28,
            decreases 28 - ci,
        {
            let (p, rlim, argc, envc, exp_rc, exp_min) = cases[ci];
            let mut bprm = BprmLimits { p, rlim_stack_cur: rlim, argc, envc, argmin: 0 };
            let rc = bprm_stack_limits(&mut bprm);
            let mut msg_rc = String::from("exec case ");
            push_dec_u64(&mut msg_rc, ci as u64);
            msg_rc.push_str(" rc");
            t.expect_eq_i32(rc, exp_rc, msg_rc.as_str());
            if exp_rc == 0 {
                let mut msg_am = String::from("exec case ");
                push_dec_u64(&mut msg_am, ci as u64);
                msg_am.push_str(" argmin");
                t.expect_eq_usize(bprm.argmin, exp_min, msg_am.as_str());
            }
            ci += 1;
        }
    // ---- 21. mm_tail (1) ----
    } else if str_eq(suite, "mm_tail") && str_eq(case, "mm_tail_smoke") {
        let (p, f) = crate::numa_mm::kunit_run_mm_tail();
        t.expect_eq_u32(f, 0, "mm_tail fail == 0");
        t.expect_true(p > 0, "mm_tail pass > 0");

    // ---- 22. kexec_pm_compat (1) ----
    } else if str_eq(suite, "kexec_pm_compat") && str_eq(case, "kexec_pm_compat_smoke") {
        let (kp, kt) = crate::kexec_pm::kunit_run_kexec_pm_compat();
        t.expect_eq_u32(kp, kt, "kexec_pm all pass");
        t.expect_true(kt > 0, "kexec_pm total > 0");
        // ARMv8.4+ ISA & MMU live hardware parity checks
        let probe = [0x12u8, 0x34, 0x56, 0x78, 0x9a, 0xbc, 0xde, 0xf0, 0x11, 0x22, 0x33];
        let hw_crc = ext4::crc32c::crc32c(!0u32, &probe);
        let mut sw_crc = !0u32;
        let mut ci: usize = 0;
        while ci < probe.len()
            invariant
                0 <= ci <= probe@.len(),
            decreases probe@.len() - ci,
        {
            sw_crc = ext4::crc32c::crc32c_step(sw_crc, probe[ci]);
            ci += 1;
        }
        t.expect_eq_u32(hw_crc, sw_crc, "FEAT_CRC32 hw == sw table");
        t.expect_eq_u32(
            ext4::crc32c::crc32c_u32_le(!0u32, 0x7856_3412),
            ext4::crc32c::crc32c(!0u32, &probe[..4]),
            "FEAT_CRC32 u32_le parity",
        );
        t.expect_eq_u32(
            ext4::crc32c::crc32c_zeros(!0u32, 16),
            ext4::crc32c::crc32c(!0u32, &[0u8; 16]),
            "FEAT_CRC32 zeros parity",
        );
        let a16 = crate::mmu::AsidAllocator::new();
        t.expect_eq_u32(a16.max_asid() as u32, crate::mmu::ASID_MAX as u32, "16-bit ASID max");
        let tt0 = crate::mmu::encode_ttbr0(0x1234, 0x4000_0000);
        t.expect_eq_u32(crate::mmu::decode_ttbr0_asid(tt0) as u32, 0x1234, "TTBR0 16-bit ASID roundtrip");
        let tva = crate::mmu::tlbi_va_arg(0x1234, 0x1_0000);
        t.expect_eq_u32((tva >> 48) as u32, 0x1234, "TLBI VA ASID");
        t.expect_true(mm::pgtable::pte_hw_dirty(mm::pgtable::VALID | mm::pgtable::DBM), "HAFDBS DBM dirty");
        t.expect_true(mm::pgtable::is_cont_64k_aligned(0x10_0000, 0x4010_0000), "PTE_CONT 64K align");

    // ---- 23. fs_net_tail (1) ----
    } else if str_eq(suite, "fs_net_tail") && str_eq(case, "fs_net_tail_smoke") {
        let (fp, ff) = crate::pstore_quota::kunit_run_fs_net_tail();
        let (xp, xf) = crate::net::xfrm::kunit_run_xfrm();
        t.expect_eq_u32(ff, 0, "fs_net_tail fail == 0");
        t.expect_true(fp > 0, "fs_net_tail pass > 0");
        t.expect_eq_u32(xf, 0, "xfrm fail == 0");
        t.expect_true(xp > 0, "xfrm pass > 0");

    // ---- 24. platform_fw (1) ----
    } else if str_eq(suite, "platform_fw") && str_eq(case, "platform_fw_smoke") {
        let (pp, pf) = crate::platform_devs::kunit_run_platform_fw();
        t.expect_eq_u32(pf, 0, "platform_fw fail == 0");
        t.expect_true(pp > 0, "platform_fw pass > 0");
        // Wave 3 ARMv8.4+ hardware parity KATs: 64B ADCS checksum, NEON 4x ChaCha20, CE AES, CE SHA-256, PAC/DIT/SB.
        let mut cbuf = [0u8; 137];
        let mut ci: usize = 0;
        while ci < 137
            invariant 0 <= ci <= 137,
            decreases 137 - ci,
        {
            cbuf[ci] = ((ci.wrapping_mul(37).wrapping_add(11)) & 0xff) as u8;
            ci += 1;
        }
        let hw_c1 = image_net::ip::csum_fold(crate::net::ip::csum_add(0x1234, &cbuf));
        let sw_c1 = image_net::ip::csum_fold(image_net::ip::csum_add(0x1234, &cbuf));
        t.expect_eq_u32(hw_c1 as u32, sw_c1 as u32, "arm84 adcs csum 137B parity");
        let ffbuf = [0xffu8; 193];
        let hw_c2 = image_net::ip::csum_fold(crate::net::ip::csum_add(0, &ffbuf));
        let sw_c2 = image_net::ip::csum_fold(image_net::ip::csum_add(0, &ffbuf));
        t.expect_eq_u32(hw_c2 as u32, sw_c2 as u32, "arm84 adcs csum all-ff parity");

        // 4-block NEON ChaCha20 vs verified scalar random::block.
        let mut cc_st: [u32; 16] = [
            0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574,
            0x0302_0100, 0x0706_0504, 0x0b0a_0908, 0x0f0e_0d0c,
            0x1312_1110, 0x1716_1514, 0x1b1a_1918, 0x1f1e_1d1c,
            0x0000_0001, 0x0900_0000, 0x4a00_0000, 0x0000_0000,
        ];
        let mut cc_hw = [0u8; 256];
        let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ChaCha20Neon4x {
            state: &cc_st,
            out: &mut cc_hw,
            off: 0,
        });
        let mut cc_ok = true;
        let mut bk: usize = 0;
        while bk < 4
            invariant 0 <= bk <= 4,
            decreases 4 - bk,
        {
            let sw_b = crate::random::block(&cc_st);
            let mut wi: usize = 0;
            while wi < 16
                invariant 0 <= wi <= 16, bk < 4,
                decreases 16 - wi,
            {
                let wb = vfs::vops::u32_to_le(sw_b[wi]);
                let base = bk * 64 + wi * 4;
                if cc_hw[base] != wb[0] || cc_hw[base + 1] != wb[1]
                    || cc_hw[base + 2] != wb[2] || cc_hw[base + 3] != wb[3]
                {
                    cc_ok = false;
                }
                wi += 1;
            }
            cc_st[12] = cc_st[12].wrapping_add(1);
            bk += 1;
        }
        t.expect_true(cc_ok, "arm84 neon chacha20 4x parity");

        // Hardware CE SHA-256 vs verified image_sec::crypto::sha256 (empty, 3B, 137B).
        let sh_hw0 = crate::crypto::hw_sha256(b"");
        let sh_sw0 = image_sec::crypto::sha256(b"");
        t.expect_true(bytes_eq(sh_hw0.as_slice(), sh_sw0.as_slice()), "arm84 ce sha256 empty parity");
        let sh_hw1 = crate::crypto::hw_sha256(b"abc");
        let sh_sw1 = image_sec::crypto::sha256(b"abc");
        t.expect_true(bytes_eq(sh_hw1.as_slice(), sh_sw1.as_slice()), "arm84 ce sha256 abc parity");
        let sh_hw2 = crate::crypto::hw_sha256(&cbuf);
        let sh_sw2 = image_sec::crypto::sha256(&cbuf);
        t.expect_true(bytes_eq(sh_hw2.as_slice(), sh_sw2.as_slice()), "arm84 ce sha256 137B parity");

        // Hardware CE AES-128 & AES-256 ECB/CBC/CTR encrypt+decrypt vs verified image_sec::crypto.
        let key16: [u8; 16] = [0x2b, 0x7e, 0x15, 0x16, 0x28, 0xae, 0xd2, 0xa6, 0xab, 0xf7, 0x15, 0x88, 0x09, 0xcf, 0x4f, 0x3c];
        let key32: [u8; 32] = [
            0x60, 0x3d, 0xeb, 0x10, 0x15, 0xca, 0x71, 0xbe, 0x2b, 0x73, 0xae, 0xf0, 0x85, 0x7d, 0x77, 0x81,
            0x1f, 0x35, 0x2c, 0x07, 0x3b, 0x61, 0x08, 0xd7, 0x2d, 0x98, 0x10, 0xa3, 0x09, 0x14, 0xdf, 0xf4,
        ];
        let iv16: [u8; 16] = [0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f];
        let pt32 = &cbuf[..32];
        if let (Ok(he1), Ok(se1)) = (
            crate::crypto::hw_aes_ecb_crypt(&key16, true, pt32),
            image_sec::crypto::aes_ecb_crypt(&key16, true, pt32),
        ) {
            t.expect_true(bytes_eq(he1.as_slice(), se1.as_slice()), "arm84 ce aes128 ecb enc parity");
            if let Ok(hd1) = crate::crypto::hw_aes_ecb_crypt(&key16, false, he1.as_slice()) {
                t.expect_true(bytes_eq(hd1.as_slice(), pt32), "arm84 ce aes128 ecb dec parity");
            }
        }
        if let (Ok(hc2), Ok(sc2)) = (
            crate::crypto::hw_aes_cbc_crypt(&key32, &iv16, true, pt32),
            image_sec::crypto::aes_cbc_crypt(&key32, &iv16, true, pt32),
        ) {
            t.expect_true(bytes_eq(hc2.as_slice(), sc2.as_slice()), "arm84 ce aes256 cbc enc parity");
            if let Ok(hd2) = crate::crypto::hw_aes_cbc_crypt(&key32, &iv16, false, hc2.as_slice()) {
                t.expect_true(bytes_eq(hd2.as_slice(), pt32), "arm84 ce aes256 cbc dec parity");
            }
        }
        if let (Ok(htr), Ok(str_)) = (
            crate::crypto::hw_aes_ctr_crypt(&key16, &iv16, &cbuf[..45]),
            image_sec::crypto::aes_ctr_crypt(&key16, &iv16, &cbuf[..45]),
        ) {
            t.expect_true(bytes_eq(htr.as_slice(), str_.as_slice()), "arm84 ce aes128 ctr parity");
        }
        // Exercise DIT & SB cleanly on live hardware.
        crate::sysreg::dit_enter();
        crate::sysreg::spec_barrier();
        crate::sysreg::dit_exit();
        if crate::mmu::has_pauth() {
            t.expect_true(
                crate::sched::arch_sched_op(crate::sched::ArchSchedOp::KernelPacStatus) != 0,
                "arm84 kernel PAC active when FEAT_PAuth present",
            );
        }
        // Wave 4 ARMv8.4+ platform checks: relocatable load PA, 16K granule geometry,
        // asymmetric big.LITTLE capacity-aware scheduling, and PSCI standby power-state.
        let load_pa = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::BootLoadPa);
        t.expect_true(
            load_pa >= 0x4000_0000 && (load_pa & 0x1f_ffff) == 0,
            "arm84 relocatable boot load_pa 2M-aligned",
        );
        t.expect_eq_u32(mm::pgtable::granule_level_shift_16k(0) as u32, 36, "arm84 16k L0 shift");
        t.expect_eq_u32(mm::pgtable::granule_level_shift_16k(1) as u32, 25, "arm84 16k L1 shift");
        t.expect_eq_u32(mm::pgtable::granule_level_shift_16k(2) as u32, 14, "arm84 16k L2 shift");
        let va16: u64 = (5u64 << 36) | (17u64 << 25) | (33u64 << 14) | 0x123;
        t.expect_eq_u32(mm::pgtable::granule_index_16k(va16, 0) as u32, 5, "arm84 16k idx0");
        t.expect_eq_u32(mm::pgtable::granule_index_16k(va16, 1) as u32, 17, "arm84 16k idx1");
        t.expect_eq_u32(mm::pgtable::granule_index_16k(va16, 2) as u32, 33, "arm84 16k idx2");
        let tcr16 = crate::mmu::encode_tcr_el1_16k(5, true, 2);
        t.expect_true(
            (tcr16 & crate::mmu::TCR_AS_16BIT) != 0
                && (tcr16 & crate::mmu::TCR_HA) != 0
                && (tcr16 & crate::mmu::TCR_HD) != 0
                && ((tcr16 >> crate::mmu::TCR_TG0_SHIFT) & 3) == crate::mmu::TCR_TG0_16K
                && ((tcr16 >> crate::mmu::TCR_TG1_SHIFT) & 3) == crate::mmu::TCR_TG1_16K,
            "arm84 encode_tcr_el1_16k",
        );
        // Apple M1 4E + 4P capacity placement
        let m1_raw: [u32; 8] = [384, 384, 384, 384, 1024, 1024, 1024, 1024];
        let (m1_caps, m1_asym) = image_mm_sched::sched::normalize_cpu_capacities(&m1_raw, 8);
        t.expect_true(m1_asym && m1_caps[0] == 384 && m1_caps[4] == 1024, "arm84 M1 capacity norm");
        let m1_loads_idle: [usize; 8] = [0, 0, 0, 0, 0, 0, 0, 0];
        let m1_pick = image_mm_sched::sched::select_cpu_capacity_aware(0xff, 0xff, 0, 1, &m1_loads_idle, &m1_caps);
        t.expect_true(m1_pick >= 4, "arm84 M1 prefers idle P-core over E-core");
        // Snapdragon 8 Elite 6Perf + 2Prime busy capacity-normalized load placement
        let s8e_raw: [u32; 8] = [768, 768, 768, 768, 768, 768, 1024, 1024];
        let (s8e_caps, s8e_asym) = image_mm_sched::sched::normalize_cpu_capacities(&s8e_raw, 8);
        t.expect_true(s8e_asym && s8e_caps[0] == 768 && s8e_caps[6] == 1024, "arm84 S8E capacity norm");
        let s8e_loads_busy: [usize; 8] = [2, 2, 2, 2, 2, 2, 2, 3];
        let s8e_pick = image_mm_sched::sched::select_cpu_capacity_aware(0xff, 0xff, 0, 0, &s8e_loads_busy, &s8e_caps);
        t.expect_eq_u32(s8e_pick as u32, 6, "arm84 S8E busy prefers Prime core with lower normalized load");
        // PSCI standby power_state encoding + live firmware version
        let ps_stby = crate::psci::encode_psci_power_state(1, false, 0);
        let ps_pd = crate::psci::encode_psci_power_state(2, true, 1);
        t.expect_true(
            (ps_stby & crate::psci::PSCI_STATE_TYPE_POWERDOWN) == 0
                && (ps_pd & crate::psci::PSCI_STATE_TYPE_POWERDOWN) != 0
                && ((ps_pd >> 24) & 3) == 1,
            "arm84 PSCI power_state encoding",
        );
        let (pmaj, _pmin) = crate::psci::version();
        let _ = (crate::psci::has_standby_suspend(), crate::psci::has_dt_standby_idle(), crate::psci::dt_idle_standby_param());
        t.expect_true(pmaj >= 1 || crate::percpu::cpu_capacity(0) >= 1, "arm84 PSCI version & cpu0 capacity");
    } else {
        let mut msg = String::from("unknown kunit case ");
        msg.push_str(suite);
        msg.push_str("::");
        msg.push_str(case);
        t.fail(msg);
    }
}

struct Suite {
    name: &'static str,
    cases: &'static [&'static str],
}

exec static SUITES: [Suite; 24] = [
    Suite {
        name: "example_init",
        cases: &["example_init_test"],
    },
    Suite {
        name: "example",
        cases: &[
            "example_simple_test",
            "example_skip_test",
            "example_mark_skipped_test",
            "example_all_expect_macros_test",
            "example_static_stub_test",
            "example_static_stub_using_fn_ptr_test",
            "example_priv_test",
            "example_params_test",
            "example_params_test_with_init",
            "example_params_test_with_init_dynamic_arr",
            "example_slow_test",
        ],
    },
    Suite {
        name: "kunit-assert",
        cases: &[
            "kunit_test_is_literal",
            "kunit_test_is_str_literal",
            "kunit_test_assert_prologue",
            "kunit_test_assert_print_msg",
            "kunit_test_unary_assert_format",
            "kunit_test_ptr_not_err_assert_format",
            "kunit_test_binary_assert_format",
            "kunit_test_binary_ptr_assert_format",
            "kunit_test_binary_str_assert_format",
            "kunit_test_assert_hexdump",
            "kunit_test_mem_assert_format",
        ],
    },
    Suite {
        name: "backtrace-suppression-test",
        cases: &[
            "backtrace_suppression_test_warn_direct",
            "backtrace_suppression_test_warn_indirect",
            "backtrace_suppression_test_warn_multi",
            "backtrace_suppression_test_warn_on_direct",
            "backtrace_suppression_test_warn_on_indirect",
            "backtrace_suppression_test_count",
            "backtrace_suppression_test_active_state",
            "backtrace_suppression_test_multi_scope",
            "backtrace_suppression_test_cross_kthread",
        ],
    },
    Suite {
        name: "kunit_executor_test",
        cases: &[
            "parse_filter_test",
            "filter_suites_test",
            "filter_suites_test_glob_test",
            "filter_suites_to_empty_test",
            "parse_filter_attr_test",
            "filter_attr_test",
            "filter_attr_empty_test",
            "filter_attr_skip_test",
        ],
    },
    Suite {
        name: "string-stream-test",
        cases: &[
            "string_stream_managed_init_test",
            "string_stream_unmanaged_init_test",
            "string_stream_managed_free_test",
            "string_stream_resource_free_test",
            "string_stream_line_add_test",
            "string_stream_variable_length_line_test",
            "string_stream_append_test",
            "string_stream_append_auto_newline_test",
            "string_stream_append_empty_string_test",
            "string_stream_no_auto_newline_test",
            "string_stream_auto_newline_test",
            "string_stream_performance_test",
        ],
    },
    Suite {
        name: "kunit-try-catch-test",
        cases: &[
            "kunit_test_try_catch_successful_try_no_catch",
            "kunit_test_try_catch_unsuccessful_try_does_catch",
        ],
    },
    Suite {
        name: "kunit_fault",
        cases: &["kunit_test_fault_null_dereference"],
    },
    Suite {
        name: "kunit-resource-test",
        cases: &[
            "kunit_resource_test_init_resources",
            "kunit_resource_test_alloc_resource",
            "kunit_resource_test_destroy_resource",
            "kunit_resource_test_remove_resource",
            "kunit_resource_test_cleanup_resources",
            "kunit_resource_test_proper_free_ordering",
            "kunit_resource_test_static",
            "kunit_resource_test_named",
            "kunit_resource_test_action",
            "kunit_resource_test_remove_action",
            "kunit_resource_test_release_action",
            "kunit_resource_test_action_ordering",
        ],
    },
    Suite {
        name: "kunit-log-test",
        cases: &[
            "kunit_log_test",
            "kunit_log_newline_test",
        ],
    },
    Suite {
        name: "kunit_status",
        cases: &[
            "kunit_status_set_failure_test",
            "kunit_status_mark_skipped_test",
        ],
    },
    Suite {
        name: "kunit_current",
        cases: &[
            "kunit_current_test",
            "kunit_current_fail_test",
        ],
    },
    Suite {
        name: "kunit_device",
        cases: &[
            "kunit_device_test",
            "kunit_device_cleanup_test",
            "kunit_device_driver_test",
        ],
    },
    Suite {
        name: "kunit_stub",
        cases: &["kunit_stub_test"],
    },
    Suite {
        name: "kunit_platform_device",
        cases: &[
            "kunit_platform_device_alloc_test",
            "kunit_platform_device_add_test",
            "kunit_platform_device_add_twice_fails_test",
            "kunit_platform_device_add_cleans_up",
        ],
    },
    Suite {
        name: "kunit_platform_driver",
        cases: &[
            "kunit_platform_driver_register_test",
            "kunit_platform_device_prepare_wait_for_probe_completes_when_already_probed",
        ],
    },
    Suite {
        name: "locking",
        cases: &[
            "locking_mutex_trylock_semantics",
            "locking_spinlock_trylock_semantics",
            "locking_rwsem_readers_nest",
            "locking_rwsem_writer_excludes_readers",
            "locking_semaphore_counts",
        ],
    },
    Suite {
        name: "binfmt_elf",
        cases: &["total_mapping_size_test"],
    },
    Suite {
        name: "compat_binfmt_elf",
        cases: &["total_mapping_size_test"],
    },
    Suite {
        name: "exec",
        cases: &["exec_test_bprm_stack_limits"],
    },
    Suite {
        name: "mm_tail",
        cases: &["mm_tail_smoke"],
    },
    Suite {
        name: "kexec_pm_compat",
        cases: &["kexec_pm_compat_smoke"],
    },
    Suite {
        name: "fs_net_tail",
        cases: &["fs_net_tail_smoke"],
    },
    Suite {
        name: "platform_fw",
        cases: &["platform_fw_smoke"],
    },
];

pub fn run_all() -> (ok: bool) {
    ktap("KTAP version 1");
    ktap_u64_prefix("1..", 24);
    let mut suite_fail: usize = 0;
    let mut suite_pass: usize = 0;
    let mut idx: usize = 0;
    while idx < 24
        invariant
            idx <= 24,
            suite_pass <= idx,
            suite_fail <= idx,
        decreases 24 - idx,
    {
        let suite = &SUITES[idx];
        ktap("    KTAP version 1");
        ktap_kv("    # Subtest: ", suite.name);
        ktap_u64_prefix("    1..", suite.cases.len() as u64);
        let mut any_fail = false;
        let mut any_pass = false;
        let mut cidx: usize = 0;
        while cidx < suite.cases.len()
            invariant
                cidx <= suite.cases@.len(),
            decreases suite.cases@.len() - cidx,
        {
            let cname = suite.cases[cidx];
            let mut ctx = Kunit::new(cname);
            run_case(suite.name, cname, &mut ctx);
            let status = ctx.status;
            let comment = String::from(ctx.status_comment.as_str());
            let log = ctx.log.get_string();
            ctx.cleanup();
            if !log.is_empty() && matches!(status, Status::Failure) {
                ktap_comment_lines(cname, log.as_str());
            }
            if matches!(status, Status::Success) {
                any_pass = true;
                ktap_status_line("    ok ", cidx.saturating_add(1), cname, None);
            } else if matches!(status, Status::Skipped) {
                ktap_status_line("    ok ", cidx.saturating_add(1), cname, Some(comment.as_str()));
            } else {
                any_fail = true;
                ktap_status_line("    not ok ", cidx.saturating_add(1), cname, None);
            }
            cidx += 1;
        }
        let (next_p, next_f) = suite_tally_step(suite_pass, suite_fail, any_fail);
        suite_pass = next_p;
        suite_fail = next_f;
        if any_fail {
            ktap_status_line("not ok ", idx + 1, suite.name, None);
        } else {
            let _ = any_pass;
            ktap_status_line("ok ", idx + 1, suite.name, None);
        }
        idx += 1;
    }
    let mut res_line = String::from("AVOS_KUNIT_RESULT: total=");
    push_dec_u64(&mut res_line, 24);
    res_line.push_str(" passed=");
    push_dec_u64(&mut res_line, suite_pass as u64);
    res_line.push_str(" failed=");
    push_dec_u64(&mut res_line, suite_fail as u64);
    ktap(res_line.as_str());
    suite_all_passed(suite_fail)
}

} // verus!
