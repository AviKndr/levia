// SPDX-License-Identifier: Apache-2.0
//! execve: ELF executables, their interpreter, and #! scripts. Compare
//! fs/exec.c (do_execveat_common, begin_new_exec), fs/binfmt_elf.c
//! (load_elf_binary, create_elf_tables) and fs/binfmt_script.c.
extern crate alloc;
use crate::process::{self, current_process, current_thread};
use crate::uaccess;
use crate::usermm::{self, FileRef, Mm, Vma, PROT_READ, PROT_WRITE, STACK_TOP};
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::lockdep::LockClass;
use sync::shared::Shared;
use sync::spin::SpinLock;
use uapi::PtRegs;
use vfs::errno::*;
use vfs::Ino;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

pub use image_fs::elf::*;

verus! {

pub const ET_CORE: u16 = 4;
pub const EM_AARCH64: u16 = 183;
pub const ELF_PT_LOAD: u32 = 1;
pub const ELF_PT_NOTE: u32 = 4;
pub const ELF_NOTE_PRSTATUS: u32 = 1;
pub const ELF_NOTE_PRFPREG: u32 = 2;
pub const ELF_NOTE_PRPSINFO: u32 = 3;
pub const ELF_NOTE_AUXV: u32 = 6;
pub const KASLR_EXEC_SLIDE_MASK: u64 = 0x3_ffff;
pub const KASLR_MMAP_SLIDE_MASK: u64 = 0x3ff;

pub fn kaslr_exec_bias(e_type: u16, entropy: u64) -> (bias: u64)
    ensures
        (bias % 4096u64) == 0u64,
        e_type != ET_DYN ==> bias == 0u64,
        e_type == ET_DYN ==> (
            0x0000_aaaa_aaaa_0000u64 <= bias
            && bias <= 0x0000_aaaa_aaaa_0000u64 + (KASLR_EXEC_SLIDE_MASK * 4096u64)
            && bias < crate::usermm::TASK_SIZE
        ),
{
    if e_type == ET_DYN {
        let pages = entropy % (KASLR_EXEC_SLIDE_MASK + 1);
        0x0000_aaaa_aaaa_0000u64 + (pages * 4096u64)
    } else {
        0
    }
}

pub fn kaslr_mmap_slide(entropy: u64) -> (slide: u64)
    ensures
        (slide % 4096u64) == 0u64,
        slide <= KASLR_MMAP_SLIDE_MASK * 4096u64,
{
    (entropy % (KASLR_MMAP_SLIDE_MASK + 1)) * 4096u64
}

fn push_u16_le(out: &mut Vec<u8>, v: u16)
    ensures
        final(out)@.len() == old(out)@.len() + 2,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    out.push(b0);
    out.push(b1);
}

fn push_u32_le(out: &mut Vec<u8>, v: u32)
    ensures
        final(out)@.len() == old(out)@.len() + 4,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    #[verifier::truncate]
    let b2 = (v >> 16) as u8;
    #[verifier::truncate]
    let b3 = (v >> 24) as u8;
    out.push(b0);
    out.push(b1);
    out.push(b2);
    out.push(b3);
}

fn push_u64_le(out: &mut Vec<u8>, v: u64)
    ensures
        final(out)@.len() == old(out)@.len() + 8,
        forall|k: int| 0 <= k < old(out)@.len() ==> final(out)@[k] == old(out)@[k],
{
    #[verifier::truncate]
    let lo = v as u32;
    #[verifier::truncate]
    let hi = (v >> 32) as u32;
    push_u32_le(out, lo);
    push_u32_le(out, hi);
}

pub fn encode_elf64_note_entry(name: &[u8], ntype: u32, desc: &[u8], out: &mut Vec<u8>)
    requires
        name@.len() < usize::MAX,
    ensures
        final(out)@.len() >= old(out)@.len() + 12,
        ((final(out)@.len() - old(out)@.len()) % 4) == 0,
{
    let nlen = name.len();
    let dlen = desc.len();
    #[verifier::truncate]
    let nsz = (nlen + 1) as u32;
    #[verifier::truncate]
    let dsz = dlen as u32;
    push_u32_le(out, nsz);
    push_u32_le(out, dsz);
    push_u32_le(out, ntype);
    let mut i: usize = 0;
    while i < nlen
        invariant
            0 <= i <= nlen,
            nlen == name@.len(),
            out@.len() == old(out)@.len() + 12 + i,
        decreases nlen - i,
    {
        out.push(name[i]);
        i += 1;
    }
    out.push(0);
    let total_name = nlen + 1;
    let npad = (4 - (total_name % 4)) % 4;
    let mut p: usize = 0;
    while p < npad
        invariant
            0 <= p <= npad,
            out@.len() == old(out)@.len() + 12 + total_name + p,
        decreases npad - p,
    {
        out.push(0);
        p += 1;
    }
    let mut j: usize = 0;
    while j < dlen
        invariant
            0 <= j <= dlen,
            dlen == desc@.len(),
            out@.len() == old(out)@.len() + 12 + total_name + npad + j,
        decreases dlen - j,
    {
        out.push(desc[j]);
        j += 1;
    }
    let dpad = (4 - (dlen % 4)) % 4;
    let mut q: usize = 0;
    while q < dpad
        invariant
            0 <= q <= dpad,
            out@.len() == old(out)@.len() + 12 + total_name + npad + dlen + q,
        decreases dpad - q,
    {
        out.push(0);
        q += 1;
    }
}

fn put_u16_at_392(buf: &mut [u8; 392], off: usize, v: u16)
    requires off + 2 <= 392,
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
}

fn put_u32_at_392(buf: &mut [u8; 392], off: usize, v: u32)
    requires off + 4 <= 392,
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    #[verifier::truncate]
    let b2 = (v >> 16) as u8;
    #[verifier::truncate]
    let b3 = (v >> 24) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
    buf[off + 2] = b2;
    buf[off + 3] = b3;
}

fn put_u64_at_392(buf: &mut [u8; 392], off: usize, v: u64)
    requires off + 8 <= 392,
{
    #[verifier::truncate]
    let lo = v as u32;
    #[verifier::truncate]
    let hi = (v >> 32) as u32;
    put_u32_at_392(buf, off, lo);
    put_u32_at_392(buf, off + 4, hi);
}

/// Encode Linux AArch64 `struct elf_prstatus` (`NT_PRSTATUS`, 392 bytes).
pub fn encode_elf_prstatus(
    sig: u32,
    pid: u32,
    ppid: u32,
    pgrp: u32,
    sid: u32,
    gp_words: &[u64; 34],
    fp_valid: bool,
) -> (out: [u8; 392])
    ensures
        out@.len() == 392,
{
    let mut b = [0u8; 392];
    put_u32_at_392(&mut b, 0, sig); // pr_info.si_signo
    #[verifier::truncate]
    let cursig = sig as u16;
    put_u16_at_392(&mut b, 12, cursig); // pr_cursig
    put_u32_at_392(&mut b, 32, pid);
    put_u32_at_392(&mut b, 36, ppid);
    put_u32_at_392(&mut b, 40, pgrp);
    put_u32_at_392(&mut b, 44, sid);
    let mut i: usize = 0;
    while i < 34
        invariant 0 <= i <= 34,
        decreases 34 - i,
    {
        put_u64_at_392(&mut b, 112 + i * 8, gp_words[i]);
        i += 1;
    }
    put_u32_at_392(&mut b, 384, if fp_valid { 1 } else { 0 });
    b
}

fn put_u32_at_136(buf: &mut [u8; 136], off: usize, v: u32)
    requires off + 4 <= 136,
    ensures
        forall|k: int| (0 <= k < 136 && (k < (off as int) || k >= (off as int) + 4))
            ==> final(buf)@[k] == old(buf)@[k],
{
    #[verifier::truncate]
    let b0 = v as u8;
    #[verifier::truncate]
    let b1 = (v >> 8) as u8;
    #[verifier::truncate]
    let b2 = (v >> 16) as u8;
    #[verifier::truncate]
    let b3 = (v >> 24) as u8;
    buf[off] = b0;
    buf[off + 1] = b1;
    buf[off + 2] = b2;
    buf[off + 3] = b3;
}

/// Encode Linux 64-bit `struct elf_prpsinfo` (`NT_PRPSINFO`, 136 bytes).
pub fn encode_elf_prpsinfo(
    uid: u32,
    gid: u32,
    pid: u32,
    ppid: u32,
    pgrp: u32,
    sid: u32,
    comm: &[u8],
    args: &[u8],
) -> (out: [u8; 136])
    ensures
        out@.len() == 136,
        out@[1] == b'R',
        out@[55] == 0u8,
        out@[135] == 0u8,
{
    let mut b = [0u8; 136];
    b[0] = 0;
    b[1] = b'R';
    put_u32_at_136(&mut b, 16, uid);
    put_u32_at_136(&mut b, 20, gid);
    put_u32_at_136(&mut b, 24, pid);
    put_u32_at_136(&mut b, 28, ppid);
    put_u32_at_136(&mut b, 32, pgrp);
    put_u32_at_136(&mut b, 36, sid);
    let flen = if comm.len() < 15 { comm.len() } else { 15 };
    let mut i: usize = 0;
    while i < flen
        invariant
            0 <= i <= flen <= 15 && flen <= comm@.len(),
            b@[1] == b'R',
            b@[55] == 0u8,
            b@[135] == 0u8,
        decreases flen - i,
    {
        b[40 + i] = comm[i];
        i += 1;
    }
    let alen = if args.len() < 79 { args.len() } else { 79 };
    let mut j: usize = 0;
    while j < alen
        invariant
            0 <= j <= alen <= 79 && alen <= args@.len(),
            b@[1] == b'R',
            b@[55] == 0u8,
            b@[135] == 0u8,
        decreases alen - j,
    {
        let ch = args[j];
        b[56 + j] = if ch == 0 { b' ' } else { ch };
        j += 1;
    }
    b
}

/// Encode ELF64 `ET_CORE` (`EM_AARCH64`) header + `PT_NOTE` + `PT_LOAD` program headers.
/// Each tuple in `segs` is `(vaddr, file_offset, len_bytes, p_flags)`.
pub fn encode_elf64_core_header_and_phdrs(
    note_off: u64,
    note_sz: u64,
    segs: &[(u64, u64, u64, u32)],
) -> (out: Vec<u8>)
    ensures
        out@.len() >= 120,
        out@[0] == 0x7fu8 && out@[1] == b'E' && out@[2] == b'L' && out@[3] == b'F',
        out@[4] == 2u8 && out@[5] == 1u8,
{
    let mut out: Vec<u8> = Vec::new();
    // e_ident[16]
    out.push(0x7f);
    out.push(b'E');
    out.push(b'L');
    out.push(b'F');
    out.push(2); // ELFCLASS64
    out.push(1); // ELFDATA2LSB
    out.push(1); // EV_CURRENT
    let mut z: usize = 0;
    while z < 9
        invariant
            0 <= z <= 9,
            out@.len() == 7 + z,
            out@[0] == 0x7fu8 && out@[1] == b'E' && out@[2] == b'L' && out@[3] == b'F',
            out@[4] == 2u8 && out@[5] == 1u8,
        decreases 9 - z,
    {
        out.push(0);
        z += 1;
    }
    push_u16_le(&mut out, ET_CORE);
    push_u16_le(&mut out, EM_AARCH64);
    push_u32_le(&mut out, 1); // e_version
    push_u64_le(&mut out, 0); // e_entry
    push_u64_le(&mut out, 64); // e_phoff
    push_u64_le(&mut out, 0); // e_shoff
    push_u32_le(&mut out, 0); // e_flags
    push_u16_le(&mut out, 64); // e_ehsize
    push_u16_le(&mut out, 56); // e_phentsize
    let phnum: u16 = if segs.len() < 65534 { (1 + segs.len()) as u16 } else { 65535 };
    push_u16_le(&mut out, phnum);
    push_u16_le(&mut out, 0);
    push_u16_le(&mut out, 0);
    push_u16_le(&mut out, 0);

    // PT_NOTE phdr
    push_u32_le(&mut out, ELF_PT_NOTE);
    push_u32_le(&mut out, 0);
    push_u64_le(&mut out, note_off);
    push_u64_le(&mut out, 0);
    push_u64_le(&mut out, 0);
    push_u64_le(&mut out, note_sz);
    push_u64_le(&mut out, 0);
    push_u64_le(&mut out, 4);

    let lim: usize = if phnum > 0 { (phnum - 1) as usize } else { 0 };
    let cnt: usize = if segs.len() < lim { segs.len() } else { lim };
    let mut i: usize = 0;
    while i < cnt
        invariant
            0 <= i <= cnt <= segs@.len(),
            out@.len() == 120 + i * 56,
            out@[0] == 0x7fu8 && out@[1] == b'E' && out@[2] == b'L' && out@[3] == b'F',
            out@[4] == 2u8 && out@[5] == 1u8,
        decreases cnt - i,
    {
        let (vaddr, off, len, flags) = segs[i];
        push_u32_le(&mut out, ELF_PT_LOAD);
        push_u32_le(&mut out, flags);
        push_u64_le(&mut out, off);
        push_u64_le(&mut out, vaddr);
        push_u64_le(&mut out, vaddr);
        push_u64_le(&mut out, len);
        push_u64_le(&mut out, len);
        push_u64_le(&mut out, 4096);
        i += 1;
    }
    out
}

struct Opened {
    fs: vfs::FsHandle,
    ino: Ino,
    mnt: usize,
    path: String,
    attr: vfs::Attr,
    nosuid: bool,
}

fn cstr_lossy_until_nul(b: &[u8]) -> String {
    let mut end: usize = 0;
    while end < b.len()
        invariant
            end <= b@.len(),
        decreases b@.len() - end,
    {
        if b[end] == 0 {
            break;
        }
        end += 1;
    }
    bytes_lossy_to_string(&b[..end])
}

fn bytes_lossy_to_string(b: &[u8]) -> String {
    if vfs::vops::is_valid_utf8(b) {
        if let Ok(s) = vfs::vops::bytes_slice_to_utf8_string(b) {
            return s;
        }
    }
    let mut s = String::new();
    let mut i: usize = 0;
    while i < b.len()
        invariant
            i <= b@.len(),
        decreases b@.len() - i,
    {
        let c = b[i];
        s.push(if c < 128 { c as char } else { '?' });
        i += 1;
    }
    s
}

fn path_basename_15(path: &str) -> String {
    let b = path.as_bytes();
    let mut start: usize = b.len();
    while start > 0
        invariant
            start <= b@.len(),
        decreases start,
    {
        if b[start - 1] == b'/' {
            break;
        }
        start -= 1;
    }
    let rem = b.len() - start;
    let take = if rem < 15 { rem } else { 15 };
    bytes_lossy_to_string(&b[start..start + take])
}

fn open_exec_loc(l: vfs::Loc, path_hint: Option<&str>) -> Result<Opened, i32> {
    let ns = crate::storage::ns();
    if ns.mount_flags(l) & vfs::MNT_NOEXEC != 0 {
        return Err(EACCES);
    }
    let a = ns.stat(l)?;
    if vfs::is_lnk(a.mode) {
        return Err(ELOOP);
    }
    if vfs::is_dir(a.mode) {
        return Err(EACCES);
    }
    if a.mode & vfs::S_IFMT != vfs::S_IFREG {
        return Err(EACCES);
    }
    crate::perm::check_loc(&ns.fs(l), l.ino, &a, vfs::MAY_EXEC)?;
    if crate::locks::has_open_writers((ns.fs_id(l), l.ino)) {
        return Err(ETXTBSY);
    }
    let full = match ns.path_of(l) {
        Ok(p) => p,
        Err(_) => {
            let h = match path_hint {
                Some(v) => v,
                None => "",
            };
            let raw = if vfs::vops::bytes_starts_with(h.as_bytes(), b"/") {
                String::from(h)
            } else {
                let cwd = match current_process() {
                    Some(p) => p.fs.lock_irqsave().cwd,
                    None => ns.root(),
                };
                let bp = match ns.path_of(cwd) {
                    Ok(v) => v,
                    Err(_) => String::from("/"),
                };
                let mut r = String::new();
                r.push_str(bp.as_str());
                if !vfs::vops::str_eq(bp.as_str(), "/") {
                    r.push('/');
                }
                r.push_str(h);
                r
            };
            crate::landlock::normalize_abs_path(&raw)
        }
    };
    if crate::landlock::has_rules() {
        crate::landlock::check_path(&full, crate::landlock::LANDLOCK_ACCESS_FS_EXECUTE)?;
    }
    if crate::fanotify::has_perm_marks() {
        crate::fanotify::notify_perm(&ns, l, false, crate::fanotify::FAN_OPEN_PERM | crate::fanotify::FAN_OPEN_EXEC_PERM)?;
    }
    if crate::fanotify::has_marks() {
        crate::fanotify::notify_file(&ns, l, None, crate::fanotify::FAN_OPEN | crate::fanotify::FAN_OPEN_EXEC, false);
    }
    let nosuid = ns.mount_flags(l) & vfs::MNT_NOSUID != 0;
    Ok(Opened { fs: ns.fs(l), ino: l.ino, mnt: l.mnt, path: full, attr: a, nosuid })
}

fn read_at(o: &Opened, off: u64, len: usize) -> Result<Vec<u8>, i32> {
    if len == 0 {
        return Ok(Vec::new());
    }
    let mut out = vfs::vops::vec_zeroed(len);
    let mut done: usize = 0;
    while done < len
        invariant
            0 <= done <= len,
            out@.len() == len,
        decreases len - done,
    {
        let cur_off = off.checked_add(done as u64).ok_or(ENOEXEC_)?;
        let n = o.fs.read(o.ino, cur_off, &mut out.as_mut_slice()[done..len])?;
        if n == 0 {
            break;
        }
        let step = if n < len - done { n } else { len - done };
        done += step;
    }
    if done > 0 {
        crate::syscall_fs::verify_fsverity_read(&o.fs, o.ino, off, done)?;
    }
    if done < len {
        out.truncate(done);
    }
    Ok(out)
}

struct Loaded {
    entry: u64,
    phdr: u64,
    phnum: u64,
    base: u64,
    end: u64,
    interp: Option<String>,
    /// load_elf_binary()'s start_code, end_code, start_data, end_data
    start_code: u64,
    end_code: u64,
    start_data: u64,
    end_data: u64,
}

/// Map one ELF image into `mm` at `bias` (0 for ET_EXEC).
fn load(mm: &mut Mm, o: &Opened, hdr: &[u8], bias: u64, pre_buf: Option<&[u8]>) -> Result<Loaded, i32> {
    let eh = parse_elf64_header(hdr)?;
    let ph_bytes = validate_phdr_table(eh.e_phoff, eh.e_phentsize, eh.e_phnum)?;
    let ph_owned: Option<Vec<u8>> = match pre_buf {
        Some(pb) => {
            if eh.e_phoff <= (pb.len() as u64) && ph_bytes <= pb.len() - (eh.e_phoff as usize) {
                None
            } else {
                Some(read_at(o, eh.e_phoff, ph_bytes)?)
            }
        }
        None => Some(read_at(o, eh.e_phoff, ph_bytes)?),
    };
    let ph: &[u8] = match &ph_owned {
        Some(v) => v.as_slice(),
        None => match pre_buf {
            Some(pb) => {
                let off = eh.e_phoff as usize;
                if eh.e_phoff > (pb.len() as u64) || ph_bytes > pb.len() - off {
                    return Err(ENOEXEC_);
                }
                &pb[off..off + ph_bytes]
            }
            None => return Err(ENOEXEC_),
        },
    };
    if ph.len() < ph_bytes {
        return Err(ENOEXEC_);
    }
    // execve opens the file for reading only
    let fref = FileRef::new(o.fs.clone(), o.ino, o.mnt, o.path.clone(), false);
    let entry = bias.checked_add(eh.e_entry).ok_or(ENOEXEC_)?;
    let mut l = Loaded {
        entry, phdr: 0, phnum: eh.e_phnum as u64, base: bias, end: 0, interp: None,
        start_code: u64::MAX, end_code: 0, start_data: 0, end_data: 0,
    };
    let mut first_load: Option<(u64, u64)> = None;
    let phnum = eh.e_phnum as usize;
    let mut i: usize = 0;
    while i < phnum
        invariant
            0 <= i <= phnum,
            phnum == (eh.e_phnum as usize),
            ph@.len() >= phnum * PHDR64_SIZE,
        decreases phnum - i,
    {
        proof {
            assert(i < usize::MAX / PHDR64_SIZE && (i + 1) * PHDR64_SIZE <= ph@.len())
                by (nonlinear_arith)
                requires
                    i < phnum,
                    phnum <= (u16::MAX as usize),
                    ph@.len() >= phnum * PHDR64_SIZE,
                    PHDR64_SIZE == 56usize;
        }
        let phdr = parse_elf64_phdr(&ph, i);
        match phdr.p_type {
            PT_INTERP => {
                let s = read_at(o, phdr.p_offset, phdr.p_filesz as usize)?;
                l.interp = Some(cstr_lossy_until_nul(s.as_slice()));
            }
            PT_PHDR => l.phdr = bias.checked_add(phdr.p_vaddr).ok_or(ENOEXEC_)?,
            PT_LOAD => {
                if first_load.is_none() {
                    first_load = Some((phdr.p_vaddr, phdr.p_offset));
                }
                // the lowest executable segment starts the code, the highest
                // segment the data; file ends close them
                let seg_x = (phdr.p_flags & 1u32) != 0;
                if seg_x && phdr.p_vaddr < l.start_code {
                    l.start_code = phdr.p_vaddr;
                }
                if l.start_data < phdr.p_vaddr {
                    l.start_data = phdr.p_vaddr;
                }
                let seg_fend = phdr.p_vaddr.wrapping_add(phdr.p_filesz);
                if seg_x && l.end_code < seg_fend {
                    l.end_code = seg_fend;
                }
                if l.end_data < seg_fend {
                    l.end_data = seg_fend;
                }
                let plan = plan_pt_load(&phdr, bias)?;
                if plan.has_file_vma {
                    mm.insert(Vma {
                        start: plan.start, end: plan.file_top, prot: plan.prot, shared: false,
                        file: Some((fref.clone(), plan.file_off_down)),
                        grows_down: false, is_brk: false, file_end: plan.file_end, sysv: None,
                        special: None, locked: false, may_write: true, wipe_on_fork: false,
                        dontdump: false, sealed: false, hugetlb: false, anon_name: None, wr_guard: None,
                    });
                }
                if plan.has_bss_vma {
                    mm.insert(Vma {
                        start: plan.bss_start, end: plan.mem_top, prot: plan.prot, shared: false,
                        file: None, grows_down: false, is_brk: false, file_end: 0, sysv: None,
                        special: None, locked: false, may_write: true, wipe_on_fork: false,
                        dontdump: false, sealed: false, hugetlb: false, anon_name: None, wr_guard: None,
                    });
                }
                if plan.mem_top > l.end {
                    l.end = plan.mem_top;
                }
            }
            _ => {}
        }
        i += 1;
    }
    l.start_code = l.start_code.wrapping_add(bias);
    l.end_code = l.end_code.wrapping_add(bias);
    l.start_data = l.start_data.wrapping_add(bias);
    l.end_data = l.end_data.wrapping_add(bias);
    if l.phdr == 0 {
        if let Some((v, o0)) = first_load {
            l.phdr = bias.checked_add(v)
                .and_then(|x| x.checked_add(eh.e_phoff))
                .and_then(|x| x.checked_sub(o0))
                .unwrap_or(0);
        }
    }
    Ok(l)
}

/// `do_execveat_common()`: replace the calling process's image.
pub fn exec(regs: &mut PtRegs, path: &str, argv: &[String], envp: &[String]) -> Result<(), i32> {
    let ns = crate::storage::ns();
    let cwd = match current_process() {
        Some(p) => p.fs.lock_irqsave().cwd,
        None => ns.root(),
    };
    let (l, rp) = ns.resolve_with_path(cwd, path, true)?;
    let hint = match rp {
        Some(s) => s,
        None => String::from(path),
    };
    exec_opened(regs, open_exec_loc(l, Some(hint.as_str()))?, path, path, false, argv, envp, 0)
}

/// `filename` is `bprm->filename`: the name passed to execve, or
/// `/dev/fd/N` or `/dev/fd/N/name` for a descriptor. `comm_from_dentry` is
/// set for `AT_EMPTY_PATH`, where comm is the file's own name.
pub fn exec_loc(
    regs: &mut PtRegs,
    l: vfs::Loc,
    path_hint: &str,
    filename: &str,
    comm_from_dentry: bool,
    argv: &[String],
    envp: &[String],
) -> Result<(), i32> {
    let o = open_exec_loc(l, Some(path_hint))?;
    exec_opened(regs, o, filename, filename, comm_from_dentry, argv, envp, 0)
}

/// `filename` stays `bprm->filename` through `#!` interpreters: comm and
/// AT_EXECFN come from it. `interp_arg` is the name a script interpreter
/// gets after its own arguments (`bprm->interp`): `filename` for the first
/// script, then each interpreter's name as written. `/proc/<pid>/exe` is
/// the resolved file, `o.path`.
#[verifier::exec_allows_no_decreases_clause]
fn exec_opened(
    regs: &mut PtRegs,
    o: Opened,
    filename: &str,
    interp_arg: &str,
    comm_from_dentry: bool,
    argv: &[String],
    envp: &[String],
    depth: usize,
) -> Result<(), i32> {
    if depth == 0 && crate::selinux::is_binary_policy_loaded() {
        if let Some(cp) = current_process() {
            let (cur, next) = {
                let se = cp.selinux.lock_irqsave();
                (se.current.clone(), se.exec.clone())
            };
            if !next.is_empty() {
                let fctx = crate::syscall_fs::selinux_inode_ctx(&crate::storage::ns(), vfs::Loc { mnt: o.mnt, ino: o.ino });
                crate::selinux::check_exec_transition(&cur, &next, &fctx)?;
            }
        }
    }
    let head = read_at(&o, 0, 1024)?;
    if vfs::vops::bytes_starts_with(head.as_slice(), b"#!") {
        if depth > 4 || head.len() < 2 {
            return Err(if depth > 4 { ELOOP } else { ENOEXEC_ });
        }
        let mut line_end: usize = 2;
        while line_end < head.len() && head[line_end] != b'\n'
            invariant
                2 <= line_end <= head@.len(),
            decreases head@.len() - line_end,
        {
            line_end += 1;
        }
        let line_trimmed = vfs::vops::bytes_trim(&head.as_slice()[2..line_end]);
        let mut sep: usize = 0;
        while sep < line_trimmed.len() && line_trimmed[sep] != b' ' && line_trimmed[sep] != b'\t'
            invariant
                0 <= sep <= line_trimmed@.len(),
            decreases line_trimmed@.len() - sep,
        {
            sep += 1;
        }
        let interp_s = bytes_lossy_to_string(&line_trimmed[..sep]);
        let arg_bytes = vfs::vops::bytes_trim(&line_trimmed[sep..]);
        if interp_s.as_str().len() == 0 {
            return Err(ENOEXEC_);
        }
        let mut nargv = Vec::new();
        nargv.push(interp_s.clone());
        if arg_bytes.len() > 0 {
            nargv.push(bytes_lossy_to_string(arg_bytes));
        }
        nargv.push(String::from(interp_arg));
        let mut ai: usize = 1;
        while ai < argv.len() {
            nargv.push(argv[ai].clone());
            ai += 1;
        }
        let ns = crate::storage::ns();
        let cwd = match current_process() {
            Some(p) => p.fs.lock_irqsave().cwd,
            None => ns.root(),
        };
        let (l, rp) = ns.resolve_with_path(cwd, interp_s.as_str(), true)?;
        let ihint = match rp {
            Some(s) => s,
            None => interp_s.clone(),
        };
        return exec_opened(
            regs,
            open_exec_loc(l, Some(ihint.as_str()))?,
            filename,
            interp_s.as_str(),
            comm_from_dentry,
            &nargv,
            envp,
            depth + 1,
        );
    }
    let hdr = if head.len() >= EHDR64_SIZE {
        &head.as_slice()[..EHDR64_SIZE]
    } else {
        return Err(ENOEXEC_);
    };
    let _ = parse_elf64_header(hdr)?;
    let p = current_process().ok_or(EINVAL)?;
    let raw_rlim = p.rlimit_stack.load();
    let c1 = if raw_rlim < (128u64 << 20) { raw_rlim } else { 128u64 << 20 };
    let stack_lim = if c1 > 128 * 1024 { c1 } else { 128 * 1024 };
    let mut argv_bytes: u64 = 0;
    let mut i: usize = 0;
    while i < argv.len() {
        argv_bytes = argv_bytes.saturating_add((argv[i].as_str().len() as u64).saturating_add(1).saturating_add(8));
        i += 1;
    }
    let mut envp_bytes: u64 = 0;
    let mut ei: usize = 0;
    while ei < envp.len() {
        envp_bytes = envp_bytes.saturating_add((envp[ei].as_str().len() as u64).saturating_add(1).saturating_add(8));
        ei += 1;
    }
    let total_arg_bytes = (filename.len() as u64).saturating_add(1).saturating_add(argv_bytes).saturating_add(envp_bytes).saturating_add(4096);
    if total_arg_bytes > stack_lim {
        return Err(E2BIG);
    }
    let mmref = Mm::new().ok_or(ENOMEM)?;
    let mut kaslr_rnd = [0u8; 32];
    crate::random::fill(&mut kaslr_rnd);
    let pie_ent = vfs::vops::u64_from_le([
        kaslr_rnd[0], kaslr_rnd[1], kaslr_rnd[2], kaslr_rnd[3],
        kaslr_rnd[4], kaslr_rnd[5], kaslr_rnd[6], kaslr_rnd[7],
    ]);
    let mmap_ent = vfs::vops::u64_from_le([
        kaslr_rnd[8], kaslr_rnd[9], kaslr_rnd[10], kaslr_rnd[11],
        kaslr_rnd[12], kaslr_rnd[13], kaslr_rnd[14], kaslr_rnd[15],
    ]);
    let brk_ent = vfs::vops::u64_from_le([
        kaslr_rnd[16], kaslr_rnd[17], kaslr_rnd[18], kaslr_rnd[19],
        kaslr_rnd[20], kaslr_rnd[21], kaslr_rnd[22], kaslr_rnd[23],
    ]);
    let stack_ent = vfs::vops::u64_from_le([
        kaslr_rnd[24], kaslr_rnd[25], kaslr_rnd[26], kaslr_rnd[27],
        kaslr_rnd[28], kaslr_rnd[29], kaslr_rnd[30], kaslr_rnd[31],
    ]);
    let pers = match current_process() {
        Some(ref pr) => pr.personality.load(),
        None => 0u32,
    };
    let no_rand = (pers & 0x0004_0000) != 0;
    let stack_top = usermm::aslr_stack_top(STACK_TOP, stack_ent, pers);
    if stack_top < 0x4000_0000u64 {
        return Err(ENOMEM);
    }
    let (main, interp) = {
        let mut mm = mmref.lock();
        let e_type = le16(&hdr, 16);
        let bias = if no_rand { kaslr_exec_bias(e_type, 0) } else { kaslr_exec_bias(e_type, pie_ent) };
        let mmap_slide = if no_rand { 0 } else { kaslr_mmap_slide(mmap_ent) };
        mm.mmap_hint = mm.mmap_hint.saturating_sub(mmap_slide);
        mm.free_hint = mm.mmap_hint;
        let main = load(&mut mm, &o, hdr, bias, Some(head.as_slice()))?;
        mm.start_code = main.start_code;
        mm.end_code = main.end_code;
        mm.start_data = main.start_data;
        mm.end_data = main.end_data;
        mm.text.push(usermm::TextRef::new(&o.fs, o.ino));
        let interp = match &main.interp {
            Some(ip) => {
                let ns = crate::storage::ns();
                let cwd = match current_process() {
                    Some(pr) => pr.fs.lock_irqsave().cwd,
                    None => ns.root(),
                };
                let (il, irp) = ns.resolve_with_path(cwd, ip, true)?;
                let ip_hint = match irp {
                    Some(s) => s,
                    None => ip.clone(),
                };
                let io = open_exec_loc(il, Some(ip_hint.as_str()))?;
                let ihead = read_at(&io, 0, 1024)?;
                if ihead.len() < EHDR64_SIZE {
                    return Err(ENOEXEC_);
                }
                let ih = &ihead.as_slice()[..EHDR64_SIZE];
                let ieh = parse_elf64_header(ih)?;
                let iph_bytes = validate_phdr_table(ieh.e_phoff, ieh.e_phentsize, ieh.e_phnum)?;
                let iph_owned: Vec<u8>;
                let iph: &[u8] = if ieh.e_phoff <= ihead.len() as u64 && iph_bytes <= ihead.len() - (ieh.e_phoff as usize) {
                    let off = ieh.e_phoff as usize;
                    &ihead.as_slice()[off..off + iph_bytes]
                } else {
                    iph_owned = read_at(&io, ieh.e_phoff, iph_bytes)?;
                    if iph_owned.len() < iph_bytes {
                        return Err(ENOEXEC_);
                    }
                    iph_owned.as_slice()
                };
                let span = compute_interp_span(iph, ieh.e_phnum)?;
                let ibase = mm.find_free(span).ok_or(ENOMEM)?;
                Some(load(&mut mm, &io, ih, ibase, Some(ihead.as_slice()))?)
            }
            None => None,
        };
        let brk_base = page_up_sat(main.end);
        let brk_slide = if no_rand { 0u64 } else { (brk_ent & 0x1fffu64) << 12u64 };
        let brk_cand = brk_base.saturating_add(brk_slide);
        let interp_ok = match &interp {
            Some(iv) => brk_cand.saturating_add(4096) <= iv.base || brk_cand >= iv.end,
            None => true,
        };
        mm.brk_start = if brk_cand < mm.mmap_hint
            && brk_cand.saturating_add(4096) <= stack_top - 128 * 1024
            && interp_ok
            && mm.find(brk_cand).is_none()
        {
            brk_cand
        } else {
            brk_base
        };
        mm.brk = mm.brk_start;
        let _stack_size = if raw_rlim < usermm::STACK_MAX { raw_rlim } else { usermm::STACK_MAX };
        mm.insert(Vma {
            start: stack_top - 128 * 1024, end: stack_top, prot: PROT_READ | PROT_WRITE, shared: false,
            file: None, grows_down: true, is_brk: false, file_end: 0, sysv: None, special: None, locked: false,
            may_write: true, wipe_on_fork: false, dontdump: false, sealed: false, hugetlb: false, anon_name: None, wr_guard: None,
        });
        (main, interp)
    };

    let me_has_ovr = match current_thread() {
        Some(t) => t.has_files_override.load_relaxed(),
        None => false,
    };
    let files_shared = p.files.lock_irqsave().is_shared();
    if !me_has_ovr && files_shared {
        process::unshare_files(&p)?;
    }
    let secure_exec = if let Some(me) = current_thread() {
        match p.exec_tid.compare_exchange(0, me.tid) {
            Ok(_) => {
                loop {
                    if p.exiting.load()
                        || (me.pending.load() & (1u64 << 8u64)) != 0
                        || (p.pending.load() & (1u64 << 8u64)) != 0
                    {
                        p.exec_tid.store(0);
                        return Err(EINTR);
                    }
                    let ths = p.threads.lock_irqsave().clone();
                    let mut has_sib = false;
                    let mut ti: usize = 0;
                    while ti < ths.len() {
                        let t = &ths[ti];
                        if t.tid != me.tid {
                            has_sib = true;
                            if (t.pending.load() & (1u64 << 8u64)) == 0 {
                                crate::signal::send_thread(t, crate::signal::SIGKILL);
                            }
                            if let Some(tk) = t.task_get() {
                                let tcpu = tk.cpu.load();
                                if tcpu < crate::percpu::MAX_CPUS {
                                    crate::sched::resched_cpu(tcpu);
                                }
                            }
                        }
                        ti += 1;
                    }
                    if !has_sib && p.mm_exiting.load() == 0 {
                        break;
                    }
                    crate::sched::yield_current();
                }
                let _ = process::promote_to_leader(&p, &me);
                if let Some(leader) = current_thread() {
                    if leader.has_files_override.swap(false) {
                        if let Some(ovr) = vfs::vops::mem_replace(&mut *leader.files_override.lock_irqsave(), None) {
                            let final_ft = if ovr.is_shared() {
                                let next = ovr.clone_table();
                                let (d_ovr, _) = ovr.release_owner_and_clear();
                                vfs::vops::drop_val(d_ovr);
                                next
                            } else {
                                ovr
                            };
                            p.files_unshared.store(true);
                            let old_pf = vfs::vops::mem_replace(&mut *p.files.lock_irqsave(), final_ft);
                            let (d_pf, _) = old_pf.release_owner_and_clear();
                            vfs::vops::drop_val(d_pf);
                        }
                    }
                }
                // All sibling threads have exited; apply elevated credentials and clear exec_tid atomically.
                let sec = match crate::perm::apply_filecaps_on_exec(Some((&o.fs, o.ino)), &o.attr, o.nosuid) {
                    Ok(b) => b,
                    Err(_) => false,
                };
                p.exec_tid.store(0);
                sec
            }
            Err(_) => {
                while p.exec_tid.load() != 0
                    && !p.exiting.load()
                    && (me.pending.load() & (1u64 << 8u64)) == 0
                    && (p.pending.load() & (1u64 << 8u64)) == 0
                {
                    crate::sched::yield_current();
                }
                return Err(EINTR);
            }
        }
    } else {
        match crate::perm::apply_filecaps_on_exec(Some((&o.fs, o.ino)), &o.attr, o.nosuid) {
            Ok(b) => b,
            Err(_) => false,
        }
    };
    let new_root = usermm::root_of(&mmref);
    crate::sched::preempt_disable();
    let old = vfs::vops::mem_replace(&mut *p.mm.lock_irqsave(), mmref.clone());
    p.mm_id.store(sync::shared::Shared::id(&mmref));
    p.mm_ttbr0.store(new_root);
    usermm::activate(Some(new_root));
    crate::sched::preempt_enable();
    vfs::vops::drop_val(old);
    p.aio.lock_irqsave().clear();
    if let Some(me) = current_thread() {
        // prepare_exec_creds: the new image keeps the session keyring but
        // starts without thread and process keyrings.
        crate::keys::drop_task_bindings(p.pid, me.tid, true, false);
        me.clear_child_tid.store(0);
        *me.altstack.lock_irqsave() = (0, 0, 2);
        me.has_altstack.store(false);
        me.fp_restore(&[0u128; 33]);
        me.tpidr.store(0);
        me.reset_pac_keys();
        crate::sched::preempt_disable();
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteTpidrEl0, 0);
        crate::sched::install_user_pac_keys(&me);
        crate::sched::preempt_enable();
    }
    let closed_fds = {
        let files = p.files.lock_irqsave().clone();
        files.close_on_exec()
    };
    let mut closed_keys = Vec::new();
    let mut ci: usize = 0;
    while ci < closed_fds.len() {
        if let Some(k) = crate::locks::inode_key(&closed_fds[ci]) {
            closed_keys.push(k);
        }
        ci += 1;
    }
    vfs::vops::drop_val(closed_fds);
    let mut ki: usize = 0;
    if p.posix_lock_bloom.load_relaxed() != 0 && crate::locks::has_any_locks() {
        while ki < closed_keys.len() {
            crate::locks::release_posix_locks_for_proc(&p, closed_keys[ki]);
            ki += 1;
        }
    }
    {
        let sh = p.sighand.lock_irqsave().clone();
        let mut acts = *sh.lock_irqsave();
        let def_act = process::empty_sighand()[0];
        let mut si: usize = 0;
        while si < acts.len() {
            if acts[si].sa_handler != 1 {
                acts[si] = def_act;
            }
            si += 1;
        }
        *p.sighand.lock_irqsave() = Shared::new(SpinLock::new(&SH_CLASS, acts));
        p.sighand_unshared.store(true);
        p.sig_caught_mask.store(0);
    }
    // begin_new_exec(): comm is the base name of bprm->filename, or for
    // AT_EMPTY_PATH the name of the file run (a script's interpreter).
    let name = if comm_from_dentry { path_basename_15(o.path.as_str()) } else { path_basename_15(filename) };
    *p.comm.lock_irqsave() = name.clone();
    if let Some(me) = current_thread() {
        *me.comm.lock_irqsave() = name;
    }
    const CMDLINE_MAX: usize = 64 * 1024;
    let mut cmd = Vec::new();
    let mut effective_argv: Vec<String> = Vec::new();
    let argv_slice: &[String] = if argv.is_empty() {
        effective_argv.push(String::new());
        effective_argv.as_slice()
    } else {
        argv
    };
    let mut ai: usize = 0;
    while ai < argv_slice.len() {
        if cmd.len() >= CMDLINE_MAX {
            break;
        }
        let rem = CMDLINE_MAX - cmd.len();
        let ab = argv_slice[ai].as_str().as_bytes();
        let take_cap = rem.saturating_sub(1);
        let take = if ab.len() < take_cap { ab.len() } else { take_cap };
        vfs::vops::vec_extend_from_slice(&mut cmd, &ab[..take]);
        if cmd.len() < CMDLINE_MAX {
            cmd.push(0);
        }
        ai += 1;
    }
    *p.cmdline.lock_irqsave() = cmd;
    *p.exe.lock_irqsave() = o.path.clone();
    *p.exe_loc.lock_irqsave() = Some(vfs::Loc { mnt: o.mnt, ino: o.ino });
    p.did_exec.store(true);
    {
        let mut se = p.selinux.lock_irqsave();
        if !se.exec.is_empty() {
            se.prev = se.current.clone();
            se.current = se.exec.clone();
        }
        se.exec.clear();
        se.fscreate.clear();
        se.sockcreate.clear();
        se.keycreate.clear();
    }

    let mut str_total: usize = 8usize;
    str_total = str_total.checked_add(filename.len().saturating_add(1)).ok_or(E2BIG)?;
    let mut asi: usize = 0;
    while asi < argv_slice.len()
        invariant 0 <= asi <= argv_slice@.len(),
        decreases argv_slice@.len() - asi,
    {
        str_total = str_total.checked_add(argv_slice[asi].as_str().len().saturating_add(1)).ok_or(E2BIG)?;
        asi += 1;
    }
    let mut esi: usize = 0;
    while esi < envp.len()
        invariant 0 <= esi <= envp@.len(),
        decreases envp@.len() - esi,
    {
        str_total = str_total.checked_add(envp[esi].as_str().len().saturating_add(1)).ok_or(E2BIG)?;
        esi += 1;
    }
    let sp_sub_align = if no_rand { 0u64 } else { ((stack_ent >> 14u64) & 0xffu64) << 4u64 };
    let sp_base = stack_top.saturating_sub(sp_sub_align);
    let str_sp = sp_base.checked_sub(str_total as u64).ok_or(EFAULT)?;
    let aligned_str = str_sp & !15u64;
    proof {
        assert((str_sp & !15u64) <= str_sp && str_sp - (str_sp & !15u64) < 16u64) by (bit_vector);
    }
    let random = aligned_str.checked_sub(16).ok_or(EFAULT)?;
    let pad_bytes = (str_sp - aligned_str) as usize;
    let buf_len = (16usize + pad_bytes).checked_add(str_total).ok_or(E2BIG)?;
    let mut rnd = [0u8; 16];
    crate::random::fill(&mut rnd);
    let mut sbuf = vfs::vops::vec_zeroed(buf_len);
    vfs::vops::slice_copy(&mut sbuf.as_mut_slice()[0..16], &rnd);
    let mut cursor: usize = 16usize + pad_bytes;
    let platform = random.saturating_add(cursor as u64);
    if cursor + 8 <= sbuf.len() {
        vfs::vops::slice_copy(&mut sbuf.as_mut_slice()[cursor..cursor + 7], b"aarch64");
        cursor += 8;
    }
    let arg_start = random.saturating_add(cursor as u64);
    let mut argv_ptrs = Vec::with_capacity(argv_slice.len());
    let mut ai_f: usize = 0;
    while ai_f < argv_slice.len()
        invariant 0 <= ai_f <= argv_slice@.len(),
        decreases argv_slice@.len() - ai_f,
    {
        let ab = argv_slice[ai_f].as_str().as_bytes();
        let clen = ab.len();
        argv_ptrs.push(random.saturating_add(cursor as u64));
        if clen < sbuf.len() && cursor <= sbuf.len() - clen - 1 {
            vfs::vops::slice_copy(&mut sbuf.as_mut_slice()[cursor..cursor + clen], ab);
            cursor += clen + 1;
        }
        ai_f += 1;
    }
    let arg_end = random.saturating_add(cursor as u64);
    let mut envp_ptrs = Vec::with_capacity(envp.len());
    let mut ei_f: usize = 0;
    while ei_f < envp.len()
        invariant 0 <= ei_f <= envp@.len(),
        decreases envp@.len() - ei_f,
    {
        let eb = envp[ei_f].as_str().as_bytes();
        let clen = eb.len();
        envp_ptrs.push(random.saturating_add(cursor as u64));
        if clen < sbuf.len() && cursor <= sbuf.len() - clen - 1 {
            vfs::vops::slice_copy(&mut sbuf.as_mut_slice()[cursor..cursor + clen], eb);
            cursor += clen + 1;
        }
        ei_f += 1;
    }
    let execfn = random.saturating_add(cursor as u64);
    let pb = filename.as_bytes();
    let plen = pb.len();
    if plen < sbuf.len() && cursor <= sbuf.len() - plen - 1 {
        vfs::vops::slice_copy(&mut sbuf.as_mut_slice()[cursor..cursor + plen], pb);
    }
    if uaccess::copy_to_user(random, sbuf.as_slice()).is_err() {
        return Err(EFAULT);
    }
    p.arg_start.store(arg_start);
    p.arg_end.store(arg_end);
    p.env_start.store(arg_end);
    p.env_end.store(execfn);
    let mut sp = random;
    let vdso = match crate::process::current_mm() {
        Some(m) => match m.lock().map_vdso() {
            Some(v) => v,
            None => 0,
        },
        None => 0,
    };
    p.vdso_base.store_relaxed(vdso);
    let (hwcap, hwcap2) = crate::exceptions::compute_arm64_hwcaps(&crate::exceptions::arm64_id_regs());
    let cred_after = p.cred();
    let mut auxv = build_auxv(
        vdso,
        main.phdr,
        main.phnum,
        match &interp { Some(i) => i.base, None => 0 },
        main.entry,
        platform,
        random,
        execfn,
    );
    let mut axi: usize = 0;
    while axi < auxv.len() {
        let k = auxv[axi].0;
        let val = match k {
            11 => cred_after.uid as u64,
            12 => cred_after.euid as u64,
            13 => cred_after.gid as u64,
            14 => cred_after.egid as u64,
            16 => hwcap,
            23 => if secure_exec { 1 } else { 0 },
            26 => hwcap2,
            _ => auxv[axi].1,
        };
        auxv[axi] = (k, val);
        axi += 1;
    }
    let words = elf_stack_table_words(argv_ptrs.len(), envp_ptrs.len(), auxv.len()).ok_or(E2BIG)?;
    sp = elf_stack_table_sp(sp, words).ok_or(E2BIG)?;
    let table = encode_elf_stack_table(argv_slice.len() as u64, &argv_ptrs, &envp_ptrs, &auxv).ok_or(E2BIG)?;
    let mut bytes = Vec::with_capacity(table.len() * 8);
    let mut ti2: usize = 0;
    while ti2 < table.len() {
        let le = vfs::vops::u64_to_le(table[ti2]);
        vfs::vops::vec_extend_from_slice(&mut bytes, &le);
        ti2 += 1;
    }
    if uaccess::copy_to_user(sp, bytes.as_slice()).is_err() {
        return Err(EFAULT);
    }

    let mut saved_auxv: Vec<u64> = Vec::with_capacity(auxv.len() * 2);
    let mut sai: usize = 0;
    while sai < auxv.len()
        decreases auxv@.len() - sai,
    {
        saved_auxv.push(auxv[sai].0);
        saved_auxv.push(auxv[sai].1);
        sai += 1;
    }
    *regs = PtRegs::default();
    regs.user_regs.sp = sp;
    {
        let mut mg = mmref.lock();
        mg.start_stack = sp;
        mg.saved_auxv = saved_auxv;
    }
    regs.user_regs.pc = match &interp { Some(i) => i.entry, None => main.entry };
    // Match Linux arm64 start_thread_common(): set PSR_SSBS_BIT (bit 12) unconditionally.
    // RES0 on CPUs without FEAT_SSBS; activates hardware PSTATE.SSBS=1 on CPUs (including
    // Apple Silicon under HVF where ID_AA64PFR1_EL1 is masked to 0) that implement SSBS.
    regs.user_regs.pstate = 1u64 << 12u64;
    process::vfork_release(&p);
    Ok(())
}

fn core_write_all(fs: &vfs::FsHandle, ino: vfs::Ino, off: u64, data: &[u8]) -> bool {
    let mut done: usize = 0;
    while done < data.len()
        invariant
            done <= data@.len(),
        decreases data@.len() - done,
    {
        match fs.write(ino, off.saturating_add(done as u64), &data[done..]) {
            Ok(0) | Err(_) => return false,
            Ok(n) => {
                if n > data.len() - done {
                    return true;
                }
                done += n;
            }
        }
    }
    true
}

/// Write an ELF64 `ET_CORE` (`EM_AARCH64`) core dump incrementally so large
/// user VMAs never allocate multi-megabyte contiguous kernel buffers.
pub fn write_core_dump(
    p: &Arc<process::Process>,
    sig: u32,
    regs: Option<&PtRegs>,
    max_bytes: u64,
    fs: &vfs::FsHandle,
    ino: vfs::Ino,
) -> bool {
    if max_bytes < 64 {
        return false;
    }
    let cred = p.cred();
    let ppid = match p.parent_proc() {
        Some(pp) => pp.pid,
        None => 0,
    };
    let pgrp = p.pgid.load();
    let sid = p.sid.load();
    let comm = p.comm.lock_irqsave().clone();
    let cmdline = p.cmdline.lock_irqsave().clone();

    let mut gp_words = [0u64; 34];
    let mut fp_bytes = [0u8; 528];
    let mut fp_valid = false;
    if let Some(r) = regs {
        let mut ri: usize = 0;
        while ri < 31
            invariant 0 <= ri <= 31,
            decreases 31usize - ri,
        {
            gp_words[ri] = r.user_regs.regs[ri];
            ri += 1;
        }
        gp_words[31] = r.user_regs.sp;
        gp_words[32] = r.user_regs.pc;
        gp_words[33] = r.user_regs.pstate;
    }
    let first_th = {
        let ths_g = p.threads.lock_irqsave();
        let ths = ths_g.borrow();
        if ths.len() == 0 { None } else { Some(ths[0].clone()) }
    };
    if let Some(th) = first_th {
        if let Some(task) = th.task_get() {
            let frame = task.user_frame();
            let mut full_regs = PtRegs::default();
            let _ = crate::sched::arch_sched_op(crate::sched::ArchSchedOp::ReadPtRegs { frame, out: &mut full_regs });
            let fp_raw = th.fp_snapshot();
            if regs.is_none() {
                let mut ri: usize = 0;
                while ri < 31
                    invariant 0 <= ri <= 31,
                    decreases 31usize - ri,
                {
                    gp_words[ri] = full_regs.user_regs.regs[ri];
                    ri += 1;
                }
                gp_words[31] = full_regs.user_regs.sp;
                gp_words[32] = full_regs.user_regs.pc;
                gp_words[33] = full_regs.user_regs.pstate;
            }
            fp_bytes = crate::ptrace::encode_user_fpsimd(&fp_raw);
            fp_valid = true;
        }
    }

    let mut notes = Vec::new();
    let prstatus = encode_elf_prstatus(sig, p.pid, ppid, pgrp, sid, &gp_words, fp_valid);
    encode_elf64_note_entry(b"CORE", ELF_NOTE_PRSTATUS, &prstatus, &mut notes);
    let prpsinfo = encode_elf_prpsinfo(cred.uid, cred.gid, p.pid, ppid, pgrp, sid, comm.as_str().as_bytes(), &cmdline);
    encode_elf64_note_entry(b"CORE", ELF_NOTE_PRPSINFO, &prpsinfo, &mut notes);
    if fp_valid {
        encode_elf64_note_entry(b"CORE", ELF_NOTE_PRFPREG, &fp_bytes, &mut notes);
    }
    let (hw1, hw2) = crate::exceptions::compute_arm64_hwcaps(&crate::exceptions::arm64_id_regs());
    let auxv_pairs: [(u64, u64); 8] = [
        (AT_PAGESZ, usermm::PAGE),
        (11, cred.uid as u64),
        (12, cred.euid as u64),
        (13, cred.gid as u64),
        (14, cred.egid as u64),
        (AT_HWCAP, hw1),
        (26, hw2),
        (AT_NULL, 0),
    ];
    let mut auxv_bytes = Vec::with_capacity(auxv_pairs.len() * 16);
    let mut axi: usize = 0;
    while axi < auxv_pairs.len()
        invariant 0 <= axi <= auxv_pairs@.len(),
        decreases auxv_pairs@.len() - axi,
    {
        let (k, v) = auxv_pairs[axi];
        vfs::vops::vec_extend_from_slice(&mut auxv_bytes, &vfs::vops::u64_to_le(k));
        vfs::vops::vec_extend_from_slice(&mut auxv_bytes, &vfs::vops::u64_to_le(v));
        axi += 1;
    }
    encode_elf64_note_entry(b"CORE", ELF_NOTE_AUXV, &auxv_bytes, &mut notes);

    let mut seg_specs: Vec<(u64, u64, u32)> = Vec::new();
    let mm = p.mm.lock_irqsave().clone();
    {
        let g = mm.lock();
        let mut vmas: Vec<Vma> = Vec::new();
        {
            let vkeys = vfs::vops::btree_keys(&g.vmas);
            let mut vki: usize = 0;
            while vki < vkeys.len()
                invariant 0 <= vki <= vkeys@.len(),
                decreases vkeys@.len() - vki,
            {
                let vk = vkeys[vki];
                vki += 1;
                if let Some(v) = g.vmas.get(&vk) {
                    vmas.push(v.clone());
                }
            }
        }
        let mut used_bytes = 120u64.saturating_add(notes.len() as u64);
        let mut vi: usize = 0;
        while vi < vmas.len()
            invariant
                0 <= vi <= vmas@.len(),
                seg_specs@.len() <= 128,
            decreases vmas@.len() - vi,
        {
            if used_bytes >= max_bytes || seg_specs.len() >= 128 {
                break;
            }
            let v = &vmas[vi];
            vi += 1;
            if v.dontdump || v.special.is_some() || (v.prot & PROT_READ) == 0 || v.end <= v.start {
                continue;
            }
            let avail = max_bytes - used_bytes;
            let raw_span = v.end - v.start;
            let span = if raw_span < avail { raw_span } else { avail };
            if span == 0 {
                continue;
            }
            let mut pf = 4u32;
            if (v.prot & PROT_WRITE) != 0 { pf |= 2; }
            if (v.prot & usermm::PROT_EXEC) != 0 { pf |= 1; }
            used_bytes = used_bytes.saturating_add(56u64.saturating_add(span));
            seg_specs.push((v.start, span, pf));
        }
    }

    let ph_cnt = 1usize + seg_specs.len();
    let note_off = 64u64 + (ph_cnt as u64) * 56;
    let mut data_off = page_up_sat(note_off.saturating_add(notes.len() as u64));
    let mut ph_segs: Vec<(u64, u64, u64, u32)> = Vec::with_capacity(seg_specs.len());
    let mut si: usize = 0;
    while si < seg_specs.len()
        invariant
            si <= seg_specs@.len(),
            ph_segs@.len() <= si,
        decreases seg_specs@.len() - si,
    {
        if data_off >= max_bytes {
            break;
        }
        let (vaddr, raw_len, pf) = seg_specs[si];
        let rem = max_bytes - data_off;
        let len = if raw_len < rem { raw_len } else { rem };
        if len == 0 {
            break;
        }
        ph_segs.push((vaddr, data_off, len, pf));
        data_off = page_up_sat(data_off.saturating_add(len));
        si += 1;
    }

    let hdr = encode_elf64_core_header_and_phdrs(note_off, notes.len() as u64, &ph_segs);
    if !core_write_all(fs, ino, 0, hdr.as_slice()) {
        return false;
    }
    if !core_write_all(fs, ino, note_off, notes.as_slice()) {
        return false;
    }

    let mut chunk_buf = vfs::vops::vec_zeroed(65536);
    let mut pi: usize = 0;
    while pi < ph_segs.len()
        invariant
            pi <= ph_segs@.len(),
            chunk_buf@.len() == 65536,
        decreases ph_segs@.len() - pi,
    {
        let (vaddr, file_off, seg_len, _) = ph_segs[pi];
        let mut done: u64 = 0;
        while done < seg_len
            invariant
                done <= seg_len,
                chunk_buf@.len() == 65536,
            decreases seg_len - done,
        {
            let left = seg_len - done;
            let want: usize = if left > 65536u64 { 65536usize } else { left as usize };
            let read_res = {
                let mut g = mm.lock();
                g.read_bytes_user(vaddr.saturating_add(done), &mut chunk_buf.as_mut_slice()[..want])
            };
            match read_res {
                Ok(got) if got > 0 => {
                    let take = if got <= want { got } else { want };
                    if !core_write_all(fs, ino, file_off.saturating_add(done), &chunk_buf.as_slice()[..take]) {
                        return false;
                    }
                    done = done.saturating_add(take as u64);
                }
                _ => break,
            }
        }
        pi += 1;
    }
    true
}

exec static SH_CLASS: LockClass ensures true {
    LockClass::new("sighand")
}

} // verus!
