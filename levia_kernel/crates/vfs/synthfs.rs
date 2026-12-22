// SPDX-License-Identifier: Apache-2.0
//! Filesystems whose files are computed when read: the skeletons of /proc
//! and /sys (fs/proc/generic.c, fs/kernfs). A tree of directories built at
//! registration, each file a generator called on every read -- the C's
//! seq_file show() with the whole output materialised, which for files of a
//! few kilobytes is the same thing.
use crate::*;
use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use sync::lockdep::LockClass;
use sync::mutex::Mutex;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const SYNTH_ROOT_INO: Ino = 1;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SynthNodeType {
    Dir,
    File,
    Link,
}

pub open spec fn spec_synth_mode_ok(kind: SynthNodeType, mode: u32) -> bool {
    match kind {
        SynthNodeType::Dir => spec_file_type(mode) == S_IFDIR,
        SynthNodeType::File => spec_file_type(mode) == S_IFREG,
        SynthNodeType::Link => spec_file_type(mode) == S_IFLNK,
    }
}

/// Construct a synthetic inode `mode` preserving permission bits and enforcing file type.
pub fn make_synth_mode(kind: SynthNodeType, perm_bits: u32) -> (mode: u32)
    ensures
        spec_synth_mode_ok(kind, mode),
        spec_mode_perms(mode) == spec_mode_perms(perm_bits),
{
    let base = match kind {
        SynthNodeType::Dir => S_IFDIR,
        SynthNodeType::File => S_IFREG,
        SynthNodeType::Link => S_IFLNK,
    };
    proof {
        assert((S_IFDIR & S_IFMT) == S_IFDIR
            && (S_IFREG & S_IFMT) == S_IFREG
            && (S_IFLNK & S_IFMT) == S_IFLNK) by (bit_vector);
    }
    merge_mode_perms(base, perm_bits)
}

/// Normalize & split a synthetic filesystem path byte slice into non-empty `(start, end)` segments.
pub fn split_synth_segments(path: &[u8]) -> (segs: Vec<(usize, usize)>)
    ensures
        forall|i: int| 0 <= i < segs@.len() ==> (
            (#[trigger] segs@[i]).0 < segs@[i].1 && segs@[i].1 <= path@.len()
        ),
        forall|i: int| 0 <= i < segs@.len() ==> (
            forall|k: int| (#[trigger] segs@[i]).0 <= k < segs@[i].1 ==> path@[k] != b'/'
        ),
        forall|i: int| 0 <= i && i + 1 < segs@.len() ==> (#[trigger] segs@[i]).1 < segs@[i + 1].0,
{
    let mut segs: Vec<(usize, usize)> = Vec::new();
    let mut cur_start: Option<usize> = None;
    let mut i: usize = 0;
    while i < path.len()
        invariant
            0 <= i <= path@.len(),
            cur_start.is_some() ==> (
                cur_start.unwrap() < i
                && (forall|k: int| cur_start.unwrap() <= k < i ==> path@[k] != b'/')
            ),
            (cur_start.is_some() && segs@.len() > 0) ==> segs@[segs@.len() - 1].1 < cur_start.unwrap(),
            (cur_start.is_none() && segs@.len() > 0) ==> segs@[segs@.len() - 1].1 < i,
            forall|j: int| 0 <= j < segs@.len() ==> (
                (#[trigger] segs@[j]).0 < segs@[j].1 && segs@[j].1 <= i
            ),
            forall|j: int| 0 <= j < segs@.len() ==> (
                forall|k: int| (#[trigger] segs@[j]).0 <= k < segs@[j].1 ==> path@[k] != b'/'
            ),
            forall|j: int| 0 <= j && j + 1 < segs@.len() ==> (#[trigger] segs@[j]).1 < segs@[j + 1].0,
        decreases path@.len() - i,
    {
        if path[i] == b'/' {
            if let Some(s) = cur_start {
                segs.push((s, i));
                cur_start = None;
            }
        } else if cur_start.is_none() {
            cur_start = Some(i);
        }
        i += 1;
    }
    if let Some(s) = cur_start {
        segs.push((s, path.len()));
    }
    segs
}

/// Allocate the next synthetic inode ID strictly greater than `last_ino` (`>= 2`).
pub fn alloc_synth_ino(last_ino: Ino) -> (next: Option<Ino>)
    requires
        last_ino >= SYNTH_ROOT_INO,
    ensures
        last_ino < u64::MAX ==> (
            next.is_some()
            && next.unwrap() == (last_ino + 1) as Ino
            && next.unwrap() > last_ino
            && next.unwrap() >= 2u64
        ),
        last_ino == u64::MAX ==> next.is_none(),
{
    last_ino.checked_add(1)
}

/// Whether an existing node can be reused as an intermediate or leaf directory.
pub fn synth_can_reuse_dir(existing_is_dir: bool, creating_is_dir: bool) -> (reuse: bool)
    ensures
        reuse <==> (existing_is_dir && creating_is_dir),
{
    existing_is_dir && creating_is_dir
}

pub fn synth_nlink(is_dir_node: bool, child_count: usize) -> (nlink: u32)
    ensures
        !is_dir_node ==> nlink == 1u32,
        is_dir_node ==> nlink >= 2u32,
        (is_dir_node && child_count <= (u32::MAX - 2) as usize) ==> nlink == (2 + child_count) as u32,
{
    if is_dir_node {
        let clamped = if child_count > u32::MAX as usize { u32::MAX } else { child_count as u32 };
        2u32.saturating_add(clamped)
    } else {
        1
    }
}

pub fn synth_read_take(off: u64, data_len: usize, buf_len: usize) -> (take: usize)
    ensures
        off >= data_len as u64 ==> take == 0usize,
        off < data_len as u64 ==> (
            (off as usize) + take <= data_len
            && take <= buf_len
            && take == (if buf_len < data_len - (off as usize) { buf_len } else { (data_len - (off as usize)) as usize })
        ),
{
    if off >= data_len as u64 {
        return 0;
    }
    let avail = data_len - (off as usize);
    if buf_len < avail { buf_len } else { avail }
}

pub fn synth_setattr_check(
    is_writable_file: bool,
    has_mode: bool,
    has_uid: bool,
    has_gid: bool,
) -> (res: Result<()>)
    ensures
        res.is_ok() <==> (is_writable_file && !has_mode && !has_uid && !has_gid),
        res.is_err() ==> res.unwrap_err() == EACCES,
{
    if !has_mode && !has_uid && !has_gid && is_writable_file {
        Ok(())
    } else {
        Err(EACCES)
    }
}

pub fn synth_statfs(magic: u64) -> (sf: StatFs)
    ensures
        sf.fs_type == magic,
        sf.bsize == 4096u64,
        sf.namelen == 255u64,
{
    StatFs {
        fs_type: magic,
        bsize: 4096,
        blocks: 0,
        bfree: 0,
        files: 0,
        ffree: 0,
        namelen: 255,
    }
}

pub trait ByteGen: Send + Sync {
    fn generate(&self) -> Vec<u8>;
}

pub trait LinkGen: Send + Sync {
    fn generate(&self) -> String;
}

pub trait StoreFn: Send + Sync {
    fn store(&self, data: &[u8]) -> Result<usize>;
}

struct FnByteGen<F: Fn() -> Vec<u8> + Send + Sync> {
    f: F,
}

impl<F: Fn() -> Vec<u8> + Send + Sync> FnByteGen<F> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        self.f.requires(())
    }

    fn new(f: F) -> Self
        requires f.requires(()),
    {
        FnByteGen { f }
    }
}

impl<F: Fn() -> Vec<u8> + Send + Sync> ByteGen for FnByteGen<F> {
    fn generate(&self) -> Vec<u8> {
        proof { use_type_invariant(self); }
        (self.f)()
    }
}

struct FnLinkGen<F: Fn() -> String + Send + Sync> {
    f: F,
}

impl<F: Fn() -> String + Send + Sync> FnLinkGen<F> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        self.f.requires(())
    }

    fn new(f: F) -> Self
        requires f.requires(()),
    {
        FnLinkGen { f }
    }
}

impl<F: Fn() -> String + Send + Sync> LinkGen for FnLinkGen<F> {
    fn generate(&self) -> String {
        proof { use_type_invariant(self); }
        (self.f)()
    }
}

struct FnStoreFn<F: Fn(&[u8]) -> Result<usize> + Send + Sync> {
    f: F,
}

impl<F: Fn(&[u8]) -> Result<usize> + Send + Sync> FnStoreFn<F> {
    #[verifier::type_invariant]
    spec fn wf(self) -> bool {
        forall|b: &[u8]| self.f.requires((b,))
    }

    fn new(f: F) -> Self
        requires forall|b: &[u8]| f.requires((b,)),
    {
        FnStoreFn { f }
    }
}

impl<F: Fn(&[u8]) -> Result<usize> + Send + Sync> StoreFn for FnStoreFn<F> {
    fn store(&self, data: &[u8]) -> Result<usize> {
        proof { use_type_invariant(self); }
        (self.f)(data)
    }
}

pub type Gen = Arc<dyn ByteGen>;
pub type LinkGenRef = Arc<dyn LinkGen>;
/// A sysctl's store: the whole buffer written, as `proc_dointvec()` takes it.
pub type Store = Arc<dyn StoreFn>;

enum Kind {
    Dir(BTreeMap<String, Ino>),
    File(Gen, Option<Store>, Option<u64>),
    Link(LinkGenRef),
}

struct Node {
    parent: Ino,
    mode: u32,
    kind: Kind,
}

pub struct SynthFs {
    sb_id: usize,
    name: &'static str,
    magic: u64,
    nodes: Mutex<BTreeMap<Ino, Node>>,
}

pub exec static SYNTH_CLASS: LockClass = LockClass::new("synthfs");

impl SynthFs {
    pub fn new(name: &'static str, magic: u64) -> SynthFs {
        let mut m = BTreeMap::new();
        m.insert(SYNTH_ROOT_INO, Node {
            parent: SYNTH_ROOT_INO,
            mode: make_synth_mode(SynthNodeType::Dir, 0o555),
            kind: Kind::Dir(BTreeMap::new()),
        });
        SynthFs { sb_id: alloc_sb_id(), name, magic, nodes: Mutex::new(&SYNTH_CLASS, m) }
    }

    fn add(&self, path: &str, mode: u32, kind: Kind) -> Ino {
        let mut kind = Some(kind);
        let mut m = self.nodes.lock();
        let mut dir: Ino = SYNTH_ROOT_INO;
        let pb = path.as_bytes();
        let segs = split_synth_segments(pb);
        let mut i: usize = 0;
        while i < segs.len()
            invariant
                0 <= i <= segs@.len(),
                forall|j: int| 0 <= j < segs@.len() ==> (
                    (#[trigger] segs@[j]).0 < segs@[j].1 && segs@[j].1 <= pb@.len()
                ),
            decreases segs@.len() - i,
        {
            let (s, e) = segs[i];
            let p = match vops::bytes_slice_to_utf8_string(&pb[s..e]) {
                Ok(v) => v,
                Err(_) => return dir,
            };
            let last = i + 1 == segs.len();
            let existing = match m.get(&dir) {
                Some(dn) => match &dn.kind {
                    Kind::Dir(c) => c.get(&p).copied(),
                    _ => None,
                },
                None => return dir,
            };
            let ino = match existing {
                Some(x) if !last => x,
                Some(x) => {
                    let exist_dir = match m.get(&x) {
                        Some(n) => match &n.kind { Kind::Dir(_) => true, _ => false },
                        None => false,
                    };
                    let want_dir = match &kind {
                        Some(Kind::Dir(_)) => true,
                        _ => false,
                    };
                    if synth_can_reuse_dir(exist_dir, want_dir) {
                        return x;
                    }
                    let last_ino = {
                        let mut k = m.keys();
                        match k.next_back() { Some(&v) => v, None => SYNTH_ROOT_INO }
                    };
                    let ino = match alloc_synth_ino(if last_ino >= SYNTH_ROOT_INO { last_ino } else { SYNTH_ROOT_INO }) {
                        Some(v) => v,
                        None => return dir,
                    };
                    let node = if last {
                        match kind.take() {
                            Some(k) => Node { parent: dir, mode, kind: k },
                            None => return dir,
                        }
                    } else {
                        Node { parent: dir, mode: make_synth_mode(SynthNodeType::Dir, 0o555), kind: Kind::Dir(BTreeMap::new()) }
                    };
                    if let Some(dn) = m.get_mut(&dir) {
                        if let Kind::Dir(c) = &mut dn.kind {
                            c.insert(p, ino);
                        }
                    }
                    m.insert(ino, node);
                    if last { return ino; }
                    ino
                }
                None => {
                    let last_ino = {
                        let mut k = m.keys();
                        match k.next_back() { Some(&v) => v, None => SYNTH_ROOT_INO }
                    };
                    let ino = match alloc_synth_ino(if last_ino >= SYNTH_ROOT_INO { last_ino } else { SYNTH_ROOT_INO }) {
                        Some(v) => v,
                        None => return dir,
                    };
                    let node = if last {
                        match kind.take() {
                            Some(k) => Node { parent: dir, mode, kind: k },
                            None => return dir,
                        }
                    } else {
                        Node { parent: dir, mode: make_synth_mode(SynthNodeType::Dir, 0o555), kind: Kind::Dir(BTreeMap::new()) }
                    };
                    if let Some(dn) = m.get_mut(&dir) {
                        if let Kind::Dir(c) = &mut dn.kind {
                            c.insert(p, ino);
                        }
                    }
                    m.insert(ino, node);
                    if last { return ino; }
                    ino
                }
            };
            dir = ino;
            i += 1;
        }
        dir
    }

    pub fn file(&self, path: &str, mode: u32, g: impl Fn() -> Vec<u8> + Send + Sync + 'static) -> Ino
        requires g.requires(()),
    {
        self.add(path, make_synth_mode(SynthNodeType::File, mode), Kind::File(Arc::new(FnByteGen::new(g)), None, None))
    }
    /// Fixed-size file (e.g., PCI `config` or devicetree properties) so `stat` reports `size`.
    pub fn sized_file(&self, path: &str, mode: u32, size: u64, g: impl Fn() -> Vec<u8> + Send + Sync + 'static)
        requires g.requires(()),
    {
        self.add(path, make_synth_mode(SynthNodeType::File, mode), Kind::File(Arc::new(FnByteGen::new(g)), None, Some(size)));
    }
    /// Static byte file (devicetree property, binary attribute).
    pub fn bytes(&self, path: &str, mode: u32, data: Vec<u8>) {
        let len = data.len() as u64;
        self.add(path, make_synth_mode(SynthNodeType::File, mode), Kind::File(Arc::new(FnByteGen::new(move || data.clone())), None, Some(len)));
    }
    /// A file that takes writes too (a sysctl, mode 0644).
    pub fn rw(&self, path: &str, g: impl Fn() -> String + Send + Sync + 'static, w: impl Fn(&[u8]) -> Result<usize> + Send + Sync + 'static)
        requires
            g.requires(()),
            forall|b: &[u8]| w.requires((b,)),
    {
        self.add(
            path,
            make_synth_mode(SynthNodeType::File, 0o644),
            Kind::File(Arc::new(FnByteGen::new(move || vops::string_into_bytes(g()))), Some(Arc::new(FnStoreFn::new(w))), None),
        );
    }
    /// A file with mode `mode` that takes writes (e.g., sysfs `uevent` 0o644).
    pub fn rw_mode(&self, path: &str, mode: u32, g: impl Fn() -> String + Send + Sync + 'static, w: impl Fn(&[u8]) -> Result<usize> + Send + Sync + 'static)
        requires
            g.requires(()),
            forall|b: &[u8]| w.requires((b,)),
    {
        self.add(
            path,
            make_synth_mode(SynthNodeType::File, mode),
            Kind::File(Arc::new(FnByteGen::new(move || vops::string_into_bytes(g()))), Some(Arc::new(FnStoreFn::new(w))), None),
        );
    }
    pub fn text(&self, path: &str, g: impl Fn() -> String + Send + Sync + 'static) -> Ino
        requires g.requires(()),
    {
        self.file(path, 0o444, move || vops::string_into_bytes(g()))
    }
    pub fn dir(&self, path: &str) {
        self.add(path, make_synth_mode(SynthNodeType::Dir, 0o555), Kind::Dir(BTreeMap::new()));
    }
    pub fn link(&self, path: &str, g: impl Fn() -> String + Send + Sync + 'static)
        requires g.requires(()),
    {
        self.add(path, make_synth_mode(SynthNodeType::Link, 0o777), Kind::Link(Arc::new(FnLinkGen::new(g))));
    }
    pub fn symlink(&self, path: &str, target: &str) {
        let t = String::from(target);
        self.link(path, move || t.clone());
    }
}

impl FileSystem for SynthFs {
    fn name(&self) -> &'static str { self.name }
    fn root(&self) -> Ino { SYNTH_ROOT_INO }
    fn sb_id(&self) -> usize { self.sb_id }
    fn has_atime(&self) -> bool { false }
    fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
        let m = self.nodes.lock();
        let n = match m.get(&dir) { Some(v) => v, None => return Err(ENOENT) };
        match &n.kind {
            Kind::Dir(c) => {
                if name == "." {
                    Ok(dir)
                } else if name == ".." {
                    Ok(n.parent)
                } else {
                    match vops::btree_str_get(c, name) { Some(&v) => Ok(v), None => Err(ENOENT) }
                }
            }
            _ => Err(ENOTDIR),
        }
    }
    fn getattr(&self, ino: Ino) -> Result<Attr> {
        let m = self.nodes.lock();
        let n = match m.get(&ino) { Some(v) => v, None => return Err(ENOENT) };
        let nlink = match &n.kind { Kind::Dir(c) => synth_nlink(true, c.len()), _ => synth_nlink(false, 0) };
        let size = match &n.kind { Kind::File(_, _, Some(sz)) => *sz, _ => 0 };
        Ok(Attr {
            ino,
            mode: n.mode,
            nlink,
            uid: 0,
            gid: 0,
            rdev: 0,
            size,
            blocks: 0,
            blksize: 1024,
            atime: 0,
            mtime: 0,
            ctime: 0,
        })
    }
    fn read_with_attr(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<(usize, Attr)> {
        let (g, attr) = {
            let m = self.nodes.lock();
            let n = match m.get(&ino) { Some(v) => v, None => return Err(ENOENT) };
            match &n.kind {
                Kind::File(g, _, sz) => {
                    let a = Attr {
                        ino,
                        mode: n.mode,
                        nlink: synth_nlink(false, 0),
                        uid: 0,
                        gid: 0,
                        rdev: 0,
                        size: match sz { Some(s) => *s, None => 0 },
                        blocks: 0,
                        blksize: 1024,
                        atime: 0,
                        mtime: 0,
                        ctime: 0,
                    };
                    (g.clone(), a)
                }
                Kind::Dir(_) => return Err(EISDIR),
                Kind::Link(_) => return Err(EINVAL),
            }
        };
        let data = g.generate();
        let k = synth_read_take(off, data.len(), buf.len());
        if k == 0 { return Ok((0, attr)); }
        let start = off as usize;
        if start + k <= data.len() && k <= buf.len() {
            vops::slice_copy_from_slice(&mut buf[..k], &data[start..start + k]);
        }
        Ok((k, attr))
    }
    fn walk_same_fs(&self, start: Ino, path: &str, submounts: &[Ino], _mount_prefix: Option<&str>, _add_open_ref: bool, _follow_final: bool) -> WalkFastRes {
        let bytes = path.as_bytes();
        let blen = bytes.len();
        if blen == 0 || bytes[blen - 1] == b'/' {
            return WalkFastRes::Fallback;
        }
        let mut si: usize = 0;
        while si < submounts.len()
            invariant 0 <= si <= submounts@.len(),
            decreases submounts@.len() - si,
        {
            if submounts[si] == start {
                return WalkFastRes::Fallback;
            }
            si += 1;
        }
        let mut pos: usize = 0;
        while pos < blen && bytes[pos] == b'/'
            invariant 0 <= pos <= blen, blen == bytes@.len(),
            decreases blen - pos,
        {
            pos += 1;
        }
        if pos >= blen {
            return WalkFastRes::Fallback;
        }
        let m = self.nodes.lock();
        let mut cur = start;
        let mut parent_ino = start;
        while pos < blen
            invariant 0 <= pos <= blen, blen == bytes@.len(),
            decreases blen - pos,
        {
            let cstart = pos;
            while pos < blen && bytes[pos] != b'/'
                invariant cstart <= pos <= blen, blen == bytes@.len(),
                decreases blen - pos,
            {
                pos += 1;
            }
            let cend = pos;
            while pos < blen && bytes[pos] == b'/'
                invariant cstart <= cend <= pos <= blen, blen == bytes@.len(),
                decreases blen - pos,
            {
                pos += 1;
            }
            let comp = match vops::str_subslice(path, cstart, cend) {
                Some(s) => s,
                None => return WalkFastRes::Fallback,
            };
            if comp == "." || comp == ".." {
                return WalkFastRes::Fallback;
            }
            let d = match m.get(&cur) {
                Some(v) => v,
                None => return WalkFastRes::Err(ENOENT),
            };
            let next_ino = match &d.kind {
                Kind::Dir(c) => {
                    if (((d.mode >> 6) & (d.mode >> 3) & d.mode) & MAY_EXEC) != MAY_EXEC {
                        return WalkFastRes::Fallback;
                    }
                    match vops::btree_str_get(c, comp) {
                        Some(&v) => v,
                        None => return WalkFastRes::Err(ENOENT),
                    }
                }
                _ => return WalkFastRes::Err(ENOTDIR),
            };
            let mut is_sub = false;
            let mut sj: usize = 0;
            while sj < submounts.len()
                invariant 0 <= sj <= submounts@.len(),
                decreases submounts@.len() - sj,
            {
                if submounts[sj] == next_ino {
                    is_sub = true;
                    break;
                }
                sj += 1;
            }
            if is_sub {
                if pos < blen {
                    return WalkFastRes::MountCross { ino: next_ino, rest_off: pos, symlinks_followed: false };
                }
                return WalkFastRes::Fallback;
            }
            let target = match m.get(&next_ino) {
                Some(v) => v,
                None => return WalkFastRes::Err(ENOENT),
            };
            if matches!(target.kind, Kind::Link(_)) {
                return WalkFastRes::Fallback;
            }
            parent_ino = cur;
            cur = next_ino;
        }
        let n = match m.get(&cur) {
            Some(v) => v,
            None => return WalkFastRes::Err(ENOENT),
        };
        let (nlink, size) = match &n.kind {
            Kind::Dir(c) => (synth_nlink(true, c.len()), 0u64),
            Kind::File(_, _, sz) => (synth_nlink(false, 0), match sz { Some(s) => *s, None => 0 }),
            Kind::Link(_) => return WalkFastRes::Fallback,
        };
        let attr = Attr {
            ino: cur,
            mode: n.mode,
            nlink,
            uid: 0,
            gid: 0,
            rdev: 0,
            size,
            blocks: 0,
            blksize: 1024,
            atime: 0,
            mtime: 0,
            ctime: 0,
        };
        WalkFastRes::Hit(WalkFastHit {
            ino: cur,
            parent_ino,
            symlinks_followed: false,
            self_pid: 0,
            attr,
            atime_ns: 0,
            mtime_ns: 0,
            ctime_ns: 0,
            iflags: 0,
            has_xattrs: false,
        })
    }
    fn read(&self, ino: Ino, off: u64, buf: &mut [u8]) -> Result<usize> {
        let g = {
            let m = self.nodes.lock();
            let n = match m.get(&ino) { Some(v) => v, None => return Err(ENOENT) };
            match &n.kind {
                Kind::File(g, _, _) => g.clone(),
                Kind::Dir(_) => return Err(EISDIR),
                Kind::Link(_) => return Err(EINVAL),
            }
        };
        let data = g.generate();
        let k = synth_read_take(off, data.len(), buf.len());
        if k == 0 { return Ok(0); }
        let start = off as usize;
        if start + k <= data.len() && k <= buf.len() {
            vops::slice_copy_from_slice(&mut buf[..k], &data[start..start + k]);
        }
        Ok(k)
    }
    fn write(&self, ino: Ino, _off: u64, b: &[u8]) -> Result<usize> {
        let w = {
            let m = self.nodes.lock();
            let n = match m.get(&ino) { Some(v) => v, None => return Err(ENOENT) };
            match &n.kind {
                Kind::File(_, Some(w), _) => w.clone(),
                Kind::Dir(_) => return Err(EISDIR),
                _ => return Err(EACCES),
            }
        };
        w.store(b)
    }
    fn readdir(&self, dir: Ino) -> Result<Vec<DirEntry>> {
        let m = self.nodes.lock();
        let n = match m.get(&dir) { Some(v) => v, None => return Err(ENOENT) };
        let c = match &n.kind { Kind::Dir(c) => c, _ => return Err(ENOTDIR) };
        let mut v: Vec<DirEntry> = Vec::new();
        v.push(DirEntry { ino: dir, name: String::from("."), dtype: 4 });
        v.push(DirEntry { ino: n.parent, name: String::from(".."), dtype: 4 });
        let ents = vops::btree_entries(c);
        let mut i: usize = 0;
        while i < ents.len()
            invariant 0 <= i <= ents@.len(),
            decreases ents@.len() - i,
        {
            let mode = match m.get(&ents[i].1) { Some(x) => x.mode, None => 0 };
            v.push(DirEntry { ino: ents[i].1, name: ents[i].0.clone(), dtype: dtype_of(mode) });
            i += 1;
        }
        Ok(v)
    }
    fn create(&self, _dir: Ino, _name: &str, _mode: u32, _rdev: u32) -> Result<Ino> { Err(EACCES) }
    fn mkdir(&self, _dir: Ino, _name: &str, _mode: u32) -> Result<Ino> { Err(EACCES) }
    fn unlink(&self, _dir: Ino, _name: &str) -> Result<()> { Err(EACCES) }
    fn rmdir(&self, _dir: Ino, _name: &str) -> Result<()> { Err(EACCES) }
    fn rename(&self, _odir: Ino, _oname: &str, _ndir: Ino, _nname: &str) -> Result<()> { Err(EACCES) }
    fn symlink(&self, _dir: Ino, _name: &str, _target: &str) -> Result<Ino> { Err(EACCES) }
    fn readlink(&self, ino: Ino) -> Result<String> {
        let g = {
            let m = self.nodes.lock();
            let n = match m.get(&ino) { Some(v) => v, None => return Err(ENOENT) };
            match &n.kind {
                Kind::Link(g) => g.clone(),
                _ => return Err(EINVAL),
            }
        };
        Ok(g.generate())
    }
    fn link(&self, _ino: Ino, _dir: Ino, _name: &str) -> Result<()> { Err(EACCES) }
    fn setattr(&self, ino: Ino, a: &SetAttr) -> Result<()> {
        let m = self.nodes.lock();
        let n = match m.get(&ino) { Some(v) => v, None => return Err(ENOENT) };
        let is_writable = match &n.kind { Kind::File(_, Some(_), _) => true, _ => false };
        synth_setattr_check(
            is_writable,
            a.mode.is_some(),
            a.uid.is_some(),
            a.gid.is_some(),
        )
    }
    fn statfs(&self) -> StatFs { synth_statfs(self.magic) }
}

} // verus!
