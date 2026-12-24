// SPDX-License-Identifier: Apache-2.0
use crate::*;
use crate::ramfs::RamFs;
use std::cell::RefCell;
use std::sync::Mutex as StdMutex;

fn ns() -> (Vfs, Loc) {
    let v = Vfs::new(FsHandle::new(Arc::new(RamFs::new("rootfs"))));
    let r = v.root();
    (v, r)
}

#[test]
fn paths_symlinks_and_dotdot() {
    let (v, r) = ns();
    v.mkdir(r, "/a", 0o755).unwrap();
    v.mkdir(r, "/a/b", 0o755).unwrap();
    v.write_file(r, "/a/b/f", b"data").unwrap();
    v.symlink(r, "b/f", "/a/rel").unwrap();
    v.symlink(r, "/a/b", "/abs").unwrap();
    v.symlink(r, "loop2", "/loop1").unwrap();
    v.symlink(r, "loop1", "/loop2").unwrap();
    assert_eq!(v.read_file(r, "/a/rel").unwrap(), b"data");
    assert_eq!(v.read_file(r, "/abs/f").unwrap(), b"data");
    assert_eq!(v.read_file(r, "/a/b/../b/./f").unwrap(), b"data");
    assert_eq!(v.read_file(r, "/../../a/b/f").unwrap(), b"data");
    assert_eq!(v.resolve(r, "/loop1", true), Err(ELOOP));
    assert_eq!(v.resolve(r, "/a/b/f/", true), Err(ENOTDIR));
    assert_eq!(v.resolve(r, "/a/missing", true), Err(ENOENT));
    let b = v.resolve(r, "/a/b", true).unwrap();
    assert_eq!(v.read_file(b, "f").unwrap(), b"data");
    assert_eq!(v.path_of(b).unwrap(), "/a/b");
    assert_eq!(v.readlink(r, "/abs").unwrap(), "/a/b");
    assert_eq!(v.rmdir(r, "/a/b"), Err(ENOTEMPTY));
    v.rename(r, "/a/b/f", "/a/g").unwrap();
    assert_eq!(v.read_file(r, "/a/g").unwrap(), b"data");
    v.unlink(r, "/a/g").unwrap();
    v.rmdir(r, "/a/b").unwrap();
    assert_eq!(v.resolve(r, "/abs", true), Err(ENOENT));
}

struct MemDisk(StdMutex<RefCell<Vec<u8>>>);
impl ::ext4::Disk for MemDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> ::ext4::Result<()> {
        let g = self.0.lock().unwrap(); let d = g.borrow();
        buf.copy_from_slice(&d[off as usize..off as usize + buf.len()]); Ok(())
    }
    fn write_at(&self, off: u64, buf: &[u8]) -> ::ext4::Result<()> {
        let g = self.0.lock().unwrap(); g.borrow_mut()[off as usize..off as usize + buf.len()].copy_from_slice(buf); Ok(())
    }
    fn flush(&self) -> ::ext4::Result<()> { Ok(()) }
}

struct VfsTestExt4Env;
impl ::ext4::Ext4Env for VfsTestExt4Env {
    fn now_ns(&self) -> (i64, u32) { (1_790_000_000, 0) }
    fn on_fs_panic(&self) { panic!("EXT4-fs error"); }
    fn decode_utf8_lossy(&self, bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).into_owned()
    }
}

fn ext4_mounted() -> (Vfs, Loc, Arc<ext4fs::Ext4Fs<MemDisk>>) {
    let (v, r) = ns();
    let img = std::fs::read("levia_kernel/crates/ext4/testdata/small.ext4").unwrap();
    let mut e = ::ext4::Ext4::mount(MemDisk(StdMutex::new(RefCell::new(img)))).unwrap();
    e.set_env(Arc::new(VfsTestExt4Env));
    let fs = Arc::new(ext4fs::Ext4Fs::new(e));
    v.mkdir(r, "/mnt", 0o755).unwrap();
    v.mkdir(r, "/mnt/disk", 0o755).unwrap();
    let mp = v.resolve(r, "/mnt/disk", true).unwrap();
    v.mount(mp, FsHandle::new(fs.clone()), "/dev/vda").unwrap();
    (v, r, fs)
}

#[test]
fn ext4_under_a_mount_point() {
    let (v, r, _) = ext4_mounted();
    assert_eq!(v.read_file(r, "/mnt/disk/HELLO").unwrap(), b"hello-from-ext4-on-virtio-blk\n");
    assert_eq!(v.read_file(r, "/mnt/disk/link").unwrap().len(), 300_000); // relative symlink inside ext4
    assert_eq!(v.read_file(r, "/mnt/disk/dir/f77").unwrap(), b"file 77\n");
    let d = v.resolve(r, "/mnt/disk/dir", true).unwrap();
    assert_eq!(v.path_of(d).unwrap(), "/mnt/disk/dir");
    // ".." from the ext4 root climbs out of the mount
    let up = v.resolve(r, "/mnt/disk/..", true).unwrap();
    assert_eq!(up, v.resolve(r, "/mnt", true).unwrap());
    v.write_file(r, "/mnt/disk/GUEST", b"written through the VFS\n").unwrap();
    v.sync_all().unwrap();
    assert_eq!(v.read_file(r, "/mnt/disk/GUEST").unwrap(), b"written through the VFS\n");
    assert_eq!(v.rename(r, "/mnt/disk/GUEST", "/elsewhere"), Err(EXDEV));
    let m = v.mounts();
    assert!(m.iter().any(|x| x.target == "/mnt/disk" && x.fstype == "ext4" && x.source == "/dev/vda"));
    let disk = v.resolve(r, "/mnt/disk", true).unwrap();
    v.umount(disk).unwrap();
    assert_eq!(v.resolve(r, "/mnt/disk/HELLO", true), Err(ENOENT));
}

#[test]
fn an_unlinked_open_file_survives_until_release() {
    let (v, r, fs) = ext4_mounted();
    v.write_file(r, "/mnt/disk/tmp", &vec![7u8; 50_000]).unwrap();
    let l = v.resolve(r, "/mnt/disk/tmp", true).unwrap();
    let before = fs.statfs().bfree;
    fs.open_ref(l.ino);
    v.unlink(r, "/mnt/disk/tmp").unwrap();
    let mut buf = vec![0u8; 50_000];
    assert_eq!(fs.read(l.ino, 0, &mut buf).unwrap(), 50_000);
    assert!(buf.iter().all(|&b| b == 7));
    assert_eq!(fs.statfs().bfree, before);
    fs.release(l.ino);
    assert!(fs.statfs().bfree > before + 40);
    // and ramfs keeps the same rule
    v.write_file(r, "/ram", b"xyz").unwrap();
    let rl = v.resolve(r, "/ram", true).unwrap();
    let rfs = v.fs(rl);
    rfs.open_ref(rl.ino);
    v.unlink(r, "/ram").unwrap();
    let mut b3 = [0u8; 3];
    assert_eq!(rfs.read(rl.ino, 0, &mut b3).unwrap(), 3);
    rfs.release(rl.ino);
    assert_eq!(rfs.read(rl.ino, 0, &mut b3), Err(ENOENT));
}

fn newc(entries: &[(&str, u32, &[u8])]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut put = |name: &str, mode: u32, data: &[u8], ino: u32| {
        let hdr = format!("070701{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}{:08x}",
            ino, mode, 0, 0, 1, 0, data.len(), 0, 0, if mode & S_IFMT == S_IFCHR { 5 } else { 0 }, 1, name.len() + 1, 0);
        out.extend_from_slice(hdr.as_bytes());
        out.extend_from_slice(name.as_bytes());
        out.push(0);
        while out.len() % 4 != 0 { out.push(0); }
        out.extend_from_slice(data);
        while out.len() % 4 != 0 { out.push(0); }
    };
    for (i, (n, m, d)) in entries.iter().enumerate() { put(n, *m, d, i as u32 + 1); }
    put("TRAILER!!!", 0, b"", 0);
    out
}

#[test]
fn unpacks_an_initramfs() {
    let (v, r) = ns();
    let a = newc(&[
        ("bin", S_IFDIR | 0o755, b""),
        ("bin/busybox", S_IFREG | 0o755, b"\x7fELF-not-really"),
        ("bin/sh", S_IFLNK | 0o777, b"busybox"),
        // the size counts the NUL, as in the boot suite's initramfs
        ("bin/ash", S_IFLNK | 0o777, b"/bin/busybox\0"),
        ("dev", S_IFDIR | 0o755, b""),
        ("dev/console", S_IFCHR | 0o600, b""),
        ("init", S_IFREG | 0o755, b"#!/bin/sh\necho hi\n"),
    ]);
    let u = cpio::unpack(&v, r, &a).unwrap();
    assert_eq!((u.files, u.dirs, u.links, u.nodes), (2, 2, 2, 1));
    assert_eq!(v.read_file(r, "/bin/sh").unwrap(), b"\x7fELF-not-really");
    assert_eq!(v.readlink(r, "/bin/ash").unwrap(), "/bin/busybox");
    assert_eq!(v.read_file(r, "/bin/ash").unwrap(), b"\x7fELF-not-really");
    assert_eq!(v.read_file(r, "/init").unwrap(), b"#!/bin/sh\necho hi\n");
    let c = v.stat(v.resolve(r, "/dev/console", true).unwrap()).unwrap();
    assert_eq!(c.mode & S_IFMT, S_IFCHR);
    assert_eq!((dev_major(c.rdev), dev_minor(c.rdev)), (5, 1));
    assert_eq!(v.stat(v.resolve(r, "/init", true).unwrap()).unwrap().mode & 0o777, 0o755);
}

#[test]
fn synthetic_files_compute_on_read() {
    let (v, r) = ns();
    let p = Arc::new(synthfs::SynthFs::new("proc", 0x9fa0));
    let n = Arc::new(std::sync::atomic::AtomicU32::new(0));
    let n2 = n.clone();
    p.text("uptime", move || format!("{}.00 0.00\n", n2.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    p.text("sys/kernel/ostype", || "Linux\n".into());
    p.link("self", || "1".into());
    v.mkdir(r, "/proc", 0o555).unwrap();
    let at = v.resolve(r, "/proc", true).unwrap();
    v.mount(at, FsHandle::new(p), "proc").unwrap();
    // computed on every read, not stored
    let a = v.read_file(r, "/proc/uptime").unwrap();
    let b = v.read_file(r, "/proc/uptime").unwrap();
    assert!(a.ends_with(b".00 0.00\n") && a != b, "{a:?} {b:?}");
    assert_eq!(v.read_file(r, "/proc/sys/kernel/ostype").unwrap(), b"Linux\n");
    assert_eq!(v.readlink(r, "/proc/self").unwrap(), "1");
    assert_eq!(v.write_file(r, "/proc/uptime", b"x"), Err(EACCES));
}

fn unhex(s: &str) -> Vec<u8> {
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

#[test]
fn gzip_decompresses_dynamic_fixed_stored_and_concat() {
    // 1. Dynamic Huffman stream (level 9)
    let gz1 = unhex(
        "1f8b08000000000002ffcb48cdc9c95728cf2fca495154c818e58c72068ac3c0c8c4ccc2cac6cec1c9c5cdc3cbc72f2028242c222a262e2129252d232b27afa0a8a4aca2aaa6aea1a9a5ada3aba76f6068646c626a666e6169656d636b67efe0e8e4ece2eae6eee1e9e5ede3ebe71f1018141c121a161e1119151d131b179f9098949c929a969e9199959d939b975f5058545c525a565e5159555d535b57dfd0d8d4dcd2dad6ded1d9d5ddd3dbd73f61e2a4c953a64e9b3e63e6acd973e6ce9bbf60e1a2c54b962e5bbe62e5aad56bd6ae5bbf61e3a6cd5bb66edbbe63e7aedd7bf6eedb7fe0e0a1c3478e1e3b7ee2e4a9d367ce9e3b7fe1e2a5cb57ae5ebb7ee3e6addb77eedebbffe0e1a3c74f9e3e7bfee2e5abd76fdebe7bffe1e3a7cf5fbe7efbfee3e7afdf7ffefefb0f72fe60c600b11ac1eb2a040000"
    );
    let mut want1 = Vec::new();
    for _ in 0..50 { want1.extend_from_slice(b"hello world! "); }
    for b in 0u8..=255 { want1.push(b); }
    for _ in 0..40 { want1.extend_from_slice(b"ABCD"); }
    assert_eq!(gzip::decompress(&gz1).unwrap(), want1);

    // 2. Fixed Huffman + FHCRC + FEXTRA + FNAME + FCOMMENT + RLE dist<len
    let gz2 = unhex(
        "1f8b081e000000000003040045583939746573742e62696e00636f6d6d656e740000694bcbac484d51c8284d4bcb4dcc5308f2715570c40b1452f3521401cb39130d35000000"
    );
    let want2 = b"fixed huffman RLE AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA end!";
    assert_eq!(gzip::decompress(&gz2).unwrap(), want2);

    // 3. Stored block (BTYPE=0)
    let gz3 = unhex(
        "1f8b08000000000004ff011f00e0ff73746f72656420626c6f636b207061796c6f616420313233343536373839306dbf6b791f000000"
    );
    let want3 = b"stored block payload 1234567890";
    assert_eq!(gzip::decompress(&gz3).unwrap(), want3);

    // 4. Concatenated members separated by zero padding (initramfs.cpio.gz style)
    let mut concat = Vec::new();
    concat.extend_from_slice(&gz2);
    concat.extend_from_slice(&[0u8; 8]);
    concat.extend_from_slice(&gz3);
    let mut want_concat = want2.to_vec();
    want_concat.extend_from_slice(want3);
    assert_eq!(gzip::decompress(&concat).unwrap(), want_concat);

    // 5. Corrupt CRC / header error handling
    let mut bad = gz3.clone();
    let n = bad.len();
    bad[n - 5] ^= 1;
    assert_eq!(gzip::decompress(&bad), Err(EINVAL));
    assert_eq!(gzip::decompress(&gz3[..10]), Err(EINVAL));

    // 6. Streaming chunk-by-chunk cpio unpack fed 17 bytes at a time
    let (v, r) = ns();
    let raw_cpio = newc(&[
        ("bin", S_IFDIR | 0o755, b""),
        ("bin/hello", S_IFREG | 0o755, b"streaming-initramfs-payload"),
        ("bin/sh", S_IFLNK | 0o777, b"hello\0"),
        ("dev", S_IFDIR | 0o755, b""),
        ("dev/console", S_IFCHR | 0o600, b""),
    ]);
    let mut unpacker = cpio::StreamUnpacker::new(&v, r);
    for ch in raw_cpio.chunks(17) {
        unpacker.feed(ch).unwrap();
    }
    let u = unpacker.finish().unwrap();
    assert_eq!((u.files, u.dirs, u.links, u.nodes), (1, 2, 1, 1));
    assert_eq!(v.read_file(r, "/bin/sh").unwrap(), b"streaming-initramfs-payload");
}

#[test]
fn file_bind_mount_target_parent_id_ro_and_ns_gen() {
    use synthfs::SynthFs;

    let (v, r) = ns();
    v.mkdir(r, "proc", 0o555).unwrap();
    let proc_dir = v.resolve(r, "/proc", true).unwrap();
    let sfs = Arc::new(SynthFs::new("proc", 0x9fa0));
    sfs.rw(
        "sys/kernel/domainname",
        || String::from("(none)\n"),
        |b| Ok(b.len()),
    );
    v.mount(proc_dir, FsHandle::new(sfs), "proc").unwrap();

    let (src, _) = v.resolve_with_parent(r, "/proc/sys/kernel/domainname", true).unwrap();
    let (at, at_parent) = v.resolve_with_parent(r, "/proc/sys/kernel/domainname", true).unwrap();
    assert!(at_parent.is_some());
    v.bind_at(src, at, at_parent.clone(), false).unwrap();

    // Also test detached mount + set_ro + attach_mount_at
    let dloc = v.clone_detached(src);
    v.modify_mount_flags(dloc, 0x01, 0, false).unwrap();
    let (over_at, over_parent) = v.resolve_with_parent(r, "/proc/sys/kernel/domainname", true).unwrap();
    v.attach_mount_at(dloc.mnt, over_at, over_parent).unwrap();

    let resolved = v.resolve(r, "/proc/sys/kernel/domainname", true).unwrap();
    assert_eq!(v.path_of(resolved).unwrap(), "/proc/sys/kernel/domainname");
    assert_eq!(v.mount_root(resolved.mnt), Some(resolved.ino));

    let mounts = v.mounts();
    let top = mounts.last().unwrap();
    assert_eq!(top.target, "/proc/sys/kernel/domainname");
    assert!(top.ro);
    assert!(top.parent_id > 1);

    // Recursive read-only toggle on parent mount updates child mounts too.
    v.modify_mount_flags(proc_dir, 0x01, 0, true).unwrap();
    assert!(v.mounts().iter().filter(|m| m.fstype == "proc").all(|m| m.ro));
    v.modify_mount_flags(proc_dir, 0, 0x01, true).unwrap();
    assert!(v.mounts().iter().filter(|m| m.fstype == "proc").all(|m| !m.ro));

    // Per-namespace generation counter is independent across clone_ns_with_lock.
    let v2 = v.clone_ns_with_lock(false);
    assert_eq!(v.gen(), 1);
    assert_eq!(v2.gen(), 1);
    v2.bump_gen();
    assert_eq!(v.gen(), 1);
    assert_eq!(v2.gen(), 2);

    // Magic::LocPath resolution preserves file parent for mount_nofollow (/proc/self/fd/N).
    struct MagicFdFs { loc: Loc, path: String }
    impl FileSystem for MagicFdFs {
        fn name(&self) -> &'static str { "magicfd" }
        fn root(&self) -> Ino { 1 }
        fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
            match (dir, name) { (1, ".") | (1, "..") => Ok(1), (1, "5") => Ok(2), _ => Err(ENOENT) }
        }
        fn getattr(&self, ino: Ino) -> Result<Attr> {
            match ino {
                1 => Ok(Attr { ino: 1, mode: S_IFDIR | 0o555, nlink: 2, blksize: 1024, ..Default::default() }),
                2 => Ok(Attr { ino: 2, mode: S_IFLNK | 0o777, nlink: 1, blksize: 1024, ..Default::default() }),
                _ => Err(ENOENT),
            }
        }
        fn read(&self, _: Ino, _: u64, _: &mut [u8]) -> Result<usize> { Err(EINVAL) }
        fn write(&self, _: Ino, _: u64, _: &[u8]) -> Result<usize> { Err(EINVAL) }
        fn readdir(&self, _: Ino) -> Result<Vec<DirEntry>> { Ok(Vec::new()) }
        fn magic(&self, ino: Ino) -> Option<Magic> {
            (ino == 2).then(|| Magic::LocPath(self.loc, self.path.clone()))
        }
        fn readlink(&self, ino: Ino) -> Result<String> {
            (ino == 2).then(|| self.path.clone()).ok_or(EINVAL)
        }
        fn create(&self, _: Ino, _: &str, _: u32, _: u32) -> Result<Ino> { Err(EACCES) }
        fn mkdir(&self, _: Ino, _: &str, _: u32) -> Result<Ino> { Err(EACCES) }
        fn unlink(&self, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn rmdir(&self, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn rename(&self, _: Ino, _: &str, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn symlink(&self, _: Ino, _: &str, _: &str) -> Result<Ino> { Err(EACCES) }
        fn link(&self, _: Ino, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn setattr(&self, _: Ino, _: &SetAttr) -> Result<()> { Err(EACCES) }
    }
    v.mkdir(r, "fd", 0o555).unwrap();
    let fd_dir = v.resolve(r, "/fd", true).unwrap();
    let (dom_loc, _) = v.resolve_with_parent(r, "/proc/sys/kernel/domainname", true).unwrap();
    v.mount(fd_dir, FsHandle::new(Arc::new(MagicFdFs { loc: dom_loc, path: "/proc/sys/kernel/domainname".into() })), "magicfd").unwrap();
    let (ml, mp) = v.resolve_with_parent(r, "/fd/5", true).unwrap();
    assert_eq!(ml, dom_loc);
    assert!(mp.is_some());
    v.bind_at(ml, ml, mp, false).unwrap();
    assert_eq!(v.mounts().last().unwrap().target, "/proc/sys/kernel/domainname");
}

#[test]
fn recursive_bind_and_open_tree_clone_subtree() {
    use synthfs::SynthFs;

    let (v, r) = ns();
    for d in ["proc", "run", "sys"] {
        v.mkdir(r, d, 0o755).unwrap();
    }
    let proc_sfs = Arc::new(SynthFs::new("proc", 0x9fa0));
    proc_sfs.rw("sys/kernel/domainname", || String::from("(none)\n"), |b| Ok(b.len()));
    v.mount(v.resolve(r, "/proc", true).unwrap(), FsHandle::new(proc_sfs), "proc").unwrap();

    let run_fs = Arc::new(RamFs::new("tmpfs"));
    v.mount(v.resolve(r, "/run", true).unwrap(), FsHandle::new(run_fs), "tmpfs").unwrap();
    v.mkdir(r, "/run/sub", 0o755).unwrap();
    v.mkdir(r, "/run/mount-rootfs", 0o755).unwrap();

    let sys_fs = Arc::new(RamFs::new("sysfs"));
    v.mount(v.resolve(r, "/sys", true).unwrap(), FsHandle::new(sys_fs), "sysfs").unwrap();
    v.mkdir(r, "/sys/fs", 0o755).unwrap();
    v.mkdir(r, "/sys/fs/cgroup", 0o755).unwrap();
    let cg_fs = Arc::new(RamFs::new("cgroup2"));
    v.mount(v.resolve(r, "/sys/fs/cgroup", true).unwrap(), FsHandle::new(cg_fs), "cgroup2").unwrap();
    v.write_file(r, "/sys/fs/cgroup/cgroup.controllers", b"memory pids\n").unwrap();

    // 1. Recursive bind of / onto /run/mount-rootfs clones /proc, /run, /sys, /sys/fs/cgroup without self-recursing.
    let (at, at_parent) = v.resolve_with_parent(r, "/run/mount-rootfs", true).unwrap();
    v.bind_recursive_at(r, at, at_parent, false).unwrap();

    assert_eq!(v.read_file(r, "/run/mount-rootfs/proc/sys/kernel/domainname").unwrap(), b"(none)\n");
    assert_eq!(v.read_file(r, "/run/mount-rootfs/sys/fs/cgroup/cgroup.controllers").unwrap(), b"memory pids\n");
    assert!(v.resolve(r, "/run/mount-rootfs/run/sub", true).is_ok());
    let orig_dom = v.resolve(r, "/proc/sys/kernel/domainname", true).unwrap();
    let cloned_dom = v.resolve(r, "/run/mount-rootfs/proc/sys/kernel/domainname", true).unwrap();
    assert_ne!(orig_dom.mnt, cloned_dom.mnt);
    assert_eq!(v.fs_id(orig_dom), v.fs_id(cloned_dom));
    // Does not infinitely recurse under /run/mount-rootfs/run/mount-rootfs.
    assert_eq!(v.resolve(r, "/run/mount-rootfs/run/mount-rootfs/proc", true), Err(ENOENT));

    // 2. clone_detached_recursive + set_ro_recursive + attach_mount_at brings up an entire read-only subtree.
    v.mkdir(r, "/mnt", 0o755).unwrap();
    let sys_loc = v.resolve(r, "/sys", true).unwrap();
    let detached = v.clone_detached_recursive(sys_loc);
    v.modify_mount_flags(detached, 0x01, 0, true).unwrap();
    let (mnt_loc, mnt_parent) = v.resolve_with_parent(r, "/mnt", true).unwrap();
    v.attach_mount_at(detached.mnt, mnt_loc, mnt_parent).unwrap();

    assert_eq!(v.read_file(r, "/mnt/fs/cgroup/cgroup.controllers").unwrap(), b"memory pids\n");
    let mnt_top = v.resolve(r, "/mnt", true).unwrap();
    let mnt_cgroup = v.resolve(r, "/mnt/fs/cgroup", true).unwrap();
    assert!(v.is_ro(mnt_top));
    assert!(v.is_ro(mnt_cgroup));
}

#[test]
fn synthfs_setattr_trunc_only_on_writable() {
    use synthfs::SynthFs;

    let sfs = Arc::new(SynthFs::new("sysfs", 0x6265_6572));
    sfs.rw_mode("uevent", 0o644, || String::from("DEVNAME=ttyAMA0\n"), |b| Ok(b.len()));
    sfs.text("ro_attr", || String::from("value\n"));

    let uevent_ino = sfs.lookup(sfs.root(), "uevent").unwrap();
    let ro_ino = sfs.lookup(sfs.root(), "ro_attr").unwrap();

    // Size-only setattr (e.g. O_TRUNC when opening sysfs uevent with "w") succeeds on writable SynthFs nodes.
    assert_eq!(sfs.setattr(uevent_ino, &SetAttr { size: Some(0), ..Default::default() }), Ok(()));
    // Read-only SynthFs nodes or mode/owner changes still fail with EACCES.
    assert_eq!(sfs.setattr(uevent_ino, &SetAttr { mode: Some(0o600), ..Default::default() }), Err(EACCES));
    assert_eq!(sfs.setattr(ro_ino, &SetAttr { size: Some(0), ..Default::default() }), Err(EACCES));
}

#[test]
fn tmpfs_size_limit_and_fallocate() {
    let fs = Arc::new(RamFs::with_clock_limit("tmpfs", || 1, Some(3 * 4096)));
    let st0 = fs.statfs();
    assert_eq!(st0.fs_type, 0x01021994);
    assert_eq!(st0.blocks, 3);
    assert_eq!(st0.bfree, 3);

    let f1 = fs.create(1, "f1", S_IFREG | 0o644, 0).unwrap();
    let f2 = fs.create(1, "f2", S_IFREG | 0o644, 0).unwrap();
    fs.open_ref(f1);
    fs.open_ref(f2);

    assert_eq!(fs.fallocate(f1, 0, 0, 4096), Ok(()));
    assert_eq!(fs.statfs().bfree, 2);

    let buf = [0xabu8; 12288];
    assert_eq!(fs.write(f2, 0, &buf), Ok(8192));
    assert_eq!(fs.statfs().bfree, 0);
    assert_eq!(fs.write(f2, 8192, &buf[..4096]), Err(ENOSPC));

    assert_eq!(fs.write(f1, 0, &buf[..4096]), Ok(4096));
    assert_eq!(fs.setattr(f2, &SetAttr { size: Some(0), ..Default::default() }), Ok(()));
    assert_eq!(fs.statfs().bfree, 2);

    fs.unlink(1, "f1").unwrap();
    assert_eq!(fs.statfs().bfree, 2);
    fs.release(f1);
    fs.release(f2);
    assert_eq!(fs.statfs().bfree, 3);
}

#[test]
fn synthetic_mount_id_returns_error_not_panic() {
    let (v, _) = ns();
    let synthetic = Loc { mnt: 0x100004, ino: 1 };
    assert_eq!(v.path_of(synthetic), Err(ENOENT));
    assert_eq!(v.stat(synthetic).err(), Some(EINVAL));
}

#[test]
fn pivot_root_dot_dot_and_umount_mountpoint() {
    let (v, r) = ns();
    v.mkdir(r, "/new_root", 0o755).unwrap();
    let nr_mp = v.resolve(r, "/new_root", true).unwrap();
    v.mount(nr_mp, FsHandle::new(Arc::new(RamFs::new("newfs"))), "newfs").unwrap();
    let new_root = v.resolve(r, "/new_root", true).unwrap();
    v.mkdir(new_root, "sub", 0o755).unwrap();
    let sub_mp = v.resolve(new_root, "sub", true).unwrap();
    v.mount(sub_mp, FsHandle::new(Arc::new(RamFs::new("childfs"))), "childfs").unwrap();
    v.write_file(new_root, "sub/hello", b"ok").unwrap();

    v.pivot_root(r, new_root, new_root).unwrap();
    let mp = v.resolve_mountpoint(new_root, ".", true).unwrap();
    assert_eq!(mp.mnt, r.mnt);
    v.set_propagation(mp, 1 << 19, true).unwrap(); // MS_SLAVE | MS_REC
    v.umount_detach(mp).unwrap();

    let live: Vec<&'static str> = v.mounts().into_iter().map(|m| m.fstype).collect();
    assert!(!live.contains(&"rootfs"));
    assert!(live.contains(&"newfs"));
    assert!(live.contains(&"childfs"));
    assert_eq!(v.read_file(new_root, "sub/hello").unwrap(), b"ok");
}

#[test]
fn pivot_root_and_overmount_update_vfs_root() {
    let (v, r) = ns();
    v.mkdir(r, "/new_root", 0o755).unwrap();
    let nr_mp = v.resolve(r, "/new_root", true).unwrap();
    v.mount(nr_mp, FsHandle::new(Arc::new(RamFs::new("newfs"))), "newfs").unwrap();
    let new_root = v.resolve(r, "/new_root", true).unwrap();
    v.mkdir(new_root, "sub", 0o755).unwrap();
    v.mkdir(new_root, "stage", 0o755).unwrap();

    v.pivot_root(r, new_root, new_root).unwrap();
    let mp = v.resolve_mountpoint(new_root, ".", true).unwrap();
    v.set_propagation(mp, 1 << 19, true).unwrap(); // MS_SLAVE | MS_REC
    v.umount_detach(mp).unwrap();

    assert_eq!(v.root(), new_root);
    let cloned = v.clone_ns_with_lock(false);
    assert_eq!(cloned.root(), new_root);

    let sub = v.resolve(new_root, "/sub", true).unwrap();
    assert_ne!(sub, v.root());

    let stage_mp = v.resolve(new_root, "/stage", true).unwrap();
    v.mount(stage_mp, FsHandle::new(Arc::new(RamFs::new("overfs"))), "overfs").unwrap();
    let over = v.resolve_mountpoint(new_root, "/stage", true).unwrap();
    v.move_mount_at(over, v.root(), None).unwrap();
    assert_eq!(v.root().mnt, over.mnt);
    assert_eq!(v.root().ino, over.ino);
}

#[test]
fn ramfs_seek_hole_zero_range_and_tmpfile_link() {
    let (v, r) = ns();
    let fs = RamFs::new("tmpfs");
    let f = fs.create(1, "s", 0o644, 0).unwrap();
    fs.write(f, 0, &[b'a'; 4096]).unwrap();
    fs.write(f, 8192, &[b'c'; 4096]).unwrap();
    assert_eq!(fs.seek_hole(f, 0), Ok(4096));
    assert_eq!(fs.seek_data(f, 4096), Ok(8192));
    assert_eq!(fs.seek_data(f, 12288), Err(ENXIO));
    assert_eq!(fs.fallocate(f, 0x10, 4095, 4098), Ok(()));
    let mut b = [0u8; 4];
    fs.read(f, 4094, &mut b).unwrap();
    assert_eq!(&b, &[b'a', 0, 0, 0]);
    assert_eq!(fs.allocated_pages_in_range(f, 0, 12288), Ok(3));
    assert_eq!(fs.fallocate(f, 2 | 1, 0, 4096), Ok(()));
    assert_eq!(fs.seek_hole(f, 0), Ok(0));
    assert_eq!(fs.allocated_pages_in_range(f, 0, 12288), Ok(2));

    let tf = v.fs(r).create_tmpfile(r.ino, 0o600).unwrap();
    v.fs(r).open_ref(tf);
    v.fs(r).write(tf, 0, b"tmp").unwrap();
    assert!(v.fs(r).lookup(r.ino, "linked").is_err());
    v.link_loc(Loc { mnt: r.mnt, ino: tf }, r, "linked").unwrap();
    v.fs(r).release(tf);
    assert_eq!(v.read_file(r, "linked").unwrap(), b"tmp");
}

#[test]
fn verified_mode_perm_path_cpio_and_gzip_edge_cases() {
    // Mode & device helpers
    assert!(is_reg(S_IFREG | 0o644));
    assert!(is_dir(S_IFDIR | 0o755));
    assert!(is_lnk(S_IFLNK | 0o777));
    assert_eq!(dtype_of(S_IFREG | 0o644), 8);
    assert_eq!(dtype_of(S_IFDIR | 0o755), 4);
    assert_eq!(dtype_of(S_IFLNK | 0o777), 10);
    assert_eq!(dtype_of(0), 0);
    assert_eq!(merge_mode_perms(S_IFREG | 0o644, 0o1755), S_IFREG | 0o1755);
    let d = mkdev(259, 0x12345);
    assert_eq!((dev_major(d), dev_minor(d)), (259, 0x12345));

    // Permission, sticky, SGID/SUID helpers
    assert!(may_access(0o750, 1000, 1000, false, MAY_READ | MAY_WRITE | MAY_EXEC));
    assert!(!may_access(0o750, 1000, 1001, true, MAY_WRITE));
    assert!(may_access(0o750, 1000, 1001, true, MAY_READ | MAY_EXEC));
    assert!(!may_access(0o750, 1000, 1001, false, MAY_READ));
    assert!(may_delete_sticky_check(S_IFDIR | 0o777, 10, 20, 30, false));
    assert!(!may_delete_sticky_check(S_IFDIR | S_ISVTX | 0o777, 10, 20, 30, false));
    assert!(may_delete_sticky_check(S_IFDIR | S_ISVTX | 0o777, 10, 20, 10, false));
    assert!(may_delete_sticky_check(S_IFDIR | S_ISVTX | 0o777, 10, 20, 20, false));
    assert!(may_delete_sticky_check(S_IFDIR | S_ISVTX | 0o777, 10, 20, 30, true));
    assert_eq!(inherit_sgid_on_create(S_IFDIR | S_ISGID | 0o755, 42, 99, S_IFDIR | 0o755, true), (42, Some(S_ISGID | 0o755)));
    assert_eq!(exec_ugid_override(S_IFREG | S_ISUID | S_ISGID | 0o755, 0, 5, 1000, 1000, false), (0, 5));
    assert_eq!(exec_ugid_override(S_IFREG | S_ISUID | S_ISGID | 0o755, 0, 5, 1000, 1000, true), (1000, 1000));

    // Path helpers
    assert!(is_valid_component(b"hello.txt"));
    assert!(!is_valid_component(b""));
    assert!(!is_valid_component(b"a/b"));
    assert!(!is_valid_component(b"a\0b"));
    assert!(!is_valid_component(&[b'a'; 256]));
    assert_eq!(normalize_slashes(b"///a//b///"), b"/a/b");
    assert_eq!(normalize_slashes(b"///"), b"/");
    assert_eq!(split_parent_ranges(b"/a/b/"), ParentSplit::Sub { dir_end: 2, name_end: 4 });
    assert_eq!(split_parent_ranges(b"///"), ParentSplit::Root);
    assert_eq!(split_parent_ranges(b""), ParentSplit::Empty);
    assert_eq!(trim_dot_slash_start(b"././bin/sh"), 4);

    // cpio hex / align4 / header validation
    assert_eq!(cpio::hex(b"0000cafe"), Ok(0xcafe));
    assert_eq!(cpio::hex(b"00000000000000000"), Err(EINVAL)); // > 16 digits rejected
    assert_eq!(cpio::hex(b"0000cafz"), Err(EINVAL));
    assert_eq!(cpio::align4(111), Ok(112));
    assert_eq!(cpio::align4(usize::MAX), Err(EINVAL));
    assert_eq!(cpio::parse_newc_header(b"short"), Err(EINVAL));

    // gzip crc32 & malformed streams
    assert_eq!(gzip::crc32(0, b"123456789"), 0xcbf4_3926);
    assert_eq!(gzip::decompress(&[]), Err(EINVAL));
    assert_eq!(gzip::decompress(&[0u8; 32]), Err(EINVAL));
}

#[test]
fn mount_propagation_shared_slave_private_unbindable_move_and_ns() {
    const MS_UNBINDABLE: u32 = 1 << 17;
    const MS_PRIVATE: u32 = 1 << 18;
    const MS_SLAVE: u32 = 1 << 19;
    const MS_SHARED: u32 = 1 << 20;

    let (v1, r1) = ns();
    v1.mkdir(r1, "/dir1", 0o755).unwrap();
    v1.mkdir(r1, "/dir2", 0o755).unwrap();
    v1.mkdir(r1, "/slave", 0o755).unwrap();
    v1.mkdir(r1, "/ss_a", 0o755).unwrap();
    v1.mkdir(r1, "/ss_b", 0o755).unwrap();
    v1.mkdir(r1, "/ss_slv", 0o755).unwrap();
    v1.mkdir(r1, "/priv_src", 0o755).unwrap();
    v1.mkdir(r1, "/priv_mv", 0o755).unwrap();

    // Moving a non-mountpoint must return EINVAL.
    let priv_src = v1.resolve(r1, "/priv_src", true).unwrap();
    let priv_mv = v1.resolve(r1, "/priv_mv", true).unwrap();
    assert_eq!(v1.move_mount_at(priv_src, priv_mv, None), Err(EINVAL));

    // Shared peer propagation + cross-namespace clone_ns.
    let d1 = v1.resolve(r1, "/dir1", true).unwrap();
    let d2 = v1.resolve(r1, "/dir2", true).unwrap();
    v1.bind(d1, d1, false).unwrap();
    let d1m = v1.resolve(r1, "/dir1", true).unwrap();
    v1.set_propagation(d1m, MS_SHARED, true).unwrap();

    let fs1 = Arc::new(RamFs::new("tmpfs"));
    fs1.mkdir(fs1.root(), "sub", 0o755).unwrap();
    fs1.mkdir(fs1.root(), "sub2", 0o755).unwrap();
    v1.mount(d1m, FsHandle::new(fs1.clone()), "tmpfs1").unwrap();
    let d1_top = v1.resolve(r1, "/dir1", true).unwrap();
    v1.bind(d1_top, d2, false).unwrap();

    // Clone into ns2: dir1 & dir2 in both namespaces share the same peer group.
    let v2 = v1.clone_ns_with_lock(false);
    let r2 = v2.root();

    let fs2 = Arc::new(RamFs::new("tmpfs"));
    let f_in_fs2 = fs2.create(fs2.root(), "hello", S_IFREG | 0o644, 0).unwrap();
    fs2.write(f_in_fs2, 0, b"prop").unwrap();
    let d2_sub = v1.resolve(r1, "/dir2/sub", true).unwrap();
    v1.mount(d2_sub, FsHandle::new(fs2.clone()), "tmpfs2").unwrap();

    // Visible in v1/dir1/sub, v2/dir1/sub, v2/dir2/sub!
    assert_eq!(v1.read_file(r1, "/dir1/sub/hello").unwrap(), b"prop");
    assert_eq!(v2.read_file(r2, "/dir1/sub/hello").unwrap(), b"prop");
    assert_eq!(v2.read_file(r2, "/dir2/sub/hello").unwrap(), b"prop");

    // Unmount in v2/dir1/sub propagates back to v1 and all peers.
    let v2_sub = v2.resolve(r2, "/dir1/sub", true).unwrap();
    v2.umount(v2_sub).unwrap();
    assert_eq!(v1.resolve(r1, "/dir1/sub/hello", true), Err(ENOENT));
    assert_eq!(v1.resolve(r1, "/dir2/sub/hello", true), Err(ENOENT));
    assert_eq!(v2.resolve(r2, "/dir2/sub/hello", true), Err(ENOENT));

    // Slave propagation (one-way master -> slave, no slave -> master).
    let slv_mp = v1.resolve(r1, "/slave", true).unwrap();
    let d1_top = v1.resolve(r1, "/dir1", true).unwrap();
    v1.bind(d1_top, slv_mp, false).unwrap();
    let slv_m = v1.resolve(r1, "/slave", true).unwrap();
    v1.set_propagation(slv_m, MS_SLAVE, true).unwrap();

    // Slave+shared chain: ss_a (slave of d1 + shared) -> peer ss_b -> slave ss_slv.
    let ss_a = v1.resolve(r1, "/ss_a", true).unwrap();
    v1.bind(d1_top, ss_a, false).unwrap();
    let ss_a_m = v1.resolve(r1, "/ss_a", true).unwrap();
    v1.set_propagation(ss_a_m, MS_SLAVE, true).unwrap();
    v1.set_propagation(ss_a_m, MS_SHARED, true).unwrap();
    let ss_b = v1.resolve(r1, "/ss_b", true).unwrap();
    v1.bind(ss_a_m, ss_b, false).unwrap();
    let ss_slv = v1.resolve(r1, "/ss_slv", true).unwrap();
    v1.bind(ss_a_m, ss_slv, false).unwrap();
    let ss_slv_m = v1.resolve(r1, "/ss_slv", true).unwrap();
    v1.set_propagation(ss_slv_m, MS_SLAVE, true).unwrap();

    // Mount on master d1/sub propagates down to slave, ss_a, ss_b, ss_slv, and v2!
    let fs3 = Arc::new(RamFs::new("tmpfs"));
    fs3.mkdir(fs3.root(), "priv_child", 0o755).unwrap();
    let f3 = fs3.create(fs3.root(), "m3", S_IFREG | 0o644, 0).unwrap();
    fs3.write(f3, 0, b"down").unwrap();
    let d1_sub = v1.resolve(r1, "/dir1/sub", true).unwrap();
    v1.mount(d1_sub, FsHandle::new(fs3), "tmpfs3").unwrap();
    assert_eq!(v1.read_file(r1, "/slave/sub/m3").unwrap(), b"down");
    assert_eq!(v1.read_file(r1, "/ss_a/sub/m3").unwrap(), b"down");
    assert_eq!(v1.read_file(r1, "/ss_b/sub/m3").unwrap(), b"down");
    assert_eq!(v1.read_file(r1, "/ss_slv/sub/m3").unwrap(), b"down");
    assert_eq!(v2.read_file(r2, "/dir1/sub/m3").unwrap(), b"down");

    // Private submount under pure slave protects /slave/sub from umount propagation while peers unmount!
    let fs_sub_priv = Arc::new(RamFs::new("tmpfs"));
    let f_sub_priv = fs_sub_priv.create(fs_sub_priv.root(), "pinned", S_IFREG | 0o644, 0).unwrap();
    fs_sub_priv.write(f_sub_priv, 0, b"stay").unwrap();
    let slv_priv_mp = v1.resolve(r1, "/slave/sub/priv_child", true).unwrap();
    v1.mount(slv_priv_mp, FsHandle::new(fs_sub_priv), "tmpfs_pin").unwrap();
    let d1_sub_m = v1.resolve(r1, "/dir1/sub", true).unwrap();
    v1.umount(d1_sub_m).unwrap();
    assert_eq!(v1.resolve(r1, "/ss_a/sub/m3", true), Err(ENOENT));
    assert_eq!(v2.resolve(r2, "/dir1/sub/m3", true), Err(ENOENT));
    assert_eq!(v1.read_file(r1, "/slave/sub/priv_child/pinned").unwrap(), b"stay");

    // Mount on pure slave's sub2 does NOT propagate up to master or peers.
    let fs4 = Arc::new(RamFs::new("tmpfs"));
    let f4 = fs4.create(fs4.root(), "s_only", S_IFREG | 0o644, 0).unwrap();
    fs4.write(f4, 0, b"slv").unwrap();
    let slv_sub2 = v1.resolve(r1, "/slave/sub2", true).unwrap();
    v1.mount(slv_sub2, FsHandle::new(fs4), "tmpfs4").unwrap();
    assert_eq!(v1.read_file(r1, "/slave/sub2/s_only").unwrap(), b"slv");
    assert_eq!(v1.resolve(r1, "/dir1/sub2/s_only", true), Err(ENOENT));
    assert_eq!(v1.resolve(r1, "/ss_a/sub2/s_only", true), Err(ENOENT));

    // Mount on ss_a/sub2 propagates to ss_b/sub2 and ss_slv/sub2, NOT up to dir1!
    let fs5 = Arc::new(RamFs::new("tmpfs"));
    let f5 = fs5.create(fs5.root(), "mid", S_IFREG | 0o644, 0).unwrap();
    fs5.write(f5, 0, b"mid").unwrap();
    let ss_a_sub2 = v1.resolve(r1, "/ss_a/sub2", true).unwrap();
    v1.mount(ss_a_sub2, FsHandle::new(fs5), "tmpfs5").unwrap();
    assert_eq!(v1.read_file(r1, "/ss_b/sub2/mid").unwrap(), b"mid");
    assert_eq!(v1.read_file(r1, "/ss_slv/sub2/mid").unwrap(), b"mid");
    assert_eq!(v1.resolve(r1, "/dir1/sub2/mid", true), Err(ENOENT));

    // Slave reparenting on group exit / Drop for Vfs:
    let d1_info = v1.mounts().into_iter().find(|m| m.target == "/dir1" && m.source == "tmpfs1").unwrap();
    let g_main = d1_info.shared_group;
    assert_ne!(g_main, 0);
    // Keep only v2's dir1 as the sole remaining peer in g_main after clearing v1 peers, then drop v2.
    v1.set_propagation(v1.resolve(r1, "/dir1", true).unwrap(), MS_PRIVATE, false).unwrap();
    v1.set_propagation(v1.resolve(r1, "/dir2", true).unwrap(), MS_PRIVATE, false).unwrap();
    v2.set_propagation(v2.resolve(r2, "/dir2", true).unwrap(), MS_PRIVATE, false).unwrap();
    // ss_a now still propagates from v2/dir1 (sole peer of g_main).
    assert_eq!(v1.stat_mount(v1.resolve(r1, "/ss_a", true).unwrap().mnt).unwrap().master_group, g_main);
    drop(v2);
    // Last peer of g_main died when v2 dropped: slaves reparented cleanly to 0.
    assert_eq!(v1.stat_mount(v1.resolve(r1, "/ss_a", true).unwrap().mnt).unwrap().master_group, 0);
    assert_eq!(v1.stat_mount(v1.resolve(r1, "/slave", true).unwrap().mnt).unwrap().master_group, 0);

    // Unbindable rejection & rbind skipping.
    v1.mkdir(r1, "/ub_parent", 0o755).unwrap();
    v1.mkdir(r1, "/ub_dst", 0o755).unwrap();
    let ubp = v1.resolve(r1, "/ub_parent", true).unwrap();
    v1.bind(ubp, ubp, false).unwrap();
    v1.mkdir(r1, "/ub_parent/child_ub", 0o755).unwrap();
    v1.mkdir(r1, "/ub_parent/child_ok", 0o755).unwrap();
    let cub = v1.resolve(r1, "/ub_parent/child_ub", true).unwrap();
    let cok = v1.resolve(r1, "/ub_parent/child_ok", true).unwrap();
    let fsub = Arc::new(RamFs::new("tmpfs"));
    let f_ub = fsub.create(fsub.root(), "ub_secret", S_IFREG | 0o644, 0).unwrap();
    fsub.write(f_ub, 0, b"hidden").unwrap();
    v1.mount(cub, FsHandle::new(fsub), "tmpfs_ub").unwrap();
    v1.set_propagation(v1.resolve(r1, "/ub_parent/child_ub", true).unwrap(), MS_UNBINDABLE, false).unwrap();
    let fsok = Arc::new(RamFs::new("tmpfs"));
    let f_ok = fsok.create(fsok.root(), "ok_file", S_IFREG | 0o644, 0).unwrap();
    fsok.write(f_ok, 0, b"shown").unwrap();
    v1.mount(cok, FsHandle::new(fsok), "tmpfs_ok").unwrap();
    assert_eq!(v1.bind(v1.resolve(r1, "/ub_parent/child_ub", true).unwrap(), v1.resolve(r1, "/ub_dst", true).unwrap(), false), Err(EINVAL));
    assert_eq!(v1.bind_recursive_at(v1.resolve(r1, "/ub_parent/child_ub", true).unwrap(), v1.resolve(r1, "/ub_dst", true).unwrap(), None, false), Err(EINVAL));
    v1.bind_recursive_at(v1.resolve(r1, "/ub_parent", true).unwrap(), v1.resolve(r1, "/ub_dst", true).unwrap(), None, false).unwrap();
    assert_eq!(v1.read_file(r1, "/ub_dst/child_ok/ok_file").unwrap(), b"shown");
    assert_eq!(v1.resolve(r1, "/ub_dst/child_ub/ub_secret", true), Err(ENOENT));

    // MS_MOVE onto shared parent propagates and rejects moving from shared parent.
    v1.mkdir(r1, "/sh1", 0o755).unwrap();
    v1.mkdir(r1, "/sh2", 0o755).unwrap();
    v1.mkdir(r1, "/mv_src", 0o755).unwrap();
    let sh1 = v1.resolve(r1, "/sh1", true).unwrap();
    let sh2 = v1.resolve(r1, "/sh2", true).unwrap();
    let sh_fs = Arc::new(RamFs::new("tmpfs"));
    sh_fs.mkdir(sh_fs.root(), "slot", 0o755).unwrap();
    v1.mount(sh1, FsHandle::new(sh_fs), "shfs").unwrap();
    let sh1_m = v1.resolve(r1, "/sh1", true).unwrap();
    v1.set_propagation(sh1_m, MS_SHARED, true).unwrap();
    v1.bind(sh1_m, sh2, false).unwrap();

    let mv_fs = Arc::new(RamFs::new("tmpfs"));
    let f_mv = mv_fs.create(mv_fs.root(), "moved", S_IFREG | 0o644, 0).unwrap();
    mv_fs.write(f_mv, 0, b"mv").unwrap();
    let mv_src = v1.resolve(r1, "/mv_src", true).unwrap();
    v1.mount(mv_src, FsHandle::new(mv_fs), "mvfs").unwrap();
    let mv_mounted = v1.resolve(r1, "/mv_src", true).unwrap();
    let sh1_slot = v1.resolve(r1, "/sh1/slot", true).unwrap();
    v1.move_mount_at(mv_mounted, sh1_slot, None).unwrap();
    assert_eq!(v1.read_file(r1, "/sh1/slot/moved").unwrap(), b"mv");
    assert_eq!(v1.read_file(r1, "/sh2/slot/moved").unwrap(), b"mv");
    // Cannot move a mount whose parent is shared.
    let sh1_slot_m = v1.resolve(r1, "/sh1/slot", true).unwrap();
    let ub_dst_m = v1.resolve(r1, "/ub_dst", true).unwrap();
    assert_eq!(v1.move_mount_at(sh1_slot_m, ub_dst_m, None), Err(EINVAL));
}

// ---- LTP fs_bind regression suite (move21, move22, cloneNS05, cloneNS07, rbind21..24, rbind34, rbind36) ----

const TEST_MS_UNBINDABLE: u32 = 1 << 17;
const TEST_MS_PRIVATE: u32 = 1 << 18;
const TEST_MS_SLAVE: u32 = 1 << 19;
const TEST_MS_SHARED: u32 = 1 << 20;

fn fs_bind_sandbox() -> (Vfs, Loc) {
    let (v, r) = ns();
    v.mkdir(r, "/sandbox", 0o755).unwrap();
    let sb = v.resolve(r, "/sandbox", true).unwrap();
    v.bind(sb, sb, false).unwrap();
    let sbm = v.resolve_mountpoint(r, "/sandbox", true).unwrap();
    v.set_propagation(sbm, TEST_MS_PRIVATE, true).unwrap();
    let s = v.resolve_mountpoint(r, "/sandbox", true).unwrap();
    for (disk, dirs) in [
        ("disk1", ["a", "b", "c"]),
        ("disk2", ["d", "e", "f"]),
        ("disk3", ["g", "h", "i"]),
        ("disk4", ["j", "k", "l"]),
    ] {
        v.mkdir(s, disk, 0o755).unwrap();
        let d = v.resolve(s, disk, true).unwrap();
        for sub in dirs {
            v.mkdir(d, sub, 0o755).unwrap();
        }
    }
    (v, s)
}

fn fs_bind_mkdir_p(v: &Vfs, base: Loc, path: &str) {
    let mut cur = base;
    for comp in path.split('/').filter(|s| !s.is_empty()) {
        match v.resolve(cur, comp, true) {
            Ok(next) => cur = next,
            Err(ENOENT) => cur = v.mkdir(cur, comp, 0o755).unwrap(),
            Err(e) => panic!("mkdir_p({}) failed: {}", path, e),
        }
    }
}

fn fs_bind_makedir(v: &Vfs, base: Loc, prop: u32, rec: bool, path: &str) {
    fs_bind_mkdir_p(v, base, path);
    let loc = v.resolve_mountpoint(base, path, true).unwrap();
    v.bind(loc, loc, false).unwrap();
    let mloc = v.resolve_mountpoint(base, path, true).unwrap();
    v.set_propagation(mloc, prop, rec).unwrap();
}

fn fs_bind_snapshot(v: &Vfs, base: Loc, path: &str) -> std::collections::BTreeMap<String, bool> {
    fn walk(v: &Vfs, loc: Loc, prefix: &str, out: &mut std::collections::BTreeMap<String, bool>) {
        let ents = v.fs(loc).readdir(loc.ino).unwrap();
        for e in ents {
            if e.name == "." || e.name == ".." {
                continue;
            }
            let child = v.resolve(loc, &e.name, true).unwrap();
            let dir = is_dir(v.stat(child).unwrap().mode);
            let rel = if prefix.is_empty() { e.name.clone() } else { format!("{}/{}", prefix, e.name) };
            out.insert(rel.clone(), dir);
            if dir {
                walk(v, child, &rel, out);
            }
        }
    }
    let root = v.resolve_mountpoint(base, path, true).unwrap();
    let mut out = std::collections::BTreeMap::new();
    walk(v, root, "", &mut out);
    out
}

fn fs_bind_check_eq(v: &Vfs, base: Loc, paths: &[&str]) {
    for w in paths.windows(2) {
        let l1 = v.resolve_mountpoint(base, w[0], true).unwrap();
        let l2 = v.resolve_mountpoint(base, w[1], true).unwrap();
        if v.fs_id(l1) == v.fs_id(l2) && l1.ino == l2.ino {
            continue;
        }
        let s1 = fs_bind_snapshot(v, base, w[0]);
        let s2 = fs_bind_snapshot(v, base, w[1]);
        assert_eq!(s1, s2, "expected equal subtrees for {} and {}", w[0], w[1]);
    }
}

fn fs_bind_check_ne(v: &Vfs, base: Loc, a: &str, b: &str) {
    let l1 = v.resolve_mountpoint(base, a, true).unwrap();
    let l2 = match v.resolve_mountpoint(base, b, true) {
        Ok(loc) => loc,
        Err(ENOENT) => return, // fs_bind_lib.sh:102 treats non-existent dir2 as differing
        Err(e) => panic!("resolve_mountpoint({}) failed: {}", b, e),
    };
    if v.fs_id(l1) == v.fs_id(l2) && l1.ino == l2.ino {
        panic!("expected differing subtrees for {} and {}, but both resolve to same (fs, ino)", a, b);
    }
    assert_ne!(
        fs_bind_snapshot(v, base, a),
        fs_bind_snapshot(v, base, b),
        "expected differing subtrees for {} and {}",
        a, b
    );
}

fn fs_bind_assert_clean(v: &Vfs) {
    let rem: Vec<String> = v.mounts()
        .into_iter()
        .filter(|m| m.target.starts_with("/sandbox/"))
        .map(|m| m.target)
        .collect();
    assert!(rem.is_empty(), "leftover mounts in sandbox: {:?}", rem);
}

#[test]
fn fs_bind_move21() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_mkdir_p(&v, s, "parent1");
    fs_bind_mkdir_p(&v, s, "parent2");
    v.bind(v.resolve_mountpoint(s, "disk1", true).unwrap(), v.resolve_mountpoint(s, "parent1", true).unwrap(), false).unwrap();
    v.set_propagation(v.resolve_mountpoint(s, "parent1", true).unwrap(), TEST_MS_SHARED, true).unwrap();
    v.bind(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v, s, &["parent1", "parent2"]);

    v.move_mount_at(
        v.resolve_mountpoint(s, "parent1", true).unwrap(),
        v.resolve_mountpoint(s, "parent2/a", true).unwrap(),
        None,
    ).unwrap();
    fs_bind_check_eq(&v, s, &["parent2", "parent2/a", "parent2/a/a"]);
    let m_p2 = v.resolve_mountpoint(s, "parent2", true).unwrap().mnt;
    let m_p2a = v.resolve_mountpoint(s, "parent2/a", true).unwrap().mnt;
    let m_p2aa = v.resolve_mountpoint(s, "parent2/a/a", true).unwrap().mnt;
    assert_ne!(m_p2, m_p2a);
    assert_ne!(m_p2a, m_p2aa);

    v.bind(v.resolve_mountpoint(s, "disk2", true).unwrap(), v.resolve_mountpoint(s, "parent2/b", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v, s, &["parent2/b", "parent2/a/b", "parent2/a/a/b"]);

    v.bind(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent2/a/c", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v, s, &["parent2/c", "parent2/a/c", "parent2/a/a/c"]);

    v.umount(v.resolve_mountpoint(s, "parent2/a/a/c", true).unwrap()).unwrap();
    fs_bind_check_eq(&v, s, &["parent2/c", "parent2/a/c", "parent2/a/a/c"]);

    v.umount(v.resolve_mountpoint(s, "parent2/b", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/a/a", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_move22() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent1");
    fs_bind_mkdir_p(&v, s, "parent1/a");
    fs_bind_mkdir_p(&v, s, "parent2");
    v.bind(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v, s, &["parent1", "parent2"]);

    v.move_mount_at(
        v.resolve_mountpoint(s, "parent1", true).unwrap(),
        v.resolve_mountpoint(s, "parent2/a", true).unwrap(),
        None,
    ).unwrap();
    fs_bind_check_eq(&v, s, &["parent2", "parent2/a", "parent2/a/a"]);
    let m_p2 = v.resolve_mountpoint(s, "parent2", true).unwrap().mnt;
    let m_p2a = v.resolve_mountpoint(s, "parent2/a", true).unwrap().mnt;
    let m_p2aa = v.resolve_mountpoint(s, "parent2/a/a", true).unwrap().mnt;
    assert_ne!(m_p2, m_p2a);
    assert_ne!(m_p2a, m_p2aa);

    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "tmp1");
    fs_bind_mkdir_p(&v, s, "tmp2");
    fs_bind_mkdir_p(&v, s, "tmp1/1");
    v.bind(v.resolve_mountpoint(s, "tmp1", true).unwrap(), v.resolve_mountpoint(s, "tmp2", true).unwrap(), false).unwrap();
    v.move_mount_at(
        v.resolve_mountpoint(s, "parent2", true).unwrap(),
        v.resolve_mountpoint(s, "tmp1/1", true).unwrap(),
        None,
    ).unwrap();

    v.umount(v.resolve_mountpoint(s, "tmp1/1/a/a", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "tmp1/1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "tmp1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "tmp2", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_rbind21() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent1");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent2");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "share1");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "share2");

    v.bind_recursive_at(v.resolve_mountpoint(s, "share1", true).unwrap(), v.resolve_mountpoint(s, "parent1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "share2", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), None, false).unwrap();

    fs_bind_makedir(&v, s, TEST_MS_PRIVATE, false, "parent1/child1");
    v.bind_recursive_at(v.resolve_mountpoint(s, "disk1", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), None, false).unwrap();

    fs_bind_check_eq(&v, s, &["parent1", "share1", "parent2", "share2"]);
    fs_bind_check_eq(&v, s, &["parent1/child1", "parent2/child1"]);

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk2", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/a", "parent2/child1/a");
    fs_bind_check_ne(&v, s, "parent1/child1/a", "share1/child1/a");
    fs_bind_check_eq(&v, s, &["parent2/child1/a", "share2/child1/a"]);

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/b", "parent2/child1/b");
    fs_bind_check_eq(&v, s, &["parent2/child1/b", "share2/child1/b"]);

    v.umount(v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share1", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_rbind22() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent1");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent2");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "share2");

    v.bind_recursive_at(v.resolve_mountpoint(s, "share2", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), None, false).unwrap();
    v.set_propagation(v.resolve_mountpoint(s, "parent2", true).unwrap(), TEST_MS_SLAVE, true).unwrap();
    fs_bind_makedir(&v, s, TEST_MS_PRIVATE, false, "parent1/child1");
    v.bind_recursive_at(v.resolve_mountpoint(s, "disk1", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), None, false).unwrap();

    fs_bind_check_eq(&v, s, &["parent1", "parent2"]);
    fs_bind_check_eq(&v, s, &["parent1/child1", "parent2/child1"]);
    fs_bind_check_ne(&v, s, "parent2", "share2");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk2", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/a", "parent2/child1/a");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/b", "parent2/child1/b");

    v.umount(v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_rbind23() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent1");
    fs_bind_makedir(&v, s, TEST_MS_PRIVATE, false, "parent2");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "share1");
    fs_bind_makedir(&v, s, TEST_MS_PRIVATE, false, "parent1/child1");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk1", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "share1", true).unwrap(), None, false).unwrap();

    fs_bind_check_eq(&v, s, &["parent1", "parent2"]);
    fs_bind_check_eq(&v, s, &["parent1/child1", "parent2/child1"]);

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk2", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/a", "share1/child1/a");
    fs_bind_check_ne(&v, s, "parent1/child1/a", "parent2/child1/a");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/b", "parent2/child1/b");

    v.umount(v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share1", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_rbind24() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent1");
    fs_bind_makedir(&v, s, TEST_MS_UNBINDABLE, true, "parent2");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "share1");
    fs_bind_makedir(&v, s, TEST_MS_PRIVATE, false, "parent1/child1");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk1", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "parent2", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent1", true).unwrap(), v.resolve_mountpoint(s, "share1", true).unwrap(), None, false).unwrap();

    fs_bind_check_eq(&v, s, &["parent1", "parent2"]);
    fs_bind_check_eq(&v, s, &["parent1/child1", "parent2/child1"]);

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk2", true).unwrap(), v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/a", "share1/child1/a");
    fs_bind_check_ne(&v, s, "parent1/child1/a", "parent2/child1/a");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent1/child1/b", "parent2/child1/b");

    v.umount(v.resolve_mountpoint(s, "parent1/child1/a", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1/b", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "share1", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_rbind34() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent/child1");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent/child2");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent/child1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent", true).unwrap(), v.resolve_mountpoint(s, "parent/child2", true).unwrap(), None, false).unwrap();
    fs_bind_check_eq(&v, s, &["parent", "parent/child2"]);
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.umount(v.resolve_mountpoint(s, "parent/child2/child1", true).unwrap()).unwrap();
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.umount(v.resolve_mountpoint(s, "parent/child1", true).unwrap()).unwrap();
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk4", true).unwrap(), v.resolve_mountpoint(s, "parent/child2/child1", true).unwrap(), None, false).unwrap();
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.umount(v.resolve_mountpoint(s, "parent/child1", true).unwrap()).unwrap();
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.umount(v.resolve_mountpoint(s, "parent/child2/child2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent/child2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_rbind36() {
    let (v, s) = fs_bind_sandbox();
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent");
    fs_bind_makedir(&v, s, TEST_MS_UNBINDABLE, true, "parent/child1");
    fs_bind_makedir(&v, s, TEST_MS_SHARED, true, "parent/child2");

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk3", true).unwrap(), v.resolve_mountpoint(s, "parent/child1", true).unwrap(), None, false).unwrap();
    v.bind_recursive_at(v.resolve_mountpoint(s, "parent", true).unwrap(), v.resolve_mountpoint(s, "parent/child2", true).unwrap(), None, false).unwrap();
    fs_bind_check_eq(&v, s, &["parent", "parent/child2"]);
    fs_bind_check_ne(&v, s, "parent/child1", "parent/child2/child1");

    v.umount(v.resolve_mountpoint(s, "parent/child1", true).unwrap()).unwrap();
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.bind_recursive_at(v.resolve_mountpoint(s, "disk4", true).unwrap(), v.resolve_mountpoint(s, "parent/child2/child1", true).unwrap(), None, false).unwrap();
    fs_bind_check_ne(&v, s, "parent/child1", "parent/child2/child1");

    v.umount(v.resolve_mountpoint(s, "parent/child2/child1", true).unwrap()).unwrap();
    fs_bind_check_eq(&v, s, &["parent/child1", "parent/child2/child1"]);

    v.umount(v.resolve_mountpoint(s, "parent/child2/child2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent/child1", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent/child2", true).unwrap()).unwrap();
    v.umount(v.resolve_mountpoint(s, "parent", true).unwrap()).unwrap();
    fs_bind_assert_clean(&v);
}

#[test]
fn fs_bind_clone_ns05() {
    let (v1, s1) = fs_bind_sandbox();
    fs_bind_makedir(&v1, s1, TEST_MS_SHARED, true, "parent");
    fs_bind_makedir(&v1, s1, TEST_MS_SHARED, true, "parent/child1");
    fs_bind_makedir(&v1, s1, TEST_MS_SHARED, true, "parent/child2");

    v1.bind_recursive_at(v1.resolve_mountpoint(s1, "disk1", true).unwrap(), v1.resolve_mountpoint(s1, "parent/child1", true).unwrap(), None, false).unwrap();
    v1.bind_recursive_at(v1.resolve_mountpoint(s1, "parent", true).unwrap(), v1.resolve_mountpoint(s1, "parent/child2", true).unwrap(), None, false).unwrap();

    let v2 = v1.clone_ns_with_lock(false);
    let s2 = v2.resolve_mountpoint(v2.root(), "/sandbox", true).unwrap();

    v1.bind(v1.resolve_mountpoint(s1, "disk2", true).unwrap(), v1.resolve_mountpoint(s1, "parent/child1/a", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v1, s1, &["parent/child1/a", "parent/child2/child1/a"]);

    v1.bind(v1.resolve_mountpoint(s1, "disk3", true).unwrap(), v1.resolve_mountpoint(s1, "parent/child2/child1/b", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v1, s1, &["parent/child1/b", "parent/child2/child1/b"]);

    fs_bind_check_eq(&v2, s2, &["disk2", "parent/child1/a", "parent/child2/child1/a"]);
    fs_bind_check_eq(&v2, s2, &["disk3", "parent/child1/b", "parent/child2/child1/b"]);

    v2.bind(v2.resolve_mountpoint(s2, "disk4", true).unwrap(), v2.resolve_mountpoint(s2, "parent/child2/child1/c", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v2, s2, &["parent/child2/child1/c", "parent/child1/c"]);

    v2.umount(v2.resolve_mountpoint(s2, "parent/child1/b", true).unwrap()).unwrap();
    fs_bind_check_eq(&v2, s2, &["parent/child2/child1/b", "parent/child1/b"]);

    fs_bind_check_eq(&v1, s1, &["disk4", "parent/child2/child1/c", "parent/child1/c"]);
    fs_bind_check_ne(&v1, s1, "disk3", "parent/child1/b");
    fs_bind_check_eq(&v1, s1, &["parent/child1/b", "parent/child2/child1/b"]);

    v1.umount(v1.resolve_mountpoint(s1, "parent/child2/child1/c", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent/child2/child1/a", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent/child2/child1", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent/child2/child1", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent/child2/child2", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent/child2", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent", true).unwrap()).unwrap();
    drop(v2);
    fs_bind_assert_clean(&v1);
}

#[test]
fn fs_bind_clone_ns07() {
    let (v1, s1) = fs_bind_sandbox();
    fs_bind_mkdir_p(&v1, s1, "parent1");
    fs_bind_mkdir_p(&v1, s1, "parent2");
    v1.bind(v1.resolve_mountpoint(s1, "disk1", true).unwrap(), v1.resolve_mountpoint(s1, "parent1", true).unwrap(), false).unwrap();
    v1.set_propagation(v1.resolve_mountpoint(s1, "parent1", true).unwrap(), TEST_MS_SHARED, true).unwrap();
    v1.bind(v1.resolve_mountpoint(s1, "parent1", true).unwrap(), v1.resolve_mountpoint(s1, "parent2", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v1, s1, &["parent1", "parent2"]);

    v1.move_mount_at(
        v1.resolve_mountpoint(s1, "parent1", true).unwrap(),
        v1.resolve_mountpoint(s1, "parent2/a", true).unwrap(),
        None,
    ).unwrap();
    fs_bind_check_eq(&v1, s1, &["parent2", "parent2/a", "parent2/a/a"]);

    let v2 = v1.clone_ns_with_lock(false);
    let s2 = v2.resolve_mountpoint(v2.root(), "/sandbox", true).unwrap();

    fs_bind_check_eq(&v1, s1, &["parent2", "parent2/a", "parent2/a/a"]);

    v1.bind(v1.resolve_mountpoint(s1, "disk2", true).unwrap(), v1.resolve_mountpoint(s1, "parent2/b", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v1, s1, &["parent2/b", "parent2/a/b", "parent2/a/a/b"]);

    fs_bind_check_eq(&v2, s2, &["parent2", "parent2/a", "parent2/a/a"]);
    fs_bind_check_eq(&v2, s2, &["parent2/b", "parent2/a/b", "parent2/a/a/b"]);

    v2.bind(v2.resolve_mountpoint(s2, "disk3", true).unwrap(), v2.resolve_mountpoint(s2, "parent2/a/c", true).unwrap(), false).unwrap();
    fs_bind_check_eq(&v2, s2, &["parent2/c", "parent2/a/c", "parent2/a/a/c"]);

    fs_bind_check_eq(&v1, s1, &["parent2", "parent2/a", "parent2/a/a"]);
    fs_bind_check_eq(&v1, s1, &["parent2/c", "parent2/a/c", "parent2/a/a/c"]);

    v1.umount(v1.resolve_mountpoint(s1, "parent2/a/a/c", true).unwrap()).unwrap();
    fs_bind_check_eq(&v1, s1, &["parent2/c", "parent2/a/c", "parent2/a/a/c"]);
    fs_bind_check_eq(&v2, s2, &["parent2/c", "parent2/a/c", "parent2/a/a/c"]);

    v1.umount(v1.resolve_mountpoint(s1, "parent2/a/b", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent2/a/a", true).unwrap()).unwrap();
    v1.umount(v1.resolve_mountpoint(s1, "parent2", true).unwrap()).unwrap();
    drop(v2);
    fs_bind_assert_clean(&v1);
}

#[test]
fn dcache_positive_negative_invalidation_and_lru() {
    let mut dc = Dcache::new(3);
    assert_eq!(dc.lookup(1, 1, b"a"), DcacheLookup::Miss);
    dc.insert_positive(1, 1, b"a", 10);
    dc.insert_negative(1, 1, b"neg");
    dc.insert_positive(1, 1, b"b", 20);
    assert_eq!(dc.len(), 3);
    assert_eq!(dc.lookup(1, 1, b"a"), DcacheLookup::Positive(10));
    assert_eq!(dc.lookup(1, 1, b"neg"), DcacheLookup::Negative);
    // Inserting 4th entry evicts least recently used ("b").
    dc.insert_positive(1, 1, b"c", 30);
    assert_eq!(dc.len(), 3);
    assert_eq!(dc.lookup(1, 1, b"b"), DcacheLookup::Miss);
    assert_eq!(dc.lookup(1, 1, b"a"), DcacheLookup::Positive(10));
    dc.invalidate_dir(1, 1);
    assert_eq!(dc.len(), 0);

    let (v, r) = ns();
    v.mkdir(r, "/d", 0o755).unwrap();
    v.write_file(r, "/d/f", b"hi").unwrap();
    assert_eq!(v.ctl(VfsCtl::DropDcache).unwrap(), VfsCtlReply::Ok);

    assert!(v.resolve(r, "/d/f", true).is_ok());
    assert!(v.resolve(r, "/d/f", true).is_ok());
    assert_eq!(v.resolve(r, "/d/missing", true), Err(ENOENT));
    assert_eq!(v.resolve(r, "/d/missing", true), Err(ENOENT));

    match v.ctl(VfsCtl::DcacheStats).unwrap() {
        VfsCtlReply::DcacheStats { len, hits, neg_hits, .. } => {
            assert!(len >= 2);
            assert!(hits >= 1);
            assert!(neg_hits >= 1);
        }
        _ => panic!("unexpected stats reply"),
    }

    // Creating previously negative-cached path must invalidate negative entry.
    v.write_file(r, "/d/missing", b"now_here").unwrap();
    assert_eq!(v.read_file(r, "/d/missing").unwrap(), b"now_here");

    // Rename & unlink must invalidate stale positive entries.
    v.rename(r, "/d/missing", "/d/moved").unwrap();
    assert_eq!(v.resolve(r, "/d/missing", true), Err(ENOENT));
    assert_eq!(v.read_file(r, "/d/moved").unwrap(), b"now_here");
    v.unlink(r, "/d/moved").unwrap();
    assert_eq!(v.resolve(r, "/d/moved", true), Err(ENOENT));

    // Dynamic virtual fs ("proc") must bypass dcache.
    assert_eq!(v.ctl(VfsCtl::DropDcache).unwrap(), VfsCtlReply::Ok);
    v.mkdir(r, "/proc", 0o755).unwrap();
    let pfs = Arc::new(RamFs::new("proc"));
    pfs.create(pfs.root(), "uptime", S_IFREG | 0o444, 0).unwrap();
    let pmp = {
        v.mount(v.resolve(r, "/proc", true).unwrap(), FsHandle::new(pfs), "proc").unwrap();
        v.resolve_mountpoint(r, "/proc", true).unwrap()
    };
    let s_before = v.ctl(VfsCtl::DcacheStats).unwrap();
    assert!(v.resolve(pmp, "uptime", true).is_ok());
    assert!(v.resolve(pmp, "uptime", true).is_ok());
    match (s_before, v.ctl(VfsCtl::DcacheStats).unwrap()) {
        (VfsCtlReply::DcacheStats { hits: h0, .. }, VfsCtlReply::DcacheStats { hits: h1, .. }) => {
            assert_eq!(h0, h1);
        }
        _ => panic!("unexpected"),
    }
}

#[test]
fn busy_umount_pin_open_ref_and_lazy_prune() {
    let (v, r) = ns();
    v.mkdir(r, "/mnt", 0o755).unwrap();
    let rfs = Arc::new(RamFs::new("tmpfs"));
    v.mount(v.resolve(r, "/mnt", true).unwrap(), FsHandle::new(rfs.clone()), "tmpfs").unwrap();
    let mp = v.resolve_mountpoint(r, "/mnt", true).unwrap();
    v.write_file(r, "/mnt/file", b"abc").unwrap();
    let f = v.resolve(r, "/mnt/file", true).unwrap();

    // Active fs open_ref causes EBUSY on normal umount.
    rfs.open_ref(f.ino);
    assert_eq!(v.umount(mp), Err(EBUSY));
    rfs.release(f.ino);

    // Mount pin also causes EBUSY on normal umount.
    assert_eq!(v.ctl(VfsCtl::PinMount(mp)).unwrap(), VfsCtlReply::Ok);
    assert_eq!(v.umount(mp), Err(EBUSY));

    // Lazy umount_detach succeeds while pinned and hides mount from path lookup,
    // keeping fs alive until UnpinMount drops mount refcount to 0.
    v.umount_detach(mp).unwrap();
    assert_eq!(v.resolve(r, "/mnt/file", true), Err(ENOENT));
    assert_eq!(rfs.mount_refs(), 1);
    assert_eq!(v.ctl(VfsCtl::UnpinMount(mp)).unwrap(), VfsCtlReply::Ok);
    assert_eq!(rfs.mount_refs(), 0);
}

#[test]
fn parse_mount_opts_valid_and_invalid() {
    let ext = parse_mount_opts("ext4", "ro,errors=remount-ro,data=ordered,nobarrier,acl,user_xattr,commit=5").unwrap();
    assert_eq!(ext.fs_kind, FS_KIND_EXT4);
    assert_eq!(ext.errors_mode, EXT4_ERR_RO);
    assert_eq!(ext.commit_secs, Some(5));
    assert!(ext.acl && ext.user_xattr && ext.nobarrier);
    assert_eq!(parse_mount_opts("ext4", "unknown_opt=1"), Err(EINVAL));
    assert_eq!(parse_mount_opts("ext4", "errors=explode"), Err(EINVAL));

    let tmp = parse_mount_opts("tmpfs", "size=64M,mode=0755,uid=1000,gid=2000").unwrap();
    assert_eq!(tmp.size_bytes, Some(64 * 1024 * 1024));
    assert_eq!(tmp.mode, Some(0o755));
    assert_eq!(parse_mount_opts("tmpfs", "size=101%"), Err(EINVAL));
    assert_eq!(parse_mount_opts("tmpfs", "nr_inodes=10").unwrap().nr_inodes, Some(10));
    assert_eq!(parse_mount_opts("ramfs", "nr_inodes=10"), Err(EINVAL));

    let ovl = parse_mount_opts("overlay", "lowerdir=/a:/b,upperdir=/u,workdir=/w,redirect_dir=on,index=off,metacopy=on,xino=auto,volatile").unwrap();
    assert!(ovl.has_lowerdir && ovl.has_upperdir && ovl.has_workdir && ovl.ovl_volatile);
    assert_eq!(ovl.ovl_redirect_dir, OVL_REDIRECT_ON);
    assert_eq!(ovl.ovl_metacopy, Some(true));
    assert_eq!(parse_mount_opts("overlay", "xino=bogus"), Err(EINVAL));

    let fuse = parse_mount_opts("fuse", "fd=5,rootmode=040755,user_id=1000,group_id=1000,allow_other,default_permissions,max_read=65536,blksize=4096").unwrap();
    assert_eq!(fuse.fuse_fd, Some(5));
    assert!(fuse.fuse_allow_other && fuse.fuse_default_permissions);
    assert_eq!(parse_mount_opts("fuse", "fd"), Err(EINVAL));
    assert_eq!(parse_mount_opts("unknownfs", "ro"), Err(EINVAL));
}

#[test]
fn idmap_roundtrip_and_mount_mapping() {
    let ranges = [
        IdMapRange { user_base: 100_000, fs_base: 0, count: 1000 },
        IdMapRange { user_base: 200_000, fs_base: 2000, count: 500 },
    ];
    assert_eq!(idmap_to_user(&ranges, 42), Some(100_042));
    assert_eq!(idmap_from_user(&ranges, 100_042), Some(42));
    assert_eq!(idmap_to_user(&ranges, 2100), Some(200_100));
    assert_eq!(idmap_from_user(&ranges, 200_100), Some(2100));
    assert_eq!(idmap_to_user(&ranges, 1500), None);

    let bad = IdMap {
        uids: alloc::vec![
            IdMapRange { user_base: 1000, fs_base: 0, count: 10 },
            IdMapRange { user_base: 1005, fs_base: 20, count: 10 },
        ],
        gids: alloc::vec![],
    };
    assert_eq!(bad.validate(), Err(EINVAL));

    let (v, r) = ns();
    v.mkdir(r, "/id", 0o755).unwrap();
    let rfs = Arc::new(RamFs::new("tmpfs"));
    v.mount(v.resolve(r, "/id", true).unwrap(), FsHandle::new(rfs.clone()), "tmpfs").unwrap();
    let mp = v.resolve_mountpoint(r, "/id", true).unwrap();
    v.write_file(r, "/id/item", b"ok").unwrap();
    let item = v.resolve(r, "/id/item", true).unwrap();
    rfs.setattr(item.ino, &SetAttr { uid: Some(5), gid: Some(7), ..Default::default() }).unwrap();

    let map = IdMap {
        uids: alloc::vec![IdMapRange { user_base: 1000, fs_base: 0, count: 100 }],
        gids: alloc::vec![IdMapRange { user_base: 2000, fs_base: 0, count: 100 }],
    };
    v.ctl(VfsCtl::SetMountIdmap { mnt_root: mp, map }).unwrap();

    match v.ctl(VfsCtl::StatMapped(item)).unwrap() {
        VfsCtlReply::Attr(a) => {
            assert_eq!(a.uid, 1005);
            assert_eq!(a.gid, 2007);
        }
        _ => panic!("expected Attr"),
    }
    // Raw backing fs still retains original uid/gid.
    let raw = rfs.getattr(item.ino).unwrap();
    assert_eq!((raw.uid, raw.gid), (5, 7));

    // Unmapped uid on fs maps to OVERFLOW_ID (65534).
    rfs.setattr(item.ino, &SetAttr { uid: Some(5000), ..Default::default() }).unwrap();
    assert_eq!(v.stat(item).unwrap().uid, OVERFLOW_ID);
}

#[test]
fn ramfs_xattrs_iflags_and_nsec_timestamps() {
    let rfs = RamFs::new("tmpfs");
    let f = rfs.create(rfs.root(), "x", S_IFREG | 0o644, 0).unwrap();

    assert_eq!(
        rfs.fs_ctl(f, FsOp::SetXattr { name: "user.a", val: b"v1", flags: ramfs::XATTR_REPLACE }),
        Err(ENODATA)
    );
    rfs.fs_ctl(f, FsOp::SetXattr { name: "user.a", val: b"v1", flags: ramfs::XATTR_CREATE }).unwrap();
    assert_eq!(
        rfs.fs_ctl(f, FsOp::SetXattr { name: "user.a", val: b"v2", flags: ramfs::XATTR_CREATE }),
        Err(EEXIST)
    );
    rfs.fs_ctl(f, FsOp::SetXattr { name: "user.b", val: b"v2", flags: 0 }).unwrap();
    assert_eq!(rfs.fs_ctl(f, FsOp::GetXattr("user.a")).unwrap(), FsOpReply::Bytes(b"v1".to_vec()));
    assert_eq!(
        rfs.fs_ctl(f, FsOp::ListXattr).unwrap(),
        FsOpReply::Names(alloc::vec!["user.a".into(), "user.b".into()])
    );
    rfs.fs_ctl(f, FsOp::RemoveXattr("user.a")).unwrap();
    assert_eq!(rfs.fs_ctl(f, FsOp::GetXattr("user.a")), Err(ENODATA));

    rfs.fs_ctl(f, FsOp::SetIflags(0x10)).unwrap();
    assert_eq!(rfs.fs_ctl(f, FsOp::GetIflags).unwrap(), FsOpReply::U32(0x10));

    assert_eq!(
        rfs.fs_ctl(f, FsOp::SetAttrExt(SetAttrExt {
            base: SetAttr { atime: Some(123), ..Default::default() },
            atime_ns: Some(1_000_000_000),
            mtime_ns: None,
        })),
        Err(EINVAL)
    );
    rfs.fs_ctl(f, FsOp::SetAttrExt(SetAttrExt {
        base: SetAttr { atime: Some(123), mtime: Some(456), ..Default::default() },
        atime_ns: Some(999_999_999),
        mtime_ns: Some(42),
    })).unwrap();
    match rfs.fs_ctl(f, FsOp::GetAttrExt).unwrap() {
        FsOpReply::Attr(ae) => {
            assert_eq!((ae.attr.atime, ae.atime_ns), (123, 999_999_999));
            assert_eq!((ae.attr.mtime, ae.mtime_ns), (456, 42));
        }
        _ => panic!("expected AttrExt"),
    }

    // Sub-second timestamps from an ns clock distinguish writes/renames within
    // the same wall-clock second (required by Android libvintf/servicemanager
    // detecting updates to /apex/apex-info-list.xml).
    static TEST_NS_TICK: core::sync::atomic::AtomicU32 =
        core::sync::atomic::AtomicU32::new(100_000_000);
    fn test_ns_clock() -> (u64, u32) {
        let ns = TEST_NS_TICK.fetch_add(100_000_000, core::sync::atomic::Ordering::Relaxed);
        (1_700_000_001, ns)
    }
    let ns_fs = RamFs::with_ns_clock_limit("tmpfs", test_ns_clock, None);
    let f1 = ns_fs.create(ns_fs.root(), "list.xml", S_IFREG | 0o644, 0).unwrap();
    ns_fs.write(f1, 0, b"bootstrap").unwrap();
    let t1 = match ns_fs.fs_ctl(f1, FsOp::GetAttrExt).unwrap() {
        FsOpReply::Attr(ae) => (ae.attr.mtime, ae.mtime_ns),
        _ => panic!("expected AttrExt"),
    };
    let f2 = ns_fs.create(ns_fs.root(), "list.xml.tmp", S_IFREG | 0o644, 0).unwrap();
    ns_fs.write(f2, 0, b"full-apex").unwrap();
    ns_fs.rename(ns_fs.root(), "list.xml.tmp", ns_fs.root(), "list.xml").unwrap();
    let f_cur = ns_fs.lookup(ns_fs.root(), "list.xml").unwrap();
    let t2 = match ns_fs.fs_ctl(f_cur, FsOp::GetAttrExt).unwrap() {
        FsOpReply::Attr(ae) => (ae.attr.mtime, ae.mtime_ns),
        _ => panic!("expected AttrExt"),
    };
    assert_eq!(t1.0, t2.0);
    assert!(t1.1 > 0 && t2.1 > t1.1, "expected advancing sub-second mtime_ns: {:?} -> {:?}", t1, t2);
}

#[test]
fn verified_ramfs_pages_and_slice_ops() {
    let mut pages = ramfs::Pages::default();
    let mut used = 0usize;
    let payload = [0xabu8; 5000];
    assert_eq!(pages.write(100, &payload, &mut used, Some(2)).unwrap(), 5000);
    assert_eq!(used, 2);
    assert_eq!(pages.len, 5100);

    // ENOSPC when page limit prevents new page allocation on initial write
    assert_eq!(pages.write(3 * ramfs::PAGE, b"hi", &mut used, Some(2)), Err(ENOSPC));

    let mut out = [0xffu8; 5200];
    assert_eq!(pages.read(0, &mut out), 5100);
    assert!(out[..100].iter().all(|&b| b == 0));
    assert!(out[100..5100].iter().all(|&b| b == 0xab));

    // Verified punch_hole & zero_range
    let freed = pages.punch_hole(0, ramfs::PAGE);
    assert_eq!(freed, 1);
    used = ramfs::sub_used_pages(used, freed);
    assert_eq!(used, 1);
    pages.zero_range(ramfs::PAGE, ramfs::PAGE + 64);

    let mut slice_buf = [1u8, 2, 3, 4, 5];
    ramfs::zero_range_slice(&mut slice_buf, 1, 4);
    assert_eq!(slice_buf, [1, 0, 0, 0, 5]);
    let src_buf = [9u8, 8, 7];
    ramfs::copy_range_slice(&mut slice_buf, 1, &src_buf, 0, 3);
    assert_eq!(slice_buf, [1, 9, 8, 7, 5]);

    pages.truncate(4098, &mut used);
    assert_eq!(pages.len, 4098);
    let mut tail = [0xffu8; 16];
    assert_eq!(pages.read(4096, &mut tail), 2);
    assert_eq!(tail[0], 0);
}

#[test]
fn verified_live_mount_acyclic_pin_umount_and_prop_invariants() {
    let root_node = MountNodeMeta {
        root: 1,
        on: None,
        live: true,
        shared_group: 0,
        master_group: 0,
        unbindable: false,
        fs_active: true,
        refs: 0,
        fs_id: 100,
    };
    let mut tbl = alloc::vec![root_node];
    assert!(mount_table_is_acyclic(&tbl));

    // Append child and overmount, verify cross_down + dotdot climb + cycle checks
    mount_push_live_meta(
        &mut tbl,
        MountNodeMeta {
            root: 1,
            on: Some(Loc { mnt: 0, ino: 10 }),
            live: true,
            shared_group: 11,
            master_group: 0,
            unbindable: false,
            fs_active: true,
            refs: 0,
            fs_id: 200,
        },
    );
    mount_push_live_meta(
        &mut tbl,
        MountNodeMeta {
            root: 1,
            on: Some(Loc { mnt: 1, ino: 1 }),
            live: true,
            shared_group: 0,
            master_group: 11,
            unbindable: false,
            fs_active: true,
            refs: 0,
            fs_id: 300,
        },
    );
    assert!(mount_table_is_acyclic(&tbl));
    assert_eq!(
        mount_cross_down_meta(&tbl, Loc { mnt: 0, ino: 10 }),
        Loc { mnt: 2, ino: 1 }
    );
    assert!(
        mount_dotdot_climb_meta(&tbl, Loc { mnt: 2, ino: 1 })
            == DotDotStep::ClimbToFs(Loc { mnt: 0, ino: 10 })
    );
    assert!(
        mount_dotdot_climb_meta(&tbl, Loc { mnt: 0, ino: 1 })
            == DotDotStep::StayAtRoot(Loc { mnt: 0, ino: 1 })
    );

    // Reject parent cycle creation (moving mount 0/1 beneath its own descendant)
    assert_eq!(mount_check_no_mount_cycle(&tbl, 1, 2), Err(EINVAL));
    assert_eq!(mount_check_no_mount_cycle(&tbl, 1, 1), Err(EINVAL));
    assert_eq!(mount_check_no_mount_cycle(&tbl, 2, 0), Ok(()));

    // Busy child & root refusal on umount preconditions
    assert_eq!(mount_check_umount_preconditions(&tbl, Loc { mnt: 0, ino: 1 }, false), Err(EINVAL));
    assert_eq!(mount_check_umount_preconditions(&tbl, Loc { mnt: 1, ino: 99 }, false), Err(EINVAL));
    assert_eq!(mount_check_umount_preconditions(&tbl, Loc { mnt: 1, ino: 1 }, false), Err(EBUSY));
    assert_eq!(mount_check_umount_preconditions(&tbl, Loc { mnt: 2, ino: 1 }, false), Ok(()));
    assert_eq!(mount_check_umount_preconditions(&tbl, Loc { mnt: 1, ino: 1 }, true), Ok(()));

    // Refcount pin/unpin invariants & busy check refusal
    mount_pin_meta(&mut tbl, 2).unwrap();
    assert_eq!(tbl[2].refs, 1);
    assert_eq!(mount_check_busy_refs(tbl[2].refs, tbl[2].fs_active, false, 1, 1), Err(EBUSY));
    assert_eq!(mount_check_busy_refs(0, true, true, 1, 1), Err(EBUSY));
    assert_eq!(mount_check_busy_refs(0, true, true, 2, 1), Ok(()));

    // Marking slot 2 unmounted while pinned retains fs_active until final unpin
    let (_, _, inactive_early, _) = mount_mark_unmounted_meta(&mut tbl, 2);
    assert!(!inactive_early);
    assert!(!tbl[2].live && tbl[2].fs_active && tbl[2].refs == 1);
    let released = mount_unpin_meta(&mut tbl, 2).unwrap();
    assert_eq!(released, Some(300));
    assert!(!tbl[2].fs_active && tbl[2].fs_id == 0);
    assert_eq!(mount_pop_dead_tail_meta(&mut tbl), 1);
    assert_eq!(tbl.len(), 2);

    // Propagation consistency: MS_UNBINDABLE clears both groups; dead peer reparenting removes stale master_group
    let rep = prop_apply_set_propagation_ns(&mut tbl, 1, MS_UNBINDABLE, 99, false);
    assert_eq!(rep, Some((11, 0)));
    assert!(tbl[1].unbindable && tbl[1].shared_group == 0 && tbl[1].master_group == 0);
    assert!(!prop_has_live_peer_ns(&tbl, 11));
    assert_eq!(prop_collect_attached_subtree(&tbl, 1), alloc::vec![1]);

    // Dead master-group chain reparenting resolves surviving slave to live ancestor peer group or 0
    let mut prop_tbl = alloc::vec![
        MountNodeMeta { root: 1, on: None, live: true, shared_group: 22, master_group: 0, unbindable: false, fs_active: true, refs: 0, fs_id: 1 },
        MountNodeMeta { root: 1, on: Some(Loc { mnt: 0, ino: 2 }), live: true, shared_group: 0, master_group: 11, unbindable: false, fs_active: true, refs: 0, fs_id: 2 },
        MountNodeMeta { root: 1, on: Some(Loc { mnt: 0, ino: 3 }), live: true, shared_group: 0, master_group: 99, unbindable: false, fs_active: true, refs: 0, fs_id: 3 },
    ];
    let mut live_sgs = Vec::new();
    prop_collect_live_sgs_ns(&prop_tbl, &mut live_sgs);
    assert_eq!(live_sgs, alloc::vec![22]);
    prop_reparent_slaves_ns(&mut prop_tbl, &live_sgs, &[11], &[22]);
    assert_eq!(prop_tbl[1].master_group, 22);
    assert_eq!(prop_tbl[2].master_group, 0);

    // Explicitly verify mount_table_is_acyclic rejects a parent cycle
    let bad = alloc::vec![
        MountNodeMeta { root: 1, on: Some(Loc { mnt: 1, ino: 1 }), live: true, shared_group: 0, master_group: 0, unbindable: false, fs_active: true, refs: 0, fs_id: 1 },
        MountNodeMeta { root: 1, on: Some(Loc { mnt: 0, ino: 1 }), live: true, shared_group: 0, master_group: 0, unbindable: false, fs_active: true, refs: 0, fs_id: 2 },
    ];
    assert!(!mount_table_is_acyclic(&bad));
}

#[test]
fn mount_onto_dead_parent_rejected_no_question_mark() {
    // Popped tail slot case: unmounting slot 1 pops it off ns.metas/aux.
    let (v, r) = ns();
    v.mkdir(r, "/mp", 0o755).unwrap();
    let fs1 = Arc::new(RamFs::new("tmpfs"));
    let fs2 = Arc::new(RamFs::new("tmpfs"));
    let mp = v.resolve(r, "/mp", true).unwrap();
    v.mount_with_flags(mp, FsHandle::new(fs1), "tmpfs", 0).unwrap();
    let stale = v.resolve(r, "/mp", true).unwrap();
    assert_eq!(stale.mnt, 1);
    v.umount(stale).unwrap();

    assert_eq!(v.mount_with_flags(stale, FsHandle::new(fs2), "tmpfs", 0), Err(ENOENT));
    assert_eq!(v.bind_at(r, stale, None, false), Err(ENOENT));
    assert_eq!(v.bind_recursive_at(r, stale, None, false), Err(ENOENT));
    let mnts = v.mounts();
    assert_eq!(mnts.len(), 1);
    assert!(mnts.iter().all(|m| m.target != "?"));

    // Non-tail dead slot case: slot 1 stays !live because slot 2 is live at tail.
    let (v2, r2) = ns();
    v2.mkdir(r2, "/mp1", 0o755).unwrap();
    v2.mkdir(r2, "/mp2", 0o755).unwrap();
    let a = Arc::new(RamFs::new("tmpfs"));
    let b = Arc::new(RamFs::new("tmpfs"));
    let c = Arc::new(RamFs::new("tmpfs"));
    v2.mount_with_flags(v2.resolve(r2, "/mp1", true).unwrap(), FsHandle::new(a), "tmpfs", 0).unwrap();
    v2.mount_with_flags(v2.resolve(r2, "/mp2", true).unwrap(), FsHandle::new(b), "tmpfs", 0).unwrap();
    let stale1 = v2.resolve(r2, "/mp1", true).unwrap();
    assert_eq!(stale1.mnt, 1);
    v2.umount(stale1).unwrap();

    assert_eq!(v2.mount_with_flags(stale1, FsHandle::new(c), "tmpfs", 0), Err(ENOENT));
    assert_eq!(v2.bind_at(r2, stale1, None, false), Err(ENOENT));
    assert_eq!(v2.bind_recursive_at(r2, stale1, None, false), Err(ENOENT));
    let mnts2 = v2.mounts();
    assert_eq!(mnts2.len(), 2);
    assert!(mnts2.iter().all(|m| m.target != "?"));
}

#[test]
fn iterative_symlink_chain_and_edge_cases() {
    let (v, r) = ns();
    v.mkdir(r, "/a", 0o755).unwrap();
    v.mkdir(r, "/a/b", 0o755).unwrap();
    v.write_file(r, "/a/b/sub", b"ok").unwrap();
    v.write_file(r, "/file", b"f").unwrap();

    // Exact 40-hop chain succeeds; 41-hop chain hits ELOOP; self-loop hits ELOOP.
    v.symlink(r, "/file", "/l1").unwrap();
    for i in 2..=MAX_SYMLINKS + 1 {
        let tgt = format!("/l{}", i - 1);
        let name = format!("/l{}", i);
        v.symlink(r, &tgt, &name).unwrap();
    }
    let ok_name = format!("/l{}", MAX_SYMLINKS);
    let too_deep = format!("/l{}", MAX_SYMLINKS + 1);
    assert_eq!(v.resolve(r, &ok_name, true), v.resolve(r, "/file", false));
    assert_eq!(v.resolve(r, &too_deep, true), Err(ELOOP));

    v.symlink(r, "/self", "/self").unwrap();
    assert_eq!(v.resolve(r, "/self", true), Err(ELOOP));

    // Symlink target ending with '/' requires a directory even when caller lacks trailing '/'.
    v.symlink(r, "/file/", "/s_trailing").unwrap();
    assert_eq!(v.resolve(r, "/s_trailing", true), Err(ENOTDIR));

    // Path ending with '/' follows a terminal symlink and enforces ENOTDIR even with follow=false.
    v.symlink(r, "/file", "/s_file").unwrap();
    assert_eq!(v.resolve(r, "/s_file/", false), Err(ENOTDIR));

    // Intermediate symlink followed when follow=false on terminal symlink.
    v.mkdir(r, "/dir", 0o755).unwrap();
    v.symlink(r, "/file", "/dir/leaf_lnk").unwrap();
    v.symlink(r, "/dir", "/s_dir").unwrap();
    let leaf = v.resolve(r, "/dir/leaf_lnk", false).unwrap();
    assert_eq!(v.resolve(r, "/s_dir/leaf_lnk", false).unwrap(), leaf);
    assert_eq!(v.resolve(r, "/s_dir/leaf_lnk", true).unwrap(), v.resolve(r, "/file", false).unwrap());

    // Multi-component nested symlink + path tracking.
    v.symlink(r, "/a/b", "/s2").unwrap();
    v.symlink(r, "s2/sub", "/s1").unwrap();
    let (loc, rp) = v.resolve_with_path(r, "/s1", true).unwrap();
    assert_eq!(loc, v.resolve(r, "/a/b/sub", false).unwrap());
    assert_eq!(rp.as_deref(), Some("/a/b/sub"));

    // Empty symlink target returns ENOENT.
    v.symlink(r, "", "/empty").unwrap();
    assert_eq!(v.resolve(r, "/empty", true), Err(ENOENT));
}

#[test]
fn vops_helpers_cover_collections_strings_utf8_and_parsing() {
    use crate::vops::{
        bytes_ends_with, bytes_eq, bytes_slice_to_utf8_string, bytes_starts_with,
        bytes_to_utf8_string, bytes_trim, is_valid_utf8, mem_replace, push_dec_u64,
        slice_copy_from_slice, sort_u64, vec_from_slice, vec_set, vec_zeroed,
    };

    let mut v = vec![10u32, 20, 30];
    vec_set(&mut v, 1, 99);
    assert_eq!(v, vec![10, 99, 30]);

    let z = vec_zeroed(5);
    assert_eq!(z, vec![0u8; 5]);

    let cloned = vec_from_slice(b"abc");
    assert_eq!(cloned, b"abc");

    let mut dst = [0u8; 4];
    slice_copy_from_slice(&mut dst, b"test");
    assert_eq!(&dst, b"test");

    let mut x = 7u64;
    assert_eq!(mem_replace(&mut x, 11), 7);
    assert_eq!(x, 11);

    assert!(bytes_eq(b"hello", b"hello"));
    assert!(!bytes_eq(b"hello", b"world"));
    assert!(bytes_starts_with(b"/proc/self", b"/proc"));
    assert!(bytes_ends_with(b"foo/", b"/"));
    assert_eq!(bytes_trim(b" \tfoo bar\r\n "), b"foo bar");

    assert!(is_valid_utf8(b"ascii"));
    assert!(is_valid_utf8("café € 🚀".as_bytes()));
    assert!(!is_valid_utf8(&[0x80]));
    assert!(!is_valid_utf8(&[0xc0, 0xaf])); // overlong '/'
    assert!(!is_valid_utf8(&[0xed, 0xa0, 0x80])); // UTF-16 surrogate U+D800
    assert!(!is_valid_utf8(&[0xf4, 0x90, 0x80, 0x80])); // > U+10FFFF
    assert!(!is_valid_utf8(&[0xe2, 0x82])); // truncated 3-byte

    assert_eq!(bytes_to_utf8_string("café € 🚀".as_bytes().to_vec()).unwrap(), "café € 🚀");
    assert_eq!(bytes_to_utf8_string(vec![0xff]), Err(EINVAL));
    assert_eq!(bytes_slice_to_utf8_string(b"mnt/test").unwrap(), "mnt/test");
    assert_eq!(bytes_slice_to_utf8_string(&[0xe0, 0x80, 0x80]), Err(EINVAL));

    let mut s = String::from("#ovl_");
    push_dec_u64(&mut s, 0);
    s.push('_');
    push_dec_u64(&mut s, 4294967297);
    assert_eq!(s, "#ovl_0_4294967297");

    let mut ids = vec![5u64, 1, 9, 2, 5];
    sort_u64(&mut ids, false);
    assert_eq!(ids, vec![1, 2, 5, 5, 9]);
    sort_u64(&mut ids, true);
    assert_eq!(ids, vec![9, 5, 5, 2, 1]);

    // Phase 0 extended vops helpers:
    let mut ns = String::new();
    crate::vops::push_dec_i64(&mut ns, i64::MIN);
    ns.push(',');
    crate::vops::push_dec_i64(&mut ns, -42);
    ns.push(',');
    crate::vops::push_dec_i64(&mut ns, 0);
    ns.push(',');
    crate::vops::push_dec_i64(&mut ns, i64::MAX);
    assert_eq!(ns, format!("{},-42,0,{}", i64::MIN, i64::MAX));

    let mut pad = String::new();
    crate::vops::push_dec_u64_padded(&mut pad, 7, 4, '0');
    pad.push('|');
    crate::vops::push_dec_u64_padded(&mut pad, 12345, 3, ' ');
    pad.push('|');
    crate::vops::push_hex_u64_padded(&mut pad, 0x2a, 4, false);
    pad.push('|');
    crate::vops::push_hex_u64_padded(&mut pad, 0xfe, 4, true);
    assert_eq!(pad, "0007|12345|002a|00FE");

    let mut addr_str = String::new();
    crate::vops::push_ipv4(&mut addr_str, [10, 0, 2, 15]);
    addr_str.push(' ');
    crate::vops::push_mac(&mut addr_str, [0x52, 0x54, 0x00, 0x12, 0x34, 0x56]);
    assert_eq!(addr_str, "10.0.2.15 52:54:00:12:34:56");

    assert!(crate::vops::str_eq("abc", "abc"));
    assert!(!crate::vops::str_eq("abc", "abd"));
    assert!(crate::vops::str_starts_with("net.ipv4", "net."));
    assert!(crate::vops::str_ends_with("foo.txt", ".txt"));
    assert_eq!(crate::vops::str_trim(" \t hello \r\n"), "hello");

    assert_eq!(crate::vops::parse_u64_dec(b"0"), Some(0));
    assert_eq!(crate::vops::parse_u64_dec(b"18446744073709551615"), Some(u64::MAX));
    assert_eq!(crate::vops::parse_u64_dec(b"18446744073709551616"), None);
    assert_eq!(crate::vops::parse_u64_dec(b""), None);
    assert_eq!(crate::vops::parse_i64_dec(b"-9223372036854775808"), Some(i64::MIN));
    assert_eq!(crate::vops::parse_i64_dec(b"9223372036854775807"), Some(i64::MAX));
    assert_eq!(crate::vops::parse_i64_dec(b"+42"), Some(42));
    assert_eq!(crate::vops::parse_i64_dec(b"-9223372036854775809"), None);
    assert_eq!(crate::vops::parse_u64_hex(b"deadBEEF"), Some(0xdeadbeef));
    assert_eq!(crate::vops::parse_u64_hex(b"xyz"), None);

    let mut ex = vec![1u8, 2];
    crate::vops::vec_extend_from_slice(&mut ex, &[3, 4, 5]);
    assert_eq!(ex, vec![1, 2, 3, 4, 5]);
    crate::vops::slice_fill(&mut ex[1..4], 9);
    assert_eq!(ex, vec![1, 9, 9, 9, 5]);
    crate::vops::vec_resize(&mut ex, 3, 0);
    assert_eq!(ex, vec![1, 9, 9]);
    crate::vops::vec_resize(&mut ex, 5, 7);
    assert_eq!(ex, vec![1, 9, 9, 7, 7]);
}

#[test]
fn gzip_chunked_byte_source_matches_slice_decompression() {
    struct ChunkedSource(Vec<u8>);
    impl crate::gzip::ByteSource for ChunkedSource {
        fn source_len_exec(&self) -> usize { self.0.len() }
        fn copy_range(&self, off: usize, dst: &mut [u8]) {
            dst.copy_from_slice(&self.0[off..off + dst.len()]);
        }
    }

    // Gzip stored stream of ">4 KiB" repeating payload across refill_window boundaries.
    let payload: Vec<u8> = (0..10_000usize).map(|i| (i % 251) as u8).collect();
    let crc = crate::gzip::crc32(0, &payload);
    let len = payload.len() as u16;
    let nlen = !len;
    let mut gz = vec![0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 0, 3];
    gz.push(1); // BFINAL=1, BTYPE=0 (stored)
    gz.extend_from_slice(&len.to_le_bytes());
    gz.extend_from_slice(&nlen.to_le_bytes());
    gz.extend_from_slice(&payload);
    gz.extend_from_slice(&crc.to_le_bytes());
    gz.extend_from_slice(&(payload.len() as u32).to_le_bytes());

    let src = ChunkedSource(gz);
    let mut out = Vec::new();
    crate::gzip::decompress_source_with(&src, |chunk| {
        out.extend_from_slice(chunk);
        Ok(())
    }).unwrap();
    assert_eq!(out, payload);
}

#[test]
fn vops_endian_and_slice_copy_roundtrips() {
    assert_eq!(crate::vops::u16_to_le(0x1234), 0x1234u16.to_le_bytes());
    assert_eq!(crate::vops::u16_from_le(0x1234u16.to_le_bytes()), 0x1234);
    assert_eq!(crate::vops::i16_to_le(-1234), (-1234i16).to_le_bytes());
    assert_eq!(crate::vops::i16_from_le((-1234i16).to_le_bytes()), -1234);
    assert_eq!(crate::vops::u32_to_le(0xdead_beef), 0xdead_beefu32.to_le_bytes());
    assert_eq!(crate::vops::u32_from_le(0xdead_beefu32.to_le_bytes()), 0xdead_beef);
    assert_eq!(crate::vops::i32_to_le(i32::MIN), i32::MIN.to_le_bytes());
    assert_eq!(crate::vops::i32_from_le(i32::MIN.to_le_bytes()), i32::MIN);
    assert_eq!(crate::vops::u64_to_le(0x0123_4567_89ab_cdef), 0x0123_4567_89ab_cdefu64.to_le_bytes());
    assert_eq!(crate::vops::u64_from_le(0x0123_4567_89ab_cdefu64.to_le_bytes()), 0x0123_4567_89ab_cdef);
    assert_eq!(crate::vops::i64_to_le(i64::MIN), i64::MIN.to_le_bytes());
    assert_eq!(crate::vops::i64_from_le(i64::MIN.to_le_bytes()), i64::MIN);

    assert_eq!(crate::vops::u16_to_be(0x1234), 0x1234u16.to_be_bytes());
    assert_eq!(crate::vops::u16_from_be(0x1234u16.to_be_bytes()), 0x1234);
    assert_eq!(crate::vops::u32_to_be(0xdead_beef), 0xdead_beefu32.to_be_bytes());
    assert_eq!(crate::vops::u32_from_be(0xdead_beefu32.to_be_bytes()), 0xdead_beef);
    assert_eq!(crate::vops::u64_to_be(0x0123_4567_89ab_cdef), 0x0123_4567_89ab_cdefu64.to_be_bytes());
    assert_eq!(crate::vops::u64_from_be(0x0123_4567_89ab_cdefu64.to_be_bytes()), 0x0123_4567_89ab_cdef);
    let ip6: u128 = 0xfe80_0000_0000_0000_5054_00ff_fe12_3456;
    assert_eq!(crate::vops::u128_to_be(ip6), ip6.to_be_bytes());
    assert_eq!(crate::vops::u128_from_be(ip6.to_be_bytes()), ip6);

    let mut dst = [0u8; 4];
    crate::vops::slice_copy(&mut dst, &[7, 8, 9, 10]);
    assert_eq!(dst, [7, 8, 9, 10]);
}

#[test]
fn vfs_fshandle_chardevice_handle_and_vfs_id() {
    struct TestChr {
        id: u64,
        opened: bool,
    }
    impl CharDevice for TestChr {
        fn read(&self, _off: u64, buf: &mut [u8], _nb: bool) -> Result<usize> {
            let tag = if self.opened { b'O' } else { b'N' };
            if !buf.is_empty() { buf[0] = tag; }
            Ok(if buf.is_empty() { 0 } else { 1 })
        }
        fn write(&self, _off: u64, buf: &[u8]) -> Result<usize> { Ok(buf.len()) }
        fn dev_id(&self) -> Option<u64> { Some(self.id) }
    }
    impl CharDeviceNode for TestChr {
        fn open(&self, _flags: u32) -> Result<Option<CharDeviceHandle>> {
            if self.id == 42 {
                Ok(Some(CharDeviceHandle::new(Arc::new(TestChr { id: 99, opened: true }))))
            } else {
                Ok(None)
            }
        }
    }

    let (v, _r) = ns();
    let v2 = v.clone_ns_with_lock(false);
    assert_ne!(v.id(), 0);
    assert_ne!(v.id(), v2.id());

    let node1 = CharDeviceNodeHandle::new(Arc::new(TestChr { id: 42, opened: false }));
    let node2 = CharDeviceNodeHandle::new(Arc::new(TestChr { id: 7, opened: false }));
    v.register_chrdev(mkdev(10, 1), node1);
    v.register_chrdev(mkdev(10, 2), node2);
    let h1 = v.chrdev(mkdev(10, 1)).unwrap().open_dev(0).unwrap();
    let h2 = v.chrdev(mkdev(10, 2)).unwrap().open_dev(0).unwrap();
    assert_eq!(h1.dev_id(), Some(99));
    assert_eq!(h2.dev_id(), Some(7));
    let mut b = [0u8; 1];
    assert_eq!(h1.read(0, &mut b, false), Ok(1));
    assert_eq!(b[0], b'O');
    assert_eq!(h2.read(0, &mut b, false), Ok(1));
    assert_eq!(b[0], b'N');
}

#[test]
fn ext4_buffered_iomap_mount_opts_linux_7_4() {
    let mo = parse_mount_opts("ext4", "buffered_iomap,data=ordered").unwrap();
    assert!(mo.buffered_iomap);
    let mo2 = parse_mount_opts("ext4", "buffered_iomap,nobuffered_iomap,data=journal").unwrap();
    assert!(!mo2.buffered_iomap);
    // Linux 7.4: buffered_iomap is incompatible with data=journal.
    assert_eq!(parse_mount_opts("ext4", "buffered_iomap,data=journal"), Err(EINVAL));
}

#[test]
fn ext4_meta_cache_hits_negatives_and_invalidations() {
    let mut mc = ext4fs::Ext4MetaCache::new();
    assert_eq!(mc.get_dir_entry(2, "missing"), None);
    mc.put_dir_entry(2, "missing", None);
    assert_eq!(mc.get_dir_entry(2, "missing"), Some(None));
    mc.put_dir_entry(2, "missing", Some(42));
    assert_eq!(mc.get_dir_entry(2, "missing"), Some(Some(42)));
    // "." and ".." are never cached.
    mc.put_dir_entry(2, ".", Some(2));
    mc.put_dir_entry(2, "..", Some(2));
    assert_eq!(mc.get_dir_entry(2, "."), None);
    assert_eq!(mc.get_dir_entry(2, ".."), None);
    mc.invalidate_entry(2, "missing");
    assert_eq!(mc.get_dir_entry(2, "missing"), None);

    // Cap rollover clears cleanly without underflow.
    for i in 0..(ext4fs::EXT4_DCACHE_MAX + 10) {
        let nm = format!("f{i}");
        mc.put_dir_entry(99, &nm, Some(i as u32));
    }
    mc.put_link(7, "/target/a");
    assert_eq!(mc.get_link(7).as_deref(), Some("/target/a"));
    mc.invalidate_link(7);
    assert_eq!(mc.get_link(7), None);

    // End-to-end Ext4Fs cache coherence through Vfs + walk_same_fs + readlink.
    let (v, r, _fs) = ext4_mounted();
    // Positive hit + repeat fast-path walk
    assert_eq!(v.read_file(r, "/mnt/disk/HELLO").unwrap(), b"hello-from-ext4-on-virtio-blk\n");
    assert_eq!(v.read_file(r, "/mnt/disk/HELLO").unwrap(), b"hello-from-ext4-on-virtio-blk\n");
    // Negative cache then creation invalidation
    assert_eq!(v.resolve(r, "/mnt/disk/created_later", true), Err(ENOENT));
    assert_eq!(v.resolve(r, "/mnt/disk/created_later", true), Err(ENOENT));
    v.write_file(r, "/mnt/disk/created_later", b"abc").unwrap();
    assert_eq!(v.read_file(r, "/mnt/disk/created_later").unwrap(), b"abc");
    // Symlink readlink cache + unlink invalidation
    v.symlink(r, "HELLO", "/mnt/disk/hlink").unwrap();
    assert_eq!(v.readlink(r, "/mnt/disk/hlink").unwrap(), "HELLO");
    assert_eq!(v.readlink(r, "/mnt/disk/hlink").unwrap(), "HELLO");
    v.unlink(r, "/mnt/disk/hlink").unwrap();
    assert_eq!(v.readlink(r, "/mnt/disk/hlink"), Err(ENOENT));
    // Rename invalidation (old disappears, overwritten target reflects new content)
    v.write_file(r, "/mnt/disk/overwrite_me", b"old").unwrap();
    assert_eq!(v.read_file(r, "/mnt/disk/overwrite_me").unwrap(), b"old");
    v.rename(r, "/mnt/disk/created_later", "/mnt/disk/overwrite_me").unwrap();
    assert_eq!(v.resolve(r, "/mnt/disk/created_later", true), Err(ENOENT));
    assert_eq!(v.read_file(r, "/mnt/disk/overwrite_me").unwrap(), b"abc");
    // Mkdir + rmdir invalidation
    v.mkdir(r, "/mnt/disk/subd", 0o755).unwrap();
    v.write_file(r, "/mnt/disk/subd/item", b"1").unwrap();
    assert_eq!(v.read_file(r, "/mnt/disk/subd/item").unwrap(), b"1");
    v.unlink(r, "/mnt/disk/subd/item").unwrap();
    v.rmdir(r, "/mnt/disk/subd").unwrap();
    assert_eq!(v.resolve(r, "/mnt/disk/subd", true), Err(ENOENT));
}

#[test]
fn ext4fs_rename_over_open_inode_preserves_until_release() {
    let (v, r, _fs) = ext4_mounted();
    let payload = vec![0x5au8; 50_000];
    v.write_file(r, "/mnt/disk/open_target.art", &payload).unwrap();
    v.write_file(r, "/mnt/disk/open_repl.art", b"replacement").unwrap();

    let loc = v.resolve(r, "/mnt/disk/open_target.art", true).unwrap();
    let f = v.fs(loc);
    let before = f.statfs().bfree;
    f.open_ref(loc.ino);

    // Atomic rename over the open victim must keep the unlinked inode alive and readable.
    v.rename(r, "/mnt/disk/open_repl.art", "/mnt/disk/open_target.art").unwrap();
    let st = f.getattr(loc.ino).unwrap();
    assert_eq!(st.nlink, 0);
    assert_eq!(st.size, payload.len() as u64);
    assert_eq!(f.statfs().bfree, before);
    let mut got = vec![0u8; payload.len()];
    assert_eq!(f.read(loc.ino, 0, &mut got).unwrap(), payload.len());
    assert_eq!(got, payload);
    assert_eq!(v.read_file(r, "/mnt/disk/open_target.art").unwrap(), b"replacement");

    // Releasing the last open reference must then evict the orphan inode and free its blocks.
    f.release(loc.ino);
    assert!(f.statfs().bfree > before + 40);
    assert_eq!(f.getattr(loc.ino).unwrap().size, 0);
}

#[test]
fn clone_ns_with_lock_blocks_clearing_locked_mount_flags() {
    let (v, r) = ns();
    v.mkdir(r, "/sub", 0o755).unwrap();
    let sub = v.resolve_mountpoint(r, "/sub", true).unwrap();
    v.mount_with_flags_locked(
        sub,
        FsHandle::new(Arc::new(RamFs::new("tmpfs"))),
        "tmpfs",
        MNT_RDONLY | MNT_NOSUID | MNT_NODEV | MNT_NOEXEC,
        0,
    ).unwrap();

    // Unprivileged userns clone locks inherited mount flags.
    let v_locked = v.clone_ns_with_lock(true);
    let r2 = v_locked.root();
    let sub2 = v_locked.resolve_mountpoint(r2, "/sub", true).unwrap();

    // Attempting to clear MNT_RDONLY/MNT_NOSUID/MNT_NODEV/MNT_NOEXEC via remount_flags or modify_mount_flags must fail EPERM.
    assert_eq!(v_locked.remount_flags(sub2, 0), Err(EPERM));
    assert_eq!(v_locked.remount_flags(sub2, MNT_RDONLY | MNT_NOSUID | MNT_NOEXEC), Err(EPERM));
    assert_eq!(v_locked.modify_mount_flags(sub2, 0, 0x04u64, false), Err(EPERM));
    assert_eq!(v_locked.modify_mount_flags(sub2, 0, 0x02u64, true), Err(EPERM));

    // Adding an extra restriction (or keeping all locked flags intact) remains allowed.
    let kept = MNT_RDONLY | MNT_NOSUID | MNT_NODEV | MNT_NOEXEC;
    assert_eq!(v_locked.remount_flags(sub2, kept | MNT_NOATIME), Ok(()));
    assert_eq!(v_locked.modify_mount_flags(sub2, 0x80u64, 0, false), Ok(()));
}


/// A ".." step of a RESOLVE_BENEATH / RESOLVE_IN_ROOT lookup fails with EAGAIN
/// while a rename runs or after one ran during the lookup (Linux handle_dots,
/// rename_lock): a directory renamed out of the scope mid-walk would otherwise
/// let ".." climb above the scope (kselftest openat2/rename_attack_test).
#[test]
fn a7_scoped_dotdot_eagain_while_rename_in_flight() {
    use crate::runtime::{RENAME_GEN, RENAME_IN_FLIGHT};
    let (v, r) = ns();
    v.mkdir(r, "/scope", 0o755).unwrap();
    v.mkdir(r, "/scope/a", 0o755).unwrap();
    v.mkdir(r, "/scope/b", 0o755).unwrap();
    let scope = v.resolve(r, "/scope", true).unwrap();
    let b = v.resolve(r, "/scope/b", true).unwrap();
    // Other tests rename concurrently: a clean lookup may see EAGAIN, as userspace may.
    let mut ok = None;
    for _ in 0..64 {
        match v.resolve_with_path_ex(scope, scope, "a/../b", true, 0x08) {
            Err(e) if e == EAGAIN => continue,
            other => { ok = Some(other); break; }
        }
    }
    assert_eq!(ok.unwrap().unwrap().0, b);
    let _ = RENAME_IN_FLIGHT.fetch_add(1);
    let beneath = v.resolve_with_path_ex(scope, scope, "a/../b", true, 0x08);
    let in_root = v.resolve_with_path_ex(scope, scope, "a/../b", true, 0x10);
    let unscoped = v.resolve_with_path_ex(scope, scope, "a/../b", true, 0);
    let no_dotdot = v.resolve_with_path_ex(scope, scope, "b", true, 0x08);
    let _ = RENAME_IN_FLIGHT.fetch_sub(1);
    assert_eq!(beneath.map(|x| x.0), Err(EAGAIN));
    assert_eq!(in_root.map(|x| x.0), Err(EAGAIN));
    assert_eq!(unscoped.unwrap().0, b);
    assert_eq!(no_dotdot.unwrap().0, b);
    // A rename completes the generation bump before it leaves the in-flight count.
    let g0 = RENAME_GEN.load();
    v.rename(r, "/scope/a", "/scope/c").unwrap();
    assert!(RENAME_GEN.load() > g0);
}

#[test]
fn m3_vfs_rename_cycle_mountpoint_ebusy_and_openat2_magic_escape() {
    let (v, r) = ns();
    v.mkdir(r, "/p", 0o755).unwrap();
    v.mkdir(r, "/p/c", 0o755).unwrap();
    v.mkdir(r, "/p/c/gc", 0o755).unwrap();
    assert_eq!(v.rename(r, "/p", "/p/c/gc/sub"), Err(EINVAL));
    assert_eq!(v.rename_exchange(r, "/p", "/p/c/gc"), Err(EINVAL));

    // Active mountpoint must reject rmdir and rename with EBUSY.
    v.mkdir(r, "/mp", 0o755).unwrap();
    let mp = v.resolve_mountpoint(r, "/mp", true).unwrap();
    v.mount_with_flags_locked(
        mp,
        FsHandle::new(Arc::new(RamFs::new("tmpfs"))),
        "tmpfs",
        0,
        0,
    ).unwrap();
    assert_eq!(v.rmdir(r, "/mp"), Err(EBUSY));
    assert_eq!(v.rename(r, "/mp", "/mp_moved"), Err(EBUSY));

    // RESOLVE_BENEATH / RESOLVE_IN_ROOT must block escaping via a proc-style magic link.
    struct TestMagicFs { loc: Loc, path: String }
    impl FileSystem for TestMagicFs {
        fn name(&self) -> &'static str { "magicfd" }
        fn root(&self) -> Ino { 1 }
        fn lookup(&self, dir: Ino, name: &str) -> Result<Ino> {
            match (dir, name) { (1, ".") | (1, "..") => Ok(1), (1, "escape") => Ok(2), _ => Err(ENOENT) }
        }
        fn getattr(&self, ino: Ino) -> Result<Attr> {
            match ino {
                1 => Ok(Attr { ino: 1, mode: S_IFDIR | 0o555, nlink: 2, blksize: 1024, ..Default::default() }),
                2 => Ok(Attr { ino: 2, mode: S_IFLNK | 0o777, nlink: 1, blksize: 1024, ..Default::default() }),
                _ => Err(ENOENT),
            }
        }
        fn read(&self, _: Ino, _: u64, _: &mut [u8]) -> Result<usize> { Err(EINVAL) }
        fn write(&self, _: Ino, _: u64, _: &[u8]) -> Result<usize> { Err(EINVAL) }
        fn readdir(&self, _: Ino) -> Result<Vec<DirEntry>> { Ok(Vec::new()) }
        fn magic(&self, ino: Ino) -> Option<Magic> {
            (ino == 2).then(|| Magic::LocPath(self.loc, self.path.clone()))
        }
        fn readlink(&self, ino: Ino) -> Result<String> {
            (ino == 2).then(|| self.path.clone()).ok_or(EINVAL)
        }
        fn create(&self, _: Ino, _: &str, _: u32, _: u32) -> Result<Ino> { Err(EACCES) }
        fn mkdir(&self, _: Ino, _: &str, _: u32) -> Result<Ino> { Err(EACCES) }
        fn unlink(&self, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn rmdir(&self, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn rename(&self, _: Ino, _: &str, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn symlink(&self, _: Ino, _: &str, _: &str) -> Result<Ino> { Err(EACCES) }
        fn link(&self, _: Ino, _: Ino, _: &str) -> Result<()> { Err(EACCES) }
        fn setattr(&self, _: Ino, _: &SetAttr) -> Result<()> { Err(EACCES) }
    }
    let sub = v.resolve(r, "/p", true).unwrap();
    v.mkdir(r, "/p/magic", 0o755).unwrap();
    let mag_dir = v.resolve(r, "/p/magic", true).unwrap();
    v.mount(mag_dir, FsHandle::new(Arc::new(TestMagicFs { loc: r, path: "/".into() })), "magicfd").unwrap();
    assert_eq!(v.resolve_with_path_ex(sub, sub, "magic/escape", true, 0).unwrap().0, r);
    assert_eq!(v.resolve_with_path_ex(sub, sub, "magic/escape", true, 0x08), Err(EXDEV));
    assert_eq!(v.resolve_with_path_ex(sub, sub, "magic/escape", true, 0x10), Err(EXDEV));
}

/// follow_dotdot(): `..` from a removed directory still open reaches its old
/// parent, removed too, which the child holds until it goes (ramfs
/// retire_dir()); other names in a dead directory are ENOENT.
#[test]
fn ramfs_removed_dir_holds_its_parent() {
    let fs = RamFs::new("tmpfs");
    let root = fs.root();
    let a = fs.mkdir(root, "a", 0o755).unwrap();
    let b = fs.mkdir(a, "b", 0o755).unwrap();
    fs.open_ref(b);
    fs.rmdir(a, "b").unwrap();
    fs.rmdir(root, "a").unwrap();
    assert_eq!(fs.lookup(b, ".."), Ok(a));
    assert_eq!(fs.lookup(b, "."), Ok(b));
    assert_eq!(fs.lookup(b, "x"), Err(ENOENT));
    assert_eq!(fs.getattr(a).unwrap().nlink, 0);
    fs.release(b);
    assert_eq!(fs.getattr(b).err(), Some(ENOENT));
    assert_eq!(fs.getattr(a).err(), Some(ENOENT));
    // a directory removed with nothing open goes at once, and frees no parent
    let c = fs.mkdir(root, "c", 0o755).unwrap();
    fs.rmdir(root, "c").unwrap();
    assert_eq!(fs.getattr(c).err(), Some(ENOENT));
    assert_eq!(fs.getattr(root).unwrap().nlink, 2);
}

/// pick_link()'s touch_atime(): FsOp::LinkFollowed moves a link's atime by
/// the relatime rule, without a ctime change; MNT_NOATIME leaves it.
#[test]
fn ramfs_link_followed_updates_atime_only() {
    let fs = RamFs::with_clock("tmpfs", || 5000u64);
    let root = fs.root();
    let l = fs.symlink(root, "l", "/t").unwrap();
    fs.setattr(l, &SetAttr { mode: None, uid: None, gid: None, size: None, atime: Some(1000), mtime: Some(1000) }).unwrap();
    let before = fs.getattr(l).unwrap();
    fs.fs_ctl(l, FsOp::LinkFollowed { mnt_flags: MNT_NOATIME }).unwrap();
    assert_eq!(fs.getattr(l).unwrap().atime, 1000);
    fs.fs_ctl(l, FsOp::LinkFollowed { mnt_flags: MNT_RELATIME }).unwrap();
    let after = fs.getattr(l).unwrap();
    assert_eq!(after.atime, 5000);
    assert_eq!(after.ctime, before.ctime);
    assert!(ramfs::atime_update_due(1000, 1000, 1000, 5000, MNT_RELATIME));
    assert!(!ramfs::atime_update_due(4000, 1000, 1000, 5000, MNT_RELATIME));
    assert!(ramfs::atime_update_due(4000, 1000, 1000, 5000, 0));
    assert!(!ramfs::atime_update_due(5000, 1000, 1000, 5000, 0));
}

#[test]
fn pidfs_mount_reports_the_pidfd_dev() {
    // pidfd_bind_mount: fstat of a mount of a pidfd and of the pidfd agree on
    // st_dev (stat_of_file() puts pidfds on PIDFS_MNT).
    struct TestPidFs;
    impl FileSystem for TestPidFs {
        fn name(&self) -> &'static str { "pidfs" }
        fn root(&self) -> Ino { 77 }
        fn getattr(&self, ino: Ino) -> Result<Attr> {
            if ino == 77 { Ok(Attr { ino, mode: 0o700, nlink: 1, blksize: 4096, ..Default::default() }) } else { Err(ENOENT) }
        }
        fn read(&self, _: Ino, _: u64, _: &mut [u8]) -> Result<usize> { Err(EINVAL) }
        fn write(&self, _: Ino, _: u64, _: &[u8]) -> Result<usize> { Err(EINVAL) }
    }
    let v = Vfs::new(FsHandle::new(Arc::new(RamFs::new("rootfs"))));
    assert_eq!(v.mount_dev(Loc { mnt: PIDFS_MNT, ino: 77 }), PIDFS_DEV);
    let m = v.mount_detached(FsHandle::new(Arc::new(TestPidFs)), 77, "pidfs", false);
    assert_eq!(v.mount_dev(m), PIDFS_DEV);
    let c = v.clone_detached(m);
    assert_eq!(v.mount_dev(c), PIDFS_DEV);
    let other = v.mount_detached(FsHandle::new(Arc::new(RamFs::new("ramfs"))), 1, "none", false);
    assert_ne!(v.mount_dev(other), PIDFS_DEV);
}

#[test]
fn paged_vec_keeps_order_across_blocks() {
    use crate::vops::{btree_keys_in_range_u64, PagedVec, PAGED_VEC_BLOCK};
    let n = PAGED_VEC_BLOCK * 3 + 7;
    let mut v: PagedVec<u64> = PagedVec::new();
    assert!(v.is_empty() && v.get(0).is_none());
    for i in 0..n { v.push(i as u64 * 3); }
    assert_eq!(v.len(), n);
    for i in 0..n { assert_eq!(v.get(i), Some(&(i as u64 * 3))); }
    assert!(v.get(n).is_none());
    // the blocks hold every entry once
    let mut seen: Vec<u64> = Vec::new();
    let mut b = 0;
    while let Some(blk) = v.block(b) { seen.extend(blk.iter()); b += 1; }
    assert_eq!(seen, (0..n as u64).map(|i| i * 3).collect::<Vec<_>>());
    let mut left = n;
    while let Some(blk) = v.pop_block() { left -= blk.len(); assert_eq!(v.len(), left); }
    assert_eq!(left, 0);
    v.push(1);
    v.clear();
    assert!(v.is_empty() && v.block(0).is_none());

    let m: alloc::collections::BTreeMap<u64, ()> = (0..1000u64).map(|k| (k * 4096, ())).collect();
    btree_keys_in_range_u64(&m, 4096, 4096 * 900, &mut v);
    assert_eq!((v.len(), v.get(0), v.get(898)), (899, Some(&4096), Some(&(4096 * 899))));
}
