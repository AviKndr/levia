use crate::{elf, locks, module, overlayfs};

#[test]
fn test_overlayfs_whiteout_and_precedence() {
    assert!(overlayfs::is_whiteout_attr(vfs::S_IFCHR, 0));
    assert!(!overlayfs::is_whiteout_attr(vfs::S_IFREG, 0));
    assert!(overlayfs::is_whiteout_name(b".wh.foo"));
    assert!(overlayfs::is_opaque_whiteout_name(b".wh..wh..opq"));
    assert_eq!(overlayfs::whiteout_target_bounds(b".wh.foo"), Some((4, 7)));

    let res = overlayfs::resolve_layer_precedence(
        overlayfs::LayerSlot::Absent,
        false,
        true,
        &[overlayfs::LayerSlot::Whiteout, overlayfs::LayerSlot::Present(7)],
    );
    assert_eq!(res, overlayfs::ResolveOutcome::NotFound);

    let lower = overlayfs::resolve_layer_precedence(
        overlayfs::LayerSlot::Absent,
        false,
        false,
        &[overlayfs::LayerSlot::Absent, overlayfs::LayerSlot::Present(42)],
    );
    assert_eq!(lower, overlayfs::ResolveOutcome::FromLower(1, 42));
}

#[test]
fn test_locks_overlap_split_and_deadlock() {
    assert!(locks::ranges_overlap(10, 20, 20, 30));
    assert!(!locks::ranges_overlap(10, 19, 20, 30));
    assert!(locks::lock_types_compatible(locks::F_RDLCK, locks::F_RDLCK));
    assert!(!locks::lock_types_compatible(locks::F_RDLCK, locks::F_WRLCK));

    let mut list = alloc::vec::Vec::new();
    locks::apply_owner_range(&mut list, locks::LockOwner::Posix(100), locks::F_WRLCK, 0, 99, 100);
    assert_eq!(list.len(), 1);
    locks::apply_owner_range(&mut list, locks::LockOwner::Posix(100), locks::F_UNLCK, 20, 49, 100);
    assert_eq!(list.len(), 2);
    assert_eq!((list[0].start, list[0].end), (0, 19));
    assert_eq!((list[1].start, list[1].end), (50, 99));

    let mut edges = alloc::vec![(1, 2), (2, 3)];
    assert!(!locks::update_wait_edges(&mut edges, 3, &[1]));
    assert!(locks::update_wait_edges(&mut edges, 3, &[4]));
}

#[test]
fn test_elf64_and_module_vermagic() {
    let mut ehdr = [0u8; elf::EHDR64_SIZE];
    ehdr[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
    ehdr[4] = elf::ELFCLASS64;
    ehdr[5] = elf::ELFDATA2LSB;
    ehdr[6] = 1;
    ehdr[16..18].copy_from_slice(&elf::ET_EXEC.to_le_bytes());
    ehdr[18..20].copy_from_slice(&elf::EM_AARCH64.to_le_bytes());
    ehdr[52..54].copy_from_slice(&(elf::EHDR64_SIZE as u16).to_le_bytes());
    ehdr[54..56].copy_from_slice(&56u16.to_le_bytes());
    ehdr[56..58].copy_from_slice(&2u16.to_le_bytes());
    let parsed = elf::parse_elf64_header(&ehdr).unwrap();
    assert_eq!(parsed.e_type, elf::ET_EXEC);
    assert_eq!(parsed.e_phnum, 2);

    let mut lc = module::ModuleLifecycle::new_coming();
    assert_eq!(lc.state_name(), "Loading");
    assert!(lc.transition_live());
    assert_eq!(lc.state_name(), "Live");
    assert!(lc.try_get());
    assert!(!lc.try_unload());
    assert!(lc.try_put());
    assert!(lc.try_unload());

    assert!(module::vermagic_matches(
        b"vermagic=7.2.3-gdf4372f-rust SMP preempt mod_unload aarch64",
        b"7.2.3-g01f892a",
        b"7.2.3-gdf4372f-rust",
    ));
}

struct FailOnWriteFs {
    inner: vfs::ramfs::RamFs,
    fail_err: core::sync::atomic::AtomicI32,
}

impl FailOnWriteFs {
    fn new(err: i32) -> Self {
        Self {
            inner: vfs::ramfs::RamFs::new("tmpfs"),
            fail_err: core::sync::atomic::AtomicI32::new(err),
        }
    }
}

impl vfs::FileSystem for FailOnWriteFs {
    fn name(&self) -> &'static str { self.inner.name() }
    fn sb_id(&self) -> usize { self.inner.sb_id() }
    fn root(&self) -> vfs::Ino { self.inner.root() }
    fn lookup(&self, dir: vfs::Ino, name: &str) -> vfs::Result<vfs::Ino> { self.inner.lookup(dir, name) }
    fn getattr(&self, ino: vfs::Ino) -> vfs::Result<vfs::Attr> { self.inner.getattr(ino) }
    fn read(&self, ino: vfs::Ino, off: u64, buf: &mut [u8]) -> vfs::Result<usize> { self.inner.read(ino, off, buf) }
    fn write(&self, ino: vfs::Ino, off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let e = self.fail_err.load(core::sync::atomic::Ordering::Acquire);
        if e != 0 { return Err(e); }
        self.inner.write(ino, off, buf)
    }
    fn readdir(&self, dir: vfs::Ino) -> vfs::Result<alloc::vec::Vec<vfs::DirEntry>> { self.inner.readdir(dir) }
    fn create(&self, dir: vfs::Ino, name: &str, mode: u32, rdev: u32) -> vfs::Result<vfs::Ino> { self.inner.create(dir, name, mode, rdev) }
    fn mkdir(&self, dir: vfs::Ino, name: &str, mode: u32) -> vfs::Result<vfs::Ino> { self.inner.mkdir(dir, name, mode) }
    fn unlink(&self, dir: vfs::Ino, name: &str) -> vfs::Result<()> { self.inner.unlink(dir, name) }
    fn rmdir(&self, dir: vfs::Ino, name: &str) -> vfs::Result<()> { self.inner.rmdir(dir, name) }
    fn rename(&self, odir: vfs::Ino, oname: &str, ndir: vfs::Ino, nname: &str) -> vfs::Result<()> { self.inner.rename(odir, oname, ndir, nname) }
    fn symlink(&self, dir: vfs::Ino, name: &str, target: &str) -> vfs::Result<vfs::Ino> { self.inner.symlink(dir, name, target) }
    fn readlink(&self, ino: vfs::Ino) -> vfs::Result<alloc::string::String> { self.inner.readlink(ino) }
    fn link(&self, ino: vfs::Ino, dir: vfs::Ino, name: &str) -> vfs::Result<()> { self.inner.link(ino, dir, name) }
    fn setattr(&self, ino: vfs::Ino, a: &vfs::SetAttr) -> vfs::Result<()> { self.inner.setattr(ino, a) }
    fn fallocate(&self, ino: vfs::Ino, mode: u32, off: u64, len: u64) -> vfs::Result<()> { self.inner.fallocate(ino, mode, off, len) }
    fn fs_ctl(&self, ino: vfs::Ino, op: vfs::FsOp<'_>) -> vfs::Result<vfs::FsOpReply> { self.inner.fs_ctl(ino, op) }
}

#[test]
fn test_overlayfs_mount_opts_validation() {
    let root = alloc::sync::Arc::new(vfs::ramfs::RamFs::new("rootfs"));
    let v = vfs::Vfs::new(vfs::FsHandle::new(root));
    let r = v.root();
    v.mkdir(r, "/low", 0o755).unwrap();
    v.mkdir(r, "/up", 0o755).unwrap();
    v.mkdir(r, "/work", 0o755).unwrap();

    assert_eq!(overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/up").err(), Some(vfs::errno::EINVAL));
    assert_eq!(overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/up,workdir=/up").err(), Some(vfs::errno::EINVAL));
    assert_eq!(overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/up,workdir=/work,badopt=1").err(), Some(vfs::errno::EINVAL));
    assert_eq!(overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/up,workdir=/work,xino=nope").err(), Some(vfs::errno::EINVAL));
    assert!(overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/up,workdir=/work,redirect_dir=on,index=off,metacopy=off,xino=auto,volatile").is_ok());
}

#[test]
fn test_overlayfs_atomic_copyup_and_rollback() {
    use vfs::FileSystem;
    let root = alloc::sync::Arc::new(vfs::ramfs::RamFs::new("rootfs"));
    let v = vfs::Vfs::new(vfs::FsHandle::new(root));
    let r = v.root();
    v.mkdir(r, "/low", 0o755).unwrap();
    v.mkdir(r, "/upfs", 0o755).unwrap();
    let up_fs = alloc::sync::Arc::new(FailOnWriteFs::new(vfs::errno::ENOSPC));
    v.mount(v.resolve(r, "/upfs", true).unwrap(), vfs::FsHandle::new(up_fs.clone()), "tmpfs").unwrap();
    v.mkdir(r, "/upfs/up", 0o755).unwrap();
    v.mkdir(r, "/upfs/work", 0o755).unwrap();
    v.write_file(r, "/low/item", b"lower-payload").unwrap();

    let low_loc = v.resolve(r, "/low/item", true).unwrap();
    let low_fs = v.fs(low_loc);
    low_fs.fs_ctl(low_loc.ino, vfs::FsOp::SetAttrExt(vfs::SetAttrExt {
        base: vfs::SetAttr { mode: Some(0o640), uid: Some(1234), gid: Some(5678), atime: Some(11), mtime: Some(22), ..Default::default() },
        atime_ns: Some(111),
        mtime_ns: Some(222),
    })).unwrap();
    low_fs.fs_ctl(low_loc.ino, vfs::FsOp::SetXattr { name: "user.keep", val: b"ok", flags: 0 }).unwrap();
    low_fs.fs_ctl(low_loc.ino, vfs::FsOp::SetXattr { name: "trusted.overlay.secret", val: b"hide", flags: 0 }).unwrap();

    let ovl = overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/upfs/up,workdir=/upfs/work").unwrap();
    let ino = ovl.lookup(ovl.root(), "item").unwrap();

    // Failing write during copy-up must return ENOSPC and leave BOTH upperdir and workdir clean.
    assert_eq!(ovl.write(ino, 0, b"boom"), Err(vfs::errno::ENOSPC));
    let up_dir_ino = v.resolve(r, "/upfs/up", true).unwrap().ino;
    let work_dir_ino = v.resolve(r, "/upfs/work", true).unwrap().ino;
    assert_eq!(up_fs.readdir(up_dir_ino).unwrap().len(), 2);
    assert_eq!(up_fs.readdir(work_dir_ino).unwrap().len(), 2);

    // Once upper accepts writes, atomic copy-up via xattr preserves content + metadata (including nsec) + user xattrs.
    up_fs.fail_err.store(0, core::sync::atomic::Ordering::Release);
    ovl.fs_ctl(ino, vfs::FsOp::SetXattr { name: "user.added", val: b"1", flags: 0 }).unwrap();
    assert_eq!(up_fs.readdir(work_dir_ino).unwrap().len(), 2);
    match ovl.fs_ctl(ino, vfs::FsOp::GetAttrExt).unwrap() {
        vfs::FsOpReply::Attr(ae) => {
            assert_eq!((ae.attr.uid, ae.attr.gid, ae.attr.mode & 0o777), (1234, 5678, 0o640));
            assert_eq!((ae.atime_ns, ae.mtime_ns), (111, 222));
        }
        _ => panic!("expected AttrExt"),
    }

    assert_eq!(ovl.write(ino, 0, b"UPPER").unwrap(), 5);
    assert_eq!(up_fs.readdir(work_dir_ino).unwrap().len(), 2);

    let mut out = [0u8; 32];
    let n = ovl.read(ino, 0, &mut out).unwrap();
    assert_eq!(&out[..n], b"UPPER-payload");
    assert_eq!(ovl.fs_ctl(ino, vfs::FsOp::GetXattr("user.keep")).unwrap(), vfs::FsOpReply::Bytes(b"ok".to_vec()));
    assert_eq!(ovl.fs_ctl(ino, vfs::FsOp::GetXattr("trusted.overlay.secret")), Err(vfs::errno::ENODATA));
    assert_eq!(ovl.fs_ctl(ino, vfs::FsOp::ListXattr).unwrap(), vfs::FsOpReply::Names(alloc::vec!["user.added".into(), "user.keep".into()]));
    assert_eq!(ovl.fs_ctl(ino, vfs::FsOp::SetXattr { name: "trusted.overlay.x", val: b"y", flags: 0 }), Err(vfs::errno::EPERM));
    ovl.fs_ctl(ino, vfs::FsOp::FsyncFile(true)).unwrap();
    ovl.fs_ctl(ino, vfs::FsOp::FlushFile(0)).unwrap();
    ovl.fs_ctl(ino, vfs::FsOp::Fallocate { mode: 0, off: 0, len: 64 }).unwrap();
    assert_eq!(ovl.getattr(ino).unwrap().size, 64);
}

#[test]
fn test_overlayfs_dir_rename_preserves_lower_children_and_opaque() {
    let root = alloc::sync::Arc::new(vfs::ramfs::RamFs::new("rootfs"));
    let v = vfs::Vfs::new(vfs::FsHandle::new(root));
    let r = v.root();
    v.mkdir(r, "/low", 0o755).unwrap();
    v.mkdir(r, "/low/dir", 0o755).unwrap();
    v.mkdir(r, "/low/dir/sub", 0o755).unwrap();
    v.write_file(r, "/low/dir/top.txt", b"top-lower").unwrap();
    v.write_file(r, "/low/dir/gone.txt", b"gone").unwrap();
    v.write_file(r, "/low/dir/sub/deep.txt", b"deep-lower").unwrap();
    v.mkdir(r, "/up", 0o755).unwrap();
    v.mkdir(r, "/work", 0o755).unwrap();

    let ovl = overlayfs::mount_overlay(&v, r, "lowerdir=/low,upperdir=/up,workdir=/work").unwrap();
    v.mkdir(r, "/mnt", 0o755).unwrap();
    v.mount(v.resolve(r, "/mnt", true).unwrap(), vfs::FsHandle::new(ovl.clone()), "overlay").unwrap();

    // Unlink lower child in dir (whiteout) and add upper file in subdir before rename.
    v.unlink(r, "/mnt/dir/gone.txt").unwrap();
    v.write_file(r, "/mnt/dir/sub/up.txt", b"upper-added").unwrap();

    // Rename merged dir to /mnt/moved.
    v.rename(r, "/mnt/dir", "/mnt/moved").unwrap();

    assert_eq!(v.resolve(r, "/mnt/dir", true), Err(vfs::errno::ENOENT));
    assert_eq!(v.resolve(r, "/mnt/moved/gone.txt", true), Err(vfs::errno::ENOENT));
    assert_eq!(v.read_file(r, "/mnt/moved/top.txt").unwrap(), b"top-lower");
    assert_eq!(v.read_file(r, "/mnt/moved/sub/deep.txt").unwrap(), b"deep-lower");
    assert_eq!(v.read_file(r, "/mnt/moved/sub/up.txt").unwrap(), b"upper-added");

    // Verify trusted.overlay.opaque="y" persisted in upperdir on /up/moved.
    let up_moved = v.resolve(r, "/up/moved", true).unwrap();
    assert_eq!(
        v.fs(up_moved).fs_ctl(up_moved.ino, vfs::FsOp::GetXattr("trusted.overlay.opaque")).unwrap(),
        vfs::FsOpReply::Bytes(b"y".to_vec())
    );
    // Recreating /mnt/dir must NOT resurrect /low/dir children.
    v.mkdir(r, "/mnt/dir", 0o755).unwrap();
    assert_eq!(v.resolve(r, "/mnt/dir/top.txt", true), Err(vfs::errno::ENOENT));
    // And rmdir on merged dir containing whiteouts succeeds cleanly.
    v.unlink(r, "/mnt/moved/top.txt").unwrap();
    v.unlink(r, "/mnt/moved/sub/deep.txt").unwrap();
    v.unlink(r, "/mnt/moved/sub/up.txt").unwrap();
    v.rmdir(r, "/mnt/moved/sub").unwrap();
    v.rmdir(r, "/mnt/moved").unwrap();
}

#[test]
fn test_file_locks_split_coalesce_conflict_and_edeadlk() {
    use locks::{FileLocks, LockOwner};

    let mut fl = FileLocks::new();
    let p1 = LockOwner::Posix(101);
    let p2 = LockOwner::Posix(102);
    let ofd1 = LockOwner::Ofd(0x1000);

    // Split + partial unlock + adjacent coalesce + upgrade/downgrade for one owner.
    assert_eq!(fl.setlk(p1, locks::F_WRLCK, 0, 99, 101), Ok(()));
    fl.unlock(p1, 20, 49, 101);
    assert_eq!(fl.ranges.len(), 2);
    assert_eq!((fl.ranges[0].start, fl.ranges[0].end, fl.ranges[0].ltype), (0, 19, locks::F_WRLCK));
    assert_eq!((fl.ranges[1].start, fl.ranges[1].end, fl.ranges[1].ltype), (50, 99, locks::F_WRLCK));

    // Filling the gap with the same lock type coalesces [0,19] + [20,49] + [50,99] -> [0,99].
    assert_eq!(fl.setlk(p1, locks::F_WRLCK, 20, 49, 101), Ok(()));
    assert_eq!(fl.ranges.len(), 1);
    assert_eq!((fl.ranges[0].start, fl.ranges[0].end, fl.ranges[0].ltype), (0, 99, locks::F_WRLCK));

    // Downgrading [20,49] to F_RDLCK splits cleanly into 3 non-overlapping segments without coalescing unlike types.
    assert_eq!(fl.setlk(p1, locks::F_RDLCK, 20, 49, 101), Ok(()));
    assert_eq!(fl.ranges.len(), 3);
    assert_eq!((fl.ranges[0].start, fl.ranges[0].end, fl.ranges[0].ltype), (0, 19, locks::F_WRLCK));
    assert_eq!((fl.ranges[1].start, fl.ranges[1].end, fl.ranges[1].ltype), (20, 49, locks::F_RDLCK));
    assert_eq!((fl.ranges[2].start, fl.ranges[2].end, fl.ranges[2].ltype), (50, 99, locks::F_WRLCK));

    // p2 sees WRLCK conflict at [0, 19], no conflict at [20, 49] for F_RDLCK, WRLCK conflict at [20, 49] for F_WRLCK.
    let c = fl.getlk(p2, locks::F_RDLCK, 0, 25).expect("expected WRLCK conflict");
    assert!(c.owner == p1);
    assert_eq!((c.ltype, c.start, c.end), (locks::F_WRLCK, 0, 19));
    assert!(fl.getlk(p2, locks::F_RDLCK, 20, 49).is_none());
    assert!(fl.getlk(p2, locks::F_WRLCK, 20, 49).is_some());

    // Compatible shared read lock succeeds and rejects conflicting exclusive attempt without mutating state.
    assert_eq!(fl.setlk(p2, locks::F_RDLCK, 20, 49, 102), Ok(()));
    let gen_before = fl.gen;
    let err_blockers = fl.setlk(ofd1, locks::F_WRLCK, 25, 35, -1).unwrap_err();
    assert_eq!(fl.gen, gen_before);
    assert_eq!(err_blockers, alloc::vec![101, 102]);
    // OFD read lock is rejected by p1's [0,19] WRLCK, even if POSIX pid differs, and OFD conflicts with POSIX too.
    assert_eq!(fl.setlk(ofd1, locks::F_RDLCK, 10, 25, -1).unwrap_err(), alloc::vec![101]);
    assert_eq!(fl.setlk(ofd1, locks::F_WRLCK, 200, 250, -1), Ok(()));
    let same_pid_posix = LockOwner::Posix(999);
    assert!(fl.getlk(same_pid_posix, locks::F_RDLCK, 210, 220).is_some());

    // release_owner only removes p1, leaving p2 and ofd1 intact.
    assert!(fl.release_owner(p1));
    assert!(!fl.release_owner(p1));
    assert!(fl.getlk(p2, locks::F_WRLCK, 0, 19).is_none());
    assert!(fl.getlk(p1, locks::F_WRLCK, 20, 49).is_some());

    // BSD flock shared/exclusive/upgrade/release_file behavior.
    assert!(fl.flock_try_lock(1, false));
    assert!(fl.flock_try_lock(2, false));
    assert!(!fl.flock_try_lock(3, true));
    assert!(!fl.flock_try_lock(1, true));
    assert!(fl.flock_unlock(2));
    assert!(fl.flock_try_lock(1, true)); // sole holder can upgrade shared -> exclusive
    assert!(!fl.flock_try_lock(4, false));
    assert!(fl.release_file(1)); // clears both flock(1) and locks held by LockOwner::Ofd(1)
    assert!(fl.flock_try_lock(4, true));
    assert!(fl.release_file(0x1000));
    assert!(fl.getlk(same_pid_posix, locks::F_WRLCK, 200, 250).is_none());

    // Wait-for graph deadlock (EDEADLK) edge cases: self-loop, multi-hop cycle, clear_wait_edges, multi-blocker rollback.
    let mut edges = alloc::vec::Vec::new();
    assert!(!locks::update_wait_edges(&mut edges, 10, &[10])); // self-loop -> cycle
    assert!(edges.is_empty());
    assert!(locks::update_wait_edges(&mut edges, 10, &[20]));
    assert!(locks::update_wait_edges(&mut edges, 20, &[30]));
    assert!(locks::update_wait_edges(&mut edges, 30, &[40]));
    assert!(!locks::update_wait_edges(&mut edges, 40, &[50, 10])); // 40 -> 10 -> 20 -> 30 -> 40 cycle!
    assert_eq!(edges.len(), 3); // unchanged on rejection
    assert!(locks::update_wait_edges(&mut edges, 40, &[50])); // safe edge accepted
    assert_eq!(edges.len(), 4);
    locks::clear_wait_edges(&mut edges, 20); // breaks 10 -> 20 -> 30 -> 40 -> 50 path
    assert!(locks::update_wait_edges(&mut edges, 50, &[10])); // no longer cyclic!

    // Range resolution edge cases.
    assert_eq!(locks::resolve_range_from_base(10, -5, 3), Ok((5, 7)));
    assert_eq!(locks::resolve_range_from_base(10, 0, -5), Ok((5, 9)));
    assert_eq!(locks::resolve_range_from_base(10, 0, 0), Ok((10, i64::MAX)));
    assert_eq!(locks::resolve_range_from_base(10, -20, 5), Err(vfs::errno::EINVAL));
    assert_eq!(locks::resolve_range_from_base(i64::MAX, 1, 1), Err(vfs::errno::EOVERFLOW));
    assert_eq!(locks::range_to_flock_len(10, i64::MAX), 0);
    assert_eq!(locks::range_to_flock_len(10, 19), 10);
}

#[test]
fn test_track8d_module_relocs_params_wx_and_lifecycle() {
    // Section classification for W^X page mapping.
    assert!(matches!(
        module::classify_mod_section(module::SHF_ALLOC | module::SHF_EXECINSTR),
        module::ModSecKind::Text
    ));
    assert!(matches!(
        module::classify_mod_section(module::SHF_ALLOC),
        module::ModSecKind::Rodata
    ));
    assert!(matches!(
        module::classify_mod_section(module::SHF_ALLOC | module::SHF_WRITE),
        module::ModSecKind::Data
    ));

    // AArch64 relocation encoders.
    assert_eq!(module::encode_abs16(0x1234), Some(0x1234));
    assert_eq!(module::encode_abs16(0x1_0000), None);
    assert_eq!(module::encode_prel16(0x1000, 0x1010), Some(0xfff0u16));
    assert_eq!(module::lo12_shift(module::R_AARCH64_LDST64_ABS_LO12_NC), Some(3));
    let ldst = module::encode_lo12_nc(0xf940_0000, 0x1238, 3);
    assert_eq!((ldst >> 10) & 0xfff, 0x238 >> 3);

    let movz = module::encode_movw_uabs(0xd280_0000, 0xabcd_1234, 16, true).unwrap();
    assert_eq!((movz >> 5) & 0xffff, 0xabcd);
    assert_eq!(module::encode_movw_uabs(0xd280_0000, 0x1_0000, 0, true), None);
    assert!(module::encode_movw_sabs(0x9280_0000, (-16i64) as u64, 0).is_some());
    assert!(module::encode_movw_prel(0xd280_0000, 0x1000, 0x1004, 0, true, true).is_some());

    let adrp = module::encode_adrp_pg_hi21_nc(0x9000_0000, 0x4000_3100, 0x4000_0000);
    assert_eq!(adrp & !( (3 << 29) | (0x7_ffff << 5) ), 0x9000_0000);
    assert_eq!(((adrp >> 29) & 3) | (((adrp >> 5) & 0x7_ffff) << 2), 3);
    assert!(module::encode_adr_prel_lo21(0x1000_0000, 0x1020, 0x1000).is_some());
    assert!(module::encode_tstbr14(0x3600_0000, 0x1000 + 32764, 0x1000).is_some());
    assert_eq!(module::encode_tstbr14(0x3600_0000, 0x1000 + 32768, 0x1000), None);
    assert!(module::encode_condbr19(0x5400_0000, 0x1000 + 64, 0x1000).is_some());
    assert_eq!(module::encode_condbr19(0x5400_0000, 0x1002, 0x1000), None);
    assert!(module::encode_branch26(0x9400_0000, 0x1100, 0x1000).is_some());

    // uargs & param parsing.
    let args = b"beta=55 foo=\"bar baz\" enabled";
    let (k1, v1, p1) = module::parse_uargs_next(args, 0).unwrap();
    assert_eq!(&args[k1.0..k1.1], b"beta");
    let v1 = v1.unwrap();
    assert_eq!(&args[v1.0..v1.1], b"55");
    assert_eq!(module::parse_param_u64(&args[v1.0..v1.1]), Some(55));
    assert_eq!(module::parse_param_i64(b"-12"), Some(-12));
    let (k2, v2, p2) = module::parse_uargs_next(args, p1).unwrap();
    assert_eq!(&args[k2.0..k2.1], b"foo");
    let v2 = v2.unwrap();
    assert_eq!(&args[v2.0..v2.1], b"bar baz");
    let (k3, v3, _) = module::parse_uargs_next(args, p2).unwrap();
    assert_eq!(&args[k3.0..k3.1], b"enabled");
    assert!(v3.is_none());
    assert_eq!(module::parse_param_bool(b"Y"), Some(true));
    assert_eq!(module::parse_param_bool(b"off"), Some(false));

    // D3 built-in whitelist, vermagic, and lifecycle refcounts.
    assert!(module::is_d3_builtin_mod_name(b"tunnel4"));
    assert!(module::is_d3_builtin_mod_name(b"sit"));
    assert!(!module::is_d3_builtin_mod_name(b"totally_unknown_mod"));
    assert!(module::vermagic_matches(
        b"vermagic=6.12.0-avos SMP preempt mod_unload aarch64",
        b"6.12.0-avos",
        b"6.12.0",
    ));

    let mut lc = module::ModuleLifecycle::new_coming();
    assert!(!lc.try_get());
    assert!(lc.transition_live());
    assert!(lc.try_get());
    assert!(!lc.try_unload()); // refcnt == 1 blocks unload
    assert!(lc.try_put());
    assert!(lc.try_unload());
    assert!(!lc.try_get()); // going rejects new refs
}

#[allow(dead_code)]
fn push_u16_le(v: &mut Vec<u8>, x: u16) {
    v.extend_from_slice(&x.to_le_bytes());
}

#[allow(dead_code)]
fn push_u32_le(v: &mut Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_le_bytes());
}

fn push_u32_be(v: &mut Vec<u8>, x: u32) {
    v.extend_from_slice(&x.to_be_bytes());
}

#[allow(dead_code)]
fn push_u64_be(v: &mut Vec<u8>, x: u64) {
    v.extend_from_slice(&x.to_be_bytes());
}

#[test]
fn kexec_core_hdr_segments_fdt_and_vmcore() {
    use crate::kexec_core::*;
    let mut hdr = vec![0u8; 64];
    hdr[8..16].copy_from_slice(&0x20_0000u64.to_le_bytes());
    hdr[16..24].copy_from_slice(&0x0100_0000u64.to_le_bytes());
    hdr[24..32].copy_from_slice(&0xau64.to_le_bytes());
    hdr[56..60].copy_from_slice(b"ARM\x64");
    let parsed = parse_arm64_image_hdr(&hdr).unwrap();
    assert_eq!(parsed.text_offset, 0x20_0000);
    assert_eq!(parsed.image_size, 0x0100_0000);

    hdr[56] = 0;
    assert!(parse_arm64_image_hdr(&hdr).is_err());

    let segs_ok = [
        KexecSeg { buf_len: 4096, mem_pa: 0x4020_0000, memsz: 0x20_0000 },
        KexecSeg { buf_len: 1024, mem_pa: 0x4400_0000, memsz: 0x10_0000 },
    ];
    assert!(validate_kexec_segments(&segs_ok, 0x4000_0000, 0x8000_0000).is_ok());

    let segs_overlap = [
        KexecSeg { buf_len: 4096, mem_pa: 0x4020_0000, memsz: 0x20_0000 },
        KexecSeg { buf_len: 4096, mem_pa: 0x4030_0000, memsz: 0x10_0000 },
    ];
    assert!(validate_kexec_segments(&segs_overlap, 0x4000_0000, 0x8000_0000).is_err());

    // Build minimal FDT v17 with root -> chosen(bootargs="old") -> memory
    let mut fdt_struct = Vec::new();
    push_u32_be(&mut fdt_struct, FDT_BEGIN_NODE);
    fdt_struct.extend_from_slice(&[0u8; 4]); // "" + pad
    push_u32_be(&mut fdt_struct, FDT_BEGIN_NODE);
    fdt_struct.extend_from_slice(b"chosen\0\0");
    push_u32_be(&mut fdt_struct, FDT_PROP);
    push_u32_be(&mut fdt_struct, 4); // "old\0"
    push_u32_be(&mut fdt_struct, 0); // nameoff 0 -> "bootargs"
    fdt_struct.extend_from_slice(b"old\0");
    push_u32_be(&mut fdt_struct, FDT_END_NODE);
    push_u32_be(&mut fdt_struct, FDT_END_NODE);
    push_u32_be(&mut fdt_struct, FDT_END);
    let fdt_strings = b"bootargs\0".to_vec();
    let rsv = vec![0u8; 16];
    let total = 40 + rsv.len() + fdt_struct.len() + fdt_strings.len();
    let mut dtb = Vec::new();
    push_u32_be(&mut dtb, FDT_MAGIC_BE);
    push_u32_be(&mut dtb, total as u32);
    push_u32_be(&mut dtb, (40 + rsv.len()) as u32);
    push_u32_be(&mut dtb, (40 + rsv.len() + fdt_struct.len()) as u32);
    push_u32_be(&mut dtb, 40);
    push_u32_be(&mut dtb, 17);
    push_u32_be(&mut dtb, 16);
    push_u32_be(&mut dtb, 0);
    push_u32_be(&mut dtb, fdt_strings.len() as u32);
    push_u32_be(&mut dtb, fdt_struct.len() as u32);
    dtb.extend_from_slice(&rsv);
    dtb.extend_from_slice(&fdt_struct);
    dtb.extend_from_slice(&fdt_strings);

    let patched = patch_fdt_chosen(&dtb, Some(b"console=ttyAMA0"), Some(0x5000_0000), Some(0x5010_0000)).unwrap();
    assert_eq!(u32::from_be_bytes([patched[0], patched[1], patched[2], patched[3]]), FDT_MAGIC_BE);
    assert_eq!(u32::from_be_bytes([patched[4], patched[5], patched[6], patched[7]]) as usize, patched.len());
    assert!(patched.windows(b"console=ttyAMA0\0".len()).any(|w| w == b"console=ttyAMA0\0"));

    let vmcore = build_vmcore_elf64(0x4000_0000, 0x4000_0000);
    assert_eq!(&vmcore[0..4], b"\x7fELF");
    assert_eq!(u16::from_le_bytes([vmcore[16], vmcore[17]]), ET_CORE_64);
    assert_eq!(u16::from_le_bytes([vmcore[18], vmcore[19]]), EM_AARCH64_CORE);
}

struct MemErofsReader {
    data: Vec<u8>,
}

impl crate::erofs::ErofsReader for MemErofsReader {
    fn read_at(&self, off: u64, out: &mut [u8]) -> Result<usize, i32> {
        let start = off as usize;
        if start >= self.data.len() {
            return Ok(0);
        }
        let n = core::cmp::min(out.len(), self.data.len() - start);
        out[..n].copy_from_slice(&self.data[start..start + n]);
        Ok(n)
    }

    fn size(&self) -> u64 {
        self.data.len() as u64
    }
}

#[test]
fn verity_merkle_and_tamper_detection() {
    let mut payload = vec![0u8; 8192];
    for i in 0..payload.len() {
        payload[i] = (i.wrapping_mul(131) ^ (i >> 8)) as u8;
    }
    let (root, leaves) = crate::verity::fsverity_compute_merkle_sha256(&payload, 4096, b"").unwrap();
    assert_eq!(leaves.len(), 2);
    let (desc, digest) = crate::verity::fsverity_build_descriptor_and_digest(8192, 12, root, b"");
    assert_eq!(desc[0], 1);
    assert_eq!(desc[1], 1);
    assert_eq!(desc[2], 12);
    assert_eq!(digest, crate::module::sha256_digest(&desc));
    assert!(crate::verity::fsverity_verify_block(&payload[0..4096], &leaves[0], 4096, b""));
    let mut bad = payload[0..4096].to_vec();
    bad[17] ^= 0x01;
    assert!(!crate::verity::fsverity_verify_block(&bad, &leaves[0], 4096, b""));

    let salt = crate::verity::parse_hex_bytes(b"deadbeef").unwrap();
    let dm_h = crate::verity::dm_verity_hash_block(1, &salt, &payload[0..4096]);
    assert!(crate::verity::dm_verity_verify_block(1, &salt, &payload[0..4096], &dm_h));
    assert!(!crate::verity::dm_verity_verify_block(1, &salt, &bad, &dm_h));

    let lvls = crate::verity::dm_verity_level_offsets(200, 0, 4096).unwrap();
    assert_eq!(lvls.len(), 2);
    assert_eq!(lvls[1], (0, 1));
    assert_eq!(lvls[0], (1, 2));
}

#[test]
fn erofs_mount_lz4_dir_and_xattr() {
    use vfs::FileSystem;
    // Test pure-Rust LZ4 decompressor with EROFS leading zero-padding
    let mut lz4_pkt = vec![0x00u8; 4]; // leading zero padding
    lz4_pkt.push(0x32); // literal len 3, match len+4 = 6 (total 9 bytes)
    lz4_pkt.extend_from_slice(b"ABC");
    lz4_pkt.extend_from_slice(&3u16.to_le_bytes()); // offset 3 (repeat "ABCABC...")
    let mut decomp = vec![0u8; 9];
    let n = crate::erofs::erofs_lz4_decompress(&lz4_pkt, &mut decomp, 9, true).unwrap();
    assert_eq!(n, 9);
    assert_eq!(&decomp, b"ABCABCABC");

    // Synthetic minimal EROFS image: block size 4096, meta_blkaddr=0, root_nid=36 (off 1152)
    let mut img = vec![0u8; 16384];
    img[1024..1028].copy_from_slice(&(crate::erofs::EROFS_SUPER_MAGIC as u32).to_le_bytes());
    img[1024 + 12] = 12; // blkszbits=12 (4096)
    img[1024 + 14..1024 + 16].copy_from_slice(&36u16.to_le_bytes()); // root_nid = 36
    img[1024 + 36..1024 + 40].copy_from_slice(&4u32.to_le_bytes()); // blocks = 4

    // Root dir inode at nid 36 (off 1152): FLAT_PLAIN (layout 0), raw_blkaddr = 1 (off 4096)
    let r_off = 36 * 32;
    img[r_off..r_off + 2].copy_from_slice(&0u16.to_le_bytes());
    img[r_off + 4..r_off + 6].copy_from_slice(&((vfs::S_IFDIR | 0o755) as u16).to_le_bytes());
    img[r_off + 6..r_off + 8].copy_from_slice(&2u16.to_le_bytes());
    img[r_off + 8..r_off + 12].copy_from_slice(&64u32.to_le_bytes());
    img[r_off + 16..r_off + 20].copy_from_slice(&1u32.to_le_bytes()); // blk 1

    // File inode at nid 40 (off 1280): FLAT_PLAIN (layout 0), raw_blkaddr = 2 (off 8192)
    let f_off = 40 * 32;
    img[f_off..f_off + 2].copy_from_slice(&0u16.to_le_bytes());
    img[f_off + 2..f_off + 4].copy_from_slice(&5u16.to_le_bytes()); // xattr_icount=5 => 12 + 4*4 = 28B
    img[f_off + 4..f_off + 6].copy_from_slice(&((vfs::S_IFREG | 0o644) as u16).to_le_bytes());
    img[f_off + 6..f_off + 8].copy_from_slice(&1u16.to_le_bytes());
    img[f_off + 8..f_off + 12].copy_from_slice(&11u32.to_le_bytes());
    img[f_off + 16..f_off + 20].copy_from_slice(&2u32.to_le_bytes()); // blk 2
    // Inline xattr at f_off + 32: 12B ibody_header + entry user.avos="ok"
    let x_off = f_off + 32;
    img[x_off + 12] = 4; // e_name_len = 4 ("avos")
    img[x_off + 13] = 1; // e_name_index = 1 ("user.")
    img[x_off + 14..x_off + 16].copy_from_slice(&2u16.to_le_bytes()); // e_value_size = 2
    img[x_off + 16..x_off + 20].copy_from_slice(b"avos");
    img[x_off + 20..x_off + 22].copy_from_slice(b"ok");

    // Root dir block at blk 1 (off 4096): 3 dirents (".", "..", "hello")
    let d0 = 4096usize;
    img[d0..d0 + 8].copy_from_slice(&36u64.to_le_bytes());
    img[d0 + 8..d0 + 10].copy_from_slice(&36u16.to_le_bytes());
    img[d0 + 10] = 2; // DIR
    img[d0 + 12..d0 + 20].copy_from_slice(&36u64.to_le_bytes());
    img[d0 + 20..d0 + 22].copy_from_slice(&37u16.to_le_bytes());
    img[d0 + 22] = 2; // DIR
    img[d0 + 24..d0 + 32].copy_from_slice(&40u64.to_le_bytes());
    img[d0 + 32..d0 + 34].copy_from_slice(&39u16.to_le_bytes());
    img[d0 + 34] = 1; // REG
    img[d0 + 36] = b'.';
    img[d0 + 37] = b'.';
    img[d0 + 38] = b'.';
    img[d0 + 39..d0 + 44].copy_from_slice(b"hello");

    // File payload at blk 2 (off 8192)
    img[8192..8203].copy_from_slice(b"HELLO_EROFS");

    let fs = crate::erofs::ErofsFs::mount(alloc::sync::Arc::new(MemErofsReader { data: img })).unwrap();
    let ino = fs.lookup(fs.root(), "hello").unwrap();
    assert_eq!(fs.lookup(fs.root(), "hello").unwrap(), ino);
    let mut rbuf = [0u8; 16];
    let rn = fs.read(ino, 0, &mut rbuf).unwrap();
    assert_eq!(&rbuf[..rn], b"HELLO_EROFS");
    let xv = fs.fs_ctl(ino, vfs::FsOp::GetXattr("user.avos")).unwrap();
    assert_eq!(xv, vfs::FsOpReply::Bytes(b"ok".to_vec()));
    let xv2 = fs.fs_ctl(ino, vfs::FsOp::GetXattr("user.avos")).unwrap();
    assert_eq!(xv2, vfs::FsOpReply::Bytes(b"ok".to_vec()));

    // Verify m_off >= 8 chunked LZ4 match copy path (repeated 12-byte pattern)
    let mut long_lz4 = vec![0xC0u8]; // lit_len = 12, match_len = 0 + 4 => then let's make longer
    long_lz4.extend_from_slice(b"ABCDEFGHIJKL");
    long_lz4.extend_from_slice(&12u16.to_le_bytes()); // offset 12, match 4 (or extended)
    let mut lout = vec![0u8; 16];
    let ln = crate::erofs::erofs_lz4_decompress(&long_lz4, &mut lout, 16, false).unwrap();
    assert_eq!(ln, 16);
    assert_eq!(&lout, b"ABCDEFGHIJKLABCD");

    let mut long2 = vec![0xCFu8]; // lit_len = 12, match_len base = 15 + 4 + ext
    long2.extend_from_slice(b"0123456789AB");
    long2.extend_from_slice(&12u16.to_le_bytes()); // offset 12 >= 8
    long2.push(5); // total match = 19 + 5 = 24
    let mut lout2 = vec![0u8; 36];
    let ln2 = crate::erofs::erofs_lz4_decompress(&long2, &mut lout2, 36, false).unwrap();
    assert_eq!(ln2, 36);
    assert_eq!(&lout2, b"0123456789AB0123456789AB0123456789AB");
}

#[test]
fn erofs_compacted_big_pcluster_lz4_spillover() {
    use vfs::FileSystem;
    // Build a minimal EROFS image with:
    // - feature_incompat = ZERO_PADDING (0x1)
    // - compressed file (FLAT_COMPRESSION = 3) with 8-byte-aligned z_erofs_map_header
    //   and advise = COMPACTED_2B | BIG_PCLUSTER_1 | BIG_PCLUSTER_2 (0x7),
    //   spanning a 2-block big pcluster starting at blk 2 (8192 bytes output)
    //   followed by a 1-block plain tail at blk 4 (100 bytes).
    let bsz = 4096usize;
    let mut img = vec![0u8; 6 * bsz];
    img[1024..1028].copy_from_slice(&(crate::erofs::EROFS_SUPER_MAGIC as u32).to_le_bytes());
    img[1024 + 12] = 12; // 4096
    img[1024 + 14..1024 + 16].copy_from_slice(&36u16.to_le_bytes());
    img[1024 + 36..1024 + 40].copy_from_slice(&6u32.to_le_bytes());
    img[1024 + 80..1024 + 84].copy_from_slice(&1u32.to_le_bytes()); // ZERO_PADDING

    // Root dir at nid 36 (off 1152), data at blk 1
    let r_off = 36 * 32;
    img[r_off..r_off + 2].copy_from_slice(&0u16.to_le_bytes());
    img[r_off + 4..r_off + 6].copy_from_slice(&((vfs::S_IFDIR | 0o755) as u16).to_le_bytes());
    img[r_off + 6..r_off + 8].copy_from_slice(&2u16.to_le_bytes());
    img[r_off + 8..r_off + 12].copy_from_slice(&64u32.to_le_bytes());
    img[r_off + 16..r_off + 20].copy_from_slice(&1u32.to_le_bytes());
    let d0 = bsz;
    img[d0..d0 + 8].copy_from_slice(&36u64.to_le_bytes());
    img[d0 + 8..d0 + 10].copy_from_slice(&36u16.to_le_bytes());
    img[d0 + 10] = 2;
    img[d0 + 12..d0 + 20].copy_from_slice(&36u64.to_le_bytes());
    img[d0 + 20..d0 + 22].copy_from_slice(&37u16.to_le_bytes());
    img[d0 + 22] = 2;
    img[d0 + 24..d0 + 32].copy_from_slice(&40u64.to_le_bytes());
    img[d0 + 32..d0 + 34].copy_from_slice(&39u16.to_le_bytes());
    img[d0 + 34] = 1;
    img[d0 + 36] = b'.';
    img[d0 + 37] = b'.';
    img[d0 + 38] = b'.';
    img[d0 + 39..d0 + 42].copy_from_slice(b"big");

    // Compressed file inode at nid 40 (off 1280): compact (is_ext=0), datalayout=3 (FLAT_COMPRESSION)
    // size = 8292 (3 lclusters: lcn0 HEAD1 blk=2, lcn1 NONHEAD CBLKCNT=2, lcn2 PLAIN blk=4)
    let f_off = 40 * 32; // 1280
    let fmt: u16 = 3 << 1;
    img[f_off..f_off + 2].copy_from_slice(&fmt.to_le_bytes());
    img[f_off + 4..f_off + 6].copy_from_slice(&((vfs::S_IFREG | 0o644) as u16).to_le_bytes());
    img[f_off + 6..f_off + 8].copy_from_slice(&1u16.to_le_bytes());
    img[f_off + 8..f_off + 12].copy_from_slice(&8292u32.to_le_bytes());
    // z_erofs_map_header at off 1280 + 32 = 1312 (8-byte aligned)
    let moff = f_off + 32;
    img[moff + 4..moff + 6].copy_from_slice(&0x0007u16.to_le_bytes()); // COMPACTED_2B | BIG_PCLUSTER_1 | BIG_PCLUSTER_2
    // estart = 1320 (mod 32 == 8 -> initial = (32 - 8)/4 = 6 >= n_lc=3 -> two 4B packs)
    let p0 = moff + 8;
    // Pack 0 (lcn 0, 1): lo0 = HEAD1(1)<<12 | 0, lo1 = NONHEAD(2)<<12 | (0x800 | 2), startblk = 2
    img[p0..p0 + 2].copy_from_slice(&((1u16 << 12) | 0u16).to_le_bytes());
    img[p0 + 2..p0 + 4].copy_from_slice(&((2u16 << 12) | 0x802u16).to_le_bytes());
    img[p0 + 4..p0 + 8].copy_from_slice(&2u32.to_le_bytes());
    // Pack 1 (lcn 2): lo0 = PLAIN(0)<<12 | 0, startblk = 4
    let p1 = p0 + 8;
    img[p1..p1 + 2].copy_from_slice(&0u16.to_le_bytes());
    img[p1 + 4..p1 + 8].copy_from_slice(&4u32.to_le_bytes());

    // Build a valid LZ4 stream in blk 2..4 (8192 bytes of 'Z' via 1 literal + 8191 match at offset 1)
    let mut lz4 = vec![0u8; 8]; // zero padding
    lz4.push(0x1f); // lit=1, match_base=15 (+4 = 19)
    lz4.push(b'Z');
    lz4.extend_from_slice(&1u16.to_le_bytes()); // offset 1
    let mut rem_m = 8191usize - 19;
    while rem_m >= 255 {
        lz4.push(255);
        rem_m -= 255;
    }
    lz4.push(rem_m as u8);
    img[2 * bsz..2 * bsz + lz4.len()].copy_from_slice(&lz4);
    // Plain tail at blk 4: 100 bytes of 'T'
    for b in &mut img[4 * bsz..4 * bsz + 100] {
        *b = b'T';
    }

    let fs = crate::erofs::ErofsFs::mount(alloc::sync::Arc::new(MemErofsReader { data: img })).unwrap();
    let ino = fs.lookup(fs.root(), "big").unwrap();
    let mut out = vec![0u8; 8292];
    let n = fs.read(ino, 0, &mut out).unwrap();
    assert_eq!(n, 8292);
    assert!(out[..8192].iter().all(|&c| c == b'Z'));
    assert!(out[8192..].iter().all(|&c| c == b'T'));
}

#[test]
fn m3_overlayfs_verity_require_and_redirect_enforced() {
    use alloc::sync::Arc;
    use vfs::ramfs::RamFs;
    use vfs::{FsHandle, FsOp, Loc, Vfs, S_IFREG};

    let v = Vfs::new(FsHandle::new(Arc::new(RamFs::new("root"))));
    let r = v.root();
    v.mkdir(r, "/meta", 0o755).unwrap();
    v.mkdir(r, "/data", 0o755).unwrap();
    v.mkdir(r, "/up", 0o755).unwrap();
    v.mkdir(r, "/work", 0o755).unwrap();

    // Real data in data_lower
    v.write_file(r, "/data/blob", b"verified-payload").unwrap();
    // Metacopy file in lowerdir redirecting to /blob without verity xattr -> rejected under verity=require
    v.write_file(r, "/meta/f_no_verity", b"").unwrap();
    let l1 = v.resolve(r, "/meta/f_no_verity", true).unwrap();
    v.fs(l1).fs_ctl(l1.ino, FsOp::SetXattr { name: "trusted.overlay.metacopy", val: b"", flags: 0 }).unwrap();
    v.fs(l1).fs_ctl(l1.ino, FsOp::SetXattr { name: "trusted.overlay.redirect", val: b"/blob", flags: 0 }).unwrap();

    // Metacopy file with wrong verity digest -> rejected
    v.write_file(r, "/meta/f_bad_verity", b"").unwrap();
    let l2 = v.resolve(r, "/meta/f_bad_verity", true).unwrap();
    v.fs(l2).fs_ctl(l2.ino, FsOp::SetXattr { name: "trusted.overlay.metacopy", val: b"", flags: 0 }).unwrap();
    v.fs(l2).fs_ctl(l2.ino, FsOp::SetXattr { name: "trusted.overlay.redirect", val: b"/blob", flags: 0 }).unwrap();
    v.fs(l2).fs_ctl(l2.ino, FsOp::SetXattr { name: "trusted.overlay.verity", val: &[0xdeu8; 32], flags: 0 }).unwrap();

    // Metacopy file with valid fsverity Merkle digest -> succeeds
    let (rh, _) = crate::verity::fsverity_compute_merkle_sha256(b"verified-payload", 4096, &[]).unwrap();
    let (_, good_dig) = crate::verity::fsverity_build_descriptor_and_digest(16, 12, rh, &[]);
    v.write_file(r, "/meta/f_ok", b"").unwrap();
    let l3 = v.resolve(r, "/meta/f_ok", true).unwrap();
    v.fs(l3).fs_ctl(l3.ino, FsOp::SetXattr { name: "trusted.overlay.metacopy", val: b"", flags: 0 }).unwrap();
    v.fs(l3).fs_ctl(l3.ino, FsOp::SetXattr { name: "trusted.overlay.redirect", val: b"/blob", flags: 0 }).unwrap();
    v.fs(l3).fs_ctl(l3.ino, FsOp::SetXattr { name: "trusted.overlay.verity", val: &good_dig, flags: 0 }).unwrap();

    let ovl = overlayfs::mount_overlay(&v, r, "lowerdir=/meta::/data,upperdir=/up,workdir=/work,metacopy=on,redirect_dir=on,verity=require").unwrap();
    let ovl_fs: FsHandle = FsHandle::new(ovl);
    let i_no = ovl_fs.lookup(ovl_fs.root(), "f_no_verity").unwrap();
    let i_bad = ovl_fs.lookup(ovl_fs.root(), "f_bad_verity").unwrap();
    let i_ok = ovl_fs.lookup(ovl_fs.root(), "f_ok").unwrap();
    let mut buf = [0u8; 32];
    assert!(ovl_fs.read(i_no, 0, &mut buf).is_err());
    assert!(ovl_fs.read(i_bad, 0, &mut buf).is_err());
    assert!(ovl_fs.write(i_bad, 0, b"z").is_err());
    let n = ovl_fs.read(i_ok, 0, &mut buf).unwrap();
    assert_eq!(&buf[..n], b"verified-payload");
    let _ = (Loc { mnt: 0, ino: 0 }, S_IFREG);
}

#[test]
fn erofs_compacted_legacy_non_big_pcluster_lz4() {
    use vfs::FileSystem;
    // Matches `mkfs.erofs -zlz4` (advise=0x0001 COMPACTED_2B, no BIG_PCLUSTER):
    // startblk at end of pack is (first_blk - 1), so HEAD pre-increments to read blk 1.
    let bsz = 4096usize;
    let mut img = vec![0u8; 3 * bsz];
    img[1024..1028].copy_from_slice(&(crate::erofs::EROFS_SUPER_MAGIC as u32).to_le_bytes());
    img[1024 + 12] = 12;
    img[1024 + 14..1024 + 16].copy_from_slice(&36u16.to_le_bytes());
    img[1024 + 36..1024 + 40].copy_from_slice(&3u32.to_le_bytes());
    img[1024 + 80..1024 + 84].copy_from_slice(&1u32.to_le_bytes()); // ZERO_PADDING

    // Root dir at nid 36 (off 1152), data at blk 1 (2 dirents -> first nameoff = 24)
    let r_off = 36 * 32;
    img[r_off..r_off + 2].copy_from_slice(&0u16.to_le_bytes());
    img[r_off + 4..r_off + 6].copy_from_slice(&((vfs::S_IFDIR | 0o755) as u16).to_le_bytes());
    img[r_off + 6..r_off + 8].copy_from_slice(&2u16.to_le_bytes());
    img[r_off + 8..r_off + 12].copy_from_slice(&28u32.to_le_bytes());
    img[r_off + 16..r_off + 20].copy_from_slice(&1u32.to_le_bytes());
    let d0 = bsz;
    img[d0..d0 + 8].copy_from_slice(&36u64.to_le_bytes());
    img[d0 + 8..d0 + 10].copy_from_slice(&24u16.to_le_bytes());
    img[d0 + 10] = 2;
    img[d0 + 12..d0 + 20].copy_from_slice(&40u64.to_le_bytes());
    img[d0 + 20..d0 + 22].copy_from_slice(&25u16.to_le_bytes());
    img[d0 + 22] = 1;
    img[d0 + 24] = b'.';
    img[d0 + 25..d0 + 28].copy_from_slice(b"leg");

    // Compressed file inode at nid 40 (off 1280): FLAT_COMPRESSION (3), size = 4096 (1 lcluster)
    let f_off = 40 * 32;
    let fmt: u16 = 3 << 1;
    img[f_off..f_off + 2].copy_from_slice(&fmt.to_le_bytes());
    img[f_off + 4..f_off + 6].copy_from_slice(&((vfs::S_IFREG | 0o644) as u16).to_le_bytes());
    img[f_off + 6..f_off + 8].copy_from_slice(&1u16.to_le_bytes());
    img[f_off + 8..f_off + 12].copy_from_slice(&4096u32.to_le_bytes());
    let moff = f_off + 32;
    img[moff + 4..moff + 6].copy_from_slice(&0x0001u16.to_le_bytes()); // COMPACTED_2B only
    // Pack 0 (lcn 0): HEAD1(1)<<12 | 0, startblk = 1 (pre-incremented to blk 2)
    let p0 = moff + 8;
    img[p0..p0 + 2].copy_from_slice(&(1u16 << 12).to_le_bytes());
    img[p0 + 4..p0 + 8].copy_from_slice(&1u32.to_le_bytes());

    let mut lz4 = vec![0u8; 8];
    lz4.push(0x1f);
    lz4.push(b'L');
    lz4.extend_from_slice(&1u16.to_le_bytes());
    let mut rem_m = 4095usize - 19;
    while rem_m >= 255 {
        lz4.push(255);
        rem_m -= 255;
    }
    lz4.push(rem_m as u8);
    img[2 * bsz..2 * bsz + lz4.len()].copy_from_slice(&lz4);

    let fs = crate::erofs::ErofsFs::mount(alloc::sync::Arc::new(MemErofsReader { data: img })).unwrap();
    let ino = fs.lookup(fs.root(), "leg").unwrap();
    let mut out = vec![0u8; 4096];
    let n = fs.read(ino, 0, &mut out).unwrap();
    assert_eq!(n, 4096);
    assert!(out.iter().all(|&c| c == b'L'));
}
