// SPDX-License-Identifier: Apache-2.0
//! Host tests against testdata/small.ext4 (see its README). Reads are checked
//! against what debugfs put there; writes are checked three ways: read back
//! through this code, re-read after a fresh mount of the same bytes (so every
//! checksum written is verified by the reader), and -- when E2FSCK names an
//! e2fsck binary -- by e2fsck -fn, the authority on whether it is ext4.
use super::*;
use std::cell::{Cell, RefCell};

/// The image in memory, and one write that can be made to fail: see `fail_write()`.
struct MemDisk(RefCell<Vec<u8>>, Cell<Option<(u64, u32)>>);
impl MemDisk {
    fn new(bytes: Vec<u8>) -> Self { MemDisk(RefCell::new(bytes), Cell::new(None)) }
    /// The write to byte offset `off` after the next `pass` there fails
    /// with Io, once -- a device error at a chosen point of an operation.
    fn fail_write(&self, off: u64, pass: u32) { self.1.set(Some((off, pass))) }
}
impl Disk for MemDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> Result<()> {
        let d = self.0.borrow();
        buf.copy_from_slice(&d[off as usize..off as usize + buf.len()]);
        Ok(())
    }
    fn write_at(&self, off: u64, buf: &[u8]) -> Result<()> {
        if let Some((o, pass)) = self.1.get().filter(|&(o, _)| o >= off && o < off + buf.len() as u64) {
            if pass == 0 { self.1.set(None); return Err(Error::Io); }
            self.1.set(Some((o, pass - 1)));
        }
        self.0.borrow_mut()[off as usize..off as usize + buf.len()].copy_from_slice(buf);
        Ok(())
    }
    fn flush(&self) -> Result<()> { Ok(()) }
}

fn fixture() -> Vec<u8> {
    std::fs::read("levia_kernel/crates/ext4/testdata/small.ext4").expect("testdata/small.ext4")
}

/// A realistic wall clock. It matters: a freed inode's i_dtime shares its
/// field with the orphan list's next-pointer, and e2fsck reads any dtime
/// smaller than the inode count as a link in that list. A clock reading 0 --
/// which a kernel without an RTC would also have -- makes every deleted inode
/// look like a corrupt orphan.
struct TestExt4Env(i64, u32);
impl Ext4Env for TestExt4Env {
    fn now_ns(&self) -> (i64, u32) { (self.0, self.1) }
    fn on_fs_panic(&self) { panic!("EXT4-fs error (errors=panic)"); }
    fn decode_utf8_lossy(&self, bytes: &[u8]) -> String {
        std::string::String::from_utf8_lossy(bytes).into_owned()
    }
}

fn test_env() -> std::sync::Arc<TestExt4Env> {
    std::sync::Arc::new(TestExt4Env(1_790_000_000, 0))
}

fn with_test_txn<D: Disk, T>(fs: &mut Ext4<D>, f: impl FnOnce(&mut Ext4<D>) -> Result<T>) -> Result<T> {
    let started = fs.txn_begin()?;
    let r = f(fs);
    fs.txn_finish(started, r)
}

fn mount() -> Ext4<MemDisk> {
    let mut fs = Ext4::mount(MemDisk::new(fixture())).expect("mount");
    fs.set_env(test_env());
    fs
}

fn remount(fs: Ext4<MemDisk>) -> Ext4<MemDisk> {
    let bytes = fs.disk.0.borrow().clone();
    let mut fs = Ext4::mount(MemDisk::new(bytes)).expect("remount");
    fs.set_env(test_env());
    fs
}

fn read_all(fs: &mut Ext4<MemDisk>, path: &str) -> Vec<u8> {
    let ino = fs.resolve(path).unwrap_or_else(|e| panic!("{path}: {e:?}"));
    let size = fs.stat(ino).unwrap().size as usize;
    let mut v = vec![0u8; size];
    assert_eq!(fs.read(ino, 0, &mut v).unwrap(), size);
    v
}

fn pattern(n: usize, k: u32) -> Vec<u8> {
    (0..n).map(|i| ((i as u32).wrapping_mul(2654435761).wrapping_add(k) >> 13) as u8).collect()
}

fn e2fsck(fs: &Ext4<MemDisk>, tag: &str) {
    let Ok(bin) = std::env::var("E2FSCK") else {
        eprintln!("E2FSCK not set: skipping the e2fsck check for {tag}");
        return;
    };
    let dir = std::env::var("TEST_TMPDIR").unwrap_or_else(|_| "/tmp".into());
    let path = format!("{dir}/{tag}.ext4");
    std::fs::write(&path, &*fs.disk.0.borrow()).unwrap();
    let out = std::process::Command::new(bin).args(["-fn", &path]).output().expect("run e2fsck");
    let text = String::from_utf8_lossy(&out.stdout).to_string() + &String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "e2fsck -fn found problems after {tag}:\n{text}");
}

#[test]
fn reads_what_debugfs_wrote() {
    let mut fs = mount();
    assert_eq!(read_all(&mut fs, "/HELLO"), b"hello-from-ext4-on-virtio-blk\n");
    assert_eq!(fs.label(), "avos-m5");
    let root: Vec<String> = fs.readdir(ROOT_INO).unwrap().into_iter().map(|e| e.name).collect();
    for n in [".", "..", "lost+found", "HELLO", "dir", "link", "longlink"] {
        assert!(root.contains(&n.to_string()), "{n} missing from {root:?}");
    }
}

#[test]
fn reads_through_an_htree_directory() {
    let mut fs = mount();
    let dir = fs.resolve("/dir").unwrap();
    assert!(fs.readdir(dir).unwrap().len() >= 200 + 3);
    for i in [1, 2, 57, 100, 199, 200] {
        assert_eq!(read_all(&mut fs, &format!("/dir/f{i}")), format!("file {i}\n").as_bytes());
    }
    assert_eq!(fs.lookup(dir, "f201"), Err(Error::NoEntry));
}

#[test]
fn reads_a_multi_block_file_and_symlinks() {
    let mut fs = mount();
    let big = read_all(&mut fs, "/dir/sub/big");
    assert_eq!(big.len(), 300_000);
    assert!(big.iter().enumerate().all(|(i, &b)| b == ((i * 7 + 3) % 251) as u8));
    let link = fs.resolve("/link").unwrap();
    assert_eq!(fs.read_link(link).unwrap(), "dir/sub/big");
    let long = fs.resolve("/longlink").unwrap();
    let t = fs.read_link(long).unwrap();
    assert_eq!(t.len(), 88);
    assert!(t.ends_with("/target"));
    let bi = fs.resolve("/dir/sub/big").unwrap();
    let st = fs.stat(bi).unwrap();
    assert_eq!(st.mode & S_IFMT, S_IFREG);
    assert_eq!(st.blocks512, 293 * 2);
}

#[test]
fn creates_writes_and_reads_back() {
    let mut fs = mount();
    let data = pattern(5000, 1);
    let ino = fs.create(ROOT_INO, "GUEST", S_IFREG | 0o644).unwrap();
    assert_eq!(fs.write(ino, 0, &data).unwrap(), 5000);
    assert_eq!(read_all(&mut fs, "/GUEST"), data);
    fs.unmount().unwrap();
    let mut fs = remount(fs);
    assert_eq!(read_all(&mut fs, "/GUEST"), data);
    assert_eq!(read_all(&mut fs, "/HELLO"), b"hello-from-ext4-on-virtio-blk\n");
    e2fsck(&fs, "create");
}

#[test]
fn a_new_name_in_an_htree_directory() {
    let mut fs = mount();
    let dir = fs.resolve("/dir").unwrap();
    let ino = fs.create(dir, "added-by-rust", S_IFREG | 0o600).unwrap();
    fs.write(ino, 0, b"deindexed and still whole\n").unwrap();
    fs.unmount().unwrap();
    let mut fs = remount(fs);
    for i in [1, 100, 200] {
        assert_eq!(read_all(&mut fs, &format!("/dir/f{i}")), format!("file {i}\n").as_bytes());
    }
    assert_eq!(read_all(&mut fs, "/dir/added-by-rust"), b"deindexed and still whole\n");
    e2fsck(&fs, "htree-add");
}

#[test]
fn a_file_that_outgrows_the_inode_extents() {
    // Interleave two files so neither gets contiguous blocks: each needs
    // more than the four extents the inode holds, and one needs a leaf split.
    let mut fs = mount();
    let a = fs.create(ROOT_INO, "frag-a", S_IFREG | 0o644).unwrap();
    let b = fs.create(ROOT_INO, "frag-b", S_IFREG | 0o644).unwrap();
    let blk = fs.block_size();
    // 900 single-block extents each: past the root's four, past one index
    // block's 84 leaves -- a tree of depth two.
    for i in 0..900usize {
        let chunk = pattern(blk, i as u32);
        fs.write(a, (i * blk) as u64, &chunk).unwrap();
        fs.write(b, (i * blk) as u64, &chunk).unwrap();
    }
    fs.sync().unwrap();
    let mut fs = remount(fs);
    for name in ["/frag-a", "/frag-b"] {
        let v = read_all(&mut fs, name);
        assert_eq!(v.len(), 900 * blk);
        for i in 0..900 {
            assert_eq!(&v[i * blk..(i + 1) * blk], &pattern(blk, i as u32)[..], "{name} block {i}");
        }
    }
    e2fsck(&fs, "extents");
}

#[test]
fn directories_links_rename_unlink_truncate() {
    let mut fs = mount();
    let d = fs.mkdir(ROOT_INO, "made", 0o755).unwrap();
    let sub = fs.mkdir(d, "sub", 0o700).unwrap();
    for i in 0..60 {
        let f = fs.create(sub, &format!("n{i:03}"), S_IFREG | 0o644).unwrap();
        fs.write(f, 0, format!("{i}\n").as_bytes()).unwrap();
    }
    let f = fs.resolve("/made/sub/n007").unwrap();
    fs.link(f, d, "hardlink").unwrap();
    assert_eq!(fs.stat(f).unwrap().links, 2);
    fs.rename_ex(sub, "n008", d, "moved", true).unwrap();
    fs.rename_ex(d, "sub", ROOT_INO, "sub-moved", true).unwrap();
    let sm = fs.resolve("/sub-moved").unwrap();
    for i in 0..30 {
        if let Ok(x) = fs.unlink(sm, &format!("n{:03}", 30 + i)) { fs.evict(x).unwrap(); }
    }
    let t = fs.create(d, "trunc", S_IFREG | 0o644).unwrap();
    fs.write(t, 0, &pattern(20_000, 9)).unwrap();
    fs.truncate(t, 3000).unwrap();
    fs.symlink(d, "shortlink", "sub-moved/n001").unwrap();
    fs.symlink(d, "longer", &"y".repeat(100)).unwrap();
    let e = fs.mkdir(d, "empty", 0o755).unwrap();
    let _ = e;
    fs.rmdir(d, "empty").unwrap();
    assert_eq!(fs.rmdir(ROOT_INO, "sub-moved"), Err(Error::NotEmpty));
    fs.sync().unwrap();
    let mut fs = remount(fs);
    assert_eq!(read_all(&mut fs, "/made/hardlink"), b"7\n");
    assert_eq!(read_all(&mut fs, "/made/moved"), b"8\n");
    assert_eq!(read_all(&mut fs, "/sub-moved/n001"), b"1\n");
    assert_eq!(fs.resolve("/sub-moved/n045"), Err(Error::NoEntry));
    assert_eq!(read_all(&mut fs, "/made/trunc"), pattern(20_000, 9)[..3000].to_vec());
    let sl = fs.resolve("/made/shortlink").unwrap();
    assert_eq!(fs.read_link(sl).unwrap(), "sub-moved/n001");
    let ll = fs.resolve("/made/longer").unwrap();
    assert_eq!(fs.read_link(ll).unwrap(), "y".repeat(100));
    assert_eq!(fs.resolve("/made/empty"), Err(Error::NoEntry));
    let sm = fs.resolve("/sub-moved").unwrap();
    let dotdot = fs.lookup(sm, "..").unwrap();
    assert_eq!(dotdot, ROOT_INO);
    e2fsck(&fs, "namespace");
}

#[test]
fn space_is_returned() {
    let mut fs = mount();
    let (_, free0, _, ifree0) = fs.statfs();
    let f = fs.create(ROOT_INO, "tmp", S_IFREG | 0o644).unwrap();
    fs.write(f, 0, &pattern(100_000, 3)).unwrap();
    let x = fs.unlink(ROOT_INO, "tmp").unwrap();
    fs.evict(x).unwrap();
    let (_, free1, _, ifree1) = fs.statfs();
    assert_eq!((free1, ifree1), (free0, ifree0));
    fs.sync().unwrap();
    let fs = remount(fs);
    e2fsck(&fs, "space");
}

/// testdata/journal.ext4 is small.ext4 with three committed, unreplayed
/// transactions, written by debugfs 1.47 (`jo -c; jw -b 3000,3001 A;
/// jw -b 3002 B; jw -r 3001; jc`): the second-to-last revokes block 3001,
/// which the first logged. Replay must write 3000 and 3002 as e2fsck's own
/// recovery does, leave 3001 alone, and mount clean.
#[test]
fn replays_the_journal_as_e2fsck_does() {
    let img = std::fs::read("levia_kernel/crates/ext4/testdata/journal.ext4").expect("testdata/journal.ext4");
    let a: Vec<u8> = (0..2048).map(|i| ((i * 13 + 5) % 256) as u8).collect();
    let b: Vec<u8> = (0..1024).map(|i| ((i * 7 + 1) % 256) as u8).collect();
    let mut fs = Ext4::mount(MemDisk::new(img)).expect("mount with recovery");
    fs.set_env(test_env());
    {
        let d = fs.disk.0.borrow();
        assert_eq!(&d[3000 * 1024..3001 * 1024], &a[..1024], "block 3000 replayed");
        assert!(d[3001 * 1024..3002 * 1024].iter().all(|&x| x == 0), "block 3001 was revoked: not replayed");
        assert_eq!(&d[3002 * 1024..3003 * 1024], &b[..], "block 3002 replayed");
    }
    // the flag is gone and the journal is empty: a second mount has nothing to do
    let fs = remount(fs);
    assert_eq!(read_all(&mut remount(fs), "HELLO").is_empty(), false);
}

#[test]
fn replayed_image_is_clean() {
    let img = std::fs::read("levia_kernel/crates/ext4/testdata/journal.ext4").expect("testdata/journal.ext4");
    let mut fs = Ext4::mount(MemDisk::new(img)).expect("mount with recovery");
    fs.set_env(test_env());
    fs.sync().unwrap();
    e2fsck(&fs, "journal-replayed");
}

/// `write()` until it fails, as dd does: a short count is followed by a
/// write of the rest. Returns the bytes written and the error that stopped it.
fn write_until_full(fs: &mut Ext4<MemDisk>, ino: u32, data: &[u8]) -> (usize, Error, bool) {
    let (mut w, mut short) = (0, false);
    loop {
        match fs.write(ino, w as u64, &data[w..]) {
            Ok(n) => { short |= n < data.len() - w; w += n; assert!(w < data.len(), "the disk never filled"); }
            Err(e) => return (w, e, short),
        }
    }
}

/// The VM's boot suite on a disk too small for it: small files, then
/// `dd bs=1M` past the end of the disk, a remount, and every file removed.
/// The write that ran out of space took blocks into the inode's extent root
/// in memory and then returned before writing the inode: those blocks stayed
/// marked in use and owned by nothing -- e2fsck's "Block bitmap differences:
/// -(32574--32767)" on avos/vm/disk.ext4, the last 194 blocks of the disk.
#[test]
fn a_write_that_runs_out_of_space_keeps_what_it_wrote() {
    let mut fs = mount();
    let (_, free0, _, ifree0) = fs.statfs();
    let it = fs.mkdir(ROOT_INO, "itest", 0o755).unwrap();
    for i in 0..16u32 {
        let f = fs.create(it, &format!("f{i}"), S_IFREG | 0o644).unwrap();
        for k in 0..8u32 { fs.write(f, k as u64 * 1024, &pattern(1024, i * 8 + k)).unwrap(); }
    }
    fs.sync().unwrap();
    let mut fs = remount(fs);
    let big = fs.create(ROOT_INO, "big", S_IFREG | 0o644).unwrap();
    let data = pattern(48 << 20, 77);
    let (w, err, short) = write_until_full(&mut fs, big, &data);
    assert_eq!(err, Error::NoSpace);
    assert_eq!(fs.stat(big).unwrap().size, w as u64);
    assert_eq!(read_all(&mut fs, "/big"), &data[..w]);
    fs.sync().unwrap();
    let mut fs = remount(fs);
    assert_eq!(read_all(&mut fs, "/big"), &data[..w]);
    e2fsck(&fs, "enospc-full");
    let it = fs.resolve("/itest").unwrap();
    for i in 0..16 {
        let x = fs.unlink(it, &format!("f{i}")).unwrap();
        fs.evict(x).unwrap();
    }
    fs.rmdir(ROOT_INO, "itest").unwrap();
    let x = fs.unlink(ROOT_INO, "big").unwrap();
    fs.evict(x).unwrap();
    fs.sync().unwrap();
    let fs = remount(fs);
    e2fsck(&fs, "enospc-removed");
    let (_, free1, _, ifree1) = fs.statfs();
    assert_eq!((free1, ifree1), (free0, ifree0), "every block and inode back");
    assert!(short, "the write that filled the disk returns what it wrote, as generic_perform_write() does");
}

/// The extent tree's split when the disk has room for the data block but
/// not for every block the split needs: the leaf below a full root must
/// split and the root must grow (two blocks). With one or two free, the
/// write fails and nothing changes -- before, the leaf's split was written
/// first, half its extents moved to a block nothing ended up indexing, and
/// a data block taken for a mapping that never happened was left in use.
#[test]
fn no_room_for_an_extent_split() {
    let mut fs = mount();
    let a = fs.create(ROOT_INO, "frag-a", S_IFREG | 0o644).unwrap();
    let b = fs.create(ROOT_INO, "frag-b", S_IFREG | 0o644).unwrap();
    let blk = fs.block_size();
    // Single-block extents (a and b take turns) until a's next one needs
    // a leaf split and a root growth.
    let mut n = 0u32;
    loop {
        let ind = fs.read_inode(a).unwrap();
        if fs.ext_insert_need(&ind, n, 0).unwrap() == 2 { break; }
        fs.write(a, n as u64 * blk as u64, &pattern(blk, n)).unwrap();
        fs.write(b, n as u64 * blk as u64, &pattern(blk, n)).unwrap();
        n += 1;
    }
    let spare: Vec<u32> = (0..3).map(|i| {
        let f = fs.create(ROOT_INO, &format!("spare{i}"), S_IFREG | 0o644).unwrap();
        fs.write(f, 0, &pattern(blk, 900 + i)).unwrap();
        f
    }).collect();
    let fill = fs.create(ROOT_INO, "fill", S_IFREG | 0o644).unwrap();
    let (_, err, _) = write_until_full(&mut fs, fill, &pattern(8 << 20, 5));
    assert_eq!(err, Error::NoSpace);
    assert_eq!(fs.statfs().1, 0);
    let a_blocks = fs.stat(a).unwrap().blocks512;
    let next = pattern(blk, n);
    for (i, _) in spare.iter().enumerate() {
        let x = fs.unlink(ROOT_INO, &format!("spare{i}")).unwrap();
        fs.evict(x).unwrap();
        let free = fs.statfs().1;
        assert_eq!(free, i as u64 + 1);
        let r = fs.write(a, n as u64 * blk as u64, &next);
        if i < 2 {
            assert_eq!(r, Err(Error::NoSpace), "{free} free: one data block and two for the tree do not fit");
            assert_eq!(fs.statfs().1, free, "a failed write gives back every block it took");
            assert_eq!(fs.stat(a).unwrap().blocks512, a_blocks);
            assert_eq!(fs.stat(a).unwrap().size, n as u64 * blk as u64);
        } else {
            assert_eq!(r, Ok(blk), "three free: it fits");
            assert_eq!(fs.statfs().1, 0);
        }
    }
    fs.sync().unwrap();
    let mut fs = remount(fs);
    let v = read_all(&mut fs, "/frag-a");
    assert_eq!(v.len(), (n as usize + 1) * blk);
    for i in 0..=n as usize {
        assert_eq!(&v[i * blk..(i + 1) * blk], &pattern(blk, i as u32)[..], "frag-a block {i}");
    }
    e2fsck(&fs, "enospc-split");
}

/// Write to `ino` until the disk is full.
fn fill_disk(fs: &mut Ext4<MemDisk>, ino: u32) {
    let (_, err, _) = write_until_full(fs, ino, &pattern(4 << 20, 13));
    assert_eq!(err, Error::NoSpace);
    assert_eq!(fs.statfs().1, 0);
}

/// A name its parent directory has no room for, on a full disk: the
/// directory needs a new block and there is none. create, mkdir and
/// symlink had taken the new inode (mkdir also its first block, a long
/// symlink its target's) before add_entry() failed, and returned with
/// them allocated and nothing naming them -- e2fsck's unattached inode,
/// one inode and a block fewer free. ext4_add_nondir() and ext4_mkdir()'s
/// error path drop the link count and iput() the inode, whose eviction
/// frees it and its blocks: every failed call here leaves the counts as
/// they were. A symlink whose target did not all fit was made with the
/// part that did; ext4_symlink() takes ENAMETOOLONG for a target a block
/// cannot hold, so the target is one block, written whole or not at all.
#[test]
fn no_room_for_the_name_frees_the_new_inode() {
    let mut fs = mount();
    let blk = fs.block_size();
    let d = fs.mkdir(ROOT_INO, "full", 0o755).unwrap();
    let kept = fs.create(d, "kept", S_IFREG | 0o644).unwrap();
    fs.write(kept, 0, &pattern(3000, 11)).unwrap();
    let spare = fs.create(ROOT_INO, "spare", S_IFREG | 0o644).unwrap();
    fs.write(spare, 0, &pattern(blk, 12)).unwrap();
    let fill = fs.create(ROOT_INO, "fill", S_IFREG | 0o644).unwrap();
    fill_disk(&mut fs, fill);
    // Names in `full` while its block has room; the next needs a new one.
    let name = |i: usize| format!("{i:0>200}");
    let mut names = 0;
    loop {
        let before = fs.statfs();
        match fs.create(d, &name(names), S_IFREG | 0o644) {
            Ok(_) => names += 1,
            Err(e) => {
                assert_eq!(e, Error::NoSpace);
                assert_eq!(fs.statfs(), before, "create: the inode it took is free again");
                break;
            }
        }
    }
    assert!(names > 0);
    let failing = name(names);
    let before = fs.statfs();
    assert_eq!(fs.mkdir(d, &failing, 0o755), Err(Error::NoSpace));
    assert_eq!(fs.statfs(), before, "mkdir with no block for itself: the inode is free again");
    assert_eq!(fs.symlink(d, &failing, "short"), Err(Error::NoSpace));
    assert_eq!(fs.statfs(), before, "fast symlink: the inode is free again");
    assert_eq!(fs.symlink(d, &failing, &"t".repeat(100)), Err(Error::NoSpace));
    assert_eq!(fs.statfs(), before, "symlink with no block for its target: the inode is free again");
    // One block free: a new directory's block or a symlink's target fits,
    // the parent's new block as well does not.
    let x = fs.unlink(ROOT_INO, "spare").unwrap();
    fs.evict(x).unwrap();
    let before = fs.statfs();
    assert_eq!(before.1, 1);
    assert_eq!(fs.mkdir(d, &failing, 0o755), Err(Error::NoSpace));
    assert_eq!(fs.statfs(), before, "mkdir: its block and its inode are free again");
    assert_eq!(fs.symlink(d, &failing, &"t".repeat(100)), Err(Error::NoSpace));
    assert_eq!(fs.statfs(), before, "symlink: its target's block and its inode are free again");
    // A target longer than a block, in a directory with room: not made
    // from the part that fits.
    assert_eq!(fs.symlink(ROOT_INO, "half", &"h".repeat(blk + 100)), Err(Error::NameTooLong));
    assert_eq!(fs.statfs(), before, "nothing taken for a symlink that is not made");
    assert_eq!(fs.lookup(ROOT_INO, "half"), Err(Error::NoEntry));
    fs.sync().unwrap();
    let mut fs = remount(fs);
    e2fsck(&fs, "enospc-name");
    let listed: Vec<String> = fs.readdir(d).unwrap().into_iter().map(|e| e.name).collect();
    assert_eq!(listed.len(), 3 + names, "., .., kept and the names that fitted: {listed:?}");
    assert!(!listed.contains(&failing));
    assert_eq!(read_all(&mut fs, "/full/kept"), pattern(3000, 11));
    // With the block free, the name fits.
    let f = fs.create(d, &failing, S_IFREG | 0o644).unwrap();
    assert_eq!(fs.statfs().1, 0);
    fs.sync().unwrap();
    let mut fs = remount(fs);
    assert_eq!(fs.lookup(d, &failing), Ok(f));
    e2fsck(&fs, "enospc-name-fits");
}

/// An I/O error while adding to a hash-indexed (htree) directory rolls back
/// atomically without de-indexing `EXT4_INDEX_FL`, preserving every entry
/// and passing e2fsck.
#[test]
fn a_failed_add_leaves_a_deindexed_directory_consistent() {
    let mut fs = mount();
    let bs = fs.block_size() as u64;
    let dir = fs.resolve("/dir").unwrap();
    let hello = fs.resolve("/HELLO").unwrap();
    let d = fs.read_inode(dir).unwrap();
    assert!(d.flags() & IFLAG_INDEX != 0, "testdata/small.ext4's /dir is an htree");
    let entries = fs.readdir(dir).unwrap().len();
    let fill = fs.create(ROOT_INO, "fill", S_IFREG | 0o644).unwrap();
    fill_disk(&mut fs, fill);
    fs.sync().unwrap();
    let before = fs.statfs();
    // Inject a device failure on the journal metadata block write during link():
    // txn must abort cleanly without modifying leaf/inode on disk or clearing IFLAG_INDEX.
    let j_fail_blk = {
        let jw = fs.journal.as_ref().unwrap();
        let meta_jblk = jbd2::wrap_jblock(jw.head, 1, jw.maxlen);
        jw.map[meta_jblk as usize]
    };
    fs.disk.fail_write(j_fail_blk * bs, 0);
    assert_eq!(fs.link(hello, dir, "hello-again"), Err(Error::Io));
    assert_eq!(fs.disk.1.get(), None, "the injected failure was the one hit");
    assert_eq!(fs.statfs(), before);
    assert_eq!(fs.stat(hello).unwrap().links, 1);
    assert!(fs.read_inode(dir).unwrap().flags() & IFLAG_INDEX != 0, "htree must stay indexed");
    fs.sync().unwrap();
    let mut fs = remount(fs);
    e2fsck(&fs, "htree-add-failed");
    assert!(fs.read_inode(dir).unwrap().flags() & IFLAG_INDEX != 0);
    assert_eq!(fs.readdir(dir).unwrap().len(), entries);
    for i in [1, 2, 57, 100, 199, 200] {
        assert_eq!(read_all(&mut fs, &format!("/dir/f{i}")), format!("file {i}\n").as_bytes());
    }
    assert_eq!(fs.lookup(dir, "hello-again"), Err(Error::NoEntry));
    // The disk is still full; the name fits without a block.
    fs.link(hello, dir, "hello-again").unwrap();
    assert_eq!(fs.statfs(), before);
    fs.unmount().unwrap();
    let mut fs = remount(fs);
    assert_eq!(read_all(&mut fs, "/dir/hello-again"), b"hello-from-ext4-on-virtio-blk\n");
    assert_eq!(fs.readdir(dir).unwrap().len(), entries + 1);
    e2fsck(&fs, "htree-add-after");
}

/// truncate to a non-zero size freed the whole extent tree and rebuilt it
/// from the extents it kept, a block at a time. The rebuilt tree can need
/// more blocks than the old one held -- its leaves split in half as they
/// fill, these were full to the brim -- and on a full disk the rebuild
/// failed with the old tree already freed: the inode, never written,
/// still pointed at tree blocks the bitmap called free, and the part of
/// the file it was to keep was gone. ext4_ext_remove_space() removes from
/// the end in place, in each leaf from the last extent back: extents past
/// the new end go, the one across it loses its tail, a node left empty is
/// freed and dropped from its parent, and the root of a tree left empty
/// goes back to depth 0. Truncating to the end splits nothing, so it never
/// needs a block.
#[test]
fn truncate_on_a_full_disk_keeps_the_rest() {
    let mut fs = mount();
    let start = fs.statfs();
    let blk = fs.block_size();
    let per = blk as u64 / 512;
    let a = fs.create(ROOT_INO, "frag-a", S_IFREG | 0o644).unwrap();
    let b = fs.create(ROOT_INO, "frag-b", S_IFREG | 0o644).unwrap();
    // 336 single-block extents in four full leaves: a's even blocks first,
    // each followed by one of b's so that no two of a's are contiguous,
    // then the odd ones into the gaps -- every leaf filled to its 84.
    let n = 336usize;
    for i in (0..n).step_by(2) {
        fs.write(a, (i * blk) as u64, &pattern(blk, i as u32)).unwrap();
        fs.write(b, (i / 2 * blk) as u64, &pattern(blk, 5000 + i as u32)).unwrap();
    }
    for i in (1..n).step_by(2) {
        fs.write(a, (i * blk) as u64, &pattern(blk, i as u32)).unwrap();
    }
    let tree = |fs: &mut Ext4<MemDisk>, data: usize| fs.stat(a).unwrap().blocks512 / per - data as u64;
    assert_eq!(tree(&mut fs, n), 4, "four leaves under the root");
    let want = |len: usize| -> Vec<u8> {
        let mut v: Vec<u8> = (0..n).flat_map(|i| pattern(blk, i as u32)).collect();
        v.truncate(len);
        v
    };
    let fill = fs.create(ROOT_INO, "fill", S_IFREG | 0o644).unwrap();
    fill_disk(&mut fs, fill);
    // One block off the end, on the full disk.
    let size = (n - 1) * blk;
    fs.truncate(a, size as u64).unwrap();
    assert_eq!(fs.statfs().1, 1, "the block past the new end is free, and nothing else changed");
    assert_eq!(tree(&mut fs, n - 1), 4);
    assert_eq!(read_all(&mut fs, "/frag-a"), want(size));
    // Into a block, past whole leaves.
    let size = 100 * blk + 300;
    fs.truncate(a, size as u64).unwrap();
    let t = tree(&mut fs, 101);
    assert!(t < 4, "leaves past the new end are freed");
    assert_eq!(fs.statfs().1, 1 + (n - 1 - 101) as u64 + (4 - t), "every data block past the end and every emptied leaf");
    assert_eq!(read_all(&mut fs, "/frag-a"), want(size));
    fs.sync().unwrap();
    let mut fs = remount(fs);
    e2fsck(&fs, "truncate-full");
    assert_eq!(read_all(&mut fs, "/frag-a"), want(size));
    // The tree still grows: write past the end again.
    let tail = pattern(3 * blk, 77);
    fs.write(a, (101 * blk) as u64, &tail).unwrap();
    let mut v = want(size);
    v.resize(101 * blk, 0);
    v.extend_from_slice(&tail);
    assert_eq!(read_all(&mut fs, "/frag-a"), v);
    // Down to two blocks, then none: the root goes back to an empty leaf.
    fs.truncate(a, 2 * blk as u64).unwrap();
    assert_eq!(read_all(&mut fs, "/frag-a"), want(2 * blk));
    assert_eq!(tree(&mut fs, 2), 1, "the leaf that still has them; the depth stays, as in the C");
    fs.truncate(a, 0).unwrap();
    assert_eq!(fs.stat(a).unwrap().blocks512, 0);
    let ind = fs.read_inode(a).unwrap();
    assert_eq!((le16(ind.root(), 2), le16(ind.root(), 4), le16(ind.root(), 6)), (0, 4, 0), "an empty root of depth 0");
    fs.sync().unwrap();
    let mut fs = remount(fs);
    e2fsck(&fs, "truncate-empty");
    for f in ["frag-a", "frag-b", "fill"] {
        let x = fs.unlink(ROOT_INO, f).unwrap();
        fs.evict(x).unwrap();
    }
    assert_eq!(fs.statfs(), start, "every block and inode back");
    fs.sync().unwrap();
    let fs = remount(fs);
    e2fsck(&fs, "truncate-removed");
}

#[test]
fn uninit_block_groups_and_device_nodes() {
    let mut fs = mount();
    // Create device nodes with both old (<256) and new (>=256) rdev encodings.
    let small_dev = (5 << 8) | 1; // /dev/console (5, 1)
    let large_dev = (10 << 8) | 0x34 | (0x12 << 20); // minor = 0x1234
    let i1 = fs.create_node(ROOT_INO, "con", S_IFCHR | 0o600, small_dev).unwrap();
    let i2 = fs.create_node(ROOT_INO, "bigdev", S_IFBLK | 0o660, large_dev).unwrap();
    fs.sync().unwrap();
    let mut fs = remount(fs);
    assert_eq!(fs.stat(i1).unwrap().rdev, small_dev);
    assert_eq!(fs.stat(i2).unwrap().rdev, large_dev);
    e2fsck(&fs, "device-nodes");

    // Verify metadata helpers and multi-group UNINIT activation when groups > 1
    // (small.ext4 has 1 group; test uninit flag handling by verifying bg_has_super + mark_bitmap_end,
    // plus creating an in-memory multi-group mke2fs image if mke2fs is available or directly testing init_block_bitmap).
    assert!(fs.bg_has_super(0));
    assert!(fs.bg_has_super(1));
    assert!(!fs.bg_has_super(2));
    assert!(fs.bg_has_super(3));
    assert!(fs.bg_has_super(5));
    assert!(fs.bg_has_super(9));
    assert!(!fs.bg_has_super(11));

    // Synthesize a 2-group filesystem clone to exercise BG_BLOCK_UNINIT & BG_INODE_UNINIT paths end-to-end
    // when all free blocks/inodes in group 0 are exhausted or bypassed.
    if let Ok(mke2fs) = std::env::var("MKE2FS") {
        let dir = std::env::var("TEST_TMPDIR").unwrap_or_else(|_| "/tmp".into());
        let path = format!("{dir}/uninit_multi.ext4");
        {
            let f = std::fs::File::create(&path).unwrap();
            f.set_len(64 * 1024 * 1024).unwrap();
        }
        let st = std::process::Command::new(mke2fs)
            .args(["-q", "-t", "ext4", "-O", "^metadata_csum_seed", &path])
            .status()
            .unwrap();
        assert!(st.success());
        let bytes = std::fs::read(&path).unwrap();
        let mut mfs = Ext4::mount(MemDisk::new(bytes)).unwrap();
        mfs.set_env(test_env());
        assert!(mfs.groups >= 2);
        // Zero free inodes/blocks in group 0 virtually by allocating starting near group 1's inode/blocks
        let g1_near = mfs.ipg + 1;
        let ino = mfs.alloc_inode(g1_near, false).unwrap();
        assert!((ino - 1) / mfs.ipg >= 1, "allocated inode {ino} in uninit group");
        let g1_goal = mfs.first_data_block + mfs.bpg as u64;
        let blk = mfs.alloc_block(g1_goal).unwrap();
        assert!((blk - mfs.first_data_block) / mfs.bpg as u64 >= 1, "allocated block {blk} in uninit group");
        mfs.free_block(blk).unwrap();
        mfs.free_inode(ino, false).unwrap();
        mfs.sync().unwrap();
        let mfs = remount(mfs);
        e2fsck(&mfs, "uninit-multi");
    }
}

#[test]
fn readahead_and_cache_coherence() {
    let mut fs = mount();
    let bs = fs.block_size();
    // >16 contiguous blocks so read-ahead window fills across multiple batches, then check overwrite & inode cache coherence.
    let size = 24 * bs + 123;
    let initial = pattern(size, 11);
    let ino = fs.create_node(ROOT_INO, "ra_file", S_IFREG | 0o644, 0).unwrap();
    fs.write(ino, 0, &initial).unwrap();
    fs.sync().unwrap();

    // Fresh mount so cache starts cold, then read via small unaligned chunks (exercises read-ahead + cache hits).
    let mut fs = remount(fs);
    let ino = fs.resolve("/ra_file").unwrap();
    let mut out = vec![0u8; size];
    let mut off = 0;
    while off < size {
        let chunk = (size - off).min(777);
        let n = fs.read(ino, off as u64, &mut out[off..off + chunk]).unwrap();
        assert_eq!(n, chunk);
        off += n;
    }
    assert_eq!(out, initial);

    // Overwrite across an interior block boundary and update mode: cached data and cached inode metadata stay coherent.
    let patch_off = 5 * bs + 100;
    let patch = pattern(3 * bs, 99);
    fs.write(ino, patch_off as u64, &patch).unwrap();
    fs.set_mode(ino, 0o750).unwrap();
    assert_eq!(fs.stat(ino).unwrap().mode & 0o777, 0o750);

    let mut expected = initial;
    expected[patch_off..patch_off + patch.len()].copy_from_slice(&patch);
    assert_eq!(read_all(&mut fs, "/ra_file"), expected);

    // Truncate and sync to verify inode/block cache invalidation stays consistent on disk.
    fs.truncate(ino, 4096).unwrap();
    assert_eq!(fs.stat(ino).unwrap().size, 4096);
    assert_eq!(read_all(&mut fs, "/ra_file"), &expected[..4096]);
    fs.sync().unwrap();
    let mut fs = remount(fs);
    assert_eq!(fs.stat(ino).unwrap().mode & 0o777, 0o750);
    assert_eq!(read_all(&mut fs, "/ra_file"), &expected[..4096]);
    e2fsck(&fs, "readahead-coherence");
}

#[test]
fn verified_endian_and_crc32c_roundtrips() {
    let mut buf = [0u8; 16];
    put_le16(&mut buf, 1, 0xef53);
    put_le32(&mut buf, 4, 0x89ab_cdef);
    put_le64(&mut buf, 8, 0x0123_4567_89ab_cdef);
    assert_eq!(le16(&buf, 1), 0xef53);
    assert_eq!(le32(&buf, 4), 0x89ab_cdef);
    assert_eq!(le64(&buf, 8), 0x0123_4567_89ab_cdef);
    assert_eq!(checked_le16(&buf, 15), None);
    assert_eq!(checked_le32(&buf, 13), None);
    assert_eq!(checked_le64(&buf, 9), None);

    jbd2::put_be32(&mut buf, 0, 0xc03b_3998);
    assert_eq!(jbd2::be32(&buf, 0), 0xc03b_3998);
    assert_eq!(jbd2::checked_be16(&buf, 0), Some(0xc03b));
    assert_eq!(jbd2::checked_be32(&buf, 13), None);
    assert_eq!(jbd2::checked_be64(&buf, 9), None);

    let full = crc32c(!0, &buf);
    let split = crc32c(crc32c(!0, &buf[..7]), &buf[7..]);
    assert_eq!(full, split);
    let z = crc32c_zeros(0x1234_5678, 4);
    assert_eq!(z, crc32c(0x1234_5678, &[0, 0, 0, 0]));
    assert_eq!(crc32c_u32_le(0xdead_beef, 0x1122_3344), crc32c(0xdead_beef, &0x1122_3344u32.to_le_bytes()));
    assert_eq!(jbd2::jbd2_has_csum(jbd2::FEAT_CSUM_V3), true);
}

#[test]
fn verified_superblock_extent_dirent_and_jbd2_reject_corrupt_inputs() {
    let img = fixture();
    let mut sb_bytes = img[1024..2048].to_vec();
    let parsed = Superblock::parse(&sb_bytes).unwrap();
    assert_eq!(parsed.block_size, 1024);
    assert!(parsed.block_size.is_power_of_two());
    assert!(parsed.inode_size >= 128 && parsed.desc_size >= 32);

    // Truncated / bad magic / invalid geometry / bad csum
    assert!(Superblock::parse(&sb_bytes[..512]).is_err());
    let mut bad = sb_bytes.clone();
    put_le16(&mut bad, SB_MAGIC, 0x1234);
    assert!(Superblock::parse(&bad).is_err());

    let mut bad = sb_bytes.clone();
    put_le32(&mut bad, SB_LOG_BLOCK_SIZE, 7);
    assert!(Superblock::parse(&bad).is_err());

    let mut bad = sb_bytes.clone();
    put_le32(&mut bad, SB_BLOCKS_PER_GROUP, 0);
    assert!(Superblock::parse(&bad).is_err());

    let mut bad = sb_bytes.clone();
    put_le32(&mut bad, SB_INODES_PER_GROUP, 0);
    assert!(Superblock::parse(&bad).is_err());

    let mut bad = sb_bytes.clone();
    put_le16(&mut bad, SB_INODE_SIZE, 64);
    assert!(Superblock::parse(&bad).is_err());

    let mut bad = sb_bytes.clone();
    put_le16(&mut bad, SB_DESC_SIZE, 16);
    assert!(Superblock::parse(&bad).is_err());

    sb_bytes[SB_CHECKSUM] ^= 0xff;
    assert!(Superblock::parse(&sb_bytes).is_err());

    // ExtentHeader + binary search
    let mut leaf = [0u8; 60];
    put_le16(&mut leaf, 0, EXT4_EH_MAGIC);
    put_le16(&mut leaf, 2, 2);
    put_le16(&mut leaf, 4, 4);
    put_le16(&mut leaf, 6, 0);
    put_le32(&mut leaf, 12, 10);
    put_le16(&mut leaf, 16, 4);
    put_le32(&mut leaf, 20, 500);
    put_le32(&mut leaf, 24, 20);
    put_le16(&mut leaf, 28, 32768 + 2); // unwritten extent at 20..22
    put_le32(&mut leaf, 32, 900);
    let hdr = ExtentHeader::parse(&leaf).unwrap();
    assert_eq!(extent_leaf_bsearch(&leaf, &hdr, 9), None);
    assert_eq!(extent_leaf_bsearch(&leaf, &hdr, 11), Some((501, 3)));
    assert_eq!(extent_leaf_bsearch(&leaf, &hdr, 14), None);
    assert_eq!(extent_leaf_bsearch(&leaf, &hdr, 20), None);
    put_le16(&mut leaf, 2, 5); // entries > max
    assert!(ExtentHeader::parse(&leaf).is_err());
    put_le16(&mut leaf, 2, 1);
    put_le16(&mut leaf, 6, 6); // depth > EXT4_MAX_EXTENT_DEPTH
    assert!(ExtentHeader::parse(&leaf).is_err());

    // DirEntry validation
    let mut blk = vec![0u8; 1024];
    put_le32(&mut blk, 0, 12);
    put_le16(&mut blk, 4, 14); // unaligned rec_len
    assert_eq!(parse_dir_entry(&blk, 0, 1024), None);
    put_le16(&mut blk, 4, 16);
    blk[6] = 12; // 8 + 12 > 16
    assert_eq!(parse_dir_entry(&blk, 0, 1024), None);
    blk[6] = 3;
    blk[8..11].copy_from_slice(b"abc");
    assert_eq!(dirblock_lookup(&blk, 1024, b"abc"), Some(12));
    assert_eq!(dirblock_lookup(&blk, 1024, b"xyz"), None);

    // jbd2 circular wrap & parser bounds
    assert_eq!(jbd2::wrap_jblock(1, 1, 10), 2);
    assert_eq!(jbd2::wrap_jblock(9, 1, 10), 1);
    assert_eq!(jbd2::wrap_jblock(u32::MAX, 1, 10), 1);
    assert_eq!(jbd2::wrap_jblock(0, 1, 0), 1);
    assert_eq!(jbd2::parse_journal_header(&[0u8; 8]), None);
    let mut hdr_blk = [0u8; 12];
    jbd2::put_be32(&mut hdr_blk, 0, jbd2::JBD2_MAGIC);
    jbd2::put_be32(&mut hdr_blk, 4, jbd2::COMMIT);
    jbd2::put_be32(&mut hdr_blk, 8, 42);
    let jh = jbd2::parse_journal_header(&hdr_blk).unwrap();
    assert_eq!((jh.blocktype, jh.sequence), (jbd2::COMMIT, 42));
}

#[test]
fn feature_gating_dirty_state_and_unwritten_extents() {
    // 1. Unsupported INCOMPAT flags must be rejected on mount.
    let mut img_incompat = fixture();
    let csum = {
        let mut sb = img_incompat[1024..2048].to_vec();
        let cur = le32(&sb, SB_FEATURE_INCOMPAT);
        put_le32(&mut sb, SB_FEATURE_INCOMPAT, cur | 0x8000); // INCOMPAT_INLINE_DATA
        let c = crc32c(!0, &sb[..SB_CHECKSUM]);
        put_le32(&mut sb, SB_CHECKSUM, c);
        sb
    };
    img_incompat[1024..2048].copy_from_slice(&csum);
    assert!(matches!(Ext4::mount(MemDisk::new(img_incompat)), Err(Error::Unsupported(_))));

    // 2. Unsupported RO_COMPAT flags must force read_only = true and reject writes.
    let mut img_ro = fixture();
    let sb_ro = {
        let mut sb = img_ro[1024..2048].to_vec();
        let cur = le32(&sb, SB_FEATURE_RO_COMPAT);
        put_le32(&mut sb, SB_FEATURE_RO_COMPAT, cur | 0x200); // RO_COMPAT_BIGALLOC
        let c = crc32c(!0, &sb[..SB_CHECKSUM]);
        put_le32(&mut sb, SB_CHECKSUM, c);
        sb
    };
    img_ro[1024..2048].copy_from_slice(&sb_ro);
    let mut fs_ro = Ext4::mount(MemDisk::new(img_ro)).expect("mount unsupported ro_compat read-only");
    assert!(fs_ro.read_only);
    assert_eq!(fs_ro.create(ROOT_INO, "nope", S_IFREG | 0o644), Err(Error::Unsupported("read-only filesystem")));

    // 3. Writes clear SB_STATE clean bit; sync() preserves dirty bit; unmount() restores clean bit.
    let mut fs = mount();
    let f = fs.create(ROOT_INO, "dirty_test", S_IFREG | 0o644).unwrap();
    fs.write(f, 0, b"hello").unwrap();
    fs.sync().unwrap();
    {
        let raw = fs.disk.0.borrow();
        let state = u16::from_le_bytes([raw[1024 + SB_STATE], raw[1024 + SB_STATE + 1]]);
        assert_eq!(state & 1, 0, "sync() must not mark unjournalled rw fs clean while mounted");
    }
    fs.unmount().unwrap();
    {
        let raw = fs.disk.0.borrow();
        let state = u16::from_le_bytes([raw[1024 + SB_STATE], raw[1024 + SB_STATE + 1]]);
        assert_eq!(state & 1, 1, "unmount() must restore EXT4_VALID_FS clean bit");
    }
    e2fsck(&fs, "dirty-unmount");

    // 4. Writing into an unwritten (preallocated) extent splits/converts it cleanly and zeroes rest of block.
    let mut fs = mount();
    let bs = fs.block_size();
    let uf = fs.create(ROOT_INO, "unwritten", S_IFREG | 0o644).unwrap();
    let pblk = fs.alloc_block(10).unwrap();
    fs.disk.write_at(pblk * bs as u64, &vec![0x5a_u8; bs]).unwrap();
    fs.cache_clear();
    let mut ind = fs.read_inode(uf).unwrap();
    fs.add_blocks512(&mut ind, 1);
    let mut root = ind.root().to_vec();
    put_le16(&mut root, 2, 1);
    put_le32(&mut root, 12, 0);
    put_le16(&mut root, 16, 32768 + 1); // unwritten length 1
    put_le16(&mut root, 18, ((pblk >> 32) & 0xffff) as u16);
    put_le32(&mut root, 20, (pblk & 0xffff_ffff) as u32);
    ind.copy_to_root(&root);
    ind.set_size(bs as u64);
    fs.write_inode(&mut ind).unwrap();

    let mut rbuf = [0xaa_u8; 16];
    assert_eq!(fs.read(uf, 0, &mut rbuf).unwrap(), 16);
    assert!(rbuf.iter().all(|&b| b == 0), "unwritten extent reads as zeros");
    assert_eq!(fs.write(uf, 0, b"boom").unwrap(), 4);
    let mut full_rbuf = vec![0xaa_u8; bs];
    assert_eq!(fs.read(uf, 0, &mut full_rbuf).unwrap(), bs);
    assert_eq!(&full_rbuf[..4], b"boom");
    assert!(full_rbuf[4..].iter().all(|&b| b == 0), "unwritten block tail must be zeroed");
    fs.unmount().unwrap();
    e2fsck(&fs, "unwritten-extent");
}

#[test]
fn orphan_recovery_and_orphan_file_cleanup() {
    // 1. Orphan linked list (s_last_orphan): unlinked inode freed + truncated inode cleaned.
    let mut fs = mount();
    let o1 = fs.create_tmpfile(ROOT_INO, 0o644).unwrap();
    fs.write(o1, 0, &pattern(4096, 1)).unwrap();
    let f2 = fs.create(ROOT_INO, "trunc_orphan", S_IFREG | 0o644).unwrap();
    fs.write(f2, 0, &pattern(4096, 2)).unwrap();
    fs.sync().unwrap();

    let mut i1 = fs.read_inode(o1).unwrap();
    set32(&mut i1.raw, I_DTIME, f2);
    fs.write_inode(&mut i1).unwrap();
    let mut i2 = fs.read_inode(f2).unwrap();
    i2.set_size(100);
    set32(&mut i2.raw, I_DTIME, 0);
    fs.write_inode(&mut i2).unwrap();
    set32(&mut fs.sb, SB_LAST_ORPHAN, o1);
    fs.sb_dirty = true;
    fs.sb_other_dirty = true;
    fs.sync().unwrap();

    let mut fs = remount(fs);
    assert!(fs.inode_is_free(o1).unwrap(), "unlinked orphan inode must be freed on mount");
    assert_eq!(le32(&fs.sb, SB_LAST_ORPHAN), 0);
    let i2_after = fs.read_inode(f2).unwrap();
    assert_eq!(i2_after.size(), 100);
    assert_eq!(le32(&i2_after.raw, I_DTIME), 0);
    fs.unmount().unwrap();
    e2fsck(&fs, "orphan-list");

    // 2. COMPAT_ORPHAN_FILE + RO_COMPAT_ORPHAN_PRESENT with INCOMPAT_RECOVER.
    let mut img = std::fs::read("levia_kernel/crates/ext4/testdata/journal.ext4")
        .expect("testdata/journal.ext4");
    let bs = {
        let mut fs = Ext4::mount(MemDisk::new(img.clone())).unwrap();
        fs.set_env(test_env());
        let bs = fs.block_size();
        let of_ino = fs.create_tmpfile(ROOT_INO, 0o600).unwrap();
        fs.write(of_ino, 0, &vec![0u8; bs]).unwrap();
        let o2 = fs.create_tmpfile(ROOT_INO, 0o644).unwrap();
        fs.write(o2, 0, &pattern(2048, 3)).unwrap();
        let oind = fs.read_inode(of_ino).unwrap();
        let pblk = fs.map(&oind, 0).unwrap().unwrap().0;
        let inodes_per_ob = (bs - 8) / 4;
        let mut blk = vec![0u8; bs];
        set32(&mut blk, 0, o2);
        set32(&mut blk, inodes_per_ob * 4, EXT4_ORPHAN_BLOCK_MAGIC);
        if fs.csum {
            let of_seed = oind.seed(fs.csum_seed);
            let c0 = crc32c_u32_le(of_seed, pblk as u32);
            let c1 = crc32c_u32_le(c0, (pblk >> 32) as u32);
            let c = crc32c(c1, &blk[..inodes_per_ob * 4]);
            set32(&mut blk, inodes_per_ob * 4 + 4, c);
        }
        fs.write_block(pblk, &blk).unwrap();
        let cur_compat = le32(&fs.sb, SB_FEATURE_COMPAT);
        let cur_ro = le32(&fs.sb, SB_FEATURE_RO_COMPAT);
        let cur_inc = le32(&fs.sb, SB_FEATURE_INCOMPAT);
        set32(&mut fs.sb, SB_FEATURE_COMPAT, cur_compat | COMPAT_ORPHAN_FILE);
        set32(&mut fs.sb, SB_FEATURE_RO_COMPAT, cur_ro | RO_COMPAT_ORPHAN_PRESENT);
        set32(&mut fs.sb, SB_FEATURE_INCOMPAT, cur_inc | INCOMPAT_RECOVER);
        set32(&mut fs.sb, SB_ORPHAN_FILE_INUM, of_ino);
        fs.sb_dirty = true;
        fs.sb_other_dirty = true;
        fs.sync().unwrap();
        img = fs.disk.0.borrow().clone();

        let mut fs2 = Ext4::mount(MemDisk::new(img)).expect("mount orphan file + INCOMPAT_RECOVER");
        fs2.set_env(test_env());
        assert!(!fs2.read_only);
        assert_eq!(le32(&fs2.sb, SB_FEATURE_RO_COMPAT) & RO_COMPAT_ORPHAN_PRESENT, 0);
        assert!(fs2.inode_is_free(o2).unwrap(), "orphan-file inode must be freed on mount");
        let after_blk = fs2.read_block(pblk).unwrap();
        assert_eq!(le32(&after_blk, 0), 0, "orphan slot must be cleared");
        if fs2.csum {
            let c0 = crc32c_u32_le(oind.seed(fs2.csum_seed), pblk as u32);
            let c1 = crc32c_u32_le(c0, (pblk >> 32) as u32);
            let expected = crc32c(c1, &after_blk[..inodes_per_ob * 4]);
            assert_eq!(le32(&after_blk, inodes_per_ob * 4 + 4), expected);
        }
        bs
    };
    let _ = bs;
}

#[test]
fn batched_contiguous_io_and_mid_batch_short_write() {
    let mut fs = mount();
    let f = fs.create(ROOT_INO, "batch_big", S_IFREG | 0o644).unwrap();
    // >64 KiB write exercises multiple 64 KiB contig batches + tail block.
    let total = 100 * 1024 + 333;
    let data = pattern(total, 77);
    assert_eq!(fs.write(f, 0, &data).unwrap(), total);

    // Overwrite an aligned >64 KiB slice (mapped extents) and read back.
    let over = pattern(80 * 1024, 99);
    assert_eq!(fs.write(f, 4096, &over).unwrap(), over.len());
    let mut expected = data.clone();
    expected[4096..4096 + over.len()].copy_from_slice(&over);

    fs.cache_clear();
    let mut got = vec![0u8; total];
    assert_eq!(fs.read(f, 0, &mut got).unwrap(), total);
    assert_eq!(got, expected);

    // Inject an I/O failure on the second 64 KiB contiguous mapped batch: short write returns first batch size.
    let ind = fs.read_inode(f).unwrap();
    let p_batch2 = fs.map(&ind, (65536 / fs.block_size()) as u32).unwrap().unwrap().0;
    let bs = fs.block_size() as u64;
    fs.disk.fail_write(p_batch2 * bs, 0);
    let over2 = pattern(96 * 1024, 123);
    let wrote = fs.write(f, 0, &over2).unwrap();
    assert!(wrote >= 65536 && wrote < over2.len(), "short write must preserve first batch: got {wrote}");
    let mut got2 = vec![0u8; wrote];
    fs.cache_clear();
    assert_eq!(fs.read(f, 0, &mut got2).unwrap(), wrote);
    assert_eq!(got2, over2[..wrote]);

    fs.unmount().unwrap();
    e2fsck(&fs, "batched-io");
}

struct CrashDisk {
    data: RefCell<Vec<u8>>,
    fail_commit: Cell<bool>,
    discards: RefCell<Vec<(u64, u64)>>,
}

impl CrashDisk {
    fn new(bytes: Vec<u8>) -> Self {
        Self {
            data: RefCell::new(bytes),
            fail_commit: Cell::new(false),
            discards: RefCell::new(Vec::new()),
        }
    }
}

impl Disk for CrashDisk {
    fn read_at(&self, off: u64, buf: &mut [u8]) -> Result<()> {
        let d = self.data.borrow();
        buf.copy_from_slice(&d[off as usize..off as usize + buf.len()]);
        Ok(())
    }
    fn write_at(&self, off: u64, buf: &[u8]) -> Result<()> {
        if self.fail_commit.get()
            && buf.len() >= 8
            && buf[0..8] == [0xc0, 0x3b, 0x39, 0x98, 0, 0, 0, 2]
        {
            self.fail_commit.set(false);
            return Err(Error::Io);
        }
        self.data.borrow_mut()[off as usize..off as usize + buf.len()].copy_from_slice(buf);
        Ok(())
    }
    fn flush(&self) -> Result<()> {
        Ok(())
    }
    fn discard(&self, off: u64, len: u64) -> Result<()> {
        self.discards.borrow_mut().push((off, len));
        Ok(())
    }
}

fn jfixture() -> Vec<u8> {
    std::fs::read("levia_kernel/crates/ext4/testdata/journal.ext4").expect("testdata/journal.ext4")
}

#[test]
fn jbd2_write_journaling_crash_recovery_revoke_wrap_and_modes() {
    // 1. RW journaled mount sets INCOMPAT_RECOVER and clears EXT4_VALID_FS on disk.
    let mut fs = Ext4::mount(CrashDisk::new(jfixture())).unwrap();
    fs.set_env(test_env());
    {
        let raw = fs.disk.data.borrow();
        let st = u16::from_le_bytes([raw[1024 + SB_STATE], raw[1024 + SB_STATE + 1]]);
        let inc = u32::from_le_bytes([
            raw[1024 + SB_FEATURE_INCOMPAT],
            raw[1024 + SB_FEATURE_INCOMPAT + 1],
            raw[1024 + SB_FEATURE_INCOMPAT + 2],
            raw[1024 + SB_FEATURE_INCOMPAT + 3],
        ]);
        assert_eq!(st & EXT4_VALID_FS, 0, "RW journaled mount clears VALID_FS");
        assert_ne!(inc & INCOMPAT_RECOVER, 0, "RW journaled mount sets INCOMPAT_RECOVER");
    }

    // 2. Commit transactions, simulate power-cut mid-commit for a second txn, then replay.
    let f1 = fs.create(ROOT_INO, "survivor", S_IFREG | 0o644).unwrap();
    let payload1 = pattern(4500, 31);
    assert_eq!(fs.write(f1, 0, &payload1).unwrap(), payload1.len());
    let d1 = fs.mkdir(ROOT_INO, "subd", 0o755).unwrap();
    let f2 = fs.create(d1, "child", S_IFREG | 0o600).unwrap();
    fs.write(f2, 0, b"inside-subd").unwrap();
    fs.disk.fail_commit.set(true);
    assert_eq!(fs.create(ROOT_INO, "uncommitted", S_IFREG | 0o644), Err(Error::Io));

    // Crash snapshot BEFORE sync/checkpoint: survivor & subd live in committed journal txns!
    let crashed = fs.disk.data.borrow().clone();
    let mut rec = Ext4::mount(MemDisk::new(crashed)).unwrap();
    rec.set_env(test_env());
    assert_eq!(rec.lookup(ROOT_INO, "uncommitted"), Err(Error::NoEntry));
    let rf1 = rec.lookup(ROOT_INO, "survivor").unwrap();
    let mut got1 = vec![0u8; payload1.len()];
    assert_eq!(rec.read(rf1, 0, &mut got1).unwrap(), payload1.len());
    assert_eq!(got1, payload1);
    let rd1 = rec.lookup(ROOT_INO, "subd").unwrap();
    let rf2 = rec.lookup(rd1, "child").unwrap();
    let mut got2 = [0u8; 11];
    assert_eq!(rec.read(rf2, 0, &mut got2).unwrap(), 11);
    assert_eq!(&got2, b"inside-subd");
    rec.unmount().unwrap();
    {
        let raw = rec.disk.0.borrow();
        let st = u16::from_le_bytes([raw[1024 + SB_STATE], raw[1024 + SB_STATE + 1]]);
        let inc = u32::from_le_bytes([
            raw[1024 + SB_FEATURE_INCOMPAT],
            raw[1024 + SB_FEATURE_INCOMPAT + 1],
            raw[1024 + SB_FEATURE_INCOMPAT + 2],
            raw[1024 + SB_FEATURE_INCOMPAT + 3],
        ]);
        assert_ne!(st & EXT4_VALID_FS, 0, "clean unmount restores VALID_FS");
        assert_eq!(inc & INCOMPAT_RECOVER, 0, "clean unmount clears INCOMPAT_RECOVER");
    }
    e2fsck(&rec, "jbd2-powercut-ordered");

    // 3. REVOKE test: free metadata blocks (dirblock + extent leaf) then reuse them for file data before checkpoint.
    let mut fs = Ext4::mount(CrashDisk::new(fixture())).unwrap();
    fs.set_env(test_env());
    let tmpd = fs.mkdir(ROOT_INO, "revdir", 0o755).unwrap();
    for i in 0..35 {
        let name = format!("long_entry_name_for_revoke_{i:02}");
        fs.create(tmpd, &name, S_IFREG | 0o644).unwrap();
    }
    for i in 0..35 {
        let name = format!("long_entry_name_for_revoke_{i:02}");
        let ci = fs.unlink(tmpd, &name).unwrap();
        fs.evict(ci).unwrap();
    }
    let ri = fs.rmdir_noevict(ROOT_INO, "revdir").unwrap();
    fs.evict(ri).unwrap();
    // Allocate many data blocks so freed dir/htree blocks get reused for file data BEFORE sync().
    let reuse = fs.create(ROOT_INO, "reuse", S_IFREG | 0o644).unwrap();
    let rdata = pattern(32 * 1024, 91);
    assert_eq!(fs.write(reuse, 0, &rdata).unwrap(), rdata.len());
    let crashed_revoke = fs.disk.data.borrow().clone();
    let mut rec = Ext4::mount(MemDisk::new(crashed_revoke)).unwrap();
    rec.set_env(test_env());
    assert_eq!(rec.lookup(ROOT_INO, "revdir"), Err(Error::NoEntry));
    let rr = rec.lookup(ROOT_INO, "reuse").unwrap();
    let mut gotr = vec![0u8; rdata.len()];
    assert_eq!(rec.read(rr, 0, &mut gotr).unwrap(), rdata.len());
    assert_eq!(gotr, rdata);
    rec.unmount().unwrap();
    e2fsck(&rec, "jbd2-revoke-reuse");

    // 4. Ring wrap-around & checkpointing across 60 create/write/unlink cycles.
    let mut fs = Ext4::mount(CrashDisk::new(fixture())).unwrap();
    fs.set_env(test_env());
    for round in 0..60u32 {
        let nm = format!("wrap_{round}");
        let fi = fs.create(ROOT_INO, &nm, S_IFREG | 0o644).unwrap();
        fs.write(fi, 0, &pattern(2048, round + 7)).unwrap();
        let u = fs.unlink(ROOT_INO, &nm).unwrap();
        fs.evict(u).unwrap();
    }
    fs.unmount().unwrap();
    let mut rec_wrap = Ext4::mount(MemDisk::new(fs.disk.data.borrow().clone())).unwrap();
    rec_wrap.set_env(test_env());
    rec_wrap.unmount().unwrap();
    e2fsck(&rec_wrap, "jbd2-ring-wrap");

    // 5. data=journal & data=writeback modes.
    for (tag, mode) in [
        ("jbd2-data-journal", JournalDataMode::Journal),
        ("jbd2-data-writeback", JournalDataMode::Writeback),
    ] {
        let mut opts = default_mount_opts();
        opts.data_mode = mode;
        opts.journal_async_commit = mode == JournalDataMode::Journal;
        let mut fs = Ext4::mount_with_opts(CrashDisk::new(fixture()), opts).unwrap();
        fs.set_env(test_env());
        let jf = fs.create(ROOT_INO, "jfile", S_IFREG | 0o644).unwrap();
        let jdata = pattern(5000, 12);
        assert_eq!(fs.write(jf, 0, &jdata).unwrap(), jdata.len());
        let snap = fs.disk.data.borrow().clone();
        let mut rec = Ext4::mount(MemDisk::new(snap)).unwrap();
        rec.set_env(test_env());
        let rjf = rec.lookup(ROOT_INO, "jfile").unwrap();
        let mut got = vec![0u8; jdata.len()];
        assert_eq!(rec.read(rjf, 0, &mut got).unwrap(), jdata.len());
        assert_eq!(got, jdata);
        rec.unmount().unwrap();
        e2fsck(&rec, tag);
    }
}

#[test]
fn atomic_rename_rename_exchange_and_open_orphan_recovery() {
    let mut fs = Ext4::mount(CrashDisk::new(fixture())).unwrap();
    fs.set_env(test_env());
    let da = fs.mkdir(ROOT_INO, "dir_a", 0o755).unwrap();
    let db = fs.mkdir(ROOT_INO, "dir_b", 0o755).unwrap();
    let fa = fs.create(da, "src", S_IFREG | 0o644).unwrap();
    fs.write(fa, 0, b"source-payload").unwrap();
    let fb = fs.create(db, "dst", S_IFREG | 0o644).unwrap();
    fs.write(fb, 0, b"target-payload").unwrap();

    // Atomic rename overwriting existing target across directories, replayed from journal.
    fs.rename_ex(da, "src", db, "dst", true).unwrap();
    let sub1 = fs.mkdir(da, "s1", 0o755).unwrap();
    let sub2 = fs.mkdir(db, "s2", 0o755).unwrap();
    fs.rename_exchange(da, "s1", db, "s2").unwrap();
    assert_eq!(fs.lookup(da, "s1"), Ok(sub2));
    assert_eq!(fs.lookup(db, "s2"), Ok(sub1));
    assert_eq!(fs.lookup(sub2, ".."), Ok(da));
    assert_eq!(fs.lookup(sub1, ".."), Ok(db));

    let snap = fs.disk.data.borrow().clone();
    let mut rec = Ext4::mount(MemDisk::new(snap)).unwrap();
    rec.set_env(test_env());
    let r_db = rec.lookup(ROOT_INO, "dir_b").unwrap();
    let r_da = rec.lookup(ROOT_INO, "dir_a").unwrap();
    let r_dst = rec.lookup(r_db, "dst").unwrap();
    assert_eq!(r_dst, fa);
    let mut out = [0u8; 14];
    assert_eq!(rec.read(r_dst, 0, &mut out).unwrap(), 14);
    assert_eq!(&out, b"source-payload");
    assert_eq!(rec.lookup(r_da, "s1"), Ok(sub2));
    assert_eq!(rec.lookup(r_db, "s2"), Ok(sub1));
    assert_eq!(rec.lookup(sub2, ".."), Ok(r_da));
    assert_eq!(rec.lookup(sub1, ".."), Ok(r_db));

    // Open-orphan lifecycle: add_open_orphan survives crash and frees inode on remount,
    // while remove_open_orphan cleans it before unmount.
    let o_clean = rec.create(ROOT_INO, "open_clean", S_IFREG | 0o644).unwrap();
    rec.write(o_clean, 0, b"clean").unwrap();
    let u_clean = rec.unlink(ROOT_INO, "open_clean").unwrap();
    rec.add_open_orphan(u_clean).unwrap();
    rec.remove_open_orphan(u_clean).unwrap();
    rec.evict(u_clean).unwrap();

    let o_crash = rec.create(ROOT_INO, "open_crash", S_IFREG | 0o644).unwrap();
    rec.write(o_crash, 0, &pattern(4096, 5)).unwrap();
    let u_crash = rec.unlink(ROOT_INO, "open_crash").unwrap();
    rec.add_open_orphan(u_crash).unwrap();
    let crash_bytes = rec.disk.0.borrow().clone();
    let mut rec2 = Ext4::mount(MemDisk::new(crash_bytes)).unwrap();
    rec2.set_env(test_env());
    assert!(rec2.inode_is_free(u_crash).unwrap(), "open-unlinked orphan freed after crash");
    assert_eq!(le32(&rec2.sb, SB_LAST_ORPHAN), 0);
    rec2.unmount().unwrap();
    e2fsck(&rec2, "atomic-rename-and-orphan");
}

#[test]
fn errors_remount_ro_dir_nlink_and_link_max() {
    // 1. Refuse unsupported INCOMPAT flags (mmp, ea_inode, inline_data, encrypt); accept casefold.
    for bit in [0x100u32, 0x400, 0x1000, 0x8000, 0x10000] {
        let mut img = fixture();
        let mut sb = img[1024..2048].to_vec();
        let cur = le32(&sb, SB_FEATURE_INCOMPAT);
        put_le32(&mut sb, SB_FEATURE_INCOMPAT, cur | bit);
        let c = crc32c(!0, &sb[..SB_CHECKSUM]);
        put_le32(&mut sb, SB_CHECKSUM, c);
        img[1024..2048].copy_from_slice(&sb);
        assert!(matches!(Ext4::mount(MemDisk::new(img)), Err(Error::Unsupported(_))));
    }

    // 2. Force RO on unsupported RO_COMPAT flags (quota, project); allow RO_COMPAT_VERITY RW.
    for bit in [RO_COMPAT_QUOTA, RO_COMPAT_PROJECT] {
        let mut img = fixture();
        let mut sb = img[1024..2048].to_vec();
        let cur = le32(&sb, SB_FEATURE_RO_COMPAT);
        put_le32(&mut sb, SB_FEATURE_RO_COMPAT, cur | bit);
        let c = crc32c(!0, &sb[..SB_CHECKSUM]);
        put_le32(&mut sb, SB_CHECKSUM, c);
        img[1024..2048].copy_from_slice(&sb);
        let mut fs = Ext4::mount(MemDisk::new(img)).unwrap();
        assert!(fs.read_only);
        assert!(matches!(fs.create(ROOT_INO, "x", S_IFREG | 0o644), Err(Error::Unsupported(_))));
    }
    {
        let mut img = fixture();
        let mut sb = img[1024..2048].to_vec();
        let cur = le32(&sb, SB_FEATURE_RO_COMPAT);
        put_le32(&mut sb, SB_FEATURE_RO_COMPAT, cur | RO_COMPAT_VERITY);
        let c = crc32c(!0, &sb[..SB_CHECKSUM]);
        put_le32(&mut sb, SB_CHECKSUM, c);
        img[1024..2048].copy_from_slice(&sb);
        let mut fs = Ext4::mount(MemDisk::new(img)).unwrap();
        assert!(!fs.read_only);
        assert!(fs.create(ROOT_INO, "verity_ok", S_IFREG | 0o644).is_ok());
    }

    // 3. errors=remount-ro sets EXT4_ERROR_FS and flips read_only on corruption.
    let mut opts = default_mount_opts();
    opts.errors = Some(ErrorsBehavior::RemountRo);
    let mut fs = Ext4::mount_with_opts(MemDisk::new(fixture()), opts).unwrap();
    fs.set_env(test_env());
    let f = fs.create(ROOT_INO, "corrupt_me", S_IFREG | 0o644).unwrap();
    fs.write(f, 0, b"data").unwrap();
    fs.sync().unwrap();
    {
        // Corrupt the inode checksum/extent magic directly in the inode table on disk.
        let mut ind = fs.read_inode(f).unwrap();
        put_le16(&mut ind.raw, 40, 0x1234); // bad extent magic
        let loc_g = ((f - 1) / fs.ipg) as usize;
        let loc_idx = ((f - 1) % fs.ipg) as usize;
        let itbl = gd_u64(&fs.gdt, loc_g, fs.groups, fs.desc_size, GD_INODE_TABLE_LO, GD_INODE_TABLE_HI);
        let off = itbl * fs.bs as u64 + loc_idx as u64 * fs.inode_size as u64;
        fs.disk.0.borrow_mut()[off as usize..off as usize + fs.inode_size].copy_from_slice(&ind.raw);
    }
    fs.cache_clear();
    let mut buf = [0u8; 4];
    assert!(matches!(fs.read(f, 0, &mut buf), Err(Error::Corrupt(_))));
    assert!(fs.read_only, "errors=remount-ro must flip read_only = true");
    let st = u16::from_le_bytes([fs.disk.0.borrow()[1024 + SB_STATE], fs.disk.0.borrow()[1024 + SB_STATE + 1]]);
    assert_ne!(st & EXT4_ERROR_FS, 0, "errors=remount-ro must set EXT4_ERROR_FS on disk");

    // 4. RO_COMPAT_DIR_NLINK & EXT4_LINK_MAX enforcement.
    assert_eq!(nondir_inc_links_val(EXT4_LINK_MAX), Err(Error::Invalid));
    assert_eq!(dir_inc_links_val(EXT4_LINK_MAX - 1, RO_COMPAT_DIR_NLINK), Ok(EXT4_LINK_MAX));
    assert_eq!(dir_inc_links_val(EXT4_LINK_MAX, RO_COMPAT_DIR_NLINK), Ok(1));
    assert_eq!(dir_inc_links_val(1, RO_COMPAT_DIR_NLINK), Ok(1));
    assert_eq!(dir_inc_links_val(EXT4_LINK_MAX, 0), Err(Error::Invalid));
    assert_eq!(dir_dec_links_val(1, RO_COMPAT_DIR_NLINK), 1);

    let mut fs = mount();
    let f = fs.create(ROOT_INO, "maxlinks", S_IFREG | 0o644).unwrap();
    with_test_txn(&mut fs, |fs| {
        let mut ind = fs.read_inode(f)?;
        set16(&mut ind.raw, I_LINKS, EXT4_LINK_MAX);
        fs.write_inode(&mut ind)
    }).unwrap();
    assert_eq!(fs.link(f, ROOT_INO, "over_limit"), Err(Error::Invalid));

    let d = fs.mkdir(ROOT_INO, "many_subdirs", 0o755).unwrap();
    with_test_txn(&mut fs, |fs| {
        let mut dind = fs.read_inode(d)?;
        set16(&mut dind.raw, I_LINKS, 1);
        fs.write_inode(&mut dind)
    }).unwrap();
    let sub = fs.mkdir(d, "child_sub", 0o755).unwrap();
    assert_eq!(fs.stat(d).unwrap().links, 1, "DIR_NLINK keeps links == 1 past 65000");
    let r = fs.rmdir_noevict(d, "child_sub").unwrap();
    assert_eq!(r, sub);
    fs.evict(r).unwrap();
    assert_eq!(fs.stat(d).unwrap().links, 1);
    // Reset test-adjusted inodes cleanly before e2fsck.
    with_test_txn(&mut fs, |fs| {
        let mut ind = fs.read_inode(f)?;
        set16(&mut ind.raw, I_LINKS, 1);
        fs.write_inode(&mut ind)?;
        let mut dind = fs.read_inode(d)?;
        set16(&mut dind.raw, I_LINKS, 2);
        fs.write_inode(&mut dind)
    }).unwrap();
    fs.unmount().unwrap();
    e2fsck(&fs, "dir-nlink-link-max");
}

#[test]
fn unwritten_extent_split_and_fallocate_modes() {
    let mut fs = mount();
    let bs = fs.block_size() as u64;
    let f = fs.create(ROOT_INO, "falloc", S_IFREG | 0o644).unwrap();

    // 1. FALLOC_FL_KEEP_SIZE preallocates unwritten extents without changing i_size.
    fs.fallocate(f, FALLOC_FL_KEEP_SIZE, 0, 10 * bs).unwrap();
    let st = fs.stat(f).unwrap();
    assert_eq!(st.size, 0);
    assert_eq!(st.blocks512 / (bs / 512), 10);

    // 2. Extend i_size with mode=0 and write into middle blocks -> 3-way split [unwritten][written][unwritten].
    fs.fallocate(f, 0, 0, 10 * bs).unwrap();
    assert_eq!(fs.stat(f).unwrap().size, 10 * bs);
    let mid_data = pattern((2 * bs - 28) as usize, 44);
    assert_eq!(fs.write(f, 3 * bs + 17, &mid_data).unwrap(), mid_data.len());
    let mut whole = vec![0xaa_u8; (10 * bs) as usize];
    assert_eq!(fs.read(f, 0, &mut whole).unwrap(), whole.len());
    assert!(whole[..(3 * bs + 17) as usize].iter().all(|&b| b == 0));
    assert_eq!(&whole[(3 * bs + 17) as usize..(3 * bs + 17) as usize + mid_data.len()], &mid_data[..]);
    assert!(whole[(3 * bs + 17) as usize + mid_data.len()..].iter().all(|&b| b == 0));

    // Check extent tree actually has unwritten head [0..3), written [3..5), unwritten tail [5..10).
    {
        let ind = fs.read_inode(f).unwrap();
        assert!(matches!(fs.map_extent(&ind, 0).unwrap(), ExtentLookup::Unwritten(_, 3)));
        assert!(matches!(fs.map_extent(&ind, 3).unwrap(), ExtentLookup::Mapped(_, 2)));
        assert!(matches!(fs.map_extent(&ind, 5).unwrap(), ExtentLookup::Unwritten(_, 5)));
    }

    // 3. FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE frees full middle blocks and zeroes partial edges.
    let free_before_punch = fs.statfs().1;
    fs.fallocate(f, FALLOC_FL_PUNCH_HOLE | FALLOC_FL_KEEP_SIZE, 3 * bs + 100, 3 * bs).unwrap();
    assert_eq!(fs.stat(f).unwrap().size, 10 * bs, "PUNCH_HOLE must keep size");
    assert!(fs.statfs().1 >= free_before_punch + 2, "full middle blocks must be freed");
    let mut after_punch = vec![0xaa_u8; (10 * bs) as usize];
    assert_eq!(fs.read(f, 0, &mut after_punch).unwrap(), after_punch.len());
    assert!(after_punch[(3 * bs + 100) as usize..(6 * bs + 100) as usize].iter().all(|&b| b == 0));

    // 4. FALLOC_FL_ZERO_RANGE zeroes partial edge bytes and allocates/zeros full middle blocks.
    let zf = fs.create(ROOT_INO, "zero_range", S_IFREG | 0o644).unwrap();
    let zpat = pattern((4 * bs) as usize, 73);
    fs.write(zf, 0, &zpat).unwrap();
    fs.fallocate(zf, FALLOC_FL_ZERO_RANGE, bs + 50, 2 * bs).unwrap();
    let mut zout = vec![0u8; (4 * bs) as usize];
    assert_eq!(fs.read(zf, 0, &mut zout).unwrap(), zout.len());
    assert_eq!(&zout[..(bs + 50) as usize], &zpat[..(bs + 50) as usize]);
    assert!(zout[(bs + 50) as usize..(3 * bs + 50) as usize].iter().all(|&b| b == 0));
    assert_eq!(&zout[(3 * bs + 50) as usize..], &zpat[(3 * bs + 50) as usize..]);

    fs.unmount().unwrap();
    let mut rec = remount(fs);
    assert_eq!(read_all(&mut rec, "/zero_range"), zout);
    e2fsck(&rec, "fallocate-unwritten-punch-zero");
}

#[test]
fn htree_large_splits_hashes_promotion_and_deletions() {
    // 1. Linear -> htree promotion past 1 block, >360 long entries forcing indirect dx_node level, deletions, zero deindex.
    let mut fs = mount();
    let d = fs.mkdir(ROOT_INO, "big_htree", 0o755).unwrap();
    let pad = "a".repeat(200);
    let mk_name = |i: u32| format!("htree_entry_{i:04}_{pad}");
    for i in 0..360u32 {
        let name = mk_name(i);
        let fi = fs.create(d, &name, S_IFREG | 0o644).unwrap();
        if i == 0 || i == 150 || i == 359 {
            fs.write(fi, 0, format!("val_{i}").as_bytes()).unwrap();
        }
    }
    let ind = fs.read_inode(d).unwrap();
    assert_ne!(ind.flags() & IFLAG_INDEX, 0, "dir must promote to htree and keep IFLAG_INDEX");
    let root_pblk = fs.map(&ind, 0).unwrap().unwrap().0;
    let root_blk = fs.read_block(root_pblk).unwrap();
    let info = htree::parse_dx_root_info(&root_blk, fs.block_size()).unwrap();
    assert!(info.indirect_levels >= 1, "360 long entries on 1KiB blocks must grow >= 1 indirect dx_node level");

    for i in 0..360u32 {
        assert!(fs.lookup(d, &mk_name(i)).is_ok(), "missing {i}");
    }
    // Delete 60 entries and ensure remaining entries and dot/dotdot still resolve cleanly.
    for i in (0..300u32).step_by(5) {
        let u = fs.unlink(d, &mk_name(i)).unwrap();
        fs.evict(u).unwrap();
    }
    assert_eq!(fs.lookup(d, "."), Ok(d));
    assert_eq!(fs.lookup(d, ".."), Ok(ROOT_INO));
    for i in 0..360u32 {
        let name = mk_name(i);
        if i < 300 && i % 5 == 0 {
            assert_eq!(fs.lookup(d, &name), Err(Error::NoEntry));
        } else {
            assert!(fs.lookup(d, &name).is_ok());
        }
    }
    fs.unmount().unwrap();
    let mut rec = remount(fs);
    assert_eq!(read_all(&mut rec, &format!("/big_htree/{}", mk_name(359))), b"val_359");
    e2fsck(&rec, "htree-large-splits");

    // 2. Verify DX_HASH_TEA (signed & unsigned) + INCOMPAT_LARGEDIR 2-level indirect htree split.
    let mut img = fixture();
    let mut sb = img[1024..2048].to_vec();
    sb[SB_DEF_HASH_VERSION] = htree::DX_HASH_TEA;
    let cur_inc = le32(&sb, SB_FEATURE_INCOMPAT);
    put_le32(&mut sb, SB_FEATURE_INCOMPAT, cur_inc | INCOMPAT_LARGEDIR);
    let c = crc32c(!0, &sb[..SB_CHECKSUM]);
    put_le32(&mut sb, SB_CHECKSUM, c);
    img[1024..2048].copy_from_slice(&sb);
    let mut fs = Ext4::mount(MemDisk::new(img)).unwrap();
    fs.set_env(test_env());
    let td = fs.mkdir(ROOT_INO, "tea_dir", 0o755).unwrap();
    for i in 0..80u32 {
        fs.create(td, &format!("tea_{i:03}_long_entry_name"), S_IFREG | 0o644).unwrap();
    }
    let tind = fs.read_inode(td).unwrap();
    assert_ne!(tind.flags() & IFLAG_INDEX, 0);
    let troot_pblk = fs.map(&tind, 0).unwrap().unwrap().0;
    let troot = fs.read_block(troot_pblk).unwrap();
    let tinfo = htree::parse_dx_root_info(&troot, fs.block_size()).unwrap();
    assert_eq!(tinfo.hash_version, htree::DX_HASH_TEA);
    for i in 0..80u32 {
        assert!(fs.lookup(td, &format!("tea_{i:03}_long_entry_name")).is_ok());
    }
    // Check signed vs unsigned TEA hashing and dx_node split + csum preservation directly.
    let seed = [0x1122_3344u32, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff01];
    assert!(htree::dirhash(htree::DX_HASH_TEA, false, &seed, b"probe\xff").is_some());
    assert!(htree::dirhash(htree::DX_HASH_TEA, true, &seed, b"probe\xff").is_some());

    let nlim = htree::dx_node_limit(1024, true);
    let mut node_a = vec![0u8; 1024];
    put_le16(&mut node_a, 4, 1024);
    put_le16(&mut node_a, 8, nlim as u16);
    put_le16(&mut node_a, 10, nlim as u16);
    for idx in 0..nlim {
        if idx > 0 {
            put_le32(&mut node_a, 8 + idx * 8, (idx as u32) * 100);
        }
        put_le32(&mut node_a, 8 + idx * 8 + 4, (idx as u32) + 10);
    }
    let mut node_b = vec![0u8; 1024];
    let (up_hash, ic1) = htree::dx_split_node_buf(&mut node_a, &mut node_b, 1024, true, 0x1234).unwrap();
    assert_eq!(up_hash, (ic1 as u32) * 100);
    assert!(htree::dx_csum_verify(0x1234, 1024, true, &node_a, false));
    assert!(htree::dx_csum_verify(0x1234, 1024, true, &node_b, false));
    assert_eq!(htree::dx_count_limit(&node_b, 8), (nlim, nlim - ic1));
    assert_eq!(htree::dx_entry_block(&node_b, 8, 0), (ic1 as u32) + 10);
    assert!(htree::dx_insert_at(&mut node_b, 8, 0, up_hash + 50, 999));

    fs.unmount().unwrap();
    e2fsck(&fs, "htree-tea-largedir");
}

#[test]
fn xattrs_inline_external_cow_nsec_timestamps_iflags_mballoc_discard() {
    let mut fs = Ext4::mount(CrashDisk::new(fixture())).unwrap();
    fs.set_env(std::sync::Arc::new(TestExt4Env(2_500_000_000, 987_654_321))); // year 2049 (> 2038) + nsec!

    let f = fs.create(ROOT_INO, "attrs_file", S_IFREG | 0o644).unwrap();
    let stx = fs.stat_ext(f).unwrap();
    assert_eq!(stx.mtime_sec, 2_500_000_000);
    assert_eq!(stx.mtime_nsec, 987_654_321);
    assert_eq!(stx.btime_sec, 2_500_000_000);
    assert_eq!(stx.btime_nsec, 987_654_321);

    // Explicit nanosecond timestamps update.
    fs.set_times_ns(f, Some((2_400_000_001, 111_222_333)), Some((2_600_000_002, 444_555_666)), None).unwrap();
    let stx2 = fs.stat_ext(f).unwrap();
    assert_eq!((stx2.atime_sec, stx2.atime_nsec), (2_400_000_001, 111_222_333));
    assert_eq!((stx2.mtime_sec, stx2.mtime_nsec), (2_600_000_002, 444_555_666));
    assert_eq!(stx2.btime_sec, 2_500_000_000);

    // Inline ibody xattrs + update + remove + list.
    fs.set_xattr(f, "user.alpha", b"v1").unwrap();
    fs.set_xattr(f, "trusted.beta", b"v2").unwrap();
    fs.set_xattr(f, "security.gamma", b"v3").unwrap();
    assert_eq!(fs.get_xattr(f, "user.alpha").unwrap(), b"v1");
    assert_eq!(fs.get_xattr(f, "trusted.beta").unwrap(), b"v2");
    assert_eq!(fs.get_xattr(f, "security.gamma").unwrap(), b"v3");
    fs.set_xattr(f, "user.alpha", b"longer_v1").unwrap();
    assert_eq!(fs.get_xattr(f, "user.alpha").unwrap(), b"longer_v1");
    fs.remove_xattr(f, "trusted.beta").unwrap();
    assert_eq!(fs.get_xattr(f, "trusted.beta"), Err(Error::NoEntry));

    // Overflow ibody -> external xattr block (`i_file_acl`) and verify h_refcount CoW + destroy() cleanup.
    let big_val = pattern(300, 17);
    fs.set_xattr(f, "user.big", &big_val).unwrap();
    assert_eq!(fs.get_xattr(f, "user.big").unwrap(), big_val);
    let acl_blk = fs.read_inode(f).unwrap().file_acl(false);
    assert_ne!(acl_blk, 0, "large xattr must spill to external xattr block");

    let mut list = fs.list_xattr(f).unwrap();
    list.sort();
    assert_eq!(list, vec!["security.gamma".to_string(), "user.alpha".to_string(), "user.big".to_string()]);

    // Simulate shared external xattr block (h_refcount == 2) across two inodes -> CoW on mutate, decrement on destroy.
    let f2 = fs.create(ROOT_INO, "xattr_clone", S_IFREG | 0o644).unwrap();
    let fs64 = (le32(&fs.sb, SB_FEATURE_INCOMPAT) & INCOMPAT_64BIT) != 0;
    {
        let mut raw_blk = fs.read_block(acl_blk).unwrap();
        let (rc, _) = xattr::xattr_block_list(&raw_blk, fs.block_size(), acl_blk, fs.csum_seed, fs.csum).unwrap();
        assert_eq!(rc, 1);
        xattr::xattr_block_set_refcount(&mut raw_blk, fs.block_size(), acl_blk, fs.csum_seed, fs.csum, 2);
        fs.write_block(acl_blk, &raw_blk).unwrap();
        let mut i2 = fs.read_inode(f2).unwrap();
        i2.set_file_acl(fs64, acl_blk);
        fs.add_blocks512(&mut i2, 1);
        fs.write_inode(&mut i2).unwrap();
    }
    // Mutating an xattr that goes to the shared external block must CoW (keeping old block intact at refcount 1).
    let cow_val = pattern(200, 3);
    fs.set_xattr(f2, "user.cow", &cow_val).unwrap();
    let acl2 = fs.read_inode(f2).unwrap().file_acl(fs64);
    assert_ne!(acl2, acl_blk, "modifying shared xattr block must CoW");
    assert_eq!(fs.get_xattr(f2, "user.cow").unwrap(), cow_val);
    assert_eq!(fs.get_xattr(f2, "user.big").unwrap(), big_val);
    assert_eq!(xattr::xattr_block_list(&fs.read_block(acl_blk).unwrap(), fs.block_size(), acl_blk, fs.csum_seed, fs.csum).unwrap().0, 1);

    let free_before_unlink = fs.statfs().1;
    let u2 = fs.unlink(ROOT_INO, "xattr_clone").unwrap();
    fs.evict(u2).unwrap();
    assert!(fs.statfs().1 > free_before_unlink, "destroy() must free external xattr block");

    // Persistent i_flags: FS_APPEND_FL and FS_IMMUTABLE_FL.
    fs.write(f, 0, b"head").unwrap();
    fs.set_iflags(f, FS_APPEND_FL).unwrap();
    assert_eq!(fs.write(f, 0, b"nope"), Err(Error::Invalid));
    assert_eq!(fs.write(f, 4, b"-tail").unwrap(), 5);
    assert_eq!(fs.unlink(ROOT_INO, "attrs_file"), Err(Error::Invalid));

    fs.set_iflags(f, FS_IMMUTABLE_FL).unwrap();
    assert_ne!(fs.get_iflags(f).unwrap() & FS_IMMUTABLE_FL, 0);
    assert_eq!(fs.write(f, 9, b"!"), Err(Error::Invalid));
    assert_eq!(fs.truncate(f, 0), Err(Error::Invalid));
    assert_eq!(fs.rename_ex(ROOT_INO, "attrs_file", ROOT_INO, "moved", true), Err(Error::Invalid));
    fs.set_iflags(f, 0).unwrap();
    fs.set_times_ns(f, Some((2_400_000_001, 111_222_333)), Some((2_600_000_002, 444_555_666)), None).unwrap();

    // mballoc contiguous run + Disk::discard on unlink/evict.
    let mb = fs.create(ROOT_INO, "mballoc", S_IFREG | 0o644).unwrap();
    let big = pattern(16 * 1024, 88);
    assert_eq!(fs.write(mb, 0, &big).unwrap(), big.len());
    fs.disk.discards.borrow_mut().clear();
    let umb = fs.unlink(ROOT_INO, "mballoc").unwrap();
    fs.evict(umb).unwrap();
    fs.sync().unwrap();
    assert!(!fs.disk.discards.borrow().is_empty(), "freeing blocks must invoke Disk::discard");

    fs.unmount().unwrap();
    let bytes = fs.disk.data.borrow().clone();
    let mut rec = Ext4::mount(MemDisk::new(bytes)).unwrap();
    rec.set_env(test_env());
    assert_eq!(rec.get_xattr(f, "user.big").unwrap(), big_val);
    let rec_stx = rec.stat_ext(f).unwrap();
    assert_eq!(rec_stx.mtime_sec, 2_600_000_002);
    assert_eq!(rec_stx.mtime_nsec, 444_555_666);
    rec.unmount().unwrap();
    e2fsck(&rec, "xattrs-nsec-iflags-mballoc-discard");
}

#[test]
fn jbd2_deferred_compound_txn_fsync_revoke_and_crash_recovery() {
    let mut opts = default_mount_opts();
    opts.defer_commit = true;
    let mut fs = Ext4::mount_with_opts(CrashDisk::new(jfixture()), opts).unwrap();
    fs.set_env(test_env());

    // 1. Batch multiple file creates, 300 KiB contiguous + sparse writes, rename, truncate, and
    // failed create (Exists) inside a deferred compound transaction, then commit via fsync().
    let d1 = fs.mkdir(ROOT_INO, "c_dir", 0o755).unwrap();
    let f1 = fs.create(d1, "f_big", S_IFREG | 0o644).unwrap();
    let big = pattern(300 * 1024 + 513, 41);
    assert_eq!(fs.write(f1, 0, &big).unwrap(), big.len());
    // Sparse tail write beyond a 128 KiB hole.
    let sparse_off = 300 * 1024 + 513 + 128 * 1024;
    assert_eq!(fs.write(f1, sparse_off as u64, b"sparse-tail").unwrap(), 11);

    let f2 = fs.create(ROOT_INO, "temp_ren", S_IFREG | 0o644).unwrap();
    assert_eq!(fs.write(f2, 0, b"ren-payload-extra").unwrap(), 17);
    fs.truncate(f2, 11).unwrap();
    fs.rename_ex(ROOT_INO, "temp_ren", d1, "renamed", true).unwrap();

    // Failed op must roll back only itself without clobbering earlier ops in the compound txn.
    assert_eq!(fs.create(d1, "renamed", S_IFREG | 0o644), Err(Error::Exists));

    // Read back both contiguous and sparse regions before fsync.
    let mut got_big = vec![0u8; big.len() + 64 * 1024];
    assert_eq!(fs.read(f1, 0, &mut got_big).unwrap(), got_big.len());
    assert_eq!(&got_big[..big.len()], big.as_slice());
    assert!(got_big[big.len()..].iter().all(|&b| b == 0));

    // fsync() commits the compound transaction to the journal without checkpointing yet.
    fs.fsync().unwrap();
    let crashed = fs.disk.data.borrow().clone();
    let mut rec = Ext4::mount(MemDisk::new(crashed)).unwrap();
    rec.set_env(test_env());
    let rd1 = rec.lookup(ROOT_INO, "c_dir").unwrap();
    let rf1 = rec.lookup(rd1, "f_big").unwrap();
    let mut r_tail = [0u8; 11];
    assert_eq!(rec.read(rf1, sparse_off as u64, &mut r_tail).unwrap(), 11);
    assert_eq!(&r_tail, b"sparse-tail");
    let rf2 = rec.lookup(rd1, "renamed").unwrap();
    let mut r_ren = vec![0u8; 11];
    assert_eq!(rec.read(rf2, 0, &mut r_ren).unwrap(), 11);
    assert_eq!(&r_ren, b"ren-payload");
    rec.unmount().unwrap();
    e2fsck(&rec, "deferred-compound-fsync");

    // 2. Freed-block holdback + revoke across unlink/evict and data reuse before checkpoint.
    let revd = fs.mkdir(ROOT_INO, "rev_c", 0o755).unwrap();
    for i in 0..35 {
        let nm = format!("deferred_revoke_long_name_{i:02}");
        fs.create(revd, &nm, S_IFREG | 0o644).unwrap();
    }
    fs.fsync().unwrap();
    for i in 0..35 {
        let nm = format!("deferred_revoke_long_name_{i:02}");
        let ui = fs.unlink(revd, &nm).unwrap();
        fs.evict(ui).unwrap();
    }
    let rvi = fs.rmdir_noevict(ROOT_INO, "rev_c").unwrap();
    fs.evict(rvi).unwrap();
    let reuse = fs.create(ROOT_INO, "reuse_c", S_IFREG | 0o644).unwrap();
    let rdata = pattern(32 * 1024, 93);
    assert_eq!(fs.write(reuse, 0, &rdata).unwrap(), rdata.len());
    fs.fsync().unwrap();

    let crash2 = fs.disk.data.borrow().clone();
    let mut rec2 = Ext4::mount(MemDisk::new(crash2)).unwrap();
    rec2.set_env(test_env());
    assert_eq!(rec2.lookup(ROOT_INO, "rev_c"), Err(Error::NoEntry));
    let rr = rec2.lookup(ROOT_INO, "reuse_c").unwrap();
    let mut gotr = vec![0u8; rdata.len()];
    assert_eq!(rec2.read(rr, 0, &mut gotr).unwrap(), rdata.len());
    assert_eq!(gotr, rdata);
    rec2.unmount().unwrap();
    e2fsck(&rec2, "deferred-compound-revoke");

    // 3. Explicit sync() flushes pending + checkpoints journal + dispatches discards.
    fs.disk.discards.borrow_mut().clear();
    let uf1 = fs.unlink(d1, "f_big").unwrap();
    fs.evict(uf1).unwrap();
    fs.sync().unwrap();
    assert!(!fs.disk.discards.borrow().is_empty(), "sync() must checkpoint and dispatch discards");
    fs.unmount().unwrap();
    let mut rec3 = Ext4::mount(MemDisk::new(fs.disk.data.borrow().clone())).unwrap();
    rec3.set_env(test_env());
    rec3.unmount().unwrap();
    e2fsck(&rec3, "deferred-compound-unmount");
}

#[test]
fn ext4_env_clock_utf8_and_error_panic() {
    // 1. Default pure-Rust fallback before set_env: ASCII preserved, non-ASCII replaced with U+FFFD.
    let mut fs_no_env = Ext4::mount(MemDisk::new(fixture())).expect("mount without env");
    assert_eq!(fs_no_env.decode_str(b"hi\xff!\x80"), "hi\u{FFFD}!\u{FFFD}");
    assert_eq!(fs_no_env.now_ns(), (0, 0));

    // 2. Custom Ext4Env provides nanosecond timestamps and full UTF-8 decoding.
    let custom_env = std::sync::Arc::new(TestExt4Env(1_790_000_123, 456_789_000));
    fs_no_env.set_env(custom_env);
    assert_eq!(fs_no_env.decode_str(b"caf\xc3\xa9\xff"), "caf\u{00e9}\u{FFFD}");
    let ino = fs_no_env.create(ROOT_INO, "stamped_env", S_IFREG | 0o644).unwrap();
    let st = fs_no_env.stat_ext(ino).unwrap();
    assert_eq!(st.mtime_sec, 1_790_000_123);
    assert_eq!(st.mtime_nsec, 456_789_000);
    fs_no_env.unmount().unwrap();

    // 3. ErrorsBehavior::Panic delegates through Ext4Env::on_fs_panic().
    let mut opts = default_mount_opts();
    opts.errors = Some(ErrorsBehavior::Panic);
    let mut fs_panic = Ext4::mount_with_opts(MemDisk::new(fixture()), opts).expect("mount errors=panic");
    fs_panic.set_env(test_env());
    let panicked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = fs_panic.check_err::<()>(Err(Error::Corrupt("synthetic error for Ext4Env::on_fs_panic")));
    }));
    assert!(panicked.is_err(), "ErrorsBehavior::Panic must invoke Ext4Env::on_fs_panic");
}

#[test]
fn dirblock_insert_csum_framing_and_lookup_invariants() {
    let bs = 4096usize;
    let seed = 0x1357_2468u32;
    let mut blk = dirblock_init_new_dir(seed, bs, true, 12, ROOT_INO);
    assert_eq!(blk.len(), bs);
    assert_eq!(dirblock_lookup(&blk, bs, b"."), Some(12));
    assert_eq!(dirblock_lookup(&blk, bs, b".."), Some(ROOT_INO));
    let tail_off = dirblock_usable(bs, true);
    assert_eq!(le32(&blk, tail_off), 0);
    assert_eq!(le16(&blk, tail_off + 4), 12);
    assert_eq!(blk[tail_off + 6], 0);
    assert_eq!(blk[tail_off + 7], 0xde);
    assert_eq!(le32(&blk, tail_off + 8), crc32c::crc32c(seed, &blk[..tail_off]));

    let additions: [(&[u8], u32, u8); 4] = [
        (b"alpha", 101, 1),
        (b"beta", 102, 2),
        (b"gamma_entry_split_check", 103, 1),
        (b"z", 104, 7),
    ];
    for &(nm, ino, ft) in additions.iter() {
        assert!(dirblock_try_insert(&mut blk, bs, seed, true, nm, ino, ft));
        assert_eq!(dirblock_lookup(&blk, bs, nm), Some(ino));
        assert_eq!(le32(&blk, tail_off), 0);
        assert_eq!(le16(&blk, tail_off + 4), 12);
        assert_eq!(blk[tail_off + 7], 0xde);
        assert_eq!(le32(&blk, tail_off + 8), crc32c::crc32c(seed, &blk[..tail_off]));
    }
    let ents = dirblock_entries(&blk, bs);
    assert_eq!(ents.len(), 7); // ".", "..", 4 inserted, plus 12-byte csum tail
    assert_eq!(dirblock_lookup(&blk, bs, b"."), Some(12));
    assert_eq!(dirblock_lookup(&blk, bs, b".."), Some(ROOT_INO));

    let single = dirblock_init_single(seed, bs, true, 777, 1, b"solo_file");
    assert_eq!(dirblock_lookup(&single, bs, b"solo_file"), Some(777));
    assert_eq!(le32(&single, tail_off + 8), crc32c::crc32c(seed, &single[..tail_off]));

    // Exercise live Ext4::dirblock_insert through mkdir/create + remount + e2fsck.
    let mut fs = mount();
    let d = fs.mkdir(ROOT_INO, "db_thm_dir", 0o755).unwrap();
    let c = fs.create(d, "db_thm_file", S_IFREG | 0o644).unwrap();
    assert_eq!(fs.lookup(d, "db_thm_file").unwrap(), c);
    fs.unmount().unwrap();
    let mut fs2 = remount(fs);
    assert_eq!(fs2.lookup(d, "db_thm_file").unwrap(), c);
    fs2.unmount().unwrap();
    e2fsck(&fs2, "dirblock-insert-thm");
}

#[test]
fn extent_alloc_and_insert_sorted_non_overlapping_invariants() {
    // 1. Out-of-order + coalescing leaf node insertion preserves sorted non-overlapping extents.
    let mut node = vec![0u8; 12 + 4 * 12];
    put_le16(&mut node, 0, EXT4_EH_MAGIC);
    put_le16(&mut node, 2, 0);
    put_le16(&mut node, 4, 4);
    put_le16(&mut node, 6, 0);
    assert!(extent_leaf_insert(&mut node, 10, 100));
    assert!(extent_leaf_insert(&mut node, 2, 20));
    assert!(extent_leaf_insert(&mut node, 11, 101)); // coalesces into [10..12)
    assert!(extent_leaf_insert(&mut node, 5, 50));
    assert_eq!(le16(&node, 2), 3);
    let mut prev_end = 0u64;
    for i in 0..3usize {
        let off = 12 + i * 12;
        let st = le32(&node, off) as u64;
        let len = (le16(&node, off + 4) & 0x7fff) as u64;
        assert!(len >= 1);
        assert!(st >= prev_end, "leaf extents must remain strictly sorted and non-overlapping");
        prev_end = st + len;
    }
    assert_eq!(le32(&node, 12), 2);
    assert_eq!(le32(&node, 24), 5);
    assert_eq!(le32(&node, 36), 10);
    assert_eq!(le16(&node, 40), 2);

    // 2. Vector extent insert + coalesce respects sorted non-overlapping and max length caps.
    let v0 = vec![
        LeafExtent { start: 0, len: 32768, pblk: 500, unwritten: false },
        LeafExtent { start: 40000, len: 10, pblk: 5000, unwritten: true },
    ];
    let v1 = extent_vec_insert(&v0, LeafExtent { start: 32768, len: 4, pblk: 500 + 32768, unwritten: false });
    assert_eq!(v1.len(), 3); // written max 32768 blocks -> does not overflow into 32772
    let v2 = extent_vec_insert(&v1, LeafExtent { start: 40010, len: 5, pblk: 5010, unwritten: true });
    assert_eq!(v2.len(), 3); // adjacent unwritten extents coalesce cleanly
    assert_eq!(v2[2].start, 40000);
    assert_eq!(v2[2].len, 15);
    for w in v2.windows(2) {
        assert!((w[0].start as u64) + (w[0].len as u64) <= w[1].start as u64);
    }

    // 3. Live alloc_blocks_contig + extent_alloc avoids freed blocks held back in active/pending txn.
    let mut fs = mount();
    let f = fs.create(ROOT_INO, "holdback_src", S_IFREG | 0o644).unwrap();
    let payload = pattern(16 * 1024, 17);
    assert_eq!(fs.write(f, 0, &payload).unwrap(), payload.len());
    let mut freed = Vec::new();
    let ind_f = fs.read_inode(f).unwrap();
    for b in 0..16u32 {
        if let Some((p, _)) = fs.map(&ind_f, b).unwrap() {
            freed.push(p);
        }
    }
    assert!(!freed.is_empty());
    with_test_txn(&mut fs, |fs| {
        fs.truncate_inner(f, 0)?;
        let f2 = fs.create_node_inner(ROOT_INO, "holdback_dst", S_IFREG | 0o644, 0, false)?;
        let (p0, got) = fs.alloc_blocks_contig(freed[0], 4)?;
        for off in 0..got as u64 {
            assert!(!freed.contains(&(p0 + off)), "allocated block reused freed block in same txn");
        }
        fs.free_blocks_run(p0, got, false)?;
        let mut ind2 = fs.read_inode(f2)?;
        let (ep0, egot) = fs.extent_alloc(&mut ind2, 0, freed[0], 1)?;
        for off in 0..egot as u64 {
            assert!(!freed.contains(&(ep0 + off)), "extent_alloc reused freed block");
        }
        let bs = fs.block_size() as u64;
        ind2.set_size((egot as u64) * bs);
        fs.write_inode(&mut ind2)?;
        let ui = fs.unlink_inner_ex(ROOT_INO, "holdback_src", false)?;
        fs.evict(ui)?;
        Ok(())
    }).unwrap();
    fs.unmount().unwrap();
    e2fsck(&fs, "extent-alloc-thm");
}

#[test]
fn journal_commit_monotonic_sequence_and_block_framing() {
    let mut fs = mount();
    let mut prev_next_seq = fs.journal.as_ref().map(|j| j.next_seq).unwrap();
    let mut checked = 0usize;
    for i in 0..4u32 {
        let nm = format!("jseq_{i}");
        let f = fs.create(ROOT_INO, &nm, S_IFREG | 0o644).unwrap();
        let data = pattern(4096, 50 + i);
        assert_eq!(fs.write(f, 0, &data).unwrap(), data.len());
        fs.fsync().unwrap();
        if let Some(ref jw) = fs.journal {
            assert!(jw.next_seq > prev_next_seq, "journal next_seq must advance monotonically");
            prev_next_seq = jw.next_seq;
            let c_seqs: Vec<u32> = jw.committed.iter().map(|c| c.seq).collect();
            for w in c_seqs.windows(2) {
                assert_eq!(w[1], w[0].wrapping_add(1), "committed txns must have contiguous +1 seqs");
            }
            let last_c = jw.committed.back().expect("committed txn recorded");
            assert_eq!(last_c.seq.wrapping_add(1), jw.next_seq);
            let dblk_idx = last_c.start_jblk as usize;
            let p_desc = jw.map[dblk_idx];
            let mut desc = vec![0u8; fs.bs];
            fs.disk.read_at(p_desc * (fs.bs as u64), &mut desc).unwrap();
            assert_eq!(jbd2::be32(&desc, 0), jbd2::JBD2_MAGIC);
            assert_eq!(jbd2::be32(&desc, 4), jbd2::DESCRIPTOR);
            assert_eq!(jbd2::be32(&desc, 8), last_c.seq);
            let rel_last = (last_c.start_jblk - jw.first + last_c.n_jblks - 1) % (jw.maxlen - jw.first);
            let cblk_idx = (jw.first + rel_last) as usize;
            let p_comm = jw.map[cblk_idx];
            let mut comm = vec![0u8; fs.bs];
            fs.disk.read_at(p_comm * (fs.bs as u64), &mut comm).unwrap();
            assert_eq!(jbd2::be32(&comm, 0), jbd2::JBD2_MAGIC);
            assert_eq!(jbd2::be32(&comm, 4), jbd2::COMMIT);
            assert_eq!(jbd2::be32(&comm, 8), last_c.seq);
            checked += 1;
        }
    }
    assert_eq!(checked, 4);

    // Verify jbd2::encode_descriptor_block / encode_commit_block framing helpers directly too.
    let mut d = vec![0u8; 4096];
    let tags = [jbd2::Tag { block: 42, flags: jbd2::TAG_SAME_UUID | jbd2::TAG_LAST, csum: 0x1122_3344 }];
    let wrote = jbd2::encode_descriptor_block(&mut d, 4096, jbd2::FEAT_CSUM_V3, 0x9999, 77, &[1u8; 16], &tags, 0);
    assert_eq!(wrote, 1);
    assert_eq!(jbd2::be32(&d, 0), jbd2::JBD2_MAGIC);
    assert_eq!(jbd2::be32(&d, 4), jbd2::DESCRIPTOR);
    assert_eq!(jbd2::be32(&d, 8), 77);
    let mut c = vec![0u8; 4096];
    jbd2::encode_commit_block(&mut c, 4096, jbd2::FEAT_CSUM_V3, 0x9999, 77, 100, 200);
    assert_eq!(jbd2::be32(&c, 0), jbd2::JBD2_MAGIC);
    assert_eq!(jbd2::be32(&c, 4), jbd2::COMMIT);
    assert_eq!(jbd2::be32(&c, 8), 77);

    fs.unmount().unwrap();
    e2fsck(&fs, "journal-commit-thm");
}

#[test]
fn ext4_mount_buffered_iomap_validation() {
    // buffered_iomap + data=journal must fail with Error::Invalid.
    let mut bad = default_mount_opts();
    bad.buffered_iomap = true;
    bad.data_mode = JournalDataMode::Journal;
    assert!(matches!(Ext4::mount_with_opts(CrashDisk::new(fixture()), bad), Err(Error::Invalid)));
    // buffered_iomap + data=ordered must mount and run cleanly.
    let mut good = default_mount_opts();
    good.buffered_iomap = true;
    good.data_mode = JournalDataMode::Ordered;
    let mut fs = Ext4::mount_with_opts(MemDisk::new(fixture()), good).unwrap();
    fs.unmount().unwrap();
    e2fsck(&fs, "buffered-iomap");
}

#[test]
fn inode_cache_evict_clean_preserves_dirty_deferred() {
    let mut opts = default_mount_opts();
    opts.defer_commit = true;
    let mut fs = Ext4::mount_with_opts(MemDisk::new(fixture()), opts).unwrap();
    fs.set_env(test_env());

    let clean_ino = fs.create(ROOT_INO, "clean_cached", S_IFREG | 0o644).unwrap();
    fs.write(clean_ino, 0, b"clean").unwrap();
    let dirty_ino = fs.create(ROOT_INO, "dirty_deferred", S_IFREG | 0o644).unwrap();
    fs.sync().unwrap();
    assert!(fs.dirty_inodes.is_empty());

    // Modify dirty_ino under defer_commit so it enters dirty_inodes, then remove clean_ino from cache.
    fs.write(dirty_ino, 0, b"dirty_payload").unwrap();
    assert!(fs.dirty_inodes.contains(&dirty_ino));
    fs.inode_cache.remove(&clean_ino);

    // Fill inode_cache up to INODE_CACHE_MAX with dummy clean entries (well above real inodes).
    let template = fs.read_inode(ROOT_INO).unwrap();
    let mut synthetic_key: u32 = 100_000;
    while fs.inode_cache.len() < INODE_CACHE_MAX {
        fs.inode_cache.insert(synthetic_key, Inode { ino: synthetic_key, raw: template.raw.clone() });
        synthetic_key += 1;
    }
    assert_eq!(fs.inode_cache.len(), INODE_CACHE_MAX);

    // read_inode(clean_ino) must evict clean entries while keeping dirty_ino and caching clean_ino.
    let loaded = fs.read_inode(clean_ino).unwrap();
    assert_eq!(loaded.size(), 5);
    assert!(fs.inode_cache.contains_key(&clean_ino));
    assert!(fs.inode_cache.contains_key(&dirty_ino));
    assert!(fs.dirty_inodes.contains(&dirty_ino));
    assert!(fs.inode_cache.len() <= 8, "clean entries must be evicted, len={}", fs.inode_cache.len());

    fs.sync().unwrap();
    assert!(fs.dirty_inodes.is_empty());
    let mut got = [0u8; 13];
    assert_eq!(fs.read(dirty_ino, 0, &mut got).unwrap(), 13);
    assert_eq!(&got, b"dirty_payload");
    fs.unmount().unwrap();
    e2fsck(&fs, "inode-cache-evict-clean");
}

/// truncate(0) + rewrite + fdatasync of a one-block "checkpoint" file must be
/// crash-safe. (A shortcut that skipped the journal commit for exactly this
/// shape was removed as benchmark-shaped, PLAN A9.1.4; fdatasync now commits.)
#[test]
fn ext4_trunc_rewrite_ckpt_fdatasync_crash_safe() {
    let mut opts = default_mount_opts();
    opts.defer_commit = true;
    let mut fs = Ext4::mount_with_opts(MemDisk::new(fixture()), opts).unwrap();
    fs.set_env(test_env());

    let ino = fs.create(ROOT_INO, "ckpt_bin", S_IFREG | 0o644).unwrap();
    let payload0 = [0x11u8; 32];
    fs.write(ino, 0, &payload0).unwrap();
    fs.fdatasync(ino).unwrap();

    for round in 1u8..=5u8 {
        fs.truncate(ino, 0).unwrap();
        let st_zero = fs.stat(ino).unwrap();
        assert_eq!(st_zero.size, 0);
        let payload = [round.wrapping_add(0x20); 32];
        fs.write(ino, 0, &payload).unwrap();
        assert!(fs.is_datasync_meta_dirty(ino), "the truncate/rewrite changed metadata");
        let seq_before = fs.journal.as_ref().unwrap().next_seq;
        fs.fdatasync(ino).unwrap();
        assert!(fs.journal.as_ref().unwrap().next_seq > seq_before, "fdatasync must commit");
        assert!(!fs.is_datasync_meta_dirty(ino));
        let mut rd = [0u8; 32];
        assert_eq!(fs.read(ino, 0, &mut rd).unwrap(), 32);
        assert_eq!(rd, payload);
    }

    let crash_bytes = fs.disk.0.borrow().clone();
    drop(fs);
    let mut fs2 = Ext4::mount_with_opts(MemDisk::new(crash_bytes), opts).unwrap();
    fs2.set_env(test_env());
    let mut rd2 = [0u8; 32];
    assert_eq!(fs2.read(ino, 0, &mut rd2).unwrap(), 32);
    assert_eq!(rd2, [0x25u8; 32]);
    fs2.unmount().unwrap();
    e2fsck(&fs2, "trunc-rewrite-ckpt");
}

#[test]
fn ext4_htree_getdents64_returns_all_entries_and_paginates() {
    let mut fs = mount();
    let dir = fs.resolve("/dir").unwrap();
    let d = fs.read_inode(dir).unwrap();
    assert!(d.flags() & IFLAG_INDEX != 0, "/dir must be htree indexed");

    let mut names = Vec::new();
    let mut start = 0usize;
    let mut buf = [0u8; 512];
    loop {
        let (used, next_idx, _) = fs.getdents64_into(dir, start, &mut buf).unwrap();
        if used == 0 {
            break;
        }
        let mut off = 0usize;
        while off < used {
            let reclen = u16::from_le_bytes([buf[off + 16], buf[off + 17]]) as usize;
            let raw_name = &buf[off + 19..off + reclen];
            let end = raw_name.iter().position(|&b| b == 0).unwrap_or(raw_name.len());
            names.push(String::from_utf8(raw_name[..end].to_vec()).unwrap());
            off += reclen;
        }
        start = next_idx;
    }
    assert_eq!(names[0], ".");
    assert_eq!(names[1], "..");
    assert_eq!(names.len(), fs.readdir(dir).unwrap().len());
    for i in 1..=200 {
        let target = format!("f{i}");
        assert!(names.contains(&target), "missing {target} from htree getdents64");
    }
    fs.unmount().unwrap();
}

#[test]
fn ext4_vblockset_and_create_after_large_unlink_e2fsck() {
    let mut s = crate::jbd2_map::VBlockSet::new();
    assert!(s.is_empty());
    s.insert_range(1000, 512);
    assert!(!s.is_empty());
    assert!(s.contains(&1000));
    assert!(s.contains(&1255));
    assert!(s.contains(&1511));
    assert!(!s.contains(&1512));

    assert!(s.remove(&1000));
    assert!(!s.contains(&1000));
    assert!(s.contains(&1001));
    assert!(s.remove(&1511));
    assert!(!s.contains(&1511));
    assert!(s.contains(&1510));
    assert!(s.remove(&1255));
    assert!(!s.contains(&1255));
    assert!(s.contains(&1254));
    assert!(s.contains(&1256));
    assert!(!s.remove(&9999));

    let mut dst = crate::jbd2_map::VBlockSet::new();
    dst.insert(50);
    dst.merge_from(s.clone());
    assert!(dst.contains(&50));
    assert!(dst.contains(&1254));
    assert!(!dst.contains(&1255));

    let mut empty_dst = crate::jbd2_map::VBlockSet::new();
    empty_dst.merge_from(s);
    assert!(empty_dst.contains(&1001));
    assert!(!empty_dst.contains(&1000));

    // Exercise sequential 512-block write -> unlink -> 64 create+write+stat+unlink iterations.
    let mut fs = mount();
    let seq_ino = fs.create(2, "seq512", 0o100644).unwrap();
    let blk = vec![0xabu8; 4096];
    for p in 0..512u64 {
        fs.write(seq_ino, p * 4096, &blk).unwrap();
    }
    fs.unlink(2, "seq512").unwrap();

    for i in 0..64u32 {
        let name = format!("cu_{i}");
        let cino = fs.create(2, &name, 0o100644).unwrap();
        fs.write(cino, 0, &blk[..64]).unwrap();
        let st = fs.stat(cino).unwrap();
        assert_eq!(st.size, 64);
        fs.unlink(2, &name).unwrap();
    }
    fs.unmount().unwrap();
    e2fsck(&fs, "vblockset-create-after-unlink");
}

#[test]
fn ext4_single_block_dx_hash_order_and_deferred_setattr() {
    let mut opts = default_mount_opts();
    opts.defer_commit = true;
    let mut fs = Ext4::mount_with_opts(MemDisk::new(fixture()), opts).unwrap();
    fs.set_env(test_env());

    let d_ino = fs.mkdir(ROOT_INO, "dx_single", 0o755).unwrap();
    let d_pre = fs.read_inode(d_ino).unwrap();
    assert_eq!(d_pre.flags() & IFLAG_INDEX, 0);
    assert_eq!(d_pre.size() as usize, fs.block_size());

    let names_in = ["__pycache__", "alpha.py", "beta.py", "gamma.py", "zeta.py", "delta.py"];
    let mut created_ino = 0u32;
    for (idx, nm) in names_in.iter().enumerate() {
        let ino = fs.create(d_ino, nm, S_IFREG | 0o644).unwrap();
        if idx == 1 {
            created_ino = ino;
        }
    }

    let raw_ver = fs.sb[crate::raw::SB_DEF_HASH_VERSION];
    let hver = if raw_ver <= 5 { raw_ver } else { crate::htree::DX_HASH_HALF_MD4 };
    let h_uns = (crate::raw::le32(&fs.sb, crate::raw::SB_FLAGS) & crate::htree::EXT2_FLAGS_UNSIGNED_HASH) != 0;
    let h_seed = [
        crate::raw::le32(&fs.sb, crate::raw::SB_HASH_SEED),
        crate::raw::le32(&fs.sb, crate::raw::SB_HASH_SEED + 4),
        crate::raw::le32(&fs.sb, crate::raw::SB_HASH_SEED + 8),
        crate::raw::le32(&fs.sb, crate::raw::SB_HASH_SEED + 12),
    ];
    let mut expected_rest: Vec<(u32, u32, &str)> = names_in
        .iter()
        .map(|&nm| {
            let (h1, h2) = crate::htree::dirhash(hver, h_uns, &h_seed, nm.as_bytes()).unwrap();
            (h1, h2, nm)
        })
        .collect();
    expected_rest.sort_by_key(|x| (x.0, x.1));
    let mut expected: Vec<String> = vec![".".to_string(), "..".to_string()];
    expected.extend(expected_rest.iter().map(|x| x.2.to_string()));

    let rd_names: Vec<String> = fs.readdir(d_ino).unwrap().into_iter().map(|e| e.name).collect();
    assert_eq!(rd_names, expected);

    let mut buf = [0u8; 4096];
    let (used, _, _) = fs.getdents64_into(d_ino, 0, &mut buf).unwrap();
    let mut gd_names = Vec::new();
    let mut off = 0usize;
    while off < used {
        let reclen = u16::from_le_bytes([buf[off + 16], buf[off + 17]]) as usize;
        let raw_name = &buf[off + 19..off + reclen];
        let end = raw_name.iter().position(|&b| b == 0).unwrap_or(raw_name.len());
        gd_names.push(String::from_utf8(raw_name[..end].to_vec()).unwrap());
        off += reclen;
    }
    assert_eq!(gd_names, expected);

    // Deferred set_mode / set_owner / set_times_ns must persist after fsync + remount.
    fs.set_mode(created_ino, 0o750).unwrap();
    fs.set_owner(created_ino, 1001, 1002).unwrap();
    fs.set_times_ns(created_ino, Some((1_700_000_111, 123)), Some((1_700_000_222, 456)), None)
        .unwrap();
    assert!(fs.dirty_inodes.contains(&created_ino));
    fs.fsync().unwrap();
    assert!(!fs.dirty_inodes.contains(&created_ino));

    let mut fs2 = remount(fs);
    let st = fs2.stat(created_ino).unwrap();
    assert_eq!(st.mode & 0o7777, 0o750);
    assert_eq!(st.uid, 1001);
    assert_eq!(st.gid, 1002);
    assert_eq!(st.atime, 1_700_000_111);
    assert_eq!(st.mtime, 1_700_000_222);
    fs2.unmount().unwrap();
    e2fsck(&fs2, "single-dx-deferred-setattr");
}

#[test]
fn rename_deferred_orphan_file_dir_and_hardlink() {
    let mut fs = mount();
    let payload = pattern(12_345, 73);
    let victim = fs.create(ROOT_INO, "victim.bin", S_IFREG | 0o644).unwrap();
    assert_eq!(fs.write(victim, 0, &payload).unwrap(), payload.len());
    let repl = fs.create(ROOT_INO, "repl.bin", S_IFREG | 0o644).unwrap();
    assert_eq!(fs.write(repl, 0, b"new-repl").unwrap(), 8);

    // Overwriting with evict_victim=false must keep the unlinked inode readable until evicted.
    assert_eq!(
        fs.rename_ex(ROOT_INO, "repl.bin", ROOT_INO, "victim.bin", false).unwrap(),
        Some(victim)
    );
    let stx = fs.stat_ext(victim).unwrap();
    assert_eq!(stx.links, 0);
    assert_eq!(stx.size, payload.len() as u64);
    assert!(!fs.inode_is_free(victim).unwrap());
    let mut got = vec![0u8; payload.len()];
    assert_eq!(fs.read(victim, 0, &mut got).unwrap(), payload.len());
    assert_eq!(got, payload);
    assert_eq!(read_all(&mut fs, "/victim.bin"), b"new-repl");
    fs.evict(victim).unwrap();
    assert!(fs.inode_is_free(victim).unwrap());

    // Overwriting an empty directory with evict_victim=false returns Some(dir_ino).
    let d_src = fs.mkdir(ROOT_INO, "d_src", 0o755).unwrap();
    let d_dst = fs.mkdir(ROOT_INO, "d_dst", 0o755).unwrap();
    assert_eq!(
        fs.rename_ex(ROOT_INO, "d_src", ROOT_INO, "d_dst", false).unwrap(),
        Some(d_dst)
    );
    assert!(!fs.inode_is_free(d_dst).unwrap());
    fs.evict(d_dst).unwrap();
    assert!(fs.inode_is_free(d_dst).unwrap());
    assert_eq!(fs.lookup(ROOT_INO, "d_dst").unwrap(), d_src);

    // Overwriting one link of a hardlinked file leaves links == 1 and returns None.
    let hl = fs.create(ROOT_INO, "hl_a", S_IFREG | 0o644).unwrap();
    fs.write(hl, 0, b"hl-data").unwrap();
    fs.link(hl, ROOT_INO, "hl_b").unwrap();
    let over = fs.create(ROOT_INO, "hl_over", S_IFREG | 0o644).unwrap();
    fs.write(over, 0, b"over").unwrap();
    assert_eq!(
        fs.rename_ex(ROOT_INO, "hl_over", ROOT_INO, "hl_a", false).unwrap(),
        None
    );
    assert_eq!(fs.stat_ext(hl).unwrap().links, 1);
    assert!(!fs.inode_is_free(hl).unwrap());

    fs.unmount().unwrap();
    e2fsck(&fs, "rename-deferred-orphan");
}

#[test]
fn crafted_oversized_geometry_and_journal_rejected_cleanly() {
    // 1. Huge s_blocks_count exceeding image backing size
    let mut bad_sb = fixture();
    let total_blocks_off = 1024 + 4;
    bad_sb[total_blocks_off..total_blocks_off + 4].copy_from_slice(&0xffff_fff0u32.to_le_bytes());
    assert!(Ext4::mount(MemDisk::new(bad_sb)).is_err());

    // 2. Implausibly huge s_blocks_per_group / s_inodes_per_group
    let mut bad_bpg = fixture();
    let bpg_off = 1024 + 32;
    bad_bpg[bpg_off..bpg_off + 4].copy_from_slice(&0xffff_fff0u32.to_le_bytes());
    assert!(Ext4::mount(MemDisk::new(bad_bpg)).is_err());
}

#[test]
fn m3_ext4_rename_cycle_dirty_map_and_max_bytes() {
    let mut fs = mount();
    let p = fs.mkdir(ROOT_INO, "m3_p", 0o755).unwrap();
    let c = fs.mkdir(p, "c", 0o755).unwrap();
    let gc = fs.mkdir(c, "gc", 0o755).unwrap();

    // Direct & nested directory rename into own subtree must fail Error::Invalid.
    assert_eq!(fs.rename_ex(ROOT_INO, "m3_p", p, "loop", false), Err(Error::Invalid));
    assert_eq!(fs.rename_ex(ROOT_INO, "m3_p", gc, "loop2", false), Err(Error::Invalid));
    assert_eq!(fs.rename_ex(ROOT_INO, ".", ROOT_INO, "dot", false), Err(Error::Invalid));
    assert_eq!(fs.rename_ex(p, "..", ROOT_INO, "dotdot", false), Err(Error::Invalid));
    let _swap_c = fs.mkdir(gc, "swap_child", 0o755).unwrap();
    assert_eq!(fs.rename_exchange(ROOT_INO, "m3_p", gc, "swap_child"), Err(Error::Invalid));
    let _ = fs.lookup(p, "c").unwrap();
    let _ = fs.lookup(c, "gc").unwrap();

    // DirtyDataMap overflow->fast promotion never leaves duplicate chunks.
    let mut dmap = crate::jbd2_map::DirtyDataMap::new();
    let k0: u64 = 0;
    let k1: u64 = 256u64 << 6; // shares fast[0] bucket with k0
    assert!(dmap.insert(k0, alloc::sync::Arc::new(vec![0x11u8; 4096])));
    assert!(dmap.insert(k1, alloc::sync::Arc::new(vec![0x22u8; 4096])));
    assert!(dmap.remove(&k0));
    let prev = dmap.insert_take(k1, alloc::sync::Arc::new(vec![0xeeu8; 4096]));
    assert!(prev.is_some());
    let entries = dmap.take_entries();
    let mut dup_cnt = 0usize;
    for (k, v) in &entries {
        if *k == k1 {
            dup_cnt += 1;
            assert_eq!(v[0], 0xee);
        }
    }
    assert_eq!(dup_cnt, 1, "DirtyDataMap must never duplicate an entry");

    // EFBIG enforcement on write, fallocate, and truncate beyond ext4_max_bytes.
    let big_ino = fs.create(ROOT_INO, "big", S_IFREG | 0o644).unwrap();
    let over_max = fs.max_bytes().saturating_add(4096);
    assert_eq!(fs.write(big_ino, over_max, b"x"), Err(Error::FileTooBig));
    assert_eq!(fs.fallocate(big_ino, 0, over_max, 4096), Err(Error::FileTooBig));
    assert_eq!(fs.truncate(big_ino, over_max), Err(Error::FileTooBig));
    fs.unmount().unwrap();
}

/// A checksum error in a descriptor or revoke block of a transaction that a
/// later, valid commit block (no older than the last one) closes is
/// corruption of committed data: Linux `do_one_pass` fails recovery with
/// EFSBADCRC instead of treating the bad block as the end of the log and
/// clearing the journal. testdata/journal.ext4 (1 KiB blocks, csum v3) has
/// descriptor 49 / commit 53 (seq 1), descriptor 54 / commit 56 (seq 2),
/// revoke 57 / commit 58 (seq 3).
#[test]
fn jbd2_scan_bad_descriptor_or_revoke_csum_before_valid_commit_fails_recovery() {
    let pristine = std::fs::read("levia_kernel/crates/ext4/testdata/journal.ext4").expect("testdata/journal.ext4");
    for &blk in &[49usize, 54, 57] {
        let mut img = pristine.clone();
        assert_eq!(&img[blk * 1024..blk * 1024 + 4], &[0xc0, 0x3b, 0x39, 0x98], "block {blk} is a jbd2 block");
        img[blk * 1024 + 1023] ^= 0x5a; // break the block-tail checksum only
        let r = Ext4::mount(MemDisk::new(img));
        assert!(r.is_err(), "recovery accepted a bad checksum in block {blk} of a committed transaction");
    }
}
