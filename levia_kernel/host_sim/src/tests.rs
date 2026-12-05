// SPDX-License-Identifier: Apache-2.0
use super::*;

#[test]
fn host_sim_vfs_ext4_overlay_fuzz_and_dac() {
    let img = std::fs::read("levia_kernel/crates/ext4/testdata/small.ext4")
        .expect("read small.ext4 fixture");
    let mut sim = VfsSim::new(Some(img)).expect("init VfsSim");

    let hello = sim.vfs.read_file(sim.root, "/mnt/ext4/HELLO").unwrap();
    assert_eq!(hello, b"hello-from-ext4-on-virtio-blk\n");

    let low = sim.vfs.read_file(sim.root, "/ovl/mnt/base.txt").unwrap();
    assert_eq!(low, b"lower-v1");
    sim.vfs.write_file(sim.root, "/ovl/mnt/base.txt", b"upper-v2").unwrap();
    assert_eq!(sim.vfs.read_file(sim.root, "/ovl/mnt/base.txt").unwrap(), b"upper-v2");
    assert_eq!(sim.vfs.read_file(sim.root, "/ovl/low/base.txt").unwrap(), b"lower-v1");

    let fd = sim.sys_open("/ovl/mnt/base.txt", true).unwrap();
    sim.sys_close(fd).unwrap();

    sim.fuzz_ops("/tmp/fuzz_ram", 42, 120).unwrap();
    sim.fuzz_ops("/mnt/ext4/fuzz_e4", 43, 80).unwrap();
    sim.fuzz_ops("/ovl/mnt/fuzz_ovl", 44, 80).unwrap();

    let mut ll = landlock::Landlock::new();
    let layer = landlock::LandlockLayer {
        domain_id: 1,
        handled_fs: 0xFFFF,
        handled_net: 0,
        scoped: 0,
        quiet_fs: 0,
        quiet_net: 0,
        quiet_scoped: 0,
        handled_permissions: 0,
        allowed_ns_types: 0,
        quiet_ns_types: 0,
        allowed_caps: 0,
        quiet_caps: 0,
        path_rules: vec![(b"/mnt/ext4".to_vec(), 0x04)],
        net_rules: Vec::new(),
    };
    ll.restrict(layer).unwrap();
    assert!(ll.check_access(b"/mnt/ext4/HELLO", 0x04).is_ok());
    assert!(ll.check_access(b"/etc/passwd", 0x04).is_err());
}

#[test]
fn host_sim_mm_sched_net_deterministic() {
    let ops = run_mm_sim(0xdead_beef, 250).unwrap();
    assert!(ops > 0);

    let (dispatches_a, picks_a) = run_sched_sim(0xcafe_babe, 160).unwrap();
    let (dispatches_b, picks_b) = run_sched_sim(0xcafe_babe, 160).unwrap();
    assert_eq!(dispatches_a, 160);
    assert_eq!(dispatches_a, dispatches_b);
    assert_eq!(picks_a, picks_b);

    let cwnd_a = run_net_sim(0xface_feed, 150).unwrap();
    let cwnd_b = run_net_sim(0xface_feed, 150).unwrap();
    assert_eq!(cwnd_a, cwnd_b);
    assert!(cwnd_a >= 1460);
}
