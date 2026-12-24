// SPDX-License-Identifier: Apache-2.0
//! Host tests of the image crate's own source files. Each file under test is
//! compiled unchanged from `src/`; the few functions it calls elsewhere in the
//! image are stood in for below, so a test can also set who is asking.
#![allow(dead_code)]
extern crate alloc;
// `gem.rs` takes the macro from the crate root, as it does in `main.rs`.
use verus_erase::verus;

#[path = "../src/cells.rs"]
mod cells;
#[path = "../src/devmodel.rs"]
mod devmodel;
#[path = "../src/gem.rs"]
mod gem;
#[path = "../src/net/xfrm.rs"]
mod xfrm;
#[path = "../src/net/xtables.rs"]
mod xtables;


mod perm {
    use std::cell::Cell;
    thread_local!(pub static PRIVILEGED: Cell<bool> = const { Cell::new(true) });
    pub const CAP_NET_ADMIN: u32 = 12;
    pub const CAP_SYS_ADMIN: u32 = 21;
    pub fn has(_cap: u32) -> bool {
        PRIVILEGED.with(|p| p.get())
    }
}
mod nsproxy {
    pub fn ns_capable(_owner: &(), cap: u32) -> bool {
        crate::perm::has(cap)
    }
}
mod time {
    pub fn now_ns() -> u64 {
        1_000_000_000
    }
}
mod bpf {
    pub fn run_pinned_xt_bpf(_path: &str, _data: &[u8], _sk_uid: u32) -> bool {
        false
    }
}
mod random {
    pub fn fill(b: &mut [u8]) {
        for (i, x) in b.iter_mut().enumerate() {
            *x = i as u8 ^ 0x5a;
        }
    }
}
mod iface {
    use sync::lockdep::LockClass;
    use sync::spin::SpinLock;
    static CLASS: LockClass = LockClass::new("xtables");
    pub struct NetNs {
        pub owner: (),
        pub xtables: SpinLock<Option<crate::xtables::XtNsTables>>,
    }
    impl NetNs {
        pub fn new() -> NetNs {
            NetNs { owner: (), xtables: SpinLock::new(&CLASS, None) }
        }
    }
}
mod net {
    pub mod netlink {
        use std::cell::RefCell;
        thread_local!(pub static SENT: RefCell<Vec<Vec<u8>>> = const { RefCell::new(Vec::new()) });
        pub fn broadcast_uevent(b: &[u8]) {
            SENT.with(|s| s.borrow_mut().push(b.to_vec()));
        }
    }
}

mod gem_tests {
    use crate::gem::*;
    use image_io::drm::{DRM_PAGE, MMAP_OFF_BASE};
    use sync::shared::Shared;
    use vfs::errno::*;

    fn meta(id: u64) -> GemMeta {
        let m = GemMeta { obj_id: id, res_id: id as u32, size: DRM_PAGE, mmap_offset: MMAP_OFF_BASE + id * 2 * DRM_PAGE, npages: 1 };
        assert!(m.check_wf());
        m
    }

    #[test]
    fn meta_refuses_bad_geometry() {
        let g = meta(1);
        assert!(!GemMeta { obj_id: 0, ..g }.check_wf());
        assert!(!GemMeta { res_id: 0, ..g }.check_wf());
        assert!(!GemMeta { size: DRM_PAGE + 1, ..g }.check_wf());
        assert!(!GemMeta { size: 0, npages: 0, ..g }.check_wf());
        assert!(!GemMeta { npages: 2, ..g }.check_wf());
        assert!(!GemMeta { mmap_offset: g.mmap_offset + 1, ..g }.check_wf());
        assert!(!GemMeta { mmap_offset: 0, ..g }.check_wf());
    }

    #[test]
    fn a_handle_holds_one_reference_and_gives_it_back() {
        let mut t = GemHandleTable::<u32>::new();
        let g = Shared::new(7u32);
        let h1 = t.insert_new(meta(1), &g).unwrap();
        let h2 = t.insert_new(meta(1), &g).unwrap();
        assert!(h1 != 0 && h2 != 0 && h1 != h2);
        assert_eq!(Shared::strong_count(&g), 3);
        assert!(t.remove_handle(h1).is_some());
        assert_eq!(Shared::strong_count(&g), 2);
        // a closed handle is gone, and closing it again must not drop another reference
        assert!(t.lookup(h1).is_none() && t.remove_handle(h1).is_none());
        assert_eq!(Shared::strong_count(&g), 2);
        assert_eq!(t.find_by_obj(1), Some(h2));
        assert!(t.lookup(0).is_none() && t.remove_handle(0).is_none());
    }

    #[test]
    fn handle_numbers_wrap_without_reuse_of_a_live_one() {
        let mut t = GemHandleTable::<u32>::new();
        let g = Shared::new(0u32);
        assert_eq!(t.insert_new(meta(1), &g), Ok(1));
        t.next_handle = u32::MAX;
        assert_eq!(t.insert_new(meta(2), &g), Ok(u32::MAX));
        assert_eq!(t.insert_new(meta(3), &g), Ok(2));
    }

    #[test]
    fn change_handle_moves_the_object_and_refuses_a_taken_number() {
        let mut t = GemHandleTable::<u32>::new();
        let g = Shared::new(0u32);
        let a = t.insert_new(meta(1), &g).unwrap();
        let b = t.insert_new(meta(2), &g).unwrap();
        assert_eq!(t.change_handle(a, 0), Err(EINVAL));
        assert_eq!(t.change_handle(99, 100), Err(ENOENT));
        assert_eq!(t.change_handle(a, b), Err(EEXIST));
        assert_eq!(t.change_handle(a, a), Ok(()));
        assert_eq!(t.change_handle(a, 50), Ok(()));
        assert!(!t.has_handle(a));
        assert_eq!(t.lookup(50).unwrap().0.obj_id, 1);
        assert_eq!(Shared::strong_count(&g), 3);
    }

    #[test]
    fn closing_the_file_drops_every_reference_once() {
        let mut t = GemHandleTable::<u32>::new();
        let g = Shared::new(0u32);
        for i in 1..=5 {
            t.insert_new(meta(i), &g).unwrap();
        }
        let out = t.drain_all();
        assert_eq!((out.len(), t.entries.len()), (5, 0));
        assert_eq!(Shared::strong_count(&g), 6);
        drop(out);
        assert_eq!(Shared::strong_count(&g), 1);
    }

    #[test]
    fn a_flink_name_is_stable_and_does_not_keep_the_object() {
        let mut t = DrmFlinkTable::<u32>::new();
        let g = Shared::new(3u32);
        let f = t.assign_or_get(meta(1), &g, 1).unwrap();
        assert_eq!(t.assign_or_get(meta(1), &g, 40), Ok(f));
        let other = Shared::new(4u32);
        let f2 = t.assign_or_get(meta(2), &other, f).unwrap();
        assert_ne!(f2, f, "a name in use is skipped");
        assert_eq!(Shared::strong_count(&g), 1);
        assert_eq!(*t.lookup_open(f).unwrap().1, 3);
        drop(g);
        assert!(t.lookup_open(f).is_none(), "the last handle is gone");
        assert!(t.lookup_open(0).is_none());
        t.remove_by_flink(f2);
        assert!(t.lookup_open(f2).is_none() && t.entries.is_empty());
    }
}

mod devmodel_tests {
    use crate::devmodel::*;
    use crate::net::netlink::SENT;
    use image_io::devmodel::Device;
    use vfs::errno::*;

    fn dev(path: &str, bus: &'static str, modalias: Option<&str>) -> Device {
        Device {
            devpath: path.into(),
            subsystem: bus,
            is_bus: true,
            devname: None,
            devnum: None,
            is_block: false,
            driver: None,
            modalias: modalias.map(|s| s.into()),
            parent_devpath: None,
            extra_uevent: Vec::new(),
        }
    }
    fn driver_of(path: &str) -> Option<&'static str> {
        snapshot_state().0.iter().find(|d| d.devpath == path).unwrap().driver
    }
    fn sent() -> Vec<Vec<u8>> {
        SENT.with(|s| s.take())
    }
    fn fields(msg: &[u8]) -> Vec<&str> {
        msg.split(|b| *b == 0).filter(|f| !f.is_empty()).map(|f| core::str::from_utf8(f).unwrap()).collect()
    }

    struct Refuses;
    impl DriverOps for Refuses {
        fn probe(&self, _d: &Device) -> Result<(), i32> {
            Err(ENODEV)
        }
        fn remove(&self, _d: &Device) {}
    }
    static REFUSES: Refuses = Refuses;

    #[test]
    fn a_driver_binds_by_modalias_and_a_bound_device_is_busy() {
        register_bus("hta", true);
        register_driver(Driver { name: "hta_drv", bus: "hta", match_modaliases: &["hta:d1*"], ops: None });
        sent();
        register_device(dev("devices/hta/one", "hta", Some("hta:d1v2"))).unwrap();
        assert_eq!(driver_of("devices/hta/one"), Some("hta_drv"));
        let ev = sent();
        assert_eq!(fields(&ev[0])[0], "add@/devices/hta/one");
        assert!(fields(&ev[1]).contains(&"ACTION=bind") && fields(&ev[1]).contains(&"DRIVER=hta_drv"));
        assert_eq!(register_device(dev("devices/hta/one", "hta", None)), Err(EEXIST));
        assert_eq!(bind_driver("hta", "hta_drv", "one\n"), Err(EBUSY));
        assert_eq!(bind_driver("hta", "no_such", "one"), Err(ENODEV));
        assert_eq!(unbind_driver("hta", "hta_drv", "one\n"), Ok(()));
        assert_eq!(driver_of("devices/hta/one"), None);
        assert_eq!(unbind_driver("hta", "hta_drv", "one"), Err(ENODEV));
        assert_eq!(bind_driver("hta", "hta_drv", "one"), Ok(()));
        unregister_driver("hta", "hta_drv");
        assert_eq!(driver_of("devices/hta/one"), None);
        assert!(unregister_device("/devices/hta/one") && !unregister_device("devices/hta/one"));
    }

    #[test]
    fn a_failed_probe_leaves_the_device_unbound() {
        register_driver(Driver { name: "htb_drv", bus: "htb", match_modaliases: &["htb:*"], ops: Some(&REFUSES) });
        register_device(dev("devices/htb/x", "htb", Some("htb:1"))).unwrap();
        assert_eq!(driver_of("devices/htb/x"), None);
        assert_eq!(bind_driver("htb", "htb_drv", "x"), Err(ENODEV));
        assert_eq!(driver_of("devices/htb/x"), None);
    }

    #[test]
    fn a_synthetic_uevent_carries_its_uuid_and_arguments() {
        let d = dev("/devices/htc/y", "htc", None);
        sent();
        let cmd = b"change fe4d7c9d-b8c6-4a70-9ef1-3d8a58d18eed A=1 B=2\n";
        assert_eq!(trigger_uevent_write(&d, cmd), Ok(cmd.len()));
        let ev = sent();
        let f = fields(&ev[0]);
        assert_eq!(f[0], "change@/devices/htc/y");
        for want in ["ACTION=change", "DEVPATH=/devices/htc/y", "SUBSYSTEM=htc", "SYNTH_UUID=fe4d7c9d-b8c6-4a70-9ef1-3d8a58d18eed", "SYNTH_ARG_A=1", "SYNTH_ARG_B=2"] {
            assert!(f.contains(&want), "{want} missing from {f:?}");
        }
        assert_eq!(trigger_uevent_write(&d, b"explode"), Err(EINVAL));
        assert!(sent().is_empty(), "a refused write sends nothing");
    }
}

mod xtables_tests {
    use crate::iface::NetNs;
    use crate::perm::PRIVILEGED;
    use crate::xtables::*;
    use image_net::xtables::*;
    use vfs::errno::*;

    /// iptables' blob for `filter`: INPUT drops UDP to port 5555, the rest is accepted.
    fn filter_replace(name: &str) -> Vec<u8> {
        let mut e = vec![0u8; 200 + 152 + 176];
        let mut p16 = |o: usize, v: u16| e[o..o + 2].copy_from_slice(&v.to_le_bytes());
        for (o, v) in [(80, 17), (88, 160), (90, 200), (112, 48), (146, 65535), (148, 5555), (150, 5555), (160, 40),
                       (288, 112), (290, 152), (312, 40), (440, 112), (442, 176), (464, 64)] {
            p16(o, v);
        }
        e[114..117].copy_from_slice(b"udp");
        e[192..196].copy_from_slice(&(XT_VERDICT_DROP as u32).to_le_bytes());
        e[344..348].copy_from_slice(&(XT_VERDICT_ACCEPT as u32).to_le_bytes());
        e[466..471].copy_from_slice(b"ERROR");
        let mut v = vec![0u8; 96];
        v[..name.len()].copy_from_slice(name.as_bytes());
        let mut p32 = |o: usize, x: u32| v[o..o + 4].copy_from_slice(&x.to_le_bytes());
        p32(32, 0x0e);
        p32(36, 3);
        p32(40, e.len() as u32);
        for (h, entry) in [200u32, 0, 200, 200, 200].into_iter().enumerate() {
            p32(44 + h * 4, entry);
            p32(64 + h * 4, 200);
        }
        v.extend_from_slice(&e);
        v
    }
    fn udp_in(ns: &NetNs, dport: u16) -> Result<(), i32> {
        let mut l4 = [0u8; 8];
        l4[2..4].copy_from_slice(&dport.to_be_bytes());
        let mut mark = 0;
        eval_pkt_v4(ns, 1, 0x0a000001, 0x0a000002, 17, 0, false, &l4, 28, "eth0", "", &mut mark, 0, 0, false, false, false)
    }

    #[test]
    fn a_loaded_rule_filters_only_its_own_namespace() {
        let (a, b) = (NetNs::new(), NetNs::new());
        assert_eq!(udp_in(&a, 5555), Ok(()));
        setsockopt(&a, false, XT_SO_SET_REPLACE, &filter_replace("filter")).unwrap();
        assert_eq!(udp_in(&a, 5555), Err(EPERM));
        assert_eq!(udp_in(&a, 5556), Ok(()));
        assert_eq!(udp_in(&b, 5555), Ok(()), "another namespace is not filtered");
    }

    #[test]
    fn an_unprivileged_caller_reads_and_changes_nothing() {
        let ns = NetNs::new();
        PRIVILEGED.with(|p| p.set(false));
        assert_eq!(setsockopt(&ns, false, XT_SO_SET_REPLACE, &filter_replace("filter")), Err(EPERM));
        assert!(matches!(getsockopt(&ns, false, XT_SO_GET_INFO, &[0; 84], 84), Err(EPERM)));
        PRIVILEGED.with(|p| p.set(true));
        assert!(ns.xtables.lock_irqsave().is_none());
    }

    #[test]
    fn a_malformed_replace_is_refused_and_keeps_the_old_rules() {
        let ns = NetNs::new();
        let good = filter_replace("filter");
        setsockopt(&ns, false, XT_SO_SET_REPLACE, &good).unwrap();
        let set = |v: &[u8]| setsockopt(&ns, false, XT_SO_SET_REPLACE, v);
        assert_eq!(set(&good[..95]), Err(EINVAL));
        assert_eq!(set(&good[..good.len() - 1]), Err(EINVAL), "size past the end of the buffer");
        assert_eq!(set(&filter_replace("nosuch")), Err(ENOENT));
        assert_eq!(set(&filter_replace("mangle")), Err(EINVAL), "the hooks are not mangle's");
        let mut unterminated = good.clone();
        unterminated[..32].fill(b'a');
        assert_eq!(set(&unterminated), Err(EINVAL));
        // from 592 on it is the text of the last (ERROR) target, which says nothing about any rule
        for cut in (96..592).step_by(8) {
            let mut bad = good.clone();
            bad[cut..].fill(0xff);
            assert!(set(&bad).is_err(), "garbage from {cut} on was accepted");
        }
        assert_eq!(udp_in(&ns, 5555), Err(EPERM), "the first rules still apply");
    }
}

mod xfrm_tests {
    #[test]
    fn the_engine_behind_its_lock_passes_its_own_checks() {
        // the same checks the kernel's KUnit run makes at boot, with a counted result
        let (pass, fail) = crate::xfrm::kunit_run_xfrm();
        assert_eq!(fail, 0);
        assert!(pass >= 7, "{pass}");
        assert!(crate::xfrm::format_proc_net_xfrm_stat().contains("XfrmInError"));
    }
}

#[test]
fn map_values_shared_between_threads_keep_every_change() {
    use crate::cells::*;
    use image_sec::bpf::*;
    let v = ValBuf::new(&[0u8; 20]);
    assert_eq!((v.len, v.cells.len()), (20, 3));
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                for _ in 0..20_000 {
                    cells_update(&v.cells, 0, 8, BPF_ADD as i32, 1, 0).unwrap();
                    cells_update(&v.cells, 8, 4, BPF_ADD as i32, 1, 0).unwrap();
                    cells_update(&v.cells, 12, 4, BPF_ADD as i32 | BPF_ATOMIC_FETCH, 2, 0).unwrap();
                }
            });
        }
    });
    let b = v.to_vec();
    assert_eq!(u64::from_le_bytes(b[..8].try_into().unwrap()), 80_000);
    assert_eq!(u32::from_le_bytes(b[8..12].try_into().unwrap()), 80_000);
    assert_eq!(u32::from_le_bytes(b[12..16].try_into().unwrap()), 160_000);
}

#[test]
fn map_value_accesses_of_every_width_and_offset() {
    use crate::cells::*;
    use image_sec::bpf::*;
    let init: Vec<u8> = (0..24).map(|i| i * 7 + 3).collect();
    for sz in [1usize, 2, 4, 8] {
        for off in 0..=24usize {
            let v = ValBuf::new(&init);
            let ok = off + sz <= 24;
            let val = 0x8182_8384_8586_8788u64;
            let mut want = init.clone();
            if ok {
                let mut w = [0u8; 8];
                w[..sz].copy_from_slice(&init[off..off + sz]);
                assert_eq!(cells_load(&v.cells, off, sz), Some(u64::from_le_bytes(w)));
                want[off..off + sz].copy_from_slice(&val.to_le_bytes()[..sz]);
            } else {
                assert_eq!(cells_load(&v.cells, off, sz), None);
            }
            assert_eq!(cells_store(&v.cells, off, sz, val), ok);
            assert_eq!(v.to_vec(), want);
        }
    }
    let v = ValBuf::new(&init);
    assert!(!cells_store(&v.cells, usize::MAX, 8, 1) && cells_load(&v.cells, usize::MAX, 8).is_none());
    assert!(cells_update(&v.cells, 6, 4, BPF_ADD as i32, 1, 0).is_err());
    assert!(cells_update(&v.cells, 0, 4, 0x77, 1, 0).is_err());
}

#[test]
fn compare_and_exchange_32_ignores_the_high_half_of_r0() {
    use crate::cells::*;
    use image_sec::bpf::*;
    let v = ValBuf::new(&[5, 0, 0, 0, 9, 0, 0, 0]);
    assert_eq!(cells_update(&v.cells, 0, 4, BPF_ATOMIC_CMPXCHG, 0x7_0000_0008, 0x1_0000_0005), Ok(5));
    assert_eq!(v.to_vec(), [8, 0, 0, 0, 9, 0, 0, 0]);
    assert_eq!(cells_update(&v.cells, 0, 8, BPF_ATOMIC_CMPXCHG, 1, 8), Ok(0x9_0000_0008));
    assert_eq!(cells_update(&v.cells, 4, 4, BPF_ATOMIC_XCHG, 3, 0), Ok(9));
    assert_eq!(v.to_vec(), [8, 0, 0, 0, 3, 0, 0, 0]);
}
