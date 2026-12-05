// SPDX-License-Identifier: Apache-2.0 OR MIT
use super::*;

const HVF: &[u8] = include_bytes!("testdata/virt-hvf-4cpu.dtb");
const TCG: &[u8] = include_bytes!("testdata/virt-tcg-2cpu.dtb");

#[test]
fn both_blobs_parse_and_report_their_size() {
    for b in [HVF, TCG] {
        let f = Fdt::new(b).unwrap();
        assert_eq!(f.total_size(), b.len());
        let mut cnt = 0usize;
        let mut nodes = f.nodes();
        while nodes.next_node().is_some() {
            cnt += 1;
        }
        assert!(cnt > 20);
    }
}

#[test]
fn the_uart_is_a_pl011_at_0x9000000() {
    for b in [HVF, TCG] {
        let f = Fdt::new(b).unwrap();
        let n = f.find_compatible("arm,pl011").expect("pl011 node");
        assert_eq!(f.reg(n, 0), Some((0x0900_0000, 0x1000)));
    }
}

#[test]
fn ram_starts_at_1g_and_is_2g() {
    for b in [HVF, TCG] {
        let f = Fdt::new(b).unwrap();
        let m = f.find("/memory@40000000").expect("memory node");
        assert_eq!(f.reg(m, 0), Some((0x4000_0000, 0x8000_0000)));
    }
}

#[test]
fn hvf_presents_gicv3_and_tcg_presents_gicv2() {
    let f = Fdt::new(HVF).unwrap();
    let g = f.find_compatible("arm,gic-v3").expect("gic-v3");
    assert_eq!(f.reg(g, 0), Some((0x0800_0000, 0x10000)));   // distributor
    assert_eq!(f.reg(g, 1), Some((0x080a_0000, 0xf6_0000))); // redistributors
    assert!(f.find_compatible("arm,cortex-a15-gic").is_none());

    let f = Fdt::new(TCG).unwrap();
    let g = f.find_compatible("arm,cortex-a15-gic").expect("gic-v2");
    assert_eq!(f.reg(g, 0), Some((0x0800_0000, 0x10000)));   // distributor
    assert_eq!(f.reg(g, 1), Some((0x0801_0000, 0x10000)));   // cpu interface
    assert!(f.find_compatible("arm,gic-v3").is_none());
}

#[test]
fn the_virtual_timer_is_ppi_11_which_is_intid_27() {
    for b in [HVF, TCG] {
        let f = Fdt::new(b).unwrap();
        let t = f.find_compatible("arm,armv8-timer").expect("timer");
        let p = f.prop(t, "interrupts").unwrap();
        let mut ints = Vec::new();
        let mut idx = 0usize;
        while let Some(gi) = p.nth_gic_interrupt(idx) {
            ints.push(gi);
            idx += 1;
        }
        // secure, non-secure physical, virtual, hypervisor -- in that order
        assert_eq!(ints.len(), 4);
        assert!(ints.iter().all(|i| i.is_ppi));
        assert_eq!(ints[2].number, 11);
        assert_eq!(ints[2].intid(), 27);
    }
}

#[test]
fn psci_is_reached_by_hvc_on_both_machines() {
    for b in [HVF, TCG] {
        let f = Fdt::new(b).unwrap();
        let p = f.find("/psci").expect("psci");
        assert_eq!(f.prop(p, "method").unwrap().as_cstr_bytes(), Some(&b"hvc"[..]));
    }
}

#[test]
fn cpu_count_matches_the_smp_the_blob_was_dumped_with() {
    // QEMU names the CPU node by model: "arm,arm-v8" for -cpu host under
    // HVF, "arm,cortex-a72" under TCG. Count by device_type instead.
    let count = |b: &[u8]| {
        let f = Fdt::new(b).unwrap();
        let mut n = 0usize;
        let mut it = f.nodes();
        while let Some(node) = it.next_node() {
            if f.prop(node, "device_type").and_then(|p| p.as_cstr_bytes()) == Some(&b"cpu"[..]) {
                n += 1;
            }
        }
        n
    };
    assert_eq!(count(HVF), 4);
    assert_eq!(count(TCG), 2);
}

#[test]
fn no_bootargs_when_qemu_was_given_no_append() {
    let f = Fdt::new(HVF).unwrap();
    let c = f.find("/chosen").expect("chosen");
    assert!(f.prop(c, "bootargs").is_none());
}

#[test]
fn truncated_and_garbage_input_are_errors_not_panics() {
    assert_eq!(Fdt::new(&HVF[..16]).err(), Some(Error::Truncated));
    assert_eq!(Fdt::new(&[0u8; 64]).err(), Some(Error::BadMagic));
    let f = Fdt::new(HVF).unwrap();
    assert!(f.find("/no/such/node").is_none());
}
