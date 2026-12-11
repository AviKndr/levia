// SPDX-License-Identifier: Apache-2.0
//! Sans-IO host unit tests for `image_arch` (skipped cleanly by check-verus.py & check-unsafe-budget.py).

use super::*;

// Kernel linker symbols the crate references, defined so rust_test can link it on
// the host; unused by tests.
#[no_mangle]
static boot_l0: [u8; 4096] = [0; 4096];
#[no_mangle]
static boot_l1: [u8; 4096] = [0; 4096];
#[no_mangle]
static _head: u8 = 0;
#[no_mangle]
static __text_start: u8 = 0;
#[no_mangle]
static __sysroot_text_start: u8 = 0;
#[no_mangle]
static __rodata_start: u8 = 0;
// On Linux, glibc's Scrt1.o already defines __data_start; a second definition is a
// duplicate-symbol link error (CI run 48897958460, ubuntu-24.04-arm).
#[cfg(not(target_os = "linux"))]
#[no_mangle]
static __data_start: u8 = 0;
#[no_mangle]
static _end: u8 = 0;
#[no_mangle]
extern "C" fn efi_flush_dcache_range(_start: u64, _size: u64) {}

#[test]
fn test_boot_mode_and_machine_validation() {
    let mut fdt_hdr = [0u8; FDT_MIN_HDR_SIZE];
    fdt_hdr[0..4].copy_from_slice(&FDT_MAGIC.to_be_bytes());
    fdt_hdr[4..8].copy_from_slice(&512u32.to_be_bytes());
    assert_eq!(detect_boot_mode(&fdt_hdr), BootMode::Fdt { total_size: 512 });

    let mut efi_hdr = [0u8; 16];
    efi_hdr[0..8].copy_from_slice(&EFI_HANDOFF_MAGIC.to_le_bytes());
    assert_eq!(detect_boot_mode(&efi_hdr), BootMode::Efi);

    assert_eq!(detect_boot_mode(&[0u8; 4]), BootMode::Invalid);
    assert!(validate_machine(&default_machine()));
    assert_eq!(dispatch_boot_tag(false, FDT_MAGIC, 64), BootMode::Fdt { total_size: 64 });
}

#[test]
fn test_acpi_checksum_and_rsdp() {
    let mut rsdp = [0u8; 36];
    rsdp[0..8].copy_from_slice(b"RSD PTR ");
    rsdp[15] = 2; // ACPI 2.0
    rsdp[20..24].copy_from_slice(&36u32.to_le_bytes());
    let xsdt_pa = 0x4100_0000u64;
    rsdp[24..32].copy_from_slice(&xsdt_pa.to_le_bytes());
    let sum20: u8 = rsdp[..20].iter().fold(0u8, |a, &b| a.wrapping_add(b));
    rsdp[8] = 0u8.wrapping_sub(sum20);
    let sum36: u8 = rsdp.iter().fold(0u8, |a, &b| a.wrapping_add(b));
    rsdp[32] = 0u8.wrapping_sub(sum36);
    assert!(acpi::checksum_ok(&rsdp, 20));
    assert!(acpi::checksum_ok(&rsdp, 36));
    assert_eq!(acpi::parse_rsdp(&rsdp), Some(xsdt_pa));

    rsdp[32] ^= 1;
    assert_eq!(acpi::parse_rsdp(&rsdp), None);
}

#[test]
fn test_clocksource_mult_shift() {
    let freq = 24_000_000u64;
    let mult = clock::calc_mult(freq);
    assert!(mult > 0);
    // 24,000,000 ticks at 24 MHz should be within 1 us of 1 second.
    let ns = clock::cnt_to_ns_with_mult(freq, mult);
    assert!((ns as i64 - 1_000_000_000i64).abs() <= 1_000);
    let cnt = clock::ns_to_cnt_with_mult(1_000_000_000, mult);
    assert!(clock::cnt_to_ns_with_mult(cnt, mult) >= 999_999_000);
}

#[test]
fn test_pci_bar_and_virtio_ring() {
    let b0 = pci::decode_bar_size(0xffff_f000, None).unwrap();
    assert_eq!((b0.size, b0.align), (0x1000, 0x1000));
    assert!(pci::decode_bar_size(0, None).is_none());
    let mut alloc = pci::PciMmioAllocator::new(0x1000_0000, 0x10_0000, 0x80_0000_0000, 0x100_0000);
    assert_eq!(alloc.alloc_bar(false, 0x1000, 0x1000), Some(0x1000_0000));

    assert_eq!(virtio::clamp_vq_size(256, 128), Some(128));
    assert_eq!(virtio::ring_slot(129, 128), 1);
    let lay = virtio::compute_vq_layout(128);
    assert_eq!(lay.size, 128);
    assert!(lay.total_bytes <= lay.alloc_bytes);
}

#[test]
fn test_mmio_offsets_bounded_by_bar() {
    // MSI-X: 2048-entry table (32 KiB) at offset 0 of a 32 KiB BAR fits; one
    // byte further does not; a huge offset cannot wrap around.
    assert!(pci::bar_range_ok(0x8000, 0, 0x8000));
    assert!(!pci::bar_range_ok(0x8000, 8, 0x8000));
    assert!(!pci::bar_range_ok(0x4000, 0xffff_fff8, 16));
    assert!(!pci::bar_range_ok(0x1000, u64::MAX, 2));
    assert!(pci::bar_range_ok(0x1000, 0x1000, 0));
    // virtio-pci cap minimum lengths (Linux vp_modern_map_capability).
    assert_eq!(virtio::cap_min_len(1), 0x38);
    assert_eq!(virtio::cap_min_len(2), 2);
    assert_eq!(virtio::cap_min_len(3), 1);
    assert_eq!(virtio::cap_min_len(4), 0);
    // notify register: off * mult + 2 must fit in the notify cap.
    assert!(virtio::notify_in_bounds(3, 4, 14));
    assert!(!virtio::notify_in_bounds(3, 4, 13));
    assert!(!virtio::notify_in_bounds(0xffff, u32::MAX, 0x1000));
    assert!(virtio::notify_in_bounds(0, 0, 2));
    assert!(!virtio::notify_in_bounds(0, 0, 1));
}

#[test]
fn test_highmap_and_gic_helpers() {
    let low = highmap::ioremap_low_linear(0x0900_0000, 0x1000).unwrap();
    assert_eq!(Some(low), highmap::linear_p2v(0x0900_0000));
    assert!(gic::is_sgi(gic::IPI_RESCHEDULE));
    assert!(!gic::is_sgi(33));
    assert!(uart::pl011_reg_offset_ok(uart::DR));
    assert!(!uart::pl011_reg_offset_ok(0x48));
    assert!(uart::pl011_tx_empty(uart::FR_TXFE));
    assert!(!uart::pl011_tx_empty(uart::FR_TXFF));
}

#[test]
fn test_percpu_and_random_chacha() {
    let mpidr = percpu::pack_mpidr_aff(0, 1, 2, 3);
    assert_eq!(percpu::unpack_mpidr_aff(mpidr), (0, 1, 2, 3));
    let k0 = [1u64, 2, 3, 4];
    let st = random::chacha_init_state(&k0);
    assert_eq!(st[0], random::CHACHA_SIGMA0);
    let b1 = random::block(&st);
    assert_ne!(b1, [0u32; 16]);
}

#[test]
fn test_asid_allocator_rollover_and_ttbr0_encoding() {
    let mut alloc = mmu::AsidAllocator::new_with_max(mmu::ASID_MAX_8);
    assert_eq!(alloc.generation(), 1);
    assert_eq!(alloc.rollovers, 0);

    let mut first_tok = 0u64;
    for i in 1..=255u16 {
        let (tok, rolled) = alloc.alloc();
        assert!(!rolled);
        assert_eq!(mmu::asid_of(tok), i);
        assert_eq!(mmu::gen_of(tok), 1);
        assert!(mmu::is_same_asid_gen(tok, alloc.generation()));
        if i == 1 {
            first_tok = tok;
        }
    }

    let (wrap_tok, rolled) = alloc.alloc();
    assert!(rolled, "256th allocation triggers 8-bit ASID generation rollover");
    assert_eq!(mmu::asid_of(wrap_tok), 1);
    assert_eq!(mmu::gen_of(wrap_tok), 2);
    assert_eq!(alloc.generation(), 2);
    assert_eq!(alloc.rollovers, 1);
    assert!(!mmu::is_same_asid_gen(first_tok, alloc.generation()));
    assert!(mmu::is_same_asid_gen(wrap_tok, alloc.generation()));

    // 16-bit ARMv8.4+ ASID allocator goes past 255 without rollover.
    let mut alloc16 = mmu::AsidAllocator::new();
    for i in 1..=300u16 {
        let (tok, r) = alloc16.alloc();
        assert!(!r);
        assert_eq!(mmu::asid_of(tok), i);
    }

    let pa = 0x4123_4000u64;
    let ttbr0 = mmu::encode_ttbr0_cnp(0x12ab, pa, true);
    assert_eq!(mmu::decode_ttbr0_asid(ttbr0), 0x12ab);
    assert_eq!(ttbr0 & 0x0000_ffff_ffff_fffe, pa);
    assert_eq!(ttbr0 & 1, 1);

    let arg = mmu::tlbi_va_arg_ttl(0x12ab, 0x0000_1234_5000, mmu::TLBI_TTL_4K_L3);
    assert_eq!(arg >> 48, 0x12ab);
    assert_eq!((arg >> 44) & 0xf, mmu::TLBI_TTL_4K_L3);
    assert_eq!(arg & ((1 << 44) - 1), 0x0000_1234_5000 >> 12);

    // FEAT_TLBIRANGE planner + operand encoding
    let (sc, num, step) = mmu::plan_tlbi_range_step(130);
    assert_eq!((sc, num, step), (1, 1, 128));
    let rarg = mmu::encode_tlbi_range_arg(0x12ab, 0x1000_0000, num, sc, mmu::TLBI_RANGE_TG_4K, 3);
    assert_eq!(rarg >> 48, 0x12ab);
    assert_eq!((rarg >> 46) & 3, mmu::TLBI_RANGE_TG_4K);
    assert_eq!((rarg >> 44) & 3, sc);
    assert_eq!((rarg >> 39) & 0x1f, num);
    assert_eq!((rarg >> 37) & 3, 3);
}

#[test]
fn test_p2v_v2p_and_meminfo_math() {
    let pa = 0x4000_8000u64;
    let va = memory::p2v(pa);
    assert_eq!(va, pa + memory::LINEAR);
    assert_eq!(memory::v2p(va), pa);
}

fn wrap_pkg_len(opcode: &[u8], body: &[u8]) -> Vec<u8> {
    let mut out = Vec::from(opcode);
    let content = body.len();
    if content + 1 < 64 {
        out.push((content + 1) as u8);
    } else {
        let tot = content + 2;
        out.push(0x40 | ((tot & 0x0f) as u8));
        out.push((tot >> 4) as u8);
    }
    out.extend_from_slice(body);
    out
}

fn wrap_sdt(sig: [u8; 4], rev: u8, body: &[u8]) -> Vec<u8> {
    let total = 36 + body.len();
    let mut t = vec![0u8; total];
    t[..4].copy_from_slice(&sig);
    t[4..8].copy_from_slice(&(total as u32).to_le_bytes());
    t[8] = rev;
    t[36..].copy_from_slice(body);
    t
}

#[test]
fn test_aml_dsdt_crs_prt_method_and_ged() {
    // Build synthetic Scope(\_SB_) containing:
    // 1) Device(RTC0) { Name(_HID, "LNRO0013") Name(_CRS, Memory32Fixed(0x09010000, 0x1000) + ExtInt(34)) }
    // 2) Device(FWCF) { Name(_HID, "QEMU0002") Name(_CRS, Memory32Fixed(0x09020000, 0x18)) }
    // 3) Device(PCI0) { Name(_HID, EisaId("PNP0A08")) Method(_CRS) { Return(DWordMem + QWordMem + DWordIO + BusRange) } Name(_PRT, Package) }
    // 4) Device(GED0) { Name(_HID, "ACPI0013") Name(_CRS, ExtInt(38)) Method(_EVT) { If(LEqual(Arg0, 38)) { Notify(\_SB_.PWRB, 0x80) } } }
    // 5) Device(PWRB) { Name(_HID, "PNP0C0C") }
    let mut sb_body = Vec::new();

    // RTC0
    let mut rtc_crs = Vec::new();
    rtc_crs.extend_from_slice(&[0x86, 9, 0, 1]);
    rtc_crs.extend_from_slice(&0x0901_0000u32.to_le_bytes());
    rtc_crs.extend_from_slice(&0x1000u32.to_le_bytes());
    rtc_crs.extend_from_slice(&[0x89, 6, 0, 0x01, 1]);
    rtc_crs.extend_from_slice(&34u32.to_le_bytes());
    rtc_crs.extend_from_slice(&[0x79, 0]);
    let mut rtc_body = Vec::from(*b"RTC0");
    rtc_body.extend_from_slice(&[0x08, b'_', b'H', b'I', b'D', 0x0d]);
    rtc_body.extend_from_slice(b"LNRO0013\0");
    rtc_body.extend_from_slice(&[0x08, b'_', b'C', b'R', b'S']);
    let mut rtc_buf = vec![0x0a, rtc_crs.len() as u8];
    rtc_buf.extend_from_slice(&rtc_crs);
    rtc_body.extend_from_slice(&wrap_pkg_len(&[0x11], &rtc_buf));
    sb_body.extend_from_slice(&wrap_pkg_len(&[0x5b, 0x82], &rtc_body));

    // FWCF
    let mut fw_crs = Vec::new();
    fw_crs.extend_from_slice(&[0x86, 9, 0, 1]);
    fw_crs.extend_from_slice(&0x0902_0000u32.to_le_bytes());
    fw_crs.extend_from_slice(&0x18u32.to_le_bytes());
    fw_crs.extend_from_slice(&[0x79, 0]);
    let mut fw_body = Vec::from(*b"FWCF");
    fw_body.extend_from_slice(&[0x08, b'_', b'H', b'I', b'D', 0x0d]);
    fw_body.extend_from_slice(b"QEMU0002\0");
    fw_body.extend_from_slice(&[0x08, b'_', b'C', b'R', b'S']);
    let mut fw_buf = vec![0x0a, fw_crs.len() as u8];
    fw_buf.extend_from_slice(&fw_crs);
    fw_body.extend_from_slice(&wrap_pkg_len(&[0x11], &fw_buf));
    sb_body.extend_from_slice(&wrap_pkg_len(&[0x5b, 0x82], &fw_body));

    // PCI0
    let mut pci_crs = Vec::new();
    // BusRange (Word 0x88, len 13, type=2)
    pci_crs.extend_from_slice(&[0x88, 13, 0, 2, 0, 0]);
    pci_crs.extend_from_slice(&0u16.to_le_bytes());
    pci_crs.extend_from_slice(&0u16.to_le_bytes());
    pci_crs.extend_from_slice(&15u16.to_le_bytes());
    pci_crs.extend_from_slice(&0u16.to_le_bytes());
    pci_crs.extend_from_slice(&16u16.to_le_bytes());
    // MMIO32 (DWord 0x87, len 23, type=0)
    pci_crs.extend_from_slice(&[0x87, 23, 0, 0, 0, 1]);
    pci_crs.extend_from_slice(&0u32.to_le_bytes());
    pci_crs.extend_from_slice(&0x1200_0000u32.to_le_bytes());
    pci_crs.extend_from_slice(&0x3eff_ffffu32.to_le_bytes());
    pci_crs.extend_from_slice(&0u32.to_le_bytes());
    pci_crs.extend_from_slice(&0x2cff_0000u32.to_le_bytes());
    // MMIO64 (QWord 0x8a, len 43, type=0)
    pci_crs.extend_from_slice(&[0x8a, 43, 0, 0, 0, 1]);
    pci_crs.extend_from_slice(&0u64.to_le_bytes());
    pci_crs.extend_from_slice(&0x80_0000_0000u64.to_le_bytes());
    pci_crs.extend_from_slice(&0xff_ffff_ffffu64.to_le_bytes());
    pci_crs.extend_from_slice(&0u64.to_le_bytes());
    pci_crs.extend_from_slice(&0x80_0000_0000u64.to_le_bytes());
    // IO (DWord 0x87, len 23, type=1)
    pci_crs.extend_from_slice(&[0x87, 23, 0, 1, 0, 1]);
    pci_crs.extend_from_slice(&0u32.to_le_bytes());
    pci_crs.extend_from_slice(&0u32.to_le_bytes());
    pci_crs.extend_from_slice(&0xffffu32.to_le_bytes());
    pci_crs.extend_from_slice(&0x3eff_0000u32.to_le_bytes());
    pci_crs.extend_from_slice(&0x1_0000u32.to_le_bytes());
    pci_crs.extend_from_slice(&[0x79, 0]);

    let mut pci_body = Vec::from(*b"PCI0");
    // EisaId("PNP0A08") = [0x41, 0xd0, 0x0a, 0x08] LE = 0x080ad041
    pci_body.extend_from_slice(&[0x08, b'_', b'H', b'I', b'D', 0x0c, 0x41, 0xd0, 0x0a, 0x08]);
    let mut crs_meth = Vec::from(*b"_CRS");
    crs_meth.push(0); // 0 args
    crs_meth.push(0xa4); // ReturnOp
    let mut pb = vec![0x0a, pci_crs.len() as u8];
    pb.extend_from_slice(&pci_crs);
    crs_meth.extend_from_slice(&wrap_pkg_len(&[0x11], &pb));
    pci_body.extend_from_slice(&wrap_pkg_len(&[0x14], &crs_meth));
    // Name(_PRT, Package() { Package() { 0x0001ffff, 0, 0, 36 } })
    pci_body.extend_from_slice(&[0x08, b'_', b'P', b'R', b'T']);
    let mut prt_item = vec![4u8, 0x0c];
    prt_item.extend_from_slice(&0x0001_ffffu32.to_le_bytes());
    prt_item.extend_from_slice(&[0x00, 0x00, 0x0a, 36]);
    let prt_entry = wrap_pkg_len(&[0x12], &prt_item);
    let mut prt_outer = vec![1u8];
    prt_outer.extend_from_slice(&prt_entry);
    pci_body.extend_from_slice(&wrap_pkg_len(&[0x12], &prt_outer));
    sb_body.extend_from_slice(&wrap_pkg_len(&[0x5b, 0x82], &pci_body));

    // GED0 + PWRB
    let mut pwrb_body = Vec::from(*b"PWRB");
    pwrb_body.extend_from_slice(&[0x08, b'_', b'H', b'I', b'D', 0x0d]);
    pwrb_body.extend_from_slice(b"PNP0C0C\0");
    sb_body.extend_from_slice(&wrap_pkg_len(&[0x5b, 0x82], &pwrb_body));

    let mut ged_crs = Vec::new();
    ged_crs.extend_from_slice(&[0x89, 6, 0, 0x03, 1]);
    ged_crs.extend_from_slice(&38u32.to_le_bytes());
    ged_crs.extend_from_slice(&[0x79, 0]);
    let mut ged_body = Vec::from(*b"GED0");
    ged_body.extend_from_slice(&[0x08, b'_', b'H', b'I', b'D', 0x0d]);
    ged_body.extend_from_slice(b"ACPI0013\0");
    ged_body.extend_from_slice(&[0x08, b'_', b'C', b'R', b'S']);
    let mut gb = vec![0x0a, ged_crs.len() as u8];
    gb.extend_from_slice(&ged_crs);
    ged_body.extend_from_slice(&wrap_pkg_len(&[0x11], &gb));
    let mut evt_meth = Vec::from(*b"_EVT");
    evt_meth.push(1); // 1 arg
    let mut if_body = vec![0x93, 0x68, 0x0a, 38]; // LEqual(Arg0, 38)
    if_body.extend_from_slice(&[0x86, b'\\', 0x2e, b'_', b'S', b'B', b'_', b'P', b'W', b'R', b'B', 0x0a, 0x80]); // Notify(\_SB_.PWRB, 0x80)
    evt_meth.extend_from_slice(&wrap_pkg_len(&[0xa0], &if_body));
    ged_body.extend_from_slice(&wrap_pkg_len(&[0x14], &evt_meth));
    sb_body.extend_from_slice(&wrap_pkg_len(&[0x5b, 0x82], &ged_body));

    let mut scope_sb = Vec::from(*b"_SB_");
    scope_sb.extend_from_slice(&sb_body);
    let dsdt_body = wrap_pkg_len(&[0x10], &scope_sb);
    let dsdt = wrap_sdt(*b"DSDT", 2, &dsdt_body);

    let mut ns = aml::parse_tables(&[&dsdt]);
    let plat = aml::discover_platform(&ns);
    assert_eq!(plat.pl031, Some((0x0901_0000, 0x1000, 34)));
    assert_eq!(plat.fw_cfg, Some((0x0902_0000, 0x18)));
    assert_eq!(plat.pci_mmio32, Some((0x1200_0000, 0x2cff_0000)));
    assert_eq!(plat.pci_mmio64, Some((0x80_0000_0000, 0x80_0000_0000)));
    assert_eq!(plat.pci_io, Some((0x3eff_0000, 0, 0x1_0000)));
    assert_eq!(plat.pci_bus_range, Some((0, 15)));
    assert_eq!(plat.ged_irq, Some(38));
    assert!(plat.has_power_button);
    assert_eq!(plat.pci_prt.len(), 1);
    assert_eq!((plat.pci_prt[0].slot, plat.pci_prt[0].pin, plat.pci_prt[0].gsi), (1, 0, 36));
    assert_eq!(aml::eval_ged_event(&mut ns, 38), Some((b"\\_SB_.PWRB".to_vec(), 0x80)));
}

#[test]
fn test_pptt_and_iort_parsers() {
    // PPTT: 1 package node @36 (len 20), 1 leaf CPU node @56 (len 24, 1 cache ref -> @80), 1 L1 cache @80 (len 28)
    let mut pbody = vec![0u8; 20 + 24 + 28];
    // Pkg node @36 (rel 0)
    pbody[0] = 0; pbody[1] = 20;
    pbody[4..8].copy_from_slice(&0x03u32.to_le_bytes()); // pkg + acpi_id valid
    pbody[12..16].copy_from_slice(&7u32.to_le_bytes());
    // Leaf CPU node @56 (rel 20)
    pbody[20] = 0; pbody[21] = 24;
    pbody[24..28].copy_from_slice(&0x0au32.to_le_bytes()); // leaf + acpi_id valid
    pbody[28..32].copy_from_slice(&36u32.to_le_bytes()); // parent = @36
    pbody[32..36].copy_from_slice(&0u32.to_le_bytes()); // acpi_id = 0
    pbody[36..40].copy_from_slice(&1u32.to_le_bytes()); // num_res = 1
    pbody[40..44].copy_from_slice(&80u32.to_le_bytes()); // cache @80
    // Cache node @80 (rel 44)
    pbody[44] = 1; pbody[45] = 28;
    pbody[48..52].copy_from_slice(&0xffu32.to_le_bytes()); // all valid + cache_id valid
    pbody[56..60].copy_from_slice(&32768u32.to_le_bytes());
    pbody[60..64].copy_from_slice(&64u32.to_le_bytes());
    pbody[64] = 8; // ways
    pbody[66..68].copy_from_slice(&64u16.to_le_bytes());
    pbody[68..72].copy_from_slice(&101u32.to_le_bytes());
    let pptt = wrap_sdt(*b"PPTT", 2, &pbody);
    let pinfo = aml::parse_pptt(&pptt).unwrap();
    assert_eq!(pinfo.cpus.len(), 1);
    assert_eq!(pinfo.cpus[0].package_id, 7);
    assert_eq!(pinfo.cpus[0].acpi_id, 0);
    assert_eq!(pinfo.caches.len(), 1);
    assert_eq!(pinfo.caches[0].size, 32768);
    assert_eq!(pinfo.caches[0].cache_id, 101);

    // IORT: header extra (num_nodes=2 @36, offset=48 @40), ITS node(0) len=24 + RC node(2) len=48
    let mut ibody = vec![0u8; 12 + 24 + 48];
    ibody[0..4].copy_from_slice(&2u32.to_le_bytes());
    ibody[4..8].copy_from_slice(&48u32.to_le_bytes());
    // ITS node at rel 12 (table off 48): type=0, len=24
    ibody[12] = 0;
    ibody[13..15].copy_from_slice(&24u16.to_le_bytes());
    ibody[15] = 1; // rev 1
    ibody[16..20].copy_from_slice(&0x11u32.to_le_bytes());
    ibody[28..32].copy_from_slice(&1u32.to_le_bytes()); // 1 ITS id
    ibody[32..36].copy_from_slice(&0u32.to_le_bytes()); // its_id=0
    // RC node at rel 36 (table off 72): type=2, len=48, 1 mapping @off 28
    ibody[36] = 2;
    ibody[37..39].copy_from_slice(&48u16.to_le_bytes());
    ibody[44..48].copy_from_slice(&1u32.to_le_bytes()); // num_maps=1
    ibody[48..52].copy_from_slice(&28u32.to_le_bytes()); // map_off=28
    ibody[56..60].copy_from_slice(&0x0000u32.to_le_bytes()); // pci_seg=0
    ibody[64..68].copy_from_slice(&0x0000u32.to_le_bytes()); // in_base
    ibody[68..72].copy_from_slice(&0x100u32.to_le_bytes()); // id_cnt
    ibody[76..80].copy_from_slice(&48u32.to_le_bytes()); // out_ref = ITS @48
    let iort = wrap_sdt(*b"IORT", 3, &ibody);
    let iinfo = aml::parse_iort(&iort).unwrap();
    assert_eq!(iinfo.nodes.len(), 2);
    assert_eq!(iinfo.nodes[0].its_ids, vec![0]);
    assert_eq!(iinfo.nodes[1].mappings[0].output_ref, 48);
}

#[test]
fn test_pci_iobar_multibus_irq_and_gic_bitmap() {
    assert!(pci::ecam_offset(3, 5, 2, 0x10).unwrap() > 0x0010_0000);
    assert_eq!(pci::decode_io_bar_size(0xffff_ff81).unwrap().size, 128);
    assert_eq!(pci::swizzle_intx_pin(1, 1), 2);
    assert_eq!(pci::swizzle_intx_pin(4, 1), 1);

    let mut io = pci::PciIoWindow::new(0x3eff_0000, 0, 0x1_0000);
    let (pport, cpu) = io.alloc(128, 128).unwrap();
    assert_eq!(pport, 0x1000);
    assert_eq!(cpu, 0x3eff_1000);

    // DT interrupt-map: slot 2 INTA -> SPI 5 (INTID 37)
    let imap = [2u32 << 11, 0, 0, 1, 1, 0, 5, 4];
    let imask = [0xf800u32, 0, 0, 7];
    assert_eq!(pci::resolve_dt_interrupt_map(0, 2, 0, 1, &imap, &imask, 3, 1), Some(37));

    // ACPI _PRT match
    let prt = [(2u8, 0u8, 37u32), (0, 0, 0)];
    assert_eq!(pci::resolve_acpi_prt(2, 1, &prt, 1), Some(37));
    assert_eq!(pci::msi_msg_count_log2(4, 3), 2);

    // GICv2m bitmap alloc/free reuse
    let mut bmap = [0u64; 16];
    let a = gic::alloc_v2m_bitmap(80, 4, &mut bmap).unwrap();
    let b = gic::alloc_v2m_bitmap(80, 4, &mut bmap).unwrap();
    assert_eq!((a, b), (80, 81));
    assert!(gic::free_v2m_bitmap(80, 4, a, &mut bmap));
    assert_eq!(gic::alloc_v2m_bitmap(80, 4, &mut bmap), Some(80));
}

#[test]
fn test_virtio_mmio_legacy_and_random_pool() {
    assert!(virtio::mmio_header_valid(virtio::MMIO_MAGIC_EXPECTED, 2, 2));
    assert!(virtio::mmio_header_valid(virtio::MMIO_MAGIC_EXPECTED, 1, 1));
    assert!(!virtio::mmio_header_valid(virtio::MMIO_MAGIC_EXPECTED, 2, 0));
    assert!(virtio::status_needs_reset(virtio::STATUS_NEEDS_RESET | virtio::STATUS_DRIVER_OK));
    let lv = virtio::compute_legacy_vq_layout(64);
    assert_eq!(lv.used_off % 4096, 0);
    assert_eq!(random::clamp_entropy_bits(512), 256);
    assert_eq!(rtc::pl031_elapsed_seconds(1000, 5_000_000_000, 12_000_000_000), 1007);
}

#[test]
fn test_fw_cfg_rtc_random_and_pci_edge_cases() {
    // fw_cfg signature, dir count clamp, BE dir entry parsing, ctrl addr
    assert!(fw_cfg::is_qemu_signature(b"QEMU"));
    assert!(!fw_cfg::is_qemu_signature(b"ABCD"));
    assert_eq!(fw_cfg::ctrl_addr(0x0902_0000), Some(0x0902_0008));
    assert_eq!(fw_cfg::selector_be_bytes(0x0019), [0x00, 0x19]);
    assert_eq!(fw_cfg::clamp_dir_count(&64u32.to_be_bytes()), 64);

    let mut raw_entry = [0u8; fw_cfg::FW_CFG_DIR_ENTRY_BYTES];
    raw_entry[0..4].copy_from_slice(&4096u32.to_be_bytes());
    raw_entry[4..6].copy_from_slice(&0x0020u16.to_be_bytes());
    raw_entry[8..21].copy_from_slice(b"etc/bootorder");
    let ent = fw_cfg::parse_dir_entry(&raw_entry).unwrap();
    assert_eq!((ent.size, ent.select, ent.name_len), (4096, 0x0020, 13));

    // random entropy accounting & ChaCha byte serialization
    assert_eq!(random::add_entropy_bits(200, 128), 256);
    assert!(!random::entropy_ready(64));
    assert!(random::entropy_ready(256));
    let mut st = random::chacha_init_state(&[1, 2, 3, 4]);
    random::mix_counter_nonce(&mut st, 0x1234_5678_9abc_def0, 42);
    let blk = random::block(&st);
    let mut rbuf = [0u8; 64];
    assert_eq!(random::write_block_bytes(&mut rbuf, 0, &blk), 64);
    assert_ne!(rbuf, [0u8; 64]);

    // rtc helpers
    assert!(rtc::pl031_reg_offset_ok(rtc::RTCDR));
    assert!(rtc::pl031_is_present(1_700_000_000));
    assert!(!rtc::pl031_is_present(0));
    assert_eq!(rtc::pl031_seconds_u32(1_700_000_000), 1_700_000_000);

    // PCI IO allocator exhaustion + ECAM bounds + GICv2m bitmap exhaustion
    let mut io = pci::PciIoWindow::new(0x3eff_0000, 0, 0x2000);
    assert!(io.alloc(0x1000, 0x1000).is_some());
    assert!(io.alloc(0x1000, 0x1000).is_none());
    assert!(pci::ecam_addr(0x40_1000_0000, 0, 1, 0, 0).is_some());
    assert!(pci::ecam_addr(0x40_1000_0000, 0, 31, 7, 0xffc).is_some());
    let mut full = [u64::MAX; 16];
    assert_eq!(gic::alloc_v2m_bitmap(80, 32, &mut full), None);

    // DT interrupt-map: QEMU virt 10-cell entries (parent #address-cells = 2) must not decode parent [0,0] as SPI 0.
    let imask = [0xf800, 0, 0, 7];
    let imap10 = [
        0x0800, 0, 0, 1, 0x8001, 0, 0, 0, 3, 4,
        0x1000, 0, 0, 1, 0x8001, 0, 0, 0, 4, 4,
        0x1800, 0, 0, 1, 0x8001, 0, 0, 0, 5, 4,
        0x2000, 0, 0, 1, 0x8001, 0, 0, 0, 6, 4,
    ];
    assert_eq!(pci::resolve_dt_interrupt_map(0, 1, 0, 1, &imap10, &imask, 3, 1), Some(35));
    assert_eq!(pci::resolve_dt_interrupt_map(0, 2, 0, 1, &imap10, &imask, 3, 1), Some(36));
    assert_eq!(pci::resolve_dt_interrupt_map(0, 4, 0, 1, &imap10, &imask, 3, 1), Some(38));

    // Also keep 8-cell layout working (parent #address-cells = 0).
    let imap8 = [
        0x0800, 0, 0, 1, 0x8001, 0, 3, 4,
        0x1000, 0, 0, 1, 0x8001, 0, 4, 4,
    ];
    assert_eq!(pci::resolve_dt_interrupt_map(0, 2, 0, 1, &imap8, &imask, 3, 1), Some(36));
}

#[test]
fn test_sysreg_new_cpu_op_variants_and_gpio_core() {
    let ops = [
        sysreg::CpuOp::ReadTpidrroEl0,
        sysreg::CpuOp::WriteTpidrroEl0,
        sysreg::CpuOp::ReadIdAa64Mmfr3El1,
        sysreg::CpuOp::DcCivacRange(0x1000, 128),
        sysreg::CpuOp::KexecJump {
            trampoline_pa: 0x4000_0000,
            dtb_pa: 0x4400_0000,
            list_pa: 0x4500_0000,
            entry_pa: 0x4600_0000,
            boot_l0_pa: 0x4700_0000,
        },
    ];
    assert_ne!(ops[0], ops[1]);
    assert_eq!(ops[3], sysreg::CpuOp::DcCivacRange(0x1000, 128));

    assert_eq!(platform_fw::pl061_data_offset(0), 0);
    assert_eq!(platform_fw::pl061_data_offset(0xff), 1020);
    assert_eq!(platform_fw::PL061_GPIODIR, 0x400);
    assert_eq!(platform_fw::PL061_GPIOIE, 0x410);
    assert_eq!(platform_fw::PL061_GPIOIC, 0x41c);

    assert!(platform_fw::GpioChipCore::new(65).is_err());
    let mut chip = platform_fw::GpioChipCore::new(16).unwrap();
    let out_flags = platform_fw::GPIO_V2_LINE_FLAG_OUTPUT;
    assert_eq!(chip.request_line(3, out_flags, true), Ok(()));
    assert_eq!(chip.request_line(3, out_flags, false), Err(vfs::errno::EBUSY));
    assert_eq!(chip.get_value(3), Ok(true));
    assert_eq!(chip.set_value(3, false), Ok(()));
    assert_eq!(chip.get_value(3), Ok(false));
    assert_eq!(chip.set_owner_tag(3, 42), Ok(()));
    assert_eq!(chip.release_line(3), Ok(()));

    let alow_out = platform_fw::GPIO_V2_LINE_FLAG_OUTPUT | platform_fw::GPIO_V2_LINE_FLAG_ACTIVE_LOW;
    assert_eq!(chip.request_line(3, alow_out, true), Ok(()));
    assert_eq!(chip.get_value(3), Ok(true));
    assert!(!chip.lines[3].value); // physical pin is low for active-low logical 1
    assert_eq!(chip.set_config(3, platform_fw::GPIO_V2_LINE_FLAG_INPUT, 500), Ok(()));
    assert_eq!(chip.lines[3].debounce_us, 500);
    assert_eq!(chip.set_value(3, true), Err(vfs::errno::EPERM));
    assert_eq!(chip.request_line(16, out_flags, false), Err(vfs::errno::EINVAL));
}

#[test]
fn test_i2c_validation_and_eeprom() {
    assert_eq!(platform_fw::validate_i2c_addr(0x50, false), Ok(()));
    assert_eq!(platform_fw::validate_i2c_addr(0x00, false), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::validate_i2c_addr(0x07, false), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::validate_i2c_addr(0x78, false), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::validate_i2c_addr(0x80, false), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::validate_i2c_addr(0x3ff, true), Ok(()));
    assert_eq!(platform_fw::validate_i2c_addr(0x400, true), Err(vfs::errno::EINVAL));

    assert_eq!(platform_fw::validate_i2c_rdwr_msgs(&[]), Err(vfs::errno::EINVAL));
    let too_many = vec![platform_fw::I2cMsgDesc { addr: 0x50, flags: 0, len: 1 }; 43];
    assert_eq!(platform_fw::validate_i2c_rdwr_msgs(&too_many), Err(vfs::errno::EINVAL));
    let max_ok = vec![platform_fw::I2cMsgDesc { addr: 0x50, flags: 0, len: 8192 }; 42];
    assert_eq!(platform_fw::validate_i2c_rdwr_msgs(&max_ok), Ok(()));
    let too_long = [platform_fw::I2cMsgDesc { addr: 0x50, flags: 0, len: 8193 }];
    assert_eq!(platform_fw::validate_i2c_rdwr_msgs(&too_long), Err(vfs::errno::EINVAL));

    assert_eq!(platform_fw::validate_smbus_cmd(platform_fw::I2C_SMBUS_WRITE, platform_fw::I2C_SMBUS_BLOCK_DATA, 32), Ok(()));
    assert_eq!(platform_fw::validate_smbus_cmd(platform_fw::I2C_SMBUS_WRITE, platform_fw::I2C_SMBUS_BLOCK_DATA, 0), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::validate_smbus_cmd(platform_fw::I2C_SMBUS_READ, 99, 0), Err(vfs::errno::EINVAL));

    let mut bus = platform_fw::I2cBusCore::new();
    assert_eq!(bus.set_slave(0x50, false), Ok(()));
    assert_eq!(bus.xfer_msg(0x50, 0, &[0x10, 0xaa, 0xbb, 0xcc], &mut []), Ok(4));
    assert_eq!(bus.xfer_msg(0x50, 0, &[0x10], &mut []), Ok(1)); // pointer reset
    let mut rbuf = [0u8; 3];
    assert_eq!(bus.xfer_msg(0x50, platform_fw::I2C_M_RD, &[], &mut rbuf), Ok(3));
    assert_eq!(rbuf, [0xaa, 0xbb, 0xcc]);
    assert_eq!(bus.xfer_msg(0x51, platform_fw::I2C_M_RD, &[], &mut rbuf), Err(vfs::errno::ENXIO));

    let mut smbuf = [0u8; 34];
    smbuf[0] = 0x5a;
    assert_eq!(bus.smbus_xfer(0x50, platform_fw::I2C_SMBUS_WRITE, 0x20, platform_fw::I2C_SMBUS_BYTE_DATA, &mut smbuf), Ok(()));
    smbuf[0] = 0;
    assert_eq!(bus.smbus_xfer(0x50, platform_fw::I2C_SMBUS_READ, 0x20, platform_fw::I2C_SMBUS_BYTE_DATA, &mut smbuf), Ok(()));
    assert_eq!(smbuf[0], 0x5a);
}

#[test]
fn test_clk_tree_iommu_nvmem_and_fw_loader() {
    let mut clk = platform_fw::ClkTree::new();
    let root = clk.register("apb-pclk", platform_fw::ClkKind::FixedRate { rate_hz: 24_000_000 }).unwrap();
    let gate = clk.register("uart-clk", platform_fw::ClkKind::Gate { parent: root, enabled: false }).unwrap();
    let div = clk.register("i2c-clk", platform_fw::ClkKind::Divider { parent: gate, div: 60 }).unwrap();
    let ff = clk.register("fast-clk", platform_fw::ClkKind::FixedFactor { parent: div, mult: 2, div: 1 }).unwrap();
    let mut parents = [0usize; 8];
    parents[0] = root;
    parents[1] = ff;
    let mux = clk.register("mux-clk", platform_fw::ClkKind::Mux { parents, num_parents: 2, selected: 1 }).unwrap();

    assert_eq!(clk.calc_rate(root), 24_000_000);
    assert_eq!(clk.calc_rate(div), 400_000);
    assert_eq!(clk.calc_rate(ff), 800_000);
    assert_eq!(clk.calc_rate(mux), 800_000);
    assert_eq!(clk.set_mux_parent(mux, 0), Ok(()));
    assert_eq!(clk.calc_rate(mux), 24_000_000);
    assert_eq!(clk.set_divider(div, 0), Err(vfs::errno::EINVAL));
    assert_eq!(clk.register("bad-div", platform_fw::ClkKind::Divider { parent: root, div: 0 }), Err(vfs::errno::EINVAL));
    assert!(!clk.valid_parent_acyclic(root, div)); // div -> gate -> root would cycle!
    assert!(clk.valid_parent_acyclic(mux, root));

    assert_eq!(clk.disable(gate), Err(vfs::errno::EINVAL));
    assert_eq!(clk.unprepare(gate), Err(vfs::errno::EINVAL));
    assert_eq!(clk.prepare(div), Ok(()));
    assert_eq!(clk.enable(div), Ok(()));
    assert_eq!(clk.nodes[root].enable_count, 1);
    assert_eq!(clk.nodes[gate].enable_count, 1);
    assert_eq!(clk.nodes[div].enable_count, 1);
    assert_eq!(clk.disable(div), Ok(()));
    assert_eq!(clk.disable(div), Err(vfs::errno::EINVAL));
    assert!(clk.format_clk_summary().contains("apb-pclk"));

    let mut dom = platform_fw::IovaDomain::new();
    assert_eq!(dom.map(0x1000, 0x4000_1000, 0x4000, platform_fw::IOVA_PROT_READ | platform_fw::IOVA_PROT_WRITE), Ok(()));
    assert_eq!(dom.map(0x3000, 0x4000_3000, 0x1000, platform_fw::IOVA_PROT_READ), Err(vfs::errno::EEXIST));
    assert_eq!(dom.map(0x123, 0x4000_0000, 0x1000, platform_fw::IOVA_PROT_READ), Err(vfs::errno::EINVAL));
    assert_eq!(dom.translate(0x2000, 0x1000, true), Some(0x4000_2000));
    assert_eq!(dom.translate(0x4000, 0x2000, false), None);
    // Split middle page [0x2000, 0x3000)
    assert_eq!(dom.unmap(0x2000, 0x1000), Ok(0x1000));
    assert_eq!(dom.len(), 2);
    assert_eq!(dom.translate(0x1000, 0x1000, false), Some(0x4000_1000));
    assert_eq!(dom.translate(0x2000, 0x1000, false), None);
    assert_eq!(dom.translate(0x3000, 0x1000, false), Some(0x4000_3000));
    assert_eq!(dom.unmap(0x9000, 0x1000), Err(vfs::errno::ENOENT));

    let att = platform_fw::VirtioIommuReqAttach { domain: 7, endpoint: 12 };
    assert_eq!(platform_fw::VirtioIommuReqAttach::decode(&att.encode()), Ok(att));
    let det = platform_fw::VirtioIommuReqDetach { domain: 7, endpoint: 12 };
    assert_eq!(platform_fw::VirtioIommuReqDetach::decode(&det.encode()), Ok(det));
    let mp = platform_fw::VirtioIommuReqMap {
        domain: 7,
        virt_start: 0x1000,
        virt_end: 0x4fff,
        phys_start: 0x8000_0000,
        flags: platform_fw::VIRTIO_IOMMU_MAP_F_READ | platform_fw::VIRTIO_IOMMU_MAP_F_WRITE,
    };
    assert_eq!(platform_fw::VirtioIommuReqMap::decode(&mp.encode()), Ok(mp));
    let ump = platform_fw::VirtioIommuReqUnmap { domain: 7, virt_start: 0x1000, virt_end: 0x4fff };
    assert_eq!(platform_fw::VirtioIommuReqUnmap::decode(&ump.encode()), Ok(ump));

    let mut nv = platform_fw::NvmemDeviceCore::new(16, false).unwrap();
    assert_eq!(nv.write(0, &[0xde, 0xad, 0xbe, 0xef]), Ok(4));
    assert_eq!(nv.read(1, 2), Ok(vec![0xad, 0xbe]));
    assert_eq!(nv.read(15, 2), Err(vfs::errno::EINVAL));
    let cell = platform_fw::NvmemCell { offset: 4, bit_offset: 3, nbits: 12 };
    assert_eq!(cell.write_cell(&mut nv, 0xabc), Ok(()));
    assert_eq!(cell.read_cell(&nv), Ok(0xabc));
    let ro_nv = platform_fw::NvmemDeviceCore::new(16, true).unwrap();
    assert_eq!(cell.write_cell(&mut { ro_nv }, 1), Err(vfs::errno::EROFS));

    assert_eq!(platform_fw::fw_validate_name("avos/test.fw"), Ok(()));
    assert_eq!(platform_fw::fw_validate_name(""), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::fw_validate_name("/abs/fw.bin"), Err(vfs::errno::EINVAL));
    assert_eq!(platform_fw::fw_validate_name("a/../b.bin"), Err(vfs::errno::EINVAL));
    let long = "a".repeat(257);
    assert_eq!(platform_fw::fw_validate_name(&long), Err(vfs::errno::EINVAL));
    assert_eq!(
        platform_fw::fw_search_paths("/custom/fw/", "test.fw"),
        vec![
            "/custom/fw/test.fw".to_string(),
            "/lib/firmware/updates/test.fw".to_string(),
            "/lib/firmware/test.fw".to_string(),
        ]
    );
}

#[test]
fn test_arm84_tcr_16k_and_psci_suspend_encoding() {
    let tcr16 = mmu::encode_tcr_el1_16k(5, true, 2);
    assert_eq!((tcr16 >> mmu::TCR_T0SZ_SHIFT) & 0x3f, 17);
    assert_eq!((tcr16 >> mmu::TCR_T1SZ_SHIFT) & 0x3f, 17);
    assert_eq!((tcr16 >> mmu::TCR_TG0_SHIFT) & 0x3, mmu::TCR_TG0_16K);
    assert_eq!((tcr16 >> mmu::TCR_TG1_SHIFT) & 0x3, mmu::TCR_TG1_16K);
    assert_eq!((tcr16 >> mmu::TCR_IPS_SHIFT) & 0x7, 5);
    assert_ne!(tcr16 & mmu::TCR_AS_16BIT, 0);
    assert_ne!(tcr16 & mmu::TCR_HA, 0);
    assert_ne!(tcr16 & mmu::TCR_HD, 0);

    let tcr16_min = mmu::encode_tcr_el1_16k(2, false, 0);
    assert_eq!(tcr16_min & (mmu::TCR_AS_16BIT | mmu::TCR_HA | mmu::TCR_HD), 0);

    assert_eq!(mmu::clamp_ips_from_parange(0), 0);
    assert_eq!(mmu::clamp_ips_from_parange(5), 5);
    assert_eq!(mmu::clamp_ips_from_parange(6), 5);
    assert_eq!(mmu::clamp_ips_from_parange(15), 5);

    assert!(psci::is_valid_psci_fid(psci::PSCI_VERSION));
    assert!(psci::is_valid_psci_fid(psci::PSCI_FEATURES));
    assert!(psci::is_valid_psci_fid(psci::PSCI_CPU_SUSPEND_64));
    assert!(psci::is_psci_64bit_fid(psci::PSCI_CPU_SUSPEND_64));

    let stby = psci::encode_psci_power_state(0x0001, false, 0);
    assert_eq!(stby & 0xffff, 0x0001);
    assert_eq!(stby & psci::PSCI_STATE_TYPE_POWERDOWN, 0);
    assert_eq!((stby >> 24) & 3, 0);

    let pwr = psci::encode_psci_power_state(0x0123, true, 2);
    assert_eq!(pwr & 0xffff, 0x0123);
    assert_ne!(pwr & psci::PSCI_STATE_TYPE_POWERDOWN, 0);
    assert_eq!((pwr >> 24) & 3, 2);
}

#[test]
fn test_above_4g_ram_and_memory_geom_helpers() {
    // Verify 8 GiB RAM page accounting (>4 GiB) works without 32-bit truncation
    let pages_8g = memory::nr_pages_for_ram(8u64 << 30);
    assert_eq!(pages_8g, 2_097_152);
    assert_eq!(memory::pages_to_kb(pages_8g), 8 * 1024 * 1024);

    let clamped = memory::clamp_reserved_region(0x4000_0000, 8u64 << 30, 0x2_0000_0000, 0x1000_0000);
    assert_eq!(clamped, Some((0x2_0000_0000, 0x1000_0000)));
}
