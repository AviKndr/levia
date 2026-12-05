// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-`unsafe` ACPI 2.0 table parser (Verus-verified pure decoding) and
//! `/sys/firmware/acpi` exporter.
extern crate alloc;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use alloc::string::String;
use alloc::vec::Vec;
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::synthfs::SynthFs;
use vfs::vops::{bytes_eq, bytes_starts_with, push_dec_u64, slice_copy_from_slice, vec_from_slice, vec_zeroed};

verus! {

pub const MAX_ACPI_CPUS: usize = 16;

#[derive(Clone, Copy)]
pub struct SdtHeader {
    pub sig: [u8; 4],
    pub length: u32,
}

#[derive(Clone, Copy)]
pub struct FadtInfo {
    pub dsdt_pa: u64,
    pub preferred_profile: u8,
    pub flags: u32,
    pub psci_compliant: bool,
    pub psci_use_hvc: bool,
}

#[derive(Clone, Copy)]
pub struct GtdtInfo {
    pub non_secure_el1_irq: u32,
    pub virtual_timer_irq: u32,
}

#[derive(Clone, Copy)]
pub struct SpcrInfo {
    pub interface_type: u8,
    pub base_pa: u64,
    pub irq: u32,
}

#[derive(Clone, Copy)]
pub struct MadtInfo {
    pub gicd_base: u64,
    pub gic_version: u8,
    pub gicc_base: u64,
    pub gicr_base: u64,
    pub gicr_len: u32,
    pub has_v2m: bool,
    pub v2m_base: u64,
    pub v2m_override: bool,
    pub v2m_spi_base: u32,
    pub v2m_spi_count: u32,
    pub nr_cpus: usize,
    pub mpidrs: [u64; 16],
}

pub fn empty_fadt() -> (res: FadtInfo) {
    FadtInfo {
        dsdt_pa: 0,
        preferred_profile: 0,
        flags: 0,
        psci_compliant: false,
        psci_use_hvc: true,
    }
}

pub fn empty_madt() -> (res: MadtInfo) {
    MadtInfo {
        gicd_base: 0,
        gic_version: 0,
        gicc_base: 0,
        gicr_base: 0,
        gicr_len: 0,
        has_v2m: false,
        v2m_base: 0,
        v2m_override: false,
        v2m_spi_base: 0,
        v2m_spi_count: 0,
        nr_cpus: 0,
        mpidrs: [0u64; 16],
    }
}

pub fn read_u16_le(b: &[u8], off: usize) -> (res: u16)
    requires
        off + 2 <= b.len(),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8)
}

pub fn read_u32_le(b: &[u8], off: usize) -> (res: u32)
    requires
        off + 4 <= b.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8)
        | ((b[off + 2] as u32) << 16)
        | ((b[off + 3] as u32) << 24)
}

pub fn read_u64_le(b: &[u8], off: usize) -> (res: u64)
    requires
        off + 8 <= b.len(),
{
    let lo = read_u32_le(b, off) as u64;
    let hi = read_u32_le(b, off + 4) as u64;
    lo | (hi << 32)
}

pub fn checksum_ok(b: &[u8], len: usize) -> (ok: bool)
    requires
        len <= b.len(),
{
    let mut sum: u8 = 0;
    let mut i: usize = 0;
    while i < len
        invariant
            0 <= i <= len <= b.len(),
        decreases len - i,
    {
        sum = sum.wrapping_add(b[i]);
        i += 1;
    }
    sum == 0
}

pub fn sig_eq4(b: &[u8], off: usize, s0: u8, s1: u8, s2: u8, s3: u8) -> (ok: bool)
    requires
        off + 4 <= b.len(),
{
    b[off] == s0 && b[off + 1] == s1 && b[off + 2] == s2 && b[off + 3] == s3
}

/// Validate an ACPI 2.0 RSDP buffer and return XSDT physical address on success.
pub fn parse_rsdp(b: &[u8]) -> (xsdt_pa: Option<u64>) {
    if b.len() < 36 {
        return None;
    }
    if !sig_eq4(b, 0, b'R', b'S', b'D', b' ') || !sig_eq4(b, 4, b'P', b'T', b'R', b' ') {
        return None;
    }
    if !checksum_ok(b, 20) {
        return None;
    }
    let rev = b[15];
    if rev < 2 {
        return None;
    }
    let len = read_u32_le(b, 20) as usize;
    if len < 36 || len > b.len() {
        return None;
    }
    if !checksum_ok(b, len) {
        return None;
    }
    let xsdt = read_u64_le(b, 24);
    if xsdt == 0 {
        None
    } else {
        Some(xsdt)
    }
}

/// Decode the 36-byte common ACPI SDT header (`length >= 36`).
pub fn parse_sdt_header(b: &[u8]) -> (hdr: Option<SdtHeader>)
    ensures
        match hdr {
            Some(h) => 36 <= h.length,
            None => true,
        },
{
    if b.len() < 36 {
        return None;
    }
    let length = read_u32_le(b, 4);
    if length < 36 {
        return None;
    }
    Some(SdtHeader {
        sig: [b[0], b[1], b[2], b[3]],
        length,
    })
}

/// Verify full SDT buffer length and byte checksum, returning its header.
pub fn verify_sdt_table(b: &[u8]) -> (hdr: Option<SdtHeader>)
    ensures
        match hdr {
            Some(h) => 36 <= h.length && (h.length as usize) <= b.len(),
            None => true,
        },
{
    let h = parse_sdt_header(b)?;
    let len = h.length as usize;
    if len > b.len() {
        return None;
    }
    if !checksum_ok(b, len) {
        return None;
    }
    Some(h)
}

pub fn xsdt_entry_count(b: &[u8]) -> (cnt: usize) {
    let h = match verify_sdt_table(b) {
        Some(v) => v,
        None => return 0,
    };
    if !sig_eq4(b, 0, b'X', b'S', b'D', b'T') {
        return 0;
    }
    ((h.length as usize) - 36) / 8
}

pub fn parse_xsdt_entry(b: &[u8], idx: usize) -> (pa: Option<u64>) {
    let h = verify_sdt_table(b)?;
    let len = h.length as usize;
    if !sig_eq4(b, 0, b'X', b'S', b'D', b'T') || idx > 0x0100_0000 {
        return None;
    }
    let off = 36 + idx * 8;
    if off >= len || len - off < 8 {
        return None;
    }
    Some(read_u64_le(b, off))
}

pub fn parse_fadt(b: &[u8], out: &mut FadtInfo) -> (ok: bool) {
    let h = match verify_sdt_table(b) {
        Some(v) => v,
        None => return false,
    };
    let len = h.length as usize;
    if !sig_eq4(b, 0, b'F', b'A', b'C', b'P') || len < 48 {
        return false;
    }
    let dsdt32 = read_u32_le(b, 40) as u64;
    let profile = b[45];
    let flags = if len >= 116 { read_u32_le(b, 112) } else { 0 };
    let (psci_compliant, psci_use_hvc) = if len >= 131 {
        let ab = read_u16_le(b, 129);
        ((ab & 1) != 0, (ab & 2) != 0)
    } else {
        (false, true)
    };
    let xdsdt = if len >= 148 { read_u64_le(b, 140) } else { 0 };
    out.dsdt_pa = if xdsdt != 0 { xdsdt } else { dsdt32 };
    out.preferred_profile = profile;
    out.flags = flags;
    out.psci_compliant = psci_compliant;
    out.psci_use_hvc = if psci_compliant { psci_use_hvc } else { true };
    true
}

pub fn parse_gtdt(b: &[u8]) -> (res: Option<GtdtInfo>) {
    let h = verify_sdt_table(b)?;
    let len = h.length as usize;
    if !sig_eq4(b, 0, b'G', b'T', b'D', b'T') || len < 72 {
        return None;
    }
    Some(GtdtInfo {
        non_secure_el1_irq: read_u32_le(b, 56),
        virtual_timer_irq: read_u32_le(b, 64),
    })
}

pub fn parse_spcr(b: &[u8]) -> (res: Option<SpcrInfo>) {
    let h = verify_sdt_table(b)?;
    let len = h.length as usize;
    if !sig_eq4(b, 0, b'S', b'P', b'C', b'R') || len < 58 {
        return None;
    }
    let iface = b[36];
    let space = b[40];
    let base_pa = read_u64_le(b, 44);
    let irq = read_u32_le(b, 54);
    if space != 0 || base_pa == 0 {
        return None;
    }
    Some(SpcrInfo {
        interface_type: iface,
        base_pa,
        irq,
    })
}

pub fn parse_mcfg(b: &[u8]) -> (ecam: Option<u64>) {
    let h = verify_sdt_table(b)?;
    let len = h.length as usize;
    if !sig_eq4(b, 0, b'M', b'C', b'F', b'G') || len < 60 {
        return None;
    }
    let mut off: usize = 44;
    while len - off >= 16
        invariant
            44 <= off <= len <= b.len(),
        decreases len - off,
    {
        let base = read_u64_le(b, off);
        let seg = read_u16_le(b, off + 8);
        let start_bus = b[off + 10];
        if seg == 0 && start_bus == 0 && base != 0 {
            return Some(base);
        }
        off += 16;
    }
    None
}

pub fn parse_madt(b: &[u8], out: &mut MadtInfo) -> (ok: bool) {
    let h = match verify_sdt_table(b) {
        Some(v) => v,
        None => return false,
    };
    let len = h.length as usize;
    if !sig_eq4(b, 0, b'A', b'P', b'I', b'C') || len < 44 {
        return false;
    }
    out.nr_cpus = 0;
    let mut off: usize = 44;
    while len - off >= 2
        invariant
            44 <= off <= len <= b.len(),
            out.nr_cpus <= 16,
        decreases len - off,
    {
        let stype = b[off];
        let slen = b[off + 1] as usize;
        if slen < 2 || slen > len - off {
            break;
        }
        if stype == 11 && slen >= 76 {
            let flags = read_u32_le(b, off + 12);
            let gicc_base = read_u64_le(b, off + 32);
            let gicr_base = read_u64_le(b, off + 60);
            let mpidr = read_u64_le(b, off + 68) & 0xff_00ff_ffffu64;
            if out.gicc_base == 0 && gicc_base != 0 {
                out.gicc_base = gicc_base;
            }
            if out.gicr_base == 0 && gicr_base != 0 {
                out.gicr_base = gicr_base;
            }
            if (flags & 1) != 0 || (flags & 8) != 0 {
                if out.nr_cpus < 16 {
                    out.mpidrs[out.nr_cpus] = mpidr;
                    out.nr_cpus += 1;
                }
            }
        } else if stype == 12 && slen >= 24 {
            out.gicd_base = read_u64_le(b, off + 8);
            out.gic_version = b[off + 20];
        } else if stype == 13 && slen >= 24 {
            out.has_v2m = true;
            out.v2m_base = read_u64_le(b, off + 8);
            let mflags = read_u32_le(b, off + 16);
            out.v2m_override = (mflags & 1) != 0;
            out.v2m_spi_count = read_u16_le(b, off + 20) as u32;
            out.v2m_spi_base = read_u16_le(b, off + 22) as u32;
        } else if stype == 14 && slen >= 16 {
            out.gicr_base = read_u64_le(b, off + 4);
            out.gicr_len = read_u32_le(b, off + 12);
        }
        off += slen;
    }
    true
}

pub const MAX_AML_PRT: usize = 32;
pub const MAX_PPTT_CPUS: usize = 16;
pub const MAX_PPTT_CACHES: usize = 8;
pub const MAX_IORT_ITS: usize = 8;

#[derive(Clone, Copy)]
pub struct AcpiAmlSummary {
    pub pl031: Option<(u64, u64, u32)>,
    pub fw_cfg: Option<(u64, u64)>,
    pub pl011: Option<(u64, u64, u32)>,
    pub pci_mmio32: Option<(u64, u64)>,
    pub pci_mmio64: Option<(u64, u64)>,
    pub pci_io: Option<(u64, u64, u64)>,
    pub pci_bus_range: Option<(u16, u16)>,
    pub prt: [(u8, u8, u32); MAX_AML_PRT],
    pub prt_len: u8,
    pub ged_irq: Option<u32>,
    pub has_power_button: bool,
    pub pptt_cpus: [crate::aml::PpttCpu; MAX_PPTT_CPUS],
    pub pptt_cpu_len: u8,
    pub pptt_caches: [crate::aml::PpttCache; MAX_PPTT_CACHES],
    pub pptt_cache_len: u8,
    pub iort_its_ids: [u32; MAX_IORT_ITS],
    pub iort_its_len: u8,
    pub iort_smmu_base: u64,
    pub iort_pci_seg: u32,
    pub iort_node_count: u8,
}

pub fn empty_aml_summary() -> (s: AcpiAmlSummary) {
    AcpiAmlSummary {
        pl031: None,
        fw_cfg: None,
        pl011: None,
        pci_mmio32: None,
        pci_mmio64: None,
        pci_io: None,
        pci_bus_range: None,
        prt: [(0, 0, 0); MAX_AML_PRT],
        prt_len: 0,
        ged_irq: None,
        has_power_button: false,
        pptt_cpus: [crate::aml::PpttCpu {
            acpi_id: 0, package_id: 0, cluster_id: 0, core_id: 0, thread_id: 0,
            is_thread: false, cache_count: 0, cache_ids: [0; 4],
        }; MAX_PPTT_CPUS],
        pptt_cpu_len: 0,
        pptt_caches: [crate::aml::PpttCache {
            offset: 0, cache_id: 0, size: 0, sets: 0, ways: 0,
            line_size: 0, attributes: 0, next_level_off: 0,
        }; MAX_PPTT_CACHES],
        pptt_cache_len: 0,
        iort_its_ids: [0; MAX_IORT_ITS],
        iort_its_len: 0,
        iort_smmu_base: 0,
        iort_pci_seg: 0,
        iort_node_count: 0,
    }
}

pub fn summarize_platform(
    plat: &crate::aml::AcpiPlatformInfo,
    pptt: &Option<crate::aml::PpttInfo>,
    iort: &Option<crate::aml::IortInfo>,
) -> (s: AcpiAmlSummary) {
    let mut s = empty_aml_summary();
    s.pl031 = plat.pl031;
    s.fw_cfg = plat.fw_cfg;
    s.pl011 = plat.pl011;
    s.pci_mmio32 = plat.pci_mmio32;
    s.pci_mmio64 = plat.pci_mmio64;
    s.pci_io = plat.pci_io;
    s.pci_bus_range = plat.pci_bus_range;
    s.ged_irq = plat.ged_irq;
    s.has_power_button = plat.has_power_button;
    let mut i: usize = 0;
    while i < plat.pci_prt.len() && i < MAX_AML_PRT
        invariant 0 <= i <= MAX_AML_PRT,
        decreases MAX_AML_PRT - i,
    {
        let e = plat.pci_prt[i];
        s.prt[i] = (e.slot, e.pin, e.gsi);
        s.prt_len = (i + 1) as u8;
        i = i + 1;
    }
    if let Some(ref p) = *pptt {
        let mut ci: usize = 0;
        while ci < p.cpus.len() && ci < MAX_PPTT_CPUS
            invariant 0 <= ci <= MAX_PPTT_CPUS,
            decreases MAX_PPTT_CPUS - ci,
        {
            s.pptt_cpus[ci] = p.cpus[ci];
            s.pptt_cpu_len = (ci + 1) as u8;
            ci = ci + 1;
        }
        let mut ki: usize = 0;
        while ki < p.caches.len() && ki < MAX_PPTT_CACHES
            invariant 0 <= ki <= MAX_PPTT_CACHES,
            decreases MAX_PPTT_CACHES - ki,
        {
            s.pptt_caches[ki] = p.caches[ki];
            s.pptt_cache_len = (ki + 1) as u8;
            ki = ki + 1;
        }
    }
    if let Some(ref io) = *iort {
        s.iort_node_count = if io.nodes.len() > 255 { 255 } else { io.nodes.len() as u8 };
        let mut ni: usize = 0;
        let mut its_pos: usize = 0;
        while ni < io.nodes.len()
            invariant 0 <= ni <= io.nodes.len(), its_pos <= MAX_IORT_ITS,
            decreases io.nodes.len() - ni,
        {
            let nd = &io.nodes[ni];
            if nd.kind == 0 {
                let mut k: usize = 0;
                while k < nd.its_ids.len() && its_pos < MAX_IORT_ITS
                    invariant 0 <= k <= nd.its_ids.len(), its_pos <= MAX_IORT_ITS,
                    decreases MAX_IORT_ITS - its_pos,
                {
                    s.iort_its_ids[its_pos] = nd.its_ids[k];
                    its_pos = its_pos + 1;
                    s.iort_its_len = its_pos as u8;
                    k = k + 1;
                }
            } else if nd.kind == 2 && s.iort_pci_seg == 0 {
                s.iort_pci_seg = nd.pci_seg;
            } else if (nd.kind == 4 || nd.kind == 3) && s.iort_smmu_base == 0 {
                s.iort_smmu_base = nd.base_addr;
            }
            ni = ni + 1;
        }
    }
    s
}

#[derive(Clone, Copy)]
pub struct V2mAcpiInfo {
    pub base: u64,
    pub spi_base: Option<u32>,
    pub spi_count: Option<u32>,
}

#[derive(Clone, Copy)]
pub struct AcpiEarlyInfo {
    pub rsdp_pa: u64,
    pub xsdt_pa: u64,
    pub dsdt_pa: u64,
    pub preferred_profile: u8,
    pub psci_hvc: bool,
    pub uart_base: Option<u64>,
    pub uart_irq: Option<u32>,
    pub timer_irq: Option<u32>,
    pub gicd_base: u64,
    pub gic_version: u8,
    pub gicc_base: u64,
    pub gicr_base: u64,
    pub v2m: Option<V2mAcpiInfo>,
    pub mcfg_ecam: Option<u64>,
    pub nr_cpus: usize,
    pub mpidrs: [u64; MAX_ACPI_CPUS],
    pub aml: AcpiAmlSummary,
}

struct AcpiState {
    early: AcpiEarlyInfo,
    tables: Vec<(String, Vec<u8>)>,
    ns: Option<crate::aml::AmlNamespace>,
}

exec static ACPI_CLASS: LockClass = LockClass::new("acpi");
exec static ACPI_STATE: SpinLock<Option<AcpiState>> = SpinLock::new(&ACPI_CLASS, None);

fn read_phys_bytes(pa: u64, dst: &mut [u8])
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    crate::memory::read_phys_bytes(pa, dst);
}

/// Early pre-`memory::init` ACPI probe using zero heap and zero `unsafe`.
pub fn init_early(rsdp_pa: u64) -> Option<AcpiEarlyInfo> {
    if rsdp_pa == 0 || rsdp_pa >= 0x1_4000_0000 {
        return None;
    }
    let mut rsdp_buf = [0u8; 64];
    read_phys_bytes(rsdp_pa, &mut rsdp_buf[..36]);
    let xsdt_pa = parse_rsdp(&rsdp_buf[..36])?;

    if xsdt_pa == 0 || xsdt_pa >= 0x1_4000_0000 {
        return None;
    }
    let mut xsdt_buf = [0u8; 4096];
    read_phys_bytes(xsdt_pa, &mut xsdt_buf[..36]);
    let xsdt_hdr = parse_sdt_header(&xsdt_buf[..36])?;
    let xsdt_len = xsdt_hdr.length as usize;
    if xsdt_len < 36 || xsdt_len > xsdt_buf.len() {
        return None;
    }
    read_phys_bytes(xsdt_pa + 36, &mut xsdt_buf[36..xsdt_len]);
    let cnt = xsdt_entry_count(&xsdt_buf[..xsdt_len]);
    if cnt == 0 {
        return None;
    }

    let mut fadt = empty_fadt();
    let mut madt = empty_madt();
    let mut has_madt = false;
    let mut spcr: Option<SpcrInfo> = None;
    let mut gtdt: Option<GtdtInfo> = None;
    let mut mcfg_ecam: Option<u64> = None;
    let mut tbl_buf = [0u8; 4096];

    let mut idx: usize = 0;
    while idx < cnt
        invariant
            0 <= idx <= cnt,
            xsdt_len <= 4096,
        decreases cnt - idx,
    {
        let tpa_opt = parse_xsdt_entry(&xsdt_buf[..xsdt_len], idx);
        if let Some(tpa) = tpa_opt {
            if tpa != 0 && tpa < 0x1_4000_0000 {
                read_phys_bytes(tpa, &mut tbl_buf[..36]);
                if let Some(hdr) = parse_sdt_header(&tbl_buf[..36]) {
                    let s = hdr.sig;
                    let is_facp = sig_eq4(&s, 0, b'F', b'A', b'C', b'P');
                    let is_apic = sig_eq4(&s, 0, b'A', b'P', b'I', b'C');
                    let is_gtdt = sig_eq4(&s, 0, b'G', b'T', b'D', b'T');
                    let is_spcr = sig_eq4(&s, 0, b'S', b'P', b'C', b'R');
                    let is_mcfg = sig_eq4(&s, 0, b'M', b'C', b'F', b'G');
                    if is_facp || is_apic || is_gtdt || is_spcr || is_mcfg {
                        let len = hdr.length as usize;
                        if len >= 36 && len <= tbl_buf.len() {
                            read_phys_bytes(tpa + 36, &mut tbl_buf[36..len]);
                            let slice = &tbl_buf[..len];
                            if is_facp {
                                let _ = parse_fadt(slice, &mut fadt);
                            } else if is_apic {
                                has_madt = parse_madt(slice, &mut madt);
                            } else if is_gtdt {
                                gtdt = parse_gtdt(slice);
                            } else if is_spcr {
                                spcr = parse_spcr(slice);
                            } else if is_mcfg {
                                mcfg_ecam = parse_mcfg(slice);
                            }
                        }
                    }
                }
            }
        }
        idx += 1;
    }

    let v2m = if has_madt && madt.has_v2m {
        Some(V2mAcpiInfo {
            base: madt.v2m_base,
            spi_base: if madt.v2m_override { Some(madt.v2m_spi_base) } else { None },
            spi_count: if madt.v2m_override { Some(madt.v2m_spi_count) } else { None },
        })
    } else {
        None
    };

    let uart_base = match spcr {
        Some(s) => Some(s.base_pa),
        None => None,
    };
    let uart_irq = match spcr {
        Some(s) => Some(s.irq),
        None => None,
    };
    let timer_irq = match gtdt {
        Some(g) => Some(g.virtual_timer_irq),
        None => None,
    };

    let early = AcpiEarlyInfo {
        rsdp_pa,
        xsdt_pa,
        dsdt_pa: fadt.dsdt_pa,
        preferred_profile: fadt.preferred_profile,
        psci_hvc: fadt.psci_use_hvc,
        uart_base,
        uart_irq,
        timer_irq,
        gicd_base: madt.gicd_base,
        gic_version: madt.gic_version,
        gicc_base: madt.gicc_base,
        gicr_base: madt.gicr_base,
        v2m,
        mcfg_ecam,
        nr_cpus: madt.nr_cpus,
        mpidrs: madt.mpidrs,
        aml: empty_aml_summary(),
    };

    *ACPI_STATE.lock_irqsave() = Some(AcpiState {
        early,
        tables: Vec::new(),
        ns: None,
    });
    Some(early)
}

fn read_full_table(pa: u64) -> Option<([u8; 4], Vec<u8>)> {
    if pa == 0 || pa >= 0x1_4000_0000 {
        return None;
    }
    let mut hdr_buf = [0u8; 36];
    read_phys_bytes(pa, &mut hdr_buf);
    let hdr = parse_sdt_header(&hdr_buf)?;
    let len = hdr.length as usize;
    if len < 36 || len > 4 * 1024 * 1024 {
        return None;
    }
    let mut raw = vec_zeroed(len);
    slice_copy_from_slice(&mut raw.as_mut_slice()[..36], &hdr_buf);
    read_phys_bytes(pa + 36, &mut raw.as_mut_slice()[36..]);
    if verify_sdt_table(raw.as_slice()).is_none() {
        return None;
    }
    Some((hdr.sig, raw))
}

fn sig_to_string(sig: [u8; 4]) -> String {
    let mut s = String::new();
    let mut i: usize = 0;
    while i < 4
        invariant
            0 <= i <= 4,
        decreases 4 - i,
    {
        let b = sig[i];
        if b >= 0x21u8 && b <= 0x7eu8 {
            s.push(b as char);
        } else {
            s.push('_');
        }
        i += 1;
    }
    s
}

fn push_named_table(
    tables: &mut Vec<(String, Vec<u8>)>,
    dup_names: &mut Vec<String>,
    dup_counts: &mut Vec<usize>,
    sig: [u8; 4],
    raw: Vec<u8>,
)
    requires
        old(dup_names)@.len() == old(dup_counts)@.len(),
    ensures
        final(dup_names)@.len() == final(dup_counts)@.len(),
{
    let base = sig_to_string(sig);
    let n = dup_names.len();
    let mut found_idx: Option<usize> = None;
    let mut k: usize = 0;
    while k < n
        invariant
            n == dup_names@.len(),
            n == dup_counts@.len(),
            0 <= k <= n,
            found_idx.is_some() ==> found_idx.unwrap() < n,
        decreases n - k,
    {
        if bytes_eq(dup_names[k].as_str().as_bytes(), base.as_str().as_bytes()) {
            found_idx = Some(k);
            break;
        }
        k += 1;
    }
    let idx = match found_idx {
        Some(pos) => {
            let next = dup_counts[pos].wrapping_add(1);
            vfs::vops::vec_set(dup_counts, pos, next);
            next
        }
        None => {
            dup_names.push(base.clone());
            dup_counts.push(1);
            1
        }
    };
    let name = if idx > 1 {
        let mut s = base;
        push_dec_u64(&mut s, idx as u64);
        s
    } else {
        base
    };
    tables.push((name, raw));
}

/// Snapshot all raw ACPI tables after `memory::init` so `/sys/firmware/acpi/tables` can expose them,
/// and interpret DSDT/SSDT AML + static PPTT/IORT tables into `AcpiEarlyInfo::aml`.
pub fn collect_tables() {
    let (xsdt_pa, dsdt_pa) = {
        let g = ACPI_STATE.lock_irqsave();
        let st = match g.as_ref() {
            Some(v) => v,
            None => return,
        };
        (st.early.xsdt_pa, st.early.dsdt_pa)
    };
    let mut tables: Vec<(String, Vec<u8>)> = Vec::new();
    let mut dup_names: Vec<String> = Vec::new();
    let mut dup_counts: Vec<usize> = Vec::new();

    if dsdt_pa != 0 {
        if let Some((sig, raw)) = read_full_table(dsdt_pa) {
            push_named_table(&mut tables, &mut dup_names, &mut dup_counts, sig, raw);
        }
    }
    if let Some((_, xsdt_raw)) = read_full_table(xsdt_pa) {
        let cnt = xsdt_entry_count(xsdt_raw.as_slice());
        let mut i: usize = 0;
        while i < cnt
            invariant
                0 <= i <= cnt,
                dup_names@.len() == dup_counts@.len(),
            decreases cnt - i,
        {
            if let Some(tpa) = parse_xsdt_entry(xsdt_raw.as_slice(), i) {
                if let Some((sig, raw)) = read_full_table(tpa) {
                    push_named_table(&mut tables, &mut dup_names, &mut dup_counts, sig, raw);
                }
            }
            i += 1;
        }
    }

    let tlen = tables.len();
    let mut aml_slices: Vec<&[u8]> = Vec::new();
    let mut i: usize = 0;
    while i < tlen
        invariant
            tlen == tables@.len(),
            0 <= i <= tlen,
        decreases tlen - i,
    {
        if bytes_eq(tables[i].0.as_str().as_bytes(), b"DSDT") {
            aml_slices.push(tables[i].1.as_slice());
        }
        i += 1;
    }
    i = 0;
    while i < tlen
        invariant
            tlen == tables@.len(),
            0 <= i <= tlen,
        decreases tlen - i,
    {
        if bytes_starts_with(tables[i].0.as_str().as_bytes(), b"SSDT") {
            aml_slices.push(tables[i].1.as_slice());
        }
        i += 1;
    }
    let ns_opt = if !aml_slices.is_empty() {
        Some(crate::aml::parse_tables(aml_slices.as_slice()))
    } else {
        None
    };
    let mut pptt_opt: Option<crate::aml::PpttInfo> = None;
    let mut iort_opt: Option<crate::aml::IortInfo> = None;
    i = 0;
    while i < tlen
        invariant
            tlen == tables@.len(),
            0 <= i <= tlen,
        decreases tlen - i,
    {
        if pptt_opt.is_none() && bytes_eq(tables[i].0.as_str().as_bytes(), b"PPTT") {
            pptt_opt = crate::aml::parse_pptt(tables[i].1.as_slice());
        }
        if iort_opt.is_none() && bytes_eq(tables[i].0.as_str().as_bytes(), b"IORT") {
            iort_opt = crate::aml::parse_iort(tables[i].1.as_slice());
        }
        i += 1;
    }
    let summary = if let Some(ref ns) = ns_opt {
        let plat = crate::aml::discover_platform(ns);
        summarize_platform(&plat, &pptt_opt, &iort_opt)
    } else {
        let empty_plat = crate::aml::AcpiPlatformInfo {
            pl031: None,
            fw_cfg: None,
            pl011: None,
            pci_mmio32: None,
            pci_mmio64: None,
            pci_io: None,
            pci_bus_range: None,
            pci_prt: Vec::new(),
            ged_irq: None,
            has_power_button: false,
        };
        summarize_platform(&empty_plat, &pptt_opt, &iort_opt)
    };

    if let Some(ref mut st) = *ACPI_STATE.lock_irqsave() {
        st.early.aml = summary;
        st.tables = tables;
        st.ns = ns_opt;
    }
}

pub fn ged_handle_irq(gsi: u32) -> Option<(Vec<u8>, u8)> {
    let mut g = ACPI_STATE.lock_irqsave();
    let st = g.as_mut()?;
    let ns = st.ns.as_mut()?;
    crate::aml::eval_ged_event(ns, gsi)
}

pub fn info() -> Option<AcpiEarlyInfo> {
    let g = ACPI_STATE.lock_irqsave();
    match g.as_ref() {
        Some(s) => Some(s.early),
        None => None,
    }
}

fn acpi_u64_line(v: u64) -> String {
    let mut s = String::new();
    push_dec_u64(&mut s, v);
    s.push('\n');
    s
}

fn clone_named_tables(src: &Vec<(String, Vec<u8>)>) -> Vec<(String, Vec<u8>)> {
    let mut out: Vec<(String, Vec<u8>)> = Vec::new();
    let n = src.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == src@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        out.push((src[i].0.clone(), vec_from_slice(src[i].1.as_slice())));
        i += 1;
    }
    out
}

pub fn populate_sysfs(sys: &SynthFs) {
    let (prof, tables) = {
        let g = ACPI_STATE.lock_irqsave();
        match g.as_ref() {
            Some(s) => (s.early.preferred_profile, clone_named_tables(&s.tables)),
            None => return,
        }
    };
    sys.dir("firmware/acpi");
    sys.dir("firmware/acpi/tables");
    sys.text("firmware/acpi/pm_profile", move || acpi_u64_line(prof as u64));
    let n = tables.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == tables@.len(),
            0 <= i <= n,
        decreases n - i,
    {
        let mut path = String::new();
        path.push_str("firmware/acpi/tables/");
        path.push_str(tables[i].0.as_str());
        let bytes = vec_from_slice(tables[i].1.as_slice());
        sys.bytes(path.as_str(), 0o400, bytes);
        i += 1;
    }
}

} // verus!
