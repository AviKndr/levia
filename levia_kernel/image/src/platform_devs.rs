// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Platform device frameworks & runtime drivers for Lane B:
//! GPIO (`gpiochip0` PL061 / `gpiochip1` gpio-sim + v2 chardev ioctls),
//! I2C (`/dev/i2c-0` + virtual 256-byte EEPROM at `0x50`),
//! Common Clock Framework (`apb-pclk`, `uart-clk`, `gpio-clk`, `i2c-clk`),
//! IOMMU (`virtio-iommu` PCI `0x1af4:0x1057` + `iommu_group 0` `IovaDomain`),
//! NVMEM (`avos-nvmem0` + `mac_id` cell + sysfs handlers),
//! and Firmware loader (`request_firmware`, `get_fw_path`, `set_fw_path`).
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use image_arch::highmap::ioremap;
use image_arch::platform_fw::{
    self, fw_search_paths, fw_validate_name, nvmem_cell_mask, pl061_data_offset,
    validate_i2c_addr, validate_i2c_rdwr_msgs, validate_smbus_cmd, ClkKind, ClkTree, GpioChipCore,
    GpioLine, I2cBusCore, I2cMsgDesc, IovaDomain, NvmemCell, NvmemDeviceCore, VirtioIommuReqAttach,
    VirtioIommuReqDetach, VirtioIommuReqMap, VirtioIommuReqUnmap, GPIO_GET_CHIPINFO_IOCTL,
    GPIO_MAX_LINES, GPIO_V2_GET_LINEINFO_IOCTL, GPIO_V2_GET_LINE_IOCTL,
    GPIO_V2_LINE_ATTR_ID_DEBOUNCE, GPIO_V2_LINE_ATTR_ID_FLAGS,
    GPIO_V2_LINE_ATTR_ID_OUTPUT_VALUES, GPIO_V2_LINE_FLAG_ACTIVE_LOW, GPIO_V2_LINE_FLAG_OUTPUT,
    GPIO_V2_LINE_GET_VALUES_IOCTL, GPIO_V2_LINE_SET_CONFIG_IOCTL,
    GPIO_V2_LINE_SET_VALUES_IOCTL, I2C_EEPROM_ADDR, I2C_FUNCS, I2C_M_RD, I2C_RDWR,
    I2C_RDWR_IOCTL_MAX_MSGS, I2C_SLAVE, I2C_SLAVE_FORCE, I2C_SMBUS, I2C_SMBUS_BLOCK_DATA,
    I2C_SMBUS_READ, I2C_SMBUS_WRITE, I2C_SUPPORTED_FUNCS, I2C_TENBIT, IOVA_PROT_READ,
    IOVA_PROT_WRITE, PL061_GPIODIR, PL061_GPIOIC, PL061_GPIOIE, VIRTIO_IOMMU_MAP_F_READ,
    VIRTIO_IOMMU_MAP_F_WRITE,
};
use sync::hooks::{AtomicBoolCell, AtomicU64Cell};
use sync::lockdep::LockClass;
use sync::spin::SpinLock;
use vfs::errno::*;
use vfs::synthfs::SynthFs;
use vfs::{
    mkdev, vops, CharDevice, CharDeviceHandle, CharDeviceNode, CharDeviceNodeHandle, FsHandle,
    Vfs, S_IFCHR, S_IFMT, S_IFREG,
};

verus! {

pub const GPIO_CHRDEV_MAJOR: u32 = 254;
pub const I2C_CHRDEV_MAJOR: u32 = 89;

exec static GPIO0_CLASS: LockClass = LockClass::new("plat_gpio0");
exec static GPIO1_CLASS: LockClass = LockClass::new("plat_gpio1");
exec static GPIO_LINE_CLASS: LockClass = LockClass::new("plat_gpio_line");
exec static I2C0_CLASS: LockClass = LockClass::new("plat_i2c0");
exec static I2C_FILE_CLASS: LockClass = LockClass::new("plat_i2c_file");
exec static CLK_CLASS: LockClass = LockClass::new("plat_clk");
exec static IOMMU_CLASS: LockClass = LockClass::new("plat_iommu");
exec static NVMEM_CLASS: LockClass = LockClass::new("plat_nvmem");
exec static FW_CLASS: LockClass = LockClass::new("plat_fw");

struct GpioChipState {
    core: GpioChipCore,
    pl061_va: Option<u64>,
    consumers: Vec<String>,
}

fn empty_consumers(n: usize) -> Vec<String> {
    let mut v = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            v@.len() == i,
        decreases n - i,
    {
        v.push(String::new());
        i += 1;
    }
    v
}

fn make_chip_state(ngpio: usize, pl061_va: Option<u64>) -> GpioChipState {
    let core = match GpioChipCore::new(ngpio) {
        Ok(c) => c,
        Err(_) => match GpioChipCore::new(8) {
            Ok(c) => c,
            Err(_) => GpioChipCore { ngpio: 0, lines: Vec::new() },
        },
    };
    let cnt = core.ngpio;
    GpioChipState {
        core,
        pl061_va,
        consumers: empty_consumers(cnt),
    }
}

exec static GPIO0: SpinLock<Option<GpioChipState>> = SpinLock::new(&GPIO0_CLASS, None);
exec static GPIO1: SpinLock<Option<GpioChipState>> = SpinLock::new(&GPIO1_CLASS, None);
exec static NEXT_GPIO_OWNER_TAG: AtomicU64Cell = AtomicU64Cell::new(1);

exec static I2C0: SpinLock<Option<I2cBusCore>> = SpinLock::new(&I2C0_CLASS, None);
exec static CLK_TREE: SpinLock<Option<ClkTree>> = SpinLock::new(&CLK_CLASS, None);
exec static IOMMU_DOMAIN: SpinLock<Option<IovaDomain>> = SpinLock::new(&IOMMU_CLASS, None);
exec static IOMMU_PCI_PRESENT: AtomicBoolCell = AtomicBoolCell::new(false);
exec static NVMEM0: SpinLock<Option<NvmemDeviceCore>> = SpinLock::new(&NVMEM_CLASS, None);
exec static FW_PATH: SpinLock<String> = SpinLock::new(&FW_CLASS, String::new());
exec static INITIALIZED: AtomicBoolCell = AtomicBoolCell::new(false);

fn ensure_gpio_state(chip_idx: usize) {
    if chip_idx == 0 {
        let mut g = GPIO0.lock_irqsave();
        if g.is_none() {
            *g = Some(make_chip_state(8, None));
        }
    } else {
        let mut g = GPIO1.lock_irqsave();
        if g.is_none() {
            *g = Some(make_chip_state(16, None));
        }
    }
}

fn ensure_i2c_state() {
    let mut g = I2C0.lock_irqsave();
    if g.is_none() {
        *g = Some(I2cBusCore::new());
    }
}

fn ensure_clk_state() {
    let mut g = CLK_TREE.lock_irqsave();
    if g.is_none() {
        let mut tree = ClkTree::new();
        let apb = match tree.register("apb-pclk", ClkKind::FixedRate { rate_hz: 24_000_000 }) {
            Ok(id) => id,
            Err(_) => 0,
        };
        if let Ok(u) = tree.register("uart-clk", ClkKind::Gate { parent: apb, enabled: true }) {
            let _ = tree.prepare(u);
            let _ = tree.enable(u);
        }
        if let Ok(gp) = tree.register("gpio-clk", ClkKind::Gate { parent: apb, enabled: true }) {
            let _ = tree.prepare(gp);
            let _ = tree.enable(gp);
        }
        if let Ok(i2c) = tree.register("i2c-clk", ClkKind::Divider { parent: apb, div: 60 }) {
            let _ = tree.prepare(i2c);
            let _ = tree.enable(i2c);
        }
        *g = Some(tree);
    }
}

fn ensure_iommu_state() {
    let mut g = IOMMU_DOMAIN.lock_irqsave();
    if g.is_none() {
        *g = Some(IovaDomain::new());
    }
}

fn make_default_nvmem() -> NvmemDeviceCore {
    let mut nv = match NvmemDeviceCore::new(256, false) {
        Ok(d) => d,
        Err(_) => NvmemDeviceCore { data: Vec::new(), size: 0, read_only: false },
    };
    if nv.size == 256 {
        let mac: [u8; 6] = [0x02, 0x41, 0x56, 0x4f, 0x53, 0x01];
        let _ = nv.write(0, &mac);
    }
    nv
}

fn ensure_nvmem_state() {
    let mut g = NVMEM0.lock_irqsave();
    if g.is_none() {
        *g = Some(make_default_nvmem());
    }
}

fn pl061_sync_line(va: u64, offset: usize, is_out: bool, phys_val: bool) {
    if offset < 8 {
        let mask: u8 = 1u8 << (offset as u8);
        let dir = crate::sysreg::mmio_read(va.wrapping_add(PL061_GPIODIR));
        let next_dir = if is_out { dir | (mask as u32) } else { dir & !(mask as u32) };
        crate::sysreg::mmio_write(va.wrapping_add(PL061_GPIODIR), next_dir);
        if is_out {
            let data_off = pl061_data_offset(mask) as u64;
            let data_val: u32 = if phys_val { mask as u32 } else { 0 };
            crate::sysreg::mmio_write(va.wrapping_add(data_off), data_val);
        }
    }
}

fn pl061_read_line(va: u64, offset: usize) -> Option<bool> {
    if offset < 8 {
        let mask: u8 = 1u8 << (offset as u8);
        let data_off = pl061_data_offset(mask) as u64;
        let v = crate::sysreg::mmio_read(va.wrapping_add(data_off));
        Some((v & (mask as u32)) != 0)
    } else {
        None
    }
}

fn copy_cstr_padded(dst: &mut [u8], src: &[u8])
    requires
        old(dst)@.len() > 0,
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    vops::slice_fill(dst, 0u8);
    let max_copy = dst.len() - 1;
    let mut i: usize = 0;
    while i < src.len() && i < max_copy
        invariant
            0 <= i <= src@.len(),
            i <= max_copy < dst@.len(),
            dst@.len() == old(dst)@.len(),
        decreases max_copy - i,
    {
        if src[i] == 0 {
            break;
        }
        dst[i] = src[i];
        i += 1;
    }
}

fn read_cstr_from_buf(b: &[u8]) -> String {
    let mut end: usize = 0;
    while end < b.len() && b[end] != 0
        invariant
            0 <= end <= b@.len(),
        decreases b@.len() - end,
    {
        end += 1;
    }
    match vops::bytes_slice_to_utf8_string(&b[..end]) {
        Ok(s) => s,
        Err(_) => String::new(),
    }
}

fn u64_from_slice_le(b: &[u8], off: usize) -> u64
    requires
        off + 8 <= b@.len(),
{
    vops::u64_from_le([
        b[off], b[off + 1], b[off + 2], b[off + 3],
        b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

fn u32_from_slice_le(b: &[u8], off: usize) -> u32
    requires
        off + 4 <= b@.len(),
{
    vops::u32_from_le([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

fn u16_from_slice_le(b: &[u8], off: usize) -> u16
    requires
        off + 2 <= b@.len(),
{
    vops::u16_from_le([b[off], b[off + 1]])
}

fn write_u32_le(b: &mut [u8], off: usize, v: u32)
    requires
        off + 4 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let le = vops::u32_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
    b[off + 2] = le[2];
    b[off + 3] = le[3];
}

fn write_u64_le(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8 <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let le = vops::u64_to_le(v);
    b[off] = le[0];
    b[off + 1] = le[1];
    b[off + 2] = le[2];
    b[off + 3] = le[3];
    b[off + 4] = le[4];
    b[off + 5] = le[5];
    b[off + 6] = le[6];
    b[off + 7] = le[7];
}

// ============================================================================
// GPIO v2 chardev & line-handle implementation
// ============================================================================

fn gpio_build_chipinfo(chip_idx: usize) -> [u8; 68] {
    ensure_gpio_state(chip_idx);
    let ngpio = if chip_idx == 0 {
        let g = GPIO0.lock_irqsave();
        match &*g {
            Some(ref st) => st.core.ngpio,
            None => 8,
        }
    } else {
        let g = GPIO1.lock_irqsave();
        match &*g {
            Some(ref st) => st.core.ngpio,
            None => 16,
        }
    };
    let mut out = [0u8; 68];
    let name = if chip_idx == 0 { b"gpiochip0".as_slice() } else { b"gpiochip1".as_slice() };
    let label = if chip_idx == 0 { b"pl061".as_slice() } else { b"gpio-sim".as_slice() };
    copy_cstr_padded(&mut out[0..32], name);
    copy_cstr_padded(&mut out[32..64], label);
    write_u32_le(&mut out, 64, ngpio as u32);
    out
}

fn gpio_fill_lineinfo_in(st: &GpioChipState, buf: &mut [u8]) -> vfs::Result<()>
    requires
        old(buf)@.len() == 256,
    ensures
        final(buf)@.len() == 256,
{
    let off = u32_from_slice_le(buf, 64) as usize;
    if off >= st.core.ngpio || !st.core.is_wf() {
        return Err(EINVAL);
    }
    let line = st.core.lines[off];
    vops::slice_fill(buf, 0u8);
    let mut lname = String::from("gpio");
    vops::push_dec_u64(&mut lname, off as u64);
    copy_cstr_padded(&mut buf[0..32], lname.as_str().as_bytes());
    if line.requested && off < st.consumers.len() {
        copy_cstr_padded(&mut buf[32..64], st.consumers[off].as_str().as_bytes());
    }
    write_u32_le(buf, 64, off as u32);
    let num_attrs: u32 = if line.debounce_us > 0 { 1 } else { 0 };
    write_u32_le(buf, 68, num_attrs);
    write_u64_le(buf, 72, line.flags);
    if line.debounce_us > 0 {
        write_u32_le(buf, 80, GPIO_V2_LINE_ATTR_ID_DEBOUNCE);
        write_u64_le(buf, 88, line.debounce_us as u64);
    }
    Ok(())
}

fn gpio_build_lineinfo(chip_idx: usize, req_buf: &mut [u8]) -> vfs::Result<()>
    requires
        old(req_buf)@.len() == 256,
    ensures
        final(req_buf)@.len() == 256,
{
    ensure_gpio_state(chip_idx);
    if chip_idx == 0 {
        let g = GPIO0.lock_irqsave();
        match &*g {
            Some(ref st) => gpio_fill_lineinfo_in(st, req_buf),
            None => Err(ENODEV),
        }
    } else {
        let g = GPIO1.lock_irqsave();
        match &*g {
            Some(ref st) => gpio_fill_lineinfo_in(st, req_buf),
            None => Err(ENODEV),
        }
    }
}

fn gpio_apply_config_to_line(
    cfg_buf: &[u8],
    line_idx: usize,
    base_flags: &mut u64,
    out_val: &mut bool,
    has_out_val: &mut bool,
    debounce_us: &mut u32,
) -> vfs::Result<()>
    requires
        cfg_buf@.len() == 272,
        line_idx < 64,
{
    *base_flags = u64_from_slice_le(cfg_buf, 0);
    let num_attrs = u32_from_slice_le(cfg_buf, 8) as usize;
    if num_attrs > 10 {
        return Err(EINVAL);
    }
    let line_bit: u64 = 1u64 << (line_idx as u64);
    let mut ai: usize = 0;
    while ai < num_attrs
        invariant
            0 <= ai <= num_attrs <= 10usize,
            cfg_buf@.len() == 272,
        decreases num_attrs - ai,
    {
        let off = 32 + ai * 24;
        let attr_id = u32_from_slice_le(cfg_buf, off);
        let attr_val = u64_from_slice_le(cfg_buf, off + 8);
        let mask = u64_from_slice_le(cfg_buf, off + 16);
        if (mask & line_bit) != 0 {
            if attr_id == GPIO_V2_LINE_ATTR_ID_FLAGS {
                *base_flags = attr_val;
            } else if attr_id == GPIO_V2_LINE_ATTR_ID_OUTPUT_VALUES {
                *has_out_val = true;
                *out_val = (attr_val & line_bit) != 0;
            } else if attr_id == GPIO_V2_LINE_ATTR_ID_DEBOUNCE {
                #[verifier::truncate]
                let d = attr_val as u32;
                *debounce_us = d;
            } else {
                return Err(EINVAL);
            }
        }
        ai += 1;
    }
    Ok(())
}

fn gpio_request_lines_in(
    st: &mut GpioChipState,
    req_buf: &[u8],
    owner_tag: u64,
) -> vfs::Result<Vec<usize>>
    requires
        req_buf@.len() == 592,
{
    if !st.core.is_wf() {
        return Err(EINVAL);
    }
    let num_lines = u32_from_slice_le(req_buf, 560) as usize;
    if num_lines == 0 || num_lines > GPIO_MAX_LINES {
        return Err(EINVAL);
    }
    let consumer = read_cstr_from_buf(&req_buf[256..288]);
    let cfg_slice = &req_buf[288..560];
    let mut offsets: Vec<usize> = Vec::with_capacity(num_lines);
    let mut i: usize = 0;
    while i < num_lines
        invariant
            0 <= i <= num_lines <= GPIO_MAX_LINES,
            offsets@.len() == i,
            req_buf@.len() == 592,
            cfg_slice@.len() == 272,
            st.core.wf(),
        decreases num_lines - i,
    {
        let off = u32_from_slice_le(req_buf, i * 4) as usize;
        if off >= st.core.ngpio {
            // Rollback previously requested lines in this batch.
            let mut ri: usize = 0;
            while ri < offsets.len()
                invariant
                    0 <= ri <= offsets@.len(),
                    st.core.wf(),
                decreases offsets@.len() - ri,
            {
                let _ = st.core.release_line(offsets[ri]);
                ri += 1;
            }
            return Err(EINVAL);
        }
        // Reject duplicate offsets in the same request.
        let mut dup = false;
        let mut di: usize = 0;
        while di < offsets.len()
            invariant
                0 <= di <= offsets@.len(),
            decreases offsets@.len() - di,
        {
            if offsets[di] == off {
                dup = true;
                break;
            }
            di += 1;
        }
        if dup {
            let mut ri: usize = 0;
            while ri < offsets.len()
                invariant
                    0 <= ri <= offsets@.len(),
                    st.core.wf(),
                decreases offsets@.len() - ri,
            {
                let _ = st.core.release_line(offsets[ri]);
                ri += 1;
            }
            return Err(EBUSY);
        }
        let mut flags: u64 = 0;
        let mut out_val = false;
        let mut has_out_val = false;
        let mut debounce_us: u32 = 0;
        if gpio_apply_config_to_line(
            cfg_slice,
            i,
            &mut flags,
            &mut out_val,
            &mut has_out_val,
            &mut debounce_us,
        )
        .is_err()
        {
            let mut ri: usize = 0;
            while ri < offsets.len()
                invariant
                    0 <= ri <= offsets@.len(),
                    st.core.wf(),
                decreases offsets@.len() - ri,
            {
                let _ = st.core.release_line(offsets[ri]);
                ri += 1;
            }
            return Err(EINVAL);
        }
        match st.core.request_line(off, flags, out_val) {
            Ok(()) => {
                let _ = st.core.set_owner_tag(off, owner_tag);
                if debounce_us > 0 {
                    let _ = st.core.set_config(off, flags, debounce_us);
                }
                if off < st.consumers.len() {
                    vops::vec_set(&mut st.consumers, off, consumer.clone());
                }
                if let Some(va) = st.pl061_va {
                    let line = st.core.lines[off];
                    pl061_sync_line(va, off, line.direction_out, line.value);
                }
                offsets.push(off);
            }
            Err(e) => {
                let mut ri: usize = 0;
                while ri < offsets.len()
                    invariant
                        0 <= ri <= offsets@.len(),
                        st.core.wf(),
                    decreases offsets@.len() - ri,
                {
                    let _ = st.core.release_line(offsets[ri]);
                    ri += 1;
                }
                return Err(e);
            }
        }
        i += 1;
    }
    Ok(offsets)
}

fn gpio_release_lines_in(st: &mut GpioChipState, offsets: &[usize]) {
    if !st.core.is_wf() {
        return;
    }
    let mut i: usize = 0;
    while i < offsets.len()
        invariant
            0 <= i <= offsets@.len(),
            st.core.wf(),
        decreases offsets@.len() - i,
    {
        let off = offsets[i];
        let _ = st.core.release_line(off);
        if off < st.consumers.len() {
            vops::vec_set(&mut st.consumers, off, String::new());
        }
        if let Some(va) = st.pl061_va {
            if off < 8 {
                pl061_sync_line(va, off, false, false);
            }
        }
        i += 1;
    }
}

fn gpio_release_lines(chip_idx: usize, offsets: &[usize]) {
    if chip_idx == 0 {
        let mut g = GPIO0.lock_irqsave();
        if let Some(ref mut st) = *g {
            gpio_release_lines_in(st, offsets);
        }
    } else {
        let mut g = GPIO1.lock_irqsave();
        if let Some(ref mut st) = *g {
            gpio_release_lines_in(st, offsets);
        }
    }
}

fn gpio_line_get_values_in(st: &GpioChipState, offsets: &[usize], mask: u64) -> vfs::Result<u64> {
    if !st.core.is_wf() {
        return Err(EINVAL);
    }
    let mut bits: u64 = 0;
    let mut i: usize = 0;
    while i < offsets.len() && i < 64
        invariant
            0 <= i <= offsets@.len(),
            st.core.wf(),
        decreases offsets@.len() - i,
    {
        let bit_mask: u64 = 1u64 << (i as u64);
        if (mask & bit_mask) != 0 {
            let off = offsets[i];
            let mut val = st.core.get_value(off)?;
            if let Some(va) = st.pl061_va {
                if off < st.core.ngpio && !st.core.lines[off].direction_out {
                    if let Some(raw) = pl061_read_line(va, off) {
                        val = raw ^ st.core.lines[off].active_low;
                    }
                }
            }
            if val {
                bits = bits | bit_mask;
            }
        }
        i += 1;
    }
    Ok(bits)
}

fn gpio_line_set_values_in(st: &mut GpioChipState, offsets: &[usize], bits: u64, mask: u64) -> vfs::Result<()> {
    if !st.core.is_wf() {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < offsets.len() && i < 64
        invariant
            0 <= i <= offsets@.len(),
            st.core.wf(),
        decreases offsets@.len() - i,
    {
        let bit_mask: u64 = 1u64 << (i as u64);
        if (mask & bit_mask) != 0 {
            let off = offsets[i];
            let val = (bits & bit_mask) != 0;
            st.core.set_value(off, val)?;
            if let Some(va) = st.pl061_va {
                if off < st.core.ngpio {
                    let line = st.core.lines[off];
                    pl061_sync_line(va, off, line.direction_out, line.value);
                }
            }
        }
        i += 1;
    }
    Ok(())
}

fn gpio_line_set_config_in(st: &mut GpioChipState, offsets: &[usize], cfg_buf: &[u8]) -> vfs::Result<()>
    requires
        cfg_buf@.len() == 272,
{
    if !st.core.is_wf() {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < offsets.len() && i < 64
        invariant
            0 <= i <= offsets@.len(),
            cfg_buf@.len() == 272,
            st.core.wf(),
        decreases offsets@.len() - i,
    {
        let off = offsets[i];
        let mut flags: u64 = 0;
        let mut out_val = false;
        let mut has_out_val = false;
        let mut debounce_us: u32 = 0;
        gpio_apply_config_to_line(cfg_buf, i, &mut flags, &mut out_val, &mut has_out_val, &mut debounce_us)?;
        st.core.set_config(off, flags, debounce_us)?;
        if has_out_val && (flags & GPIO_V2_LINE_FLAG_OUTPUT) != 0 {
            st.core.set_value(off, out_val)?;
        }
        if let Some(va) = st.pl061_va {
            if off < st.core.ngpio {
                let line = st.core.lines[off];
                pl061_sync_line(va, off, line.direction_out, line.value);
            }
        }
        i += 1;
    }
    Ok(())
}

pub struct GpioLineFile {
    chip_idx: usize,
    offsets: SpinLock<Vec<usize>>,
}

impl GpioLineFile {
    fn new(chip_idx: usize, offsets: Vec<usize>) -> Self {
        GpioLineFile {
            chip_idx,
            offsets: SpinLock::new(&GPIO_LINE_CLASS, offsets),
        }
    }
}

impl CharDevice for GpioLineFile {
    fn close(&self) {
        let mut offs = self.offsets.lock_irqsave();
        if !offs.is_empty() {
            let owned = vops::mem_replace(&mut *offs, Vec::new());
            vops::drop_val(offs);
            gpio_release_lines(self.chip_idx, owned.as_slice());
        }
    }

    fn read(&self, _off: u64, _buf: &mut [u8], _nonblock: bool) -> vfs::Result<usize> {
        Err(EAGAIN)
    }

    fn write(&self, _off: u64, _buf: &[u8]) -> vfs::Result<usize> {
        Err(EINVAL)
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        let offs = self.offsets.lock_irqsave().clone();
        if cmd == GPIO_V2_LINE_GET_VALUES_IOCTL {
            let mut vbuf = [0u8; 16];
            if crate::uaccess::copy_from_user(&mut vbuf, arg).is_err() {
                return Err(EFAULT);
            }
            let mask = u64_from_slice_le(&vbuf, 8);
            let bits = if self.chip_idx == 0 {
                let g = GPIO0.lock_irqsave();
                match &*g {
                    Some(ref st) => gpio_line_get_values_in(st, offs.as_slice(), mask)?,
                    None => return Err(ENODEV),
                }
            } else {
                let g = GPIO1.lock_irqsave();
                match &*g {
                    Some(ref st) => gpio_line_get_values_in(st, offs.as_slice(), mask)?,
                    None => return Err(ENODEV),
                }
            };
            write_u64_le(&mut vbuf, 0, bits);
            if crate::uaccess::copy_to_user(arg, &vbuf).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        } else if cmd == GPIO_V2_LINE_SET_VALUES_IOCTL {
            let mut vbuf = [0u8; 16];
            if crate::uaccess::copy_from_user(&mut vbuf, arg).is_err() {
                return Err(EFAULT);
            }
            let bits = u64_from_slice_le(&vbuf, 0);
            let mask = u64_from_slice_le(&vbuf, 8);
            if self.chip_idx == 0 {
                let mut g = GPIO0.lock_irqsave();
                match &mut *g {
                    Some(ref mut st) => gpio_line_set_values_in(st, offs.as_slice(), bits, mask)?,
                    None => return Err(ENODEV),
                }
            } else {
                let mut g = GPIO1.lock_irqsave();
                match &mut *g {
                    Some(ref mut st) => gpio_line_set_values_in(st, offs.as_slice(), bits, mask)?,
                    None => return Err(ENODEV),
                }
            }
            Ok(0)
        } else if cmd == GPIO_V2_LINE_SET_CONFIG_IOCTL {
            let mut cbuf = [0u8; 272];
            if crate::uaccess::copy_from_user(&mut cbuf, arg).is_err() {
                return Err(EFAULT);
            }
            if self.chip_idx == 0 {
                let mut g = GPIO0.lock_irqsave();
                match &mut *g {
                    Some(ref mut st) => gpio_line_set_config_in(st, offs.as_slice(), &cbuf)?,
                    None => return Err(ENODEV),
                }
            } else {
                let mut g = GPIO1.lock_irqsave();
                match &mut *g {
                    Some(ref mut st) => gpio_line_set_config_in(st, offs.as_slice(), &cbuf)?,
                    None => return Err(ENODEV),
                }
            }
            Ok(0)
        } else {
            Err(ENOTTY)
        }
    }
}

pub struct GpioChipDev {
    pub chip_idx: usize,
}

impl CharDeviceNode for GpioChipDev {}

impl CharDevice for GpioChipDev {
    fn read(&self, _off: u64, _buf: &mut [u8], _nonblock: bool) -> vfs::Result<usize> {
        Err(EINVAL)
    }

    fn write(&self, _off: u64, _buf: &[u8]) -> vfs::Result<usize> {
        Err(EINVAL)
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        ensure_gpio_state(self.chip_idx);
        if cmd == GPIO_GET_CHIPINFO_IOCTL {
            let info = gpio_build_chipinfo(self.chip_idx);
            if crate::uaccess::copy_to_user(arg, &info).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        } else if cmd == GPIO_V2_GET_LINEINFO_IOCTL {
            let mut buf = [0u8; 256];
            if crate::uaccess::copy_from_user(&mut buf, arg).is_err() {
                return Err(EFAULT);
            }
            gpio_build_lineinfo(self.chip_idx, &mut buf)?;
            if crate::uaccess::copy_to_user(arg, &buf).is_err() {
                return Err(EFAULT);
            }
            Ok(0)
        } else if cmd == GPIO_V2_GET_LINE_IOCTL {
            let mut rbuf = [0u8; 592];
            if crate::uaccess::copy_from_user(&mut rbuf, arg).is_err() {
                return Err(EFAULT);
            }
            let owner_tag = NEXT_GPIO_OWNER_TAG.fetch_add(1);
            let offsets = if self.chip_idx == 0 {
                let mut g = GPIO0.lock_irqsave();
                match &mut *g {
                    Some(ref mut st) => gpio_request_lines_in(st, &rbuf, owner_tag)?,
                    None => return Err(ENODEV),
                }
            } else {
                let mut g = GPIO1.lock_irqsave();
                match &mut *g {
                    Some(ref mut st) => gpio_request_lines_in(st, &rbuf, owner_tag)?,
                    None => return Err(ENODEV),
                }
            };
            let line_dev = CharDeviceHandle::new(Arc::new(GpioLineFile::new(self.chip_idx, offsets.clone())));
            let ns = crate::storage::ns();
            let loc = ns.root();
            let file = crate::process::File::new_with_path(
                crate::process::Kind::Chr { dev: line_dev, ns, loc },
                crate::process::O_RDWR,
                Some(String::from("anon_inode:gpio-line")),
            );
            let ft = match crate::syscall::files() {
                Ok(t) => t,
                Err(e) => {
                    gpio_release_lines(self.chip_idx, offsets.as_slice());
                    return Err(e);
                }
            };
            let fd = match ft.alloc(0, crate::process::Fd { file, cloexec: true }) {
                Ok(fd) => fd,
                Err(e) => {
                    gpio_release_lines(self.chip_idx, offsets.as_slice());
                    return Err(e);
                }
            };
            if fd < 0 {
                return Err(EINVAL);
            }
            write_u32_le(&mut rbuf, 588, fd as u32);
            if crate::uaccess::copy_to_user(arg, &rbuf).is_err() {
                // Keep fd installed so caller close/exit cleans up, or release explicitly:
                return Err(EFAULT);
            }
            Ok(0)
        } else {
            Err(ENOTTY)
        }
    }
}

// ============================================================================
// I2C chardev (/dev/i2c-0) implementation
// ============================================================================

pub struct I2cFile {
    slave_addr: SpinLock<u16>,
    tenbit: AtomicBoolCell,
}

impl CharDevice for I2cFile {
    fn read(&self, _off: u64, buf: &mut [u8], _nonblock: bool) -> vfs::Result<usize> {
        let addr = *self.slave_addr.lock_irqsave();
        let ten = self.tenbit.load();
        if addr == 0 {
            return Err(EINVAL);
        }
        if ten || addr != I2C_EEPROM_ADDR {
            return Err(ENXIO);
        }
        ensure_i2c_state();
        let mut g = I2C0.lock_irqsave();
        match &mut *g {
            Some(ref mut bus) => {
                if !bus.is_wf() { return Err(ENODEV); }
                bus.eeprom_read(buf)
            }
            _ => Err(ENODEV),
        }
    }

    fn write(&self, _off: u64, buf: &[u8]) -> vfs::Result<usize> {
        let addr = *self.slave_addr.lock_irqsave();
        let ten = self.tenbit.load();
        if addr == 0 {
            return Err(EINVAL);
        }
        if ten || addr != I2C_EEPROM_ADDR {
            return Err(ENXIO);
        }
        ensure_i2c_state();
        let mut g = I2C0.lock_irqsave();
        match &mut *g {
            Some(ref mut bus) => {
                if !bus.is_wf() { return Err(ENODEV); }
                bus.eeprom_write(buf)
            }
            _ => Err(ENODEV),
        }
    }

    fn ioctl(&self, cmd: u32, arg: u64) -> vfs::Result<i64> {
        ensure_i2c_state();
        if cmd == I2C_SLAVE || cmd == I2C_SLAVE_FORCE {
            if arg > 0x3ff {
                return Err(EINVAL);
            }
            let addr = arg as u16;
            let ten = self.tenbit.load();
            validate_i2c_addr(addr, ten)?;
            *self.slave_addr.lock_irqsave() = addr;
            Ok(0)
        } else if cmd == I2C_TENBIT {
            self.tenbit.store(arg != 0);
            Ok(0)
        } else if cmd == I2C_FUNCS {
            let funcs = I2C_SUPPORTED_FUNCS;
            match crate::uaccess::write_val(arg, &funcs) {
                Ok(()) => Ok(0),
                Err(_) => Err(EFAULT),
            }
        } else if cmd == I2C_RDWR {
            let mut data_hdr = [0u8; 16];
            if crate::uaccess::copy_from_user(&mut data_hdr, arg).is_err() {
                return Err(EFAULT);
            }
            let msgs_ptr = u64_from_slice_le(&data_hdr, 0);
            let nmsgs = u32_from_slice_le(&data_hdr, 8) as usize;
            if nmsgs == 0 || nmsgs > I2C_RDWR_IOCTL_MAX_MSGS {
                return Err(EINVAL);
            }
            let mut raw_msgs = vops::vec_zeroed(nmsgs * 16);
            if crate::uaccess::copy_from_user(raw_msgs.as_mut_slice(), msgs_ptr).is_err() {
                return Err(EFAULT);
            }
            let mut descs: Vec<I2cMsgDesc> = Vec::with_capacity(nmsgs);
            let mut ptrs: Vec<u64> = Vec::with_capacity(nmsgs);
            let mut i: usize = 0;
            while i < nmsgs
                invariant
                    0 <= i <= nmsgs <= I2C_RDWR_IOCTL_MAX_MSGS,
                    raw_msgs@.len() == nmsgs * 16,
                    descs@.len() == i,
                    ptrs@.len() == i,
                decreases nmsgs - i,
            {
                let base = i * 16;
                proof {
                    assert(base + 16 <= raw_msgs@.len()) by (nonlinear_arith)
                        requires
                            0 <= i < nmsgs <= I2C_RDWR_IOCTL_MAX_MSGS,
                            raw_msgs@.len() == nmsgs * 16,
                            base == i * 16;
                }
                let addr = u16_from_slice_le(raw_msgs.as_slice(), base);
                let flags = u16_from_slice_le(raw_msgs.as_slice(), base + 2);
                let len = u16_from_slice_le(raw_msgs.as_slice(), base + 4);
                let buf_ptr = u64_from_slice_le(raw_msgs.as_slice(), base + 8);
                descs.push(I2cMsgDesc { addr, flags, len });
                ptrs.push(buf_ptr);
                i += 1;
            }
            validate_i2c_rdwr_msgs(descs.as_slice())?;
            let mut k: usize = 0;
            while k < nmsgs
                invariant
                    0 <= k <= nmsgs,
                    descs@.len() == nmsgs,
                    ptrs@.len() == nmsgs,
                decreases nmsgs - k,
            {
                let m = descs[k];
                let uptr = ptrs[k];
                let mlen = m.len as usize;
                if (m.flags & I2C_M_RD) != 0 {
                    let mut rbuf = vops::vec_zeroed(mlen);
                    {
                        let mut g = I2C0.lock_irqsave();
                        match &mut *g {
                            Some(ref mut bus) => {
                                if !bus.is_wf() { return Err(ENODEV); }
                                let _ = bus.xfer_msg(m.addr, m.flags, &[], rbuf.as_mut_slice())?;
                            }
                            _ => return Err(ENODEV),
                        }
                    }
                    if mlen > 0 && crate::uaccess::copy_to_user(uptr, rbuf.as_slice()).is_err() {
                        return Err(EFAULT);
                    }
                } else {
                    let mut wbuf = vops::vec_zeroed(mlen);
                    if mlen > 0 && crate::uaccess::copy_from_user(wbuf.as_mut_slice(), uptr).is_err() {
                        return Err(EFAULT);
                    }
                    {
                        let mut g = I2C0.lock_irqsave();
                        match &mut *g {
                            Some(ref mut bus) => {
                                if !bus.is_wf() { return Err(ENODEV); }
                                let _ = bus.xfer_msg(m.addr, m.flags, wbuf.as_slice(), &mut [])?;
                            }
                            _ => return Err(ENODEV),
                        }
                    }
                }
                k += 1;
            }
            Ok(nmsgs as i64)
        } else if cmd == I2C_SMBUS {
            let mut hdr = [0u8; 16];
            if crate::uaccess::copy_from_user(&mut hdr, arg).is_err() {
                return Err(EFAULT);
            }
            let rw = hdr[0];
            let command = hdr[1];
            let size = u32_from_slice_le(&hdr, 4);
            let data_ptr = u64_from_slice_le(&hdr, 8);
            let mut sdata = [0u8; 34];
            if size != platform_fw::I2C_SMBUS_QUICK {
                if data_ptr == 0 {
                    return Err(EINVAL);
                }
                if crate::uaccess::copy_from_user(&mut sdata, data_ptr).is_err() {
                    return Err(EFAULT);
                }
            }
            let blk_len: usize = if size == I2C_SMBUS_BLOCK_DATA { sdata[0] as usize } else { 0 };
            validate_smbus_cmd(rw, size, blk_len)?;
            let addr = *self.slave_addr.lock_irqsave();
            let ten = self.tenbit.load();
            if addr == 0 {
                return Err(EINVAL);
            }
            {
                let mut g = I2C0.lock_irqsave();
                match &mut *g {
                    Some(ref mut bus) => {
                        if !bus.is_wf() { return Err(ENODEV); }
                        bus.set_tenbit(ten);
                        bus.smbus_xfer(addr, rw, command, size, &mut sdata)?;
                    }
                    _ => return Err(ENODEV),
                }
            }
            if rw == I2C_SMBUS_READ && size != platform_fw::I2C_SMBUS_QUICK {
                if crate::uaccess::copy_to_user(data_ptr, &sdata).is_err() {
                    return Err(EFAULT);
                }
            }
            Ok(0)
        } else {
            Err(ENOTTY)
        }
    }
}

pub struct I2cBusDev;

impl CharDevice for I2cBusDev {
    fn read(&self, _off: u64, _buf: &mut [u8], _nonblock: bool) -> vfs::Result<usize> {
        Err(EINVAL)
    }

    fn write(&self, _off: u64, _buf: &[u8]) -> vfs::Result<usize> {
        Err(EINVAL)
    }
}

impl CharDeviceNode for I2cBusDev {
    fn open(&self, _flags: u32) -> vfs::Result<Option<CharDeviceHandle>> {
        ensure_i2c_state();
        Ok(Some(CharDeviceHandle::new(Arc::new(I2cFile {
            slave_addr: SpinLock::new(&I2C_FILE_CLASS, 0),
            tenbit: AtomicBoolCell::new(false),
        }))))
    }
}

// ============================================================================
// DT probing, PCI virtio-iommu detection, init & public subsystem APIs
// ============================================================================

fn dtb_has_virtio_iommu_pci() -> bool {
    let (devs, _, _, _) = crate::devmodel::snapshot_state();
    let mut i: usize = 0;
    while i < devs.len()
        invariant
            0 <= i <= devs@.len(),
        decreases devs@.len() - i,
    {
        let d = &devs[i];
        if vops::str_eq(d.subsystem, "pci") {
            let mut j: usize = 0;
            while j < d.extra_uevent.len()
                invariant
                    0 <= j <= d.extra_uevent@.len(),
                decreases d.extra_uevent@.len() - j,
            {
                if vops::str_eq(d.extra_uevent[j].0.as_str(), "PCI_ID")
                    && vops::str_eq(d.extra_uevent[j].1.as_str(), "1AF4:1057")
                {
                    return true;
                }
                j += 1;
            }
        }
        i += 1;
    }
    false
}

fn scan_ecam_for_virtio_iommu(fdt: &dt::Fdt<'_>) -> bool {
    let Some(n) = fdt.find_compatible("pci-host-ecam-generic") else {
        return false;
    };
    let Some((ecam_pa, _)) = fdt.reg(n, 0) else {
        return false;
    };
    let ecam_va = if crate::pci::ecam_in_boot_map(ecam_pa) {
        crate::memory::p2v(ecam_pa)
    } else if let Some(va) = ioremap(ecam_pa, crate::pci::PCI_ECAM_BUS0_MAP_SIZE) {
        va
    } else {
        return false;
    };
    let mut slot: u8 = 0;
    while slot < 32
        invariant
            0 <= slot <= 32,
        decreases 32 - slot,
    {
        let id = crate::sysreg::mmio_read(crate::pci::ecam_cfg_va(ecam_va, 0, slot, 0, 0));
        if id == 0x1057_1af4u32 {
            return true;
        }
        slot += 1;
    }
    false
}

fn probe_dt(dtb_va: usize) -> (Option<u64>, Option<u64>, bool) {
    if dtb_va == 0 {
        return (None, None, false);
    }
    let mut hdr = vops::vec_zeroed(40);
    crate::memory::read_virt_bytes(dtb_va as u64, hdr.as_mut_slice());
    let Some(total) = crate::fdt_totalsize_checked(hdr.as_slice()) else {
        return (None, None, false);
    };
    let mut blob = vops::vec_zeroed(total);
    crate::memory::read_virt_bytes(dtb_va as u64, blob.as_mut_slice());
    let Ok(fdt) = dt::Fdt::new(blob.as_slice()) else {
        return (None, None, false);
    };

    let mut pl061_va: Option<u64> = None;
    if let Some(n) = fdt.find_compatible("arm,pl061") {
        if let Some((pa, sz)) = fdt.reg(n, 0) {
            let map_sz = if sz == 0 { 0x1000 } else { sz };
            if let Some(va) = ioremap(pa, map_sz) {
                // Mask and clear all PL061 interrupts on probe.
                crate::sysreg::mmio_write(va.wrapping_add(PL061_GPIOIE), 0);
                crate::sysreg::mmio_write(va.wrapping_add(PL061_GPIOIC), 0xff);
                pl061_va = Some(va);
            }
        }
    }

    let mut dt_apb_hz: Option<u64> = None;
    if let Some(n) = fdt.find_compatible("fixed-clock") {
        if let Some(p) = fdt.prop(n, "clock-frequency") {
            if let Some(hz) = p.first_u32() {
                if hz > 0 {
                    dt_apb_hz = Some(hz as u64);
                }
            }
        }
    }

    let has_iommu = scan_ecam_for_virtio_iommu(&fdt);
    (pl061_va, dt_apb_hz, has_iommu)
}

pub fn init(dtb_va: usize) {
    let (pl061_va, dt_apb_hz, dt_iommu) = probe_dt(dtb_va);

    *GPIO0.lock_irqsave() = Some(make_chip_state(8, pl061_va));
    *GPIO1.lock_irqsave() = Some(make_chip_state(16, None));
    *I2C0.lock_irqsave() = Some(I2cBusCore::new());

    let apb_hz = match dt_apb_hz {
        Some(hz) => hz,
        None => 24_000_000,
    };
    let mut tree = ClkTree::new();
    let apb = match tree.register("apb-pclk", ClkKind::FixedRate { rate_hz: apb_hz }) {
        Ok(id) => id,
        Err(_) => 0,
    };
    if let Ok(u) = tree.register("uart-clk", ClkKind::Gate { parent: apb, enabled: true }) {
        let _ = tree.prepare(u);
        let _ = tree.enable(u);
    }
    if let Ok(gp) = tree.register("gpio-clk", ClkKind::Gate { parent: apb, enabled: true }) {
        let _ = tree.prepare(gp);
        let _ = tree.enable(gp);
    }
    if let Ok(i2c) = tree.register("i2c-clk", ClkKind::Divider { parent: apb, div: 60 }) {
        let _ = tree.prepare(i2c);
        let _ = tree.enable(i2c);
    }
    *CLK_TREE.lock_irqsave() = Some(tree);

    let iommu_pci = dt_iommu || dtb_has_virtio_iommu_pci();
    IOMMU_PCI_PRESENT.store(iommu_pci);
    if iommu_pci {
        let _ = VirtioIommuReqAttach { domain: 0, endpoint: 0 }.encode();
    }
    *IOMMU_DOMAIN.lock_irqsave() = Some(IovaDomain::new());
    *NVMEM0.lock_irqsave() = Some(make_default_nvmem());
    *FW_PATH.lock_irqsave() = String::new();
    INITIALIZED.store(true);
}

pub fn register_chrdevs(ns: &Vfs) {
    ensure_gpio_state(0);
    ensure_gpio_state(1);
    ensure_i2c_state();
    ns.register_chrdev(mkdev(GPIO_CHRDEV_MAJOR, 0), CharDeviceNodeHandle::new(Arc::new(GpioChipDev { chip_idx: 0 })));
    ns.register_chrdev(mkdev(GPIO_CHRDEV_MAJOR, 1), CharDeviceNodeHandle::new(Arc::new(GpioChipDev { chip_idx: 1 })));
    ns.register_chrdev(mkdev(I2C_CHRDEV_MAJOR, 0), CharDeviceNodeHandle::new(Arc::new(I2cBusDev)));
}

pub fn populate_devtmpfs(fs: &FsHandle) {
    let root = fs.root();
    let _ = fs.create(root, "gpiochip0", S_IFCHR | 0o660, mkdev(GPIO_CHRDEV_MAJOR, 0));
    let _ = fs.create(root, "gpiochip1", S_IFCHR | 0o660, mkdev(GPIO_CHRDEV_MAJOR, 1));
    let _ = fs.create(root, "i2c-0", S_IFCHR | 0o660, mkdev(I2C_CHRDEV_MAJOR, 0));
}

pub fn populate_sysfs(sys: &SynthFs) {
    sys.text("kernel/debug/clk/clk_summary", fmt_clk_summary);
    sys.text("kernel/iommu_groups/0/type", fmt_iommu_group_type);
    sys.text("bus/nvmem/devices/avos-nvmem0/type", nvmem_sysfs_type);
    sys.sized_file("bus/nvmem/devices/avos-nvmem0/nvmem", 0o644, 256, nvmem_sysfs_read);
    sys.rw(
        "module/firmware_class/parameters/path",
        || {
            let mut s = get_fw_path();
            s.push('\n');
            s
        },
        |b: &[u8]| -> vfs::Result<usize> {
            let s = vops::bytes_slice_to_utf8_string(b)?;
            set_fw_path(s.as_str())?;
            Ok(b.len())
        },
    );
}

pub fn fmt_clk_summary() -> String {
    ensure_clk_state();
    let g = CLK_TREE.lock_irqsave();
    match &*g {
        Some(ref tree) if tree.is_wf() => tree.format_clk_summary(),
        _ => String::new(),
    }
}

pub fn iommu_map(iova: u64, phys: u64, len: u64, prot: u32) -> Result<(), i32> {
    ensure_iommu_state();
    if len > 0 {
        if let Some(end_incl) = iova.checked_add(len - 1) {
            let mut wflags: u32 = 0;
            if (prot & IOVA_PROT_READ) != 0 {
                wflags = wflags | VIRTIO_IOMMU_MAP_F_READ;
            }
            if (prot & IOVA_PROT_WRITE) != 0 {
                wflags = wflags | VIRTIO_IOMMU_MAP_F_WRITE;
            }
            let _ = VirtioIommuReqMap {
                domain: 0,
                virt_start: iova,
                virt_end: end_incl,
                phys_start: phys,
                flags: wflags,
            }
            .encode();
        }
    }
    let mut g = IOMMU_DOMAIN.lock_irqsave();
    match &mut *g {
        Some(ref mut dom) => {
            if !dom.is_wf() { return Err(ENODEV); }
            dom.map(iova, phys, len, prot)
        }
        _ => Err(ENODEV),
    }
}

pub fn iommu_unmap(iova: u64, len: u64) -> Result<u64, i32> {
    ensure_iommu_state();
    if len > 0 {
        if let Some(end_incl) = iova.checked_add(len - 1) {
            let _ = VirtioIommuReqUnmap {
                domain: 0,
                virt_start: iova,
                virt_end: end_incl,
            }
            .encode();
        }
    }
    let mut g = IOMMU_DOMAIN.lock_irqsave();
    match &mut *g {
        Some(ref mut dom) => {
            if !dom.is_wf() { return Err(ENODEV); }
            dom.unmap(iova, len)
        }
        _ => Err(ENODEV),
    }
}

pub fn iommu_translate(iova: u64, len: u64, write: bool) -> Option<u64> {
    ensure_iommu_state();
    let g = IOMMU_DOMAIN.lock_irqsave();
    match &*g {
        Some(ref dom) if dom.is_wf() => dom.translate(iova, len, write),
        _ => None,
    }
}

pub fn fmt_iommu_group_type() -> String {
    if IOMMU_PCI_PRESENT.load() {
        String::from("DMA\n")
    } else {
        String::from("identity\n")
    }
}

pub fn read_nvmem(off: usize, n: usize) -> Result<Vec<u8>, i32> {
    ensure_nvmem_state();
    let g = NVMEM0.lock_irqsave();
    match &*g {
        Some(ref dev) if dev.is_wf() => dev.read(off, n),
        _ => Err(ENODEV),
    }
}

pub fn write_nvmem(off: usize, data: &[u8]) -> Result<usize, i32> {
    ensure_nvmem_state();
    let mut g = NVMEM0.lock_irqsave();
    match &mut *g {
        Some(ref mut dev) => {
            if !dev.is_wf() { return Err(ENODEV); }
            dev.write(off, data)
        }
        _ => Err(ENODEV),
    }
}

pub fn read_nvmem_cell(name: &str) -> Result<u64, i32> {
    ensure_nvmem_state();
    let cell = if vops::str_eq(name, "mac_id") {
        NvmemCell { offset: 0, bit_offset: 0, nbits: 48 }
    } else {
        return Err(ENOENT);
    };
    let g = NVMEM0.lock_irqsave();
    match &*g {
        Some(ref dev) if dev.is_wf() => cell.read_cell(dev),
        _ => Err(ENODEV),
    }
}

pub fn nvmem_sysfs_type() -> String {
    String::from("EEPROM\n")
}

pub fn nvmem_sysfs_read() -> Vec<u8> {
    match read_nvmem(0, 256) {
        Ok(v) => v,
        Err(_) => Vec::new(),
    }
}

pub fn nvmem_sysfs_write(off: u64, data: &[u8]) -> Result<usize, i32> {
    if off > (usize::MAX as u64) {
        return Err(EINVAL);
    }
    write_nvmem(off as usize, data)
}

pub fn get_fw_path() -> String {
    FW_PATH.lock_irqsave().clone()
}

pub fn set_fw_path(s: &str) -> Result<(), i32> {
    let trimmed = vops::bytes_trim(s.as_bytes());
    if trimmed.len() > 256 {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < trimmed.len()
        invariant
            0 <= i <= trimmed@.len(),
        decreases trimmed@.len() - i,
    {
        if trimmed[i] == 0 {
            return Err(EINVAL);
        }
        if i + 1 < trimmed.len() && trimmed[i] == b'.' && trimmed[i + 1] == b'.' {
            return Err(EINVAL);
        }
        i += 1;
    }
    let clean = vops::bytes_slice_to_utf8_string(trimmed)?;
    *FW_PATH.lock_irqsave() = clean;
    Ok(())
}

fn read_vfs_file_bytes(ns: &Arc<Vfs>, path: &str) -> Option<Vec<u8>> {
    let loc = match ns.resolve(ns.root(), path, true) {
        Ok(l) => l,
        Err(_) => return None,
    };
    let attr = match ns.stat(loc) {
        Ok(a) => a,
        Err(_) => return None,
    };
    if (attr.mode & S_IFMT) != S_IFREG || attr.size > 16 * 1024 * 1024 {
        return None;
    }
    let total = attr.size as usize;
    let fs = ns.fs(loc);
    let mut out = Vec::with_capacity(total);
    let mut off: u64 = 0;
    while out.len() < total
        invariant
            0 <= out@.len() <= total,
        decreases total - out@.len(),
    {
        let rem = total - out.len();
        let take = if rem > 4096 { 4096 } else { rem };
        let mut chunk = vops::vec_zeroed(take);
        let n = match fs.read(loc.ino, off, chunk.as_mut_slice()) {
            Ok(k) => k,
            Err(_) => return None,
        };
        if n == 0 {
            break;
        }
        let sl = chunk.as_slice();
        let got = if n < sl.len() { n } else { sl.len() };
        if got == 0 || got > rem {
            break;
        }
        vops::vec_extend_from_slice(&mut out, &sl[..got]);
        off = off.saturating_add(got as u64);
    }
    Some(out)
}

fn builtin_firmware(name: &str) -> Option<Vec<u8>> {
    if vops::str_eq(name, "avos/test.fw") || vops::str_eq(name, "test.fw") {
        Some(vops::vec_from_slice(b"AVOSFW1\0"))
    } else if vops::str_eq(name, "regulatory.db") {
        Some(vops::vec_from_slice(b"RGDB0001"))
    } else {
        None
    }
}

pub fn request_firmware(name: &str) -> Result<Vec<u8>, i32> {
    fw_validate_name(name)?;
    let custom = get_fw_path();
    let paths = fw_search_paths(custom.as_str(), name);
    let ns = crate::storage::ns();
    let mut i: usize = 0;
    while i < paths.len()
        invariant
            0 <= i <= paths@.len(),
        decreases paths@.len() - i,
    {
        if let Some(bytes) = read_vfs_file_bytes(&ns, paths[i].as_str()) {
            return Ok(bytes);
        }
        i += 1;
    }
    match builtin_firmware(name) {
        Some(b) => Ok(b),
        None => Err(ENOENT),
    }
}

// ============================================================================
// KUnit suite (kunit_run_platform_fw)
// ============================================================================

pub fn kunit_run_platform_fw() -> (u32, u32) {
    let mut pass: u32 = 0;
    let mut fail: u32 = 0;

    // 1. GPIO chip + exclusive ownership + release + PL061 math
    let dl = GpioLine::default_line();
    let g_ok = !dl.requested && match GpioChipCore::new(16) {
        Ok(mut chip) => {
            let r1 = chip.request_line(2, GPIO_V2_LINE_FLAG_OUTPUT, true).is_ok();
            let r2 = chip.request_line(2, GPIO_V2_LINE_FLAG_OUTPUT, false) == Err(EBUSY);
            let r3 = chip.get_value(2) == Ok(true);
            let r4 = chip.set_value(2, false).is_ok() && chip.get_value(2) == Ok(false);
            let r5 = chip.set_owner_tag(2, 99).is_ok();
            let r6 = chip.set_config(2, GPIO_V2_LINE_FLAG_OUTPUT | GPIO_V2_LINE_FLAG_ACTIVE_LOW, 100).is_ok();
            let r7 = chip.release_line(2).is_ok() && chip.request_line(2, GPIO_V2_LINE_FLAG_OUTPUT, true).is_ok();
            let r8 = pl061_data_offset(1) == 4 && pl061_data_offset(0xff) == 1020;
            let r9 = gpio_build_chipinfo(1)[64] == 16;
            r1 && r2 && r3 && r4 && r5 && r6 && r7 && r8 && r9
        }
        Err(_) => false,
    };
    if g_ok { pass += 1; } else { fail += 1; }

    // 2. I2C validation + EEPROM read/write/SMBus
    let i2c_ok = {
        let a1 = validate_i2c_addr(0x50, false).is_ok();
        let a2 = validate_i2c_addr(0x00, false) == Err(EINVAL);
        let a3 = validate_i2c_addr(0x78, false) == Err(EINVAL);
        let a4 = validate_i2c_addr(0x3ff, true).is_ok();
        let m_ok = validate_i2c_rdwr_msgs(&[I2cMsgDesc { addr: 0x50, flags: 0, len: 2 }]).is_ok();
        let s_ok = validate_smbus_cmd(I2C_SMBUS_WRITE, I2C_SMBUS_BLOCK_DATA, 4).is_ok();
        let mut bus = I2cBusCore::new();
        let b1 = bus.set_slave(0x50, false).is_ok();
        bus.set_tenbit(false);
        let b2 = bus.eeprom_write(&[0x08, 0x11, 0x22]).is_ok();
        let mut rbuf = [0u8; 2];
        let b3 = bus.xfer_msg(0x50, 0, &[0x08], &mut []).is_ok()
            && bus.xfer_msg(0x50, I2C_M_RD, &[], &mut rbuf) == Ok(2)
            && rbuf[0] == 0x11 && rbuf[1] == 0x22;
        let mut sdata = [0u8; 34];
        sdata[0] = 0x77;
        let b4 = bus.smbus_xfer(0x50, I2C_SMBUS_WRITE, 0x12, platform_fw::I2C_SMBUS_BYTE_DATA, &mut sdata).is_ok();
        sdata[0] = 0;
        let b5 = bus.smbus_xfer(0x50, I2C_SMBUS_READ, 0x12, platform_fw::I2C_SMBUS_BYTE_DATA, &mut sdata).is_ok()
            && sdata[0] == 0x77;
        a1 && a2 && a3 && a4 && m_ok && s_ok && b1 && b2 && b3 && b4 && b5
    };
    if i2c_ok { pass += 1; } else { fail += 1; }

    // 3. Common Clock Framework tree + live summary
    let clk_ok = {
        let mut ct = ClkTree::new();
        let r = match ct.register("root", ClkKind::FixedRate { rate_hz: 24_000_000 }) { Ok(v) => v, Err(_) => 0 };
        let g = match ct.register("gate", ClkKind::Gate { parent: r, enabled: false }) { Ok(v) => v, Err(_) => 0 };
        let d = match ct.register("div", ClkKind::Divider { parent: g, div: 4 }) { Ok(v) => v, Err(_) => 0 };
        let mut ps = [0usize; 8];
        ps[0] = r;
        ps[1] = d;
        let m = match ct.register("mux", ClkKind::Mux { parents: ps, num_parents: 2, selected: 1 }) { Ok(v) => v, Err(_) => 0 };
        let c1 = ct.calc_rate(m) == 6_000_000 && ct.set_mux_parent(m, 0).is_ok() && ct.calc_rate(m) == 24_000_000;
        let c2 = ct.set_divider(d, 2).is_ok() && ct.calc_rate(d) == 12_000_000;
        let c3 = !ct.valid_parent_acyclic(r, d);
        let c4 = ct.disable(d) == Err(EINVAL) && ct.unprepare(d) == Err(EINVAL);
        let c5 = ct.prepare(d).is_ok() && ct.enable(d).is_ok() && ct.disable(d).is_ok() && ct.unprepare(d).is_ok();
        let sum = fmt_clk_summary();
        let c6 = sum.as_str().len() > 0;
        c1 && c2 && c3 && c4 && c5 && c6
    };
    if clk_ok { pass += 1; } else { fail += 1; }

    // 4. IOMMU IOVA domain + virtio-iommu wire codecs + live helpers
    let iommu_ok = {
        let m1 = iommu_map(0x2000_0000, 0x8000_0000, 0x2000, IOVA_PROT_READ | IOVA_PROT_WRITE).is_ok();
        let m2 = iommu_map(0x2000_1000, 0x8000_1000, 0x1000, IOVA_PROT_READ) == Err(EEXIST);
        let t1 = iommu_translate(0x2000_1000, 0x1000, true) == Some(0x8000_1000);
        let u1 = iommu_unmap(0x2000_0000, 0x2000) == Ok(0x2000);
        let t2 = iommu_translate(0x2000_0000, 0x1000, false).is_none();
        let mut dom = IovaDomain::new();
        let d_ok = dom.map(0x1000, 0x4000_1000, 0x1000, IOVA_PROT_READ).is_ok() && dom.len() == 1;
        let att = VirtioIommuReqAttach { domain: 1, endpoint: 2 };
        let det = VirtioIommuReqDetach { domain: 1, endpoint: 2 };
        let mp = VirtioIommuReqMap { domain: 1, virt_start: 0x1000, virt_end: 0x1fff, phys_start: 0x4000_1000, flags: VIRTIO_IOMMU_MAP_F_READ };
        let ump = VirtioIommuReqUnmap { domain: 1, virt_start: 0x1000, virt_end: 0x1fff };
        let w_ok = VirtioIommuReqAttach::decode(&att.encode()) == Ok(att)
            && VirtioIommuReqDetach::decode(&det.encode()) == Ok(det)
            && VirtioIommuReqMap::decode(&mp.encode()) == Ok(mp)
            && VirtioIommuReqUnmap::decode(&ump.encode()) == Ok(ump);
        let gt = fmt_iommu_group_type();
        m1 && m2 && t1 && u1 && t2 && d_ok && w_ok && !gt.is_empty()
    };
    if iommu_ok { pass += 1; } else { fail += 1; }

    // 5. NVMEM live + bitfield cell + sysfs handlers + firmware loader
    let nv_fw_ok = {
        let cell_ok = read_nvmem_cell("mac_id").is_ok();
        let w_ok = write_nvmem(64, &[0xaa, 0xbb, 0xcc]).is_ok();
        let r_ok = match read_nvmem(64, 3) {
            Ok(v) => v.len() == 3 && v[0] == 0xaa && v[1] == 0xbb && v[2] == 0xcc,
            Err(_) => false,
        };
        let sys_ok = vops::str_eq(nvmem_sysfs_type().as_str(), "EEPROM\n")
            && nvmem_sysfs_write(68, &[0x42]) == Ok(1)
            && nvmem_sysfs_read().len() == 256;
        let mut cell_dev = match NvmemDeviceCore::new(16, false) {
            Ok(d) => d,
            Err(_) => NvmemDeviceCore { data: Vec::new(), size: 0, read_only: false },
        };
        let c = NvmemCell { offset: 0, bit_offset: 3, nbits: 12 };
        let cw = c.write_cell(&mut cell_dev, 0x5a5).is_ok()
            && c.read_cell(&cell_dev) == Ok(0x5a5)
            && c.byte_span() == 2
            && nvmem_cell_mask(12) == 0xfff;
        let fw1 = request_firmware("avos/test.fw").is_ok();
        let fw2 = request_firmware("../bad.fw") == Err(EINVAL);
        let fw3 = request_firmware("missing_fw.bin") == Err(ENOENT);
        let old_p = get_fw_path();
        let fp_ok = set_fw_path("/lib/custom_fw").is_ok()
            && vops::str_eq(get_fw_path().as_str(), "/lib/custom_fw")
            && set_fw_path(old_p.as_str()).is_ok();
        cell_ok && w_ok && r_ok && sys_ok && cw && fw1 && fw2 && fw3 && fp_ok
    };
    if nv_fw_ok { pass += 1; } else { fail += 1; }

    (pass, fail)
}

} // verus!
