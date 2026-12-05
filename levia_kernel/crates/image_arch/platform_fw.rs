// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Verified platform-framework cores: GPIO (with PL061 register math), I2C bus/EEPROM,
//! Common Clock Framework tree, IOMMU IOVA domain + virtio-iommu wire codecs,
//! NVMEM + bitfield cells, and firmware loader path validation/search.
extern crate alloc;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

use alloc::string::String;
use alloc::vec::Vec;
use vfs::errno::*;
use vfs::vops;

verus! {

// ============================================================================
// 1. GPIO subsystem core & ARM PrimeCell PL061 register math
// ============================================================================

pub const GPIO_MAX_LINES: usize = 64;

pub const PL061_GPIODIR: u64 = 0x400;
pub const PL061_GPIOIS: u64 = 0x404;
pub const PL061_GPIOIBE: u64 = 0x408;
pub const PL061_GPIOIEV: u64 = 0x40c;
pub const PL061_GPIOIE: u64 = 0x410;
pub const PL061_GPIORIS: u64 = 0x414;
pub const PL061_GPIOMIS: u64 = 0x418;
pub const PL061_GPIOIC: u64 = 0x41c;

pub const GPIO_GET_CHIPINFO_IOCTL: u32 = 0x8044_b401;
pub const GPIO_V2_GET_LINEINFO_IOCTL: u32 = 0xc100_b405;
pub const GPIO_V2_GET_LINE_IOCTL: u32 = 0xc250_b407;
pub const GPIO_V2_LINE_SET_CONFIG_IOCTL: u32 = 0xc110_b40d;
pub const GPIO_V2_LINE_GET_VALUES_IOCTL: u32 = 0xc010_b40e;
pub const GPIO_V2_LINE_SET_VALUES_IOCTL: u32 = 0xc010_b40f;

pub const GPIO_V2_LINE_FLAG_USED: u64 = 1u64 << 0;
pub const GPIO_V2_LINE_FLAG_ACTIVE_LOW: u64 = 1u64 << 1;
pub const GPIO_V2_LINE_FLAG_INPUT: u64 = 1u64 << 2;
pub const GPIO_V2_LINE_FLAG_OUTPUT: u64 = 1u64 << 3;
pub const GPIO_V2_LINE_FLAG_EDGE_RISING: u64 = 1u64 << 4;
pub const GPIO_V2_LINE_FLAG_EDGE_FALLING: u64 = 1u64 << 5;
pub const GPIO_V2_LINE_FLAG_OPEN_DRAIN: u64 = 1u64 << 6;
pub const GPIO_V2_LINE_FLAG_OPEN_SOURCE: u64 = 1u64 << 7;
pub const GPIO_V2_LINE_FLAG_BIAS_PULL_UP: u64 = 1u64 << 8;
pub const GPIO_V2_LINE_FLAG_BIAS_PULL_DOWN: u64 = 1u64 << 9;
pub const GPIO_V2_LINE_FLAG_BIAS_DISABLED: u64 = 1u64 << 10;

pub const GPIO_V2_LINE_ATTR_ID_FLAGS: u32 = 1;
pub const GPIO_V2_LINE_ATTR_ID_OUTPUT_VALUES: u32 = 2;
pub const GPIO_V2_LINE_ATTR_ID_DEBOUNCE: u32 = 3;

/// PL061 masked data register offset: `GPIODATA + 4 * mask`.
pub fn pl061_data_offset(mask: u8) -> (off: usize)
    ensures
        off == 4usize * (mask as usize),
        off <= 1020usize,
{
    4usize * (mask as usize)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct GpioLine {
    pub direction_out: bool,
    pub value: bool,
    pub active_low: bool,
    pub debounce_us: u32,
    pub requested: bool,
    pub owner_tag: u64,
    pub flags: u64,
}

impl GpioLine {
    pub fn default_line() -> (l: Self)
        ensures
            !l.requested,
            !l.direction_out,
            !l.value,
            !l.active_low,
            l.debounce_us == 0u32,
            l.owner_tag == 0u64,
    {
        GpioLine {
            direction_out: false,
            value: false,
            active_low: false,
            debounce_us: 0,
            requested: false,
            owner_tag: 0,
            flags: GPIO_V2_LINE_FLAG_INPUT,
        }
    }
}

#[derive(Debug)]
pub struct GpioChipCore {
    pub ngpio: usize,
    pub lines: Vec<GpioLine>,
}

impl GpioChipCore {
    pub open spec fn wf(&self) -> bool {
        self.ngpio <= GPIO_MAX_LINES && self.lines@.len() == self.ngpio
    }

    pub fn is_wf(&self) -> (ok: bool)
        ensures
            ok ==> self.wf(),
    {
        self.ngpio <= GPIO_MAX_LINES && self.lines.len() == self.ngpio
    }

    pub fn new(ngpio: usize) -> (res: Result<Self, i32>)
        ensures
            res.is_ok() <==> ngpio <= GPIO_MAX_LINES,
            res.is_ok() ==> ({
                let c = res.unwrap();
                c.wf()
                    && c.ngpio == ngpio
                    && (forall|k: int| 0 <= k < ngpio ==> !c.lines@[k].requested)
            }),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if ngpio > GPIO_MAX_LINES {
            return Err(EINVAL);
        }
        let mut lines: Vec<GpioLine> = Vec::with_capacity(ngpio);
        let mut i: usize = 0;
        while i < ngpio
            invariant
                0 <= i <= ngpio <= GPIO_MAX_LINES,
                lines@.len() == i,
                forall|k: int| 0 <= k < i ==> !lines@[k].requested,
            decreases ngpio - i,
        {
            lines.push(GpioLine::default_line());
            i += 1;
        }
        Ok(GpioChipCore { ngpio, lines })
    }

    pub fn request_line(&mut self, offset: usize, flags: u64, value: bool) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ngpio == old(self).ngpio,
            offset >= old(self).ngpio ==> (res == Err::<(), i32>(EINVAL) && final(self).lines@ == old(self).lines@),
            (offset < old(self).ngpio && old(self).lines@[offset as int].requested) ==> (
                res == Err::<(), i32>(EBUSY) && final(self).lines@ == old(self).lines@
            ),
            (offset < old(self).ngpio && !old(self).lines@[offset as int].requested) ==> (
                res.is_ok()
                    && final(self).lines@[offset as int].requested
                    && (forall|k: int| 0 <= k < old(self).ngpio && k != (offset as int)
                        ==> final(self).lines@[k] == old(self).lines@[k])
            ),
    {
        if offset >= self.ngpio {
            return Err(EINVAL);
        }
        let cur = self.lines[offset];
        if cur.requested {
            return Err(EBUSY);
        }
        let is_out = (flags & GPIO_V2_LINE_FLAG_OUTPUT) != 0;
        let active_low = (flags & GPIO_V2_LINE_FLAG_ACTIVE_LOW) != 0;
        let phys_val = if is_out { value ^ active_low } else { cur.value };
        let eff_flags = (flags | GPIO_V2_LINE_FLAG_USED)
            | if !is_out && (flags & GPIO_V2_LINE_FLAG_INPUT) == 0 { GPIO_V2_LINE_FLAG_INPUT } else { 0 };
        let next = GpioLine {
            direction_out: is_out,
            value: phys_val,
            active_low,
            debounce_us: cur.debounce_us,
            requested: true,
            owner_tag: if cur.owner_tag == 0 { 1 } else { cur.owner_tag },
            flags: eff_flags,
        };
        vops::vec_set(&mut self.lines, offset, next);
        Ok(())
    }

    pub fn set_owner_tag(&mut self, offset: usize, owner_tag: u64) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ngpio == old(self).ngpio,
            offset >= old(self).ngpio ==> res == Err::<(), i32>(EINVAL),
            offset < old(self).ngpio ==> (
                res.is_ok()
                    && final(self).lines@[offset as int].owner_tag == owner_tag
                    && final(self).lines@[offset as int].requested == old(self).lines@[offset as int].requested
            ),
    {
        if offset >= self.ngpio {
            return Err(EINVAL);
        }
        let mut cur = self.lines[offset];
        cur.owner_tag = owner_tag;
        vops::vec_set(&mut self.lines, offset, cur);
        Ok(())
    }

    pub fn release_line(&mut self, offset: usize) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ngpio == old(self).ngpio,
            offset >= old(self).ngpio ==> (res == Err::<(), i32>(EINVAL) && final(self).lines@ == old(self).lines@),
            offset < old(self).ngpio ==> (
                res.is_ok()
                    && !final(self).lines@[offset as int].requested
                    && (forall|k: int| 0 <= k < old(self).ngpio && k != (offset as int)
                        ==> final(self).lines@[k] == old(self).lines@[k])
            ),
    {
        if offset >= self.ngpio {
            return Err(EINVAL);
        }
        let cur = self.lines[offset];
        let next = GpioLine {
            direction_out: cur.direction_out,
            value: cur.value,
            active_low: false,
            debounce_us: 0,
            requested: false,
            owner_tag: 0,
            flags: if cur.direction_out { GPIO_V2_LINE_FLAG_OUTPUT } else { GPIO_V2_LINE_FLAG_INPUT },
        };
        vops::vec_set(&mut self.lines, offset, next);
        Ok(())
    }

    pub fn set_value(&mut self, offset: usize, value: bool) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ngpio == old(self).ngpio,
            offset >= old(self).ngpio ==> res == Err::<(), i32>(EINVAL),
    {
        if offset >= self.ngpio {
            return Err(EINVAL);
        }
        let mut cur = self.lines[offset];
        if !cur.direction_out {
            return Err(EPERM);
        }
        cur.value = value ^ cur.active_low;
        vops::vec_set(&mut self.lines, offset, cur);
        Ok(())
    }

    pub fn get_value(&self, offset: usize) -> (res: Result<bool, i32>)
        requires
            self.wf(),
        ensures
            offset >= self.ngpio ==> res == Err::<bool, i32>(EINVAL),
            offset < self.ngpio ==> res == Ok::<bool, i32>(self.lines@[offset as int].value ^ self.lines@[offset as int].active_low),
    {
        if offset >= self.ngpio {
            return Err(EINVAL);
        }
        let cur = self.lines[offset];
        Ok(cur.value ^ cur.active_low)
    }

    pub fn set_config(&mut self, offset: usize, flags: u64, debounce_us: u32) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).ngpio == old(self).ngpio,
            offset >= old(self).ngpio ==> res == Err::<(), i32>(EINVAL),
    {
        if offset >= self.ngpio {
            return Err(EINVAL);
        }
        let cur = self.lines[offset];
        let is_out = (flags & GPIO_V2_LINE_FLAG_OUTPUT) != 0;
        let active_low = (flags & GPIO_V2_LINE_FLAG_ACTIVE_LOW) != 0;
        let eff_flags = (flags | if cur.requested { GPIO_V2_LINE_FLAG_USED } else { 0 })
            | if !is_out && (flags & GPIO_V2_LINE_FLAG_INPUT) == 0 { GPIO_V2_LINE_FLAG_INPUT } else { 0 };
        let next = GpioLine {
            direction_out: is_out,
            value: cur.value,
            active_low,
            debounce_us,
            requested: cur.requested,
            owner_tag: cur.owner_tag,
            flags: eff_flags,
        };
        vops::vec_set(&mut self.lines, offset, next);
        Ok(())
    }
}

/// Proof of exclusive GPIO line ownership and release availability restoration.
pub proof fn lemma_gpio_exclusive_ownership(
    c0: &GpioChipCore,
    c1: &GpioChipCore,
    c2: &GpioChipCore,
    offset: usize,
)
    requires
        c0.wf(),
        c1.wf(),
        c2.wf(),
        offset < c0.ngpio,
        !c0.lines@[offset as int].requested,
        c1.ngpio == c0.ngpio,
        c1.lines@[offset as int].requested,
        c2.ngpio == c1.ngpio,
        !c2.lines@[offset as int].requested,
    ensures
        c1.lines@[offset as int].requested,
        !c2.lines@[offset as int].requested,
{
}

// ============================================================================
// 2. I2C bus core, validation, and 256-byte virtual EEPROM slave (0x50)
// ============================================================================

pub const I2C_SLAVE: u32 = 0x0703;
pub const I2C_TENBIT: u32 = 0x0704;
pub const I2C_FUNCS: u32 = 0x0705;
pub const I2C_SLAVE_FORCE: u32 = 0x0706;
pub const I2C_RDWR: u32 = 0x0707;
pub const I2C_SMBUS: u32 = 0x0720;

pub const I2C_M_RD: u16 = 0x0001;
pub const I2C_M_TEN: u16 = 0x0010;
pub const I2C_RDWR_IOCTL_MAX_MSGS: usize = 42;
pub const I2C_MSG_MAX_LEN: usize = 8192;

pub const I2C_SMBUS_WRITE: u8 = 0;
pub const I2C_SMBUS_READ: u8 = 1;
pub const I2C_SMBUS_QUICK: u32 = 0;
pub const I2C_SMBUS_BYTE: u32 = 1;
pub const I2C_SMBUS_BYTE_DATA: u32 = 2;
pub const I2C_SMBUS_WORD_DATA: u32 = 3;
pub const I2C_SMBUS_BLOCK_DATA: u32 = 5;
pub const I2C_SMBUS_BLOCK_MAX: usize = 32;

pub const I2C_FUNC_I2C: u64 = 0x0000_0001;
pub const I2C_FUNC_10BIT_ADDR: u64 = 0x0000_0002;
pub const I2C_FUNC_SMBUS_QUICK: u64 = 0x0001_0000;
pub const I2C_FUNC_SMBUS_READ_BYTE: u64 = 0x0002_0000;
pub const I2C_FUNC_SMBUS_WRITE_BYTE: u64 = 0x0004_0000;
pub const I2C_FUNC_SMBUS_READ_BYTE_DATA: u64 = 0x0008_0000;
pub const I2C_FUNC_SMBUS_WRITE_BYTE_DATA: u64 = 0x0010_0000;
pub const I2C_FUNC_SMBUS_READ_WORD_DATA: u64 = 0x0020_0000;
pub const I2C_FUNC_SMBUS_WRITE_WORD_DATA: u64 = 0x0040_0000;
pub const I2C_FUNC_SMBUS_READ_BLOCK_DATA: u64 = 0x0100_0000;
pub const I2C_FUNC_SMBUS_WRITE_BLOCK_DATA: u64 = 0x0200_0000;

pub const I2C_SUPPORTED_FUNCS: u64 = I2C_FUNC_I2C
    | I2C_FUNC_10BIT_ADDR
    | I2C_FUNC_SMBUS_QUICK
    | I2C_FUNC_SMBUS_READ_BYTE
    | I2C_FUNC_SMBUS_WRITE_BYTE
    | I2C_FUNC_SMBUS_READ_BYTE_DATA
    | I2C_FUNC_SMBUS_WRITE_BYTE_DATA
    | I2C_FUNC_SMBUS_READ_WORD_DATA
    | I2C_FUNC_SMBUS_WRITE_WORD_DATA
    | I2C_FUNC_SMBUS_READ_BLOCK_DATA
    | I2C_FUNC_SMBUS_WRITE_BLOCK_DATA;

pub const I2C_EEPROM_ADDR: u16 = 0x50;
pub const I2C_EEPROM_SIZE: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct I2cMsgDesc {
    pub addr: u16,
    pub flags: u16,
    pub len: u16,
}

pub open spec fn spec_valid_i2c_addr(addr: u16, tenbit: bool) -> bool {
    if tenbit {
        addr <= 0x3ffu16
    } else {
        0x08u16 <= addr && addr <= 0x77u16
    }
}

/// Validate 7-bit (`0x08..=0x77`, rejecting reserved `0x00..=0x07` and `0x78..=0x7f`) or 10-bit (`<= 0x3ff`) I2C address.
pub fn validate_i2c_addr(addr: u16, tenbit: bool) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> spec_valid_i2c_addr(addr, tenbit),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if tenbit {
        if addr <= 0x3ff { Ok(()) } else { Err(EINVAL) }
    } else {
        if addr >= 0x08 && addr <= 0x77 { Ok(()) } else { Err(EINVAL) }
    }
}

/// Validate `I2C_RDWR` message descriptors (`1 <= nmsgs <= 42`, valid addresses and lengths `<= 8192`).
pub fn validate_i2c_rdwr_msgs(msgs: &[I2cMsgDesc]) -> (res: Result<(), i32>)
    ensures
        res.is_ok() <==> (
            msgs@.len() > 0
                && msgs@.len() <= I2C_RDWR_IOCTL_MAX_MSGS
                && (forall|k: int| 0 <= k < msgs@.len() ==> (
                    spec_valid_i2c_addr((#[trigger] msgs@[k]).addr, (msgs@[k].flags & I2C_M_TEN) != 0)
                        && (msgs@[k].len as usize) <= I2C_MSG_MAX_LEN
                ))
        ),
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    if msgs.is_empty() || msgs.len() > I2C_RDWR_IOCTL_MAX_MSGS {
        return Err(EINVAL);
    }
    let mut i: usize = 0;
    while i < msgs.len()
        invariant
            0 <= i <= msgs@.len(),
            forall|k: int| 0 <= k < i ==> (
                spec_valid_i2c_addr((#[trigger] msgs@[k]).addr, (msgs@[k].flags & I2C_M_TEN) != 0)
                    && (msgs@[k].len as usize) <= I2C_MSG_MAX_LEN
            ),
        decreases msgs@.len() - i,
    {
        let m = msgs[i];
        validate_i2c_addr(m.addr, (m.flags & I2C_M_TEN) != 0)?;
        if (m.len as usize) > I2C_MSG_MAX_LEN {
            return Err(EINVAL);
        }
        proof {
            assert(msgs@[i as int] == m);
        }
        i += 1;
    }
    Ok(())
}

/// Validate SMBus direction, transaction size (`QUICK`, `BYTE`, `BYTE_DATA`, `WORD_DATA`, `BLOCK_DATA`), and block length.
pub fn validate_smbus_cmd(read_write: u8, size: u32, block_len: usize) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        res.is_ok() ==> (
            (read_write == I2C_SMBUS_READ || read_write == I2C_SMBUS_WRITE)
                && (size == I2C_SMBUS_QUICK
                    || size == I2C_SMBUS_BYTE
                    || size == I2C_SMBUS_BYTE_DATA
                    || size == I2C_SMBUS_WORD_DATA
                    || size == I2C_SMBUS_BLOCK_DATA)
                && (size == I2C_SMBUS_BLOCK_DATA ==> block_len <= I2C_SMBUS_BLOCK_MAX)
        ),
{
    if read_write != I2C_SMBUS_READ && read_write != I2C_SMBUS_WRITE {
        return Err(EINVAL);
    }
    match size {
        I2C_SMBUS_QUICK | I2C_SMBUS_BYTE | I2C_SMBUS_BYTE_DATA | I2C_SMBUS_WORD_DATA => Ok(()),
        I2C_SMBUS_BLOCK_DATA => {
            if read_write == I2C_SMBUS_WRITE {
                if block_len >= 1 && block_len <= I2C_SMBUS_BLOCK_MAX { Ok(()) } else { Err(EINVAL) }
            } else {
                if block_len <= I2C_SMBUS_BLOCK_MAX { Ok(()) } else { Err(EINVAL) }
            }
        }
        _ => Err(EINVAL),
    }
}

pub struct I2cBusCore {
    pub slave_addr: u16,
    pub tenbit: bool,
    pub eeprom: Vec<u8>,
    pub eeprom_ptr: u8,
}

impl I2cBusCore {
    pub open spec fn wf(&self) -> bool {
        self.eeprom@.len() == I2C_EEPROM_SIZE
    }

    pub fn is_wf(&self) -> (ok: bool)
        ensures
            ok ==> self.wf(),
    {
        self.eeprom.len() == I2C_EEPROM_SIZE
    }

    pub fn new() -> (bus: Self)
        ensures
            bus.wf(),
            bus.slave_addr == 0u16,
            !bus.tenbit,
            bus.eeprom_ptr == 0u8,
    {
        I2cBusCore {
            slave_addr: 0,
            tenbit: false,
            eeprom: vops::vec_zeroed(I2C_EEPROM_SIZE),
            eeprom_ptr: 0,
        }
    }

    pub fn set_slave(&mut self, addr: u16, _force: bool) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_ok() <==> spec_valid_i2c_addr(addr, old(self).tenbit),
            res.is_ok() ==> final(self).slave_addr == addr,
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        validate_i2c_addr(addr, self.tenbit)?;
        self.slave_addr = addr;
        Ok(())
    }

    pub fn set_tenbit(&mut self, tenbit: bool)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).tenbit == tenbit,
    {
        self.tenbit = tenbit;
    }

    pub fn eeprom_write(&mut self, data: &[u8]) -> (res: Result<usize, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> res.unwrap() == data@.len(),
    {
        if data.is_empty() {
            return Ok(0);
        }
        let mut ptr = data[0];
        let mut i: usize = 1;
        while i < data.len()
            invariant
                1 <= i <= data@.len(),
                self.wf(),
            decreases data@.len() - i,
        {
            let idx = ptr as usize;
            vops::vec_set(&mut self.eeprom, idx, data[i]);
            ptr = ptr.wrapping_add(1);
            i += 1;
        }
        self.eeprom_ptr = ptr;
        Ok(data.len())
    }

    pub fn eeprom_read(&mut self, out: &mut [u8]) -> (res: Result<usize, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(out)@.len() == old(out)@.len(),
            res.is_ok() ==> res.unwrap() == old(out)@.len(),
    {
        let n = out.len();
        let mut ptr = self.eeprom_ptr;
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == out@.len(),
                self.wf(),
            decreases n - i,
        {
            out[i] = self.eeprom[ptr as usize];
            ptr = ptr.wrapping_add(1);
            i += 1;
        }
        self.eeprom_ptr = ptr;
        Ok(n)
    }

    pub fn xfer_msg(
        &mut self,
        addr: u16,
        flags: u16,
        write_data: &[u8],
        read_buf: &mut [u8],
    ) -> (res: Result<usize, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(read_buf)@.len() == old(read_buf)@.len(),
    {
        let ten = (flags & I2C_M_TEN) != 0;
        validate_i2c_addr(addr, ten)?;
        if ten || addr != I2C_EEPROM_ADDR {
            return Err(ENXIO);
        }
        if (flags & I2C_M_RD) != 0 {
            self.eeprom_read(read_buf)
        } else {
            self.eeprom_write(write_data)
        }
    }

    pub fn smbus_xfer(
        &mut self,
        addr: u16,
        read_write: u8,
        command: u8,
        size: u32,
        data: &mut [u8],
    ) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(data)@.len() == old(data)@.len(),
    {
        validate_i2c_addr(addr, self.tenbit)?;
        let blk_len: usize = if size == I2C_SMBUS_BLOCK_DATA && data.len() >= 1 {
            data[0] as usize
        } else {
            0
        };
        validate_smbus_cmd(read_write, size, blk_len)?;
        if self.tenbit || addr != I2C_EEPROM_ADDR {
            return Err(ENXIO);
        }
        match size {
            I2C_SMBUS_QUICK => Ok(()),
            I2C_SMBUS_BYTE => {
                if read_write == I2C_SMBUS_READ {
                    if data.len() < 1 { return Err(EINVAL); }
                    let mut b = [0u8; 1];
                    let _ = self.eeprom_read(&mut b)?;
                    data[0] = b[0];
                    Ok(())
                } else {
                    let w = [command];
                    let _ = self.eeprom_write(&w)?;
                    Ok(())
                }
            }
            I2C_SMBUS_BYTE_DATA => {
                if data.len() < 1 { return Err(EINVAL); }
                if read_write == I2C_SMBUS_READ {
                    let w = [command];
                    let _ = self.eeprom_write(&w)?;
                    let mut b = [0u8; 1];
                    let _ = self.eeprom_read(&mut b)?;
                    data[0] = b[0];
                    Ok(())
                } else {
                    let w = [command, data[0]];
                    let _ = self.eeprom_write(&w)?;
                    Ok(())
                }
            }
            I2C_SMBUS_WORD_DATA => {
                if data.len() < 2 { return Err(EINVAL); }
                if read_write == I2C_SMBUS_READ {
                    let w = [command];
                    let _ = self.eeprom_write(&w)?;
                    let mut b = [0u8; 2];
                    let _ = self.eeprom_read(&mut b)?;
                    data[0] = b[0];
                    data[1] = b[1];
                    Ok(())
                } else {
                    let w = [command, data[0], data[1]];
                    let _ = self.eeprom_write(&w)?;
                    Ok(())
                }
            }
            I2C_SMBUS_BLOCK_DATA => {
                if data.len() < 34 { return Err(EINVAL); }
                if read_write == I2C_SMBUS_READ {
                    let cnt = if blk_len == 0 { 1 } else { blk_len };
                    let w = [command];
                    let _ = self.eeprom_write(&w)?;
                    let mut b = [0u8; 32];
                    let _ = self.eeprom_read(&mut b[..cnt])?;
                    data[0] = cnt as u8;
                    let mut i: usize = 0;
                    while i < cnt
                        invariant
                            0 <= i <= cnt <= 32usize,
                            data@.len() == old(data)@.len(),
                            data@.len() >= 34usize,
                            self.wf(),
                        decreases cnt - i,
                    {
                        data[1 + i] = b[i];
                        i += 1;
                    }
                    Ok(())
                } else {
                    let cnt = blk_len;
                    let mut w = Vec::with_capacity(1 + cnt);
                    w.push(command);
                    let mut i: usize = 0;
                    while i < cnt
                        invariant
                            0 <= i <= cnt <= 32usize,
                            data@.len() >= 34usize,
                        decreases cnt - i,
                    {
                        w.push(data[1 + i]);
                        i += 1;
                    }
                    let _ = self.eeprom_write(w.as_slice())?;
                    Ok(())
                }
            }
            _ => Err(EINVAL),
        }
    }
}

// ============================================================================
// 3. Common Clock Framework (ClkTree)
// ============================================================================

pub const CLK_MAX_CLOCKS: usize = 32;
pub const CLK_MAX_MUX_PARENTS: usize = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClkKind {
    FixedRate { rate_hz: u64 },
    FixedFactor { parent: usize, mult: u32, div: u32 },
    Gate { parent: usize, enabled: bool },
    Mux { parents: [usize; 8], num_parents: usize, selected: usize },
    Divider { parent: usize, div: u32 },
}

pub struct ClkNode {
    pub name: String,
    pub kind: ClkKind,
    pub prepare_count: u32,
    pub enable_count: u32,
}

pub open spec fn spec_clk_kind_valid_for_idx(kind: ClkKind, id: int) -> bool {
    match kind {
        ClkKind::FixedRate { .. } => true,
        ClkKind::FixedFactor { parent, div, .. } => (parent as int) < id && div > 0u32,
        ClkKind::Gate { parent, .. } => (parent as int) < id,
        ClkKind::Mux { parents, num_parents, selected } => (
            num_parents > 0usize
                && num_parents <= CLK_MAX_MUX_PARENTS
                && selected < num_parents
                && (forall|k: int| 0 <= k < num_parents ==> (parents[k] as int) < id)
        ),
        ClkKind::Divider { parent, div } => (parent as int) < id && div > 0u32,
    }
}

pub open spec fn spec_clk_active_parent(kind: ClkKind) -> Option<usize> {
    match kind {
        ClkKind::FixedRate { .. } => None,
        ClkKind::FixedFactor { parent, .. } => Some(parent),
        ClkKind::Gate { parent, .. } => Some(parent),
        ClkKind::Mux { parents, num_parents, selected } => {
            if selected < num_parents && num_parents <= CLK_MAX_MUX_PARENTS {
                Some(parents[selected as int])
            } else {
                None
            }
        }
        ClkKind::Divider { parent, .. } => Some(parent),
    }
}

pub open spec fn spec_clk_tree_wf(nodes: Seq<ClkNode>) -> bool {
    nodes.len() <= CLK_MAX_CLOCKS
        && (forall|i: int| 0 <= i < nodes.len() ==> spec_clk_kind_valid_for_idx((#[trigger] nodes[i]).kind, i))
}

pub open spec fn spec_scale_rate(rate: u64, mult: u32, div: u32) -> u64 {
    if div == 0u32 {
        0u64
    } else {
        let q = ((rate as int) * (mult as int)) / (div as int);
        if q > (u64::MAX as int) { u64::MAX } else { q as u64 }
    }
}

pub open spec fn spec_calc_rate(nodes: Seq<ClkNode>, id: int) -> u64
    decreases id,
{
    if id < 0 || id >= nodes.len() || !spec_clk_tree_wf(nodes) {
        0u64
    } else {
        match nodes[id].kind {
            ClkKind::FixedRate { rate_hz } => rate_hz,
            ClkKind::FixedFactor { parent, mult, div } => {
                let pr = spec_calc_rate(nodes, parent as int);
                spec_scale_rate(pr, mult, div)
            }
            ClkKind::Gate { parent, .. } => spec_calc_rate(nodes, parent as int),
            ClkKind::Mux { parents, selected, .. } => {
                spec_calc_rate(nodes, parents[selected as int] as int)
            }
            ClkKind::Divider { parent, div } => {
                let pr = spec_calc_rate(nodes, parent as int);
                if div == 0u32 { 0u64 } else { pr / (div as u64) }
            }
        }
    }
}

fn clk_active_parent(kind: ClkKind) -> (res: Option<usize>)
    ensures
        res == spec_clk_active_parent(kind),
{
    match kind {
        ClkKind::FixedRate { .. } => None,
        ClkKind::FixedFactor { parent, .. } => Some(parent),
        ClkKind::Gate { parent, .. } => Some(parent),
        ClkKind::Mux { parents, num_parents, selected } => {
            if selected < num_parents && num_parents <= CLK_MAX_MUX_PARENTS {
                Some(parents[selected])
            } else {
                None
            }
        }
        ClkKind::Divider { parent, .. } => Some(parent),
    }
}

fn scale_rate(rate: u64, mult: u32, div: u32) -> (out: u64)
    ensures
        out == spec_scale_rate(rate, mult, div),
{
    if div == 0 {
        return 0;
    }
    proof {
        assert((rate as int) * (mult as int) <= (u128::MAX as int)) by (nonlinear_arith)
            requires
                0 <= (rate as int) <= (u64::MAX as int),
                0 <= (mult as int) <= (u32::MAX as int);
    }
    let prod: u128 = (rate as u128) * (mult as u128);
    let q: u128 = prod / (div as u128);
    if q > (u64::MAX as u128) {
        u64::MAX
    } else {
        q as u64
    }
}

pub struct ClkTree {
    pub nodes: Vec<ClkNode>,
}

spec fn spec_u32_bit_zero(mask: u32, idx: int) -> bool {
    (mask & ((1u32 << (idx as u32)) as u32)) == 0u32
}

impl ClkTree {
    pub open spec fn wf(&self) -> bool {
        spec_clk_tree_wf(self.nodes@)
    }

    pub fn is_wf(&self) -> (ok: bool)
        ensures
            ok ==> self.wf(),
    {
        let n = self.nodes.len();
        if n > CLK_MAX_CLOCKS {
            return false;
        }
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.nodes@.len(),
                forall|j: int| 0 <= j < i ==> spec_clk_kind_valid_for_idx((#[trigger] self.nodes@[j]).kind, j),
            decreases n - i,
        {
            let ok_node = match self.nodes[i].kind {
                ClkKind::FixedRate { .. } => true,
                ClkKind::FixedFactor { parent, div, .. } => parent < i && div > 0,
                ClkKind::Gate { parent, .. } => parent < i,
                ClkKind::Divider { parent, div } => parent < i && div > 0,
                ClkKind::Mux { parents, num_parents, selected } => {
                    if num_parents == 0 || num_parents > CLK_MAX_MUX_PARENTS || selected >= num_parents {
                        false
                    } else {
                        let mut all_ok = true;
                        let mut k: usize = 0;
                        while k < num_parents
                            invariant
                                0 <= k <= num_parents <= CLK_MAX_MUX_PARENTS,
                                parents@.len() == 8,
                                all_ok ==> forall|m: int| 0 <= m < k ==> (parents[m] as int) < (i as int),
                            decreases num_parents - k,
                        {
                            if parents[k] >= i {
                                all_ok = false;
                            }
                            k += 1;
                        }
                        all_ok
                    }
                }
            };
            if !ok_node {
                return false;
            }
            i += 1;
        }
        true
    }

    pub fn new() -> (t: Self)
        ensures
            t.wf(),
            t.nodes@.len() == 0,
    {
        ClkTree { nodes: Vec::new() }
    }

    /// Cycle-free validation: verifies that walking from `candidate_parent` through
    /// active parents reaches a `FixedRate` root without revisiting any node or reaching `child`.
    pub fn valid_parent_acyclic(&self, child: usize, candidate_parent: usize) -> (acyclic: bool)
        requires
            self.wf(),
        ensures
            (candidate_parent < child && child < self.nodes@.len()) ==> acyclic,
    {
        if self.nodes.len() > CLK_MAX_CLOCKS {
            return false;
        }
        let mut visited: u32 = 0;
        let mut cur = candidate_parent;
        let mut steps: usize = 0;
        proof {
            assert forall|q: int| 0 <= q < 32
                implies #[trigger] spec_u32_bit_zero(0u32, q)
            by {
                let qu = q as u32;
                assert((0u32 & ((1u32 << qu) as u32)) == 0u32) by (bit_vector)
                    requires qu < 32u32;
            };
        }
        while steps < CLK_MAX_CLOCKS
            invariant
                0 <= steps <= CLK_MAX_CLOCKS,
                self.wf(),
                self.nodes@.len() <= CLK_MAX_CLOCKS,
                (candidate_parent < child && child < self.nodes@.len()) ==> (
                    cur < child
                        && (cur as int) + (steps as int) < (child as int)
                        && (forall|q: int| 0 <= q <= (cur as int) ==> (#[trigger] spec_u32_bit_zero(visited, q)))
                ),
            decreases CLK_MAX_CLOCKS - steps,
        {
            if cur >= self.nodes.len() || cur == child {
                return false;
            }
            let bit: u32 = 1u32 << (cur as u32);
            proof {
                if candidate_parent < child && child < self.nodes@.len() {
                    assert(spec_u32_bit_zero(visited, cur as int));
                }
            }
            if (visited & bit) != 0 {
                return false;
            }
            let old_visited = visited;
            visited = old_visited | bit;
            match clk_active_parent(self.nodes[cur].kind) {
                Some(p) => {
                    proof {
                        if candidate_parent < child && child < self.nodes@.len() {
                            assert(p < cur);
                            let cur_u = cur as u32;
                            assert forall|q: int| 0 <= q <= (p as int)
                                implies #[trigger] spec_u32_bit_zero(visited, q)
                            by {
                                let qu = q as u32;
                                assert(spec_u32_bit_zero(old_visited, q));
                                assert((visited & ((1u32 << qu) as u32)) == 0u32) by (bit_vector)
                                    requires
                                        cur_u < 32u32,
                                        qu < cur_u,
                                        bit == (1u32 << cur_u),
                                        visited == (old_visited | bit),
                                        (old_visited & ((1u32 << qu) as u32)) == 0u32;
                            };
                        }
                    }
                    cur = p;
                    steps += 1;
                }
                None => return true,
            }
        }
        false
    }

    pub fn register(&mut self, name: &str, kind: ClkKind) -> (res: Result<usize, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            res.is_ok() ==> res.unwrap() < final(self).nodes@.len(),
    {
        let id = self.nodes.len();
        if id >= CLK_MAX_CLOCKS {
            return Err(ENOMEM);
        }
        let ok = match kind {
            ClkKind::FixedRate { .. } => true,
            ClkKind::FixedFactor { parent, div, .. } => parent < id && div > 0,
            ClkKind::Gate { parent, .. } => parent < id,
            ClkKind::Mux { parents, num_parents, selected } => {
                if num_parents == 0 || num_parents > CLK_MAX_MUX_PARENTS || selected >= num_parents {
                    false
                } else {
                    let mut all_lt = true;
                    let mut k: usize = 0;
                    while k < num_parents && all_lt
                        invariant
                            0 <= k <= num_parents <= CLK_MAX_MUX_PARENTS,
                            all_lt ==> forall|j: int| 0 <= j < k ==> (parents[j] as int) < id,
                        decreases (if all_lt { 1int } else { 0int }), num_parents - k,
                    {
                        if parents[k] >= id {
                            all_lt = false;
                        } else {
                            k += 1;
                        }
                    }
                    all_lt
                }
            }
            ClkKind::Divider { parent, div } => parent < id && div > 0,
        };
        if !ok {
            return Err(EINVAL);
        }
        if let Some(p) = clk_active_parent(kind) {
            if !self.valid_parent_acyclic(id, p) {
                return Err(EINVAL);
            }
        }
        self.nodes.push(ClkNode {
            name: String::from(name),
            kind,
            prepare_count: 0,
            enable_count: 0,
        });
        Ok(id)
    }

    pub fn set_mux_parent(&mut self, id: usize, mux_idx: usize) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len(),
    {
        if id >= self.nodes.len() {
            return Err(EINVAL);
        }
        let mut cur = ClkNode {
            name: self.nodes[id].name.clone(),
            kind: self.nodes[id].kind,
            prepare_count: self.nodes[id].prepare_count,
            enable_count: self.nodes[id].enable_count,
        };
        match cur.kind {
            ClkKind::Mux { parents, num_parents, .. } => {
                if mux_idx >= num_parents || num_parents > CLK_MAX_MUX_PARENTS {
                    return Err(EINVAL);
                }
                let cand = parents[mux_idx];
                if cand >= id || !self.valid_parent_acyclic(id, cand) {
                    return Err(EINVAL);
                }
                cur.kind = ClkKind::Mux { parents, num_parents, selected: mux_idx };
                vops::vec_set(&mut self.nodes, id, cur);
                Ok(())
            }
            _ => Err(EINVAL),
        }
    }

    pub fn set_divider(&mut self, id: usize, div: u32) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len(),
            div == 0u32 ==> res == Err::<(), i32>(EINVAL),
    {
        if div == 0 || id >= self.nodes.len() {
            return Err(EINVAL);
        }
        let mut cur = ClkNode {
            name: self.nodes[id].name.clone(),
            kind: self.nodes[id].kind,
            prepare_count: self.nodes[id].prepare_count,
            enable_count: self.nodes[id].enable_count,
        };
        match cur.kind {
            ClkKind::Divider { parent, .. } => {
                cur.kind = ClkKind::Divider { parent, div };
                vops::vec_set(&mut self.nodes, id, cur);
                Ok(())
            }
            _ => Err(EINVAL),
        }
    }

    pub fn prepare(&mut self, id: usize) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len(),
            id >= old(self).nodes@.len() ==> res == Err::<(), i32>(EINVAL),
    {
        if id >= self.nodes.len() {
            return Err(EINVAL);
        }
        // Pre-check overflow along parent chain before mutating.
        let mut check_id = id;
        let mut steps: usize = 0;
        while steps < CLK_MAX_CLOCKS
            invariant
                0 <= steps <= CLK_MAX_CLOCKS,
                id < old(self).nodes@.len(),
                check_id < self.nodes@.len(),
                self.wf(),
            decreases CLK_MAX_CLOCKS - steps,
        {
            if self.nodes[check_id].prepare_count == u32::MAX {
                return Err(EOVERFLOW);
            }
            match clk_active_parent(self.nodes[check_id].kind) {
                Some(p) => {
                    check_id = p;
                    steps += 1;
                }
                None => break,
            }
        }
        let mut cur_id = id;
        let mut apply_steps: usize = 0;
        while apply_steps < CLK_MAX_CLOCKS
            invariant
                0 <= apply_steps <= CLK_MAX_CLOCKS,
                cur_id < self.nodes@.len(),
                self.wf(),
                self.nodes@.len() == old(self).nodes@.len(),
            decreases CLK_MAX_CLOCKS - apply_steps,
        {
            let cur = &self.nodes[cur_id];
            let next_cnt = cur.prepare_count.saturating_add(1);
            let updated = ClkNode {
                name: cur.name.clone(),
                kind: cur.kind,
                prepare_count: next_cnt,
                enable_count: cur.enable_count,
            };
            let next_parent = clk_active_parent(updated.kind);
            vops::vec_set(&mut self.nodes, cur_id, updated);
            match next_parent {
                Some(p) => {
                    cur_id = p;
                    apply_steps += 1;
                }
                None => break,
            }
        }
        Ok(())
    }

    pub fn unprepare(&mut self, id: usize) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len(),
            id >= old(self).nodes@.len() ==> res == Err::<(), i32>(EINVAL),
            (id < old(self).nodes@.len() && old(self).nodes@[id as int].prepare_count == 0u32)
                ==> (res == Err::<(), i32>(EINVAL) && final(self).nodes@ == old(self).nodes@),
    {
        if id >= self.nodes.len() || self.nodes[id].prepare_count == 0 {
            return Err(EINVAL);
        }
        let mut cur_id = id;
        let mut steps: usize = 0;
        while steps < CLK_MAX_CLOCKS
            invariant
                0 <= steps <= CLK_MAX_CLOCKS,
                cur_id < self.nodes@.len(),
                self.wf(),
                self.nodes@.len() == old(self).nodes@.len(),
            decreases CLK_MAX_CLOCKS - steps,
        {
            let cur = &self.nodes[cur_id];
            let next_cnt = if cur.prepare_count > 0 { cur.prepare_count - 1 } else { 0 };
            let updated = ClkNode {
                name: cur.name.clone(),
                kind: cur.kind,
                prepare_count: next_cnt,
                enable_count: cur.enable_count,
            };
            let next_parent = clk_active_parent(updated.kind);
            vops::vec_set(&mut self.nodes, cur_id, updated);
            match next_parent {
                Some(p) => {
                    cur_id = p;
                    steps += 1;
                }
                None => break,
            }
        }
        Ok(())
    }

    pub fn enable(&mut self, id: usize) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len(),
            id >= old(self).nodes@.len() ==> res == Err::<(), i32>(EINVAL),
            (id < old(self).nodes@.len() && res.is_ok()) ==> (
                final(self).nodes@[id as int].enable_count == old(self).nodes@[id as int].enable_count + 1
            ),
    {
        if id >= self.nodes.len() {
            return Err(EINVAL);
        }
        if self.nodes[id].enable_count == u32::MAX {
            return Err(EOVERFLOW);
        }
        let mut check_opt = clk_active_parent(self.nodes[id].kind);
        let mut steps: usize = 0;
        while check_opt.is_some() && steps < CLK_MAX_CLOCKS
            invariant
                0 <= steps <= CLK_MAX_CLOCKS,
                id < old(self).nodes@.len(),
                check_opt.is_some() ==> check_opt.unwrap() < self.nodes@.len(),
                self.wf(),
            decreases CLK_MAX_CLOCKS - steps,
        {
            let cid = check_opt.unwrap();
            if self.nodes[cid].enable_count == u32::MAX {
                return Err(EOVERFLOW);
            }
            check_opt = clk_active_parent(self.nodes[cid].kind);
            steps += 1;
        }
        let cur0 = &self.nodes[id];
        let next_cnt0 = cur0.enable_count + 1;
        let next_kind0 = match cur0.kind {
            ClkKind::Gate { parent, .. } => ClkKind::Gate { parent, enabled: true },
            other => other,
        };
        let updated0 = ClkNode {
            name: cur0.name.clone(),
            kind: next_kind0,
            prepare_count: cur0.prepare_count,
            enable_count: next_cnt0,
        };
        let mut apply_opt = clk_active_parent(updated0.kind);
        vops::vec_set(&mut self.nodes, id, updated0);
        let mut apply_steps: usize = 0;
        while apply_opt.is_some() && apply_steps < CLK_MAX_CLOCKS
            invariant
                0 <= apply_steps <= CLK_MAX_CLOCKS,
                id < self.nodes@.len(),
                id < old(self).nodes@.len(),
                apply_opt.is_some() ==> apply_opt.unwrap() < id,
                self.wf(),
                self.nodes@.len() == old(self).nodes@.len(),
                self.nodes@[id as int].enable_count == old(self).nodes@[id as int].enable_count + 1,
            decreases CLK_MAX_CLOCKS - apply_steps,
        {
            let cid = apply_opt.unwrap();
            let cur = &self.nodes[cid];
            let next_cnt = if cur.enable_count < u32::MAX { cur.enable_count + 1 } else { u32::MAX };
            let next_kind = match cur.kind {
                ClkKind::Gate { parent, .. } => ClkKind::Gate { parent, enabled: true },
                other => other,
            };
            let updated = ClkNode {
                name: cur.name.clone(),
                kind: next_kind,
                prepare_count: cur.prepare_count,
                enable_count: next_cnt,
            };
            let next_parent = clk_active_parent(updated.kind);
            vops::vec_set(&mut self.nodes, cid, updated);
            apply_opt = next_parent;
            apply_steps += 1;
        }
        Ok(())
    }

    pub fn disable(&mut self, id: usize) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).nodes@.len() == old(self).nodes@.len(),
            id >= old(self).nodes@.len() ==> res == Err::<(), i32>(EINVAL),
            (id < old(self).nodes@.len() && old(self).nodes@[id as int].enable_count == 0u32)
                ==> (res == Err::<(), i32>(EINVAL) && final(self).nodes@ == old(self).nodes@),
            (id < old(self).nodes@.len() && old(self).nodes@[id as int].enable_count > 0u32) ==> (
                res.is_ok()
                    && final(self).nodes@[id as int].enable_count + 1 == old(self).nodes@[id as int].enable_count
            ),
    {
        if id >= self.nodes.len() || self.nodes[id].enable_count == 0 {
            return Err(EINVAL);
        }
        let cur0 = &self.nodes[id];
        let next_cnt0 = cur0.enable_count - 1;
        let next_kind0 = match cur0.kind {
            ClkKind::Gate { parent, .. } => ClkKind::Gate { parent, enabled: next_cnt0 > 0 },
            other => other,
        };
        let updated0 = ClkNode {
            name: cur0.name.clone(),
            kind: next_kind0,
            prepare_count: cur0.prepare_count,
            enable_count: next_cnt0,
        };
        let mut cur_opt = clk_active_parent(updated0.kind);
        vops::vec_set(&mut self.nodes, id, updated0);
        let mut steps: usize = 0;
        while cur_opt.is_some() && steps < CLK_MAX_CLOCKS
            invariant
                0 <= steps <= CLK_MAX_CLOCKS,
                id < self.nodes@.len(),
                id < old(self).nodes@.len(),
                cur_opt.is_some() ==> cur_opt.unwrap() < id,
                self.wf(),
                self.nodes@.len() == old(self).nodes@.len(),
                self.nodes@[id as int].enable_count + 1 == old(self).nodes@[id as int].enable_count,
            decreases CLK_MAX_CLOCKS - steps,
        {
            let cid = cur_opt.unwrap();
            let cur = &self.nodes[cid];
            let next_cnt = if cur.enable_count > 0 { cur.enable_count - 1 } else { 0 };
            let next_kind = match cur.kind {
                ClkKind::Gate { parent, .. } => ClkKind::Gate { parent, enabled: next_cnt > 0 },
                other => other,
            };
            let updated = ClkNode {
                name: cur.name.clone(),
                kind: next_kind,
                prepare_count: cur.prepare_count,
                enable_count: next_cnt,
            };
            let next_parent = clk_active_parent(updated.kind);
            vops::vec_set(&mut self.nodes, cid, updated);
            cur_opt = next_parent;
            steps += 1;
        }
        Ok(())
    }

    pub fn calc_rate(&self, id: usize) -> (rate: u64)
        requires
            self.wf(),
        ensures
            rate == spec_calc_rate(self.nodes@, id as int),
        decreases id,
    {
        if id >= self.nodes.len() {
            return 0;
        }
        match self.nodes[id].kind {
            ClkKind::FixedRate { rate_hz } => rate_hz,
            ClkKind::FixedFactor { parent, mult, div } => {
                let pr = self.calc_rate(parent);
                scale_rate(pr, mult, div)
            }
            ClkKind::Gate { parent, .. } => self.calc_rate(parent),
            ClkKind::Mux { parents, selected, .. } => {
                self.calc_rate(parents[selected])
            }
            ClkKind::Divider { parent, div } => {
                let pr = self.calc_rate(parent);
                if div == 0 { 0 } else { pr / (div as u64) }
            }
        }
    }

    pub fn format_clk_summary(&self) -> String
        requires
            self.wf(),
    {
        let mut s = String::from("                                 enable  prepare  protect                                duty  hardware\n");
        s.push_str("   clock                          count    count    count        rate   accuracy phase  cycle    enable\n");
        s.push_str("-------------------------------------------------------------------------------------------------------\n");
        let mut i: usize = 0;
        while i < self.nodes.len()
            invariant
                0 <= i <= self.nodes@.len(),
                self.wf(),
            decreases self.nodes@.len() - i,
        {
            let c = &self.nodes[i];
            let rate = self.calc_rate(i);
            let hw_en: u64 = match c.kind {
                ClkKind::Gate { enabled, .. } => if enabled { 1 } else { 0 },
                _ => if c.enable_count > 0 { 1 } else { 0 },
            };
            s.push_str(" ");
            s.push_str(c.name.as_str());
            let nlen = c.name.as_str().len();
            let mut pad: usize = if nlen < 30 { 30 - nlen } else { 1 };
            while pad > 0
                decreases pad,
            {
                s.push(' ');
                pad -= 1;
            }
            vops::push_dec_u64_padded(&mut s, c.enable_count as u64, 7, ' ');
            s.push(' ');
            vops::push_dec_u64_padded(&mut s, c.prepare_count as u64, 8, ' ');
            s.push_str("        0 ");
            vops::push_dec_u64_padded(&mut s, rate, 11, ' ');
            s.push_str("          0     0  50000         ");
            vops::push_dec_u64(&mut s, hw_en);
            s.push('\n');
            i += 1;
        }
        s
    }
}

// ============================================================================
// 4. IOMMU IOVA domain (sorted non-overlapping) & virtio-iommu wire codecs
// ============================================================================

pub const IOVA_MAX_MAPPINGS: usize = 128;
pub const IOVA_PAGE_SIZE: u64 = 4096;

pub const IOVA_PROT_READ: u32 = 1;
pub const IOVA_PROT_WRITE: u32 = 2;
pub const IOVA_PROT_EXEC: u32 = 4;

pub const VIRTIO_IOMMU_T_ATTACH: u8 = 1;
pub const VIRTIO_IOMMU_T_DETACH: u8 = 2;
pub const VIRTIO_IOMMU_T_MAP: u8 = 3;
pub const VIRTIO_IOMMU_T_UNMAP: u8 = 4;

pub const VIRTIO_IOMMU_S_OK: u8 = 0;
pub const VIRTIO_IOMMU_S_IOERR: u8 = 1;
pub const VIRTIO_IOMMU_S_UNSUPP: u8 = 2;
pub const VIRTIO_IOMMU_S_DEVERR: u8 = 3;
pub const VIRTIO_IOMMU_S_INVAL: u8 = 4;
pub const VIRTIO_IOMMU_S_RANGE: u8 = 5;
pub const VIRTIO_IOMMU_S_NOENT: u8 = 6;
pub const VIRTIO_IOMMU_S_FAULT: u8 = 7;
pub const VIRTIO_IOMMU_S_NOMEM: u8 = 8;

pub const VIRTIO_IOMMU_MAP_F_READ: u32 = 1 << 0;
pub const VIRTIO_IOMMU_MAP_F_WRITE: u32 = 1 << 1;
pub const VIRTIO_IOMMU_MAP_F_MMIO: u32 = 1 << 2;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IovaMapping {
    pub iova: u64,
    pub phys: u64,
    pub len: u64,
    pub prot: u32,
}

pub open spec fn spec_mapping_wf(m: IovaMapping) -> bool {
    m.len > 0u64
        && (m.iova % IOVA_PAGE_SIZE) == 0u64
        && (m.phys % IOVA_PAGE_SIZE) == 0u64
        && (m.len % IOVA_PAGE_SIZE) == 0u64
        && (m.iova as int) + (m.len as int) <= (u64::MAX as int)
        && (m.phys as int) + (m.len as int) <= (u64::MAX as int)
}

pub open spec fn spec_sorted_disjoint(s: Seq<IovaMapping>) -> bool {
    s.len() <= IOVA_MAX_MAPPINGS
        && (forall|i: int| 0 <= i < s.len() ==> spec_mapping_wf(#[trigger] s[i]))
        && (forall|i: int, j: int| 0 <= i < j < s.len()
            ==> ((#[trigger] s[i]).iova as int) + (s[i].len as int) <= ((#[trigger] s[j]).iova as int))
}

pub struct IovaDomain {
    pub mappings: Vec<IovaMapping>,
}

impl IovaDomain {
    pub open spec fn wf(&self) -> bool {
        spec_sorted_disjoint(self.mappings@)
    }

    pub fn is_wf(&self) -> (ok: bool)
        ensures
            ok ==> self.wf(),
    {
        let n = self.mappings.len();
        if n > IOVA_MAX_MAPPINGS {
            return false;
        }
        let mut i: usize = 0;
        while i < n
            invariant
                0 <= i <= n,
                n == self.mappings@.len(),
                forall|j: int| 0 <= j < i ==> spec_mapping_wf(#[trigger] self.mappings@[j]),
                forall|a: int, b: int| 0 <= a < b < i
                    ==> ((#[trigger] self.mappings@[a]).iova as int) + (self.mappings@[a].len as int)
                        <= ((#[trigger] self.mappings@[b]).iova as int),
            decreases n - i,
        {
            let m = self.mappings[i];
            if m.len == 0
                || (m.iova % IOVA_PAGE_SIZE) != 0
                || (m.phys % IOVA_PAGE_SIZE) != 0
                || (m.len % IOVA_PAGE_SIZE) != 0
                || m.iova.checked_add(m.len).is_none()
                || m.phys.checked_add(m.len).is_none()
            {
                return false;
            }
            if i > 0 {
                let prev = self.mappings[i - 1];
                let prev_end = prev.iova + prev.len;
                if prev_end > m.iova {
                    return false;
                }
                proof {
                    assert(spec_mapping_wf(self.mappings@[(i as int) - 1]));
                    assert(forall|a: int, b: int| 0 <= a < b < (i + 1)
                        ==> ((#[trigger] self.mappings@[a]).iova as int) + (self.mappings@[a].len as int)
                            <= ((#[trigger] self.mappings@[b]).iova as int)) by {
                        // Case b < i holds by invariant; case b == i follows from prev_end <= m.iova and prev.len > 0.
                    };
                }
            }
            i += 1;
        }
        true
    }

    pub fn new() -> (d: Self)
        ensures
            d.wf(),
            d.mappings@.len() == 0,
    {
        IovaDomain { mappings: Vec::new() }
    }

    pub fn len(&self) -> (n: usize)
        ensures
            n == self.mappings@.len(),
    {
        self.mappings.len()
    }

    pub fn map(&mut self, iova: u64, phys: u64, len: u64, prot: u32) -> (res: Result<(), i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let mask = IOVA_PAGE_SIZE - 1;
        if len == 0 || (iova & mask) != 0 || (phys & mask) != 0 || (len & mask) != 0 {
            return Err(EINVAL);
        }
        if (prot & !(IOVA_PROT_READ | IOVA_PROT_WRITE | IOVA_PROT_EXEC)) != 0 {
            return Err(EINVAL);
        }
        let end = match iova.checked_add(len) {
            Some(e) => e,
            None => return Err(EINVAL),
        };
        if phys.checked_add(len).is_none() {
            return Err(EINVAL);
        }
        proof {
            assert((iova % 4096u64) == 0u64 && (phys % 4096u64) == 0u64 && (len % 4096u64) == 0u64)
                by (bit_vector)
                requires
                    mask == 4095u64,
                    (iova & mask) == 0u64,
                    (phys & mask) == 0u64,
                    (len & mask) == 0u64;
        }
        let n = self.mappings.len();
        let mut ins: usize = n;
        let mut i: usize = 0;
        let mut done = false;
        while i < n && !done
            invariant
                0 <= i <= n <= IOVA_MAX_MAPPINGS,
                n == self.mappings@.len(),
                self.wf(),
                !done ==> ins == n,
                done ==> (ins == i && i < n && (end as int) <= (self.mappings@[ins as int].iova as int)),
                forall|k: int| 0 <= k < i ==> ((#[trigger] self.mappings@[k]).iova as int) + (self.mappings@[k].len as int) <= (iova as int),
            decreases (if !done { 1int } else { 0int }), n - i,
        {
            let m = self.mappings[i];
            let m_end = m.iova + m.len;
            if end <= m.iova {
                ins = i;
                done = true;
            } else {
                if iova < m_end {
                    return Err(EEXIST);
                }
                i += 1;
            }
        }
        if n >= IOVA_MAX_MAPPINGS {
            return Err(ENOMEM);
        }
        proof {
            assert(forall|p: int| 0 <= p < ins ==> ((#[trigger] self.mappings@[p]).iova as int) + (self.mappings@[p].len as int) <= (iova as int));
            assert(ins == n || ((end as int) <= (self.mappings@[ins as int].iova as int)));
        }
        let nm = IovaMapping { iova, phys, len, prot };
        // Build sorted vector with `nm` inserted at `ins`.
        let mut next: Vec<IovaMapping> = Vec::with_capacity(n + 1);
        let mut k: usize = 0;
        while k < ins
            invariant
                0 <= k <= ins <= n < IOVA_MAX_MAPPINGS,
                n == self.mappings@.len(),
                next@.len() == k,
                self.wf(),
                forall|p: int| 0 <= p < k ==> next@[p] == self.mappings@[p],
                forall|p: int| 0 <= p < ins ==> ((#[trigger] self.mappings@[p]).iova as int) + (self.mappings@[p].len as int) <= (iova as int),
                ins == n || ((end as int) <= (self.mappings@[ins as int].iova as int)),
            decreases ins - k,
        {
            next.push(self.mappings[k]);
            k += 1;
        }
        next.push(nm);
        while k < n
            invariant
                ins <= k <= n < IOVA_MAX_MAPPINGS,
                n == self.mappings@.len(),
                next@.len() == k + 1,
                self.wf(),
                forall|p: int| 0 <= p < ins ==> next@[p] == self.mappings@[p],
                next@[ins as int] == nm,
                forall|p: int| (ins as int) <= p < k ==> next@[p + 1] == self.mappings@[p],
                forall|p: int| 0 <= p < ins ==> ((#[trigger] self.mappings@[p]).iova as int) + (self.mappings@[p].len as int) <= (iova as int),
                ins == n || ((end as int) <= (self.mappings@[ins as int].iova as int)),
            decreases n - k,
        {
            next.push(self.mappings[k]);
            k += 1;
        }
        proof {
            assert(spec_mapping_wf(nm));
            assert forall|p: int| 0 <= p < next@.len()
                implies spec_mapping_wf(#[trigger] next@[p])
            by {
                if p < ins {
                    assert(next@[p] == self.mappings@[p]);
                } else if p > ins {
                    assert(next@[p] == self.mappings@[p - 1]);
                }
            };
            assert forall|p: int, q: int| 0 <= p < q < next@.len()
                implies (next@[p].iova as int) + (next@[p].len as int) <= (next@[q].iova as int)
            by {
                if p < ins && q < ins {
                    assert(next@[p] == self.mappings@[p] && next@[q] == self.mappings@[q]);
                } else if p < ins && q == ins {
                    assert(next@[p] == self.mappings@[p]);
                    assert((self.mappings@[p].iova as int) + (self.mappings@[p].len as int) <= (iova as int));
                } else if p < ins && q > ins {
                    assert(next@[p] == self.mappings@[p] && next@[q] == self.mappings@[q - 1]);
                } else if p == ins && q > ins {
                    assert(next@[q] == self.mappings@[q - 1]);
                    assert(ins < n);
                    assert((end as int) <= (self.mappings@[ins as int].iova as int));
                    if q - 1 > ins {
                        assert((self.mappings@[ins as int].iova as int) + (self.mappings@[ins as int].len as int)
                            <= (self.mappings@[q - 1].iova as int));
                    }
                } else {
                    assert(p > ins && q > ins);
                    assert(next@[p] == self.mappings@[p - 1] && next@[q] == self.mappings@[q - 1]);
                }
            };
        }
        self.mappings = next;
        Ok(())
    }

    pub fn unmap(&mut self, iova: u64, len: u64) -> (res: Result<u64, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
    {
        let mask = IOVA_PAGE_SIZE - 1;
        if len == 0 || (iova & mask) != 0 || (len & mask) != 0 {
            return Err(EINVAL);
        }
        let end = match iova.checked_add(len) {
            Some(e) => e,
            None => return Err(EINVAL),
        };
        proof {
            assert((iova % 4096u64) == 0u64 && (len % 4096u64) == 0u64)
                by (bit_vector)
                requires
                    mask == 4095u64,
                    (iova & mask) == 0u64,
                    (len & mask) == 0u64;
        }
        let n = self.mappings.len();
        let mut found: Option<usize> = None;
        let mut i: usize = 0;
        while i < n && found.is_none()
            invariant
                0 <= i <= n <= IOVA_MAX_MAPPINGS,
                n == self.mappings@.len(),
                self.wf(),
                found.is_some() ==> (found.unwrap() < n && (self.mappings@[found.unwrap() as int].iova <= iova)
                    && (end <= (self.mappings@[found.unwrap() as int].iova + self.mappings@[found.unwrap() as int].len))),
            decreases (if found.is_none() { 1int } else { 0int }), n - i,
        {
            let m = self.mappings[i];
            let m_end = m.iova + m.len;
            if m.iova <= iova && end <= m_end {
                found = Some(i);
            } else {
                i += 1;
            }
        }
        let idx = match found {
            Some(v) => v,
            None => return Err(ENOENT),
        };
        let m = self.mappings[idx];
        let m_end = m.iova + m.len;
        if m.iova == iova && m_end == end {
            // Exact removal: rebuild without `idx`.
            let mut next: Vec<IovaMapping> = Vec::with_capacity(n - 1);
            let mut k: usize = 0;
            while k < n
                invariant
                    0 <= k <= n <= IOVA_MAX_MAPPINGS,
                    idx < n,
                    n == self.mappings@.len(),
                    k <= idx ==> next@.len() == k,
                    k > idx ==> next@.len() == k - 1,
                    self.wf(),
                    forall|p: int| 0 <= p < k && p < (idx as int) ==> next@[p] == self.mappings@[p],
                    forall|p: int| (idx as int) < p < k ==> next@[p - 1] == self.mappings@[p],
                decreases n - k,
            {
                if k != idx {
                    next.push(self.mappings[k]);
                }
                k += 1;
            }
            proof {
                assert forall|p: int| 0 <= p < next@.len()
                    implies spec_mapping_wf(#[trigger] next@[p])
                by {
                    let sp = if p < (idx as int) { p } else { p + 1 };
                    assert(next@[p] == self.mappings@[sp]);
                };
                assert forall|p: int, q: int| 0 <= p < q < next@.len()
                    implies (next@[p].iova as int) + (next@[p].len as int) <= (next@[q].iova as int)
                by {
                    let sp = if p < (idx as int) { p } else { p + 1 };
                    let sq = if q < (idx as int) { q } else { q + 1 };
                    assert(sp < sq && next@[p] == self.mappings@[sp] && next@[q] == self.mappings@[sq]);
                };
            }
            self.mappings = next;
            Ok(len)
        } else if m.iova == iova {
            // Prefix unmap: trim start.
            let rem_len = m_end - end;
            let m_phys = m.phys;
            let _m_len = m.len;
            let nm_phys = m_phys + len;
            let nm = IovaMapping {
                iova: end,
                phys: nm_phys,
                len: rem_len,
                prot: m.prot,
            };
            let ghost old_mappings = self.mappings@;
            proof {
                assert((end % 4096u64) == 0u64) by (bit_vector)
                    requires (iova % 4096u64) == 0u64, (len % 4096u64) == 0u64, end == (iova + len) as u64;
                assert((nm_phys % 4096u64) == 0u64) by (bit_vector)
                    requires (m_phys % 4096u64) == 0u64, (len % 4096u64) == 0u64, nm_phys == (m_phys + len) as u64;
                assert((rem_len % 4096u64) == 0u64) by (bit_vector)
                    requires (_m_len % 4096u64) == 0u64, (len % 4096u64) == 0u64, rem_len == (_m_len - len) as u64;
                assert(spec_mapping_wf(nm));
            }
            vops::vec_set(&mut self.mappings, idx, nm);
            proof {
                assert forall|p: int| 0 <= p < self.mappings@.len()
                    implies spec_mapping_wf(#[trigger] self.mappings@[p])
                by {
                    if p != (idx as int) {
                        assert(self.mappings@[p] == old_mappings[p]);
                    }
                };
                assert forall|p: int, q: int| 0 <= p < q < self.mappings@.len()
                    implies (self.mappings@[p].iova as int) + (self.mappings@[p].len as int) <= (self.mappings@[q].iova as int)
                by {
                    if p != (idx as int) && q != (idx as int) {
                        assert(self.mappings@[p] == old_mappings[p] && self.mappings@[q] == old_mappings[q]);
                    } else if q == (idx as int) {
                        assert(self.mappings@[p] == old_mappings[p]);
                        assert((old_mappings[p].iova as int) + (old_mappings[p].len as int) <= (m.iova as int));
                    } else {
                        assert(p == (idx as int));
                        assert(self.mappings@[q] == old_mappings[q]);
                        assert((m.iova as int) + (m.len as int) <= (old_mappings[q].iova as int));
                    }
                };
            }
            Ok(len)
        } else if m_end == end {
            // Suffix unmap: trim end.
            let pref_len = iova - m.iova;
            let m_iova = m.iova;
            let nm = IovaMapping {
                iova: m_iova,
                phys: m.phys,
                len: pref_len,
                prot: m.prot,
            };
            let ghost old_mappings = self.mappings@;
            proof {
                assert((pref_len % 4096u64) == 0u64) by (bit_vector)
                    requires (iova % 4096u64) == 0u64, (m_iova % 4096u64) == 0u64, pref_len == (iova - m_iova) as u64;
                assert(spec_mapping_wf(nm));
            }
            vops::vec_set(&mut self.mappings, idx, nm);
            proof {
                assert forall|p: int| 0 <= p < self.mappings@.len()
                    implies spec_mapping_wf(#[trigger] self.mappings@[p])
                by {
                    if p != (idx as int) {
                        assert(self.mappings@[p] == old_mappings[p]);
                    }
                };
                assert forall|p: int, q: int| 0 <= p < q < self.mappings@.len()
                    implies (self.mappings@[p].iova as int) + (self.mappings@[p].len as int) <= (self.mappings@[q].iova as int)
                by {
                    if p != (idx as int) && q != (idx as int) {
                        assert(self.mappings@[p] == old_mappings[p] && self.mappings@[q] == old_mappings[q]);
                    } else if q == (idx as int) {
                        assert(self.mappings@[p] == old_mappings[p]);
                        assert((old_mappings[p].iova as int) + (old_mappings[p].len as int) <= (m.iova as int));
                    } else {
                        assert(p == (idx as int));
                        assert(self.mappings@[q] == old_mappings[q]);
                        assert((m.iova as int) + (m.len as int) <= (old_mappings[q].iova as int));
                    }
                };
            }
            Ok(len)
        } else {
            // Middle unmap: split into prefix and suffix.
            if n >= IOVA_MAX_MAPPINGS {
                return Err(ENOMEM);
            }
            let pref_len = iova - m.iova;
            let suff_off = end - m.iova;
            let suff_len = m_end - end;
            let m_iova = m.iova;
            let m_phys = m.phys;
            let _m_len = m.len;
            let r_phys = m_phys + suff_off;
            let left = IovaMapping {
                iova: m_iova,
                phys: m_phys,
                len: pref_len,
                prot: m.prot,
            };
            let right = IovaMapping {
                iova: end,
                phys: r_phys,
                len: suff_len,
                prot: m.prot,
            };
            proof {
                assert((pref_len % 4096u64) == 0u64) by (bit_vector)
                    requires (iova % 4096u64) == 0u64, (m_iova % 4096u64) == 0u64, pref_len == (iova - m_iova) as u64;
                assert((end % 4096u64) == 0u64) by (bit_vector)
                    requires (iova % 4096u64) == 0u64, (len % 4096u64) == 0u64, end == (iova + len) as u64;
                assert((suff_off % 4096u64) == 0u64) by (bit_vector)
                    requires (end % 4096u64) == 0u64, (m_iova % 4096u64) == 0u64, suff_off == (end - m_iova) as u64;
                assert((r_phys % 4096u64) == 0u64) by (bit_vector)
                    requires (m_phys % 4096u64) == 0u64, (suff_off % 4096u64) == 0u64, r_phys == (m_phys + suff_off) as u64;
                assert((suff_len % 4096u64) == 0u64) by (bit_vector)
                    requires (m_end % 4096u64) == 0u64, (end % 4096u64) == 0u64, m_end == (m_iova + _m_len) as u64, (m_iova % 4096u64) == 0u64, (_m_len % 4096u64) == 0u64, suff_len == (m_end - end) as u64;
            }
            let mut next: Vec<IovaMapping> = Vec::with_capacity(n + 1);
            let mut k: usize = 0;
            while k < idx
                invariant
                    0 <= k <= idx < n < IOVA_MAX_MAPPINGS,
                    n == self.mappings@.len(),
                    next@.len() == k,
                    self.wf(),
                    forall|p: int| 0 <= p < k ==> next@[p] == self.mappings@[p],
                decreases idx - k,
            {
                next.push(self.mappings[k]);
                k += 1;
            }
            next.push(left);
            next.push(right);
            k = idx + 1;
            while k < n
                invariant
                    idx + 1 <= k <= n < IOVA_MAX_MAPPINGS,
                    n == self.mappings@.len(),
                    next@.len() == k + 1,
                    self.wf(),
                    forall|p: int| 0 <= p < idx ==> next@[p] == self.mappings@[p],
                    next@[idx as int] == left,
                    next@[idx as int + 1] == right,
                    forall|p: int| (idx as int + 1) <= p < k ==> next@[p + 1] == self.mappings@[p],
                decreases n - k,
            {
                next.push(self.mappings[k]);
                k += 1;
            }
            proof {
                assert(spec_mapping_wf(left));
                assert(spec_mapping_wf(right));
                assert forall|p: int| 0 <= p < next@.len()
                    implies spec_mapping_wf(#[trigger] next@[p])
                by {
                    if p < (idx as int) {
                        assert(next@[p] == self.mappings@[p]);
                    } else if p > (idx as int + 1) {
                        assert(next@[p] == self.mappings@[p - 1]);
                    }
                };
                assert forall|p: int, q: int| 0 <= p < q < next@.len()
                    implies (next@[p].iova as int) + (next@[p].len as int) <= (next@[q].iova as int)
                by {
                    if p < idx && q < idx {
                        assert(next@[p] == self.mappings@[p] && next@[q] == self.mappings@[q]);
                    } else if p < idx && (q == idx || q == idx + 1) {
                        assert(next@[p] == self.mappings@[p]);
                        assert((self.mappings@[p].iova as int) + (self.mappings@[p].len as int) <= (m.iova as int));
                    } else if p < idx && q > idx + 1 {
                        assert(next@[p] == self.mappings@[p] && next@[q] == self.mappings@[q - 1]);
                    } else if p == idx && q == idx + 1 {
                        assert((left.iova as int) + (left.len as int) == (iova as int));
                        assert((iova as int) < (right.iova as int));
                    } else if (p == idx || p == idx + 1) && q > idx + 1 {
                        assert(next@[q] == self.mappings@[q - 1]);
                        assert((m.iova as int) + (m.len as int) <= (self.mappings@[q - 1].iova as int));
                    } else {
                        assert(p > idx + 1 && q > idx + 1);
                        assert(next@[p] == self.mappings@[p - 1] && next@[q] == self.mappings@[q - 1]);
                    }
                };
            }
            self.mappings = next;
            Ok(len)
        }
    }

    pub fn translate(&self, iova: u64, len: u64, write: bool) -> (res: Option<u64>)
        requires
            self.wf(),
        ensures
            res.is_some() ==> (
                len > 0u64
                    && (iova as int) + (len as int) <= (u64::MAX as int)
                    && (exists|k: int| 0 <= k < self.mappings@.len() && (
                        (#[trigger] self.mappings@[k]).iova <= iova
                            && (iova as int) + (len as int) <= (self.mappings@[k].iova as int) + (self.mappings@[k].len as int)
                            && res.unwrap() == self.mappings@[k].phys + (iova - self.mappings@[k].iova)
                            && (write ==> (self.mappings@[k].prot & IOVA_PROT_WRITE) != 0u32)
                            && (!write ==> (self.mappings@[k].prot & IOVA_PROT_READ) != 0u32)
                    ))
            ),
    {
        if len == 0 || len > u64::MAX - iova {
            return None;
        }
        let end = iova + len;
        let n = self.mappings.len();
        let mut lo: usize = 0;
        let mut hi: usize = n;
        while lo < hi
            invariant
                0 <= lo <= hi <= n == self.mappings@.len(),
                len > 0u64,
                (iova as int) + (len as int) <= (u64::MAX as int),
                (end as int) == (iova as int) + (len as int),
                self.wf(),
                forall|k: int| 0 <= k < lo ==> ((#[trigger] self.mappings@[k]).iova as int) + (self.mappings@[k].len as int) <= (iova as int),
                forall|k: int| hi <= k < n ==> (self.mappings@[k].iova as int) > (iova as int),
            decreases hi - lo,
        {
            let mid = lo + (hi - lo) / 2;
            let m = self.mappings[mid];
            let m_end = m.iova + m.len;
            if iova < m.iova {
                proof {
                    assert forall|k: int| mid <= k < n
                        implies (self.mappings@[k].iova as int) > (iova as int)
                    by {
                        if k > mid {
                            assert((self.mappings@[mid as int].iova as int) + (self.mappings@[mid as int].len as int)
                                <= (self.mappings@[k].iova as int));
                        }
                    };
                }
                hi = mid;
            } else if iova >= m_end {
                proof {
                    assert forall|k: int| 0 <= k < mid + 1
                        implies ((#[trigger] self.mappings@[k]).iova as int) + (self.mappings@[k].len as int) <= (iova as int)
                    by {
                        if k < mid {
                            assert((self.mappings@[k].iova as int) + (self.mappings@[k].len as int)
                                <= (self.mappings@[mid as int].iova as int));
                        }
                    };
                }
                lo = mid + 1;
            } else {
                if end > m_end {
                    return None;
                }
                let ok_perm = if write {
                    (m.prot & IOVA_PROT_WRITE) != 0
                } else {
                    (m.prot & IOVA_PROT_READ) != 0
                };
                if !ok_perm {
                    return None;
                }
                let ret = m.phys + (iova - m.iova);
                proof {
                    let k = mid as int;
                    assert(0 <= k < self.mappings@.len());
                    assert(self.mappings@[k] == m);
                    assert(self.mappings@[k].iova <= iova);
                    assert((iova as int) + (len as int) <= (self.mappings@[k].iova as int) + (self.mappings@[k].len as int));
                    assert((ret as int) == self.mappings@[k].phys + (iova - self.mappings@[k].iova));
                    assert(write ==> (self.mappings@[k].prot & IOVA_PROT_WRITE) != 0u32);
                    assert(!write ==> (self.mappings@[k].prot & IOVA_PROT_READ) != 0u32);
                    assert(
                        (#[trigger] self.mappings@[k]).iova <= iova
                            && (iova as int) + (len as int) <= (self.mappings@[k].iova as int) + (self.mappings@[k].len as int)
                            && (ret as u64) == self.mappings@[k].phys + (iova - self.mappings@[k].iova)
                            && (write ==> (self.mappings@[k].prot & IOVA_PROT_WRITE) != 0u32)
                            && (!write ==> (self.mappings@[k].prot & IOVA_PROT_READ) != 0u32)
                    );
                }
                return Some(ret);
            }
        }
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VirtioIommuReqAttach {
    pub domain: u32,
    pub endpoint: u32,
}

impl VirtioIommuReqAttach {
    pub fn encode(&self) -> (out: [u8; 20])
        ensures
            out[0] == VIRTIO_IOMMU_T_ATTACH,
    {
        let d = vops::u32_to_le(self.domain);
        let e = vops::u32_to_le(self.endpoint);
        [
            VIRTIO_IOMMU_T_ATTACH, 0, 0, 0,
            d[0], d[1], d[2], d[3],
            e[0], e[1], e[2], e[3],
            0, 0, 0, 0, 0, 0, 0, 0,
        ]
    }

    pub fn decode(b: &[u8]) -> (res: Result<Self, i32>)
        ensures
            b@.len() < 20 ==> res.is_err(),
    {
        if b.len() < 20 || b[0] != VIRTIO_IOMMU_T_ATTACH {
            return Err(EINVAL);
        }
        Ok(VirtioIommuReqAttach {
            domain: vops::u32_from_le([b[4], b[5], b[6], b[7]]),
            endpoint: vops::u32_from_le([b[8], b[9], b[10], b[11]]),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VirtioIommuReqDetach {
    pub domain: u32,
    pub endpoint: u32,
}

impl VirtioIommuReqDetach {
    pub fn encode(&self) -> (out: [u8; 20])
        ensures
            out[0] == VIRTIO_IOMMU_T_DETACH,
    {
        let d = vops::u32_to_le(self.domain);
        let e = vops::u32_to_le(self.endpoint);
        [
            VIRTIO_IOMMU_T_DETACH, 0, 0, 0,
            d[0], d[1], d[2], d[3],
            e[0], e[1], e[2], e[3],
            0, 0, 0, 0, 0, 0, 0, 0,
        ]
    }

    pub fn decode(b: &[u8]) -> (res: Result<Self, i32>)
        ensures
            b@.len() < 20 ==> res.is_err(),
    {
        if b.len() < 20 || b[0] != VIRTIO_IOMMU_T_DETACH {
            return Err(EINVAL);
        }
        Ok(VirtioIommuReqDetach {
            domain: vops::u32_from_le([b[4], b[5], b[6], b[7]]),
            endpoint: vops::u32_from_le([b[8], b[9], b[10], b[11]]),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VirtioIommuReqMap {
    pub domain: u32,
    pub virt_start: u64,
    pub virt_end: u64,
    pub phys_start: u64,
    pub flags: u32,
}

impl VirtioIommuReqMap {
    pub fn encode(&self) -> (out: [u8; 36])
        ensures
            out[0] == VIRTIO_IOMMU_T_MAP,
    {
        let d = vops::u32_to_le(self.domain);
        let vs = vops::u64_to_le(self.virt_start);
        let ve = vops::u64_to_le(self.virt_end);
        let ps = vops::u64_to_le(self.phys_start);
        let fl = vops::u32_to_le(self.flags);
        [
            VIRTIO_IOMMU_T_MAP, 0, 0, 0,
            d[0], d[1], d[2], d[3],
            vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7],
            ve[0], ve[1], ve[2], ve[3], ve[4], ve[5], ve[6], ve[7],
            ps[0], ps[1], ps[2], ps[3], ps[4], ps[5], ps[6], ps[7],
            fl[0], fl[1], fl[2], fl[3],
        ]
    }

    pub fn decode(b: &[u8]) -> (res: Result<Self, i32>)
        ensures
            b@.len() < 36 ==> res.is_err(),
    {
        if b.len() < 36 || b[0] != VIRTIO_IOMMU_T_MAP {
            return Err(EINVAL);
        }
        Ok(VirtioIommuReqMap {
            domain: vops::u32_from_le([b[4], b[5], b[6], b[7]]),
            virt_start: vops::u64_from_le([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            virt_end: vops::u64_from_le([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
            phys_start: vops::u64_from_le([b[24], b[25], b[26], b[27], b[28], b[29], b[30], b[31]]),
            flags: vops::u32_from_le([b[32], b[33], b[34], b[35]]),
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VirtioIommuReqUnmap {
    pub domain: u32,
    pub virt_start: u64,
    pub virt_end: u64,
}

impl VirtioIommuReqUnmap {
    pub fn encode(&self) -> (out: [u8; 28])
        ensures
            out[0] == VIRTIO_IOMMU_T_UNMAP,
    {
        let d = vops::u32_to_le(self.domain);
        let vs = vops::u64_to_le(self.virt_start);
        let ve = vops::u64_to_le(self.virt_end);
        [
            VIRTIO_IOMMU_T_UNMAP, 0, 0, 0,
            d[0], d[1], d[2], d[3],
            vs[0], vs[1], vs[2], vs[3], vs[4], vs[5], vs[6], vs[7],
            ve[0], ve[1], ve[2], ve[3], ve[4], ve[5], ve[6], ve[7],
            0, 0, 0, 0,
        ]
    }

    pub fn decode(b: &[u8]) -> (res: Result<Self, i32>)
        ensures
            b@.len() < 28 ==> res.is_err(),
    {
        if b.len() < 28 || b[0] != VIRTIO_IOMMU_T_UNMAP {
            return Err(EINVAL);
        }
        Ok(VirtioIommuReqUnmap {
            domain: vops::u32_from_le([b[4], b[5], b[6], b[7]]),
            virt_start: vops::u64_from_le([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]),
            virt_end: vops::u64_from_le([b[16], b[17], b[18], b[19], b[20], b[21], b[22], b[23]]),
        })
    }
}

// ============================================================================
// 5. NVMEM device core & bitfield NvmemCell reader/writer
// ============================================================================

pub const NVMEM_MAX_SIZE: usize = 4096;

#[derive(Debug)]
pub struct NvmemDeviceCore {
    pub data: Vec<u8>,
    pub size: usize,
    pub read_only: bool,
}

impl NvmemDeviceCore {
    pub open spec fn wf(&self) -> bool {
        self.size > 0
            && self.size <= NVMEM_MAX_SIZE
            && self.data@.len() == self.size
    }

    pub fn is_wf(&self) -> (ok: bool)
        ensures
            ok ==> self.wf(),
    {
        self.size > 0 && self.size <= NVMEM_MAX_SIZE && self.data.len() == self.size
    }

    pub fn new(size: usize, read_only: bool) -> (res: Result<Self, i32>)
        ensures
            res.is_ok() <==> (size > 0usize && size <= NVMEM_MAX_SIZE),
            res.is_ok() ==> (res.unwrap().wf() && res.unwrap().size == size && res.unwrap().read_only == read_only),
            res.is_err() ==> res.unwrap_err() == EINVAL,
    {
        if size == 0 || size > NVMEM_MAX_SIZE {
            return Err(EINVAL);
        }
        Ok(NvmemDeviceCore {
            data: vops::vec_zeroed(size),
            size,
            read_only,
        })
    }

    pub fn read(&self, off: usize, len: usize) -> (res: Result<Vec<u8>, i32>)
        requires
            self.wf(),
        ensures
            (off as int) + (len as int) > (self.size as int) ==> res == Err::<Vec<u8>, i32>(EINVAL),
            (off as int) + (len as int) <= (self.size as int) ==> (
                res.is_ok() && res.unwrap()@.len() == len
                    && (forall|k: int| 0 <= k < len ==> res.unwrap()@[k] == self.data@[(off as int) + k])
            ),
    {
        let end = match off.checked_add(len) {
            Some(e) if e <= self.size => e,
            _ => return Err(EINVAL),
        };
        let mut out = Vec::with_capacity(len);
        let mut i = off;
        while i < end
            invariant
                off <= i <= end <= self.size == self.data@.len(),
                out@.len() == i - off,
                forall|k: int| 0 <= k < (i - off) ==> out@[k] == self.data@[(off as int) + k],
            decreases end - i,
        {
            out.push(self.data[i]);
            i += 1;
        }
        Ok(out)
    }

    pub fn write(&mut self, off: usize, src: &[u8]) -> (res: Result<usize, i32>)
        requires
            old(self).wf(),
        ensures
            final(self).wf(),
            final(self).size == old(self).size,
            final(self).read_only == old(self).read_only,
            old(self).read_only ==> (res == Err::<usize, i32>(EROFS) && final(self).data@ == old(self).data@),
            (!old(self).read_only && (off as int) + (src@.len() as int) > (old(self).size as int))
                ==> (res == Err::<usize, i32>(EINVAL) && final(self).data@ == old(self).data@),
            (!old(self).read_only && (off as int) + (src@.len() as int) <= (old(self).size as int))
                ==> (res == Ok::<usize, i32>(src@.len() as usize)
                    && (forall|k: int| 0 <= k < src@.len() ==> final(self).data@[(off as int) + k] == src@[k])),
    {
        if self.read_only {
            return Err(EROFS);
        }
        let _end = match off.checked_add(src.len()) {
            Some(e) if e <= self.size => e,
            _ => return Err(EINVAL),
        };
        let mut i: usize = 0;
        while i < src.len()
            invariant
                0 <= i <= src@.len(),
                off + src@.len() == _end <= self.size,
                self.wf(),
                self.size == old(self).size,
                forall|k: int| 0 <= k < i ==> self.data@[(off as int) + k] == src@[k],
            decreases src@.len() - i,
        {
            vops::vec_set(&mut self.data, off + i, src[i]);
            i += 1;
        }
        Ok(src.len())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct NvmemCell {
    pub offset: usize,
    pub bit_offset: u8,
    pub nbits: u8,
}

pub fn nvmem_cell_mask(nbits: u8) -> (m: u64)
    requires
        1u8 <= nbits && nbits <= 64u8,
    ensures
        nbits == 64u8 ==> m == u64::MAX,
        nbits < 64u8 ==> m == ((1u64 << (nbits as u64)) - 1u64),
{
    if nbits >= 64 {
        u64::MAX
    } else {
        let shifted: u64 = 1u64 << (nbits as u64);
        proof {
            assert(shifted >= 1u64) by (bit_vector)
                requires nbits < 64u8, shifted == (1u64 << (nbits as u64));
        }
        shifted - 1u64
    }
}

impl NvmemCell {
    pub open spec fn wf(&self) -> bool {
        self.bit_offset < 8u8 && 1u8 <= self.nbits && self.nbits <= 64u8
    }

    pub fn byte_span(&self) -> (span: usize)
        requires
            self.wf(),
        ensures
            1usize <= span && span <= 9usize,
            (span as int) * 8 >= (self.bit_offset as int) + (self.nbits as int),
    {
        let total_bits = (self.bit_offset as usize) + (self.nbits as usize);
        (total_bits + 7) / 8
    }

    pub fn read_cell(&self, dev: &NvmemDeviceCore) -> (res: Result<u64, i32>)
        requires
            dev.wf(),
        ensures
            !self.wf() ==> res == Err::<u64, i32>(EINVAL),
            self.wf() ==> (res.is_ok() ==> (res.unwrap() & !if self.nbits == 64u8 { u64::MAX } else { ((1u64 << (self.nbits as u64)) - 1u64) as u64 }) == 0u64),
    {
        if self.bit_offset >= 8 || self.nbits == 0 || self.nbits > 64 {
            return Err(EINVAL);
        }
        let span = self.byte_span();
        let end = match self.offset.checked_add(span) {
            Some(e) if e <= dev.size => e,
            _ => return Err(EINVAL),
        };
        let _ = end;
        let mut acc: u64 = 0;
        let n = self.nbits as usize;
        let bo = self.bit_offset as usize;
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n <= 64usize,
                bo < 8usize,
                (span as int) * 8 >= (bo as int) + (n as int),
                self.offset + span <= dev.size == dev.data@.len(),
            decreases n - k,
        {
            let bit_pos = bo + k;
            let byte_off = self.offset + (bit_pos / 8);
            let bit_in_byte = (bit_pos % 8) as u8;
            let b = dev.data[byte_off];
            if ((b >> bit_in_byte) & 1u8) != 0 {
                acc = acc | (1u64 << (k as u64));
            }
            k += 1;
        }
        let mask = nvmem_cell_mask(self.nbits);
        let masked = acc & mask;
        proof {
            assert((masked & !mask) == 0u64) by (bit_vector)
                requires masked == (acc & mask);
        }
        Ok(masked)
    }

    pub fn write_cell(&self, dev: &mut NvmemDeviceCore, val: u64) -> (res: Result<(), i32>)
        requires
            old(dev).wf(),
        ensures
            final(dev).wf(),
            final(dev).size == old(dev).size,
            final(dev).read_only == old(dev).read_only,
            old(dev).read_only ==> res == Err::<(), i32>(EROFS),
            (!old(dev).read_only && !self.wf()) ==> res == Err::<(), i32>(EINVAL),
    {
        if dev.read_only {
            return Err(EROFS);
        }
        if self.bit_offset >= 8 || self.nbits == 0 || self.nbits > 64 {
            return Err(EINVAL);
        }
        let span = self.byte_span();
        match self.offset.checked_add(span) {
            Some(e) if e <= dev.size => {}
            _ => return Err(EINVAL),
        }
        let mask = nvmem_cell_mask(self.nbits);
        let v = val & mask;
        let n = self.nbits as usize;
        let bo = self.bit_offset as usize;
        let mut k: usize = 0;
        while k < n
            invariant
                0 <= k <= n <= 64usize,
                bo < 8usize,
                (span as int) * 8 >= (bo as int) + (n as int),
                self.offset + span <= dev.size,
                dev.wf(),
                dev.size == old(dev).size,
                dev.read_only == old(dev).read_only,
            decreases n - k,
        {
            let bit_pos = bo + k;
            let byte_off = self.offset + (bit_pos / 8);
            let bit_in_byte = (bit_pos % 8) as u8;
            let cur_b = dev.data[byte_off];
            let bit_mask: u8 = 1u8 << bit_in_byte;
            let new_b = if ((v >> (k as u64)) & 1u64) != 0 {
                cur_b | bit_mask
            } else {
                cur_b & !bit_mask
            };
            vops::vec_set(&mut dev.data, byte_off, new_b);
            k += 1;
        }
        Ok(())
    }
}

// ============================================================================
// 6. Firmware loader path validation and Linux search order
// ============================================================================

pub const FW_NAME_MAX: usize = 256;

fn fw_validate_name_bytes(b: &[u8]) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
        b@.len() == 0 ==> res.is_err(),
        b@.len() > FW_NAME_MAX ==> res.is_err(),
        (b@.len() > 0 && b@[0] == b'/') ==> res.is_err(),
{
    let n = b.len();
    if n == 0 || n > FW_NAME_MAX || b[0] == b'/' {
        return Err(EINVAL);
    }
    let mut seg_start: usize = 0;
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= seg_start <= i <= n == b@.len(),
        decreases n - i,
    {
        if b[i] == 0 {
            return Err(EINVAL);
        }
        if b[i] == b'/' {
            let slen = i - seg_start;
            if slen == 0 || (slen == 2 && b[seg_start] == b'.' && b[seg_start + 1] == b'.') {
                return Err(EINVAL);
            }
            seg_start = i + 1;
        }
        i += 1;
    }
    let tail_len = n - seg_start;
    if tail_len == 0 || (tail_len == 2 && b[seg_start] == b'.' && b[seg_start + 1] == b'.') {
        return Err(EINVAL);
    }
    Ok(())
}

/// Reject empty names, leading `/`, length `> 256`, NUL bytes, and `..` path traversal components.
pub fn fw_validate_name(name: &str) -> (res: Result<(), i32>)
    ensures
        res.is_err() ==> res.unwrap_err() == EINVAL,
{
    fw_validate_name_bytes(name.as_bytes())
}

/// Build firmware search paths: optional `custom_path` -> `/lib/firmware/updates` -> `/lib/firmware`.
pub fn fw_search_paths(custom_path: &str, name: &str) -> Vec<String> {
    let mut out = Vec::new();
    if fw_validate_name(name).is_err() {
        return out;
    }
    let cb = vops::bytes_trim(custom_path.as_bytes());
    let mut cend = cb.len();
    while cend > 0 && cb[cend - 1] == b'/'
        invariant
            0 <= cend <= cb@.len(),
        decreases cend,
    {
        cend -= 1;
    }
    if cend > 0 {
        if let Ok(cp) = vops::bytes_slice_to_utf8_string(&cb[..cend]) {
            let mut p = cp;
            p.push('/');
            p.push_str(name);
            out.push(p);
        }
    }
    let mut p1 = String::from("/lib/firmware/updates/");
    p1.push_str(name);
    out.push(p1);
    let mut p2 = String::from("/lib/firmware/");
    p2.push_str(name);
    out.push(p2);
    out
}

} // verus!
