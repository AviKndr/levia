// SPDX-License-Identifier: Apache-2.0
//! M3: bring the memory manager up on real RAM, then prove it under load.
//!
//! The order is the C tree's: memblock learns what RAM exists (the device
//! tree) and what is already in it (this image, the device tree itself, the
//! initrd, and the first 2 MiB where QEMU keeps its boot stub); the page
//! allocator's metadata is the last thing memblock hands out; every gap
//! memblock still knows to be free is then given to the buddy; kmalloc sits
//! on top. From here on `alloc` -- Box, Vec -- works in the image.
#[cfg(not(verus_keep_ghost))]
use core::alloc::{GlobalAlloc, Layout};
use sync::hooks::{AtomicBoolCell, AtomicI32Cell, AtomicU32Cell, AtomicU64Cell, AtomicUsizeCell, OnceSlot};
use sync::lockdep::LockClass;
use sync::spin::{InvSpinGuard, LockInv, SpinLock};
use mm::addr_to_ptr;
use mm::buddy::{Page, Zone};
use mm::memblock::{pfn_of, Memblock};
use mm::pgtable::LINEAR_BASE;
use mm::slab::{Kmalloc, PcpPageMag, PcpSlabMag, PCP_MAG_BATCH, PCP_MAG_CAP, SLAB_MAG_BATCH};
use mm::PAGE_SIZE;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

pub const MEM_PAGE_SIZE: usize = 4096;
pub const MEM_BOOT_STUB_RESERVE: u64 = 2u64 << 20;

pub struct MemInfo {
    pub total_kb: usize,
    pub free_kb: usize,
    pub slab_kb: usize,
    pub metadata_kb: usize,
    pub reserved_kb: usize,
}

/// Overflow-free byte-to-KiB conversion clamped to `usize::MAX`.
pub fn bytes_to_kb(bytes: u64) -> (kb: usize)
    ensures
        bytes / 1024u64 <= usize::MAX as u64 ==> (kb as u64) == bytes / 1024u64,
        bytes / 1024u64 > usize::MAX as u64 ==> kb == usize::MAX,
{
    let q = bytes / 1024;
    if q > usize::MAX as u64 {
        usize::MAX
    } else {
        q as usize
    }
}

/// Overflow-free 4 KiB page-count-to-KiB conversion (`pages * 4`, clamped to `usize::MAX`).
pub fn pages_to_kb(pages: usize) -> (kb: usize)
    ensures
        pages <= usize::MAX / 4usize ==> kb == pages * 4usize,
        pages > usize::MAX / 4usize ==> kb == usize::MAX,
{
    pages.saturating_mul(4)
}

/// Number of 4 KiB pages covering `ram_size`, clamped to `usize::MAX`.
pub fn nr_pages_for_ram(ram_size: u64) -> (nr: usize)
    ensures
        ram_size / 4096u64 <= usize::MAX as u64 ==> (nr as u64) == ram_size / 4096u64,
{
    let q = ram_size / (MEM_PAGE_SIZE as u64);
    if q > usize::MAX as u64 {
        usize::MAX
    } else {
        q as usize
    }
}

/// Construct `MemInfo` without KB arithmetic overflow.
pub fn make_mem_info(
    ram_size: u64,
    free_pages: usize,
    meta_bytes: usize,
    reserved_bytes: u64,
) -> (mi: MemInfo)
    ensures
        mi.slab_kb == 0usize,
        mi.total_kb == bytes_to_kb_spec(ram_size),
        mi.free_kb == pages_to_kb_spec(free_pages),
        mi.metadata_kb == meta_bytes / 1024usize,
        mi.reserved_kb == bytes_to_kb_spec(reserved_bytes),
{
    MemInfo {
        total_kb: bytes_to_kb(ram_size),
        free_kb: pages_to_kb(free_pages),
        slab_kb: 0,
        metadata_kb: meta_bytes / 1024,
        reserved_kb: bytes_to_kb(reserved_bytes),
    }
}

pub open spec fn bytes_to_kb_spec(bytes: u64) -> usize {
    if bytes / 1024u64 > usize::MAX as u64 {
        usize::MAX
    } else {
        (bytes / 1024u64) as usize
    }
}

pub open spec fn pages_to_kb_spec(pages: usize) -> usize {
    if pages > usize::MAX / 4usize {
        usize::MAX
    } else {
        (pages * 4usize) as usize
    }
}

/// Clamp reserved region `[reg_base, reg_base + reg_size)` to RAM `[ram_base, ram_base + ram_size)`.
pub fn clamp_reserved_region(
    ram_base: u64,
    ram_size: u64,
    reg_base: u64,
    reg_size: u64,
) -> (res: Option<(u64, u64)>)
    ensures
        res.is_some() ==> ({
            let (b, s) = res.unwrap();
            let ram_end = ram_base.saturating_add(ram_size);
            let reg_end = reg_base.saturating_add(reg_size);
            s > 0u64
            && b >= ram_base
            && b >= reg_base
            && (b as int) + (s as int) <= (ram_end as int)
            && (b as int) + (s as int) <= (reg_end as int)
        }),
{
    if ram_size == 0 || reg_size == 0 {
        return None;
    }
    let ram_end = ram_base.saturating_add(ram_size);
    let reg_end = reg_base.saturating_add(reg_size);
    let start = if reg_base > ram_base { reg_base } else { ram_base };
    let end = if reg_end < ram_end { reg_end } else { ram_end };
    if start >= end {
        None
    } else {
        Some((start, end - start))
    }
}

/// Align `[base, base + size)` outward to power-of-two `align` (e.g., 4096) without overflow.
pub fn align_reserved_region(base: u64, size: u64, align: u64) -> (res: Option<(u64, u64)>)
    requires
        align > 0u64,
        (align & ((align - 1) as u64)) == 0u64,
    ensures
        res.is_some() ==> ({
            let (ab, asz) = res.unwrap();
            ab <= base
            && (ab as int) + (asz as int) <= (u64::MAX as int)
            && (ab & ((align - 1) as u64)) == 0u64
            && (((ab + asz) as u64) & ((align - 1) as u64)) == 0u64
            && (size > 0u64 ==> (ab as int) + (asz as int) >= (base as int) + (size as int))
        }),
{
    if size == 0 {
        let mask = align - 1;
        let ab = base & !mask;
        proof {
            assert((ab <= base) && ((ab & mask) == 0u64)) by (bit_vector)
                requires ab == (base & !mask), align > 0u64, mask == (align - 1) as u64, (align & mask) == 0u64;
        }
        return Some((ab, 0));
    }
    let end = match base.checked_add(size) {
        Some(e) => e,
        None => return None,
    };
    let mask = align - 1;
    let ab = base & !mask;
    let rem = end & mask;
    proof {
        assert(rem < align) by (bit_vector)
            requires rem == (end & mask), align > 0u64, mask == (align - 1) as u64;
    }
    let aend = if rem == 0 {
        end
    } else {
        let pad = align - rem;
        match end.checked_add(pad) {
            Some(v) => v,
            None => return None,
        }
    };
    proof {
        assert((ab <= base) && ((ab & mask) == 0u64)) by (bit_vector)
            requires ab == (base & !mask), align > 0u64, mask == (align - 1) as u64, (align & mask) == 0u64;
        if rem == 0u64 {
            assert((end & mask) == 0u64);
        } else {
            let pad = (align - rem) as u64;
            assert((aend & mask) == 0u64 && aend >= end) by (bit_vector)
                requires
                    align > 0u64,
                    mask == (align - 1) as u64,
                    (align & mask) == 0u64,
                    rem == (end & mask),
                    rem != 0u64,
                    rem < align,
                    pad == (align - rem) as u64,
                    end <= u64::MAX - pad,
                    aend == (end + pad) as u64;
        }
    }
    Some((ab, aend - ab))
}

/// Compute slab kmalloc size honoring `align > 8` without overflow.
pub fn align_kmalloc_size(size: usize, align: usize) -> (out: usize)
    ensures
        out >= size,
        align <= 8usize ==> out == size,
{
    if align > 8 {
        let need = if size > align { size } else { align };
        let cap = (usize::MAX / 2usize) + 1usize;
        if need > cap {
            return usize::MAX;
        }
        let half_cap = cap / 2usize;
        let mut p: usize = 1;
        while p < need
            invariant
                align > 8usize,
                1 <= p <= cap,
                need >= size,
                need <= cap,
                cap <= usize::MAX,
                half_cap == cap / 2usize,
                half_cap * 2usize == cap,
            decreases (cap as int) - (p as int),
        {
            if p > half_cap {
                return cap;
            }
            p = p * 2;
        }
        p
    } else {
        size
    }
}

pub const LINEAR: u64 = LINEAR_BASE;

#[inline(always)]
pub const fn p2v(pa: u64) -> u64 {
    if pa < 0x0001_0000_0000_0000u64 {
        pa + LINEAR
    } else {
        pa - 0x0001_0000_0000_0000u64
    }
}

#[inline(always)]
pub const fn v2p(va: u64) -> u64 {
    if va >= LINEAR {
        va - LINEAR
    } else {
        va + 0x0001_0000_0000_0000u64
    }
}

/// Kernel hook invoked by allocator slow paths to reclaim pages before OOM.
pub trait ReclaimHook: Sync {
    fn reclaim(&self, nr: usize) -> usize;
}

/// Kernel hook invoked by allocator slow paths to compact fragmented zones.
pub trait CompactHook: Sync {
    fn compact(&self) -> usize;
}

exec static RECLAIM_HOOK: OnceSlot<Option<&'static dyn ReclaimHook>> = OnceSlot::new(None);
exec static COMPACT_HOOK: OnceSlot<Option<&'static dyn CompactHook>> = OnceSlot::new(None);

pub fn set_reclaim_hook<H: ReclaimHook + 'static>(h: &'static H) {
    RECLAIM_HOOK.set(Some(h as &'static dyn ReclaimHook));
}

pub fn set_compact_hook<H: CompactHook + 'static>(h: &'static H) {
    COMPACT_HOOK.set(Some(h as &'static dyn CompactHook));
}

pub fn invoke_reclaim_hook(nr: usize) -> usize {
    match RECLAIM_HOOK.get() {
        Some(h) => h.reclaim(nr),
        None => 0,
    }
}

pub fn invoke_compact_hook() -> usize {
    match COMPACT_HOOK.get() {
        Some(h) => h.compact(),
        None => 0,
    }
}

/// Allocator state behind one irqsave spinlock for buddy and slab pools,
/// backed by lockless-of-global per-CPU page & slab magazines (`PCP_PAGES`, `PCP_SLABS`).
pub struct AllocState {
    pub zone: Option<Zone>,
    pub km: Kmalloc,
}

pub struct AllocInv;

impl LockInv<AllocState> for AllocInv {
    open spec fn inv(v: &AllocState) -> bool {
        (v.zone.is_some() ==> v.zone.unwrap().spec_wf()) && v.km.spec_wf()
    }
}

pub struct PcpPageInv;

impl LockInv<PcpPageMag> for PcpPageInv {
    open spec fn inv(v: &PcpPageMag) -> bool {
        v.spec_wf()
    }
}

pub struct PcpSlabInv;

impl LockInv<PcpSlabMag> for PcpSlabInv {
    open spec fn inv(v: &PcpSlabMag) -> bool {
        v.spec_wf()
    }
}

exec static KMALLOC_CLASS: LockClass = LockClass::new("kmalloc");
exec static PCP_PAGE_CLASS: LockClass = LockClass::new("pcp_page");
exec static PCP_SLAB_CLASS: LockClass = LockClass::new("pcp_slab");

struct Global(SpinLock<AllocState, AllocInv>);

#[cfg_attr(all(not(verus_keep_ghost), target_os = "none"), global_allocator)]
exec static GLOBAL: Global = Global(SpinLock::new_inv(
    &KMALLOC_CLASS,
    AllocState { zone: None, km: Kmalloc::new() },
));

pub exec static PCP_PAGES: crate::percpu::PerCpu<SpinLock<PcpPageMag, PcpPageInv>> =
    crate::percpu::PerCpu::new(
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
        SpinLock::new_inv(&PCP_PAGE_CLASS, PcpPageMag::new()),
    );

pub exec static PCP_SLABS: crate::percpu::PerCpu<SpinLock<PcpSlabMag, PcpSlabInv>> =
    crate::percpu::PerCpu::new(
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
        SpinLock::new_inv(&PCP_SLAB_CLASS, PcpSlabMag::new()),
    );

exec static RECLAIM_ACTIVE: crate::percpu::PerCpu<AtomicBoolCell> = crate::percpu::PerCpu::new(
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
    AtomicBoolCell::new(false),
);

pub exec static PGALLOC_COUNT: crate::percpu::PerCpu<AtomicU64Cell> = crate::percpu::PerCpu::new(
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
);
exec static PCP_PAGES_LEN: crate::percpu::PerCpu<AtomicUsizeCell> = crate::percpu::PerCpu::new(
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
);
pub exec static PGFREE_COUNT: crate::percpu::PerCpu<AtomicU64Cell> = crate::percpu::PerCpu::new(
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
    AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0), AtomicU64Cell::new(0),
);

pub exec static LAST_NR: crate::percpu::PerCpu<AtomicU32Cell> = crate::percpu::PerCpu::new(
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
    AtomicU32Cell::new(0),
);

exec static TOTAL_KB: AtomicUsizeCell = AtomicUsizeCell::new(0);
pub exec static ZONE_FREE_PAGES: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static ZONE_BASE_PFN: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static ZONE_NR_PAGES: AtomicUsizeCell = AtomicUsizeCell::new(0);
exec static ZONE_VA_BASE: AtomicUsizeCell = AtomicUsizeCell::new(0);

#[inline(always)]
pub fn zone_geom() -> (usize, usize, usize) {
    (
        ZONE_BASE_PFN.load_relaxed(),
        ZONE_NR_PAGES.load_relaxed(),
        ZONE_VA_BASE.load_relaxed(),
    )
}

#[inline(always)]
pub fn lock_alloc_inv() -> (g: InvSpinGuard<'static, AllocState, AllocInv>)
    ensures
        AllocInv::inv(&g@),
{
    GLOBAL.0.lock_irqsave_inv()
}

#[inline(always)]
pub fn note_zone_free(n: usize) {
    ZONE_FREE_PAGES.store(n);
}

pub trait PanicSinkHook: Sync {
    fn on_panic(&self, line: &[u8]);
}

pub exec static PANIC_TIMEOUT_SECS: AtomicI32Cell = AtomicI32Cell::new(0);
exec static PANICKING: AtomicBoolCell = AtomicBoolCell::new(false);
exec static PANIC_SINK_HOOK: OnceSlot<Option<&'static dyn PanicSinkHook>> = OnceSlot::new(None);

pub fn set_panic_sink_hook<H: PanicSinkHook + 'static>(h: &'static H) {
    PANIC_SINK_HOOK.set(Some(h as &'static dyn PanicSinkHook));
}

fn push_panic_sink(bytes: &[u8]) {
    if let Some(h) = PANIC_SINK_HOOK.get() {
        h.on_panic(bytes);
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn kernel_panic_halt(msg: &str) -> ! {
    crate::sysreg::disable_irqs();
    if PANICKING.swap(true) {
        loop {
            crate::sysreg::wfi();
        }
    }
    let me = crate::percpu::this_cpu();
    let mut ci: usize = 0;
    while ci < crate::percpu::MAX_CPUS
        invariant
            0 <= ci <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - ci,
    {
        if ci != me && crate::percpu::MPIDR[ci].load() != 0 {
            crate::gic::send_ipi(ci, crate::gic::IPI_CPU_STOP);
        }
        ci += 1;
    }
    let sp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSp, 0);
    let elr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadElrEl1, 0);
    let esr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadEsrEl1, 0);
    let far = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFarEl1, 0);
    let mut line = crate::console::KLine::new();
    line.push_str("Kernel panic - not syncing: CPU");
    line.push_dec_u64(me as u64);
    line.push_str(" ");
    line.push_str(msg);
    line.push_str(" elr=0x");
    line.push_hex_u64(elr);
    line.push_str(" esr=0x");
    line.push_hex_u64(esr);
    line.push_str(" far=0x");
    line.push_hex_u64(far);
    line.push_str(" sp=0x");
    line.push_hex_u64(sp);
    line.print_line();
    let plen = if line.len <= 512usize { line.len } else { 512usize };
    push_panic_sink(&line.buf[..plen]);

    let mut bt = crate::console::KLine::new();
    bt.push_str("avos-rust: panic bt=");
    let mut fp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFp, 0);
    let sp_end = sp.saturating_add(32768);
    let mut depth: usize = 0;
    while depth < 16 && fp >= sp && fp < sp_end && (fp & 7u64) == 0u64
        invariant
            0 <= depth <= 16,
            bt.spec_wf(),
        decreases 16usize - depth,
    {
        if fp > u64::MAX - 8u64 {
            break;
        }
        let next_fp = crate::sysreg::mmio_read64(fp);
        let lr = crate::sysreg::mmio_read64(fp + 8u64);
        if depth > 0 {
            bt.push_byte(b',');
        }
        bt.push_str("0x");
        bt.push_hex_u64(lr);
        if next_fp <= fp {
            break;
        }
        fp = next_fp;
        depth += 1;
    }
    bt.print_line();
    let bt_len = if bt.len <= 512usize { bt.len } else { 512usize };
    push_panic_sink(&bt.buf[..bt_len]);

    let tmo = PANIC_TIMEOUT_SECS.load();
    if tmo < 0 {
        crate::psci::system_reset();
    } else if tmo > 0 {
        let secs = if (tmo as u64) > 86400u64 { 86400u64 } else { tmo as u64 };
        let freq = crate::sysreg::read_cntfrq();
        let wait_ticks = secs.saturating_mul(if freq > 0 { freq } else { 62_500_000u64 });
        let t0 = crate::sysreg::read_cntvct();
        while crate::sysreg::read_cntvct().wrapping_sub(t0) < wait_ticks {
            crate::sysreg::spin_loop_hint();
        }
        crate::psci::system_reset();
    }
    loop {
        crate::sysreg::wfi();
    }
}

pub fn fatal_halt(msg: &str) -> ! {
    kernel_panic_halt(msg)
}

pub fn panic_no_zone() -> ! {
    fatal_halt("memory::init first")
}

/// Physical `[head, end)` span occupied by the booted kernel image from linker symbols.
fn kernel_image_bounds() -> (u64, u64) {
    (
        v2p(crate::sysreg::kernel_head_va()),
        v2p(crate::sysreg::kernel_end_va()),
    )
}

/// Read `dst.len()` bytes starting at linear-mapped virtual address `va` using
/// aligned 64-bit loads for the bulk body and 8-bit loads for unaligned head/tail.
pub fn read_virt_bytes(va: u64, dst: &mut [u8])
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let n = dst.len();
    let mut i: usize = 0;
    while i < n && ((va.wrapping_add(i as u64) & 7u64) != 0u64)
        invariant
            0 <= i <= n,
            dst@.len() == n,
        decreases n - i,
    {
        dst[i] = crate::sysreg::mmio_read8(va.wrapping_add(i as u64));
        i += 1;
    }
    while n - i >= 8
        invariant
            0 <= i <= n,
            dst@.len() == n,
        decreases n - i,
    {
        let w = crate::sysreg::mmio_read64(va.wrapping_add(i as u64));
        let wb = vfs::vops::u64_to_le(w);
        let mut k: usize = 0;
        while k < 8
            invariant
                0 <= i <= n,
                n - i >= 8,
                0 <= k <= 8,
                dst@.len() == n,
            decreases 8 - k,
        {
            dst[i + k] = wb[k];
            k += 1;
        }
        i += 8;
    }
    while i < n
        invariant
            0 <= i <= n,
            dst@.len() == n,
        decreases n - i,
    {
        dst[i] = crate::sysreg::mmio_read8(va.wrapping_add(i as u64));
        i += 1;
    }
}

/// Read `dst.len()` bytes starting at linear-mapped physical address `pa`.
pub fn read_phys_bytes(pa: u64, dst: &mut [u8])
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    read_virt_bytes(p2v(pa), dst);
}

#[cfg_attr(not(verus_keep_ghost), cold, inline(never))]
fn fatal_nonlin_free(addr: u64, order: usize) -> ! {
    let mut line = crate::console::KLine::new();
    line.push_str("free_pages bad addr=");
    line.push_hex_u64(addr);
    line.push_str(" order=");
    line.push_dec_u64(order as u64);
    line.push_str(" syscall=");
    line.push_dec_u64(current_nr() as u64);
    line.push_str(" bt=");
    let sp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSp, 0);
    let mut fp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFp, 0);
    let sp_end = sp.saturating_add(32768);
    let mut depth: usize = 0;
    while depth < 8 && fp >= sp && fp < sp_end && (fp & 7u64) == 0u64
        invariant
            0 <= depth <= 8,
            line.spec_wf(),
        decreases 8usize - depth,
    {
        if fp > u64::MAX - 8u64 {
            break;
        }
        let next_fp = crate::sysreg::mmio_read64(fp);
        let lr = crate::sysreg::mmio_read64(fp + 8u64);
        if depth > 0 {
            line.push_byte(b',');
        }
        line.push_hex_u64(lr);
        if next_fp <= fp {
            break;
        }
        fp = next_fp;
        depth += 1;
    }
    line.print_line();
    fatal_halt("free_pages: not a linear-map address")
}

fn free_va_slice_locked(z: &mut Zone, vas: &[u64])
    requires
        old(z).spec_wf(),
    ensures
        final(z).spec_wf(),
{
    let n = vas.len();
    let mut i: usize = 0;
    while i < n
        invariant
            n == vas@.len(),
            0 <= i <= n,
            z.spec_wf(),
        decreases n - i,
    {
        match z.pfn_of_va(vas[i] as usize) {
            Some(pfn) => z.free_pages(pfn, 0),
            None => fatal_nonlin_free(vas[i], 0),
        }
        i += 1;
    }
}

#[verifier::exec_allows_no_decreases_clause]
pub fn drain_all_pcp() {
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant
            0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        let mut slab_buf = [0usize; mm::slab::SLAB_MAG_CAP];
        let mut ci: usize = 0;
        while ci < mm::slab::SLAB_NUM_CLASSES
            invariant
                0 <= ci <= mm::slab::SLAB_NUM_CLASSES,
                c < crate::percpu::MAX_CPUS,
            decreases mm::slab::SLAB_NUM_CLASSES - ci,
        {
            let mut empty = false;
            while !empty
                invariant
                    ci < mm::slab::SLAB_NUM_CLASSES,
                    c < crate::percpu::MAX_CPUS,
            {
                let mut mg = PCP_SLABS.on(c).lock_irqsave_inv();
                let n = mg.borrow_mut().pop_batch(ci, &mut slab_buf[..], mm::slab::SLAB_MAG_CAP);
                mg.unlock();
                if n == 0 {
                    empty = true;
                } else {
                    let mut st = lock_alloc_inv();
                    {
                        let s = st.borrow_mut();
                        match &mut s.zone {
                            Some(z) => {
                                let mut i: usize = 0;
                                while i < n
                                    invariant
                                        0 <= i <= n <= mm::slab::SLAB_MAG_CAP,
                                        z.spec_wf(),
                                        s.km.spec_wf(),
                                    decreases n - i,
                                {
                                    let _ = s.km.kfree(z, addr_to_ptr(slab_buf[i]));
                                    i += 1;
                                }
                                note_zone_free(z.nr_free());
                            }
                            None => {}
                        }
                    }
                    st.unlock();
                }
            }
            ci += 1;
        }
        c += 1;
    }

    let mut page_buf = [0u64; PCP_MAG_CAP];
    let mut pc: usize = 0;
    while pc < crate::percpu::MAX_CPUS
        invariant
            0 <= pc <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - pc,
    {
        let mut pg = PCP_PAGES.on(pc).lock_irqsave_inv();
        let n = pg.borrow_mut().pop_batch(&mut page_buf[..], PCP_MAG_CAP);
        PCP_PAGES_LEN.on(pc).store_relaxed(pg.borrow().len());
        pg.unlock();
        if n > 0 {
            let mut st = lock_alloc_inv();
            {
                let s = st.borrow_mut();
                match &mut s.zone {
                    Some(z) => {
                        free_va_slice_locked(z, &page_buf[..n]);
                        note_zone_free(z.nr_free());
                    }
                    None => {}
                }
            }
            st.unlock();
        }
        pc += 1;
    }
}

/// The syscall this CPU last dispatched, for the allocator's failure report.
pub fn current_nr() -> u32 {
    LAST_NR.this().load()
}

/// Describe RAM, reserve what is in use, build the buddy, arm kmalloc.
pub fn init(m: &crate::Machine, dtb: u64, dtb_size: u64, initrd: Option<(u64, u64)>) -> MemInfo {
    let mut mb = Memblock::new();
    let _ = mb.memory.add(m.ram_base, m.ram_size);
    // QEMU's boot stub lives in the first 2 MiB; leave that window alone.
    let _ = mb.reserved.add(m.ram_base, MEM_BOOT_STUB_RESERVE);
    let (head, end) = kernel_image_bounds();
    if end >= head {
        let _ = mb.reserved.add(head, end - head);
    }
    let _ = mb.reserved.add(dtb, dtb_size);
    if let Some((s, e)) = initrd {
        if e >= s {
            let _ = mb.reserved.add(s, e - s);
        }
    }
    let reserved_before_meta: u64 = mb.reserved.total();

    let nr_pages = nr_pages_for_ram(m.ram_size);
    if nr_pages > usize::MAX / 8 {
        fatal_halt("memory::init: RAM too large for metadata");
    }
    let meta_bytes = Zone::metadata_bytes(nr_pages);
    let meta = match mb.alloc(meta_bytes as u64, PAGE_SIZE as u64) {
        Some(a) => a,
        None => fatal_halt("room for page metadata"),
    };

    let base_pfn = pfn_of(m.ram_base);
    let ram_va_u64 = p2v(m.ram_base);
    let meta_va_u64 = p2v(meta);
    if ram_va_u64 > usize::MAX as u64 || meta_va_u64 > usize::MAX as u64 {
        fatal_halt("memory::init: RAM VA out of range");
    }
    proof {
        mm::pgtable::lemma_pgtable_constants();
    }
    let ram_va = ram_va_u64 as usize;
    if base_pfn > usize::MAX - nr_pages || nr_pages > (usize::MAX - ram_va) / MEM_PAGE_SIZE {
        fatal_halt("memory::init: zone range overflow");
    }
    proof {
        assert((ram_va as int) + (nr_pages as int) * (PAGE_SIZE as int) <= usize::MAX as int)
            by (nonlinear_arith)
            requires
                PAGE_SIZE == MEM_PAGE_SIZE,
                MEM_PAGE_SIZE == 4096usize,
                ram_va <= usize::MAX,
                (nr_pages as int) <= ((usize::MAX as int) - (ram_va as int)) / (MEM_PAGE_SIZE as int);
    }
    let meta_ptr = addr_to_ptr(meta_va_u64 as usize) as *mut Page;
    // SAFETY: memblock says these frames are free; they are identity/linear mapped.
    let mut zone = unsafe { Zone::new(base_pfn, nr_pages, meta_ptr, ram_va) };
    let mut it = mb.free_regions();
    while let Some(gap) = it.next_region()
        invariant
            it.spec_mb() == &mb,
            it.spec_wf(),
            it.spec_mi() <= mb.spec_memory_count(),
            zone.spec_wf(),
        decreases mb.spec_memory_count() - it.spec_mi(), u64::MAX - it.spec_cursor(),
    {
        zone.free_range(pfn_of(gap.base), (gap.size as usize) / MEM_PAGE_SIZE);
    }
    let free_pages = zone.nr_free();
    note_zone_free(free_pages);
    ZONE_BASE_PFN.store(base_pfn);
    ZONE_NR_PAGES.store(nr_pages);
    ZONE_VA_BASE.store(ram_va);

    {
        let mut st = lock_alloc_inv();
        st.borrow_mut().zone = Some(zone);
        st.unlock();
    }

    let mi = make_mem_info(m.ram_size, free_pages, meta_bytes, reserved_before_meta);
    TOTAL_KB.store(mi.total_kb);
    reserve_init(mi.total_kb);
    mi
}

// ---- large blocks kept for when memory is in pieces ---------------------------------
//
// The kernel heap is the linear map, so an allocation of several pages needs
// them contiguous, and a `Vec` that cannot grow panics the kernel. Linux maps
// scattered pages for such buffers (kvmalloc()). Here a few 1 MiB blocks are
// set aside at boot, and used only after reclaim failed to make room.

const RESERVE_REGIONS: usize = 4;
const RESERVE_REGION_ORDER: usize = 10;
const RESERVE_REGION_BYTES: usize = 4_194_304;
const RESERVE_BLOCK_BYTES: usize = 1_048_576;

exec static RESERVE_BASE: [AtomicUsizeCell; RESERVE_REGIONS] = [
    AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0), AtomicUsizeCell::new(0),
];
/// One bit per 1 MiB block, set while it is in use.
exec static RESERVE_USED: AtomicU32Cell = AtomicU32Cell::new(0);
/// Allocations the reserve served since boot.
pub exec static RESERVE_HITS: AtomicU32Cell = AtomicU32Cell::new(0);

/// The block that `addr` starts, in a region at `base`.
fn reserve_slot(region: usize, base: usize, addr: usize) -> (slot: Option<u32>)
    ensures
        slot matches Some(s) ==> region < RESERVE_REGIONS && base != 0 && s < 16
            && s / 4 == region && addr == base + (s % 4) * RESERVE_BLOCK_BYTES,
        region < RESERVE_REGIONS && base != 0 && addr == base ==> slot == Some((region * 4) as u32),
{
    if region >= RESERVE_REGIONS || base == 0 || addr < base || addr - base >= RESERVE_REGION_BYTES {
        return None;
    }
    let off = addr - base;
    if off % RESERVE_BLOCK_BYTES != 0 {
        return None;
    }
    let k = off / RESERVE_BLOCK_BYTES;
    assert(k < 4 && off == k * RESERVE_BLOCK_BYTES);
    let slot = (region * 4 + k) as u32;
    assert(slot / 4 == region && slot % 4 == k);
    Some(slot)
}

fn reserve_init(total_kb: usize) {
    let want: usize = if total_kb >= 2_000_000 { RESERVE_REGIONS } else if total_kb >= 500_000 { 1 } else { 0 };
    let mut r: usize = 0;
    while r < want
        invariant
            want <= RESERVE_REGIONS,
        decreases want - r,
    {
        if let Some(va) = zone_alloc_order_va(RESERVE_REGION_ORDER) {
            RESERVE_BASE[r].store(va as usize);
        }
        r += 1;
    }
}

fn reserve_alloc(size: usize) -> (addr: Option<usize>)
    ensures
        addr matches Some(a) ==> a != 0 && size <= RESERVE_BLOCK_BYTES,
{
    if size > RESERVE_BLOCK_BYTES {
        return None;
    }
    let mut s: u32 = 0;
    while s < 16
        invariant
            size <= RESERVE_BLOCK_BYTES,
        decreases 16 - s,
    {
        let base = RESERVE_BASE[(s / 4) as usize].load();
        let bit = 1u32 << s;
        if base != 0 && (RESERVE_USED.load() & bit) == 0 && (RESERVE_USED.fetch_or(bit) & bit) == 0 {
            if RESERVE_HITS.fetch_add(1) == 0 {
                let mut line = crate::console::KLine::new();
                line.push_str("kmalloc: no contiguous memory, using the boot reserve (first: ");
                line.push_dec_u64(size as u64);
                line.push_str(" bytes)");
                line.print_line();
            }
            return base.checked_add((s % 4) as usize * RESERVE_BLOCK_BYTES);
        }
        s += 1;
    }
    None
}

/// Whether `addr` was a block of the reserve, now free again.
fn reserve_free(addr: usize) -> (freed: bool)
    ensures
        addr == 0 ==> !freed,
{
    let mut r: usize = 0;
    while r < RESERVE_REGIONS
        decreases RESERVE_REGIONS - r,
    {
        if let Some(s) = reserve_slot(r, RESERVE_BASE[r].load(), addr) {
            let _ = RESERVE_USED.fetch_and(!(1u32 << s));
            return true;
        }
        r += 1;
    }
    false
}

pub fn total_kb() -> usize {
    TOTAL_KB.load()
}

pub fn meminfo_split() -> (usize, usize, usize) {
    let st = lock_alloc_inv();
    let (z_free, slab_meta_b, slab_buf_b) = {
        let s = st.borrow();
        let zf = match &s.zone {
            Some(z) => z.nr_free(),
            None => 0,
        };
        let total_b = s.km.slab_bytes() as u64;
        let meta_b = s.km.slab_meta_bytes() as u64;
        (zf, meta_b, total_b.saturating_sub(meta_b))
    };
    st.unlock();

    let mut pcp_free: usize = 0;
    let mut c: usize = 0;
    while c < crate::percpu::MAX_CPUS
        invariant
            0 <= c <= crate::percpu::MAX_CPUS,
        decreases crate::percpu::MAX_CPUS - c,
    {
        pcp_free = pcp_free.saturating_add(PCP_PAGES_LEN.on(c).load_relaxed());
        c += 1;
    }
    (
        pages_to_kb(z_free.saturating_add(pcp_free)),
        bytes_to_kb(slab_meta_b),
        bytes_to_kb(slab_buf_b),
    )
}

pub fn meminfo() -> (usize, usize) {
    let (free_kb, meta_kb, buf_kb) = meminfo_split();
    (free_kb, meta_kb.saturating_add(buf_kb))
}

pub use alloc_pages as try_alloc_pages;

fn zone_alloc_order_va(order: usize) -> Option<u64> {
    let mut st = lock_alloc_inv();
    let res = {
        let s = st.borrow_mut();
        match &mut s.zone {
            Some(z) => {
                let va = match z.alloc_pages(order) {
                    Some(pfn) => Some(z.va(pfn) as u64),
                    None => None,
                };
                note_zone_free(z.nr_free());
                va
            }
            None => None,
        }
    };
    st.unlock();
    res
}

/// Whole pages, fallible: 2^order frames, identity/linear-mapped address.
/// Uses per-CPU page magazine on order 0 and invokes direct reclaim + compaction before returning `None`.
pub fn alloc_pages(order: usize) -> Option<u64> {
    let sh: u64 = if order < 10 { order as u64 } else { 10u64 };
    if order == 0 {
        let irq = crate::sysreg::irq_save();
        let mut mg = PCP_PAGES.this().lock_raw_inv();
        let pop_res = mg.borrow_mut().pop();
        if pop_res.is_some() {
            PCP_PAGES_LEN.this().store_relaxed(mg.borrow().len());
        }
        mg.unlock();
        crate::sysreg::irq_restore(irq);
        if let Some(va) = pop_res {
            let _ = PGALLOC_COUNT.this().fetch_add_relaxed(1);
            return Some(va);
        }
        let mut batch = [0u64; PCP_MAG_BATCH];
        let mut got: usize = 0;
        {
            let mut st = lock_alloc_inv();
            {
                let s = st.borrow_mut();
                match &mut s.zone {
                    Some(z) => {
                        while got < PCP_MAG_BATCH
                            invariant
                                0 <= got <= PCP_MAG_BATCH,
                                z.spec_wf(),
                            decreases PCP_MAG_BATCH - got,
                        {
                            match z.alloc_pages(0) {
                                Some(pfn) => {
                                    batch[got] = z.va(pfn) as u64;
                                    got += 1;
                                }
                                None => break,
                            }
                        }
                        note_zone_free(z.nr_free());
                    }
                    None => {}
                }
            }
            st.unlock();
        }
        if got > 0 {
            let ret = batch[0];
            let mut overflow_idx = got;
            if got > 1 {
                let irq = crate::sysreg::irq_save();
                let mut mag = PCP_PAGES.this().lock_raw_inv();
                let pushed = mag.borrow_mut().push_batch(&batch[1..got], got - 1);
                PCP_PAGES_LEN.this().store_relaxed(mag.borrow().len());
                mag.unlock();
                crate::sysreg::irq_restore(irq);
                overflow_idx = 1 + pushed;
            }
            if overflow_idx < got {
                let mut st = lock_alloc_inv();
                {
                    let s = st.borrow_mut();
                    match &mut s.zone {
                        Some(z) => {
                            free_va_slice_locked(z, &batch[overflow_idx..got]);
                            note_zone_free(z.nr_free());
                        }
                        None => {}
                    }
                }
                st.unlock();
            }
            let _ = PGALLOC_COUNT.this().fetch_add_relaxed(1);
            return Some(ret);
        }
    } else if let Some(va) = zone_alloc_order_va(order) {
        let _ = PGALLOC_COUNT.this().fetch_add_relaxed(1u64 << sh);
        return Some(va);
    }

    drain_all_pcp();
    if let Some(va) = zone_alloc_order_va(order) {
        let _ = PGALLOC_COUNT.this().fetch_add_relaxed(1u64 << sh);
        return Some(va);
    }

    if order <= 10
        && !crate::sysreg::irqs_disabled()
        && !sync::hooks::in_atomic()
        && !RECLAIM_ACTIVE.this().swap(true)
    {
        let need = 1usize << order;
        if invoke_reclaim_hook(need) > 0 {
            drain_all_pcp();
            if let Some(va) = zone_alloc_order_va(order) {
                RECLAIM_ACTIVE.this().store(false);
                let _ = PGALLOC_COUNT.this().fetch_add(need as u64);
                return Some(va);
            }
        }
        let _ = invoke_compact_hook();
        drain_all_pcp();
        if let Some(va) = zone_alloc_order_va(order) {
            RECLAIM_ACTIVE.this().store(false);
            let _ = PGALLOC_COUNT.this().fetch_add_relaxed(need as u64);
            return Some(va);
        }
        RECLAIM_ACTIVE.this().store(false);
    }
    None
}

pub fn free_pages(addr: u64, order: usize) {
    let sh: u64 = if order < 10 { order as u64 } else { 10u64 };
    let _ = PGFREE_COUNT.this().fetch_add_relaxed(1u64 << sh);
    if order == 0 && addr >= LINEAR && (addr & 0xfff) == 0 {
        let irq = crate::sysreg::irq_save();
        let mut mag = PCP_PAGES.this().lock_raw_inv();
        if !mag.borrow().is_full() && mag.borrow_mut().push(addr) {
            PCP_PAGES_LEN.this().store_relaxed(mag.borrow().len());
            mag.unlock();
            crate::sysreg::irq_restore(irq);
            return;
        }
        let mut batch = [0u64; PCP_MAG_BATCH];
        let drained = mag.borrow_mut().pop_batch(&mut batch[..], PCP_MAG_BATCH);
        let _ = mag.borrow_mut().push(addr);
        PCP_PAGES_LEN.this().store_relaxed(mag.borrow().len());
        mag.unlock();
        crate::sysreg::irq_restore(irq);
        if drained > 0 {
            let mut st = lock_alloc_inv();
            {
                let s = st.borrow_mut();
                match &mut s.zone {
                    Some(z) => {
                        free_va_slice_locked(z, &batch[..drained]);
                        note_zone_free(z.nr_free());
                    }
                    None => {}
                }
            }
            st.unlock();
            return;
        }
    }
    let mut st = lock_alloc_inv();
    {
        let s = st.borrow_mut();
        match &mut s.zone {
            Some(z) => {
                match z.pfn_of_va(addr as usize) {
                    Some(pfn) => z.free_pages(pfn, order),
                    None => fatal_nonlin_free(addr, order),
                }
                note_zone_free(z.nr_free());
            }
            None => fatal_halt("memory::init first"),
        }
    }
    st.unlock();
}

/// Batch-free `order == 0` pages into the per-CPU page magazine under a single IRQ/lock
/// window, draining to `Zone` only when the magazine fills.
pub fn free_pages_batch_order0(addrs: &[u64]) {
    let n = addrs.len();
    if n == 0 {
        return;
    }
    let _ = PGFREE_COUNT.this().fetch_add_relaxed(n as u64);
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n == addrs@.len(),
        decreases n - i,
    {
        let _start_i = i;
        let mut batch = [0u64; PCP_MAG_BATCH];
        let mut drained: usize = 0;
        let mut nonlin: u64 = 0;
        let mut has_nonlin = false;
        {
            let irq = crate::sysreg::irq_save();
            let mut mag = PCP_PAGES.this().lock_raw_inv();
            while i < n
                invariant
                    _start_i < n,
                    _start_i <= i <= n == addrs@.len(),
                    mag@.spec_wf(),
                ensures
                    _start_i < i <= n,
                decreases n - i,
            {
                let addr = addrs[i];
                i += 1;
                if addr >= LINEAR && (addr & 0xfff) == 0 {
                    if !mag.borrow().is_full() && mag.borrow_mut().push(addr) {
                        continue;
                    }
                    drained = mag.borrow_mut().pop_batch(&mut batch[..], PCP_MAG_BATCH);
                    let _ = mag.borrow_mut().push(addr);
                    break;
                } else {
                    nonlin = addr;
                    has_nonlin = true;
                    break;
                }
            }
            PCP_PAGES_LEN.this().store_relaxed(mag.borrow().len());
            mag.unlock();
            crate::sysreg::irq_restore(irq);
        }
        if drained > PCP_MAG_BATCH {
            drained = PCP_MAG_BATCH;
        }
        if drained > 0 || has_nonlin {
            let mut st = lock_alloc_inv();
            {
                let s = st.borrow_mut();
                match &mut s.zone {
                    Some(z) => {
                        if drained > 0 {
                            free_va_slice_locked(z, &batch[..drained]);
                        }
                        if has_nonlin {
                            match z.pfn_of_va(nonlin as usize) {
                                Some(pfn) => z.free_pages(pfn, 0),
                                None => fatal_nonlin_free(nonlin, 0),
                            }
                        }
                        note_zone_free(z.nr_free());
                    }
                    None => fatal_halt("memory::init first"),
                }
            }
            st.unlock();
        }
    }
}

fn try_kmalloc_only(size: usize) -> Option<*mut u8> {
    let mut st = lock_alloc_inv();
    let res = {
        let s = st.borrow_mut();
        match &mut s.zone {
            Some(z) => {
                let p = s.km.kmalloc(z, size);
                note_zone_free(z.nr_free());
                p
            }
            None => None,
        }
    };
    st.unlock();
    res
}

pub fn global_alloc_bytes(orig_size: usize, align: usize) -> *mut u8 {
    let size = align_kmalloc_size(orig_size, align);
    let slab_ci = match mm::slab::class_index(size) {
        Some(ci) if ci < 12 => Some(ci),
        _ => None,
    };
    if let Some(ci) = slab_ci {
        let irq = crate::sysreg::irq_save();
        let mut mag = PCP_SLABS.this().lock_raw_inv();
        let pop = mag.borrow_mut().pop(ci);
        mag.unlock();
        crate::sysreg::irq_restore(irq);
        if let Some(addr) = pop {
            return addr_to_ptr(addr);
        }
    }

    let mut refill = [0usize; SLAB_MAG_BATCH - 1];
    let mut rcnt: usize = 0;
    let mut has_zone = false;
    let mut p_opt: Option<*mut u8> = None;
    let want_refill: usize = match slab_ci {
        Some(ci) if ci == 11 => 63usize,
        Some(ci) if ci >= 7 => 31usize,
        Some(_) => SLAB_MAG_BATCH - 1,
        None => 0usize,
    };
    {
        let mut st = lock_alloc_inv();
        {
            let s = st.borrow_mut();
            match &mut s.zone {
                Some(z) => {
                    has_zone = true;
                    let ptr = s.km.kmalloc(z, size);
                    if ptr.is_some() && want_refill > 0 {
                        let mut k: usize = 0;
                        while k < want_refill
                            invariant
                                0 <= k <= want_refill <= SLAB_MAG_BATCH - 1,
                                0 <= rcnt <= k,
                                z.spec_wf(),
                                s.km.spec_wf(),
                            decreases want_refill - k,
                        {
                            match s.km.kmalloc(z, size) {
                                Some(extra) => {
                                    refill[rcnt] = extra as usize;
                                    rcnt += 1;
                                }
                                None => break,
                            }
                            k += 1;
                        }
                    }
                    note_zone_free(z.nr_free());
                    p_opt = ptr;
                }
                None => {}
            }
        }
        st.unlock();
    }
    if !has_zone {
        return addr_to_ptr(0);
    }
    if let Some(p) = p_opt {
        if let Some(ci) = slab_ci {
            if rcnt > 0 {
                let mut left = rcnt;
                {
                    let irq = crate::sysreg::irq_save();
                    let mut mag = PCP_SLABS.this().lock_raw_inv();
                    {
                        let m = mag.borrow_mut();
                        let mut i: usize = 0;
                        while i < rcnt
                            invariant
                                0 <= i <= rcnt < SLAB_MAG_BATCH,
                                left <= rcnt,
                                ci < 12usize,
                                m.spec_wf(),
                            decreases rcnt - i,
                        {
                            if !m.push(ci, refill[i]) {
                                left = i;
                                break;
                            }
                            i += 1;
                        }
                    }
                    mag.unlock();
                    crate::sysreg::irq_restore(irq);
                }
                if left < rcnt {
                    let mut st = lock_alloc_inv();
                    {
                        let s = st.borrow_mut();
                        match &mut s.zone {
                            Some(z) => {
                                let mut i = left;
                                while i < rcnt
                                    invariant
                                        left <= i <= rcnt < SLAB_MAG_BATCH,
                                        z.spec_wf(),
                                        s.km.spec_wf(),
                                    decreases rcnt - i,
                                {
                                    let _ = s.km.kfree(z, addr_to_ptr(refill[i]));
                                    i += 1;
                                }
                                note_zone_free(z.nr_free());
                            }
                            None => {}
                        }
                    }
                    st.unlock();
                }
            }
        }
        return p;
    }

    drain_all_pcp();
    if let Some(p) = try_kmalloc_only(size) {
        return p;
    }

    if size <= (PAGE_SIZE << 10)
        && !crate::sysreg::irqs_disabled()
        && !sync::hooks::in_atomic()
        && !RECLAIM_ACTIVE.this().swap(true)
    {
        let need_pages = size.saturating_add(4095usize) >> 12usize;
        let scaled = need_pages.saturating_mul(8);
        let reclaim_target = if scaled > 4096usize {
            4096usize
        } else if scaled > 64usize {
            scaled
        } else {
            64usize
        };
        if invoke_reclaim_hook(reclaim_target) > 0 {
            drain_all_pcp();
        }
        if let Some(p) = try_kmalloc_only(size) {
            RECLAIM_ACTIVE.this().store(false);
            return p;
        }
        let _ = invoke_compact_hook();
        drain_all_pcp();
        if let Some(p) = try_kmalloc_only(size) {
            RECLAIM_ACTIVE.this().store(false);
            return p;
        }
        if invoke_reclaim_hook(4096) > 0 {
            drain_all_pcp();
        }
        let retry = try_kmalloc_only(size);
        RECLAIM_ACTIVE.this().store(false);
        if let Some(p) = retry {
            return p;
        }
    }

    if size > PAGE_SIZE {
        if let Some(addr) = reserve_alloc(size) {
            return addr_to_ptr(addr);
        }
    }

    let (free_kb, slab_kb) = meminfo();
    let mut line = crate::console::KLine::new();
    line.push_str("kmalloc: ");
    line.push_dec_u64(orig_size as u64);
    line.push_str(" bytes (align ");
    line.push_dec_u64(align as u64);
    line.push_str(") failed, syscall ");
    line.push_dec_u64(current_nr() as u64);
    line.push_str(" (free ");
    line.push_dec_u64(free_kb as u64);
    line.push_str(" kB, slab ");
    line.push_dec_u64(slab_kb as u64);
    line.push_str(" kB) bt=");
    let sp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSp, 0);
    let mut fp = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadFp, 0);
    let sp_end = sp.saturating_add(32768);
    let mut depth: usize = 0;
    while depth < 8 && fp >= sp && fp < sp_end && (fp & 7u64) == 0u64
        invariant
            0 <= depth <= 8,
            line.spec_wf(),
        decreases 8usize - depth,
    {
        if fp > u64::MAX - 8u64 {
            break;
        }
        let next_fp = crate::sysreg::mmio_read64(fp);
        let lr = crate::sysreg::mmio_read64(fp + 8u64);
        if depth > 0 {
            line.push_byte(b',');
        }
        line.push_hex_u64(lr);
        if next_fp <= fp {
            break;
        }
        fp = next_fp;
        depth += 1;
    }
    line.print_line();
    addr_to_ptr(0)
}

pub fn global_dealloc_bytes(ptr: *mut u8, orig_size: usize, align: usize) {
    let size = align_kmalloc_size(orig_size, align);
    let slab_ci = match mm::slab::class_index(size) {
        Some(ci) if ci < 12 => Some(ci),
        _ => None,
    };
    if let Some(ci) = slab_ci {
        let cap_c: usize = if ci >= 7 {
            64usize
        } else {
            mm::slab::SLAB_MAG_CAP
        };
        let drain_c: usize = if ci >= 7 {
            32usize
        } else {
            SLAB_MAG_BATCH
        };
        let irq = crate::sysreg::irq_save();
        let mut mag = PCP_SLABS.this().lock_raw_inv();
        let pushed_directly = if mag.borrow().class_len(ci) < cap_c {
            mag.borrow_mut().push(ci, ptr as usize)
        } else {
            false
        };
        if pushed_directly {
            mag.unlock();
            crate::sysreg::irq_restore(irq);
            return;
        }
        let mut batch = [0usize; SLAB_MAG_BATCH];
        let drained = mag.borrow_mut().pop_batch(ci, &mut batch[..], drain_c);
        let _ = mag.borrow_mut().push(ci, ptr as usize);
        mag.unlock();
        crate::sysreg::irq_restore(irq);
        if drained > 0 {
            let mut st = lock_alloc_inv();
            {
                let s = st.borrow_mut();
                match &mut s.zone {
                    Some(z) => {
                        let mut i: usize = 0;
                        while i < drained
                            invariant
                                0 <= i <= drained <= SLAB_MAG_BATCH,
                                z.spec_wf(),
                                s.km.spec_wf(),
                            decreases drained - i,
                        {
                            let _ = s.km.kfree(z, addr_to_ptr(batch[i]));
                            i += 1;
                        }
                        note_zone_free(z.nr_free());
                    }
                    None => {}
                }
            }
            st.unlock();
            return;
        }
    }
    if size > PAGE_SIZE && reserve_free(ptr as usize) {
        return;
    }
    let mut st = lock_alloc_inv();
    {
        let s = st.borrow_mut();
        match &mut s.zone {
            Some(z) => {
                let _ = s.km.kfree(z, ptr);
                note_zone_free(z.nr_free());
            }
            None => {}
        }
    }
    st.unlock();
}

#[cfg(not(verus_keep_ghost))]
unsafe impl GlobalAlloc for Global {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        global_alloc_bytes(layout.size(), layout.align())
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        global_dealloc_bytes(ptr, layout.size(), layout.align())
    }
}

fn stress_rng(rng: &mut u64) -> u64 {
    let mut x = *rng;
    x = x ^ (x >> 12);
    x = x ^ (x << 25);
    x = x ^ (x >> 27);
    *rng = x;
    x.wrapping_mul(0x2545_f491_4f6c_dd1du64)
}

/// The stress loop the milestone asks for: random allocation and freeing
/// through `alloc`, every object patterned and checked on free, then the
/// accounting must return to where it started.
pub fn stress(rounds: u32) -> Result<(usize, usize), &'static str> {
    drain_all_pcp();
    let (free0, _) = meminfo();
    let mut rng: u64 = 0x9e37_79b9_7f4a_7c15u64;
    let mut allocs: usize = 0;
    let mut peak: usize = 0;
    {
        let mut live: alloc::vec::Vec<(alloc::vec::Vec<u8>, u8)> = alloc::vec::Vec::new();
        let mut live_bytes: usize = 0;
        let mut step: u32 = 0;
        while step < rounds
            invariant
                0 <= step <= rounds,
                live@.len() <= 400usize,
            decreases rounds - step,
        {
            let r0 = stress_rng(&mut rng);
            let len = live.len();
            if len == 0 || (r0 % 3 != 0 && len < 400) {
                let r1 = stress_rng(&mut rng);
                let r2 = stress_rng(&mut rng);
                let size: usize = match r1 % 8 {
                    0 => 1 + (r2 % 16) as usize,
                    1 | 2 | 3 | 4 | 5 => 1 + (r2 % 4096) as usize,
                    6 => 4097 + (r2 % 16384) as usize,
                    _ => 20_000 + (r2 % 200_000) as usize,
                };
                let tag = ((step % 250) as u8) + 1;
                let mut v: alloc::vec::Vec<u8> = alloc::vec::Vec::with_capacity(size);
                let mut k: usize = 0;
                while k < size
                    invariant
                        0 <= k <= size,
                        v@.len() == k,
                    decreases size - k,
                {
                    v.push(tag);
                    k += 1;
                }
                live.push((v, tag));
                live_bytes = live_bytes.saturating_add(size);
                allocs = allocs.saturating_add(1);
                if live_bytes > peak {
                    peak = live_bytes;
                }
            } else {
                let r1 = stress_rng(&mut rng);
                let idx = (r1 % (len as u64)) as usize;
                let (v, tag) = live.remove(idx);
                let vlen = v.len();
                let mut k: usize = 0;
                while k < vlen
                    invariant
                        vlen == v@.len(),
                        0 <= k <= vlen,
                    decreases vlen - k,
                {
                    if v[k] != tag {
                        return Err("object corrupted while live");
                    }
                    k += 1;
                }
                live_bytes = live_bytes.saturating_sub(vlen);
            }
            step += 1;
        }
    }
    drain_all_pcp();
    let (free1, slab1) = meminfo();
    if free1 != free0 || slab1 != 0 {
        return Err("memory not returned after the stress loop");
    }
    Ok((allocs, peak))
}

} // verus!

// SAFETY: `Zone` and `Kmalloc` hold raw pointers into memory only they manage;
// the spinlock serialises all access.
unsafe impl Send for AllocState {}

#[macro_export]
macro_rules! __arch_with_zone {
    (|$z:ident| $body:expr) => {{
        let mut __g = $crate::memory::lock_alloc_inv();
        let __r = {
            let __st = __g.borrow_mut();
            match &mut __st.zone {
                Some($z) => {
                    let __res = $body;
                    let __nf = $z.nr_free();
                    $crate::memory::note_zone_free(__nf);
                    __res
                }
                None => $crate::memory::panic_no_zone(),
            }
        };
        __g.unlock();
        __r
    }};
}
pub use crate::__arch_with_zone as with_zone;
