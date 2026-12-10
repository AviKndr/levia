// SPDX-License-Identifier: Apache-2.0
//! The first instructions. Compare arch/arm64/kernel/head.S: the 64-byte
//! Image header the bootloader parses, then everything C cannot do -- a
//! stack, zeroed BSS -- before the first call into Rust.
//!
//! Requirements at entry, from the arm64 boot protocol: MMU off, D-cache off,
//! x0 = physical address of the device tree, and EL1 or EL2. Both QEMU
//! paths avos boots enter at EL1; the EL2 branch exists so a firmware that
//! does otherwise gets a defined drop rather than a mystery.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

verus! {

// ARM64 Linux Image header constants matching `_head`.
#[allow(dead_code)]
pub const ARM64_IMAGE_HEADER_SIZE: usize = 64;
#[allow(dead_code)]
pub const ARM64_TEXT_OFFSET: u64 = 0x20_0000;
#[allow(dead_code)]
pub const ARM64_FLAG_4K_PAGES: u64 = 1u64 << 1;
#[allow(dead_code)]
pub const ARM64_FLAG_16K_PAGES: u64 = 2u64 << 1;
#[allow(dead_code)]
pub const ARM64_FLAG_PHYS_RELOCATABLE: u64 = 1u64 << 3;
#[allow(dead_code)]
pub const ARM64_IMAGE_FLAGS: u64 = ARM64_FLAG_4K_PAGES | ARM64_FLAG_PHYS_RELOCATABLE;
#[allow(dead_code)]
pub const ARM64_IMAGE_MAGIC: u32 = 0x644d_5241; // "ARM\x64"

// PE/COFF + PE32+ header constants matching `.Lpe_header`, `.Loptional_header`, `.Lsection_table`.
#[allow(dead_code)]
pub const PE_NT_SIGNATURE: u32 = 0x0000_4550; // "PE\0\0"
#[allow(dead_code)]
pub const IMAGE_FILE_MACHINE_ARM64: u16 = 0xaa64;
#[allow(dead_code)]
pub const PE_NUM_SECTIONS: u16 = 2;
#[allow(dead_code)]
pub const PE_COFF_FILE_HDR_SIZE: usize = 24;
#[allow(dead_code)]
pub const PE32PLUS_OPT_HDR_SIZE: usize = 160;
#[allow(dead_code)]
pub const PE_SECTION_ENTRY_SIZE: usize = 40;
#[allow(dead_code)]
pub const IMAGE_FILE_EXECUTABLE_IMAGE: u16 = 0x0002;
#[allow(dead_code)]
pub const IMAGE_FILE_LINE_NUMS_STRIPPED: u16 = 0x0004;
#[allow(dead_code)]
pub const IMAGE_FILE_DEBUG_STRIPPED: u16 = 0x0200;
#[allow(dead_code)]
pub const PE_CHARACTERISTICS: u16 =
    IMAGE_FILE_EXECUTABLE_IMAGE | IMAGE_FILE_LINE_NUMS_STRIPPED | IMAGE_FILE_DEBUG_STRIPPED;
#[allow(dead_code)]
pub const IMAGE_NT_OPTIONAL_HDR64_MAGIC: u16 = 0x020b;
#[allow(dead_code)]
pub const PE_SECTION_ALIGNMENT: u32 = 0x1000;
#[allow(dead_code)]
pub const PE_FILE_ALIGNMENT: u32 = 0x200;
#[allow(dead_code)]
pub const IMAGE_SUBSYSTEM_EFI_APPLICATION: u16 = 10;
#[allow(dead_code)]
pub const IMAGE_DLLCHARACTERISTICS_NX_COMPAT: u16 = 0x0100;
#[allow(dead_code)]
pub const PE_SCN_TEXT_CHARS: u32 = 0x6000_0020;
#[allow(dead_code)]
pub const PE_SCN_DATA_CHARS: u32 = 0xc000_0040;

// Early EL1 / EL2 boot register constants matching `primary_entry`.
#[allow(dead_code)]
pub const SCTLR_EL1_RES1_INIT: u64 = 0x30d0_0800;
#[allow(dead_code)]
pub const SCTLR_M: u64 = 1u64 << 0;
#[allow(dead_code)]
pub const SCTLR_C: u64 = 1u64 << 2;
#[allow(dead_code)]
pub const SCTLR_I: u64 = 1u64 << 12;
#[allow(dead_code)]
pub const SCTLR_DZE: u64 = 1u64 << 14;
#[allow(dead_code)]
pub const SCTLR_UCT: u64 = 1u64 << 15;
#[allow(dead_code)]
pub const SCTLR_UCI: u64 = 1u64 << 26;
#[allow(dead_code)]
pub const SCTLR_EL1_BOOT_ENABLE_MASK: u64 =
    SCTLR_M | SCTLR_C | SCTLR_I | SCTLR_DZE | SCTLR_UCT | SCTLR_UCI;
#[allow(dead_code)]
pub const SCTLR_EL1_BOOT_VALUE: u64 = SCTLR_EL1_RES1_INIT | SCTLR_EL1_BOOT_ENABLE_MASK;
#[allow(dead_code)]
pub const HCR_EL2_RW: u64 = 1u64 << 31;
#[allow(dead_code)]
pub const SPSR_EL2_EL1H_MASKED: u64 = 0x3c5;
#[allow(dead_code)]
pub const BOOT_MAIR_EL1: u64 = 0xff;
#[allow(dead_code)]
pub const BOOT_TCR_EL1: u64 = 0x2_b510_3510;
#[allow(dead_code)]
pub const BOOT_PHYS_BASE: u64 = 0x4020_0000;

pub proof fn lemma_pe_layout_valid()
    ensures
        ARM64_IMAGE_HEADER_SIZE == 64usize,
        PE_COFF_FILE_HDR_SIZE == 24usize,
        PE32PLUS_OPT_HDR_SIZE == 160usize,
        ARM64_IMAGE_HEADER_SIZE + PE_COFF_FILE_HDR_SIZE + PE32PLUS_OPT_HDR_SIZE
            + (PE_NUM_SECTIONS as usize) * PE_SECTION_ENTRY_SIZE <= (PE_SECTION_ALIGNMENT as usize),
        PE_CHARACTERISTICS == 0x0206u16,
        PE_SECTION_ALIGNMENT % PE_FILE_ALIGNMENT == 0u32,
{
    assert(PE_CHARACTERISTICS == 0x0206u16) by (bit_vector);
}

pub proof fn lemma_sctlr_bits_disjoint()
    ensures
        (SCTLR_EL1_RES1_INIT & SCTLR_EL1_BOOT_ENABLE_MASK) == 0u64,
        (SCTLR_EL1_BOOT_VALUE & SCTLR_M) != 0u64,
        (SCTLR_EL1_BOOT_VALUE & SCTLR_C) != 0u64,
        (SCTLR_EL1_BOOT_VALUE & SCTLR_I) != 0u64,
        (SCTLR_EL1_BOOT_VALUE & SCTLR_DZE) != 0u64,
        (SCTLR_EL1_BOOT_VALUE & SCTLR_UCT) != 0u64,
        (SCTLR_EL1_BOOT_VALUE & SCTLR_UCI) != 0u64,
{
    assert((SCTLR_EL1_RES1_INIT & SCTLR_EL1_BOOT_ENABLE_MASK) == 0u64) by (bit_vector);
    assert((SCTLR_EL1_BOOT_VALUE & SCTLR_M) != 0u64
        && (SCTLR_EL1_BOOT_VALUE & SCTLR_C) != 0u64
        && (SCTLR_EL1_BOOT_VALUE & SCTLR_I) != 0u64
        && (SCTLR_EL1_BOOT_VALUE & SCTLR_DZE) != 0u64
        && (SCTLR_EL1_BOOT_VALUE & SCTLR_UCT) != 0u64
        && (SCTLR_EL1_BOOT_VALUE & SCTLR_UCI) != 0u64) by (bit_vector);
}

} // verus!

/// Kernel boot-time `FEAT_PAuth` state & `APIAKey`, isolated on its own 128-byte
/// cache line so read-mostly EL0 entry/exit never false-shares with write-hot globals.
#[repr(C, align(128))]
pub struct KernelPacState {
    pub active: u64,
    pub key: [u64; 2],
}

#[no_mangle]
pub static mut KERNEL_PAC_STATE: KernelPacState = KernelPacState { active: 0, key: [0; 2] };

const _: () = {
    assert!(core::mem::size_of::<KernelPacState>() == 128);
    assert!(core::mem::align_of::<KernelPacState>() == 128);
    assert!(core::mem::offset_of!(KernelPacState, active) == 0);
    assert!(core::mem::offset_of!(KernelPacState, key) == 8);
};
/// Runtime physical load address of `_head` captured by `primary_entry` before enabling MMU.
#[no_mangle]
pub static mut BOOT_LOAD_PA: u64 = 0;

core::arch::global_asm!(
    r#"
    .section .head.text, "ax", @progbits
    .globl _head
_head:
    ccmp    x18, #0, #0xd, pl       // code0: ARM64 pseudo-nop ("MZ" signature at offset 0)
    b       primary_entry           // code1: branch to the DT kernel entry point
    .quad   0x200000                // text_offset: load at 2 MiB-aligned RAM + 2 MiB (see image.ld)
    .quad   _kernel_size            // image_size, including .bss and the stack
    .quad   0x0a                    // flags: bit 1 = 4K pages; bit 3 = PHYS_OFFSET relocatable
    .quad   0
    .quad   0
    .quad   0
    .ascii  "ARM\x64"               // magic
    .long   .Lpe_header - _head     // Offset to the PE/COFF header

.Lpe_header:
    .long   0x00004550              // IMAGE_NT_SIGNATURE ("PE\0\0")
    .short  0xaa64                  // IMAGE_FILE_MACHINE_ARM64
    .short  2                       // NumberOfSections (.text, .data)
    .long   0                       // TimeDateStamp
    .long   0                       // PointerToSymbolTable
    .long   0                       // NumberOfSymbols
    .short  .Lsection_table - .Loptional_header // SizeOfOptionalHeader
    .short  0x0206                  // DEBUG_STRIPPED | EXECUTABLE_IMAGE | LINE_NUMS_STRIPPED

.Loptional_header:
    .short  0x020b                  // IMAGE_NT_OPTIONAL_HDR64_MAGIC (PE32+)
    .byte   0x02                    // MajorLinkerVersion
    .byte   0x14                    // MinorLinkerVersion
    .long   __text_size             // SizeOfCode
    .long   __pecoff_data_size      // SizeOfInitializedData
    .long   0                       // SizeOfUninitializedData
    .long   __efi_entry_rva         // AddressOfEntryPoint
    .long   __text_rva              // BaseOfCode

    .quad   0                       // ImageBase
    .long   0x1000                  // SectionAlignment (4 KiB)
    .long   0x200                   // FileAlignment (512 B)
    .short  0                       // MajorOperatingSystemVersion
    .short  0                       // MinorOperatingSystemVersion
    .short  3                       // MajorImageVersion (Linux EFI stub v3.0: initrd media devpath)
    .short  0                       // MinorImageVersion
    .short  0                       // MajorSubsystemVersion
    .short  0                       // MinorSubsystemVersion
    .long   0                       // Win32VersionValue

    .long   _kernel_size            // SizeOfImage
    .long   __text_rva              // SizeOfHeaders (0x1000)
    .long   0                       // CheckSum
    .short  10                      // IMAGE_SUBSYSTEM_EFI_APPLICATION
    .short  0x0100                  // IMAGE_DLLCHARACTERISTICS_NX_COMPAT
    .quad   0                       // SizeOfStackReserve
    .quad   0                       // SizeOfStackCommit
    .quad   0                       // SizeOfHeapReserve
    .quad   0                       // SizeOfHeapCommit
    .long   0                       // LoaderFlags
    .long   6                       // NumberOfRvaAndSizes
    .quad   0, 0, 0, 0, 0, 0        // Export..BaseReloc tables

.Lsection_table:
    .ascii  ".text\0\0\0"
    .long   __text_size             // VirtualSize
    .long   __text_rva              // VirtualAddress
    .long   __text_size             // SizeOfRawData
    .long   __text_rva              // PointerToRawData
    .long   0, 0
    .short  0, 0
    .long   0x60000020              // IMAGE_SCN_CNT_CODE | MEM_READ | MEM_EXECUTE

    .ascii  ".data\0\0\0"
    .long   __pecoff_data_size      // VirtualSize
    .long   __data_rva              // VirtualAddress
    .long   __pecoff_data_rawsize   // SizeOfRawData
    .long   __data_rva              // PointerToRawData
    .long   0, 0
    .short  0, 0
    .long   0xc0000040              // IMAGE_SCN_CNT_INITIALIZED_DATA | MEM_READ | MEM_WRITE

    .section .text, "ax", @progbits
    .balign 16
    .globl primary_entry
primary_entry:
    bti     c
    mov     x19, x0                 // the device tree, kept across everything below
    msr     daifset, #0xf           // no interrupts until there is somewhere to take them

    mrs     x1, CurrentEL
    lsr     x1, x1, #2
    cmp     x1, #2
    b.ne    1f
    // EL2 -> EL1. Enable AArch64 EL1 (RW) + allow EL1 FEAT_PAuth instructions/keys (APK|API).
    mov     x1, #(1 << 31)          // HCR_EL2.RW: EL1 runs AArch64
    orr     x1, x1, #(3 << 40)      // HCR_EL2.APK | HCR_EL2.API: allow EL1 PAC
    msr     hcr_el2, x1
    mrs     x1, cnthctl_el2
    orr     x1, x1, #3              // EL1 may use the physical counter and timer
    msr     cnthctl_el2, x1
    msr     cntvoff_el2, xzr
    mov     x1, #0x13c5             // EL1h, DAIF masked, SSBS=1 (RES0 if unsupported)
    msr     spsr_el2, x1
    adr     x1, 1f
    msr     elr_el2, x1
    eret
1:
    // SCTLR_EL1 to a known state: MMU, caches and alignment checks off,
    // the RES1 bits set. mmu::enable turns the useful bits back on.
    movz    x1, #0x0800
    movk    x1, #0x30d0, lsl #16
    msr     sctlr_el1, x1
    isb

    // BSS first, through physical addresses (adrp is PC-relative, and the PC
    // is physical until the MMU is on). The boot page tables live in it.
    adrp    x1, __bss_start
    add     x1, x1, :lo12:__bss_start
    adrp    x2, __bss_end
    add     x2, x2, :lo12:__bss_end
2:  cmp     x1, x2
    b.hs    3f
    str     xzr, [x1], #8
    b       2b
3:
    // Record runtime physical load base of `_head` for relocatable/high-PA platforms.
    adrp    x20, _head
    add     x20, x20, :lo12:_head
    adrp    x1, BOOT_LOAD_PA
    add     x1, x1, :lo12:BOOT_LOAD_PA
    str     x20, [x1]
    dc      civac, x1

    // One L0 and one L1 table of 1 GiB blocks, used for BOTH halves: with
    // 48-bit regions TTBR0 and TTBR1 index the same address bits, so
    // physical P is at P (the identity map, needed only until we branch
    // high) and at LINEAR + P (where the kernel runs). Compare head.S's
    // __pi_create_init_idmap and the early kernel map.
    //   L1[0]      device, the first gigabyte (UART, GIC, PCI windows)
    //   L1[1]      normal (early RX/RW), RAM 1..2 GiB
    //   L1[2..256] normal (PXN|UXN), RAM 2..256 GiB for memory::init above 4 GiB
    //   L1[256]    device, the PCIe ECAM at 256 GiB
    //   L1[load>>30], L1[dtb>>30]: dynamic normal blocks for high-PA kernel/DTB
    adrp    x1, boot_l0
    add     x1, x1, :lo12:boot_l0
    adrp    x2, boot_l1
    add     x2, x2, :lo12:boot_l1
    orr     x3, x2, #3              // table descriptor
    str     x3, [x1]
    // device block: AttrIndx 1, SH outer, AF, PXN, UXN, valid
    movz    x4, #0x0605
    movk    x4, #0x0060, lsl #48
    str     x4, [x2]                // L1[0] = 0 | device
    movz    x5, #0x40, lsl #32
    orr     x5, x5, x4
    str     x5, [x2, #256 * 8]      // L1[256] = 256 GiB | device
    // normal block: AttrIndx 0, SH inner, AF, UXN, valid
    movz    x4, #0x0701
    movk    x4, #0x0040, lsl #48
    // L1[1] = 1..2 GiB | normal (UXN, executable for early boot)
    mov     x6, #1
    lsl     x7, x6, #30
    orr     x7, x7, x4
    str     x7, [x2, x6, lsl #3]
    // L1[2..256] = 2..256 GiB | normal (PXN | UXN)
    movz    x5, #0x0701
    movk    x5, #0x0060, lsl #48
    mov     x6, #2
4:  lsl     x7, x6, #30
    orr     x7, x7, x5
    str     x7, [x2, x6, lsl #3]
    add     x6, x6, #1
    cmp     x6, #256
    b.lt    4b
    // Dynamic 1 GiB normal mapping for kernel load base >= 2 GiB (clear PXN for early boot).
    lsr     x6, x20, #30
    cmp     x6, #2
    b.lo    .Lboot_l1_dtb
    cmp     x6, #256
    b.eq    .Lboot_l1_dtb
    cmp     x6, #512
    b.hs    .Lboot_l1_dtb
    lsl     x7, x6, #30
    orr     x7, x7, x4
    str     x7, [x2, x6, lsl #3]
.Lboot_l1_dtb:
    // Dynamic 1 GiB normal mapping for high-PA DTB > 256 GiB (PXN | UXN).
    lsr     x6, x19, #30
    cmp     x6, #257
    b.lo    .Lboot_l1_done
    cmp     x6, #512
    b.hs    .Lboot_l1_done
    lsl     x7, x6, #30
    orr     x7, x7, x5
    str     x7, [x2, x6, lsl #3]
.Lboot_l1_done:
    // The tables were written with the caches off; make sure no stale line
    // for them survives to be read by the walker.
    mov     x6, x1
    add     x7, x2, #4096
5:  dc      civac, x6
    add     x6, x6, #64
    cmp     x6, x7
    b.lo    5b
    dsb     sy
    // MAIR: attr0 normal WB RWA, attr1 device nGnRnE.
    mov     x3, #0xff
    msr     mair_el1, x3
    // TCR: T0SZ = T1SZ = 16 (48-bit), 4 KiB granules both halves, WB
    // inner-shareable walks, dynamic IPS from ID_AA64MMFR0_EL1.PARange (clamped <= 5 = 48-bit).
    mrs     x5, id_aa64mmfr0_el1
    and     x5, x5, #0xf
    cmp     x5, #5
    mov     x6, #5
    csel    x5, x6, x5, hi
    ldr     x3, =0xb5103510
    orr     x3, x3, #(1 << 37)      // TCR_EL1.TBI0 = 1 (Top Byte Ignore for EL0 TTBR0 pointers)
    orr     x3, x3, x5, lsl #32
    msr     tcr_el1, x3
    msr     ttbr0_el1, x1
    msr     ttbr1_el1, x1
    tlbi    vmalle1
    ic      iallu
    dsb     nsh
    isb
    mrs     x3, sctlr_el1
    orr     x3, x3, #1              // M
    orr     x3, x3, #(1 << 2)       // C
    orr     x3, x3, #(1 << 12)      // I
    orr     x3, x3, #(1 << 14)      // DZE (EL0 DC ZVA)
    orr     x3, x3, #(1 << 15)      // UCT (EL0 CTR_EL0)
    orr     x3, x3, #(1 << 26)      // UCI (EL0 DC CVAU/CIVAC/CVAC, IC IVAU)
    movz    x5, #0x1000, lsl #32    // SCTLR_EL1.DSSBS (bit 44; RES0 if no FEAT_SSBS)
    orr     x3, x3, x5
    msr     sctlr_el1, x3
    isb
    mrs     x4, id_aa64pfr1_el1
    ubfx    x4, x4, #4, #4
    cmp     x4, #2
    b.hs    .Lboot_do_ssbs_msr
    mrs     x4, midr_el1
    ubfx    x4, x4, #24, #8
    cmp     x4, #0x61               // Apple Silicon (HVF masks ID_AA64PFR1_EL1.SSBS to 0)
    b.ne    .Lboot_no_ssbs_msr
.Lboot_do_ssbs_msr:
    .inst   0xd503413f              // msr SSBS, #1
    isb
.Lboot_no_ssbs_msr:
    ldr     x9, =boot_high          // an absolute, high address
    br      x9

    .section .text, "ax", @progbits
boot_high:
    bti     j
    ldr     x1, =__stack_top
    mov     sp, x1                  // from here on, Rust -- in the high half
    msr     sp_el0, xzr             // no current task yet (UEFI/firmware may leave SP_EL0 non-zero)
    msr     tpidr_el1, xzr          // CPU 0 logical ID
    // Hardware FEAT_PAuth bringup (before the first Rust function executes `paciasp`):
    // probe ID_AA64ISAR1_EL1 (APA/API) and ID_AA64ISAR2_EL1 (APA3).
    mrs     x1, id_aa64isar1_el1
    mrs     x2, s3_0_c0_c6_2        // ID_AA64ISAR2_EL1
    and     x1, x1, #0xff0
    and     x2, x2, #0xf000
    orr     x1, x1, x2
    cbz     x1, .Lboot_pac_skip
    // Mix CNTVCT_EL0, MIDR_EL1, MPIDR_EL1 (and RNDR if FEAT_RNG is present) into 128-bit key.
    mov     x4, xzr
    mrs     x3, id_aa64isar0_el1
    lsr     x3, x3, #60
    cbz     x3, .Lboot_pac_norndr
    .inst   0xd53b2404              // mrs x4, rndr (s3_3_c2_c4_0); Z=1 on failure
    csel    x4, x4, xzr, ne
.Lboot_pac_norndr:
    mrs     x5, cntvct_el0
    mrs     x6, midr_el1
    mrs     x7, mpidr_el1
    ldr     x8, =0x9e3779b97f4a7c15
    ldr     x9, =0xbf58476d1ce4e5b9
    eor     x4, x4, x5
    eor     x4, x4, x8
    mul     x4, x4, x9
    ror     x5, x5, #17
    eor     x5, x5, x6
    eor     x5, x5, x7
    eor     x5, x5, x9
    mul     x5, x5, x8
    orr     x4, x4, #1
    orr     x5, x5, #1
    adrp    x1, KERNEL_PAC_STATE
    add     x1, x1, :lo12:KERNEL_PAC_STATE
    stp     x4, x5, [x1, #8]
    mov     x2, #1
    str     x2, [x1]
    // Program all 5 EL1 PAC key pairs before activating SCTLR_EL1.En*.
    msr     s3_0_c2_c1_0, x4        // APIAKeyLo_EL1
    msr     s3_0_c2_c1_1, x5        // APIAKeyHi_EL1
    eor     x6, x4, x8
    eor     x7, x5, x9
    msr     s3_0_c2_c1_2, x6        // APIBKeyLo_EL1
    msr     s3_0_c2_c1_3, x7        // APIBKeyHi_EL1
    msr     s3_0_c2_c2_0, x6        // APDAKeyLo_EL1
    msr     s3_0_c2_c2_1, x7        // APDAKeyHi_EL1
    msr     s3_0_c2_c2_2, x4        // APDBKeyLo_EL1
    msr     s3_0_c2_c2_3, x5        // APDBKeyHi_EL1
    msr     s3_0_c2_c3_0, x4        // APGAKeyLo_EL1
    msr     s3_0_c2_c3_1, x5        // APGAKeyHi_EL1
    mrs     x3, sctlr_el1
    movz    x2, #0x2000             // EnDB (bit 13)
    movk    x2, #0xc800, lsl #16    // EnIA (31) | EnIB (30) | EnDA (27)
    orr     x3, x3, x2
    msr     sctlr_el1, x3
    isb
.Lboot_pac_skip:
    mov     x29, xzr                // a frame chain that ends here
    mov     x30, xzr
    mov     x0, x19                 // boot info / device tree physical address
    bl      rust_start
6:  wfe                             // rust_start never returns; if it does, park
    b       6b

    // Clean+invalidate D-cache by PoC across [x0, x0 + x1).
    .balign 4
    .globl efi_flush_dcache_range
efi_flush_dcache_range:
    bti     c
    cbz     x1, 2f
    mrs     x2, ctr_el0
    ubfm    x3, x2, #16, #19
    mov     x2, #4
    lsl     x2, x2, x3
    add     x1, x0, x1
    sub     x3, x2, #1
    bic     x0, x0, x3
1:  dc      civac, x0
    add     x0, x0, x2
    cmp     x0, x1
    b.lo    1b
    dsb     sy
2:  ret

    // PE/COFF EFI application entry point: entered with EDK II 1:1 MMU active,
    // x0 = EFI_HANDLE image_handle, x1 = *const EFI_SYSTEM_TABLE.
    .balign 4
    .globl efi_pe_entry
efi_pe_entry:
    bti     c
    stp     x29, x30, [sp, #-16]!
    mov     x29, sp
    sub     sp, sp, #16             // LaunchPlan: boot_info_pa, trampoline_pa
    str     xzr, [sp]
    str     xzr, [sp, #8]

    adrp    x2, _head
    add     x2, x2, :lo12:_head     // load_pa
    adrp    x3, __bss_start
    add     x3, x3, :lo12:__bss_start
    sub     x3, x3, x2              // copy_size (__bss_start - _head)
    adrp    x4, _end
    add     x4, x4, :lo12:_end
    sub     x4, x4, x2              // kernel_size (_end - _head)
    adrp    x5, efi_trampoline_start
    add     x5, x5, :lo12:efi_trampoline_start
    adrp    x6, efi_trampoline_end
    add     x6, x6, :lo12:efi_trampoline_end
    sub     x6, x6, x5
    mov     x7, sp
    bl      efi_stub_main
    cbnz    x0, .Lefi_fail
    ldp     x19, x20, [sp]          // x19 = boot_info_pa, x20 = trampoline_pa
    cbz     x20, .Lefi_fail_err

    // ExitBootServices has succeeded: mask IRQs and clean/invalidate source &
    // destination ranges before disabling caches/MMU inside the trampoline.
    msr     daifset, #0xf
    adrp    x0, _head
    add     x0, x0, :lo12:_head
    adrp    x1, __bss_start
    add     x1, x1, :lo12:__bss_start
    sub     x1, x1, x0
    bl      efi_flush_dcache_range

    movz    x0, #0x4020, lsl #16    // PHYS_BASE = 0x40200000
    adrp    x1, _head
    add     x1, x1, :lo12:_head
    adrp    x2, _end
    add     x2, x2, :lo12:_end
    sub     x1, x2, x1              // kernel_size
    bl      efi_flush_dcache_range

    mov     x0, x19                 // boot_info_pa
    adrp    x1, _head
    add     x1, x1, :lo12:_head     // src_pa
    movz    x2, #0x4020, lsl #16    // dst_pa = PHYS_BASE
    adrp    x3, __bss_start
    add     x3, x3, :lo12:__bss_start
    sub     x3, x3, x1              // copy_size
    adrp    x4, primary_entry
    add     x4, x4, :lo12:primary_entry
    sub     x4, x4, x1
    add     x4, x4, x2              // 0x40200000 + (primary_entry - _head)
    dsb     sy
    ic      iallu
    dsb     nsh
    isb
    br      x20

.Lefi_fail_err:
    movz    x0, #1
    movk    x0, #0x8000, lsl #48    // EFI_LOAD_ERROR
.Lefi_fail:
    add     sp, sp, #16
    ldp     x29, x30, [sp], #16
    ret

    // Relocatable MMU-off copy-and-branch trampoline copied to an isolated page.
    // x0 = boot_info_pa, x1 = src_pa, x2 = dst_pa, x3 = copy_size, x4 = entry_pa.
    .balign 4
    .globl efi_trampoline_start
efi_trampoline_start:
    bti     c
    mrs     x9, CurrentEL
    lsr     x9, x9, #2
    cmp     x9, #2
    b.eq    7f
    mrs     x9, sctlr_el1
    bic     x9, x9, #1              // M = 0
    bic     x9, x9, #(1 << 2)       // C = 0
    movz    x10, #0x2000            // EnDB
    movk    x10, #0xc800, lsl #16   // EnIA | EnIB | EnDA
    bic     x9, x9, x10
    msr     sctlr_el1, x9
    isb
    tlbi    vmalle1
    b       8f
7:  mrs     x9, sctlr_el2
    bic     x9, x9, #1              // M = 0
    bic     x9, x9, #(1 << 2)       // C = 0
    msr     sctlr_el2, x9
    isb
    tlbi    alle2
8:  dsb     nsh
    isb

    cmp     x1, x2
    b.eq    11f
    b.hi    9f
    add     x9, x1, x3
    add     x10, x2, x3
10: sub     x9, x9, #8
    sub     x10, x10, #8
    ldr     x11, [x9]
    str     x11, [x10]
    cmp     x9, x1
    b.hi    10b
    b       11f
9:  add     x9, x1, x3
12: ldr     x11, [x1], #8
    str     x11, [x2], #8
    cmp     x1, x9
    b.lo    12b
11: dsb     sy
    ic      iallu
    dsb     nsh
    isb
    br      x4
    .globl efi_trampoline_end
efi_trampoline_end:

    // Relocatable MMU-off multi-segment copy-and-jump trampoline for kexec.
    // x0 = dtb_pa, x1 = list_pa ([src_pa, dst_pa, bufsz, memsz; ..., memsz==0]), x2 = entry_pa.
    .balign 4
    .globl kexec_trampoline_start
kexec_trampoline_start:
    bti     jc
    mov     x19, x0
    mov     x20, x2
    mov     x21, x1
    msr     daifset, #0xf
    mrs     x9, sctlr_el1
    bic     x9, x9, #1              // M = 0
    bic     x9, x9, #(1 << 2)       // C = 0
    movz    x10, #0x2000            // EnDB
    movk    x10, #0xc800, lsl #16   // EnIA | EnIB | EnDA
    bic     x9, x9, x10
    msr     sctlr_el1, x9
    isb
    tlbi    vmalle1
    dsb     nsh
    isb

.Lkexec_seg_loop:
    ldp     x9, x10, [x21]          // x9 = src_pa, x10 = dst_pa
    ldp     x11, x12, [x21, #16]    // x11 = bufsz, x12 = memsz
    add     x21, x21, #32
    cbz     x12, .Lkexec_done
    mov     x13, x10                // save dst_start for flush
    add     x14, x13, x12           // dst_end = dst_start + memsz

    // Clean/invalidate destination range [x13, x14) to PoC (64B stride) BEFORE non-cacheable stores.
    mov     x15, x13
    bic     x15, x15, #63
.Lkexec_flush_loop:
    dc      civac, x15
    add     x15, x15, #64
    cmp     x15, x14
    b.lo    .Lkexec_flush_loop
    dsb     sy

    // Copy x11 bytes from x9 -> x10 (8B chunks only when both pointers 8B-aligned, then 1B tail).
    orr     x15, x9, x10
    tst     x15, #7
    b.ne    .Lkexec_copy_tail
    cmp     x11, #8
    b.lo    .Lkexec_copy_tail
.Lkexec_copy8:
    ldr     x15, [x9], #8
    str     x15, [x10], #8
    sub     x11, x11, #8
    cmp     x11, #8
    b.hs    .Lkexec_copy8
.Lkexec_copy_tail:
    cbz     x11, .Lkexec_zero_align
    ldrb    w15, [x9], #1
    strb    w15, [x10], #1
    sub     x11, x11, #1
    b       .Lkexec_copy_tail

    // Zero [x10, x14): align x10 to 8B first (MMU off treats RAM as Device memory).
.Lkexec_zero_align:
    cmp     x10, x14
    b.hs    .Lkexec_seg_loop
    tst     x10, #7
    b.eq    .Lkexec_zero
    strb    wzr, [x10], #1
    b       .Lkexec_zero_align
.Lkexec_zero:
    sub     x15, x14, x10
    cmp     x15, #8
    b.lo    .Lkexec_zero_tail
    str     xzr, [x10], #8
    b       .Lkexec_zero
.Lkexec_zero_tail:
    cmp     x10, x14
    b.hs    .Lkexec_seg_loop
    strb    wzr, [x10], #1
    b       .Lkexec_zero_tail

.Lkexec_done:
    dsb     sy
    ic      iallu
    dsb     nsh
    isb
    mov     x0, x19
    mov     x1, xzr
    mov     x2, xzr
    mov     x3, xzr
    br      x20
    .globl kexec_trampoline_end
kexec_trampoline_end:
"#
);
