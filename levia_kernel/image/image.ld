/* The standalone Rust image (Lane B). Linked at RAM + 2 MiB, which is where
 * QEMU loads it: QEMU writes its own boot stub at the bottom of RAM and, if an
 * Image's text_offset would land on the stub, loads the kernel at 2 MiB
 * instead (hw/arm/boot.c). The header's text_offset says 2 MiB so that any
 * loader that honours it agrees with this script; the first version of this
 * file said 0 and linked at 0x40000000, ran from 0x40200000, and every
 * absolute address -- the vtables' first -- pointed 2 MiB into zeroed RAM.
 * Linux does not care because it relocates itself; M1 does not yet.
 * Identity-mapped for M1; the high-half mapping arrives with mm in M3. */
ENTRY(_head)
/* M6: the image runs in the high half, inside the linear map at
 * LINEAR_BASE + its physical address (arm64's layout before KASLR split the
 * kernel image from PAGE_OFFSET), so TTBR0 is free for user space. It is
 * loaded at physical 0x40200000; boot.rs runs position-independent code
 * until the MMU is on, then branches through an absolute address to here. */
PHYS_BASE = 0x40200000;
LINEAR = 0xffff000000000000;
SECTIONS
{
  . = LINEAR + PHYS_BASE;
  .head.text : AT(PHYS_BASE) { KEEP(*(.head.text)) }
  . = ALIGN(4096);
  __text_start = .;
  .text : { *(EXCLUDE_FILE(*alloc-*.rcgu.o *core-*.rcgu.o *compiler_builtins-*.rcgu.o *libcore*.rlib *liballoc*.rlib *libcompiler_builtins*.rlib) .text .text.*) }
  . = ALIGN(4096);
  __sysroot_text_start = .;
  .text.sysroot : { *(.text .text.*) }
  . = ALIGN(4096);
  __rodata_start = .;
  .rodata : { *(.rodata .rodata.*) *(.data.rel.ro .data.rel.ro.*) }
  . = ALIGN(4096);
  __data_start = .;
  .data : { *(.data .data.*) *(.got .got.*) }
  __data_end = .;
  .pecoff_pad : {
    . = . + (4096 - ((__data_end - _head) & 4095)) - 1;
    BYTE(0);
  }
  __bss_start = .;
  .bss (NOLOAD) : { *(.bss .bss.*) *(COMMON) . = ALIGN(16); }
  . = ALIGN(4096);
  boot_l0 = .;
  . += 4096;
  boot_l1 = .;
  . += 4096;
  __bss_end = .;
  . = ALIGN(4096);
  __stack_bottom = .;
  . += 0x20000;
  __stack_top = .;
  . = ALIGN(4096);
  _end = .;
  /DISCARD/ : { *(.eh_frame*) *(.note*) *(.comment) *(.ARM.exidx*) }
}
_kernel_size = _end - _head;
__text_rva = __text_start - _head;
__text_size = __data_start - __text_start;
__data_rva = __data_start - _head;
__pecoff_data_size = _end - __data_start;
__pecoff_data_rawsize = __bss_start - __data_start;
__efi_entry_rva = efi_pe_entry - _head;
