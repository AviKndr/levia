/* SPDX-License-Identifier: Apache-2.0 OR MIT */
/* Linker script for the pure-Rust arm64 vDSO (mirrors arch/arm64/kernel/vdso/vdso.lds.S). */
OUTPUT_FORMAT("elf64-littleaarch64", "elf64-bigaarch64", "elf64-littleaarch64")
OUTPUT_ARCH(aarch64)

SECTIONS
{
	/* Four [vvar] pages are mapped immediately below [vdso]:
	 * page 0: time data (or timens offset page)
	 * page 1: real time data (for timens processes)
	 * page 2: rng data
	 * page 3: arch data
	 */
	PROVIDE(vdso_u_data = . - 4 * 4096);
	PROVIDE(vdso_u_time_data = vdso_u_data);
	PROVIDE(vdso_u_rng_data = vdso_u_data + 2 * 4096);

	. = SIZEOF_HEADERS;

	.hash		: { *(.hash) }			:text
	.gnu.hash	: { *(.gnu.hash) }
	.dynsym		: { *(.dynsym) }
	.dynstr		: { *(.dynstr) }
	.gnu.version	: { *(.gnu.version) }
	.gnu.version_d	: { *(.gnu.version_d) }
	.gnu.version_r	: { *(.gnu.version_r) }

	/DISCARD/	: {
		*(.note.GNU-stack .note.gnu.property)
		*(.ARM.attributes)
	}
	.note		: { KEEP(*(.note.*)) }		:text	:note

	. = ALIGN(16);

	.text		: {
		KEEP(*(.text.sigreturn))
		*(.text .text.*)
	}						:text	=0xd503201f
	PROVIDE(__etext = .);
	PROVIDE(_etext = .);
	PROVIDE(etext = .);

	.dynamic	: { *(.dynamic) }		:text	:dynamic

	.rela.dyn	: ALIGN(8) { *(.rela .rela*) }

	.rodata		: {
		*(.rodata .rodata.*)
		*(.got)
		*(.got.plt)
		*(.plt)
		*(.plt.*)
	}						:text

	_end = .;
	PROVIDE(end = .);

	/DISCARD/	: {
		*(.data .data.* .gnu.linkonce.d.* .sdata*)
		*(.bss .bss.* .sbss .dynbss .dynsbss)
		*(.eh_frame .eh_frame_hdr .ARM.exidx* .ARM.extab*)
	}
}

PHDRS
{
	text		PT_LOAD		FLAGS(5) FILEHDR PHDRS; /* PF_R | PF_X */
	dynamic		PT_DYNAMIC	FLAGS(4);		/* PF_R */
	note		PT_NOTE		FLAGS(4);		/* PF_R */
}

VERSION
{
	LINUX_2.6.39 {
	global:
		__kernel_rt_sigreturn;
		__kernel_gettimeofday;
		__kernel_clock_gettime;
		__kernel_clock_getres;
		__kernel_getrandom;
	local: *;
	};
}

VDSO_sigtramp = __kernel_rt_sigreturn;
