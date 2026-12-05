// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Copying to and from user memory. Compare arch/arm64/lib/copy_{from,to}_user.S
//! and the exception-table fixups in arch/arm64/mm/extable.c.
//!
//! The copies are byte loops in assembly with a known PC range. A data abort
//! the kernel takes inside that range, at a user address, is first offered
//! to the faulting process's memory manager (the page may simply not be
//! there yet: demand paging, stack growth); if that fails, the exception
//! returns to a fixup that reports how many bytes were not copied, and the
//! syscall returns -EFAULT. A fault anywhere else in the kernel is an oops.
extern crate alloc;
use uapi::PtRegs;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use verus_erase::verus;

/// Nonzero once boot enables MMU + D-cache and confirms 64-byte `DC ZVA` (`DCZID_EL0[4:0] == 4`).
#[no_mangle]
pub static mut DC_ZVA_64_OK: u8 = 0;

#[repr(C)]
#[derive(Clone, Copy)]
struct SgEnt {
    ptr: usize,
    len: usize,
}

static ZERO_UACCESS_PAGE: [u8; 4096] = [0u8; 4096];

core::arch::global_asm!(
    r#"
    .section .text.uaccess, "ax", @progbits
    .balign 16
    .globl __uaccess_start
__uaccess_start:
    // ARMv8.4-A+ mandatory FEAT_PAN: unconditional MSR PAN without runtime branch.
    // Short copies (<64B) and string routines use unprivileged LDTR/STTR so PAN
    // stays set continuously (zero MSR PAN pipeline stalls).
    .macro pan_off
    .inst   0xd500409f              // MSR PAN, #0
    .endm
    .macro pan_on
    .inst   0xd500419f              // MSR PAN, #1
    .endm

    // size_t __copy_from_user(void *kdst, const void *usrc, size_t n):
    // returns number of bytes NOT copied (0 on success).
    // Bulk (>=64B) PAN-toggled copies live before __uaccess_ldtr_start so any
    // accidental PAN=1 fault in the bulk region is still caught as a kernel bug;
    // short (<64B) copies and string scans use LDTR/STTR after __uaccess_ldtr_start.
.Lcfu_pan:
    pan_off
.Lcfu_64:
    ldp     x3, x4, [x1]
    ldp     x5, x6, [x1, #16]
    ldp     x7, x8, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x3, x4, [x0]
    stp     x5, x6, [x0, #16]
    stp     x7, x8, [x0, #32]
    stp     x10, x11, [x0, #48]
    add     x1, x1, #64
    add     x0, x0, #64
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    .Lcfu_64
.Lcfu_16:
    cmp     x2, #16
    b.lo    .Lcfu_8
    ldp     x3, x4, [x1], #16
    stp     x3, x4, [x0], #16
    sub     x2, x2, #16
    b       .Lcfu_16
.Lcfu_8:
    tbz     x2, #3, 1f
    ldr     x3, [x1], #8
    str     x3, [x0], #8
    sub     x2, x2, #8
1:  tbz     x2, #2, 2f
    ldr     w3, [x1], #4
    str     w3, [x0], #4
    sub     x2, x2, #4
2:  tbz     x2, #1, 3f
    ldrh    w3, [x1], #2
    strh    w3, [x0], #2
    sub     x2, x2, #2
3:  tbz     x2, #0, 4f
    ldrb    w3, [x1]
    strb    w3, [x0]
4:  mov     x0, #0
    pan_on
    ret

.Lctu_pan:
    pan_off
.Lctu_64:
    ldp     x3, x4, [x1]
    ldp     x5, x6, [x1, #16]
    ldp     x7, x8, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x3, x4, [x0]
    stp     x5, x6, [x0, #16]
    stp     x7, x8, [x0, #32]
    stp     x10, x11, [x0, #48]
    add     x1, x1, #64
    add     x0, x0, #64
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    .Lctu_64
.Lctu_16:
    cmp     x2, #16
    b.lo    .Lctu_8
    ldp     x3, x4, [x1], #16
    stp     x3, x4, [x0], #16
    sub     x2, x2, #16
    b       .Lctu_16
.Lctu_8:
    tbz     x2, #3, 1f
    ldr     x3, [x1], #8
    str     x3, [x0], #8
    sub     x2, x2, #8
1:  tbz     x2, #2, 2f
    ldr     w3, [x1], #4
    str     w3, [x0], #4
    sub     x2, x2, #4
2:  tbz     x2, #1, 3f
    ldrh    w3, [x1], #2
    strh    w3, [x0], #2
    sub     x2, x2, #2
3:  tbz     x2, #0, 4f
    ldrb    w3, [x1]
    strb    w3, [x0]
4:  mov     x0, #0
    pan_on
    ret

    // size_t __copy_user_sg(u64 uaddr, const SgEnt *ents, size_t n_ents, u64 dir):
    // Batched scatter-gather copy toggling PAN once across all entries.
    // dir == 0: copy_from_user (dst = ent.ptr, src = uaddr)
    // dir == 1: copy_to_user   (dst = uaddr,   src = ent.ptr)
    // Placed before __strnlen_user so faults resume at __uaccess_fixup.
    .globl __copy_user_sg
__copy_user_sg:
    bti     c
    pan_off
    mov     x12, x0
    mov     x13, x1
    mov     x14, x2
    mov     x15, x3
.Lsg_loop:
    cbz     x14, .Lsg_done
    ldp     x9, x2, [x13], #16
    sub     x14, x14, #1
    cbz     x2, .Lsg_loop
    cbnz    x15, .Lsg_to_user
    mov     x0, x9
    mov     x1, x12
    b       .Lsg_copy
.Lsg_to_user:
    mov     x0, x12
    mov     x1, x9
.Lsg_copy:
    add     x12, x12, x2
    cmp     x2, #8
    b.lo    .Lsg_b1
    cmp     x2, #64
    b.lo    .Lsg_16
.Lsg_64:
    ldp     x3, x4, [x1]
    ldp     x5, x6, [x1, #16]
    ldp     x7, x8, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x3, x4, [x0]
    stp     x5, x6, [x0, #16]
    stp     x7, x8, [x0, #32]
    stp     x10, x11, [x0, #48]
    add     x1, x1, #64
    add     x0, x0, #64
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    .Lsg_64
.Lsg_16:
    cmp     x2, #16
    b.lo    .Lsg_8
.Lsg_16l:
    ldp     x3, x4, [x1], #16
    stp     x3, x4, [x0], #16
    sub     x2, x2, #16
    cmp     x2, #16
    b.hs    .Lsg_16l
.Lsg_8:
    cmp     x2, #8
    b.lo    .Lsg_b1
    ldr     x3, [x1], #8
    str     x3, [x0], #8
    sub     x2, x2, #8
.Lsg_b1:
    cbz     x2, .Lsg_loop
.Lsg_b1l:
    ldrb    w3, [x1], #1
    strb    w3, [x0], #1
    subs    x2, x2, #1
    b.ne    .Lsg_b1l
    b       .Lsg_loop
.Lsg_done:
    mov     x0, #0
    pan_on
    ret

    // u64 __futex_atomic_op_inuser(u64 uaddr, u32 op, u32 oparg, u32 *oldval_out):
    // Atomically compute oldval = *uaddr; *uaddr = op(oldval, oparg); *oldval_out = oldval.
    // Returns 0 on success, 1 on user fault (via __uaccess_fixup), 2 on LL/SC exhaustion (-EAGAIN).
    .globl __futex_atomic_op_inuser
__futex_atomic_op_inuser:
    bti     c
    mov     w4, w2
    mov     x2, #1
    mov     w5, #128
    pan_off
    prfm    pstl1strm, [x0]
.Lfao_loop:
    ldxr    w6, [x0]
    cmp     w1, #0
    b.eq    .Lfao_set
    cmp     w1, #1
    b.eq    .Lfao_add
    cmp     w1, #2
    b.eq    .Lfao_or
    cmp     w1, #3
    b.eq    .Lfao_andn
    eor     w7, w6, w4
    b       .Lfao_store
.Lfao_set:
    mov     w7, w4
    b       .Lfao_store
.Lfao_add:
    add     w7, w6, w4
    b       .Lfao_store
.Lfao_or:
    orr     w7, w6, w4
    b       .Lfao_store
.Lfao_andn:
    bic     w7, w6, w4
.Lfao_store:
    stlxr   w8, w7, [x0]
    cbz     w8, .Lfao_ok
    subs    w5, w5, #1
    b.ne    .Lfao_loop
    pan_on
    mov     x0, #2
    ret
.Lfao_ok:
    dmb     ish
    pan_on
    str     w6, [x3]
    mov     x0, #0
    ret

    .globl __uaccess_ldtr_start
__uaccess_ldtr_start:
    .globl __copy_from_user
__copy_from_user:
    bti     c
    cbz     x2, .Lcfu_ret0
    cmp     x2, #64
    b.hs    .Lcfu_pan
.Lcfu_ldtr8:
    cmp     x2, #8
    b.lo    .Lcfu_ldtr_tail
    ldtr    x3, [x1]
    str     x3, [x0], #8
    add     x1, x1, #8
    sub     x2, x2, #8
    b       .Lcfu_ldtr8
.Lcfu_ldtr_tail:
    cbz     x2, .Lcfu_ret0
    tbz     x2, #2, 1f
    ldtr    w3, [x1]
    str     w3, [x0], #4
    add     x1, x1, #4
    sub     x2, x2, #4
1:  tbz     x2, #1, 2f
    ldtrh   w3, [x1]
    strh    w3, [x0], #2
    add     x1, x1, #2
    sub     x2, x2, #2
2:  tbz     x2, #0, .Lcfu_ret0
    ldtrb   w3, [x1]
    strb    w3, [x0]
.Lcfu_ret0:
    mov     x0, #0
    ret

    // size_t __copy_to_user(void *udst, const void *ksrc, size_t n):
    // returns number of bytes NOT copied (0 on success).
    .globl __copy_to_user
__copy_to_user:
    bti     c
    cbz     x2, .Lctu_ret0
    cmp     x2, #64
    b.hs    .Lctu_pan
.Lctu_sttr8:
    cmp     x2, #8
    b.lo    .Lctu_sttr_tail
    ldr     x3, [x1], #8
    sttr    x3, [x0]
    add     x0, x0, #8
    sub     x2, x2, #8
    b       .Lctu_sttr8
.Lctu_sttr_tail:
    cbz     x2, .Lctu_ret0
    tbz     x2, #2, 1f
    ldr     w3, [x1], #4
    sttr    w3, [x0]
    add     x0, x0, #4
    sub     x2, x2, #4
1:  tbz     x2, #1, 2f
    ldrh    w3, [x1], #2
    sttrh   w3, [x0]
    add     x0, x0, #2
    sub     x2, x2, #2
2:  tbz     x2, #0, .Lctu_ret0
    ldrb    w3, [x1]
    sttrb   w3, [x0]
.Lctu_ret0:
    mov     x0, #0
    ret

    // size_t __strnlen_user(const char *s, size_t max):
    // 8-byte SWAR NUL scan via unprivileged LDTR (zero MSR PAN).
    // Returns length (< max+1) if NUL found, max+1 if not, or usize::MAX on fault.
    .globl __strnlen_user
__strnlen_user:
    bti     c
    mov     x2, x0
    mov     x6, #0x0101010101010101
    mov     x7, #0x8080808080808080
.Lsl_align:
    cbz     x1, .Lsl_over
    tst     x0, #7
    b.eq    .Lsl_word
    ldtrb   w3, [x0]
    add     x0, x0, #1
    cbz     w3, .Lsl_nul_byte
    sub     x1, x1, #1
    b       .Lsl_align
.Lsl_word:
    cmp     x1, #8
    b.lo    .Lsl_tail
    ldtr    x3, [x0]
    sub     x5, x3, x6
    bic     x5, x5, x3
    ands    x5, x5, x7
    b.ne    .Lsl_word_nul
    add     x0, x0, #8
    sub     x1, x1, #8
    b       .Lsl_word
.Lsl_word_nul:
    rbit    x5, x5
    clz     x5, x5
    lsr     x5, x5, #3
    add     x0, x0, x5
    sub     x0, x0, x2
    ret
.Lsl_tail:
    cbz     x1, .Lsl_over
    ldtrb   w3, [x0]
    add     x0, x0, #1
    cbz     w3, .Lsl_nul_byte
    sub     x1, x1, #1
    b       .Lsl_tail
.Lsl_nul_byte:
    sub     x0, x0, x2
    sub     x0, x0, #1
    ret
.Lsl_over:
    sub     x0, x0, x2
    add     x0, x0, #1
    ret

    // size_t __strncpy_from_user(char *dst, const char *src, size_t max):
    // 8-byte SWAR single-pass copy up to NUL or max via unprivileged LDTR (zero MSR PAN).
    // Returns length (< max+1) if NUL found, max+1 if not, or usize::MAX on fault.
    .globl __strncpy_from_user
__strncpy_from_user:
    bti     c
    mov     x4, x1
    mov     x6, #0x0101010101010101
    mov     x7, #0x8080808080808080
.Lsc_align:
    cbz     x2, .Lsc_over
    tst     x1, #7
    b.eq    .Lsc_word
    ldtrb   w3, [x1]
    add     x1, x1, #1
    cbz     w3, .Lsc_nul_byte
    strb    w3, [x0], #1
    sub     x2, x2, #1
    b       .Lsc_align
.Lsc_word:
    cmp     x2, #8
    b.lo    .Lsc_tail
    ldtr    x3, [x1]
    sub     x5, x3, x6
    bic     x5, x5, x3
    ands    x5, x5, x7
    b.ne    .Lsc_word_nul
    str     x3, [x0], #8
    add     x1, x1, #8
    sub     x2, x2, #8
    b       .Lsc_word
.Lsc_word_nul:
    rbit    x5, x5
    clz     x5, x5
    lsr     x5, x5, #3
    add     x1, x1, x5
.Lsc_wn_copy:
    cbz     x5, .Lsc_wn_done
    strb    w3, [x0], #1
    lsr     x3, x3, #8
    sub     x5, x5, #1
    b       .Lsc_wn_copy
.Lsc_wn_done:
    sub     x0, x1, x4
    ret
.Lsc_tail:
    cbz     x2, .Lsc_over
    ldtrb   w3, [x1]
    add     x1, x1, #1
    cbz     w3, .Lsc_nul_byte
    strb    w3, [x0], #1
    sub     x2, x2, #1
    b       .Lsc_tail
.Lsc_nul_byte:
    sub     x0, x1, x4
    sub     x0, x0, #1
    ret
.Lsc_over:
    sub     x0, x1, x4
    add     x0, x0, #1
    ret

    .globl __uaccess_end
__uaccess_end:
    // Fault fixups: restore PAN=1 (idempotent if faulting routine used LDTR/STTR).
    .globl __uaccess_fixup
__uaccess_fixup:
    bti     c
    pan_on
    mov     x0, x2
    cbnz    x0, 6f
    mov     x0, #1
6:  ret
    .globl __uaccess_fixup_strnlen
__uaccess_fixup_strnlen:
    bti     c
    pan_on
    mov     x0, #-1                 // no length is this: the caller sees EFAULT
    ret

    // ARMv8.4+ memory ops: 64-byte DC ZVA page zeroing / memset(0), prefetched
    // page copy, and 64-byte ldp/stp-unrolled memcpy/memset/memmove.
    .section .text.memops, "ax", @progbits
    .balign 16
    .globl __zero_page_zva
    .type __zero_page_zva, @function
__zero_page_zva:
    bti     c
    adrp    x9, DC_ZVA_64_OK
    ldrb    w9, [x9, :lo12:DC_ZVA_64_OK]
    cbz     w9, .Lzp_stp
    mov     x1, #4096
.Lzp_zva:
    dc      zva, x0
    add     x2, x0, #64
    dc      zva, x2
    add     x3, x0, #128
    dc      zva, x3
    add     x4, x0, #192
    dc      zva, x4
    add     x0, x0, #256
    subs    x1, x1, #256
    b.ne    .Lzp_zva
    ret
.Lzp_stp:
    mov     x1, #4096
.Lzp_stp_loop:
    stp     xzr, xzr, [x0]
    stp     xzr, xzr, [x0, #16]
    stp     xzr, xzr, [x0, #32]
    stp     xzr, xzr, [x0, #48]
    add     x0, x0, #64
    subs    x1, x1, #64
    b.ne    .Lzp_stp_loop
    ret
    .size __zero_page_zva, . - __zero_page_zva

    .balign 16
    .globl __copy_page_fast
    .type __copy_page_fast, @function
__copy_page_fast:
    bti     c
    prfm    pldl1strm, [x1]
    prfm    pldl1strm, [x1, #64]
    prfm    pldl1strm, [x1, #128]
    prfm    pldl1strm, [x1, #192]
    mov     x2, #4096
.Lcp_loop:
    prfm    pldl1strm, [x1, #256]
    ldp     x4, x5, [x1]
    ldp     x6, x7, [x1, #16]
    ldp     x8, x9, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x4, x5, [x0]
    stp     x6, x7, [x0, #16]
    stp     x8, x9, [x0, #32]
    stp     x10, x11, [x0, #48]
    add     x1, x1, #64
    add     x0, x0, #64
    subs    x2, x2, #64
    b.ne    .Lcp_loop
    ret
    .size __copy_page_fast, . - __copy_page_fast

    .balign 16
    .globl memcpy
    .type memcpy, @function
memcpy:
    bti     c
    mov     x3, x0
    cmp     x2, #16
    b.lo    .Lmc_tail
    cmp     x2, #64
    b.lo    .Lmc_16
.Lmc_64:
    ldp     x4, x5, [x1]
    ldp     x6, x7, [x1, #16]
    ldp     x8, x9, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x4, x5, [x3]
    stp     x6, x7, [x3, #16]
    stp     x8, x9, [x3, #32]
    stp     x10, x11, [x3, #48]
    add     x1, x1, #64
    add     x3, x3, #64
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    .Lmc_64
.Lmc_16:
    cmp     x2, #16
    b.lo    .Lmc_tail
.Lmc_16_loop:
    ldp     x4, x5, [x1], #16
    stp     x4, x5, [x3], #16
    sub     x2, x2, #16
    cmp     x2, #16
    b.hs    .Lmc_16_loop
.Lmc_tail:
    tbz     x2, #3, 1f
    ldr     x4, [x1], #8
    str     x4, [x3], #8
1:  tbz     x2, #2, 2f
    ldr     w4, [x1], #4
    str     w4, [x3], #4
2:  tbz     x2, #1, 3f
    ldrh    w4, [x1], #2
    strh    w4, [x3], #2
3:  tbz     x2, #0, 4f
    ldrb    w4, [x1]
    strb    w4, [x3]
4:  ret
    .size memcpy, . - memcpy

    .balign 16
    .globl memset
    .type memset, @function
memset:
    bti     c
    mov     x3, x0
    and     w4, w1, #0xff
    cbnz    w4, .Lms_nonzero
    cmp     x2, #256
    b.lo    .Lms_zero_fast
    adrp    x9, DC_ZVA_64_OK
    ldrb    w9, [x9, :lo12:DC_ZVA_64_OK]
    cbz     w9, .Lms_64
    // Align x3 up to 64-byte cache line for DC ZVA (x2 >= 256 so >= 64 bytes always available).
    ands    x5, x3, #63
    b.eq    .Lms_zva_loop
    mov     x6, #64
    sub     x5, x6, x5
    stp     xzr, xzr, [x3]
    stp     xzr, xzr, [x3, #16]
    stp     xzr, xzr, [x3, #32]
    stp     xzr, xzr, [x3, #48]
    add     x3, x3, x5
    sub     x2, x2, x5
.Lms_zva_loop:
    cmp     x2, #64
    b.lo    .Lms_16
    dc      zva, x3
    add     x3, x3, #64
    sub     x2, x2, #64
    b       .Lms_zva_loop
.Lms_nonzero:
    orr     w4, w4, w4, lsl #8
    orr     w4, w4, w4, lsl #16
    orr     x4, x4, x4, lsl #32
.Lms_zero_fast:
    cmp     x2, #16
    b.lo    .Lms_tail
    cmp     x2, #64
    b.lo    .Lms_16
.Lms_64:
    stp     x4, x4, [x3]
    stp     x4, x4, [x3, #16]
    stp     x4, x4, [x3, #32]
    stp     x4, x4, [x3, #48]
    add     x3, x3, #64
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    .Lms_64
.Lms_16:
    cmp     x2, #16
    b.lo    .Lms_tail
.Lms_16_loop:
    stp     x4, x4, [x3], #16
    sub     x2, x2, #16
    cmp     x2, #16
    b.hs    .Lms_16_loop
.Lms_tail:
    tbz     x2, #3, 1f
    str     x4, [x3], #8
1:  tbz     x2, #2, 2f
    str     w4, [x3], #4
2:  tbz     x2, #1, 3f
    strh    w4, [x3], #2
3:  tbz     x2, #0, 4f
    strb    w4, [x3]
4:  ret
    .size memset, . - memset

    .balign 16
    .globl memmove
    .type memmove, @function
memmove:
    bti     c
    cmp     x0, x1
    b.eq    .Lmm_ret
    sub     x4, x0, x1
    cmp     x4, x2
    b.hs    memcpy
    add     x3, x0, x2
    add     x1, x1, x2
    cmp     x2, #16
    b.lo    .Lmm_btail
    cmp     x2, #64
    b.lo    .Lmm_b16
.Lmm_b64:
    sub     x1, x1, #64
    sub     x3, x3, #64
    ldp     x10, x11, [x1, #48]
    ldp     x8, x9, [x1, #32]
    ldp     x6, x7, [x1, #16]
    ldp     x4, x5, [x1]
    stp     x10, x11, [x3, #48]
    stp     x8, x9, [x3, #32]
    stp     x6, x7, [x3, #16]
    stp     x4, x5, [x3]
    sub     x2, x2, #64
    cmp     x2, #64
    b.hs    .Lmm_b64
.Lmm_b16:
    cmp     x2, #16
    b.lo    .Lmm_btail
.Lmm_b16_loop:
    ldp     x4, x5, [x1, #-16]!
    stp     x4, x5, [x3, #-16]!
    sub     x2, x2, #16
    cmp     x2, #16
    b.hs    .Lmm_b16_loop
.Lmm_btail:
    tbz     x2, #3, 1f
    ldr     x4, [x1, #-8]!
    str     x4, [x3, #-8]!
1:  tbz     x2, #2, 2f
    ldr     w4, [x1, #-4]!
    str     w4, [x3, #-4]!
2:  tbz     x2, #1, 3f
    ldrh    w4, [x1, #-2]!
    strh    w4, [x3, #-2]!
3:  tbz     x2, #0, 4f
    ldrb    w4, [x1, #-1]
    strb    w4, [x3, #-1]
4:
.Lmm_ret:
    ret
    .size memmove, . - memmove
"#
);

verus! {

pub const USER_TOP: u64 = 0x0001_0000_0000_0000;

pub open spec fn spec_access_ok(addr: u64, len: usize) -> bool {
    addr < USER_TOP && (addr as int) + (len as int) <= (USER_TOP as int)
}

pub proof fn lemma_user_top_pow2()
    ensures
        USER_TOP == (1u64 << 48u64),
{
    assert(USER_TOP == (1u64 << 48u64)) by (bit_vector);
}

/// Verified `access_ok`: `[addr, addr + len)` lies strictly within `[0, USER_TOP)` without overflow.
fn user_range_ok(addr: u64, len: usize) -> (ok: bool)
    ensures
        ok <==> spec_access_ok(addr, len),
        ok ==> (addr as u64) + (len as u64) <= USER_TOP,
{
    if addr >= USER_TOP {
        return false;
    }
    let len64 = len as u64;
    match addr.checked_add(len64) {
        Some(end) => end <= USER_TOP,
        None => false,
    }
}

pub fn access_ok(addr: u64, len: usize) -> (ok: bool)
    ensures
        ok <==> spec_access_ok(addr, len),
        ok ==> (addr as u64) + (len as u64) <= USER_TOP,
{
    user_range_ok(addr, len)
}

/// Validate starting user address for C-string scan and compute bounded length up to `USER_TOP`.
pub fn max_cstr_window(addr: u64, max: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (addr != 0u64 && addr < USER_TOP),
        res.is_ok() ==> ({
            let bound = res.unwrap();
            bound <= max && spec_access_ok(addr, bound)
        }),
        res.is_err() ==> res.unwrap_err() == vfs::errno::EFAULT,
{
    if addr == 0 || !user_range_ok(addr, 1) {
        return Err(vfs::errno::EFAULT);
    }
    let rem = USER_TOP - addr;
    let max64 = max as u64;
    let bound = if max64 <= rem { max } else { rem as usize };
    Ok(bound)
}

pub open spec fn spec_pc_in_range(pc: u64, start: u64, end: u64) -> bool {
    start <= pc && pc < end
}

/// Check whether `pc` lies inside `[start, end)`.
pub fn pc_in_uaccess_range(pc: u64, start: u64, end: u64) -> (ok: bool)
    ensures
        ok <==> spec_pc_in_range(pc, start, end),
{
    pc >= start && pc < end
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct FaultDecision {
    pub handle: bool,
    pub write: bool,
    pub irqs_enabled: bool,
}

/// Classify an EL1 data abort during uaccess: reject kernel addresses, out-of-table PCs,
/// and PAN permission faults inside the PAN-toggled region (`pc < ldtr_start` with `PSTATE.PAN` still set).
/// Unprivileged `LDTR`/`STTR` routines (`pc >= ldtr_start`) intentionally execute with `PSTATE.PAN == 1`,
/// so permission faults there (e.g., CoW write fault on a read-only user page) must be resolved normally.
pub fn classify_uaccess_fault(
    far: u64,
    pc: u64,
    uaccess_start: u64,
    ldtr_start: u64,
    uaccess_end: u64,
    esr: u64,
    pstate: u64,
) -> (d: FaultDecision)
    ensures
        !d.handle <==> (
            far >= USER_TOP
                || !spec_pc_in_range(pc, uaccess_start, uaccess_end)
                || (pc < ldtr_start && (esr & 0x3cu64) == 0x0cu64 && (pstate & (1u64 << 22u64)) != 0u64)
        ),
        d.write <==> ((esr & (1u64 << 6u64)) != 0u64),
        d.irqs_enabled <==> ((pstate & (1u64 << 7u64)) == 0u64),
{
    let in_range = pc_in_uaccess_range(pc, uaccess_start, uaccess_end);
    let perm_fault = (esr & 0x3c) == 0x0c;
    let pan_set = (pstate & (1 << 22)) != 0;
    let pan_violation = pc < ldtr_start && perm_fault && pan_set;
    let write = (esr & (1 << 6)) != 0;
    let irqs_enabled = (pstate & (1 << 7)) == 0;
    if far >= USER_TOP || !in_range || pan_violation {
        FaultDecision { handle: false, write, irqs_enabled }
    } else {
        FaultDecision { handle: true, write, irqs_enabled }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UaccessOp {
    PcBounds,
    FixupPcs,
    StrnlenPc,
    CopyFromUser,
    CopyToUser,
    CopyFromUserArcPages,
    CopyFromUserVecs,
    CopyToUserArcSlices,
    CopyToUserVecSlices,
    StrnlenUser,
    StrncpyFromUser,
    SetDcZva64,
    IsDcZva64,
    FutexAtomicOp,
}

/// Consolidated exception-table uaccess assembly/linker TCB boundary.
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn uaccess_op(
    op: UaccessOp,
    a: u64,
    b: usize,
    dst: &mut [u8],
    src: &[u8],
    arc_pages_mut: &mut [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>],
    vecs_mut: &mut [alloc::vec::Vec<u8>],
    arc_slices: &[(Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>, usize, usize)],
    vec_slices: &[(alloc::vec::Vec<u8>, usize, usize)],
) -> (u64, u64)
    ensures
        op == UaccessOp::CopyFromUser ==> final(dst)@.len() == old(dst)@.len(),
        op == UaccessOp::StrncpyFromUser ==> final(dst)@.len() == old(dst)@.len(),
        op == UaccessOp::CopyFromUserArcPages ==> final(arc_pages_mut)@.len() == old(arc_pages_mut)@.len(),
        op == UaccessOp::CopyFromUserVecs ==> final(vecs_mut)@.len() == old(vecs_mut)@.len(),
{
    // SAFETY: linker/asm symbols defined in this module's `global_asm!`; callers
    // validate user ranges via `user_range_ok` / `max_cstr_window`, and any
    // fault inside `[__uaccess_start, __uaccess_end)` is handled via fixup.
    unsafe {
        let res = match op {
            UaccessOp::PcBounds => (
                &__uaccess_start as *const u8 as u64,
                &__uaccess_end as *const u8 as u64,
            ),
            UaccessOp::FixupPcs => (
                __uaccess_fixup_strnlen as *const () as usize as u64,
                __uaccess_fixup as *const () as usize as u64,
            ),
            UaccessOp::StrnlenPc => (
                __strnlen_user as *const () as usize as u64,
                &__uaccess_ldtr_start as *const u8 as u64,
            ),
            UaccessOp::CopyFromUser => (
                __copy_from_user(dst.as_mut_ptr(), a as *const u8, dst.len()) as u64,
                0,
            ),
            UaccessOp::CopyToUser => (
                __copy_to_user(a as *mut u8, src.as_ptr(), src.len()) as u64,
                0,
            ),
            UaccessOp::CopyFromUserArcPages => {
                let mut ents = [SgEnt { ptr: 0, len: 0 }; 16];
                let mut rem = b;
                let mut ucur = a;
                let mut i: usize = 0;
                let mut err: u64 = 0;
                while i < arc_pages_mut.len() && rem > 0 {
                    let end = (i + 16).min(arc_pages_mut.len());
                    let sub = &mut arc_pages_mut[i..end];
                    let mut n_e: usize = 0;
                    let mut chunk_bytes: usize = 0;
                    for slot in sub.iter_mut() {
                        if rem == 0 {
                            break;
                        }
                        let Some(ref mut arc) = slot else {
                            err = 1;
                            break;
                        };
                        let Some(v) = alloc::sync::Arc::get_mut(arc) else {
                            err = 1;
                            break;
                        };
                        let step = rem.min(4096);
                        if v.len() < step {
                            err = 1;
                            break;
                        }
                        ents[n_e] = SgEnt { ptr: v.as_mut_ptr() as usize, len: step };
                        n_e += 1;
                        chunk_bytes += step;
                        rem -= step;
                    }
                    if err != 0 {
                        break;
                    }
                    if n_e > 0 {
                        if __copy_user_sg(ucur, ents.as_ptr(), n_e, 0) != 0 {
                            err = 1;
                            break;
                        }
                        ucur = ucur.wrapping_add(chunk_bytes as u64);
                    }
                    i = end;
                }
                if rem > 0 {
                    err = 1;
                }
                (err, 0)
            }
            UaccessOp::CopyFromUserVecs => {
                let mut ents = [SgEnt { ptr: 0, len: 0 }; 16];
                let mut ucur = a;
                let mut i: usize = 0;
                let mut err: u64 = 0;
                while i < vecs_mut.len() {
                    let end = (i + 16).min(vecs_mut.len());
                    let sub = &mut vecs_mut[i..end];
                    let mut n_e: usize = 0;
                    let mut chunk_bytes: usize = 0;
                    for v in sub.iter_mut() {
                        let step = v.len();
                        if step > 0 {
                            ents[n_e] = SgEnt { ptr: v.as_mut_ptr() as usize, len: step };
                            n_e += 1;
                            chunk_bytes += step;
                        }
                    }
                    if n_e > 0 {
                        if __copy_user_sg(ucur, ents.as_ptr(), n_e, 0) != 0 {
                            err = 1;
                            break;
                        }
                        ucur = ucur.wrapping_add(chunk_bytes as u64);
                    }
                    i = end;
                }
                (err, 0)
            }
            UaccessOp::CopyToUserArcSlices => {
                let mut ents = [SgEnt { ptr: 0, len: 0 }; 16];
                let mut ucur = a;
                let mut n_e: usize = 0;
                let mut chunk_bytes: usize = 0;
                let mut err: u64 = 0;
                let zptr = ZERO_UACCESS_PAGE.as_ptr() as usize;
                for (opt, off, len) in arc_slices.iter() {
                    let mut left = *len;
                    let mut cur_off = *off;
                    if left == 0 {
                        continue;
                    }
                    match opt {
                        Some(p) if cur_off <= p.len() && left <= p.len() - cur_off => {
                            if n_e == 16 {
                                if __copy_user_sg(ucur, ents.as_ptr(), n_e, 1) != 0 {
                                    err = 1;
                                    break;
                                }
                                ucur = ucur.wrapping_add(chunk_bytes as u64);
                                n_e = 0;
                                chunk_bytes = 0;
                            }
                            ents[n_e] = SgEnt { ptr: p.as_ptr().add(cur_off) as usize, len: left };
                            n_e += 1;
                            chunk_bytes += left;
                        }
                        _ => {
                            while left > 0 {
                                if n_e == 16 {
                                    if __copy_user_sg(ucur, ents.as_ptr(), n_e, 1) != 0 {
                                        err = 1;
                                        break;
                                    }
                                    ucur = ucur.wrapping_add(chunk_bytes as u64);
                                    n_e = 0;
                                    chunk_bytes = 0;
                                }
                                let step = left.min(4096);
                                ents[n_e] = SgEnt { ptr: zptr, len: step };
                                n_e += 1;
                                chunk_bytes += step;
                                left -= step;
                                cur_off += step;
                            }
                            if err != 0 {
                                break;
                            }
                        }
                    }
                }
                if err == 0 && n_e > 0 {
                    if __copy_user_sg(ucur, ents.as_ptr(), n_e, 1) != 0 {
                        err = 1;
                    }
                }
                (err, 0)
            }
            UaccessOp::CopyToUserVecSlices => {
                let mut ents = [SgEnt { ptr: 0, len: 0 }; 16];
                let mut ucur = a;
                let mut n_e: usize = 0;
                let mut chunk_bytes: usize = 0;
                let mut err: u64 = 0;
                for (v, start, end) in vec_slices.iter() {
                    if *start < *end && *end <= v.len() {
                        if n_e == 16 {
                            if __copy_user_sg(ucur, ents.as_ptr(), n_e, 1) != 0 {
                                err = 1;
                                break;
                            }
                            ucur = ucur.wrapping_add(chunk_bytes as u64);
                            n_e = 0;
                            chunk_bytes = 0;
                        }
                        let step = *end - *start;
                        ents[n_e] = SgEnt { ptr: v.as_ptr().add(*start) as usize, len: step };
                        n_e += 1;
                        chunk_bytes += step;
                    }
                }
                if err == 0 && n_e > 0 {
                    if __copy_user_sg(ucur, ents.as_ptr(), n_e, 1) != 0 {
                        err = 1;
                    }
                }
                (err, 0)
            }
            UaccessOp::StrnlenUser => (
                __strnlen_user(a as *const u8, b) as u64,
                0,
            ),
            UaccessOp::StrncpyFromUser => (
                __strncpy_from_user(dst.as_mut_ptr(), a as *const u8, b) as u64,
                0,
            ),
            UaccessOp::SetDcZva64 => {
                DC_ZVA_64_OK = 1;
                (0, 0)
            }
            UaccessOp::IsDcZva64 => (
                if DC_ZVA_64_OK != 0 { 1 } else { 0 },
                0,
            ),
            UaccessOp::FutexAtomicOp => {
                let oparg = if src.len() >= 4 {
                    u32::from_le_bytes([src[0], src[1], src[2], src[3]])
                } else {
                    0
                };
                let mut oldval: u32 = 0;
                let rc = __futex_atomic_op_inuser(a, b as u32, oparg, &mut oldval as *mut u32);
                (rc, oldval as u64)
            }
        };
        extern "C" {
            fn __copy_from_user(dst: *mut u8, src: *const u8, n: usize) -> usize;
            fn __copy_to_user(dst: *mut u8, src: *const u8, n: usize) -> usize;
            fn __copy_user_sg(uaddr: u64, ents: *const SgEnt, n_ents: usize, dir: usize) -> usize;
            fn __strnlen_user(s: *const u8, max: usize) -> usize;
            fn __strncpy_from_user(dst: *mut u8, src: *const u8, max: usize) -> usize;
            fn __futex_atomic_op_inuser(uaddr: u64, op: u32, oparg: u32, oldval_out: *mut u32) -> u64;
            static __uaccess_start: u8;
            static __uaccess_ldtr_start: u8;
            static __uaccess_end: u8;
            fn __uaccess_fixup();
            fn __uaccess_fixup_strnlen();
        }
        res
    }
}

/// Consolidated typed `Copy` user read/write TCB boundary over `copy_from_user` / `copy_to_user`.
#[verifier::external_body]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn raw_val_op<T: Copy>(addr: u64, write_v: Option<&T>) -> Result<Option<T>, ()> {
    match write_v {
        Some(v) => {
            // SAFETY: T is plain Copy data; `copy_to_user` checks `access_ok` and handles faults.
            let b = unsafe {
                core::slice::from_raw_parts(v as *const T as *const u8, core::mem::size_of::<T>())
            };
            copy_to_user(addr, b)?;
            Ok(None)
        }
        None => {
            let mut v = core::mem::MaybeUninit::<T>::uninit();
            // SAFETY: T is plain Copy data; every byte is initialized by `copy_from_user` on Ok.
            let b = unsafe {
                core::slice::from_raw_parts_mut(v.as_mut_ptr() as *mut u8, core::mem::size_of::<T>())
            };
            copy_from_user(b, addr)?;
            // SAFETY: `copy_from_user` returned `Ok(())`, so all `size_of::<T>()` bytes are initialized.
            Ok(Some(unsafe { v.assume_init() }))
        }
    }
}

fn uaccess_pc_bounds() -> (u64, u64) {
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    uaccess_op(UaccessOp::PcBounds, 0, 0, &mut empty, &[], &mut empty_ap, &mut empty_v, &[], &[])
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn raw_copy_from_user(dst: &mut [u8], src: u64) -> (left: usize)
    requires
        spec_access_ok(src, dst@.len() as usize),
    ensures
        old(dst)@.len() == final(dst)@.len(),
{
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (left, _) = uaccess_op(UaccessOp::CopyFromUser, src, 0, dst, &[], &mut empty_ap, &mut empty_v, &[], &[]);
    left as usize
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
fn raw_copy_to_user(dst: u64, src: &[u8]) -> usize
    requires
        spec_access_ok(dst, src@.len() as usize),
{
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (left, _) = uaccess_op(UaccessOp::CopyToUser, dst, 0, &mut empty, src, &mut empty_ap, &mut empty_v, &[], &[]);
    left as usize
}

fn raw_strnlen_user(addr: u64, max: usize) -> usize
    requires
        addr != 0u64,
        spec_access_ok(addr, max),
{
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (n, _) = uaccess_op(UaccessOp::StrnlenUser, addr, max, &mut empty, &[], &mut empty_ap, &mut empty_v, &[], &[]);
    n as usize
}

/// ARMv8.4-A+ mandatory PAN setup + `DC ZVA` 64-byte cache-line probe.
/// Clears `SCTLR_EL1.SPAN` so exceptions to EL1 automatically set `PSTATE.PAN`,
/// and enables `PSTATE.PAN=1` immediately.
pub fn enable_pan() {
    let sctlr = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadSctlrEl1, 0) & !(1u64 << 23);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::WriteSctlrEl1, sctlr);
    let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::EnablePan, 0);
    // Enable DC ZVA 64-byte fast zeroing if DZP==0 (bit 4) and BS==4 (4 << 4 = 64B).
    let dczid = crate::sysreg::cpu_op(crate::sysreg::CpuOp::ReadDczidEl0, 0);
    if (dczid & 0x1fu64) == 4u64 {
        let mut empty: [u8; 0] = [];
        let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
        let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
        let _ = uaccess_op(UaccessOp::SetDcZva64, 0, 0, &mut empty, &[], &mut empty_ap, &mut empty_v, &[], &[]);
    }
}

pub fn is_pan_enabled() -> bool {
    true
}

pub fn is_dc_zva_64_enabled() -> bool {
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    uaccess_op(UaccessOp::IsDcZva64, 0, 0, &mut empty, &[], &mut empty_ap, &mut empty_v, &[], &[]).0 != 0
}

/// `copy_from_user()`: Err(()) is -EFAULT.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_from_user(dst: &mut [u8], src: u64) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(src, old(dst)@.len() as usize) ==> res.is_err(),
        old(dst)@.len() == final(dst)@.len(),
{
    if !user_range_ok(src, dst.len()) {
        crate::sysreg::spec_barrier();
        return Err(());
    }
    let left = raw_copy_from_user(dst, src);
    if left == 0 { Ok(()) } else { Err(()) }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_to_user(dst: u64, src: &[u8]) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(dst, src@.len() as usize) ==> res.is_err(),
{
    if !user_range_ok(dst, src.len()) {
        crate::sysreg::spec_barrier();
        return Err(());
    }
    let left = raw_copy_to_user(dst, src);
    if left == 0 { Ok(()) } else { Err(()) }
}

/// Batched `copy_from_user()` into up to N unique 4 KiB `Arc<Vec<u8>>` pages
/// (toggling ARM64 PAN once per 16-page batch).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_from_user_arc_pages(
    pages: &mut [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>],
    src: u64,
    total: usize,
) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(src, total) ==> res.is_err(),
        old(pages)@.len() == final(pages)@.len(),
{
    if !user_range_ok(src, total) {
        return Err(());
    }
    if total == 0 {
        return Ok(());
    }
    let mut empty: [u8; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyFromUserArcPages,
        src,
        total,
        &mut empty,
        &[],
        pages,
        &mut empty_v,
        &[],
        &[],
    );
    if err == 0 { Ok(()) } else { Err(()) }
}

/// Batched `copy_from_user()` into a slice of `Vec<u8>` buffers
/// (toggling ARM64 PAN once per 16-buffer batch).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_from_user_vecs(
    vecs: &mut [alloc::vec::Vec<u8>],
    src: u64,
    total: usize,
) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(src, total) ==> res.is_err(),
        old(vecs)@.len() == final(vecs)@.len(),
{
    if !user_range_ok(src, total) {
        return Err(());
    }
    if total == 0 {
        return Ok(());
    }
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyFromUserVecs,
        src,
        total,
        &mut empty,
        &[],
        &mut empty_ap,
        vecs,
        &[],
        &[],
    );
    if err == 0 { Ok(()) } else { Err(()) }
}

/// Batched `copy_to_user()` from `(Option<Arc<Vec<u8>>>, off, len)` slices
/// (toggling ARM64 PAN once per 16-slice batch; `None` entries emit zeroes).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_to_user_arc_slices(
    dst: u64,
    slices: &[(Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>, usize, usize)],
    total: usize,
) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(dst, total) ==> res.is_err(),
{
    if !user_range_ok(dst, total) {
        return Err(());
    }
    if total == 0 {
        return Ok(());
    }
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyToUserArcSlices,
        dst,
        total,
        &mut empty,
        &[],
        &mut empty_ap,
        &mut empty_v,
        slices,
        &[],
    );
    if err == 0 { Ok(()) } else { Err(()) }
}

/// Batched `copy_to_user()` from `(Vec<u8>, start, end)` slices
/// (toggling ARM64 PAN once per 16-slice batch).
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_to_user_vec_slices(
    dst: u64,
    slices: &[(alloc::vec::Vec<u8>, usize, usize)],
    total: usize,
) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(dst, total) ==> res.is_err(),
{
    if !user_range_ok(dst, total) {
        return Err(());
    }
    if total == 0 {
        return Ok(());
    }
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyToUserVecSlices,
        dst,
        total,
        &mut empty,
        &[],
        &mut empty_ap,
        &mut empty_v,
        &[],
        slices,
    );
    if err == 0 { Ok(()) } else { Err(()) }
}

/// `strncpy_from_user()` into a String; EFAULT on a fault, ENAMETOOLONG if
/// there is no NUL within `max`.
pub fn read_cstr(addr: u64, max: usize) -> (res: Result<alloc::string::String, i32>)
    ensures
        (addr == 0u64 || addr >= USER_TOP) ==> res.is_err(),
{
    let bound = max_cstr_window(addr, max)?;
    let n = raw_strnlen_user(addr, bound);
    if n == usize::MAX {
        return Err(vfs::errno::EFAULT);
    }
    if n > bound {
        return Err(vfs::errno::ENAMETOOLONG);
    }
    let mut v = vfs::vops::vec_zeroed(n);
    match copy_from_user(&mut v, addr) {
        Ok(()) => {}
        Err(()) => return Err(vfs::errno::EFAULT),
    }
    vfs::vops::bytes_to_utf8_string(v)
}

fn raw_strncpy_from_user(dst: &mut [u8], src: u64, max: usize) -> (n: usize)
    requires
        src != 0u64,
        max <= old(dst)@.len(),
        spec_access_ok(src, max),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (n, _) = uaccess_op(UaccessOp::StrncpyFromUser, src, max, dst, &[], &mut empty_ap, &mut empty_v, &[], &[]);
    n as usize
}

/// Zero-allocation single-pass `strncpy_from_user()` into a caller-provided stack buffer `buf`.
/// Returns `Ok(Some(s))` if the string fits in `buf`, `Ok(None)` if it is longer than
/// `buf.len()` (caller should fall back to `read_cstr`), or `Err(errno)` on fault/overflow/invalid UTF-8.
pub fn read_cstr_buf<'a>(addr: u64, buf: &'a mut [u8], max: usize) -> (res: Result<Option<&'a str>, i32>)
    ensures
        (addr == 0u64 || addr >= USER_TOP) ==> res.is_err(),
{
    let bound = max_cstr_window(addr, max)?;
    let blen = buf.len();
    let limit = if bound < blen { bound } else { blen };
    let n = raw_strncpy_from_user(buf, addr, limit);
    if n == usize::MAX {
        return Err(vfs::errno::EFAULT);
    }
    if n > limit {
        if limit == bound {
            return Err(vfs::errno::ENAMETOOLONG);
        }
        return Ok(None);
    }
    if n == 0 {
        return Ok(Some(""));
    }
    let s = vfs::vops::bytes_as_utf8_str(&buf[..n])?;
    Ok(Some(s))
}

/// Security theorem: every user address range passing `spec_access_ok(addr, len)`
/// lies strictly below `USER_TOP` (TTBR0 space, bit 48..63 clear) and never wraps
/// or aliases the kernel TTBR1 address space (`>= 0xffff_0000_0000_0000`).
pub proof fn theorem_user_kernel_va_disjoint(addr: u64, len: usize)
    requires
        spec_access_ok(addr, len),
    ensures
        (addr as int) + (len as int) <= (USER_TOP as int),
        addr < 0xffff_0000_0000_0000u64,
        (addr as int) + (len as int) < (0xffff_0000_0000_0000u64 as int),
{
    assert(USER_TOP <= 0x0001_0000_0000_0000u64);
}

pub fn read_val<T: Copy>(addr: u64) -> (res: Result<T, ()>)
    ensures
        addr >= USER_TOP ==> res.is_err(),
{
    if addr >= USER_TOP {
        return Err(());
    }
    match raw_val_op::<T>(addr, None)? {
        Some(v) => Ok(v),
        None => Err(()),
    }
}

pub fn write_val<T: Copy>(addr: u64, v: &T) -> (res: Result<(), ()>)
    ensures
        addr >= USER_TOP ==> res.is_err(),
{
    if addr >= USER_TOP {
        return Err(());
    }
    let _ = raw_val_op::<T>(addr, Some(v))?;
    Ok(())
}

/// Atomically perform a 32-bit `FUTEX_WAKE_OP` RMW operation on aligned user word `uaddr`.
pub fn futex_atomic_op(uaddr: u64, op_code: u32, oparg: u32) -> (res: Result<u32, i32>)
    ensures
        uaddr >= USER_TOP ==> res.is_err(),
{
    if op_code > 4 {
        return Err(vfs::errno::ENOSYS);
    }
    if (uaddr & 3) != 0 || !access_ok(uaddr, 4) {
        return Err(vfs::errno::EFAULT);
    }
    let oparg_bytes: [u8; 4] = [
        (oparg & 0xff) as u8,
        ((oparg >> 8) & 0xff) as u8,
        ((oparg >> 16) & 0xff) as u8,
        ((oparg >> 24) & 0xff) as u8,
    ];
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (rc, oldval) = uaccess_op(
        UaccessOp::FutexAtomicOp,
        uaddr,
        op_code as usize,
        &mut empty,
        &oparg_bytes,
        &mut empty_ap,
        &mut empty_v,
        &[],
        &[],
    );
    if rc == 0 {
        Ok(oldval as u32)
    } else if rc == 2 {
        Err(vfs::errno::EAGAIN)
    } else {
        Err(vfs::errno::EFAULT)
    }
}

/// Called for a data abort at EL1. True if handled (return and retry, or
/// resume at the fixup); false means it is an oops.
pub fn kernel_fault(regs: &mut PtRegs, far: u64, esr: u64) -> bool {
    let (s, e) = uaccess_pc_bounds();
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (strnlen_pc, ldtr_start) = uaccess_op(UaccessOp::StrnlenPc, 0, 0, &mut empty, &[], &mut empty_ap, &mut empty_v, &[], &[]);
    let d = classify_uaccess_fault(far, regs.user_regs.pc, s, ldtr_start, e, esr, regs.user_regs.pstate);
    if !d.handle {
        return false;
    }
    // do_page_fault() may sleep (mm.lock(), disk read): only invoke it if the
    // faulting context had IRQs enabled AND was not in atomic context
    // (preempt_count == 0, no spinlocks held, not in hardirq). Otherwise jump
    // straight to the uaccess exception fixup (-EFAULT).
    let can_fault = d.irqs_enabled && !crate::sched::in_atomic_uaccess();
    let ok = if can_fault {
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::EnableIrqs, 0);
        let res = crate::usermm::handle_fault(far, d.write, false).is_ok();
        let _ = crate::sysreg::cpu_op(crate::sysreg::CpuOp::DisableIrqs, 0);
        res
    } else {
        false
    };
    if ok {
        return true; // mapped now: retry the load or store
    }
    let (fix_strnlen, fix_copy) = uaccess_op(UaccessOp::FixupPcs, 0, 0, &mut empty, &[], &mut empty_ap, &mut empty_v, &[], &[]);
    let strnlen = regs.user_regs.pc >= strnlen_pc;
    regs.user_regs.pc = if strnlen { fix_strnlen } else { fix_copy };
    true
}

} // verus!
