// SPDX-License-Identifier: Apache-2.0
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
    cmp     x2, #128
    b.lo    .Lcfu_check64
    prfm    pldl1keep, [x1]
    prfm    pldl1keep, [x1, #128]
    prfm    pldl1keep, [x1, #256]
.Lcfu_128:
    prfm    pldl1keep, [x1, #384]
    ldp     x3, x4, [x1]
    ldp     x5, x6, [x1, #16]
    ldp     x7, x8, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x3, x4, [x0]
    stp     x5, x6, [x0, #16]
    stp     x7, x8, [x0, #32]
    stp     x10, x11, [x0, #48]
    ldp     x3, x4, [x1, #64]
    ldp     x5, x6, [x1, #80]
    ldp     x7, x8, [x1, #96]
    ldp     x10, x11, [x1, #112]
    stp     x3, x4, [x0, #64]
    stp     x5, x6, [x0, #80]
    stp     x7, x8, [x0, #96]
    stp     x10, x11, [x0, #112]
    add     x1, x1, #128
    add     x0, x0, #128
    sub     x2, x2, #128
    cmp     x2, #128
    b.hs    .Lcfu_128
.Lcfu_check64:
    cmp     x2, #64
    b.lo    .Lcfu_16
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
    cmp     x2, #128
    b.lo    .Lctu_check64
    prfm    pldl1keep, [x1]
    prfm    pldl1keep, [x1, #128]
    prfm    pldl1keep, [x1, #256]
.Lctu_128:
    prfm    pldl1keep, [x1, #384]
    ldp     x3, x4, [x1]
    ldp     x5, x6, [x1, #16]
    ldp     x7, x8, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x3, x4, [x0]
    stp     x5, x6, [x0, #16]
    stp     x7, x8, [x0, #32]
    stp     x10, x11, [x0, #48]
    ldp     x3, x4, [x1, #64]
    ldp     x5, x6, [x1, #80]
    ldp     x7, x8, [x1, #96]
    ldp     x10, x11, [x1, #112]
    stp     x3, x4, [x0, #64]
    stp     x5, x6, [x0, #80]
    stp     x7, x8, [x0, #96]
    stp     x10, x11, [x0, #112]
    add     x1, x1, #128
    add     x0, x0, #128
    sub     x2, x2, #128
    cmp     x2, #128
    b.hs    .Lctu_128
.Lctu_check64:
    cmp     x2, #64
    b.lo    .Lctu_16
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
    cmp     x2, #128
    b.lo    .Lsg_64
    prfm    pldl1keep, [x1]
    prfm    pldl1keep, [x1, #128]
    prfm    pldl1keep, [x1, #256]
.Lsg_128:
    prfm    pldl1keep, [x1, #384]
    ldp     x3, x4, [x1]
    ldp     x5, x6, [x1, #16]
    ldp     x7, x8, [x1, #32]
    ldp     x10, x11, [x1, #48]
    stp     x3, x4, [x0]
    stp     x5, x6, [x0, #16]
    stp     x7, x8, [x0, #32]
    stp     x10, x11, [x0, #48]
    ldp     x3, x4, [x1, #64]
    ldp     x5, x6, [x1, #80]
    ldp     x7, x8, [x1, #96]
    ldp     x10, x11, [x1, #112]
    stp     x3, x4, [x0, #64]
    stp     x5, x6, [x0, #80]
    stp     x7, x8, [x0, #96]
    stp     x10, x11, [x0, #112]
    add     x1, x1, #128
    add     x0, x0, #128
    sub     x2, x2, #128
    cmp     x2, #128
    b.hs    .Lsg_128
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

    // u64 __futex_cmpxchg_u32_inuser(u64 uaddr, u32 expected, u32 newval, u32 *oldval_out):
    // Atomically: old = *uaddr; if old == expected then *uaddr = newval; *oldval_out = old.
    // Returns 0 on CAS success, 3 on CAS mismatch (*oldval_out = old), 1 on user fault
    // (via __uaccess_fixup), 2 on LL/SC exhaustion (-EAGAIN).
    .globl __futex_cmpxchg_u32_inuser
__futex_cmpxchg_u32_inuser:
    bti     c
    mov     w4, w2
    mov     x2, #1
    mov     w5, #128
    pan_off
    prfm    pstl1strm, [x0]
.Lfcmpx_loop:
    ldaxr   w6, [x0]
    cmp     w6, w1
    b.ne    .Lfcmpx_mismatch
    stlxr   w8, w4, [x0]
    cbz     w8, .Lfcmpx_ok
    subs    w5, w5, #1
    b.ne    .Lfcmpx_loop
    clrex
    pan_on
    mov     x0, #2
    ret
.Lfcmpx_mismatch:
    clrex
    pan_on
    str     w6, [x3]
    mov     x0, #3
    ret
.Lfcmpx_ok:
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
    cmp     x2, #128
    b.hi    .Lcfu_pan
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
    cmp     x2, #128
    b.hi    .Lctu_pan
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

pub open spec fn spec_untagged_user_va(addr: u64) -> u64 {
    if (addr & (1u64 << 55u64)) == 0u64 {
        addr & 0x00ff_ffff_ffff_ffffu64
    } else {
        addr
    }
}

pub open spec fn spec_access_ok(addr: u64, len: usize) -> bool {
    let ua = spec_untagged_user_va(addr);
    ua < USER_TOP && (ua as int) + (len as int) <= (USER_TOP as int)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn untagged_user_va(addr: u64) -> (out: u64)
    ensures
        out == spec_untagged_user_va(addr),
        spec_untagged_user_va(out) == out,
        out < USER_TOP ==> addr < 0xffff_0000_0000_0000u64,
{
    let out = if (addr & (1u64 << 55u64)) == 0u64 {
        addr & 0x00ff_ffff_ffff_ffffu64
    } else {
        addr
    };
    proof {
        assert(
            out == spec_untagged_user_va(addr)
                && spec_untagged_user_va(out) == out
                && (out < USER_TOP ==> addr < 0xffff_0000_0000_0000u64)
        ) by (bit_vector)
            requires
                USER_TOP == 0x0001_0000_0000_0000u64,
                out == (if (addr & (1u64 << 55u64)) == 0u64 { addr & 0x00ff_ffff_ffff_ffffu64 } else { addr });
    }
    out
}

pub proof fn lemma_user_top_pow2()
    ensures
        USER_TOP == (1u64 << 48u64),
{
    assert(USER_TOP == (1u64 << 48u64)) by (bit_vector);
}

/// Verified `access_ok`: untagged `[ua, ua + len)` lies strictly within `[0, USER_TOP)` without overflow.
fn user_range_ok(addr: u64, len: usize) -> (ok: bool)
    ensures
        ok <==> spec_access_ok(addr, len),
        ok ==> addr < 0xffff_0000_0000_0000u64,
        ok ==> (spec_untagged_user_va(addr) as u64) + (len as u64) <= USER_TOP,
{
    let ua = untagged_user_va(addr);
    if ua >= USER_TOP {
        return false;
    }
    let len64 = len as u64;
    match ua.checked_add(len64) {
        Some(end) => end <= USER_TOP,
        None => false,
    }
}

pub fn access_ok(addr: u64, len: usize) -> (ok: bool)
    ensures
        ok <==> spec_access_ok(addr, len),
        ok ==> addr < 0xffff_0000_0000_0000u64,
        ok ==> (spec_untagged_user_va(addr) as u64) + (len as u64) <= USER_TOP,
{
    user_range_ok(addr, len)
}

/// Validate starting user address for C-string scan and compute bounded length up to `USER_TOP`.
pub fn max_cstr_window(addr: u64, max: usize) -> (res: Result<usize, i32>)
    ensures
        res.is_ok() <==> (spec_untagged_user_va(addr) != 0u64 && spec_untagged_user_va(addr) < USER_TOP),
        res.is_ok() ==> ({
            let bound = res.unwrap();
            let ua = spec_untagged_user_va(addr);
            bound <= max && spec_access_ok(addr, bound) && spec_access_ok(ua, bound)
        }),
        res.is_err() ==> res.unwrap_err() == vfs::errno::EFAULT,
{
    let ua = untagged_user_va(addr);
    if ua == 0 || !user_range_ok(ua, 1) {
        return Err(vfs::errno::EFAULT);
    }
    let rem = USER_TOP - ua;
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
    CopyFromUserNewPage4k,
    CopyFromUserVecs,
    CopyToUserArcSlices,
    CopyToUserVecSlices,
    StrnlenUser,
    StrncpyFromUser,
    SetDcZva64,
    IsDcZva64,
    FutexAtomicOp,
    FutexCmpxchg,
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
    requires
        op == UaccessOp::CopyFromUser ==> spec_access_ok(a, old(dst)@.len() as usize),
        op == UaccessOp::CopyToUser ==> spec_access_ok(a, src@.len() as usize),
        op == UaccessOp::CopyFromUserArcPages ==> spec_access_ok(a, b),
        op == UaccessOp::CopyFromUserNewPage4k ==> (spec_access_ok(a, 4096usize) && old(arc_pages_mut)@.len() >= 1usize),
        op == UaccessOp::CopyFromUserVecs ==> spec_access_ok(a, b),
        op == UaccessOp::CopyToUserArcSlices ==> spec_access_ok(a, b),
        op == UaccessOp::CopyToUserVecSlices ==> spec_access_ok(a, b),
        op == UaccessOp::StrnlenUser ==> (a != 0u64 && spec_access_ok(a, b)),
        op == UaccessOp::StrncpyFromUser ==> (a != 0u64 && b <= old(dst)@.len() && spec_access_ok(a, b)),
        op == UaccessOp::FutexAtomicOp ==> ((a & 3u64) == 0u64 && spec_access_ok(a, 4usize) && b <= 4usize && src@.len() >= 4),
        op == UaccessOp::FutexCmpxchg ==> ((a & 3u64) == 0u64 && spec_access_ok(a, 4usize) && b <= (u32::MAX as usize) && src@.len() >= 4),
    ensures
        op == UaccessOp::CopyFromUser ==> final(dst)@.len() == old(dst)@.len(),
        op == UaccessOp::StrncpyFromUser ==> final(dst)@.len() == old(dst)@.len(),
        op == UaccessOp::CopyFromUserArcPages ==> final(arc_pages_mut)@.len() == old(arc_pages_mut)@.len(),
        op == UaccessOp::CopyFromUserNewPage4k ==> final(arc_pages_mut)@.len() == old(arc_pages_mut)@.len(),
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
            UaccessOp::CopyFromUserNewPage4k => {
                if arc_pages_mut.is_empty() {
                    (1, 0)
                } else {
                    let mut v = alloc::vec::Vec::<u8>::with_capacity(4096);
                    let left = __copy_from_user(v.as_mut_ptr(), a as *const u8, 4096);
                    if left == 0 {
                        v.set_len(4096);
                        arc_pages_mut[0] = Some(alloc::sync::Arc::new(v));
                        (0, 0)
                    } else {
                        (1, 0)
                    }
                }
            }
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
                    let mut new_vecs: [Option<alloc::vec::Vec<u8>>; 16] = [
                        None, None, None, None, None, None, None, None,
                        None, None, None, None, None, None, None, None,
                    ];
                    let mut new_slots: [usize; 16] = [usize::MAX; 16];
                    let mut n_new: usize = 0;
                    for (si, slot) in sub.iter_mut().enumerate() {
                        if rem == 0 {
                            break;
                        }
                        let step = rem.min(4096);
                        if let Some(ref mut arc) = slot {
                            let Some(v) = alloc::sync::Arc::get_mut(arc) else {
                                err = 1;
                                break;
                            };
                            if v.len() < step {
                                err = 1;
                                break;
                            }
                            ents[n_e] = SgEnt { ptr: v.as_mut_ptr() as usize, len: step };
                        } else if step == 4096 {
                            let mut v = alloc::vec::Vec::<u8>::with_capacity(4096);
                            ents[n_e] = SgEnt { ptr: v.as_mut_ptr() as usize, len: 4096 };
                            new_vecs[n_new] = Some(v);
                            new_slots[n_new] = si;
                            n_new += 1;
                        } else {
                            err = 1;
                            break;
                        }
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
                        for ni in 0..n_new {
                            if let Some(mut v) = new_vecs[ni].take() {
                                v.set_len(4096);
                                sub[new_slots[ni]] = Some(alloc::sync::Arc::new(v));
                            }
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
            UaccessOp::FutexCmpxchg => {
                let newval = if src.len() >= 4 {
                    u32::from_le_bytes([src[0], src[1], src[2], src[3]])
                } else {
                    0
                };
                let mut oldval: u32 = 0;
                let rc = __futex_cmpxchg_u32_inuser(a, b as u32, newval, &mut oldval as *mut u32);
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
            fn __futex_cmpxchg_u32_inuser(uaddr: u64, expected: u32, newval: u32, oldval_out: *mut u32) -> u64;
            static __uaccess_start: u8;
            static __uaccess_ldtr_start: u8;
            static __uaccess_end: u8;
            fn __uaccess_fixup();
            fn __uaccess_fixup_strnlen();
        }
        res
    }
}

/// Trait for types that can be safely serialized to/from user memory via explicit
/// little-endian byte encoding/decoding (no raw pointer casts or uninitialized padding).
pub trait UserBytes: Sized {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>)
        ensures
            spec_untagged_user_va(addr) >= USER_TOP ==> res.is_err(),
            res.is_ok() ==> addr < 0xffff_0000_0000_0000u64;

    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>)
        ensures
            spec_untagged_user_va(addr) >= USER_TOP ==> res.is_err(),
            res.is_ok() ==> addr < 0xffff_0000_0000_0000u64;
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_u16(b: &[u8], off: usize) -> (r: u16)
    requires
        off + 2usize <= b@.len(),
{
    (b[off] as u16) | ((b[off + 1] as u16) << 8u16)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_i16(b: &[u8], off: usize) -> (r: i16)
    requires
        off + 2usize <= b@.len(),
{
    #[verifier::truncate]
    let v = ub_get_u16(b, off) as i16;
    v
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_u32(b: &[u8], off: usize) -> (r: u32)
    requires
        off + 4usize <= b@.len(),
{
    (b[off] as u32)
        | ((b[off + 1] as u32) << 8u32)
        | ((b[off + 2] as u32) << 16u32)
        | ((b[off + 3] as u32) << 24u32)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_i32(b: &[u8], off: usize) -> (r: i32)
    requires
        off + 4usize <= b@.len(),
{
    #[verifier::truncate]
    let v = ub_get_u32(b, off) as i32;
    v
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_u64(b: &[u8], off: usize) -> (r: u64)
    requires
        off + 8usize <= b@.len(),
{
    (b[off] as u64)
        | ((b[off + 1] as u64) << 8u64)
        | ((b[off + 2] as u64) << 16u64)
        | ((b[off + 3] as u64) << 24u64)
        | ((b[off + 4] as u64) << 32u64)
        | ((b[off + 5] as u64) << 40u64)
        | ((b[off + 6] as u64) << 48u64)
        | ((b[off + 7] as u64) << 56u64)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_i64(b: &[u8], off: usize) -> (r: i64)
    requires
        off + 8usize <= b@.len(),
{
    #[verifier::truncate]
    let v = ub_get_u64(b, off) as i64;
    v
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_get_u128(b: &[u8], off: usize) -> (r: u128)
    requires
        off + 16usize <= b@.len(),
{
    let _ = b.len();
    let lo = ub_get_u64(b, off) as u128;
    let hi = ub_get_u64(b, off + 8) as u128;
    lo | (hi << 64u128)
}

pub(crate) fn ub_get_bytes(src: &[u8], off: usize, dst: &mut [u8])
    requires
        off + old(dst)@.len() <= src@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let _ = src.len();
    let n = dst.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            dst@.len() == n,
            src@.len() <= usize::MAX,
            off + n <= src@.len(),
        decreases n - i,
    {
        dst[i] = src[off + i];
        i += 1;
    }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_u16(b: &mut [u8], off: usize, v: u16)
    requires
        off + 2usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    #[verifier::truncate]
    let b0 = (v & 0xffu16) as u8;
    #[verifier::truncate]
    let b1 = ((v >> 8u16) & 0xffu16) as u8;
    b[off] = b0;
    b[off + 1] = b1;
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_i16(b: &mut [u8], off: usize, v: i16)
    requires
        off + 2usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    #[verifier::truncate]
    let u = v as u16;
    ub_put_u16(b, off, u);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_u32(b: &mut [u8], off: usize, v: u32)
    requires
        off + 4usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    #[verifier::truncate]
    let b0 = (v & 0xffu32) as u8;
    #[verifier::truncate]
    let b1 = ((v >> 8u32) & 0xffu32) as u8;
    #[verifier::truncate]
    let b2 = ((v >> 16u32) & 0xffu32) as u8;
    #[verifier::truncate]
    let b3 = ((v >> 24u32) & 0xffu32) as u8;
    b[off] = b0;
    b[off + 1] = b1;
    b[off + 2] = b2;
    b[off + 3] = b3;
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_i32(b: &mut [u8], off: usize, v: i32)
    requires
        off + 4usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    #[verifier::truncate]
    let u = v as u32;
    ub_put_u32(b, off, u);
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_u64(b: &mut [u8], off: usize, v: u64)
    requires
        off + 8usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    #[verifier::truncate]
    let b0 = (v & 0xffu64) as u8;
    #[verifier::truncate]
    let b1 = ((v >> 8u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b2 = ((v >> 16u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b3 = ((v >> 24u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b4 = ((v >> 32u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b5 = ((v >> 40u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b6 = ((v >> 48u64) & 0xffu64) as u8;
    #[verifier::truncate]
    let b7 = ((v >> 56u64) & 0xffu64) as u8;
    b[off] = b0;
    b[off + 1] = b1;
    b[off + 2] = b2;
    b[off + 3] = b3;
    b[off + 4] = b4;
    b[off + 5] = b5;
    b[off + 6] = b6;
    b[off + 7] = b7;
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_i64(b: &mut [u8], off: usize, v: i64)
    requires
        off + 8usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    #[verifier::truncate]
    let u = v as u64;
    ub_put_u64(b, off, u);
}

#[verifier::truncate]
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub(crate) fn ub_put_u128(b: &mut [u8], off: usize, v: u128)
    requires
        off + 16usize <= old(b)@.len(),
    ensures
        final(b)@.len() == old(b)@.len(),
{
    let _ = b.len();
    let lo = v as u64;
    let hi = (v >> 64u128) as u64;
    ub_put_u64(b, off, lo);
    ub_put_u64(b, off + 8, hi);
}

pub(crate) fn ub_put_bytes(dst: &mut [u8], off: usize, src: &[u8])
    requires
        off + src@.len() <= old(dst)@.len(),
    ensures
        final(dst)@.len() == old(dst)@.len(),
{
    let n = src.len();
    let _dlen = dst.len();
    let mut i: usize = 0;
    while i < n
        invariant
            0 <= i <= n,
            n == src@.len(),
            _dlen == dst@.len(),
            dst@.len() == old(dst)@.len(),
            off + n <= dst@.len(),
        decreases n - i,
    {
        dst[off + i] = src[i];
        i += 1;
    }
}

impl UserBytes for u8 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 1];
        copy_from_user(&mut b, addr)?;
        Ok(b[0])
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let b = [*self];
        copy_to_user(addr, &b)
    }
}

impl UserBytes for i8 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 1];
        copy_from_user(&mut b, addr)?;
        #[verifier::truncate]
        let v = b[0] as i8;
        Ok(v)
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        #[verifier::truncate]
        let u = *self as u8;
        let b = [u];
        copy_to_user(addr, &b)
    }
}

impl UserBytes for u16 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 2];
        copy_from_user(&mut b, addr)?;
        Ok(ub_get_u16(&b, 0))
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 2];
        ub_put_u16(&mut b, 0, *self);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for i16 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 2];
        copy_from_user(&mut b, addr)?;
        Ok(ub_get_i16(&b, 0))
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 2];
        ub_put_i16(&mut b, 0, *self);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for u32 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 4];
        copy_from_user(&mut b, addr)?;
        Ok(ub_get_u32(&b, 0))
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 4];
        ub_put_u32(&mut b, 0, *self);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for i32 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 4];
        copy_from_user(&mut b, addr)?;
        Ok(ub_get_i32(&b, 0))
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 4];
        ub_put_i32(&mut b, 0, *self);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for u64 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok(ub_get_u64(&b, 0))
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_u64(&mut b, 0, *self);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for i64 {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok(ub_get_i64(&b, 0))
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_i64(&mut b, 0, *self);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for usize {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let v = u64::read_from_user(addr)?;
        #[verifier::truncate]
        let r = v as usize;
        Ok(r)
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let v = *self as u64;
        v.write_to_user(addr)
    }
}

impl UserBytes for isize {
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let v = i64::read_from_user(addr)?;
        #[verifier::truncate]
        let r = v as isize;
        Ok(r)
    }
    #[cfg_attr(not(verus_keep_ghost), inline(always))]
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let v = *self as i64;
        v.write_to_user(addr)
    }
}

impl UserBytes for [u8; 16] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 16]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 20] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 20]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 24] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 24]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 32] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 32]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 64] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 64]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 68] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 68]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 80] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 80]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 120] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 120]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}
impl UserBytes for [u8; 128] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) { let mut b = [0u8; 128]; copy_from_user(&mut b, addr)?; Ok(b) }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) { copy_to_user(addr, self) }
}

impl UserBytes for [u16; 3] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 6];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u16(&b, 0), ub_get_u16(&b, 2), ub_get_u16(&b, 4)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 6];
        ub_put_u16(&mut b, 0, self[0]);
        ub_put_u16(&mut b, 2, self[1]);
        ub_put_u16(&mut b, 4, self[2]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u16; 6] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 12];
        copy_from_user(&mut b, addr)?;
        let mut out = [0u16; 6];
        let mut i: usize = 0;
        while i < 6
            invariant
                0 <= i <= 6usize,
                b@.len() == 12,
            decreases 6usize - i,
        {
            out[i] = ub_get_u16(&b, i * 2);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 12];
        let mut i: usize = 0;
        while i < 6
            invariant
                0 <= i <= 6usize,
                b@.len() == 12,
            decreases 6usize - i,
        {
            ub_put_u16(&mut b, i * 2, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u16; 4] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u16(&b, 0), ub_get_u16(&b, 2), ub_get_u16(&b, 4), ub_get_u16(&b, 6)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_u16(&mut b, 0, self[0]);
        ub_put_u16(&mut b, 2, self[1]);
        ub_put_u16(&mut b, 4, self[2]);
        ub_put_u16(&mut b, 6, self[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i32; 2] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_i32(&b, 0), ub_get_i32(&b, 4)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_i32(&mut b, 0, self[0]);
        ub_put_i32(&mut b, 4, self[1]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i32; 4] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_i32(&b, 0), ub_get_i32(&b, 4), ub_get_i32(&b, 8), ub_get_i32(&b, 12)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_i32(&mut b, 0, self[0]);
        ub_put_i32(&mut b, 4, self[1]);
        ub_put_i32(&mut b, 8, self[2]);
        ub_put_i32(&mut b, 12, self[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i32; 9] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 36];
        copy_from_user(&mut b, addr)?;
        let mut out = [0i32; 9];
        let mut i: usize = 0;
        while i < 9
            invariant
                0 <= i <= 9usize,
                b@.len() == 36,
            decreases 9usize - i,
        {
            out[i] = ub_get_i32(&b, i * 4);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 36];
        let mut i: usize = 0;
        while i < 9
            invariant
                0 <= i <= 9usize,
                b@.len() == 36,
            decreases 9usize - i,
        {
            ub_put_i32(&mut b, i * 4, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u32; 2] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u32(&b, 0), ub_get_u32(&b, 4)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_u32(&mut b, 0, self[0]);
        ub_put_u32(&mut b, 4, self[1]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u32; 3] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 12];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u32(&b, 0), ub_get_u32(&b, 4), ub_get_u32(&b, 8)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 12];
        ub_put_u32(&mut b, 0, self[0]);
        ub_put_u32(&mut b, 4, self[1]);
        ub_put_u32(&mut b, 8, self[2]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u32; 4] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u32(&b, 0), ub_get_u32(&b, 4), ub_get_u32(&b, 8), ub_get_u32(&b, 12)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_u32(&mut b, 0, self[0]);
        ub_put_u32(&mut b, 4, self[1]);
        ub_put_u32(&mut b, 8, self[2]);
        ub_put_u32(&mut b, 12, self[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i64; 2] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_i64(&b, 0), ub_get_i64(&b, 8)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_i64(&mut b, 0, self[0]);
        ub_put_i64(&mut b, 8, self[1]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i64; 4] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 32];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_i64(&b, 0), ub_get_i64(&b, 8), ub_get_i64(&b, 16), ub_get_i64(&b, 24)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 32];
        ub_put_i64(&mut b, 0, self[0]);
        ub_put_i64(&mut b, 8, self[1]);
        ub_put_i64(&mut b, 16, self[2]);
        ub_put_i64(&mut b, 24, self[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 2] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u64(&b, 0), ub_get_u64(&b, 8)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_u64(&mut b, 0, self[0]);
        ub_put_u64(&mut b, 8, self[1]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 3] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 24];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u64(&b, 0), ub_get_u64(&b, 8), ub_get_u64(&b, 16)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 24];
        ub_put_u64(&mut b, 0, self[0]);
        ub_put_u64(&mut b, 8, self[1]);
        ub_put_u64(&mut b, 16, self[2]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 4] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 32];
        copy_from_user(&mut b, addr)?;
        Ok([ub_get_u64(&b, 0), ub_get_u64(&b, 8), ub_get_u64(&b, 16), ub_get_u64(&b, 24)])
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 32];
        ub_put_u64(&mut b, 0, self[0]);
        ub_put_u64(&mut b, 8, self[1]);
        ub_put_u64(&mut b, 16, self[2]);
        ub_put_u64(&mut b, 24, self[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 7] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 56];
        copy_from_user(&mut b, addr)?;
        let mut out = [0u64; 7];
        let mut i: usize = 0;
        while i < 7
            invariant
                0 <= i <= 7usize,
                b@.len() == 56,
            decreases 7usize - i,
        {
            out[i] = ub_get_u64(&b, i * 8);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 56];
        let mut i: usize = 0;
        while i < 7
            invariant
                0 <= i <= 7usize,
                b@.len() == 56,
            decreases 7usize - i,
        {
            ub_put_u64(&mut b, i * 8, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i32; 10] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 40];
        copy_from_user(&mut b, addr)?;
        let mut out = [0i32; 10];
        let mut i: usize = 0;
        while i < 10
            invariant
                0 <= i <= 10usize,
                b@.len() == 40,
            decreases 10usize - i,
        {
            out[i] = ub_get_i32(&b, i * 4);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 40];
        let mut i: usize = 0;
        while i < 10
            invariant
                0 <= i <= 10usize,
                b@.len() == 40,
            decreases 10usize - i,
        {
            ub_put_i32(&mut b, i * 4, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 5] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 40];
        copy_from_user(&mut b, addr)?;
        let mut out = [0u64; 5];
        let mut i: usize = 0;
        while i < 5
            invariant
                0 <= i <= 5usize,
                b@.len() == 40,
            decreases 5usize - i,
        {
            out[i] = ub_get_u64(&b, i * 8);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 40];
        let mut i: usize = 0;
        while i < 5
            invariant
                0 <= i <= 5usize,
                b@.len() == 40,
            decreases 5usize - i,
        {
            ub_put_u64(&mut b, i * 8, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 6] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 48];
        copy_from_user(&mut b, addr)?;
        let mut out = [0u64; 6];
        let mut i: usize = 0;
        while i < 6
            invariant
                0 <= i <= 6usize,
                b@.len() == 48,
            decreases 6usize - i,
        {
            out[i] = ub_get_u64(&b, i * 8);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 48];
        let mut i: usize = 0;
        while i < 6
            invariant
                0 <= i <= 6usize,
                b@.len() == 48,
            decreases 6usize - i,
        {
            ub_put_u64(&mut b, i * 8, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 9] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 72];
        copy_from_user(&mut b, addr)?;
        let mut out = [0u64; 9];
        let mut i: usize = 0;
        while i < 9
            invariant
                0 <= i <= 9usize,
                b@.len() == 72,
            decreases 9usize - i,
        {
            out[i] = ub_get_u64(&b, i * 8);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 72];
        let mut i: usize = 0;
        while i < 9
            invariant
                0 <= i <= 9usize,
                b@.len() == 72,
            decreases 9usize - i,
        {
            ub_put_u64(&mut b, i * 8, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [u64; 18] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 144];
        copy_from_user(&mut b, addr)?;
        let mut out = [0u64; 18];
        let mut i: usize = 0;
        while i < 18
            invariant
                0 <= i <= 18usize,
                b@.len() == 144,
            decreases 18usize - i,
        {
            out[i] = ub_get_u64(&b, i * 8);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 144];
        let mut i: usize = 0;
        while i < 18
            invariant
                0 <= i <= 18usize,
                b@.len() == 144,
            decreases 18usize - i,
        {
            ub_put_u64(&mut b, i * 8, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for [i64; 18] {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 144];
        copy_from_user(&mut b, addr)?;
        let mut out = [0i64; 18];
        let mut i: usize = 0;
        while i < 18
            invariant
                0 <= i <= 18usize,
                b@.len() == 144,
            decreases 18usize - i,
        {
            out[i] = ub_get_i64(&b, i * 8);
            i += 1;
        }
        Ok(out)
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 144];
        let mut i: usize = 0;
        while i < 18
            invariant
                0 <= i <= 18usize,
                b@.len() == 144,
            decreases 18usize - i,
        {
            ub_put_i64(&mut b, i * 8, self[i]);
            i += 1;
        }
        copy_to_user(addr, &b)
    }
}

impl UserBytes for uapi::KernelTimespec {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        Ok(uapi::KernelTimespec {
            tv_sec: ub_get_i64(&b, 0),
            tv_nsec: ub_get_i64(&b, 8),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_i64(&mut b, 0, self.tv_sec);
        ub_put_i64(&mut b, 8, self.tv_nsec);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for uapi::Stat {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 128];
        copy_from_user(&mut b, addr)?;
        Ok(uapi::Stat {
            st_dev: ub_get_u64(&b, 0),
            st_ino: ub_get_u64(&b, 8),
            st_mode: ub_get_u32(&b, 16),
            st_nlink: ub_get_u32(&b, 20),
            st_uid: ub_get_u32(&b, 24),
            st_gid: ub_get_u32(&b, 28),
            st_rdev: ub_get_u64(&b, 32),
            __pad1: ub_get_u64(&b, 40),
            st_size: ub_get_i64(&b, 48),
            st_blksize: ub_get_i32(&b, 56),
            __pad2: ub_get_i32(&b, 60),
            st_blocks: ub_get_i64(&b, 64),
            st_atime: ub_get_i64(&b, 72),
            st_atime_nsec: ub_get_u64(&b, 80),
            st_mtime: ub_get_i64(&b, 88),
            st_mtime_nsec: ub_get_u64(&b, 96),
            st_ctime: ub_get_i64(&b, 104),
            st_ctime_nsec: ub_get_u64(&b, 112),
            __unused4: ub_get_u32(&b, 120),
            __unused5: ub_get_u32(&b, 124),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 128];
        ub_put_u64(&mut b, 0, self.st_dev);
        ub_put_u64(&mut b, 8, self.st_ino);
        ub_put_u32(&mut b, 16, self.st_mode);
        ub_put_u32(&mut b, 20, self.st_nlink);
        ub_put_u32(&mut b, 24, self.st_uid);
        ub_put_u32(&mut b, 28, self.st_gid);
        ub_put_u64(&mut b, 32, self.st_rdev);
        ub_put_u64(&mut b, 40, self.__pad1);
        ub_put_i64(&mut b, 48, self.st_size);
        ub_put_i32(&mut b, 56, self.st_blksize);
        ub_put_i32(&mut b, 60, self.__pad2);
        ub_put_i64(&mut b, 64, self.st_blocks);
        ub_put_i64(&mut b, 72, self.st_atime);
        ub_put_u64(&mut b, 80, self.st_atime_nsec);
        ub_put_i64(&mut b, 88, self.st_mtime);
        ub_put_u64(&mut b, 96, self.st_mtime_nsec);
        ub_put_i64(&mut b, 104, self.st_ctime);
        ub_put_u64(&mut b, 112, self.st_ctime_nsec);
        ub_put_u32(&mut b, 120, self.__unused4);
        ub_put_u32(&mut b, 124, self.__unused5);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for uapi::StatFs {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 120];
        copy_from_user(&mut b, addr)?;
        Ok(uapi::StatFs {
            f_type: ub_get_i64(&b, 0),
            f_bsize: ub_get_i64(&b, 8),
            f_blocks: ub_get_i64(&b, 16),
            f_bfree: ub_get_i64(&b, 24),
            f_bavail: ub_get_i64(&b, 32),
            f_files: ub_get_i64(&b, 40),
            f_ffree: ub_get_i64(&b, 48),
            f_fsid: [ub_get_i32(&b, 56), ub_get_i32(&b, 60)],
            f_namelen: ub_get_i64(&b, 64),
            f_frsize: ub_get_i64(&b, 72),
            f_flags: ub_get_i64(&b, 80),
            f_spare: [
                ub_get_i64(&b, 88),
                ub_get_i64(&b, 96),
                ub_get_i64(&b, 104),
                ub_get_i64(&b, 112),
            ],
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 120];
        ub_put_i64(&mut b, 0, self.f_type);
        ub_put_i64(&mut b, 8, self.f_bsize);
        ub_put_i64(&mut b, 16, self.f_blocks);
        ub_put_i64(&mut b, 24, self.f_bfree);
        ub_put_i64(&mut b, 32, self.f_bavail);
        ub_put_i64(&mut b, 40, self.f_files);
        ub_put_i64(&mut b, 48, self.f_ffree);
        ub_put_i32(&mut b, 56, self.f_fsid[0]);
        ub_put_i32(&mut b, 60, self.f_fsid[1]);
        ub_put_i64(&mut b, 64, self.f_namelen);
        ub_put_i64(&mut b, 72, self.f_frsize);
        ub_put_i64(&mut b, 80, self.f_flags);
        ub_put_i64(&mut b, 88, self.f_spare[0]);
        ub_put_i64(&mut b, 96, self.f_spare[1]);
        ub_put_i64(&mut b, 104, self.f_spare[2]);
        ub_put_i64(&mut b, 112, self.f_spare[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for uapi::SigsetT {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok(uapi::SigsetT { sig: [ub_get_u64(&b, 0)] })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_u64(&mut b, 0, self.sig[0]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for uapi::Sigaction {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 32];
        copy_from_user(&mut b, addr)?;
        #[verifier::truncate]
        let sa_handler = ub_get_u64(&b, 0) as usize;
        #[verifier::truncate]
        let sa_restorer = ub_get_u64(&b, 16) as usize;
        Ok(uapi::Sigaction {
            sa_handler,
            sa_flags: ub_get_u64(&b, 8),
            sa_restorer,
            sa_mask: uapi::SigsetT { sig: [ub_get_u64(&b, 24)] },
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 32];
        ub_put_u64(&mut b, 0, self.sa_handler as u64);
        ub_put_u64(&mut b, 8, self.sa_flags);
        ub_put_u64(&mut b, 16, self.sa_restorer as u64);
        ub_put_u64(&mut b, 24, self.sa_mask.sig[0]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_io::aio::Iocb {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 64];
        copy_from_user(&mut b, addr)?;
        Ok(image_io::aio::Iocb {
            aio_data: ub_get_u64(&b, 0),
            aio_key: ub_get_u32(&b, 8),
            aio_rw_flags: ub_get_u32(&b, 12),
            aio_lio_opcode: ub_get_u16(&b, 16),
            aio_reqprio: ub_get_i16(&b, 18),
            aio_fildes: ub_get_u32(&b, 20),
            aio_buf: ub_get_u64(&b, 24),
            aio_nbytes: ub_get_u64(&b, 32),
            aio_offset: ub_get_i64(&b, 40),
            aio_reserved2: ub_get_u64(&b, 48),
            aio_flags: ub_get_u32(&b, 56),
            aio_resfd: ub_get_u32(&b, 60),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 64];
        ub_put_u64(&mut b, 0, self.aio_data);
        ub_put_u32(&mut b, 8, self.aio_key);
        ub_put_u32(&mut b, 12, self.aio_rw_flags);
        ub_put_u16(&mut b, 16, self.aio_lio_opcode);
        ub_put_i16(&mut b, 18, self.aio_reqprio);
        ub_put_u32(&mut b, 20, self.aio_fildes);
        ub_put_u64(&mut b, 24, self.aio_buf);
        ub_put_u64(&mut b, 32, self.aio_nbytes);
        ub_put_i64(&mut b, 40, self.aio_offset);
        ub_put_u64(&mut b, 48, self.aio_reserved2);
        ub_put_u32(&mut b, 56, self.aio_flags);
        ub_put_u32(&mut b, 60, self.aio_resfd);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_io::aio::IoEvent {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 32];
        copy_from_user(&mut b, addr)?;
        Ok(image_io::aio::IoEvent {
            data: ub_get_u64(&b, 0),
            obj: ub_get_u64(&b, 8),
            res: ub_get_i64(&b, 16),
            res2: ub_get_i64(&b, 24),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 32];
        ub_put_u64(&mut b, 0, self.data);
        ub_put_u64(&mut b, 8, self.obj);
        ub_put_i64(&mut b, 16, self.res);
        ub_put_i64(&mut b, 24, self.res2);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_io::aio::AioSigset {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        #[verifier::truncate]
        let sigsetsize = ub_get_u64(&b, 8) as usize;
        Ok(image_io::aio::AioSigset {
            sigmask: ub_get_u64(&b, 0),
            sigsetsize,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_u64(&mut b, 0, self.sigmask);
        ub_put_u64(&mut b, 8, self.sigsetsize as u64);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_proc::mqueue::MqAttr {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 64];
        copy_from_user(&mut b, addr)?;
        Ok(image_proc::mqueue::MqAttr {
            mq_flags: ub_get_i64(&b, 0),
            mq_maxmsg: ub_get_i64(&b, 8),
            mq_msgsize: ub_get_i64(&b, 16),
            mq_curmsgs: ub_get_i64(&b, 24),
            reserved: [
                ub_get_i64(&b, 32),
                ub_get_i64(&b, 40),
                ub_get_i64(&b, 48),
                ub_get_i64(&b, 56),
            ],
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 64];
        ub_put_i64(&mut b, 0, self.mq_flags);
        ub_put_i64(&mut b, 8, self.mq_maxmsg);
        ub_put_i64(&mut b, 16, self.mq_msgsize);
        ub_put_i64(&mut b, 24, self.mq_curmsgs);
        ub_put_i64(&mut b, 32, self.reserved[0]);
        ub_put_i64(&mut b, 40, self.reserved[1]);
        ub_put_i64(&mut b, 48, self.reserved[2]);
        ub_put_i64(&mut b, 56, self.reserved[3]);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_proc::mqueue::SigEvent {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 64];
        copy_from_user(&mut b, addr)?;
        let mut pad = [0u8; 48];
        ub_get_bytes(&b, 16, &mut pad);
        Ok(image_proc::mqueue::SigEvent {
            sigev_value: ub_get_u64(&b, 0),
            sigev_signo: ub_get_i32(&b, 8),
            sigev_notify: ub_get_i32(&b, 12),
            _pad: pad,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 64];
        ub_put_u64(&mut b, 0, self.sigev_value);
        ub_put_i32(&mut b, 8, self.sigev_signo);
        ub_put_i32(&mut b, 12, self.sigev_notify);
        ub_put_bytes(&mut b, 16, &self._pad);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_proc::ptrace::UserIov {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 16];
        copy_from_user(&mut b, addr)?;
        Ok(image_proc::ptrace::UserIov {
            iov_base: ub_get_u64(&b, 0),
            iov_len: ub_get_u64(&b, 8),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 16];
        ub_put_u64(&mut b, 0, self.iov_base);
        ub_put_u64(&mut b, 8, self.iov_len);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_fs::locks::FlockArg {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 32];
        copy_from_user(&mut b, addr)?;
        Ok(image_fs::locks::FlockArg {
            l_type: ub_get_i16(&b, 0),
            l_whence: ub_get_i16(&b, 2),
            l_start: ub_get_i64(&b, 8),
            l_len: ub_get_i64(&b, 16),
            l_pid: ub_get_i32(&b, 24),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 32];
        ub_put_i16(&mut b, 0, self.l_type);
        ub_put_i16(&mut b, 2, self.l_whence);
        ub_put_i64(&mut b, 8, self.l_start);
        ub_put_i64(&mut b, 16, self.l_len);
        ub_put_i32(&mut b, 24, self.l_pid);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_tty::tty::VtMode {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok(image_tty::tty::VtMode {
            mode: b[0],
            waitv: b[1],
            relsig: ub_get_i16(&b, 2),
            acqsig: ub_get_i16(&b, 4),
            frsig: ub_get_i16(&b, 6),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        b[0] = self.mode;
        b[1] = self.waitv;
        ub_put_i16(&mut b, 2, self.relsig);
        ub_put_i16(&mut b, 4, self.acqsig);
        ub_put_i16(&mut b, 6, self.frsig);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_tty::tty::Winsize {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 8];
        copy_from_user(&mut b, addr)?;
        Ok(image_tty::tty::Winsize {
            ws_row: ub_get_u16(&b, 0),
            ws_col: ub_get_u16(&b, 2),
            ws_xpixel: ub_get_u16(&b, 4),
            ws_ypixel: ub_get_u16(&b, 6),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 8];
        ub_put_u16(&mut b, 0, self.ws_row);
        ub_put_u16(&mut b, 2, self.ws_col);
        ub_put_u16(&mut b, 4, self.ws_xpixel);
        ub_put_u16(&mut b, 6, self.ws_ypixel);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_tty::devices::Termios {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 36];
        copy_from_user(&mut b, addr)?;
        let mut cc = [0u8; 19];
        ub_get_bytes(&b, 17, &mut cc);
        Ok(image_tty::devices::Termios {
            iflag: ub_get_u32(&b, 0),
            oflag: ub_get_u32(&b, 4),
            cflag: ub_get_u32(&b, 8),
            lflag: ub_get_u32(&b, 12),
            line: b[16],
            cc,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 36];
        ub_put_u32(&mut b, 0, self.iflag);
        ub_put_u32(&mut b, 4, self.oflag);
        ub_put_u32(&mut b, 8, self.cflag);
        ub_put_u32(&mut b, 12, self.lflag);
        b[16] = self.line;
        ub_put_bytes(&mut b, 17, &self.cc);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_tty::devices::Termios2 {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 44];
        copy_from_user(&mut b, addr)?;
        let mut cc = [0u8; 19];
        ub_get_bytes(&b, 17, &mut cc);
        Ok(image_tty::devices::Termios2 {
            iflag: ub_get_u32(&b, 0),
            oflag: ub_get_u32(&b, 4),
            cflag: ub_get_u32(&b, 8),
            lflag: ub_get_u32(&b, 12),
            line: b[16],
            cc,
            ispeed: ub_get_u32(&b, 36),
            ospeed: ub_get_u32(&b, 40),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 44];
        ub_put_u32(&mut b, 0, self.iflag);
        ub_put_u32(&mut b, 4, self.oflag);
        ub_put_u32(&mut b, 8, self.cflag);
        ub_put_u32(&mut b, 12, self.lflag);
        b[16] = self.line;
        ub_put_bytes(&mut b, 17, &self.cc);
        ub_put_u32(&mut b, 36, self.ispeed);
        ub_put_u32(&mut b, 40, self.ospeed);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_tty::devices::Termio {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 18];
        copy_from_user(&mut b, addr)?;
        let mut cc = [0u8; 8];
        ub_get_bytes(&b, 9, &mut cc);
        Ok(image_tty::devices::Termio {
            iflag: ub_get_u16(&b, 0),
            oflag: ub_get_u16(&b, 2),
            cflag: ub_get_u16(&b, 4),
            lflag: ub_get_u16(&b, 6),
            line: b[8],
            cc,
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 18];
        ub_put_u16(&mut b, 0, self.iflag);
        ub_put_u16(&mut b, 2, self.oflag);
        ub_put_u16(&mut b, 4, self.cflag);
        ub_put_u16(&mut b, 6, self.lflag);
        b[8] = self.line;
        ub_put_bytes(&mut b, 9, &self.cc);
        copy_to_user(addr, &b)
    }
}

impl UserBytes for image_proc::signal::RtSigframeCompact {
    fn read_from_user(addr: u64) -> (res: Result<Self, ()>) {
        let mut b = [0u8; 1152];
        copy_from_user(&mut b, addr)?;
        let mut siginfo = [0u8; 128];
        ub_get_bytes(&b, 0, &mut siginfo);
        let uc_pad0 = [ub_get_u64(&b, 128), ub_get_u64(&b, 136)];
        let ss_sp = ub_get_u64(&b, 144);
        let uc_flags = ub_get_u32(&b, 152);
        let uc_pad1 = ub_get_u32(&b, 156);
        let ss_size = ub_get_u64(&b, 160);
        let oldmask = ub_get_u64(&b, 168);
        let mut uc_pad2 = [0u64; 16];
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16usize,
                b@.len() == 1152,
            decreases 16usize - i,
        {
            uc_pad2[i] = ub_get_u64(&b, 176 + i * 8);
            i += 1;
        }
        let fault_addr = ub_get_u64(&b, 304);
        let mut regs = [0u64; 31];
        let mut j: usize = 0;
        while j < 31
            invariant
                0 <= j <= 31usize,
                b@.len() == 1152,
            decreases 31usize - j,
        {
            regs[j] = ub_get_u64(&b, 312 + j * 8);
            j += 1;
        }
        let sp = ub_get_u64(&b, 560);
        let pc = ub_get_u64(&b, 568);
        let pstate = ub_get_u64(&b, 576);
        let sc_pad = ub_get_u64(&b, 584);
        let fp_magic = ub_get_u32(&b, 592);
        let fp_size = ub_get_u32(&b, 596);
        let fpsr = ub_get_u32(&b, 600);
        let fpcr = ub_get_u32(&b, 604);
        let mut vregs = [0u128; 32];
        let mut k: usize = 0;
        while k < 32
            invariant
                0 <= k <= 32usize,
                b@.len() == 1152,
            decreases 32usize - k,
        {
            vregs[k] = ub_get_u128(&b, 608 + k * 16);
            k += 1;
        }
        Ok(image_proc::signal::RtSigframeCompact {
            siginfo,
            uc_pad0,
            ss_sp,
            uc_flags,
            uc_pad1,
            ss_size,
            oldmask,
            uc_pad2,
            fault_addr,
            regs,
            sp,
            pc,
            pstate,
            sc_pad,
            fp_magic,
            fp_size,
            fpsr,
            fpcr,
            vregs,
            esr_magic: ub_get_u32(&b, 1120),
            esr_size: ub_get_u32(&b, 1124),
            esr_val: ub_get_u64(&b, 1128),
            end_magic: ub_get_u32(&b, 1136),
            end_size: ub_get_u32(&b, 1140),
            tail_pad: ub_get_u64(&b, 1144),
        })
    }
    fn write_to_user(&self, addr: u64) -> (res: Result<(), ()>) {
        let mut b = [0u8; 1152];
        ub_put_bytes(&mut b, 0, &self.siginfo);
        ub_put_u64(&mut b, 128, self.uc_pad0[0]);
        ub_put_u64(&mut b, 136, self.uc_pad0[1]);
        ub_put_u64(&mut b, 144, self.ss_sp);
        ub_put_u32(&mut b, 152, self.uc_flags);
        ub_put_u32(&mut b, 156, self.uc_pad1);
        ub_put_u64(&mut b, 160, self.ss_size);
        ub_put_u64(&mut b, 168, self.oldmask);
        let mut i: usize = 0;
        while i < 16
            invariant
                0 <= i <= 16usize,
                b@.len() == 1152,
            decreases 16usize - i,
        {
            ub_put_u64(&mut b, 176 + i * 8, self.uc_pad2[i]);
            i += 1;
        }
        ub_put_u64(&mut b, 304, self.fault_addr);
        let mut j: usize = 0;
        while j < 31
            invariant
                0 <= j <= 31usize,
                b@.len() == 1152,
            decreases 31usize - j,
        {
            ub_put_u64(&mut b, 312 + j * 8, self.regs[j]);
            j += 1;
        }
        ub_put_u64(&mut b, 560, self.sp);
        ub_put_u64(&mut b, 568, self.pc);
        ub_put_u64(&mut b, 576, self.pstate);
        ub_put_u64(&mut b, 584, self.sc_pad);
        ub_put_u32(&mut b, 592, self.fp_magic);
        ub_put_u32(&mut b, 596, self.fp_size);
        ub_put_u32(&mut b, 600, self.fpsr);
        ub_put_u32(&mut b, 604, self.fpcr);
        let mut k: usize = 0;
        while k < 32
            invariant
                0 <= k <= 32usize,
                b@.len() == 1152,
            decreases 32usize - k,
        {
            ub_put_u128(&mut b, 608 + k * 16, self.vregs[k]);
            k += 1;
        }
        ub_put_u32(&mut b, 1120, self.esr_magic);
        ub_put_u32(&mut b, 1124, self.esr_size);
        ub_put_u64(&mut b, 1128, self.esr_val);
        ub_put_u32(&mut b, 1136, self.end_magic);
        ub_put_u32(&mut b, 1140, self.end_size);
        ub_put_u64(&mut b, 1144, self.tail_pad);
        copy_to_user(addr, &b)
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
        res.is_ok() ==> src < 0xffff_0000_0000_0000u64,
        old(dst)@.len() == final(dst)@.len(),
{
    if !user_range_ok(src, dst.len()) {
        crate::sysreg::spec_barrier();
        return Err(());
    }
    let ua = untagged_user_va(src);
    let left = raw_copy_from_user(dst, ua);
    if left == 0 { Ok(()) } else { Err(()) }
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_to_user(dst: u64, src: &[u8]) -> (res: Result<(), ()>)
    ensures
        !spec_access_ok(dst, src@.len() as usize) ==> res.is_err(),
        res.is_ok() ==> dst < 0xffff_0000_0000_0000u64,
{
    if !user_range_ok(dst, src.len()) {
        crate::sysreg::spec_barrier();
        return Err(());
    }
    let ua = untagged_user_va(dst);
    let left = raw_copy_to_user(ua, src);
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
    let ua = untagged_user_va(src);
    let mut empty: [u8; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyFromUserArcPages,
        ua,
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

/// Allocate a fresh 4 KiB page and populate it directly from user space without zeroing first.
#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn copy_from_user_new_page_4k(src: u64) -> (res: Result<alloc::sync::Arc<alloc::vec::Vec<u8>>, ()>)
    ensures
        !spec_access_ok(src, 4096usize) ==> res.is_err(),
{
    if !user_range_ok(src, 4096usize) {
        return Err(());
    }
    let ua = untagged_user_va(src);
    let mut empty: [u8; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let mut slot: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 1] = [None];
    let (err, _) = uaccess_op(
        UaccessOp::CopyFromUserNewPage4k,
        ua,
        4096usize,
        &mut empty,
        &[],
        &mut slot,
        &mut empty_v,
        &[],
        &[],
    );
    if err == 0 {
        if let Some(p) = slot[0].take() {
            return Ok(p);
        }
    }
    Err(())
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
    let ua = untagged_user_va(src);
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyFromUserVecs,
        ua,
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
    let ua = untagged_user_va(dst);
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyToUserArcSlices,
        ua,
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
    let ua = untagged_user_va(dst);
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (err, _) = uaccess_op(
        UaccessOp::CopyToUserVecSlices,
        ua,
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
        (spec_untagged_user_va(addr) == 0u64 || spec_untagged_user_va(addr) >= USER_TOP) ==> res.is_err(),
{
    let ua = untagged_user_va(addr);
    let bound = max_cstr_window(ua, max)?;
    let n = raw_strnlen_user(ua, bound);
    if n == usize::MAX {
        return Err(vfs::errno::EFAULT);
    }
    if n > bound {
        return Err(vfs::errno::ENAMETOOLONG);
    }
    let mut v = vfs::vops::vec_zeroed(n);
    match copy_from_user(&mut v, ua) {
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
        (spec_untagged_user_va(addr) == 0u64 || spec_untagged_user_va(addr) >= USER_TOP) ==> res.is_err(),
{
    let ua = untagged_user_va(addr);
    let bound = max_cstr_window(ua, max)?;
    let blen = buf.len();
    let limit = if bound < blen { bound } else { blen };
    let n = raw_strncpy_from_user(buf, ua, limit);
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
/// lies strictly below `USER_TOP` (after ARM64 TBI0 untagging `[63:56]`) and never wraps
/// or aliases the kernel TTBR1 address space (`>= 0xffff_0000_0000_0000`).
pub proof fn theorem_user_kernel_va_disjoint(addr: u64, len: usize)
    requires
        spec_access_ok(addr, len),
    ensures
        (spec_untagged_user_va(addr) as int) + (len as int) <= (USER_TOP as int),
        addr < 0xffff_0000_0000_0000u64,
        (spec_untagged_user_va(addr) as int) + (len as int) < (0xffff_0000_0000_0000u64 as int),
{
    let ua = spec_untagged_user_va(addr);
    assert(USER_TOP <= 0x0001_0000_0000_0000u64);
    assert(ua < USER_TOP ==> addr < 0xffff_0000_0000_0000u64) by (bit_vector)
        requires
            USER_TOP == 0x0001_0000_0000_0000u64,
            ua == (if (addr & (1u64 << 55u64)) == 0u64 { addr & 0x00ff_ffff_ffff_ffffu64 } else { addr });
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn read_val<T: UserBytes>(addr: u64) -> (res: Result<T, ()>)
    ensures
        spec_untagged_user_va(addr) >= USER_TOP ==> res.is_err(),
        res.is_ok() ==> addr < 0xffff_0000_0000_0000u64,
{
    T::read_from_user(addr)
}

#[cfg_attr(not(verus_keep_ghost), inline(always))]
pub fn write_val<T: UserBytes>(addr: u64, v: &T) -> (res: Result<(), ()>)
    ensures
        spec_untagged_user_va(addr) >= USER_TOP ==> res.is_err(),
        res.is_ok() ==> addr < 0xffff_0000_0000_0000u64,
{
    v.write_to_user(addr)
}

/// Atomically perform a 32-bit `FUTEX_WAKE_OP` RMW operation on aligned user word `uaddr`.
pub fn futex_atomic_op(uaddr: u64, op_code: u32, oparg: u32) -> (res: Result<u32, i32>)
    ensures
        spec_untagged_user_va(uaddr) >= USER_TOP ==> res.is_err(),
{
    if op_code > 4 {
        return Err(vfs::errno::ENOSYS);
    }
    let ua = untagged_user_va(uaddr);
    if (ua & 3) != 0 || !access_ok(ua, 4) {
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
        ua,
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

/// Atomically compare-and-exchange aligned 32-bit user word `uaddr`.
/// Returns `Ok(Ok(expected))` on success, `Ok(Err(actual))` on mismatch,
/// `Err(EAGAIN)` on LL/SC exhaustion, or `Err(EFAULT)` on user fault.
pub fn futex_cmpxchg_u32(uaddr: u64, expected: u32, newval: u32) -> (res: Result<Result<u32, u32>, i32>)
    ensures
        spec_untagged_user_va(uaddr) >= USER_TOP ==> res.is_err(),
{
    let ua = untagged_user_va(uaddr);
    if (ua & 3) != 0 || !access_ok(ua, 4) {
        return Err(vfs::errno::EFAULT);
    }
    let new_bytes: [u8; 4] = [
        (newval & 0xff) as u8,
        ((newval >> 8) & 0xff) as u8,
        ((newval >> 16) & 0xff) as u8,
        ((newval >> 24) & 0xff) as u8,
    ];
    let mut empty: [u8; 0] = [];
    let mut empty_ap: [Option<alloc::sync::Arc<alloc::vec::Vec<u8>>>; 0] = [];
    let mut empty_v: [alloc::vec::Vec<u8>; 0] = [];
    let (rc, oldval) = uaccess_op(
        UaccessOp::FutexCmpxchg,
        ua,
        expected as usize,
        &mut empty,
        &new_bytes,
        &mut empty_ap,
        &mut empty_v,
        &[],
        &[],
    );
    if rc == 0 {
        Ok(Ok(oldval as u32))
    } else if rc == 3 {
        Ok(Err(oldval as u32))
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

#[cfg(not(verus_keep_ghost))]
const _: () = {
    use core::mem::size_of;
    assert!(size_of::<usize>() == 8);
    assert!(size_of::<isize>() == 8);
    assert!(size_of::<uapi::SigsetT>() == 8);
    assert!(size_of::<uapi::Sigaction>() == 32);
    assert!(size_of::<uapi::KernelTimespec>() == 16);
    assert!(size_of::<uapi::Stat>() == 128);
    assert!(size_of::<uapi::StatFs>() == 120);
    assert!(size_of::<image_io::aio::Iocb>() == 64);
    assert!(size_of::<image_io::aio::IoEvent>() == 32);
    assert!(size_of::<image_io::aio::AioSigset>() == 16);
    assert!(size_of::<image_proc::mqueue::MqAttr>() == 64);
    assert!(size_of::<image_proc::mqueue::SigEvent>() == 64);
    assert!(size_of::<image_proc::ptrace::UserIov>() == 16);
    assert!(size_of::<image_fs::locks::FlockArg>() == 32);
    assert!(size_of::<image_tty::tty::VtMode>() == 8);
    assert!(size_of::<image_tty::tty::Winsize>() == 8);
    assert!(size_of::<image_tty::devices::Termios>() == 36);
    assert!(size_of::<image_tty::devices::Termios2>() == 44);
    assert!(size_of::<image_tty::devices::Termio>() == 18);
    assert!(size_of::<image_proc::signal::RtSigframeCompact>() == 1152);
};
