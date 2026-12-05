use crate::bpf;
use image_sec::bpf::{
    BpfInsn, BPF_ADD, BPF_ALU64, BPF_ATOMIC, BPF_ATOMIC_CMPXCHG, BPF_ATOMIC_FETCH, BPF_ATOMIC_XCHG,
    BPF_EXIT, BPF_JMP, BPF_MOV, BPF_PROG_TYPE_SOCKET_FILTER, BPF_STX,
};

#[test]
fn bpf_verifier_and_jit_mov_exit() {
    let prog = [
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 42 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut log = Vec::new();
    let ver = bpf::verify_program_core(
        &prog,
        &[false, false],
        &[usize::MAX, usize::MAX],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    );
    assert!(ver.is_ok());
    let jit = bpf::jit_encode(&prog).expect("jit mov+exit");
    assert!(jit.len() >= 4);
    assert_eq!(jit[0], 0xd503_245f); // BTI C
    assert_eq!(jit[1], 0xd503_233f); // PACIASP
    assert_eq!(jit[jit.len() - 2], 0xd503_23bf); // AUTIASP
    assert_eq!(jit[jit.len() - 1], 0xd65f_03c0); // RET
}

#[test]
fn bpf_jit_emits_lse_atomics() {
    // r1 = 1; *(u64 *)(r10 - 8) = r1; atomic_fetch_add64(r10 - 8, r1);
    // atomic_xchg64(r10 - 8, r1); atomic_cmpxchg64(r10 - 8, r1); exit
    let prog = [
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 1, off: 0, imm: 1 },
        BpfInsn { code: BPF_STX | BPF_ATOMIC | 0x18, regs: (1 << 4) | 10, off: -8, imm: BPF_ADD as i32 | BPF_ATOMIC_FETCH },
        BpfInsn { code: BPF_STX | BPF_ATOMIC | 0x18, regs: (1 << 4) | 10, off: -8, imm: BPF_ATOMIC_XCHG },
        BpfInsn { code: BPF_STX | BPF_ATOMIC | 0x18, regs: (1 << 4) | 10, off: -8, imm: BPF_ATOMIC_CMPXCHG },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let jit = bpf::jit_encode(&prog).expect("jit lse atomics");
    assert!(jit.iter().any(|&w| (w & 0xbf60_fc00) == 0xb860_0000)); // LDADDAL
    assert!(jit.iter().any(|&w| (w & 0xbf60_fc00) == 0xb860_8000)); // SWPAL
    assert!(jit.iter().any(|&w| (w & 0xbfe0_fc00) == 0x88e0_fc00)); // CASAL
}
