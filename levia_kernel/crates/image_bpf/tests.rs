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

#[test]
fn bpf_verifier_diamond_widening_bounded_and_infinite_loop() {
    use image_sec::bpf::{BPF_JA, BPF_JEQ, BPF_LDX, BPF_MEM, BPF_PROG_TYPE_CGROUP_DEVICE};

    // 1. 24-stage diamond chain: 2^24 naive paths -> must verify in < 1000 insns.
    // r6 = *(u32 *)(r1 + 0); for 24 stages: if r6 == i { r0 += 1 } else { r0 += 2 }; exit
    let mut prog = vec![
        BpfInsn { code: BPF_LDX | BPF_MEM | 0x00, regs: (1 << 4) | 6, off: 0, imm: 0 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 },
    ];
    for stage in 0..24i32 {
        prog.push(BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 6, off: 2, imm: stage });
        prog.push(BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 0, off: 0, imm: 1 });
        prog.push(BpfInsn { code: BPF_JMP | BPF_JA, regs: 0, off: 1, imm: 0 });
        prog.push(BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 0, off: 0, imm: 2 });
    }
    prog.push(BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 });
    let is_ld = vec![false; prog.len()];
    let p2m = vec![usize::MAX; prog.len()];
    let mut log = Vec::new();
    let res = bpf::verify_program_core(&prog, &is_ld, &p2m, &[], BPF_PROG_TYPE_CGROUP_DEVICE, &mut log)
        .expect("24-diamond prog should verify");
    assert!(res < 1000, "expected < 1000 verified insns, got {res}");

    // 2. Bounded 4-iteration loop must still verify cleanly.
    // pc=0: r1 = 0
    // pc=1: if r1 < 4 goto +1 else goto +2 (WAIT: BPF_JLT imm=4 -> pc+1+off)
    // pc=2: exit (r0 = r1)
    // Better:
    // pc=0: r0 = 0
    // pc=1: if r0 == 4 goto +2 (pc 4)
    // pc=2: r0 += 1
    // pc=3: ja -3 (pc 1)
    // pc=4: exit
    let bloop = [
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 0, off: 2, imm: 4 },
        BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 0, off: 0, imm: 1 },
        BpfInsn { code: BPF_JMP | BPF_JA, regs: 0, off: -3, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut log2 = Vec::new();
    let res2 = bpf::verify_program_core(
        &bloop,
        &[false; 5],
        &[usize::MAX; 5],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log2,
    );
    assert!(res2.is_ok(), "bounded loop should verify: {:?}", res2);

    // 3. Infinite loop must still be rejected with EINVAL.
    let iloop = [
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 0, off: 1, imm: 99 },
        BpfInsn { code: BPF_JMP | BPF_JA, regs: 0, off: -2, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut log3 = Vec::new();
    let res3 = bpf::verify_program_core(
        &iloop,
        &[false; 4],
        &[usize::MAX; 4],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log3,
    );
    assert_eq!(res3, Err(22)); // EINVAL = 22
}
