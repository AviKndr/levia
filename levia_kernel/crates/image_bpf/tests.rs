use crate::bpf;
use image_sec::bpf::{
    BpfInsn, BpfMapMeta, BPF_ADD, BPF_ALU64, BPF_ATOMIC, BPF_ATOMIC_CMPXCHG, BPF_ATOMIC_FETCH,
    BPF_ATOMIC_XCHG, BPF_CALL, BPF_EXIT, BPF_FUNC_MAP_LOOKUP_ELEM, BPF_FUNC_PROBE_READ_USER,
    BPF_FUNC_RINGBUF_RESERVE, BPF_FUNC_RINGBUF_SUBMIT, BPF_FUNC_SET_RETVAL, BPF_FUNC_SK_FULLSOCK,
    BPF_FUNC_SK_STORAGE_GET, BPF_JEQ, BPF_JGE, BPF_JGT, BPF_JMP, BPF_JNE, BPF_LD, BPF_LDX,
    BPF_MAP_TYPE_HASH, BPF_MAP_TYPE_RINGBUF, BPF_MAP_TYPE_SK_STORAGE, BPF_MEM, BPF_MOV,
    BPF_PROG_TYPE_CGROUP_SKB, BPF_PROG_TYPE_CGROUP_SOCKOPT, BPF_PROG_TYPE_KPROBE,
    BPF_PROG_TYPE_SOCKET_FILTER, BPF_PROG_TYPE_SOCK_OPS, BPF_PSEUDO_MAP_FD, BPF_STX,
};

const BPF_W: u8 = 0x00;
const BPF_DW: u8 = 0x18;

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

#[test]
fn bpf_verifier_android17_sockopt_sockops_skb() {
    let sk_storage_meta = BpfMapMeta {
        map_type: BPF_MAP_TYPE_SK_STORAGE,
        key_size: 4,
        value_size: 128,
        max_entries: 1,
    };
    let hash_meta = BpfMapMeta {
        map_type: BPF_MAP_TYPE_HASH,
        key_size: 4,
        value_size: 8,
        max_entries: 16,
    };

    // 1. CGROUP_SOCKOPT: r6=ctx, r2=*(ctx+0)[sk], r1=sk_storage_get(map,r2,0,0),
    //    optval=*(ctx+8), optval_end=*(ctx+16), r3=r1+8, if r2>=r3 goto ok, *(r1+0), set_retval(0)
    let sockopt_prog = [
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (1 << 4) | 6, off: 0, imm: 0 }, // r6 = r1
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (6 << 4) | 2, off: 0, imm: 0 }, // r2 = ctx->sk
        BpfInsn { code: BPF_LD | 0x18, regs: (BPF_PSEUDO_MAP_FD as u8) << 4 | 1, off: 0, imm: 0 },
        BpfInsn { code: 0, regs: 0, off: 0, imm: 0 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 3, off: 0, imm: 0 }, // r3 = 0
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 4, off: 0, imm: 0 }, // r4 = 0
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_SK_STORAGE_GET },
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (6 << 4) | 1, off: 8, imm: 0 }, // r1 = optval
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (6 << 4) | 2, off: 16, imm: 0 }, // r2 = optval_end
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (1 << 4) | 3, off: 0, imm: 0 }, // r3 = r1
        BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 3, off: 0, imm: 8 }, // r3 += 8
        BpfInsn { code: BPF_JMP | BPF_JGE | 0x08, regs: (3 << 4) | 2, off: 2, imm: 0 }, // if r2 >= r3 goto +2
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 1 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (1 << 4) | 4, off: 0, imm: 0 }, // r4 = *(r1 + 0)
        BpfInsn { code: BPF_STX | BPF_MEM | BPF_W, regs: (4 << 4) | 6, off: 32, imm: 0 }, // ctx->retval = w4
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 1, off: 0, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_SET_RETVAL },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 1 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut is_ld = vec![false; sockopt_prog.len()];
    is_ld[3] = true;
    let mut p2m = vec![usize::MAX; sockopt_prog.len()];
    p2m[2] = 0;
    let mut log = Vec::new();
    assert!(bpf::verify_program_core(
        &sockopt_prog,
        &is_ld,
        &p2m,
        &[sk_storage_meta],
        BPF_PROG_TYPE_CGROUP_SOCKOPT,
        &mut log,
    ).is_ok());

    // 2. SOCK_OPS: r2=*(ctx+184)[SockObjOrNull], if r2==0 goto out, sk_storage_get(map,r2,0,0), *(r0+92)
    let sockops_prog = [
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (1 << 4) | 2, off: 184, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 2, off: 7, imm: 0 }, // -> pc 9
        BpfInsn { code: BPF_LD | 0x18, regs: (BPF_PSEUDO_MAP_FD as u8) << 4 | 1, off: 0, imm: 0 },
        BpfInsn { code: 0, regs: 0, off: 0, imm: 0 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 3, off: 0, imm: 0 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 4, off: 0, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_SK_STORAGE_GET },
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 0, off: 1, imm: 0 }, // -> pc 9
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_W, regs: (0 << 4) | 1, off: 92, imm: 0 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 1 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut is_ld2 = vec![false; sockops_prog.len()];
    is_ld2[3] = true;
    let mut p2m2 = vec![usize::MAX; sockops_prog.len()];
    p2m2[2] = 0;
    let mut log2 = Vec::new();
    assert!(bpf::verify_program_core(
        &sockops_prog,
        &is_ld2,
        &p2m2,
        &[sk_storage_meta],
        BPF_PROG_TYPE_SOCK_OPS,
        &mut log2,
    ).is_ok());

    // 3. CGROUP_SKB: r1=*(ctx+168), if r1==0 goto out, sk_fullsock(r1), if r0==0 goto out, read *(r0+16)
    let skb_prog = [
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (1 << 4) | 1, off: 168, imm: 0 },
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 1, off: 3, imm: 0 }, // -> pc 5
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_SK_FULLSOCK },
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 0, off: 1, imm: 0 }, // -> pc 5
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_W, regs: (0 << 4) | 2, off: 16, imm: 0 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 1 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut log3 = Vec::new();
    assert!(bpf::verify_program_core(
        &skb_prog,
        &vec![false; skb_prog.len()],
        &vec![usize::MAX; skb_prog.len()],
        &[hash_meta],
        BPF_PROG_TYPE_CGROUP_SKB,
        &mut log3,
    ).is_ok());

    // 4. SCHED_CLS PacketEnd - Packet subtraction (tether_downstream4 / clatd headlen check)
    let pkt_sub_prog = [
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_W, regs: (1 << 4) | 2, off: 76, imm: 0 }, // r2 = data
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_W, regs: (1 << 4) | 3, off: 80, imm: 0 }, // r3 = data_end
        BpfInsn { code: BPF_ALU64 | 0x10 | 0x08, regs: (2 << 4) | 3, off: 0, imm: 0 }, // r3 -= r2
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (3 << 4) | 0, off: 0, imm: 0 }, // r0 = r3
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut log4 = Vec::new();
    assert!(bpf::verify_program_core(
        &pkt_sub_prog,
        &vec![false; pkt_sub_prog.len()],
        &vec![usize::MAX; pkt_sub_prog.len()],
        &[],
        3, // BPF_PROG_TYPE_SCHED_CLS
        &mut log4,
    ).is_ok());
}

#[test]
fn bpf_verifier_android17_ringbuf_spills_and_src_refine() {
    use image_sec::bpf::BPF_JA;

    let rb_meta = BpfMapMeta {
        map_type: BPF_MAP_TYPE_RINGBUF,
        key_size: 0,
        value_size: 0,
        max_entries: 4096,
    };
    let hash_meta = BpfMapMeta {
        map_type: BPF_MAP_TYPE_HASH,
        key_size: 4,
        value_size: 64,
        max_entries: 16,
    };

    // 1. KPROBE: ringbuf_reserve(64) -> r9 = r7 + 20 -> const_JGT_reg src refine -> probe_read_user -> submit(r7)
    let prog1 = [
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (1 << 4) | 6, off: 8, imm: 0 }, // 0: r6 = scalar
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (1 << 4) | 8, off: 16, imm: 0 }, // 1: r8 = scalar unknown
        BpfInsn { code: BPF_LD | 0x18, regs: (BPF_PSEUDO_MAP_FD as u8) << 4 | 1, off: 0, imm: 0 }, // 2
        BpfInsn { code: 0, regs: 0, off: 0, imm: 0 }, // 3
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 2, off: 0, imm: 64 }, // 4
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 3, off: 0, imm: 0 }, // 5
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_RINGBUF_RESERVE }, // 6
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (0 << 4) | 7, off: 0, imm: 0 }, // 7: r7 = r0
        BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 7, off: 13, imm: 0 }, // 8: if r7==0 goto 22
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (7 << 4) | 9, off: 0, imm: 0 }, // 9: r9 = r7
        BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 9, off: 0, imm: 20 }, // 10: r9 += 20
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 1, off: 0, imm: 31 }, // 11: r1 = 31
        BpfInsn { code: BPF_JMP | BPF_JGT | 0x08, regs: (8 << 4) | 1, off: 1, imm: 0 }, // 12: if 31 > r8 goto 14
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 8, off: 0, imm: 31 }, // 13: r8 = 31
        BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 8, off: 0, imm: 1 }, // 14: r8 += 1 ([1..=32])
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (9 << 4) | 1, off: 0, imm: 0 }, // 15: r1 = r9
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (8 << 4) | 2, off: 0, imm: 0 }, // 16: r2 = r8
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (6 << 4) | 3, off: 0, imm: 0 }, // 17: r3 = r6
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_PROBE_READ_USER }, // 18
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (7 << 4) | 1, off: 0, imm: 0 }, // 19
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 2, off: 0, imm: 0 }, // 20
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_RINGBUF_SUBMIT }, // 21
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 }, // 22
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 }, // 23
    ];
    let mut is_ld1 = vec![false; prog1.len()];
    is_ld1[3] = true;
    let mut p2m1 = vec![usize::MAX; prog1.len()];
    p2m1[2] = 0;
    let mut log1 = Vec::new();
    assert!(
        bpf::verify_program_core(&prog1, &is_ld1, &p2m1, &[rb_meta], BPF_PROG_TYPE_KPROBE, &mut log1).is_ok(),
        "uprobe ringbuf + const_JGT_reg failed: {}",
        String::from_utf8_lossy(&log1)
    );

    // 2. Spilled MapValOrNull aliasing: spill r0 BEFORE `if r0 != 0`, reload spilled slot, deref +16,
    //    plus >8 stack spills and a spilled bounded loop counter.
    let mut prog2 = vec![
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 2, off: 0, imm: 0 }, // 0
        BpfInsn { code: BPF_STX | BPF_MEM | BPF_DW, regs: (2 << 4) | 10, off: -8, imm: 0 }, // 1: key = 0
        BpfInsn { code: BPF_LD | 0x18, regs: (BPF_PSEUDO_MAP_FD as u8) << 4 | 1, off: 0, imm: 0 }, // 2
        BpfInsn { code: 0, regs: 0, off: 0, imm: 0 }, // 3
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (10 << 4) | 2, off: 0, imm: 0 }, // 4
        BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 2, off: 0, imm: -8 }, // 5
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_MAP_LOOKUP_ELEM }, // 6: r0 = MapValOrNull
        BpfInsn { code: BPF_STX | BPF_MEM | BPF_DW, regs: (0 << 4) | 10, off: -16, imm: 0 }, // 7: spill BEFORE null check!
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 2, off: 0, imm: 0 }, // 8: re-init r2=0 after call
    ];
    for k in 0..10i16 {
        prog2.push(BpfInsn {
            code: BPF_STX | BPF_MEM | BPF_DW,
            regs: (2 << 4) | 10,
            off: -24 - k * 8,
            imm: 0,
        });
    }
    prog2.push(BpfInsn { code: BPF_JMP | BPF_JNE, regs: 0, off: 2, imm: 0 }); // if r0 != 0 goto +2
    prog2.push(BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 });
    prog2.push(BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 });
    prog2.push(BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (10 << 4) | 3, off: -16, imm: 0 });
    prog2.push(BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (3 << 4) | 4, off: 16, imm: 0 });
    let loop_hdr = prog2.len();
    prog2.push(BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (10 << 4) | 6, off: -24, imm: 0 });
    prog2.push(BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 6, off: 0, imm: 1 });
    prog2.push(BpfInsn { code: BPF_JMP | BPF_JEQ, regs: 6, off: 4, imm: 8 });
    prog2.push(BpfInsn { code: BPF_STX | BPF_MEM | BPF_DW, regs: (6 << 4) | 10, off: -24, imm: 0 });
    prog2.push(BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (3 << 4) | 6, off: 0, imm: 0 }); // clobber r6
    let ja_pc = prog2.len();
    let back_off = (loop_hdr as isize - (ja_pc as isize + 1)) as i16;
    prog2.push(BpfInsn { code: BPF_JMP | BPF_JA, regs: 0, off: back_off, imm: 0 });
    prog2.push(BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (6 << 4) | 0, off: 0, imm: 0 });
    prog2.push(BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 });

    let mut is_ld2 = vec![false; prog2.len()];
    is_ld2[3] = true;
    let mut p2m2 = vec![usize::MAX; prog2.len()];
    p2m2[2] = 0;
    let mut log2 = Vec::new();
    assert!(
        bpf::verify_program_core(&prog2, &is_ld2, &p2m2, &[hash_meta], BPF_PROG_TYPE_SOCKET_FILTER, &mut log2).is_ok(),
        "spilled OrNull + spilled loop counter failed: {}",
        String::from_utf8_lossy(&log2)
    );

    // 3. BPF_PSEUDO_FUNC (src=4) + BPF_FUNC_FOR_EACH_MAP_ELEM (164) callback accessing caller Stack ctx & MapVal
    use image_sec::bpf::{BPF_FUNC_FOR_EACH_MAP_ELEM, BPF_PSEUDO_CALL, BPF_PSEUDO_FUNC};
    let prog3 = vec![
        // main [0..10]: init stack -16..-8, pass r1=map, r2=cb(+8 -> pc 10), r3=r10-16, r4=0, call 164; exit
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 2, off: 0, imm: 0 }, // 0
        BpfInsn { code: BPF_STX | BPF_MEM | BPF_DW, regs: (2 << 4) | 10, off: -16, imm: 0 }, // 1
        BpfInsn { code: BPF_LD | 0x18, regs: (BPF_PSEUDO_MAP_FD as u8) << 4 | 1, off: 0, imm: 0 }, // 2
        BpfInsn { code: 0, regs: 0, off: 0, imm: 0 }, // 3
        BpfInsn { code: BPF_LD | 0x18, regs: (BPF_PSEUDO_FUNC as u8) << 4 | 2, off: 0, imm: 6 }, // 4: tgt = 4+1+6 = 11
        BpfInsn { code: 0, regs: 0, off: 0, imm: 0 }, // 5
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (10 << 4) | 3, off: 0, imm: 0 }, // 6
        BpfInsn { code: BPF_ALU64 | BPF_ADD, regs: 3, off: 0, imm: -16 }, // 7
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 4, off: 0, imm: 0 }, // 8
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: 0, off: 0, imm: BPF_FUNC_FOR_EACH_MAP_ELEM }, // 9
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 }, // 10
        // callback [11..15]: read *(r3 + 0) [MapVal], read *(r4 + 0) [caller stack -16], subprog call(+1 -> 15), exit
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (3 << 4) | 6, off: 0, imm: 0 }, // 11
        BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (4 << 4) | 7, off: 0, imm: 0 }, // 12
        BpfInsn { code: BPF_ALU64 | BPF_ADD | 0x08, regs: (7 << 4) | 6, off: 0, imm: 0 }, // 13
        BpfInsn { code: BPF_JMP | BPF_CALL, regs: (BPF_PSEUDO_CALL as u8) << 4, off: 0, imm: 1 }, // 14 -> pc 16
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 }, // 15
        // subprog [16..18]: r0 = 0; exit
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 }, // 16
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 }, // 17
    ];
    let mut is_ld3 = vec![false; prog3.len()];
    is_ld3[3] = true;
    is_ld3[5] = true;
    let mut p2m3 = vec![usize::MAX; prog3.len()];
    p2m3[2] = 0;
    let mut log3 = Vec::new();
    assert!(
        bpf::verify_program_core(&prog3, &is_ld3, &p2m3, &[hash_meta], BPF_PROG_TYPE_SOCKET_FILTER, &mut log3).is_ok(),
        "BPF_PSEUDO_FUNC + for_each_map_elem failed: {}",
        String::from_utf8_lossy(&log3)
    );
    assert!(bpf::jit_encode(&prog3).is_some(), "prog3 with BPF_PSEUDO_FUNC should JIT cleanly");

    // 4. BPF_LD | BPF_B (0x10) | BPF_ABS and BPF_LD | BPF_H (0x08) | BPF_IND JIT encoding
    use image_sec::bpf::{BPF_ABS, BPF_IND, BPF_LD};
    let prog_ld = vec![
        BpfInsn { code: BPF_LD | 0x10 | BPF_ABS, regs: 0, off: 0, imm: 14 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (0 << 4) | 2, off: 0, imm: 0 },
        BpfInsn { code: BPF_LD | 0x08 | BPF_IND, regs: (2 << 4), off: 0, imm: 2 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    assert!(bpf::jit_encode(&prog_ld).is_some(), "BPF_LD ABS/IND should JIT cleanly");
}
