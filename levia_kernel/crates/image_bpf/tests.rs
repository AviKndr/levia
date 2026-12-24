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

fn verify_program_core_compat(
    insns: &[BpfInsn],
    is_ld_imm_hi: &[bool],
    pc_to_map: &[usize],
    map_metas: &[BpfMapMeta],
    prog_type: u32,
    log: &mut Vec<u8>,
) -> Result<u32, i32> {
    let mut ctx_pkt_ldx = Vec::new();
    bpf::verify_program_core_ex(insns, is_ld_imm_hi, pc_to_map, map_metas, prog_type, log, &mut ctx_pkt_ldx)
}

fn jit_encode_compat(insns: &[BpfInsn]) -> Option<Vec<u32>> {
    bpf::jit_encode_with_maps(insns, &[])
}

#[test]
fn bpf_verifier_and_jit_mov_exit() {
    let prog = [
        BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 42 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    let mut log = Vec::new();
    let ver = verify_program_core_compat(
        &prog,
        &[false, false],
        &[usize::MAX, usize::MAX],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    );
    assert!(ver.is_ok());
    let jit = jit_encode_compat(&prog).expect("jit mov+exit");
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
    let jit = jit_encode_compat(&prog).expect("jit lse atomics");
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
    let res = verify_program_core_compat(&prog, &is_ld, &p2m, &[], BPF_PROG_TYPE_CGROUP_DEVICE, &mut log)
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
    let res2 = verify_program_core_compat(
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
    let res3 = verify_program_core_compat(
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
    assert!(verify_program_core_compat(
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
    assert!(verify_program_core_compat(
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
    assert!(verify_program_core_compat(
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
    assert!(verify_program_core_compat(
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
        verify_program_core_compat(&prog1, &is_ld1, &p2m1, &[rb_meta], BPF_PROG_TYPE_KPROBE, &mut log1).is_ok(),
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
        verify_program_core_compat(&prog2, &is_ld2, &p2m2, &[hash_meta], BPF_PROG_TYPE_SOCKET_FILTER, &mut log2).is_ok(),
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
        verify_program_core_compat(&prog3, &is_ld3, &p2m3, &[hash_meta], BPF_PROG_TYPE_SOCKET_FILTER, &mut log3).is_ok(),
        "BPF_PSEUDO_FUNC + for_each_map_elem failed: {}",
        String::from_utf8_lossy(&log3)
    );
    assert!(jit_encode_compat(&prog3).is_some(), "prog3 with BPF_PSEUDO_FUNC should JIT cleanly");

    // 4. BPF_LD | BPF_B (0x10) | BPF_ABS and BPF_LD | BPF_H (0x08) | BPF_IND JIT encoding
    use image_sec::bpf::{BPF_ABS, BPF_IND, BPF_LD};
    let prog_ld = vec![
        BpfInsn { code: BPF_LD | 0x10 | BPF_ABS, regs: 0, off: 0, imm: 14 },
        BpfInsn { code: BPF_ALU64 | BPF_MOV | 0x08, regs: (0 << 4) | 2, off: 0, imm: 0 },
        BpfInsn { code: BPF_LD | 0x08 | BPF_IND, regs: (2 << 4), off: 0, imm: 2 },
        BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
    ];
    assert!(jit_encode_compat(&prog_ld).is_some(), "BPF_LD ABS/IND should JIT cleanly");
}

#[test]
fn bpf_verifier_moved_sec_regression_cases() {
    use image_sec::bpf::*;
    let ins = |code: u8, dst: u8, src: u8, off: i16, imm: i32| BpfInsn {
        code,
        regs: (dst & 0x0f) | ((src & 0x0f) << 4),
        off,
        imm,
    };

    // 1. Bounded loop
    let bounded_loop = [
        ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 0),
        ins(BPF_JMP | BPF_JGE, 1, 0, 2, 10),
        ins(BPF_ALU64 | BPF_ADD, 1, 0, 0, 1),
        ins(BPF_JMP | BPF_JA, 0, 0, -3, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 0, 1, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut log = Vec::new();
    let res = verify_program_core_compat(
        &bounded_loop,
        &vec![false; bounded_loop.len()],
        &vec![usize::MAX; bounded_loop.len()],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    );
    assert!(res.is_ok(), "bounded loop failed: {:?}", core::str::from_utf8(&log));
    assert!(!jit_encode_compat(&bounded_loop).expect("jit bounded loop").is_empty());

    // 2. Infinite loop rejection
    let inf_loop = [
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_JA, 0, 0, -1, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(
        &inf_loop,
        &vec![false; inf_loop.len()],
        &vec![usize::MAX; inf_loop.len()],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    ).is_err());

    // 3. Reject unknown helper ID
    let bad_helper = [
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, 9999),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert_eq!(
        verify_program_core_compat(
            &bad_helper,
            &vec![false; 2],
            &vec![usize::MAX; 2],
            &[],
            BPF_PROG_TYPE_SOCKET_FILTER,
            &mut log,
        ),
        Err(vfs::errno::EINVAL)
    );

    // 4. Reject ringbuf_reserve leak on exit; accept when submitted after NULL check
    let rb_meta = [BpfMapMeta {
        map_type: BPF_MAP_TYPE_RINGBUF,
        key_size: 0,
        value_size: 0,
        max_entries: 4096,
    }];
    let rb_leak = [
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 3),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 16),
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_RESERVE),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 1, 0),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(
        &rb_leak,
        &[false, true, false, false, false, false, false, false],
        &[0; 8],
        &rb_meta,
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    ).is_err());

    let rb_ok = [
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 3),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 16),
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_RESERVE),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 4, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 1, 0, 0, 0),
        ins(BPF_ST | BPF_MEM | 0x18, 1, 0, 0, 42),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_SUBMIT),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(
        &rb_ok,
        &[false, true, false, false, false, false, false, false, false, false, false, false],
        &[0; 12],
        &rb_meta,
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    ).is_ok());

    // 5. Subprogram call + spill/fill + MOVSX + BPF_END + MOD
    let subprog = [
        ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 0x1234),
        ins(BPF_ALU | BPF_END | 0x08, 1, 0, 0, 16),
        ins(BPF_STX | BPF_MEM | 0x18, 10, 1, -8, 0),
        ins(BPF_LDX | BPF_MEM | 0x18, 1, 10, -8, 0),
        ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 2),
        ins(BPF_ALU64 | BPF_MOD, 0, 0, 0, 7),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 0, 1, 8, 0),
        ins(BPF_ALU64 | BPF_ADD, 0, 0, 0, 5),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(
        &subprog,
        &[false; 10],
        &[usize::MAX; 10],
        &[],
        BPF_PROG_TYPE_SOCKET_FILTER,
        &mut log,
    ).is_ok());
    assert!(jit_encode_compat(&subprog).expect("jit subprog").len() > 20);
}

#[test]
fn bpf_a3_hostile_verifier_and_jit_rejections() {
    use image_sec::bpf::*;
    let ins = |code: u8, dst: u8, src: u8, off: i16, imm: i32| BpfInsn {
        code,
        regs: (dst & 0x0f) | ((src & 0x0f) << 4),
        off,
        imm,
    };
    let arr_meta = [BpfMapMeta {
        map_type: BPF_MAP_TYPE_ARRAY,
        key_size: 4,
        value_size: 8,
        max_entries: 1,
    }];
    let hash_meta = [BpfMapMeta {
        map_type: BPF_MAP_TYPE_HASH,
        key_size: 4,
        value_size: 8,
        max_entries: 4,
    }];
    let rb_meta = [BpfMapMeta {
        map_type: BPF_MAP_TYPE_RINGBUF,
        key_size: 0,
        value_size: 0,
        max_entries: 4096,
    }];

    // Defect 1a: Context write to pointer field (sockopt->optval at off=8) rejected
    let ctx_ptr_wr = [
        ins(BPF_ST | BPF_MEM | BPF_W, 1, 0, 8, 0),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 1),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut log = Vec::new();
    assert!(verify_program_core_compat(&ctx_ptr_wr, &[false; 3], &[usize::MAX; 3], &[], BPF_PROG_TYPE_CGROUP_SOCKOPT, &mut log).is_err());

    // Defect 1b: Storing non-scalar (Ctx pointer) into writable CGROUP_SOCKOPT field (off=32) rejected
    let ctx_nonscalar_wr = [
        ins(BPF_STX | BPF_MEM | BPF_W, 1, 1, 32, 0),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 1),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(&ctx_nonscalar_wr, &[false; 3], &[usize::MAX; 3], &[], BPF_PROG_TYPE_CGROUP_SOCKOPT, &mut log).is_err());

    // Defect 2a: 64-bit TO_BE (0x08) must not preserve constant range across byte swap
    let to_be_64 = [
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_STX | BPF_MEM | BPF_W, 10, 2, -4, 0),
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 2, 10, 0, 0),
        ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -4),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_LOOKUP_ELEM),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 5, 0),
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 1),
        ins(BPF_ALU | BPF_END | 0x08, 3, 0, 0, 64),
        ins(BPF_ALU64 | BPF_SUB, 3, 0, 0, 1),
        ins(BPF_ALU64 | BPF_ADD | 0x08, 0, 3, 0, 0),
        ins(BPF_ST | BPF_MEM | BPF_W, 0, 0, 0, 1),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut is_ld = vec![false; 15];
    is_ld[3] = true;
    log.clear();
    assert!(verify_program_core_compat(&to_be_64, &is_ld, &[0; 15], &arr_meta, BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 2b: 32-bit MOVSX (-1 zero-extended) must not retain signed [-128..127] range vs 64-bit compare
    let movsx32_oob = [
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, -1),
        ins(BPF_ALU | BPF_MOV | 0x08, 3, 3, 8, 0), // 32-bit movsx w3, (s8)w3 -> u32 0xffff_ffff (+4294967295)
        ins(BPF_JMP | BPF_JSGE, 3, 0, 1, 0),        // with bad smax=127 this branch looked constrained!
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_STX | BPF_MEM | BPF_W, 10, 2, -4, 0),
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 2, 10, 0, 0),
        ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -4),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_LOOKUP_ELEM),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 3, 0),
        ins(BPF_ALU64 | BPF_AND, 3, 0, 0, 255),
        ins(BPF_ALU64 | BPF_ADD | 0x08, 0, 3, 0, 0), // if smin/smax were [0..127], bounds would be 0..127, still >8 -> force 0 with >>7!
        ins(BPF_ALU64 | BPF_RSH, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let _ = movsx32_oob;
    // Simpler MOVSX32 check: w3 = -1; movsx32 r3, (s8)r3; r3 >>= 8 (if verifier falsely knew smin=-128..127 and refined r3>=0 -> smax=127, r3>>7==0, so map+r3 would pass!)
    let movsx32_ref = [
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, -1),
        ins(BPF_ALU | BPF_MOV | 0x08, 3, 3, 8, 0),
        ins(BPF_JMP | BPF_JSGE, 3, 0, 1, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0), // if <0 exit
        ins(BPF_ALU64 | BPF_RSH, 3, 0, 0, 7), // if smax was 127 => 0! runtime 0xffff_ffff >> 7 = 0x01ff_ffff!
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_STX | BPF_MEM | BPF_W, 10, 2, -4, 0),
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 2, 10, 0, 0),
        ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -4),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_LOOKUP_ELEM),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 2, 0),
        ins(BPF_ALU64 | BPF_ADD | 0x08, 0, 3, 0, 0),
        ins(BPF_ST | BPF_MEM | BPF_W, 0, 0, 0, 1),
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut ld_m = vec![false; 17];
    ld_m[8] = true;
    log.clear();
    assert!(verify_program_core_compat(&movsx32_ref, &ld_m, &[0; 17], &arr_meta, BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 3a: Callee reading uninitialized callee stack even after caller initialized stack[-8]
    let uninit_callee = [
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_STX | BPF_MEM | BPF_DW, 10, 2, -8, 0),
        ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 1),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ins(BPF_LDX | BPF_MEM | BPF_DW, 0, 10, -8, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(&uninit_callee, &[false; 6], &[usize::MAX; 6], &[], BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 3b: Callee overwriting caller spilled map pointer via CallerStack arg invalidates spill on return
    let callee_clobber_spill = [
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0), // pc 0
        ins(0, 0, 0, 0, 0),                          // pc 1
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),        // pc 2
        ins(BPF_STX | BPF_MEM | BPF_W, 10, 2, -16, 0), // pc 3
        ins(BPF_ALU64 | BPF_MOV | 0x08, 2, 10, 0, 0), // pc 4
        ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -16),      // pc 5
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_LOOKUP_ELEM), // pc 6
        ins(BPF_JMP | BPF_JEQ, 0, 0, 7, 0),          // pc 7 -> 15
        ins(BPF_STX | BPF_MEM | BPF_DW, 10, 0, -8, 0), // pc 8 spill MapVal at -8
        ins(BPF_ALU64 | BPF_MOV | 0x08, 1, 10, 0, 0), // pc 9 r1 = caller stack
        ins(BPF_ALU64 | BPF_ADD, 1, 0, 0, -8),       // pc 10 r1 = &caller_stack[-8]
        ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 5), // pc 11 -> pc 17
        ins(BPF_LDX | BPF_MEM | BPF_DW, 6, 10, -8, 0), // pc 12 fill caller spill (now scalar!)
        ins(BPF_LDX | BPF_MEM | BPF_W, 0, 6, 0, 0),  // pc 13 deref overwritten spill -> MUST FAIL!
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),         // pc 14
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),        // pc 15
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),         // pc 16
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 99),       // pc 17 callee overwrites *(r1 + 0) = 99
        ins(BPF_STX | BPF_MEM | BPF_DW, 1, 2, 0, 0), // pc 18
        ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),        // pc 19
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),         // pc 20
    ];
    let mut ld_c = vec![false; 21];
    ld_c[1] = true;
    log.clear();
    assert!(verify_program_core_compat(&callee_clobber_spill, &ld_c, &[0; 21], &arr_meta, BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 3c: Callee returning pointer to its own local stack rejected on caller deref
    let ret_local_stack = [
        ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 2),
        ins(BPF_LDX | BPF_MEM | BPF_W, 0, 0, -8, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 0, 10, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    log.clear();
    assert!(verify_program_core_compat(&ret_local_stack, &[false; 5], &[usize::MAX; 5], &[], BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 4a: Use-after-MAP_DELETE_ELEM (also via spilled copy!)
    let del_uaf = [
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_STX | BPF_MEM | BPF_W, 10, 2, -4, 0),
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 2, 10, 0, 0),
        ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -4),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_LOOKUP_ELEM),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 7, 0),
        ins(BPF_STX | BPF_MEM | BPF_DW, 10, 0, -16, 0), // spill MapVal!
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 2, 10, 0, 0),
        ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -4),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_DELETE_ELEM),
        ins(BPF_LDX | BPF_MEM | BPF_DW, 6, 10, -16, 0), // reload invalidated spill!
        ins(BPF_LDX | BPF_MEM | BPF_W, 0, 6, 0, 0),    // deref MUST FAIL!
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut ld_d = vec![false; 17];
    ld_d[3] = true;
    ld_d[10] = true;
    log.clear();
    assert!(verify_program_core_compat(&del_uaf, &ld_d, &[0; 17], &hash_meta, BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 4b: Use-after-RINGBUF_SUBMIT via stack spill
    let rb_spill_uaf = [
        ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 8),
        ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_RESERVE),
        ins(BPF_JMP | BPF_JEQ, 0, 0, 5, 0),
        ins(BPF_STX | BPF_MEM | BPF_DW, 10, 0, -8, 0), // spill Ringbuf ptr
        ins(BPF_ALU64 | BPF_MOV | 0x08, 1, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV, 2, 0, 0, 0),
        ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_RINGBUF_SUBMIT),
        ins(BPF_LDX | BPF_MEM | BPF_DW, 6, 10, -8, 0), // reload submitted Ringbuf ptr
        ins(BPF_LDX | BPF_MEM | BPF_W, 0, 6, 0, 0),    // UAF deref MUST FAIL!
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let mut ld_r = vec![false; 13];
    ld_r[1] = true;
    log.clear();
    assert!(verify_program_core_compat(&rb_spill_uaf, &ld_r, &[0; 13], &rb_meta, BPF_PROG_TYPE_SOCKET_FILTER, &mut log).is_err());

    // Defect 6: JIT BPF_PSEUDO_MAP_FD with map_tokens does not emit blr x26 (0xd63f_0340)
    let map_load_prog = [
        ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 77),
        ins(0x18, 2, BPF_PSEUDO_MAP_FD as u8, 0, 0),
        ins(0, 0, 0, 0, 0),
        ins(BPF_ALU64 | BPF_MOV | 0x08, 0, 1, 0, 0),
        ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
    ];
    let toks = [0u64, 0x4000_0000_0000_002a, 0, 0, 0];
    let jit_m = bpf::jit_encode_with_maps(&map_load_prog, &toks).expect("jit with map token");
    assert!(!jit_m.contains(&0xd63f_0340u32), "JIT BPF_PSEUDO_MAP_FD must not emit blr x26!");
}

/// A value with signed range [x, 5] where x < 0 can still be any huge
/// unsigned number (-1 == u64::MAX). The checker must not lower umax to 5
/// unless smin >= 0; otherwise the unsigned `> 5` branch below is wrongly
/// treated as dead and its invalid read is never checked.
#[test]
fn bpf_verifier_signed_range_does_not_clamp_umax_when_smin_negative() {
    use image_sec::bpf::{BPF_JA, BPF_JSGT, BPF_PROG_TYPE_CGROUP_DEVICE, BPF_SUB};
    let build = |dead_branch: BpfInsn| {
        vec![
            // r6 = *(u32 *)(r1 + 0)            [0, 2^32-1]
            BpfInsn { code: BPF_LDX | BPF_MEM | BPF_W, regs: (1 << 4) | 6, off: 0, imm: 0 },
            // r6 -= 1                           may be -1
            BpfInsn { code: BPF_ALU64 | BPF_SUB, regs: 6, off: 0, imm: 1 },
            // if r6 s> 5 goto out
            BpfInsn { code: BPF_JMP | BPF_JSGT, regs: 6, off: 3, imm: 5 },
            // if r6 > 5 (unsigned) goto bad     taken at run time when r6 == -1
            BpfInsn { code: BPF_JMP | BPF_JGT, regs: 6, off: 1, imm: 5 },
            BpfInsn { code: BPF_JMP | BPF_JA, regs: 0, off: 1, imm: 0 },
            dead_branch,
            // out: r0 = 0; exit
            BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 0 },
            BpfInsn { code: BPF_JMP | BPF_EXIT, regs: 0, off: 0, imm: 0 },
        ]
    };
    // Control: with a harmless instruction in the branch the program verifies.
    let ok = build(BpfInsn { code: BPF_ALU64 | BPF_MOV, regs: 0, off: 0, imm: 1 });
    let mut log = Vec::new();
    let r = verify_program_core_compat(
        &ok,
        &vec![false; ok.len()],
        &vec![usize::MAX; ok.len()],
        &[],
        BPF_PROG_TYPE_CGROUP_DEVICE,
        &mut log,
    );
    assert!(r.is_ok(), "control program must verify: {:?}", r);
    // The branch is reachable (r6 == -1), so a load through uninitialised r9
    // there must be rejected.
    let bad = build(BpfInsn { code: BPF_LDX | BPF_MEM | BPF_DW, regs: (9 << 4), off: 0, imm: 0 });
    let mut log2 = Vec::new();
    let r2 = verify_program_core_compat(
        &bad,
        &vec![false; bad.len()],
        &vec![usize::MAX; bad.len()],
        &[],
        BPF_PROG_TYPE_CGROUP_DEVICE,
        &mut log2,
    );
    assert!(r2.is_err(), "reachable uninitialised load was accepted");
}

mod batch57 {
    use super::*;
    use image_sec::bpf::*;

    fn ins(code: u8, dst: u8, src: u8, off: i16, imm: i32) -> BpfInsn {
        BpfInsn { code, regs: (src << 4) | dst, off, imm }
    }

    /// Runs the checker on `prog`; ld_imm64's second slots are found by code 0
    /// after 0x18, and every map reference is map 0.
    fn check(prog: &[BpfInsn], metas: &[BpfMapMeta], ptype: u32) -> Result<u32, i32> {
        let mut hi = vec![false; prog.len()];
        for i in 0..prog.len() {
            if prog[i].code == 0x18 && !hi[i] {
                hi[i + 1] = true;
            }
        }
        verify_program_core_compat(prog, &hi, &vec![0; prog.len()], metas, ptype, &mut Vec::new())
    }

    fn array_meta() -> [BpfMapMeta; 1] {
        [BpfMapMeta { map_type: BPF_MAP_TYPE_ARRAY, key_size: 4, value_size: 8, max_entries: 4 }]
    }

    const X: u8 = 0x08;

    fn lookup_key0() -> Vec<BpfInsn> {
        vec![
            ins(BPF_ST | BPF_MEM | BPF_W, 10, 0, -4, 0),
            ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
            ins(0, 0, 0, 0, 0),
            ins(BPF_ALU64 | BPF_MOV | X, 2, 10, 0, 0),
            ins(BPF_ALU64 | BPF_ADD, 2, 0, 0, -4),
            ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_MAP_LOOKUP_ELEM),
        ]
    }

    /// The step budget runs out inside the last path, which is no longer on
    /// the worklist. Its load through r9 (never written) must still be found.
    #[test]
    fn a_path_the_budget_cuts_short_is_not_accepted() {
        let build = |iters: i32, bad: bool| {
            let mut p = vec![
                ins(BPF_LDX | BPF_MEM | BPF_W, 6, 1, 0, 0),
                ins(BPF_JMP | BPF_JNE, 6, 0, 102, 7),
            ];
            for _ in 0..100 {
                p.push(ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0));
            }
            p.push(if bad { ins(BPF_LDX | BPF_MEM | BPF_DW, 0, 9, 0, 0) } else { ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0) });
            p.push(ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0));
            p.push(ins(BPF_ALU64 | BPF_MOV, 7, 0, 0, 0));
            p.push(ins(BPF_ALU64 | BPF_ADD, 7, 0, 0, 1));
            p.push(ins(BPF_JMP | BPF_JLT, 7, 0, -2, iters));
            p.push(ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0));
            p.push(ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0));
            p
        };
        assert!(check(&build(100, false), &[], BPF_PROG_TYPE_SOCKET_FILTER).is_ok());
        assert!(check(&build(100, true), &[], BPF_PROG_TYPE_SOCKET_FILTER).is_err());
        // each iteration is two or three steps and the path is 100 long, so
        // one of these ends inside it (21810 did, and was accepted)
        for iters in [21795, 21810, 21825, 21840] {
            assert!(
                check(&build(iters, true), &[], BPF_PROG_TYPE_SOCKET_FILTER).is_err(),
                "accepted with {iters} iterations"
            );
        }
    }

    /// r0 holding a pointer into the caller's stack is not readable in the
    /// callee, where the same abstract value would mean the callee's stack.
    #[test]
    fn callee_does_not_inherit_r0() {
        let p = [
            ins(BPF_ST | BPF_MEM | BPF_DW, 10, 0, -8, 0),
            ins(BPF_ALU64 | BPF_MOV | X, 0, 10, 0, 0),
            ins(BPF_ALU64 | BPF_ADD, 0, 0, 0, -8),
            ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 2),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ins(BPF_ST | BPF_MEM | BPF_DW, 0, 0, 0, 1),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ];
        assert_eq!(check(&p, &[], BPF_PROG_TYPE_SOCKET_FILTER), Err(13));
    }

    /// bpf_for_each_map_elem() returns how many elements it visited, not what
    /// the callback returned.
    #[test]
    fn for_each_result_is_not_the_callbacks() {
        let build = |cb_ret: i32, use_r0: bool| {
            let mut p = lookup_key0();
            p.extend([
                ins(BPF_JMP | BPF_JEQ, 0, 0, 9, 0),
                ins(BPF_ALU64 | BPF_MOV | X, 6, 0, 0, 0),
                ins(0x18, 1, BPF_PSEUDO_MAP_FD as u8, 0, 0),
                ins(0, 0, 0, 0, 0),
                ins(0x18, 2, BPF_PSEUDO_FUNC as u8, 0, 8),
                ins(0, 0, 0, 0, 0),
                ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0),
                ins(BPF_ALU64 | BPF_MOV, 4, 0, 0, 0),
                ins(BPF_JMP | BPF_CALL, 0, 0, 0, BPF_FUNC_FOR_EACH_MAP_ELEM),
                if use_r0 { ins(BPF_ALU64 | BPF_ADD | X, 6, 0, 0, 0) } else { ins(BPF_ALU64 | BPF_ADD, 6, 0, 0, 0) },
                // the lookup's miss lands here with r6 unset: leave
                ins(BPF_JMP | BPF_JEQ, 0, 0, 0, 0),
                ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
                ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, cb_ret),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ]);
            p
        };
        let m = array_meta();
        assert!(check(&build(0, false), &m, BPF_PROG_TYPE_SOCKET_FILTER).is_ok());
        assert!(check(&build(1, false), &m, BPF_PROG_TYPE_SOCKET_FILTER).is_ok());
        assert_eq!(check(&build(0, true), &m, BPF_PROG_TYPE_SOCKET_FILTER), Err(13));
        assert_eq!(check(&build(2, false), &m, BPF_PROG_TYPE_SOCKET_FILTER), Err(22));
    }

    /// Two calls of one lookup function give two pointers; a null check of the
    /// second says nothing about the first.
    #[test]
    fn null_check_does_not_cover_an_earlier_call() {
        let build = |read_reg: u8| {
            let mut p = vec![
                ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 7),
                ins(BPF_ALU64 | BPF_MOV | X, 6, 0, 0, 0),
                ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 5),
                ins(BPF_JMP | BPF_JEQ, 0, 0, 2, 0),
                ins(BPF_LDX | BPF_MEM | BPF_DW, 0, read_reg, 0, 0),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
                ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ];
            p.extend(lookup_key0());
            p.push(ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0));
            p
        };
        let m = array_meta();
        assert!(check(&build(0), &m, BPF_PROG_TYPE_SOCKET_FILTER).is_ok());
        assert_eq!(check(&build(6), &m, BPF_PROG_TYPE_SOCKET_FILTER), Err(13));
    }

    /// A 32-bit comparison sees half a pointer.
    #[test]
    fn jmp32_does_not_check_pointers() {
        let null_check = |cls: u8| {
            let mut p = lookup_key0();
            p.extend([
                ins(cls | BPF_JNE, 0, 0, 2, 0),
                ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
                ins(BPF_LDX | BPF_MEM | BPF_DW, 0, 0, 0, 0),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ]);
            p
        };
        let m = array_meta();
        assert!(check(&null_check(BPF_JMP), &m, BPF_PROG_TYPE_SOCKET_FILTER).is_ok());
        assert_eq!(check(&null_check(BPF_JMP32), &m, BPF_PROG_TYPE_SOCKET_FILTER), Err(13));
        let pkt = |cls: u8| {
            [
                ins(BPF_LDX | BPF_MEM | BPF_W, 2, 1, 76, 0),
                ins(BPF_LDX | BPF_MEM | BPF_W, 3, 1, 80, 0),
                ins(BPF_ALU64 | BPF_MOV | X, 4, 2, 0, 0),
                ins(BPF_ALU64 | BPF_ADD, 4, 0, 0, 4),
                ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
                ins(cls | BPF_JGT | X, 4, 3, 1, 0),
                ins(BPF_LDX | BPF_MEM | BPF_W, 0, 2, 0, 0),
                ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ]
        };
        assert!(check(&pkt(BPF_JMP), &[], BPF_PROG_TYPE_SCHED_CLS).is_ok());
        assert_eq!(check(&pkt(BPF_JMP32), &[], BPF_PROG_TYPE_SCHED_CLS), Err(13));
    }

    /// Functions do not share instructions or fall into one another.
    #[test]
    fn jumps_stay_in_their_function() {
        let into_main = [
            ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 2),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_JA, 0, 0, -3, 0),
        ];
        assert_eq!(check(&into_main, &[], BPF_PROG_TYPE_SOCKET_FILTER), Err(22));
        let falls_in = [
            ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 1),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ];
        assert_eq!(check(&falls_in, &[], BPF_PROG_TYPE_SOCKET_FILTER), Err(22));
    }

    /// Word offset, relative to `at`, that the branch at `at` jumps to.
    fn b_off(w: u32) -> i64 {
        (((w & 0x03ff_ffff) << 6) as i32 >> 6) as i64
    }

    /// A loop back to a function's first instruction must not run its prologue
    /// again; a call must.
    #[test]
    fn jit_loop_to_function_entry_skips_the_prologue() {
        let p = [
            ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 5),
            ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, 1),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
            ins(BPF_ALU64 | BPF_SUB, 1, 0, 0, 1),
            ins(BPF_JMP | BPF_JEQ, 1, 0, 1, 0),
            ins(BPF_JMP | BPF_JA, 0, 0, -3, 0),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 42),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ];
        assert!(check(&p, &[], BPF_PROG_TYPE_SOCKET_FILTER).is_ok());
        let code = jit_encode_compat(&p).expect("jit");
        let bl = code.iter().position(|w| w & 0xfc00_0000 == 0x9400_0000).unwrap();
        let entry = (bl as i64 + b_off(code[bl])) as usize;
        assert_eq!(code[entry], 0xd503_245f, "the call lands on the prologue");
        let b = code.iter().rposition(|w| w & 0xfc00_0000 == 0x1400_0000).unwrap();
        let land = (b as i64 + b_off(code[b])) as usize;
        assert_eq!(land, entry + 8, "the loop lands after it");
        assert!(jit_encode_compat(&[
            ins(BPF_JMP | BPF_CALL, 0, BPF_PSEUDO_CALL as u8, 0, -1),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ]).is_none());
    }

    #[test]
    fn jit_zeroes_the_stack_and_guards_atomics() {
        let p = [
            ins(BPF_ST | BPF_MEM | BPF_DW, 10, 0, -8, 0),
            ins(BPF_ALU64 | BPF_MOV, 1, 0, 0, 1),
            ins(BPF_STX | BPF_ATOMIC | BPF_DW, 10, 1, -8, 0),
            ins(BPF_STX | BPF_ATOMIC | BPF_W, 10, 1, -8, BPF_AND as i32),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ];
        let code = jit_encode_compat(&p).expect("jit");
        for k in 0..32u32 {
            // stp xzr, xzr, [sp, #16 * k]
            assert!(code.contains(&(0xa900_7fff | ((2 * k) << 15))), "stp {k}");
        }
        // tst x10, #7; b.ne past the one atomic
        let t = code.iter().position(|&w| w == 0xf240_0800 | (10 << 5) | 31).expect("tst #7");
        assert_eq!(code[t + 1], 0x5400_0001 | (2 << 5));
        // tst x10, #3; b.ne past mvn and the atomic
        let t = code.iter().position(|&w| w == 0xf240_0400 | (10 << 5) | 31).expect("tst #3");
        assert_eq!(code[t + 1], 0x5400_0001 | (3 << 5));
        let none = jit_encode_compat(&[
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ]).unwrap();
        assert!(!none.contains(&0xa900_7fff), "no stack use, nothing to clear");
    }

    /// BPF_ALU64 | BPF_END swaps bytes whatever the source bit says.
    #[test]
    fn alu64_end_is_bswap() {
        let v = 0x1122_3344_5566_7788u64;
        for (bits, sw, le) in [(16, 0x8877, 0x7788), (32, 0x8877_6655, 0x5566_7788), (64, 0x8877_6655_4433_2211, v)] {
            assert_eq!(eval_end_word(true, bits, v), Some(sw));
            assert_eq!(eval_end_word(false, bits, v), Some(le));
        }
        assert_eq!(eval_end_word(true, 8, v), None);
        for x in [0u64, 0x7f, 0x80, 0xff, 0x7fff, 0x8000, 0xffff_8000, 0x1_7fff_ffff, u64::MAX] {
            assert_eq!(eval_movsx_word(true, 8, x), Some(x as i8 as i64 as u64));
            assert_eq!(eval_movsx_word(false, 16, x), Some(x as i16 as i32 as u32 as u64));
            assert_eq!(eval_movsx_word(true, 32, x), Some(x as i32 as i64 as u64));
        }
        assert_eq!(eval_movsx_word(true, 7, 1), None);
        // r3 = 1; bswap64 r3 (2^56); the checker must not still think it is 1
        let mut p = lookup_key0();
        p.extend([
            ins(BPF_JMP | BPF_JEQ, 0, 0, 4, 0),
            ins(BPF_ALU64 | BPF_MOV, 3, 0, 0, 0x100),
            ins(BPF_ALU64 | BPF_END, 3, 0, 0, 64),
            ins(BPF_ALU64 | BPF_SUB, 3, 0, 0, 0x100),
            ins(BPF_ALU64 | BPF_ADD | X, 0, 3, 0, 0),
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 0),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ]);
        assert_eq!(check(&p, &array_meta(), BPF_PROG_TYPE_SOCKET_FILTER), Err(13));
        let code = jit_encode_compat(&[
            ins(BPF_ALU64 | BPF_MOV, 0, 0, 0, 1),
            ins(BPF_ALU64 | BPF_END, 0, 0, 0, 64),
            ins(BPF_JMP | BPF_EXIT, 0, 0, 0, 0),
        ]).unwrap();
        assert!(code.contains(&(0xdac0_0c00 | (7 << 5) | 7)), "rev x7, x7");
    }
}

#[test]
fn map_values_shared_between_threads_keep_every_change() {
    use crate::cells::*;
    let v = ValBuf::new(&[0u8; 20]);
    assert_eq!((v.len, v.cells.len()), (20, 3));
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| {
                for _ in 0..20_000 {
                    cells_update(&v.cells, 0, 8, BPF_ADD as i32, 1, 0).unwrap();
                    cells_update(&v.cells, 8, 4, BPF_ADD as i32, 1, 0).unwrap();
                    cells_update(&v.cells, 12, 4, BPF_ADD as i32 | BPF_ATOMIC_FETCH, 2, 0).unwrap();
                }
            });
        }
    });
    let b = v.to_vec();
    assert_eq!(u64::from_le_bytes(b[..8].try_into().unwrap()), 80_000);
    assert_eq!(u32::from_le_bytes(b[8..12].try_into().unwrap()), 80_000);
    assert_eq!(u32::from_le_bytes(b[12..16].try_into().unwrap()), 160_000);
}

#[test]
fn map_value_accesses_of_every_width_and_offset() {
    use crate::cells::*;
    let init: Vec<u8> = (0..24).map(|i| i * 7 + 3).collect();
    for sz in [1usize, 2, 4, 8] {
        for off in 0..=24usize {
            let v = ValBuf::new(&init);
            let ok = off + sz <= 24;
            let val = 0x8182_8384_8586_8788u64;
            let mut want = init.clone();
            if ok {
                let mut w = [0u8; 8];
                w[..sz].copy_from_slice(&init[off..off + sz]);
                assert_eq!(cells_load(&v.cells, off, sz), Some(u64::from_le_bytes(w)));
                want[off..off + sz].copy_from_slice(&val.to_le_bytes()[..sz]);
            } else {
                assert_eq!(cells_load(&v.cells, off, sz), None);
            }
            assert_eq!(cells_store(&v.cells, off, sz, val), ok);
            assert_eq!(v.to_vec(), want);
        }
    }
    let v = ValBuf::new(&init);
    assert!(!cells_store(&v.cells, usize::MAX, 8, 1) && cells_load(&v.cells, usize::MAX, 8).is_none());
    assert!(cells_update(&v.cells, 6, 4, BPF_ADD as i32, 1, 0).is_err());
    assert!(cells_update(&v.cells, 0, 4, 0x77, 1, 0).is_err());
}

#[test]
fn compare_and_exchange_32_ignores_the_high_half_of_r0() {
    use crate::cells::*;
    let v = ValBuf::new(&[5, 0, 0, 0, 9, 0, 0, 0]);
    assert_eq!(cells_update(&v.cells, 0, 4, BPF_ATOMIC_CMPXCHG, 0x7_0000_0008, 0x1_0000_0005), Ok(5));
    assert_eq!(v.to_vec(), [8, 0, 0, 0, 9, 0, 0, 0]);
    assert_eq!(cells_update(&v.cells, 0, 8, BPF_ATOMIC_CMPXCHG, 1, 8), Ok(0x9_0000_0008));
    assert_eq!(cells_update(&v.cells, 4, 4, BPF_ATOMIC_XCHG, 3, 0), Ok(9));
    assert_eq!(v.to_vec(), [8, 0, 0, 0, 3, 0, 0, 0]);
}
