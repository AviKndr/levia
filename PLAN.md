# Levia Security, Integrity, Verification & Honesty Remediation Plan

> [!CAUTION]
> **MANDATORY FIRST PRIORITY (Supersedes prior optimization `PLAN.md`, archived at commit `ff535c5`):**
> A full-tree audit of `~/levia` (`HEAD ff535c5`, 294 kernel files / ~389K lines + gates, harnesses, benchmarks, and `levia_os` userland) uncovered **systemic privilege-boundary collapses, memory-isolation flaws, filesystem corruption bugs, eBPF checker breaks, DoS-by-allocation panics, silently unenforced security features, and overstated verification/benchmark claims**.
>
> **Execution Rule:** Every phase in this plan (`A0` -> `A9`) must be completed and verified **before** starting [`Tradeoff_plan.md`](Tradeoff_plan.md), [`REAL_DEVICE_PLAN.md`](REAL_DEVICE_PLAN.md), or [`NOVEL_ARCH_PLAN.md`](NOVEL_ARCH_PLAN.md). No optimization is permitted to weaken a security check, silence a gate, or bypass a shared operation path.

---

## Status (checked 2026-12-24, branch `remediation/complete-plan`)

Evidence is in committed files:
- `docs/results/2026-12-22/b114-b129.md`: images b114–b129 (batches 57–73), SHA-256 `f1f0f7faa5fb…` for b129, the final image. Android launches that stopped (memory reporting `lmkd` needs, then a `mediaserver` deadlock caused by two binder death notices in one read), CPU timers, CPUs after a kexec, OOM kills with memory to spare, holes in the eBPF checker, reclaim that evicted running code, and a TLB fault that showed a new process a dead one's memory. On b129 every suite passes; `seccomp_bpf` under load and Android launches with memory full still have the faults listed under open items
- `docs/results/2026-12-18/b105-b113.md`: images b105–b113 (batches 48–56), SHA-256 `6371699a…` for b113. CRIU stop by stop: on b105–b110 each image's stop, a probe against stock 7.3 on the call CRIU made, and the batch that fixed it (49–53). Batch 54 brings the CPUs back after a kexec on QEMU's HVF, and m12b now requires 4 CPUs in both kernels. Batches 55 and 56 keep the CPU-time clocks from going back, which one of b111's strict diffs caught in `inconsistency-check`. On b111 and b113: every suite, three strict diffs (all exit 0), LTP syscalls and socket, `seccomp_bpf` under load in 10 boots, `pidfd_test` alone 20 times, the probes, and CRIU: `criu dump` and `criu restore` exit 0, and Track B's `b3_snapshot_resume` passes.
- `docs/results/2026-12-13/b104.md`: images b103 (`5b7682a`, batch 46; a gate only) and b104 (`640dba6`, batch 47), SHA-256 `6aa812d0…` for b104. b103's gate found the one place batch 46 differed from stock: an exit while still group-stopped continued itself (batch 47). On b104: every suite, three strict diffs (all exit 0), LTP syscalls and socket, `seccomp_bpf` under load in 10 boots, `pidfd_test` alone 20 times (all pass), and the probes. `p81.c`–`p83.c` now match stock, and no ptrace stop outlives its tracer. Track B's CRIU stops at `/proc/<pid>/timers`, which batch 48 (`328346e`) adds.
- `docs/results/2026-12-13/b102.md`: image b102 (`b8fd785`, batch 45), SHA-256 `54b2f8a3…`. Every suite, three strict diffs (all exit 0, and `pidfd_test` finishes its eighth test), LTP syscalls and socket, and `seccomp_bpf` under load in 10 boots. Track B's CRIU gets through kerndat and stops at `task/<pid>/children`. It also covers batch 46 (`5b7682a`): ptrace stops that outlived their tracer (the `ptrace.skip_after` stall), group stops of traced processes, orphaned process groups, `task/<tid>/children`, and coarse clocks up to 126 ms stale, which `pidfd_test`'s whole-second checks failed on.
- `docs/results/2026-12-13/b101.md`: images b100 (`0ee5c44`, batch 43) and b101 (`9f2552b`, batch 44), SHA-256 `86c74c8e…` for b101. Batch 43 makes fd links follow renames, adds `/proc/<pid>/map_files` and fixes datagram POLLOUT; b100's console check caught a lock taken in the wrong order, fixed in `a295754`. Batch 44 adds the `/proc/<pid>` entries and `PR_SET_MM` that CRIU's kerndat reads. Every suite on b101, three strict diffs (one failed in `pidfd_test`, below; the other two hid a `pidfd_test` timeout), LTP syscalls and socket, and `seccomp_bpf` under load in 10 boots. It also covers batch 45 (`031181a`): SIGCONT acting when sent, which the timeout came from, and `SO_BUF_LOCK`, where Track B's CRIU stopped on b101
- `docs/results/2026-12-13/b99.md`: image b99 (`b7d6181`, batch 42), SHA-256 `ab881519…`. Batch 42 fixes the paths of removed files in `/proc` and AF_UNIX datagram queueing (sender wakeup, `net.unix.max_dgram_qlen`), and adds eBPF proof stage 2a. Every suite, three strict diffs, and LTP syscalls and socket against stock 7.3: no regressions, and no case changing result across b98's and b99's runs. Under load, `seccomp_bpf` runs fast or slow depending on the boot, and `tsync_vs_dead_thread_leader` fails only in slow boots.
- `docs/results/2026-12-13/b98.md`: images b97 (`579b71b`, batch 40) and b98 (`954024c`, batches 40–41), SHA-256 `c1a5e2a5…` for b98. Batch 40 fixes the 14 LTP syscalls tests that passed on stock and failed on b96, and batch 41 the keyctl command b97's probe case still refused, plus the first M5 proof links. Every suite was run on b98. LTP syscalls and socket against stock 7.3 show no regression. Three more strict diffs: 0 unexpected regressions in each, and no result changing on either side across b96's and b98's runs. Also three differences from stock, found by probes on b98, that batch 42 fixes.
- `docs/results/2026-12-13/b96.md`: image b96 (`1d614f4`, batch 39), SHA-256 `9c1dd083…`: a lost `poll()` wakeup in the 1-byte pipe write fast path found and fixed, every suite, and three more strict diffs against stock 7.3 (0 unexpected regressions in each, no result changing on either side across b95's and b96's runs).
- `docs/results/2026-12-13/b95.md`: image b95 (`b110f35`, batch 38), SHA-256 `04248e3d…`: a scheduler starvation found under load and fixed, every suite, and three more strict diffs against stock 7.3 (0 unexpected regressions in each, no result changing on either side across b94's and b95's runs).
- `docs/results/2026-12-13/b94.md`: image b94 (`e1e4b74`, batches 36–37), SHA-256 `7eb57347…`: every suite, three strict diffs against stock 7.3 (0 unexpected regressions in each, no Levia-side result changing between runs), and Levia under CPU load.
- `docs/results/2026-12-13/b93.md`: every suite on image b93 (`50101a4`, batch 35), SHA-256 `ebe829b2…`, and the strict diff against stock 7.3: 0 unexpected regressions.
- `docs/results/2026-12-13/b89.md`–`b92.md`: images b89–b92 (batches 23–34), each with its diff against stock 7.3, its probes and the cause of every regression it showed. The `diff-suites-report-b8*.json`/`b9*.json` files sit beside them.
- `docs/results/2026-12-12/b88.md`: every suite on image b88 (`82d5533`, batch 22), SHA-256 `e2719f91…`, the diff against stock 7.3, and the batch 22 probes on b87, b88 and stock 7.3.
- `docs/results/2026-12-12/b87.md`: image b87 (`488172a`, batch 21), SHA-256 `f0289262…`: the diff and every suite but Android.
- `docs/results/2026-12-12/b86.md`: image b86 (`a47249e`), with the cause of each regression at b86 and the batch 20 probes.
- `docs/results/2026-12-12/b84.md` and `b85.md`: batches 12–18, each with its diff against stock 7.3. The `diff-suites-report-b8*.json` files sit beside them.
- `docs/results/2026-12-10/b81.md`: every suite on image b81, SHA-256 `221db66c…`. Benchmarks, LTP and CI were last measured on b81; rows that cite them say so.
- `docs/results/2026-12-10/probes-before-after.md`: probes for the batch 9–11 fixes, before and after each fix and on stock 7.3.
- `docs/diff-suites-triage.md` (b81) and `docs/results/2026-12-10/diff-suites-report-b81.json`: the ABI differences at b81, grouped by root cause. `b88.md` lists the 8 left.
- `benchmarks/2026-12-24-b129/`: benchmark results on b129, with every metric that moved since b113.
- `benchmarks/2026-12-19-b113/`: benchmark results on b113.
- `benchmarks/2026-12-11-b81/`: benchmark results on b81.
- `tools/test_remediation.c`: the regression probes.

Commit messages `30f6398`, `cda2eb5`, `1b51fde`, `7ee4239` and those of batches 12–37 give the per-batch evidence. Raw logs stay in the git-ignored `.build/results/remediation/`.

| Phase / checkpoint | Status | Evidence |
| :--- | :--- | :--- |
| A0–A1 (M1) | ✅ Done | b98: M1 20/20; remediation probes 61/61 + W^X audit |
| A2–A3 (M2) | ✅ Done, except the eBPF soundness proof (A8) | b98: M2 9/9 (b94–b96: 9/9) with the corrected `a22_ro_mprotect_blocked` probe. The committed probe failed on b85 and b86 because batch 17 made memfd sealing follow Linux 6.7+ (`b86.md`) |
| A4–A5 (M3) | ✅ Done | b98: M3 7/7 |
| A6 (M4a) | ✅ Done; SELinux still boots permissive | b98: M4a 7/7; Android `selinux_binary_policy_enforcing_denial` passes after `enforce=1` |
| A7.1 diff-suites | ✅ Done | `--strict` is the default. It exits 0 on b93 (2177 cases), in three runs each on b94, b95, b96, b98, b99, b102, b104, b111, b113, b120, b122, b123, b125, b128 and b129, in one on b112, and in two of three on b101 and b118 (2176 cases each; 2177–2178 on b102 and b104): 0 stock-pass/Levia-fail, 0 panics, no documented XFAILs. b101's third run failed 4 `pidfd_test` cases on a timing check (`b101.md`, `b102.md`). b118's third run failed `posix_timers`' signal distribution case, fixed in batch 64. It compares cases, not exit codes: Levia's `pidfd_test` was killed by the timeout (rc=124) in all 14 runs from b95 to b101 that reached its eighth test, and no run counted it; the cause, a lost SIGCONT, is fixed in batch 45, and on b102 `pidfd_test` finishes and exits 0 in all three runs. Seven binaries still end with a different exit code on the two kernels, the same seven on b99, b101 and b102, five or six on b104, and seven on b112 and in each of b113's runs; in none does stock exit 0 while Levia exits non-zero (`b102.md`, `b104.md`). Failing a run when a binary's exit code is worse on Levia would change the gate, so it is the owner's call. No Levia-side result changed between the ten runs on b93–b96, nor across b96's and b98's six (`b93.md`–`b98.md`). Under CPU load, `seccomp_bpf` failed a case in 1 of 8 runs on b98, 2 of 8 on b96, 1 of 8 on b95 and all 8 on b94: see the scheduling items in the open items. Earlier counts: 540 at the audit, 416 at batch 1, 333 on b81 (old parser), 121 on b84, 29 on b85 (re-parsed), 13 on b86, 11 on b87, 8 on b88, 6 on b89, 5 on b90, 4 on b91 and 0 on b92. Stock's own results still change between runs where a test depends on timing or on state an earlier test left (`nanosleep` after `leapcrash`'s leap seconds; `b89.md`–`b95.md`). `gvisor:alarm` gets 60 s instead of 20 (owner decision, 2026-12-12) |
| A7.2 verify-phase rc | ✅ Done | Every n1 check needs rc 0 and the expected output; NixOS n1 14/14 in 10/10 boots on b80 and 10/10 on b81; 14/14 on b88–b96 and b98 |
| A7.3 console scanner | ✅ Done | `tools/console_health.py` is called by every QEMU harness: the M1–M4/remediation verifiers, Track B/C, verify-phase, debug-smoke, m12a/b, m5, diff-suites, LTP, the Android VM runner and the bench scripts. No b86 run tripped it |
| A7.4 lockdep, debug-smoke | ✅ Done | Lockdep is on in every boot: `sync::lockdep::ENABLED` starts true and turns off only after a class overflow, which it reports. The selftest `lockdep_inverted_pair` checks that it reports. On b85 it reported a real `proc.cred`/`thread.own_cred` inversion (batches 16 and 18), fixed in batch 20. No lockdep/WARN/BUG lines in the b86 Track B/C, n1, debug-smoke or diff-suites logs, nor in b93's–b96's or b98's Track B/C, nor b98's n1 and debug-smoke |
| A7.5 suites | ✅ Done | On b129 (`docs/results/2026-12-22/b114-b129.md`): debug-smoke, m12a, m12b, m5, the remediation suite, M1–M4, Track C and NixOS n1 pass. m12b gates KUnit 24/24 and a live kexec reboot with 4 CPUs in both kernels; b116, b117, b119 and b120 failed it, fixed in batch 66. Track B passes 8 of 8 with a NixOS image that has the current `avos-memd` (the stock test image predates its peer-credential check). Android 17: `android17` passes 6 of 6 runs (4 of 5 on b128: the test's own switch to SELinux enforcing can make `servicemanager` abort). LTP: in the syscalls list the one test that passes on stock and not on Levia is `delete_module02` (TCONF: no loadable modules); the socket list has no regression |
| A7.6 CI | ✅ Passes on GitHub: all three jobs at `be8bd94`, b96's code (run 49161516388, 2026-12-13), and at `30e7711` (run 48922986833). Batches 40–73 have not run there yet. `check-crate-graph.py` failed locally from batch 59 until its missing policy line was added on 2026-12-24 | `.github/workflows/ci.yml` runs the static gates, three harness unit tests, bhost, the daemons' `cargo test`, Verus `--no-cache`, the image build, and a TCG boot with KUnit and M1 smoke. Each step passed locally (`tools/ci-local.sh --skip-build --fast-verus`: `CI_LOCAL_ALL_PASS` on b81). The first GitHub run (PR #1, run 48887136036) failed in setup in all three jobs, before any repository code ran: Bazelisk could not be written to `/usr/local/bin`, and the Rust toolchain Verus requires was not installed. `cd72ec9` fixes those and three failures that were waiting behind them (`check-verus.py --static-only` needed a Verus binary, the no-C gate's SKIP exit, and missing `llvm-ar`/`llvm-readelf`). The second run (48888980102) passed setup and the static gates, then failed in three steps that had never run: bhost, because the host tests assume an AArch64 host (`image_arch`'s host build compiles its AArch64 asm unguarded), so the job now runs on `ubuntu-24.04-arm` and runs the 19-test `host_tests` suite; the image build, because `ubuntu-latest` moved to a release without `libxml2.so.2`, which LLVM 20's `ld.lld` needs, so the Bazel jobs pin Ubuntu 24.04; and Verus, because `lemma_abs_cycle_iff_reaches` (`crates/sync/lockdep.rs`) exceeded rlimit 10 on Linux x86_64 after the module's other queries, though alone it needs 2–3 there and on macOS. It now runs in its own Z3 instance (`spinoff_prover`): reproduced and fixed in an amd64 container with the same Verus and Z3 4.16.0, where it now passes at rlimit 5 in its module and fails at 4 (measurements in `e5baaad`; logs `.build/results/remediation/verus-ci2-*.log`). The full x86_64 run then failed on `image_arch`: Verus compiles each crate for the machine it runs on, and that crate's AArch64 asm compiles only for AArch64. So the Verus job also runs on `ubuntu-24.04-arm`, with Verus's arm64-linux build, and first builds the vDSO that the `image` crate embeds. In an ARM64 Ubuntu 24.04 container, `check-verus.py --no-cache --threads 2` is CLEAN for all 18 crates. In the third run (48897958460) the Verus job passed on GitHub: all 18 crates, `--no-cache`, after building the vDSO with Bazel on ARM64. bhost failed there to link `image_arch_test`: its test stubs define the kernel linker symbol `__data_start`, which glibc's `Scrt1.o` also defines on Linux. The stub is now skipped on Linux; with that, `image_arch_test` and the 11 host tests Bazel had not reached build and pass in an ARM64 Ubuntu 24.04 container (built by hand with rustc 1.90.0 and gcc's linker, not Bazel). In the fourth run (48899704859) the host-test job passed on GitHub (static gates, `host_tests` 19/19, daemon tests) and Verus passed again. The image build did not complete in the third or fourth run: the runner died while compiling `image_lib`, the whole kernel in one crate at `-Copt-level=3` (48897958460: runner lost after about 45 minutes, no log uploaded; 48899704859: shutdown signal about 3 minutes in). The fifth run (48905632751, `9229083`) passed all three jobs. Its kernel job adds a 32 GB swap file and samples memory every 15 s. `image_lib` took 75 minutes (the build 79). About 6 minutes in, RAM plus swap in use peaked at about 22.5 GiB (one `rustc` at 14.5 GiB resident), against the runner's 15.6 GiB of RAM and 3 GiB of swap. Swap use passed 3 GiB 138 s into `image_lib`, consistent with the fourth run dying after its 161 s progress line; the third run's timing is not explained. No process was killed for memory in the fifth run. The strict no-C gate passed, and the TCG boot met its gates (KUnit 24/24 and at least 15 M1 cases); the counts were not printed, so the step now prints them (log `.build/results/remediation/ci-run-48905632751-kernel.log`, samples `ci-run-48905632751-mem.txt`). Host tests and Verus do not run on x86_64. `ci-local.sh --full` would fail on Track B, which exits 1 (2 of 8 checks, open items); strict diff-suites exits 0 on b93 |
| A8.1 reporting, MMIO | ✅ Done | Verus `--no-cache` CLEAN on the b129 tree: 18 crates, 0 errors, no `assume` or `admit`, 92 named contracts. Ratchets: `cfg(not(verus_keep_ghost))` 588/588, no `ensures` 7146/7146, no `decreases` 217/217, `external_body` 14/14, uncalled 254/254. Unsafe: 1,972 lines in 43 blocks (2,738 on b113, 2,871 on b81); 2,419 asm lines. Virtio/MSI-X offsets bounded by the BAR (`bar_range_ok`, `notify_in_bounds`) |
| A8.1 `arch_sched_op` split | ⚠️ Partial | The block is 486 lines, at `image/src/sched.rs:786` (1,384 on b81). The lock tracking, the reads of the current thread and process and their wrappers are now safe code with contracts. What stays in it needs raw pointers, `asm!` or `static mut`: context switch, stacks, the per-CPU current-thread pointer. Still one block, not one per primitive |
| A8.2 proofs | ⚠️ Partly done: the full eBPF soundness proof is not complete | The vacuous theorems are gone. eBPF: the checker's scalar bounds and its ALU step are proved sound for the interpreter's arithmetic, a checked access stays inside its object, and every raw access of the interpreter needs a proof that the program owns the bytes. The live GEM handle and flink tables (`gem.rs`) carry their invariants through their locks. Every boundary A8.2 lists has a named contract. Not proved: the items under "Proofs and unsafe" below |
| A8.3 image host tests | ✅ Done | `image_host_test` compiles `devmodel`, `gem`, `xfrm` and `xtables` from `image/` unchanged and runs 13 tests on the host. Other logic moved into 9 `image_*` crates with host tests, plus `host_sim`: 20 of 20 targets pass on b129's tree. Most of `image/` still has none |
| A9.1 benchmarks | ✅ Done | `benchmarks/2026-12-24-b129/`: 283 WIN, 22 TIE, 14 LOSS over 319 like-for-like comparisons; every comparison is listed, and the Android fallback-root comparisons are reported separately. Protocol: interleaved, 5 runs per tier, 2% margin + Mann-Whitney, ties never count as wins. Futex and binder return codes are checked. Fast paths removed: ext4 trunc+rewrite and io_uring NOP/READ. The seven syscall-entry shortcuts stay, by the owner's decision; since batch 67 they skip no bookkeeping (open items) |
| A9.2 docs, provenance | ✅ Done | README tree numbers generated and checked by `tools/check-doc-claims.py`. `docs/PROVENANCE.md` records the owner's two decisions (2026-12-12): the avos import is theirs and Apache-2.0; `NOTICE` keeps "The Levia Authors", named in `AUTHORS` |

### Milestone exit gates

| Checkpoint | Met? | Why |
| :--- | :--- | :--- |
| M1 | ✅ Yes | M1 20/20 and the remediation probes on b98 |
| M2 | ✅ Yes | M2 9/9 on b98; W^X/PXN audit in the remediation suite; no panics or power-offs in any b98 run |
| M3 | ✅ Yes | M3 7/7 |
| M4 | ✅ Yes, locally on b129; CI last passed at b96's code | Strict `diff-suites.py` exits 0 in three runs on b129 (2,177–2,178 cases, 0 regressions); debug-smoke clean; 0 lockdep lines in Track B/C; binary policydb denials, iptables filtering and cgroup device BPF as before. CI passed on GitHub at `be8bd94` (run 49161516388) and has not run on batches 40–73. Under CPU load, `seccomp_bpf`'s `tsync_vs_dead_thread_leader` still fails in some runs (open items) |
| M5 | ✅ Yes, as the exit gate is worded; A8.2 is not complete | Verus `--no-cache` CLEAN with contracts on the eBPF checker, the interpreter and the syscall boundaries that constrain running code, and the unverified-code report. 5-run interleaved benchmarks committed, README and PLAN reconciled, the provenance checklist complete. **Work item A8.2 asks for more than the gate:** a full proof that no accepted eBPF program can go out of bounds. That proof does not exist; "Proofs and unsafe" lists what is missing |

### Open items

ABI and suites:
- **diff-suites:** b88's 8 regressions are fixed:
  - TSYNC ×3: batch 23.
  - The interrupted ADDFD: batch 24.
  - The fd cap ×2: batches 25 and 30.
  - `pidfd_bind_mount` ×2: batch 26.

  Each later image found more:
  - **b89:** gVisor `AmbientCapabilitiesTest.PreservedAcrossExecve`. comm was wrong after `execve` (batch 28). The test also races on comm, so it fails on stock in some runs.
  - **b90:** five `setrlimit(RLIMIT_NOFILE)` EPERMs from batch 25's starting hard limit (batch 30).
  - **b91:** nanosleep `CLOCK_TAI` (batch 31) and three `seccomp_bpf` cases lost to time. A tracer never saw its tracee exit (batch 32), and a pending notification was never answered when the listener closed (batch 33).
  - **b92 and b93:** none in the diff. Following up b93 found two more bugs, each probed against stock 7.3:
    - `exit_thread()` woke a `pthread_join`er before walking the robust list and before its `PTRACE_EVENT_EXIT` stop, and TSYNC did not skip exiting threads (batch 36).
    - `NOTIF_RECV` reported the process, not the thread that made the call (batch 37).
  - **b94:** none, in three runs. Following up b94 under load found a scheduler bug: a fair task moved to another CPU kept its absolute vruntime, and each CPU's vruntime clock runs at its own rate, so the task could wait minutes for a CPU (batch 38).
  - **b95:** none, in three runs. Following up b95's slow `seccomp_bpf` test found a lost wakeup: the fast path for 1-byte pipe writes did not notify a `poll()` that subscribed while it ran, so the poll slept to its timeout (batch 39).
  - **b96:** none, in three runs.
  - **b98:** none, in three runs. Probes on b98 found three differences no suite covers, each fixed in batch 42 (the next items).
  - **b99:** none, in three runs.
  - **b111–b113:** none, in three runs each on b111 and b113 and one on b112. In b111's third run Levia's `inconsistency-check` exited 1: `CLOCK_PROCESS_CPUTIME_ID` went back 4 ms (batch 55). A probe then found it going back by a whole exiting thread's runtime (batch 56). In b111's other two runs and on b112 and b113 it timed out on both kernels, as in the diffs of b81 to b104.

  Batch 32 differs from Linux in two ways:
  - The real parent can reap a traced process before its tracer has seen the exit.
  - A traced leader that exits before its other threads is off the tracer's list until the process is a zombie.
- **Paths to removed directories and files** (`b88.md`, `b98.md`, `b99.md`): on b98 `readlink` of `/proc/self/cwd` in a removed directory is ENOENT, where Linux returns the path at removal with ` (deleted)`, and `/proc/self/fd/N` for a removed directory or unlinked file lacked the suffix. Batch 42 records the path at removal. Its probe case `removed_paths_deleted` passes on b99 and stock and fails on b98, and a file replaced by `rename()` now reads ` (deleted)` (`p68.c`). Differences left on b99:
  - An fd kept the name it was opened by after a rename. Batch 43 follows a rename for files opened by the moved name before it (`fd_link_follows_rename`, which fails on b99 and passes on stock). On b101, 0 of `p68.c`'s 300 renamed files differ from stock (b99: 300 of 300).
  - A file under a renamed directory keeps the old path. This needs `Vfs::path_of()` to name files, not only directories.
  - A file opened by a name that is removed while another link remains (Linux: that name with ` (deleted)`).
  - An `O_TMPFILE` file reads `/#<ino> (deleted)`, without its directory.
  - A memfd has link count 1 and no ` (deleted)`.
  - The rename records hold 256 entries, so a file's record is gone after 256 later renames of other files.
- **AF_UNIX datagram queueing** (`b98.md`, `b99.md`): on b98 a sender blocked for room for a whole datagram was not woken as the receiver drained the queue, every datagram queue stopped at 512 messages, and `net.unix.max_dgram_qlen` was absent. Batch 42 wakes senders on every dequeue and adds the sysctl, per network namespace. `unix_dgram_sender_wakes_on_drain` and `unix_dgram_qlen` pass on b99 and stock and fail on b98. POLLOUT still differed on b99 (`p69.c`):
  - An `epoll_wait()` for room at a full receiver that is not connected back was not woken (stock: woken when the receiver takes a message).
  - A full socketpair reported POLLOUT while `send()` returned EAGAIN.

  Batch 43 fixes both, and wakes such a sender when the receiver closes (`unix_dgram_pollout`, which fails on b99 and passes on stock). On b101 the `epoll_wait()` wakes 302 ms in (stock 308 ms) and a full socketpair keeps POLLOUT off, as on stock (`p69.c`, `b101.md`). A socketpair still queues 1,657 one-byte datagrams before EAGAIN, where stock queues 278: Levia bounds a datagram sender by the receiver's buffer, Linux by the sender's.
- **`AlarmTest.Interrupt`** can take longer than diff-suites' 20 s per-binary timeout on a correct kernel. It failed on b84 and b85 and passed on b86–b88. By the owner's decision (2026-12-12), `gvisor:alarm` gets 60 s (`BINARY_TIMEOUT_S` in `tools/diff-suites.py`); every other binary keeps 20 s.
- **M2 `a22_mremap_cross_vma` against Linux 7.3:** PLAN A2.2 requires EFAULT for an `mremap` range that spans several VMAs. Stock 7.3 (6.17+) moves such a range with `MREMAP_FIXED | MREMAP_MAYMOVE` and equal lengths. The owner chose to keep EFAULT (2026-12-12). It is listed in README's known gaps.
- **Android launches that stopped** (`docs/results/2026-12-22/b114-b129.md`): the causes found are fixed. `lmkd` never killed a cached app, for lack of counters in `/proc/vmstat`, `/proc/zoneinfo` and `/proc/<pid>/status` (batches 61, 62), and `mediaserver` deadlocked when two binder death notices came in one read (batch 67). Batch 71 fixed a futex in ashmem that never woke another process (`audioserver` hung on it), and batch 72 stopped reclaim from evicting code in use. **Still open:** with memory full, single launches take 3–11 s (on b129 in 7 of 12 loops of 354 launches), where Google's kernel had none over 2 s in 1,500. That run left out Cromite, which b129's loops include; without it b128 had 6 over 2 s in 1,500, the longest 5.9 s. On b128 one of two long loops ran out of memory and hung; b129's two did not. On b130, the same code laid out differently, 1 of 10 loops ended at a launch that hit the loop's 20 s limit, which counts as a hang. The app's process had started after about 15 s; the launch was not seen to finish. b129 did not do this in its 12 loops. Levia has no background reclaim (`kswapd`).
- **A new process could see a dead one's memory** (same file): fixed in batch 73. On CPUs with 256 address space numbers, a process that ran across a TLB flush kept its number, and after its exit the number was reused before the next flush. Every image back to at least b81 had it, so results on earlier images were measured with it present. `msgstress01` crashed 2 of 17 times on b128 and passes 40 of 40 on b129; the crash itself was not traced to it.
- **Smaller gaps found in batches 57–73, not fixed:**
  - Memory: `process_mrelease` returns `ENOSYS`; `madvise(MADV_REMOVE)` on Android shared memory fails with `EINVAL`; ashmem and codec buffers are not counted in `Shmem`. When the file read by a competing process is mapped, reclaim takes about 7,500 pages in use (stock about 2,200). A fault loop ends in SIGKILL after 512 rounds.
  - Android: binder freeze notifications and the memevents BPF ring buffer are missing, and netd logs `BpfNetworkStats failed to consume per uid Stats map: Invalid argument`. `android17` can fail when the test's switch to SELinux enforcing makes `servicemanager` abort (1 of 5 runs on b128).
  - Sockets and ttys: `SO_SNDBUF` is capped at 4,194,304 (stock 33,554,432). A bad pointer in a later buffer of a socket `readv()` loses that part. Writers to a full pty may interleave.
  - eBPF: signed division with `off=1` is refused, and an array value that crosses a page is copied.
  - A sleeping process with a CPU timer is checked up to 1,000 times a second. `msgstress01` takes about 4 times as long as on stock.
  - Batch 59's fix for a signal lost while another is taken has no test.
- **Track B `b0_memd_access`:** the shared NixOS test image predates the memd peer-credential check and fails this case. A rebuilt copy passes 8 of 8 on b118, b120, b122, b128 and b129 (`LEVIA_OUT_DIR=.build/vm/memd-image`).
- **Track B `b3_snapshot_resume`:** CRIU's kerndat stopped at `/proc/<pid>/map_files` on b99 and at `/proc/<pid>/clear_refs` on b100. Batch 43 added `map_files` (readlink needs ptrace access; following a link needs `CAP_SYS_ADMIN` or `CAP_CHECKPOINT_RESTORE`, as on Linux; `proc_map_files`), and batch 44 `clear_refs`, `auxv`, `personality`, `environ`, stat's address fields and `PR_SET_MM`. On b101 CRIU gets past both and stops at `getsockopt(SO_BUF_LOCK)`, which Levia did not implement; it accepts only success or ENOPROTOOPT there. Batch 45 adds `SO_BUF_LOCK` (`so_buf_lock`, which passes on stock and fails on b101). On b102 kerndat completes and the dump fails at `Can't open <pid>/task/<pid>/children`: Levia's task directories had no `children` file. Batch 46 adds it (`task_children`). On b104 the dump gets past it and stops at `Can't open <pid>/timers`; batch 48 adds `/proc/<pid>/timers` in stock's form (`proc_timers`, `p87.c`). CRIU also warned that `SIOCGSKNS` failed (Levia: EFAULT; stock returns the socket's network namespace) and that it could not create an nftables table, and went on. The `map_files` link text is the path at `mmap` time and does not follow renames. On b105–b110 the dump and then the restore stopped at one difference from stock after another, each fixed by a batch (49–53; `b105-b113.md`). On b111 and b113 `criu dump` and `criu restore` of a ticking test process exit 0 and the process goes on, and `b3_snapshot_resume` passes. CRIU still warns, and goes on, about `SIOCGSKNS`, a unix socket file it cannot open (`EFAULT`), `PTRACE_GET_RSEQ_CONFIGURATION`, binfmt_misc, `PAGEMAP_SCAN`'s `PAGE_IS_GUARD` and an inet socket's shutdown state.
- **LTP:** on b98, b99, b101, b102, b104, b111, b113, b118, b120, b122, b125 and b129 the one syscalls test that passes on stock and not on Levia is `delete_module02` (TCONF: Levia has no loadable modules). Batch 40 fixed the other 14 that b96 showed (`b98.md`; the list at b81 is in `docs/results/2026-12-10/ltp-b81.md`).
- **Benchmarks:**
  - 14 losses on b129 (15 on b113, 9 on b81), 283 wins, 22 ties (`benchmarks/2026-12-24-b129/README.md`):
    - `stat()` on tmpfs: 3.2× slower than stock (3.0× on b81 and b113).
    - `smp4_futex_uncontended`: 1.4× slower, as on b113 (2.2× on b81).
    - The ext4 sustained mix: 8–12% fewer operations a second than both Linux kernels, as on b113, with mean latency 9–14% and p95 19–24% higher.
    - Tier 3 app B: 2.5% slower than stock.
    - `MemAvailable`: 14% below stock, since batch 72 leaves out the reserve.
  - `/proc/self/stat` is a tie again (1,672 ns; 3,428 on b113).
  - Slower than on b113 by more than 10%, still wins: the working-set test's p99 +29%, `madvise_dontneed_64k` +19%, `mmap_munmap_4k` +11%, `iouring_read_4k_b8` +12%, `tcp6_loopback_rr` +12%. Which batch did it was not measured.
  - Sustained distro load runs in a fast mode (about 2,380 requests a second) or a slow one (1,350–1,590; stock 1,660) for a whole boot. Slow boots: 1 of 5 on b81, 2 on b113, 3 on b129. The cause is not known.
  - On an otherwise idle machine, cross-task wakeups are 10–20× faster on Levia than on both Linux kernels: Tier 1 binder (6 of the WINs) and `ctx_switch_pipe`. Both kernels block (Levia's binder waits through `schedule()`, and its idle loop executes WFI), but the cause of the gap is not established.
  - Android's distro tiers ran on a fallback root because the harness's Android initramfs has no `switch_root` (`/autorun.sh: exec: switch_root: not found`). That is a harness gap, and those 43 comparisons are not scored.
- **CI** passed on GitHub in the fifth run of PR #1 (48905632751), after four failed runs; the causes and fixes are under A7.6. Verus has passed there three times, the host tests and daemon tests twice, and the image build, strict no-C gate and TCG boot once. The image build needs the 32 GB swap file the kernel job adds (peak about 22.5 GiB in use on a 15.6 GiB runner) and takes about 80 minutes. Host tests and Verus run only on ARM64 runners. Its TCG boot passed 18 of the 20 M1 cases: CI's init did not mount tracefs or cgroup2, so `a1_tracefs_debugfs_devtmpfs_perms` and `a1_cgroup_migration_and_clone3` failed, as they do on b81 under TCG with that init (`.build/results/remediation/ci-boot-b81-tcg-oldinit.log`). The init now mounts what `tools/verify_m1_security.py` mounts, b81 passes 20 of 20 with it (`ci-boot-b81-tcg-newinit.log`), and the step requires all 20 instead of at least 15.
- **A9.1.4 review: seven syscall-entry shortcuts.** `syscall::dispatch` answers seven calls before the generic path. Until batch 67 they skipped the `/proc/<pid>/syscall` bookkeeping; that file now reads the thread's saved registers, so there is none to skip:
  - `getpid`
  - a 1-byte `read`/`write` on an uncontended pipe
  - `pread64`/`pwrite64`
  - `FUTEX_WAKE`/`FUTEX_WAKE_BITSET`
  - `epoll_pwait` with a zero timeout and no sigmask
  - Each one calls the same function as the normal path and is off under ptrace, seccomp and the syscall histogram.
  - Only the pipe shortcut is named after a benchmark (`pipe_pingpong`). I found no behaviour it changes.
  - Tier 1 measures several of these calls: `getpid` +45%, `futex_wake_empty` +48%, the pread rows. Their WINs partly measure skipping the generic dispatch.
  - The owner chose to keep them (2026-12-12). Benchmark reports mark the rows they affect.

Proofs and unsafe (A8):
- **The eBPF checker-to-interpreter proof is partial.** Proved: the bounds `scalar_alu_bounds` and `step_alu_insn` keep hold for the values the interpreter computes, an accepted access stays inside its object (`theorem_mem_access_concrete_in_bounds`), and pointer arithmetic keeps the abstract and concrete pointer matching. The interpreter's raw accesses each need a proof that the program owns the bytes. Not proved:
  - That the checker's walk over a whole program covers every run: branches, joins, helper calls and callbacks.
  - That the memory regions registered for a program are live memory.
  - Programs the JIT compiles. The JIT's contract covers the image it emits (size, alignment, mapping), not what the code does. JIT code has no bounds checks, so there the checker is the only guard. Batch 57 fixed holes in it found by reading and testing, not by proof.
- **GEM tables:** the separate `DrmGem` model is gone (batch 60). The live handle and flink tables carry their invariants through their locks. Reference counts of the objects themselves are `Arc`'s and are not modelled.
- Named contracts (batch 43, in `contracts.policy`):
  - `vma_mprotect_write_bytes_one`: `mprotect(PROT_WRITE)` of a mapping without `VM_MAYWRITE` is EACCES, every error is EACCES, and only a private anonymous mapping that was not writable newly commits memory.
  - `drm_mmap_owner_check`: `mmap` of a GEM object succeeds exactly when the caller's handle table holds it (`mmap_chr` calls it).
  - `ns_cap_step`: each step of the `ns_capable` walk, with its decision stated.
  - `check_rename_not_descendant`: only that starting at the ancestor is EINVAL and that every error is EINVAL. Each step up is a lookup through a filesystem trait object with no spec, so the loop check itself is not proved.

  - Batch 63: `xattr_update_rule` and `xattr_flags_rule` (who may set an attribute, and which error comes first) and `CredOverrideState::of_submitter` (an io_uring worker's override holds the submitter's credentials). Not proved: that the atomic copies `perm::has()` reads equal the override.
- `arch_sched_op` is still one unsafe block, of 486 lines, not one per primitive. The `cfg(not(verus_keep_ghost))` count is held at 588, not reduced.

Behaviour that differs from Linux:
- **SELinux** boots permissive: there is no `enforcing=` parser and no AVC cache.
- **Group stops of traced processes and orphaned process groups** (`p81.c`–`p83.c`, on b101 and b102; batch 46). On b101 a tracer's `waitpid()` saw nothing after `PTRACE_CONT` with SIGSTOP (4 of 4); stock reports a stop the tracer must resume (`do_jobctl_trap()`), in state `t`, with SIGCHLD `CLD_STOPPED`, no siginfo (`PTRACE_GETSIGINFO` EINVAL), and the resume signal dropped; an untraced sibling thread stays `T` (`p82.c`). Levia has no orphaned-process-group rule: stock ignores SIGTSTP, SIGTTIN and SIGTTOU in an orphaned group (the `p81.c`/`p82.c` SIGTSTP rows), and an exit that orphans a group with a stopped member sends it SIGHUP and SIGCONT. Batch 46 adds both, and batch 47 stops counting an exiting process as stopped, which made it continue itself (b103, `p83.c`). On b104 `p81.c`–`p83.c` match stock line for line (`b104.md`).
- **Process group and session of the first processes.** Under stock, a process whose ancestors never called `setsid()` has process group 0 and session 0, like init. On Levia both are 1 (`p83.c`). Nothing in the suites depends on it.
- **Terminal job control is missing.** Levia's tty never sends SIGTTIN to a background process group that reads, nor SIGTTOU to one that writes with `TOSTOP` or changes the termios (`job_control()`, `tty_check_change()` on Linux); `tty.rs` has no reference to either signal. Found by reading the code; not yet probed against stock.
- **Credentials** are per thread (batch 16), including securebits (batch 20), and so are seccomp filters (batch 23). Ambient capabilities, `no_new_privs` and the parent death signal are still per process.
- **Keyrings** are simplified:
  - Thread keyrings are per process.
  - Keyrings and keys are never freed.
- **Scoped `openat2`** has no final `path_is_under` check (`complete_walk`). A file found inside the scope can be returned after a rename has moved it out.
- **KILL_PRIV** has no `S_NOSEC` cache. Once any `security.capability` has been set since boot, every write and every `chown` of a non-directory removes it through the filesystem (one xattr call).
- **uname** reports `7.2.3-verus-rust`.
- **xtables** has gaps, listed in README Known gaps.
- **`/proc/<pid>` on b101** (`p73.c`–`p76.c`, `b101.md`):
  - Entries stock has and Levia lacks: `ksm_merging_pages`, `ksm_stat`, `loginuid`, `mountstats`, `net`, `oom_adj`, `projid_map`, `sessionid`, `smaps_rollup`, `stack`, `wchan`, and `children` in task directories (batch 46 adds `children`, batch 48 `timers`). Linux lists a child under the thread that forked it; batch 46 lists every child under the leader, so another thread's `children` is empty.
  - Modes that differ: `sched` 0444 (stock 0644), `timerslack_ns` 0644 (0666), `fd` and `map_files` 0555 (0500), `ns` 0555 (0511).
  - `auxv` holds 336 bytes, stock 384: it lacks `AT_RSEQ_FEATURE_SIZE`, `AT_RSEQ_ALIGN` (Levia has no `rseq`) and `AT_HWCAP3`, and `AT_MINSIGSTKSZ` is 5,120 (stock 4,720; `p79.c`).
  - `clear_refs` types 1–4 are accepted and change nothing: Levia keeps no soft-dirty or referenced bits.
  - `PR_SET_MM_EXE_FILE` returns 0 and changes nothing, and `PR_SET_MM_MAP` ignores its `exe_fd` after the capability check.
- **SOL_SOCKET options** (`p77.c`, every option 1–85 on AF_INET, AF_INET6, AF_UNIX and NETLINK_ROUTE sockets, `probes-b45/`). Batch 45 fixes `SO_BUF_LOCK` and the errno for options the kernel does not know. Left:
  - `SO_DEBUG` and `SO_DONTROUTE` are accepted, but read 0 afterwards.
  - The default `SO_SNDBUF`/`SO_RCVBUF` reads 425,984 on every kind; stock reads 212,992, and 16,384/131,072 for TCP.
  - Options stock implements and Levia does not: `SO_BSDCOMPAT`, `SO_GET_FILTER`, `SO_TIMESTAMPING` (old and new), `SO_RXQ_OVFL`, `SO_WIFI_STATUS`, `SO_NOFCS`, `SO_SELECT_ERR_QUEUE`, `SO_MAX_PACING_RATE`, `SO_BPF_EXTENSIONS`, `SO_INCOMING_CPU`, `SO_MEMINFO`, `SO_INCOMING_NAPI_ID`, `SO_TXTIME`, `SO_TIMESTAMP_NEW`, `SO_TIMESTAMPNS_NEW`, `SO_RCVTIMEO_NEW`, `SO_SNDTIMEO_NEW`, `SO_PREFER_BUSY_POLL`, `SO_BUSY_POLL_BUDGET`, `SO_RESERVE_MEM`, `SO_TXREHASH`, `SO_RCVMARK`, `SO_RCVPRIORITY`, `SO_NETNS_COOKIE`, `SO_CNX_ADVICE`, and options 84 and 85 on AF_UNIX.
  - Errors that differ: `SO_PEERNAME` (stock ENOTCONN when not connected), `SO_PEERGROUPS` with no peer (stock ENODATA; Levia returns 0 bytes), `SO_DETACH_FILTER` with no filter (stock ENOENT; Levia 0), `SO_ATTACH_REUSEPORT_CBPF`/`_EBPF`, `SO_DETACH_REUSEPORT_BPF` and `SO_DEVMEM_DONTNEED` with an int (stock EINVAL or EBADF).
  - Limits by family that stock enforces with EOPNOTSUPP and Levia does not: `SO_PASSCRED` and `SO_PASSSEC` on AF_INET/AF_INET6, `SO_PASSPIDFD` and `SO_PASSRIGHTS` on AF_INET/AF_INET6 and netlink, setting `SO_REUSEPORT` or `SO_ZEROCOPY` on AF_UNIX and netlink, `SO_PEEK_OFF` on netlink.
  - A netlink or raw socket accepts a set of any SOL_SOCKET option Levia does not know (stock ENOPROTOOPT), because their protocol `setopt` returns 0 for it. For netlink that happens to match stock for the options stock implements.
  - `SIOCGSKNS` is not implemented (EFAULT; stock returns an fd for the socket's network namespace).

Scheduling:
- **`tsync_vs_dead_thread_leader` under CPU load.** With 12 busy tasks on 2 CPUs, each boot settles into a fast or a slow mode for `seccomp_bpf`. On b98 and b99 the test failed only in slow boots: b98 in 1 of 8 slow runs and 0 of 24 fast ones, b99 in 9 of 32 slow runs (b96: 2 of 8, b95: 1 of 8; stock: 0 of 5). b98 was slow in 2 of 10 boots and b99 in 7 of 10 (`b99.md`). On b101 it failed in fast boots too: in 8 of 20 slow runs and 5 of 20 fast ones, 5 boots of 10 slow (`b101.md`). On b102: 4 of 16 slow runs and 8 of 24 fast ones, 4 boots of 10 slow (`b102.md`). On b104: 6 of 20 slow runs and 7 of 20 fast ones, 5 boots of 10 slow (`b104.md`). On b111 and b113: 12 of 40 runs each; b118 and b125: 15; b120 and b123: 13; b128: 10; b129: 7. The failure is `Expected 0 (0) == status (768)`: the test's child exits with status 3. The test passes only if the exiting leader's kernel exit comes before its joiner's `TSYNC`, and with the test image's glibc 2.44 the joiner returned first in 293 joins of 300 on b95 (1 on stock; `p47.c`). The cause is not established.
- **A woken thread preempts its waker when both are pinned to one CPU.** On b95 it ran before its waker had returned from `FUTEX_WAKE` in 300 of 300 wakeups, idle or with 6 busy tasks; stock 7.3 in 1 of 300 idle and 110 of 300 loaded (`p54.c`). Unpinned, the kernels behave the same, so this is not shown to cause the item above. When to preempt the waker is a scheduler policy decision for the owner.
- **What decides a boot's mode under load is not established** (`b99.md`). Alone, with 12 busy tasks, `user_notification_wait_killable_after_reply` takes 1.0–2.0 s in a fast boot and 6.1–6.5 s in a slow one, on b98 and b99 alike (stock: 2.1 s). In stall dumps, the busy tasks of a slow boot had switched about 50 times as often per CPU-second as those of a fast one. A hypothesis: the split of busy tasks across the CPUs, which nothing evens out, since a FAIR task moves only to an idle CPU. Linux's periodic `load_balance()` evens out busy CPUs. A balancing change is a scheduler policy decision for the owner.
- **`ptrace.skip_after` stalls** (`b99.md`, `b101.md`): once in 64 loaded runs on b98 and b99, and once in 12 on b101, until the kselftest harness's timeout. In the dump the tracee, the test's grandchild (it carries the test's seccomp filter), is in tracing stop with `TracerPid: 0`; its tracer, its own child, has exited; and the wrapper process waits for it. At teardown the tracee sends its tracer SIGUSR1 and waits for it; a tracer whose `wait()` that signal interrupts leaves its loop without resuming the tracee and exits (`setup_trace_fixture()`, `start_tracer()` and `teardown_trace_fixture()` in `seccomp_bpf.c`, and `__TEST_F_IMPL` in `kselftest_harness.h`, at v6.18). So the tracer can exit just as the tracee enters its syscall-exit stop. Every ptrace stop site read `ptracer_pid` before storing `ptrace_stopped` and never again, so a tracer's exit cleanup that ran in between left the tracee stopped with no one to resume it. Batch 46 rereads `ptracer_pid` after the store (`ptrace_tracer_exit`). On b104 `p84.c` left no tracee stopped in 300 tries (b102: 5), and none of 40 loaded runs stalled; one stall in 12 to 64 runs was the rate before, so 40 runs show no more than that it is rarer.
- **`pidfd_test`'s whole-second checks** (`b101.md`, `b102.md`). In b101's third strict diff the third test bailed out with `Time since child exit: 2` where it needs 3–5 s, failing 4 cases; on b102, 4 of 20 runs alone bailed out in that test or in `child thread exec`. On b102 `CLOCK_REALTIME_COARSE`, which glibc's `time()` reads, ran up to 126 ms behind `CLOCK_REALTIME` (stock: 7 ms): the vDSO page was rewritten every 32 ticks, by the timekeeper only. The test takes its second reading right after a 3 s idle wait, so a stale one can turn 3 s into 2. Batch 46 rewrites the page at every tick (`coarse_clock_fresh`, which passes on stock and fails on b102). `p86.c` measured it: on b102 `time()` counted 2 s for a 3 s wait in 12 of 66 trials started 10–110 ms after a second boundary, on stock and b103 in none. On b104, `pidfd_test` alone passed all eight tests in 20 of 20 runs, and the three strict diffs passed it (`b104.md`).
- **Under load, one `seccomp_bpf` test is slow after another.** With 12 busy tasks on 2 CPUs, `user_notification_wait_killable_after_reply` takes 6.3–6.5 s on b96 right after `user_notification_wait_killable_fatal`, against 8.6 s on b95 and 2.0–3.1 s on stock. Batch 39, the only change from b95, accounts for that drop. In the four b96 stall dumps that caught the test's processes, they were making progress, and one of the two had spent 4.55–4.69 s waiting on a runqueue (about 48 µs per wakeup), so the rest looks like scheduling, not a lost wakeup. Its cause is not established. Under that load `seccomp_bpf` takes 8.5–9.7 s on b98 and 8.5–9.6 s on b96 (b95 10.7–16.1 s), against 5.1 s on stock and the diff's 20 s limit (`b96.md`, `b98.md`).
- **The pipe read and write paths lack a fence.** `Pipe::read_to_user()` and `Pipe::write_from_user()` store the pipe's length and then check for waiters and pollers with no fence between; `has_waiters_seqcst()` is an acquire load (`LDAPR` under `+rcpc`), which Arm lets complete before the earlier store-release. `Pipe::read()` and `Pipe::write()` fence there. `p60.c` saw no lost wakeup in 24,000 waits on b96 (`poll()` and `epoll_wait()`, 1- and 2-byte writes; `b96.md`). With no failing test it is not fixed; adding the fence is a one-line change for each store, and whether to add it without one is the owner's call.
- What stalled `seccomp_bpf` for 33–190 s on b90 and b91, beyond the closed-listener hang batch 33 fixed, is not established. Under load b94 stalled for up to 123 s; b95, which differs from it only by batch 38, has not stalled like that in 8 runs, nor has b96 in 8. The b90/b91 stalls happened in diff runs without added load. The SIGKILL-pending tasks in the b91 stall dumps were not reproduced by probes of their shapes.

Environment:
- **Android on QEMU virt:** the Bluetooth HAL crash-loops because there is no controller. The pre-batch-1 Levia image does the same. The harness counts these crashes separately.
- **Cromite** `am start` timed out once in 5 runs on b79, and in none of 3 runs on b81.

---

## Audit Baseline & Scope Summary

- **Audited commit:** `ff535c5` (code at `980f951`).
- **Core verdict:** Levia boots real Linux and Android 17 systems, and several core primitives held up cleanly (futex no-waiter wakeup safety + PI CAS + robust-list exit walk, scheduler idle-loop wakeup safety, loopback socket filter preservation, `dm-verity` cache-miss hashing, MMIO user-input separation). However, **there is currently no working privilege boundary**, several advertised security features accept config and enforce nothing, allocation failures power off the machine, and several gates/theorems/benchmarks overstate their evidence.
- **Target end state:**
  1. **Real, tested privilege & memory isolation boundary** (unprivileged user/userns cannot escalate, read/write other users' memory/GPU buffers, corrupt filesystems, bypass LSMs, or power off the machine).
  2. **Zero silent no-op security features** (every accepted security config either enforces genuinely or fails closed with `-EOPNOTSUPP`/`-EINVAL`).
  3. **Hard-failing gates & honest Verus verification** (no `--strict`-optional regressions, zero console `lockdep`/`WARN`/`BUG` passes, explicit accounting of unverified `cfg(not(verus_keep_ghost))` code, non-vacuous proofs).
  4. **Reproducible, interleaved, statistically honest benchmarks & accurate docs.**

---

## Phase A0 — Emergency Privilege Boundary & Root-Cause Closures (Systemic Items 1–3)

*Closes ~40+ individual privilege-escalation findings by fixing the shared security plumbing first.*

### A0.1 Restore User-Namespace Gate in `perm::has()` & Audit `47c6142` Fast Paths
- **Root cause:** Commit `47c6142` replaced `Cred::has` (which required `userns == 0` in [`crates/image_sec/perm.rs:360`](levia_kernel/crates/image_sec/perm.rs)) with a lock-free fast path in [`image/src/perm.rs:51`](levia_kernel/image/src/perm.rs) reading only `cred_cap_eff`. Because `unshare(CLONE_NEWUSER)` grants full capabilities inside the child userns ([`image/src/nsproxy.rs:839`](levia_kernel/image/src/nsproxy.rs)), any unprivileged process can immediately pass ~185 privileged checks (`reboot`, `acct`, module load, `bpf`, `fanotify`, `loop`, `perf`, `trusted.*` xattrs, etc.).
- **Fixes:**
  1. Restore the `userns == 0` check inside `perm::has()` using the existing `cred_userns` mirror ([`image/src/process.rs:2764`](levia_kernel/image/src/process.rs)).
  2. Introduce explicit `perm::ns_capable(target_userns, cap)` and audit all ~185 `perm::has()` call sites to distinguish init-userns-only operations (`reboot`, `bpf`, `module`, `kexec`, `perf`, `acct`, `trusted.*`, `BLKROSET`, `PTRACE_O_SUSPEND_SECCOMP`, global sysctls) from namespace-scoped operations (target netns/mntns/pidns/ipcns owned by caller's userns).
  3. Diff every fast path introduced in commit `47c6142` against its original slow path and fix any other dropped invariant.
- **Verification:** Add a dedicated security boot/host test (`test_userns_isolation`) that creates a fresh unprivileged user namespace and asserts `-EPERM`/`-EACCES` across the full privileged-syscall matrix.

### A0.2 Propagate Submitter Credentials into Kernel Workers (`override_creds`)
- **Root cause:** Kernel threads spawned via `sched::spawn()` ([`image/src/sched.rs:3500`](levia_kernel/image/src/sched.rs)) have no attached process, so `perm::current()` returns `Cred::root()` ([`image/src/perm.rs:28`](levia_kernel/image/src/perm.rs)) and the fast cap reader returns all bits ([`image/src/sched.rs:1839`](levia_kernel/image/src/sched.rs)). AIO workers ([`image/src/aio.rs:781`](levia_kernel/image/src/aio.rs)) and async `io_uring` workers execute every user-submitted I/O operation as root.
- **Fixes:**
  1. Implement scoped `CredOverrideGuard` (`override_creds` / `revert_creds`) on `Task` so kernel worker threads run with the submitter's captured `Cred` + `userns` + Landlock/SELinux context (syncing fast cred mirrors on override/revert).
  2. Wire `CredOverrideGuard` into `aio_worker_loop` ([`aio.rs`](levia_kernel/image/src/aio.rs)) and `io_uring` async/SQPOLL workers ([`io_uring.rs`](levia_kernel/image/src/io_uring.rs)).
  3. Audit all other `sched::spawn()` / workqueue callbacks touching user resources to ensure none evaluate permissions as ambient root.
- **Verification:** Test unprivileged `io_submit` and `io_uring` workers attempting writes to root-owned/read-only files and privileged operations; assert `-EACCES`/`-EPERM`.

### A0.3 Eliminate Entry-Point Bypass Gaps (Single Shared Enforcement Path)
- **Root cause:** Security checks were placed in individual syscall wrappers instead of shared VFS/MM/socket operations:
  - `io_uring` opcodes ([`image/src/io_uring.rs:769-821`](levia_kernel/image/src/io_uring.rs)) skip Landlock, SELinux open hook, RO-mount check, `memfd` seals, and cgroup-BPF hooks.
  - TCP `read()`/`write()` > 256 bytes ([`image/src/syscall_fs.rs:2532`](levia_kernel/image/src/syscall_fs.rs)) skips cgroup-BPF hooks.
  - `fs-verity` is checked only on the `read()` path ([`image/src/syscall_fs.rs:7763`](levia_kernel/image/src/syscall_fs.rs)), bypassed by `mmap`, `execve`, `sendfile`, `copy_file_range`, and `io_uring`.
- **Fixes:**
  1. Route `io_uring` open/read/write/socket/stat/unlink/rename through the exact same shared VFS/socket security helpers used by regular syscalls (enforcing Landlock, SELinux, RO mounts, `memfd` seals, and cgroup-BPF).
  2. Move cgroup-BPF socket hooks into the shared TCP/UDP/Unix send/recv path so the `> 256` byte fast path cannot bypass them.
  3. Move `fs-verity` block verification into the shared page-cache / backing-read layer (`usermm.rs` / VFS read path) so `read`, `mmap`, `execve`, `sendfile`, and `io_uring` all enforce digest verification uniformly.
- **Verification:** Cross-path matrix test verifying identical denial behavior across `openat`/`read`/`write`/`mmap`/`execve` vs `io_uring` vs TCP `> 256B` vs `aio`.

---

## Phase A1 — Privilege Escalation, Access Control & Userland Daemon Fixes

*Closes every remaining privilege escalation and info-leak bug in kernel and `levia_os`.*

### A1.1 Filesystem, Xattr, Core Dump & Mount Access Control
1. **`setxattr` inode permissions ([`image/src/syscall_fs.rs:8139-8207`](levia_kernel/image/src/syscall_fs.rs)):**
   - Enforce owner or `CAP_FOWNER` on `system.posix_acl_access` / `system.posix_acl_default` (preventing arbitrary ACL self-grant!) and standard inode write/owner DAC checks across all xattr namespaces (`user.*`, `security.*`, `trusted.*`, `system.*`).
2. **Core dump symlink truncation ([`image/src/signal.rs:884`](levia_kernel/image/src/signal.rs)):**
   - Open core files with `O_NOFOLLOW` + regular-file verification + explicit write/owner permission check under the dumping process's `fsuid`/`fsgid` (and `O_EXCL` or strict inode owner check before `setattr(size: 0)`). Never truncate an existing file owned by another user or reached via symlink.
3. **Mount privilege & user-namespace hardening ([`image/src/syscall_fs.rs`](levia_kernel/image/src/syscall_fs.rs), [`crates/vfs/`](levia_kernel/crates/vfs/)):**
   - Require `ns_capable(mntns_userns, CAP_SYS_ADMIN)` on `open_tree_attr`.
   - Lock inherited mount flags (`MNT_LOCK_READONLY`, `MNT_LOCK_NOSUID`, `MNT_LOCK_NODEV`, `MNT_LOCK_NOEXEC`) when cloning mounts into a less-privileged user namespace so `remount` cannot strip them.
   - Unconditionally enforce `MS_NODEV` on all mounts created inside non-init user namespaces.
4. **`tracefs`, `debugfs`, and `devtmpfs` permissions:**
   - Restrict `tracefs` and `debugfs` roots/nodes to `0700`/`0600` (`uid=0`) and reject mounting from non-init user namespaces (`EPERM`).
   - Replace blanket `0666` on all 60 `devtmpfs` char nodes with least-privilege Linux permissions (`0666` only for `null`/`zero`/`full`/`random`/`urandom`/`tty`/`ptmx`; `0600` for `console`/`kmsg`/`loop-control`/`mem`/admin devs; `0660` with appropriate group for `dri`/`input`/`snd`).

### A1.2 Process, `execve`, `ptrace`, Signals, TTY, Binder, SELinux, Procfs & Cgroups
1. **Setuid/file-cap `execve` thread race ([`image/src/elf.rs:814`](levia_kernel/image/src/elf.rs)):**
   - Complete the `exec_tid` sibling-thread termination barrier **before** calling `apply_filecaps_on_exec` and installing elevated credentials; synchronize `PTRACE_ATTACH`/`SEIZE` against in-progress setuid `execve` and clear `dumpable` cleanly.
2. **`ptrace` hardening ([`crates/image_proc/ptrace.rs:348`](levia_kernel/crates/image_proc/ptrace.rs), [`image/src/ptrace.rs:518`](levia_kernel/image/src/ptrace.rs)):**
   - In `validate_user_pstate()` and register writeback, reject or mask out DAIF (`0x3c0`) and all privileged SPSR bits so EL0 can never execute with interrupts masked.
   - Require `perm::has(CAP_SYS_ADMIN)` (init userns) for `PTRACE_O_SUSPEND_SECCOMP` and unconditionally clear seccomp suspension on `PTRACE_DETACH`, tracer exit, or tracee re-parent.
3. **`/proc/<pid>/mem` & `PTRACE_POKE` isolation ([`image/src/usermm.rs:8433, 14658`](levia_kernel/image/src/usermm.rs)):**
   - Reject writes to global vDSO (`special` kernel-shared mappings) and read-only shared file mappings (`v.shared && !v.may_write`). For private mappings (`!v.shared`), always CoW-copy before writing; never mutate a shared page-cache or vDSO frame in place.
4. **TTY & async signal-delivery authorization ([`image/src/tty.rs:997`](levia_kernel/image/src/tty.rs), [`image/src/syscall_fs.rs`](levia_kernel/image/src/syscall_fs.rs), [`image/src/fanotify.rs`](levia_kernel/image/src/fanotify.rs)):**
   - Validate `TIOCSPGRP` (`0x5410`): caller must belong to the TTY's controlling session and the target `pgrp` must exist in the same session.
   - Store setter credentials on `F_SETOWN` / `F_SETSIG` and `dnotify` watches, and enforce standard `check_kill_permission(owner_cred, target)` before delivering any signal.
5. **Binder context manager & SELinux self-label ([`image/src/binder.rs:3218`](levia_kernel/image/src/binder.rs), [`image/src/selinux.rs`](levia_kernel/image/src/selinux.rs)):**
   - Gate `BINDER_SET_CONTEXT_MGR(_EXT)` with `CAP_SYS_ADMIN` / `uid == 0` (or SELinux `set_context_mgr` permission) and record/enforce context-manager UID pinning.
   - Gate `/proc/self/attr/{current,exec,fscreate,sockcreate,keycreate}` writes with SELinux `setcurrent`/`dyntransition` (or `CAP_MAC_ADMIN` in init ns) so unprivileged processes cannot spoof labels to Binder peers.
6. **`procfs` & `cgroup` access checks ([`image/src/procfs.rs`](levia_kernel/image/src/procfs.rs), [`image/src/cgroup.rs`](levia_kernel/image/src/cgroup.rs)):**
   - Enforce `ptrace_may_access(PTRACE_MODE_READ_FSCREDS)` on `/proc/<pid>/{maps,smaps,pagemap,fd,fdinfo,cwd,root,exe,environ,auxv,syscall}`.
   - Enforce Linux cgroup v2 delegation permission checks (write access on source, destination, and lowest common ancestor `cgroup.procs` + target process ownership/`CAP_SYS_ADMIN`) on both `cgroup.procs` writes and `clone3(CLONE_INTO_CGROUP)`.
7. **IPsec XFRM netlink capability gate ([`image/src/net/netlink.rs:4017`](levia_kernel/image/src/net/netlink.rs)):**
   - Require `ns_capable(netns_userns, CAP_NET_ADMIN)` (init ns when single-table) before dispatching `handle_netlink_xfrm_msg` (`proto == 6`), blocking unprivileged SA key dumps and policy injection.

### A1.3 Userland Daemon Hardening (`levia_os`)
- **Target files:** [`levia_os/daemons/src/bin/avos-memd.rs:870`](levia_os/daemons/src/bin/avos-memd.rs), [`avos-lifecycled.rs`](levia_os/daemons/src/bin/avos-lifecycled.rs), [`avos-dozed.rs`](levia_os/daemons/src/bin/avos-dozed.rs), [`levia_os/nixos/base.nix`](levia_os/nixos/base.nix).
- **Fixes:**
  1. Bind `avos-memd`, `avos-lifecycled`, and `avos-dozed` Unix sockets with mode `0o600` (inside `0o700` `/run/avos`) and verify `SO_PEERCRED` (`cred.uid == 0`) on every accepted connection before reading any request.
  2. In `avos-memd`: strictly validate snapshot IDs (`^[A-Za-z0-9_-]{1,64}$`, forbidding `/`, `..`, NUL), create snapshot directories `0o700` and files `0o600`, drop/restore target process UID/GID/capabilities on restore (never execute restored state as root), and add unit tests covering path traversal and non-root peer rejection.
  3. Split NixOS image profiles in `levia_os/nixos/base.nix` into `dev-vm` (test-only serial login) vs default `release` (no root autologin, no hardcoded password, `wheel` sudo requires password).

---

## Phase A2 — Memory Isolation, Kernel W^X, ASLR & Allocation Safety

*Closes kernel W^X, GPU/MM cross-process leaks, TLB walk-cache UAF, MM lifecycle corruption, and allocation-induced power-offs.*

### A2.1 Kernel W^X, PXN, BTI/PAC & Full-RAM Linear Map
- **Target files:** [`image/src/boot.rs:310`](levia_kernel/image/src/boot.rs), [`crates/image_arch/highmap.rs`](levia_kernel/crates/image_arch/highmap.rs), [`image/src/bpf.rs`](levia_kernel/image/src/bpf.rs), [`image/src/module.rs`](levia_kernel/image/src/module.rs), [`image/src/elf.rs:807, 1013`](levia_kernel/image/src/elf.rs).
- **Fixes:**
  1. **Post-boot kernel W^X + PXN:** Replace the 1 GiB RWX boot block mapping after MMU bring-up with fine-grained (2 MiB / 4 KiB) mappings: kernel `.text` = `RO + X`, `.rodata` = `RO + PXN`, `.data`/`.bss`/stacks/linear-RAM = `RW + PXN` (never simultaneously writable and executable).
  2. **BPF JIT W^X:** Allocate BPF JIT code buffers RW+PXN during emit, validate, then flip to `RO + X` + `IC IALLUIS` + `DSB ISH` before execution; zero and revert before freeing.
  3. **Hardware BTI / PAC (when supported by CPU feature regs):** Emit BTI landing pads / enable `SCTLR_EL1.BT0/BT1` on ARMv8.5+ hardware where available.
  4. **Stack & MM ASLR:** Randomize `stack_top` (page/16B aligned entropy via `crate::random::fill`), `mmap_base`, PIE load base, and `brk` offset on every `execve` (unless `ADDR_NO_RANDOMIZE` is set).
  5. **Fix `> 4 GiB` Device-Tree RAM mapping:** Map all DT physical memory ranges dynamically in `highmap.rs` rather than halting at the 5 GiB boot map (required for real 8–16+ GiB hardware).
  6. **MTE truthfulness:** Stop advertising `HWCAP2_MTE` to user space until full hardware MTE configuration and context-switch tag handling are implemented and tested.

### A2.2 Memory-Isolation & Page-Lifecycle Fixes
1. **Special / RO mapping protection ([`image/src/syscall_mm.rs:336, 664`](levia_kernel/image/src/syscall_mm.rs)):**
   - Unconditionally set `may_write = false` on the global SELinux status page, read-only `ashmem`/`memfd` (`F_SEAL_WRITE`), read-only `dma-buf`, and read-only Binder mappings; enforce `!vma.may_write => EACCES` in `sys_mprotect`.
2. **`mremap` single-VMA validation ([`image/src/syscall_mm.rs:1508`](levia_kernel/image/src/syscall_mm.rs)):**
   - Reject `mremap` whenever `[old, old + old_len)` spans multiple VMAs or unmapped holes (`EFAULT`), and preserve `may_write` / read-only file-cache semantics across moves.
3. **DRM GEM client scoping ([`image/src/drm.rs:4263`](levia_kernel/image/src/drm.rs)):**
   - Verify the calling `DrmFile` holds a valid handle to the `GemObj` (or authorized prime/flink import) inside `drm_mmap` before returning any buffer pages—preventing cross-client GPU memory theft.
4. **L3 page-table teardown TLB walk-cache flush ([`image/src/usermm.rs:9786`](levia_kernel/image/src/usermm.rs), [`crates/mm/pgtable.rs`](levia_kernel/crates/mm/pgtable.rs)):**
   - In `detach_empty_l3_at` / `free_empty_l3_at`, clear the L2 descriptor, execute a **non-leaf-inclusive** TLB invalidation (`TLBI ASIDE1IS` or non-leaf `TLBI VAE1IS` + `DSB ISH`) across all CPUs sharing the ASID **before** returning the freed L3 page to the buddy allocator.
5. **Four page-freeing / CoW corruption bugs ([`image/src/usermm.rs`](levia_kernel/image/src/usermm.rs)):**
   - **KSM:** Clear write permission on both merged PTEs + flush TLB before releasing the duplicate frame so subsequent writes trigger CoW.
   - **THP split failure:** On allocation failure during 2 MiB split, abort cleanly leaving the original 2 MiB block PTE intact—never free a still-mapped huge frame.
   - **`swapoff`:** Honor swap-slot refcounts and unswap every referencing `Mm`/PTE before freeing slots.
   - **Fault-around:** Skip any VA slot that already contains a valid PTE **or** non-zero swap/migration entry (never overwrite swapped-out private pages with file pages).
6. **Cross-CPU `membarrier` & syscall-aware `cgroup.freeze`:**
   - Implement real SMP IPI + `ISB`/`DSB` synchronization across all CPUs running threads of the caller's `Mm` for `MEMBARRIER_CMD_PRIVATE_EXPEDITED*`.
   - Check freezer state on interruptible sleep wakeup (`ERESTARTSYS` / freeze park) so `cgroup.freeze = 1` freezes tasks blocked in syscalls as well as user space.

### A2.3 Eliminate Allocation-Failure & Panic Power-Offs (Systemic Item 4)
- **Target files:** [`crates/image_arch/memory.rs`](levia_kernel/crates/image_arch/memory.rs), [`image/src/main.rs`](levia_kernel/image/src/main.rs), [`image/src/sched.rs:3508`](levia_kernel/image/src/sched.rs), [`image/src/syscall_mm.rs`](levia_kernel/image/src/syscall_mm.rs), [`image/src/io_uring.rs`](levia_kernel/image/src/io_uring.rs), [`image/src/tty.rs`](levia_kernel/image/src/tty.rs), [`image/src/futex.rs`](levia_kernel/image/src/futex.rs), [`image/src/net/`](levia_kernel/image/src/net/), [`crates/ext4/`](levia_kernel/crates/ext4/).
- **Fixes:**
  1. Change the kernel panic handler from PSCI `system_off` to: print full panic diagnostics + register/backtrace dump to serial/`pstore` and halt/park CPUs cleanly (configurable `panic=<secs>` reboot only when requested).
  2. Replace infallible user-sized `Vec`/`BTreeMap` allocations with fallible `try_reserve` / bounded chunking returning `ENOMEM` across all user-controlled paths:
     - `sys_mincore` (stream in fixed 4 KiB kernel stack/heap chunks instead of allocating a giant output `Vec`).
     - `io_uring` submit/SQ/CQ sizing (strict caps + `try_reserve`).
     - Crafted `ext4` superblock / group-descriptor / inode-table allocations (validate geometry against disk size + `try_reserve`).
     - `/dev/ptmx` pty leak (free PTY table slot on master/slave close; enforce `NR_PTY_MAX`).
     - PI-futex table, netlink & vsock queues, PMTU cache, and ARP neighbor table (strict per-table caps + LRU eviction / `ENOBUFS`/`ENOMEM`).
     - Kernel thread stack allocation (`sched::spawn`, [`sched.rs:3508`](levia_kernel/image/src/sched.rs)) — return `Result<Tid, i32>` (`Err(ENOMEM)`) instead of panicking.
- **Verification:** Add adversarial DoS stress test attempting giant `mincore`, `io_uring` huge rings, 10,000 `/dev/ptmx` open/close cycles, ARP/PMTU/netlink floods, and crafted ext4 headers; assert clean `ENOMEM`/`EINVAL` with zero kernel panic or power-off.

---

## Phase A3 — eBPF Checker Soundness & JIT Safety

*Closes all 5 critical eBPF verifier vulnerabilities (reachable by root/CAP_BPF and previously by any user via A0.1).*

- **Target files:** [`levia_kernel/image/src/bpf.rs`](levia_kernel/image/src/bpf.rs), [`levia_kernel/crates/image_bpf/bpf.rs`](levia_kernel/crates/image_bpf/bpf.rs).
- **Fixes:**
  1. **Context write hygiene:** Enforce strict per-program-type field write tables; forbid writing arbitrary scalars into context pointer fields or reading back mutated context fields as trusted pointers.
  2. **Exact ALU/endian/sign-extension range tracking:** Fix `smin`/`smax`/`umin`/`umax`/`tnum` transfer functions for `BPF_END` (`TO_LE`/`TO_BE`), sign-extending `MOVSX` / `LDX`, 32-bit subregister zero-extension, and signed division/mod so verifier bounds are sound abstractions of both the interpreter and AArch64 JIT.
  3. **Callee-isolated stack frames:** Track distinct per-frame stack slots across BPF-to-BPF subprogram calls (`BPF_PSEUDO_CALL`) so callees cannot overwrite or forge caller spilled pointer slots.
  4. **Reference & lifetime invalidation:** Invalidate `PTR_TO_MAP_VALUE` / `PTR_TO_MEM` registers and stack spills referencing released resources across `bpf_map_delete_elem`, `bpf_ringbuf_submit`, and `bpf_ringbuf_discard` (preventing use-after-free).
  5. **`BPF_PROG_TEST_RUN` context construction:** Validate program type and synthesize proper kernel context structs (never hand raw user bytes directly as a kernel pointer context for non-skb program types).
  6. **Audit `bpf.rs` lines `90–3900`:** Perform a full line-by-line review of the helper/map/context code in `image/src/bpf.rs:90-3900` (flagged as partially covered in `REPORT.md`) and remove dead duplicate code in `crates/image_sec/bpf.rs`.
- **Verification:** Dedicated hostile-eBPF rejection test suite (one exploit reproducer per defect class, all must return `-EACCES`/`-EINVAL` from `BPF_PROG_LOAD` / `BPF_PROG_TEST_RUN`).

---

## Phase A4 — Filesystem, Storage & Integrity Hardening

*Closes directory-cycle corruption, journal data loss, silent zero-page verity bypass, and mount/inode reuse hazards.*

1. **VFS & `ext4` rename ancestor check ([`crates/vfs/runtime.rs:4911`](levia_kernel/crates/vfs/runtime.rs), [`crates/ext4/rename.rs`](levia_kernel/crates/ext4/rename.rs)):**
   - When `src` is a directory, walk `nd` upward through `..` to the mount root under a per-filesystem rename lock; if `src.ino` is encountered, return `Err(EINVAL)` to prevent on-disk directory cycles.
2. **JBD2 journal replay integrity ([`crates/ext4/jbd2_replay.rs:377, 405`](levia_kernel/crates/ext4/jbd2_replay.rs)):**
   - On any journal data/descriptor checksum mismatch (`!j.data_ok(...)`), **abort replay and return `Err(Error::Corrupt)`** (never silently skip a corrupted block and clear the journal!).
   - Call `self.disk.flush()?` **before** writing the cleared journal superblock (`clear_journal_sb`), then flush again after writing the superblock.
3. **`data=ordered` durability vs `journal_async_commit` ([`image/src/storage.rs:912`](levia_kernel/image/src/storage.rs), [`crates/ext4/journal_ops.rs:406`](levia_kernel/crates/ext4/journal_ops.rs)):**
   - Default `journal_async_commit: false` unless explicitly mounted with `journal_async_commit`.
   - Honor `ordered_data_dirty` in all commit paths: flush dirty data blocks to disk **before** emitting the journal commit block so power loss can never expose stale uninitialized disk blocks in newly extended files.
4. **Dirty-data chunk deduplication ([`crates/ext4/jbd2_map.rs:3189`](levia_kernel/crates/ext4/jbd2_map.rs)):**
   - Ensure the dirty-data cache stores at most one entry per `(block/chunk)` (updating in place / invalidating superseded entries) so an older chunk can never hit disk after `fsync()` returned `Ok`.
5. **Never cache read / `dm-verity` errors as zero pages ([`image/src/usermm.rs:3744`](levia_kernel/image/src/usermm.rs)):**
   - Propagate `Err(e)` from `fs.read` directly out of page-cache population without inserting any frame into `PAGE_CACHE`; return `EIO` to `read()` and raise `SIGBUS` on fault/mmap/exec.
6. **`dm-verity`, `composefs`, `loopdev`, FUSE passthrough & `BLKROSET`:**
   - Tag `dm_data_cache` & `dm_hash_cache` entries with a monotonic `table_gen` (and purge minor entries on table swap / device removal).
   - Make `composefs` fail closed (`EIO`/`EACCES`) on missing/mismatched digests.
   - Check backing fd `writable()` in `loopdev` and FUSE passthrough; return `EROFS`/`EACCES` on writes through read-only backing fds.
   - Gate `BLKROSET` ioctl with `perm::has(CAP_SYS_ADMIN)`.
7. **Inode pinning, mountpoint protection, `openat2` & `EFBIG`:**
   - Keep `ext4` inodes pinned while referenced by any process `cwd`/`root` (not only open file descriptors).
   - Reject `unlink`/`rmdir` of active mountpoints with `EBUSY` and key mounts by `(fs_id, ino, inode_gen)` with a pinned ref.
   - Block `/proc` magic links (`fd/`, `cwd`, `root`, `exe`) from escaping `RESOLVE_BENEATH` / `RESOLVE_IN_ROOT` (`EXDEV`).
   - Validate `pwrite`/`truncate` offset + len against `ext4` `s_maxbytes` (`EFBIG`) before touching block allocation so unprivileged users cannot trigger filesystem error-state panics or `remount-ro`.

---

## Phase A5 — Network Security & Hang/Deadlock Elimination

### A5.1 Network Security Fixes
- **Target files:** [`image/src/net/ip.rs:2593`](levia_kernel/image/src/net/ip.rs), [`image/src/net/tcp.rs`](levia_kernel/image/src/net/tcp.rs), [`image/src/net/xfrm.rs`](levia_kernel/image/src/net/xfrm.rs), [`image/src/net/unix.rs`](levia_kernel/image/src/net/unix.rs), [`image/src/net/mod.rs`](levia_kernel/image/src/net/mod.rs).
- **Fixes:**
  1. **Martian / loopback filtering:** Drop IPv4 packets with `127.0.0.0/8` source or destination arriving on non-loopback interfaces unless `route_localnet != 0`.
  2. **TCP sequence/window validation (RFC 793 / RFC 5961):** Validate incoming segment `seq` against `[rcv_nxt, rcv_nxt + rcv_wnd)` (strict exact-match `RST` or challenge-ACK), eliminating blind data injection and blind connection resets.
  3. **`SO_REUSEPORT` ownership:** Require matching effective UID (or `CAP_NET_BIND_SERVICE` / same user) when multiple sockets bind the same `(addr, port)` with `SO_REUSEPORT`.
  4. **ICMP redirects & SYN queue:** Reject ICMP redirects by default (`accept_redirects = 0`); bound and garbage-collect stale half-open SYN-queue slots on timeout so listeners can never be permanently wedged.
  5. **IPsec GCM nonce safety & forwarding:** Generate a cryptographically random per-SA salt (and enforce strict monotonic 64-bit ESN / hard-expire before 32-bit sequence rollover) so AES-GCM nonces are never reused across SA replacements; enforce XFRM policy lookup on forwarded packets as well as local-in/out.
  6. **Stack-safe recursion fixes:** Replace recursive `AF_UNIX` `SCM_RIGHTS` deferred fd closure with an iterative worklist queue; reject self-enslavement and bridge-loop cycles when enslaving interfaces to a bridge.

### A5.2 Hang & Deadlock Fixes
1. **RCU IRQ-safe locking ([`image/src/rcu.rs`](levia_kernel/image/src/rcu.rs)):** Audit every RCU state lock acquisition to ensure IRQ-disabled locking (`lock_irqsave`) so timer-tick callbacks cannot self-deadlock.
2. **Killable `userfaultfd` wait loop ([`image/src/uffd.rs`](levia_kernel/image/src/uffd.rs)):** Check fatal pending signals (`SIGKILL`) inside the fault wait loop and wake/abort cleanly on process exit.
3. **DRM GEM `mmap_index` deadlock ([`image/src/drm.rs`](levia_kernel/image/src/drm.rs)):** Enforce strict lock ordering (`GEM_TABLE -> MMAP_INDEX`, never acquiring `mmap_index` recursively during `GemObj` drop while holding it).
4. **Fork PID exhaustion & `RLIMIT_NPROC` ([`image/src/process.rs`](levia_kernel/image/src/process.rs)):** Enforce `RLIMIT_NPROC` per UID (bypassed only for `CAP_SYS_ADMIN`/`CAP_SYS_RESOURCE`) and bound the PID allocation loop to one wraparound returning `Err(EAGAIN)` instead of spinning forever.

---

## Phase A6 — Honest Enforcement of Stubbed / Unenforced Features (Systemic Item 6)

*Zero silent no-ops: every security/resource feature either genuinely enforces or fails closed (`-EOPNOTSUPP`).*

| Feature | Current State (`REPORT.md`) | Action Plan |
| :--- | :--- | :--- |
| **SELinux binary `policydb`** ([`crates/image_sec/selinux.rs:945, 1084`](levia_kernel/crates/image_sec/selinux.rs)) | Stores `raw_blob` with `rules: Vec::new()` and allows everything when `rules.is_empty()` | **Implement real binary `policydb` parser** (read class/perm/type symtabs, AVTAB allow/auditallow/dontaudit/type_transition rules, attribute bitmaps) so Android's real `sepolicy` enforces genuine MAC denials! Default fail-closed (`deny_unknown` / empty policy denies unless `enforcing == 0`). Add binary-policy denial tests. |
| **`iptables` & `nftables` (`nfnetlink`)** ([`net/mod.rs:2481, 2801`](levia_kernel/image/src/net/mod.rs), [`net/netlink.rs:4049`](levia_kernel/image/src/net/netlink.rs)) | Rules stored/acked, never evaluated on packets | **Wire `iptables` filter/NAT hook evaluation** into `LOCAL_IN` / `LOCAL_OUT` / `FORWARD` packet paths (with unit & QEMU packet-drop tests). For unimplemented `nftables` (`nfnetlink` `proto == 12`) expressions, return `-EOPNOTSUPP` explicitly instead of fake `ACK`s until implemented. |
| **cgroup v2 device BPF** ([`image/src/cgroup.rs:565`](levia_kernel/image/src/cgroup.rs)) | Programs attach, never run | Invoke attached `BPF_CGROUP_DEVICE` programs on char/block device `open` and `mknod` with real `(access_type, major, minor)` context; fail closed on deny. |
| **cgroup v2 `cpu.max`, `cpu.weight`, `io.max`, `memory.high`** | Stored only | Enforce `cpu.weight` (already feeds EEVDF weight) + `cpu.max` period/quota bandwidth throttling in `sched.rs`, enforce `memory.high` synchronous reclaim/throttle in `usermm.rs`, and either wire `io.max` token-bucket throttling in `blk.rs` or reject `io.max` writes with `-EOPNOTSUPP` until wired. |
| **`kprobes`, `uprobes`, `.ko` loader** | Accept calls/config, patch/load nothing | Return `-ENOSYS`/`-EOPNOTSUPP` cleanly instead of pretending success, and update docs to state pure-Rust built-in kernel architecture honestly. |

---

## Phase A7 — Make All Gates Actually Gate & Fix Broken Suites

- **Target files:** [`tools/diff-suites.py`](tools/diff-suites.py), [`levia_os/verify-phase.py`](levia_os/verify-phase.py), [`tools/verify_track_b.py`](tools/verify_track_b.py), [`tools/verify_track_c_d6.py`](tools/verify_track_c_d6.py), [`tools/debug-smoke.sh`](tools/debug-smoke.sh), `.github/workflows/ci.yml`.
- **Work items:**
  1. **`tools/diff-suites.py`:** Flip `--strict` to **ON by default** (fail with exit code `1` on any stock-pass/Levia-not-pass regression). Triage and fix the 540 recorded stock-pass/Levia-not-pass cases in `.build/vm/diff-suites-report.json` (or document explicit expected skips with root causes).
  2. **`levia_os/verify-phase.py`:** Check every command's `rc` and fail with non-zero exit code on any failed check or unexpected error.
  3. **Universal Console Health Scanner:** Add a shared console scanner to **every** QEMU test harness (`verify_track_b.py`, `verify_track_c_d6.py`, `verify-phase.py`, `bench_full_matrix.py`, `debug-smoke.sh`, `m12a/b-smoke.sh`) that automatically fails the run on any `lockdep`, `BUG`, `WARN`, `Oops`, `panic`, or `soft lockup` line.
  4. **Eliminate the 39 Track B/C `lockdep` warnings** (fix actual lock-ordering violations, never suppress warnings) and fix the `debug-smoke.sh` panic.
  5. **Repair & run missing suites:** Fix the 4 harnesses that cannot currently run from this repo, run and record clean baselines for **LTP**, **KUnit**, **kexec**, and **quota**, and expand the Android test suite with real SELinux binary-policy enforcing denial tests and security regression checks.
  6. **Automated CI:** Add `.github/workflows/ci.yml` (plus local `tools/ci-local.sh`) running `bhost`, all `check-*` scripts, Verus `--no-cache`, `cargo test` in `levia_os/daemons`, and a QEMU boot + security regression smoke test on every push/PR.

---

## Phase A8 — Honest Verus Verification, Unsafe Accounting & Image Unit Tests

- **Target files:** [`tools/check-verus.py`](tools/check-verus.py), [`tools/check-unsafe-budget.py`](tools/check-unsafe-budget.py), [`crates/image_bpf/bpf.rs`](levia_kernel/crates/image_bpf/bpf.rs), [`crates/image_arch/`](levia_kernel/crates/image_arch/), [`levia_kernel/image/`](levia_kernel/image/).
- **Work items:**
  1. **Honest Verus & Unsafe Reporting (`check-verus.py`, `check-unsafe-budget.py`):**
     - Report exact counts of `cfg(not(verus_keep_ghost))` unverified exec bodies (currently 192 partial + 36 fully unverified), functions without `ensures`, `no_decreases` loops, and unproved truncating casts—and enforce a strict ratchet (never increase).
     - Report total **lines inside `unsafe` blocks** (currently 2,750 lines, including the 1,293-line `arch_sched_op` block) and **`global_asm!` lines** (currently 2,205 lines) alongside block counts; break down `arch_sched_op` into minimal, tightly-scoped `unsafe` primitives.
     - Add BAR-size bounds checks to VirtIO and MSI-X MMIO offset calculations so device-supplied offsets cannot cause out-of-bounds MMIO writes.
  2. **Replace Vacuous / Disconnected Theorems with Real Proofs:**
     - Replace `theorem_helper_call_typesafe` (removed in batch 60) and the other three vacuous eBPF theorems with a genuine checker-to-interpreter soundness proof (proving that accepted programs never perform out-of-bounds memory/stack/context accesses or invalid helper calls under the actual interpreter semantics).
     - Connect or remove disconnected model-only theorems (`Named Exit Theorem`, `DrmGem`, ignored `cow_*_step` results) so every named contract directly constrains the executing code.
     - Add non-trivial `ensures` contracts on all security-critical boundaries (`perm::has`, `ns_capable`, `validate_user_pstate`, `do_setxattr`, `rename` ancestor check, `mprotect` `may_write`, `io_uring` cred override, `drm_mmap` ownership).
  3. **Add Host Unit Tests for `//levia_kernel/image`:**
     - Extract pure logic or enable `bhost` unit-test coverage for critical `image` subsystems (currently 52% of the kernel has 0 host unit tests).

---

## Phase A9 — Reproducible Interleaved Benchmarking, Docs Sync & Provenance Review

### A9.1 Honest, Reproducible Benchmark Protocol
- **Target files:** [`tools/bench_full_matrix.py`](tools/bench_full_matrix.py), [`tools/check-bench-victory.py`](tools/check-bench-victory.py), [`tools/bench_deep.c`](tools/bench_deep.c), [`levia_android/bench-android17.py`](levia_android/bench-android17.py), `benchmarks/` (committed summary artifacts).
- **Fixes:**
  1. **Same-session interleaved runs:** Run `levia`, `stock73`, and `android17` interleaved in the same session (`A-B-C-A-B-C...`), with **`>= 5` runs per tier** (for Tiers 1–4, not single runs for Tiers 2–4).
  2. **Statistical scoring:** Require a real noise margin (e.g., `>= 2%` improvement or non-overlapping IQR / Mann-Whitney `p < 0.05`). Classify ties and within-noise deltas as **TIE**, never WIN.
  3. **Fix `futex_pingpong` & verify return codes:** Check return values on every futex syscall in `bench_deep.c` and log actual sleep/wake counters so both Levia and Linux are verified to operate in the same blocking regime (eliminating the fake "103x" busy-loop artifact).
  4. **Remove benchmark-shaped special cases:** Audit and remove any narrow fast paths tailored only to synthetic benchmark shapes (e.g., single-shape `ext4` App C checkpoint shortcut or 2-opcode-only `io_uring` inlining), keeping only genuinely general kernel improvements.
  5. **Report every comparison transparently:** Include all Android comparisons (do not silently drop the 43 comparisons / 13 losses); annotate where reference kernels run extra hardening/accounting or where a metric is self-reported.
  6. **Commit reproducible benchmark summaries** under `benchmarks/` (JSON + markdown + exact kernel commit/flags/date) so every published claim is verifiable from a clean checkout.

### A9.2 Documentation Reconciliation & Provenance Review
1. **Sync `README.md` and `PLAN.md` to ground truth:**
   - Update exact counts (source files, LOC, Verus items, verified vs `cfg(not(verus_keep_ghost))` breakdown, `unsafe` blocks + lines + `global_asm!` lines, exact `bhost` target count, and new interleaved benchmark numbers).
   - State exact feature reality honestly: LineageOS 24 boot configuration (permissive vs enforcing once A6 lands, vendor overlay), `uclamp`/EAS behavior on QEMU symmetric CPUs vs real hardware, `CRIU` status, `MTE` status.
2. **Licensing / Provenance Audit:**
   - Before publishing externally under Apache-2.0, perform a clean provenance audit of the initial import commit (`avos` Lane B lineage vs Linux headers/UAPI constants) and document licensing boundaries clearly in `LICENSE` / `NOTICE`.

---

## Execution Order & Milestone Checkpoints

| Checkpoint | Phases Included | Exit Gate (Must All Pass Before Moving On) |
| :--- | :--- | :--- |
| **M1 — Privilege Boundary Restored** | `A0` + `A1` | Unprivileged userns + AIO + `io_uring` + `setxattr` + core dump + `ptrace` + `/proc/mem` + `TIOCSPGRP` + Binder + SELinux + `devtmpfs` + `avos-memd` exploit suite: **100% blocked**. |
| **M2 — Memory & DoS Hardened** | `A2` + `A3` | Kernel W^X + PXN verified at runtime; stack ASLR active; DRM/mprotect/mremap/L3-TLBI/KSM/THP/swapoff/fault-around fixes + hostile eBPF + allocation-DoS suite: **0 panics, 0 power-offs, 0 leaks**. |
| **M3 — Data & Network Integrity** | `A4` + `A5` | Rename cycle, JBD2 bad-checksum/flush-order, `data=ordered`, `dm-verity` error-as-EIO, loopback martian drop, TCP window validation, GCM nonce, RCU/uffd/GEM/fork-limit tests: **100% pass**. |
| **M4 — Real Enforcement & Real Gates** | `A6` + `A7` | Binary SELinux `policydb` enforcing real denials, `iptables` packet filtering active, cgroup device BPF active, `--strict` `diff-suites.py`, `0` Track B/C `lockdep` warnings, `debug-smoke.sh` clean, CI passing. |
| **M5 — Honest Proofs, Benchmarks & Docs** | `A8` + `A9` | Verus `--no-cache` CLEAN with real non-vacuous eBPF/syscall contracts + honest unverified-code report; 5-run interleaved benchmarks committed; `README.md`/`PLAN.md` reconciled; provenance checklist complete. |
