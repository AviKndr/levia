# Regression probes: before and after (2026-12-10)

Each fix in batches 9–11 has a probe in `tools/test_remediation.c` (run by
`tools/verify_remediation.py`). Every probe fails on the image built before the
fix and passes after it. Stock Linux 7.3 (`.build/vm/stock-linux-7.3-arm64.Image`, run with `--oracle`) is
the reference. Raw logs are in the git-ignored `.build/results/remediation/`.

| Image | Contents | SHA-256 |
| --- | --- | --- |
| b78 | commit 1b51fde (batches 1–8) | `0b31fa2f3e4e4e47d9954f292f8d677c6e87b8347fefbcd7ff79b8cb236e81a1` |
| b79 | b78 + batch 9 (xt `policy` match) | `cd309037a06e51194c366fcef68179ac7f7ed0b42b959eec0a733ee33900c9ae` |
| b80 | b79 + batch 10 (per-process session keyrings) | `7a6b18a2c55951e734ec24d80c204e73e8703d2e8d0ad23b1773cfd871e00edc` |
| b81 | b80 + batch 11 (scoped `..` EAGAIN on rename): final image | `221db66c4df057bdcf17c09f554578b9611a3fc9035299c515df9a7b0348c049` |

## Batch 9: iptables `-m policy` (Android netd)

Batch 1 refused `-m policy` at table load. Android 17's netd loads such a
rule, exited with status 2 (BandwidthController), and Android never finished
booting. Batch 9 evaluates the match the way Linux `policy_mt` does: `--dir in`
looks at the sec path, `--dir out` at the xfrm bundle, and `--pol none`
inverts the result. Rules with per-state criteria or `--strict` are still
refused with EOPNOTSUPP.

| Probe | b78 | b79 | Stock 7.3 |
| --- | --- | --- | --- |
| `xt_policy_match` | FAIL: every policy rule EOPNOTSUPP (-95) | PASS: `--pol ipsec` passes plain UDP, `--pol none` drops it, no direction / 5 elements EINVAL | not run: the oracle config builds iptables and xt_policy as modules |
| `xt_policy_ipsec_loopback` (ESP transport SA on loopback) | FAIL: -95 for all four rules | PASS: in/out × ipsec/none deliver 0/1/0/1 as on Linux | not run (modules) |
| Android 17 boot (`test-android17-general.py`) | netd exits 2, boot never completes | 77/79 on both targets; the 2 failures are the Bluetooth crash count below | — |

## Batch 10: session keyrings belong to the process

systemd runs mount units with `same_pgrp`, so their executors never call
`setsid()` and all share pid 1's session. Levia kept the session keyring per
session id, so executors started in parallel replaced each other's keyring
between `add_key` and `KEYCTL_SETPERM`. NixOS boots then failed with
`dev-mqueue.mount: Failed to restrict invocation ID permission: Permission denied`
(status=237/KEYRING).

| Probe | Before | After (b80) | Stock 7.3 |
| --- | --- | --- | --- |
| `keyring_join_session_parallel`: 24 processes in one session JOIN, add_key, SETPERM | FAIL on b78 and b79: 142/144 failed (code 163 = SETPERM EACCES, the boot error) | PASS: 0/144 | PASS |
| `keyring_session_inherited_at_fork`: the child keeps the parent's session keyring across `setsid()` | FAIL on b79: child got a different keyring and could not find the key | PASS | PASS |
| `keyring_systemd_exec_flow`: exec'd executors that call `setsid()` (control) | PASS | PASS | PASS |
| NixOS n1 boots (`verify-phase.py --phase n1`) | 4 of 9 failed (b26: 2/5, b78: 2/4) | 10/10 passed on b80, 10/10 on b81 | — |

## Batch 11: openat2 RESOLVE_BENEATH / RESOLVE_IN_ROOT under rename

kselftest `openat2/rename_attack_test` escaped the scope on b79. Levia refused `..`
only when the walk was *at* the scope directory. A concurrent rename that
moves the directory being walked to a place outside the scope lets `..` climb
past it. The fix follows Linux `handle_dots()`: the lookup fails a `..` step
with EAGAIN if a rename ran or is running (`RENAME_GEN`, `RENAME_IN_FLIGHT`,
held until the dentry cache drops the old names) or if the mount tree changed
(`MNT_TOPO_GEN`, sampled under the mount-table lock).

| Probe | b79 | b81 | Stock 7.3 |
| --- | --- | --- | --- |
| `openat2_rename_attack`, BENEATH, 200,000 opens | FAIL: 17,254 escapes | PASS: 0 escapes (102,176 EAGAIN, 97,824 EXDEV) | PASS: 0 escapes (81,027 EAGAIN, 118,973 EXDEV) |
| same, IN_ROOT | FAIL: 164,138 escapes | PASS: 0 escapes (199,437 EAGAIN, 563 opened `a`) | PASS: 0 escapes (196,736 EAGAIN, 3,264 opened `a`) |
| `"c"` alone while the attacker exchanges it (is the exchange atomic?) | 0 ENOENT | 0 ENOENT | 0 ENOENT; 13,034 EXDEV/EAGAIN from Linux's final `path_is_under` check, which Levia does not have |
| host test `vfs::tests::a7_scoped_dotdot_eagain_while_rename_in_flight` | — | PASS | — |

## Android crash counter (harness)

`zero_non_bt_crashes_final` failed on every b79 run. Saving the raw crash
buffer (`LEVIA_A17_CRASH_DIR`) showed that every counted crash was
`/vendor/bin/hw/android.hardware.bluetooth-service.default`, aborting with
`FORTIFY: FD_SET: file descriptor -1 < 0` because QEMU virt has no Bluetooth
controller. The classifier only saw the truncated comm `android.hardwar` and
could not tell it from another HAL. It now attributes each `Fatal signal` line
through the tombstone header (`pid: N, ppid: M, tid: T, name: ... >>> exe <<<`)
and reports the excluded count. The pre-batch-1 image
(`.build/a7-inherited-snapshot/Image.baseline-0637`) produces the same crash
counts as b79, so this is not a regression of batches 1–11. The comparison is
against older Levia, not stock Linux. Android is not run against stock
Linux here.
