# LTP on the final image b81 (run 2026-12-11)

Both runs boot b81 (SHA-256 `221db66c…`) and stock Linux 7.3 (`.build/vm/stock-linux-7.3-arm64.Image`). Each kernel gets the same runner, initramfs, LTP disk and per-test limit, so only the kernel differs. Raw logs are in the git-ignored `.build/results/remediation/b81-ltp-*`.

## Socket list (`tools/ltp-compare.sh tools/ltp-socket-tests.txt`, the CI `--full` step)

| Kernel | PASS | CONF | FAIL | No binary |
|---|---|---|---|---|
| Levia b81 | 53 | 16 | 0 | 2 |
| Stock 7.3 | 52 | 16 | 1 | 2 |

**0 stock-pass regressions.** The one difference is `connect02`: it passes on Levia and broke on stock (`listen(5, 5) failed: EINVAL`).

## Syscalls (`tools/ltp-parallel.sh --syscalls --shards 3 --jobs 2`)

| Kernel | Total | PASS | FAIL | CONF |
|---|---|---|---|---|
| Levia b81 | 1,448 | 1,052 | 178 | 218 |
| Stock 7.3 | 1,448 | 1,061 | 169 | 218 |

**15 tests pass on stock and not on Levia** (the runner's `D6_VERDICT: GAP`); all are open:

| Test | Stock | Levia | Levia output |
|---|---|---|---|
| `delete_module02` | pass | conf | syscall(106) __NR_delete_module not supported on your arch |
| `get_mempolicy01` | pass | fail | get_mempolicy01.c:196: TFAIL: masks are not equal get_mempolicy01.c:196: TFAIL: masks are not equal |
| `landlock07` | pass | fail | landlock07.c:40: TBROK: keyctl(18, 0, 0, 0, 0): EOPNOTSUPP (95) |
| `mbind01` | pass | fail | mbind01.c:232: TFAIL: masks are not equal mbind01.c:232: TFAIL: masks are not equal |
| `memfd_create01` | pass | fail | memfd_create01.c:68: TBROK: open(/proc/self/fd/3,578,0600) failed: EPERM (1) |
| `memfd_create04` | pass | fail | memfd_create04.c:75: TFAIL: memfd_create() failed unexpectedly: ENODEV (19) |
| `migrate_pages01` | pass | fail | migrate_pages01    3  TFAIL  :  migrate_pages_common.c:57: unexpected failure - expected = 3 : No such process, actual: TEST_ERRNO=EINVAL(22): Invalid argument |
| `msgstress01` | pass | fail | tst_pid.c:143: TBROK: Failed to open FILE '/proc/sys/kernel/threads-max' for reading: ENOENT (2) |
| `name_to_handle_at01` | pass | fail | name_to_handle_at01.c:94: TFAIL: open_by_handle_at() failed (13): ESTALE (116) |
| `readlink03` | pass | fail | readlink03.c:68: TFAIL: readlink() succeeded unexpectedly |
| `readlinkat02` | pass | fail | readlinkat02.c:56: TFAIL: readlinkat(3, symlink_file, NULL, 0) succeeded |
| `sendmsg02` | pass | fail |  |
| `setgroups03` | pass | fail | setgroups03.c:50: TFAIL: setgroups(65536, groups_list) expected EFAULT: EINVAL (22) |
| `setgroups04` | pass | fail | setgroups04    1  TFAIL  :  setgroups04.c:123: setgroups() fails, EFAULT, errno=22, expected errno=14 |
| `sigaltstack02` | pass | fail | sigaltstack02.c:44: TFAIL: Invalid Flag value succeeded |

In total, Levia passes 9 fewer tests than stock, so about 6 tests pass on Levia and not on stock. The runner does not list them by name.
