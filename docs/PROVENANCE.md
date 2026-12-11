# Provenance and licensing audit (PLAN A9.2.2)

Audit date: 2026-12-10. Scope: every file tracked in git on branch
`remediation/complete-plan` (422 files at the time of the audit), plus the
initial import commit `e85514d` (2026-12-05, 360 files, 359,765 lines).

## Method

| Check | Command | Result |
| --- | --- | --- |
| Licence headers | `git grep -h -o 'SPDX-License-Identifier:.*' \| sort \| uniq -c` | 261 files, all `Apache-2.0`; no other identifier |
| GPL text or Linux authorship | `git grep -l -i -E 'GNU General Public\|GPL-2\.0\|GPLv2\|Linus Torvalds'` | none |
| Foreign copyright lines | `git grep -l -i -E 'copyright \(c\)\|copyright [0-9]{4}'` | only `LICENSE` (the Apache text) |
| "Derived/ported from" notes | `git grep -i -E 'derived from linux\|ported from\|adapted from\|translated from\|taken from linux'` | none |
| Vendored suites | `git ls-files \| grep -i -E 'ltp\|kselftest\|gvisor\|third_party\|vendor'` | only Levia's own runner scripts and test lists (`tools/build-ltp-disk.sh`, `tools/kselftests-list.txt`, `tools/ltp-*.sh`) |
| External crates | `MODULE.bazel`; `levia_os/daemons/Cargo.toml` / `Cargo.lock` | Bazel rules only (`platforms`, `rules_cc`, `toolchains_llvm`, `rules_rust`, `rules_shell`); the daemons crate has no dependencies (1 package in `Cargo.lock`) |

## Boundaries

1. **Linux ABI.** The kernel implements the Linux user-space interface:
   system call numbers, errno values, ioctl and socket-option numbers,
   `struct` layouts, on-disk formats (ext4, EROFS, SELinux `policydb`,
   xtables blobs) and wire formats. These are interface facts, written in
   Rust from the published ABI. The Linux UAPI headers (GPL-2.0 WITH
   Linux-syscall-note) are used only when compiling the C test programs in
   `tools/` and `levia_android/`; they are not copied into the tree and are
   not linked into the kernel image (`tools/check-no-c-in-image.py --strict`).
2. **Algorithms.** CRC32C (ext4), SHA-256, ChaCha20-Poly1305, AES-GCM for XFRM (`crates/image_net/xfrm.rs`), LZ4 block
   decompression and similar code are independent Rust implementations of
   public specifications. No upstream implementation is copied.
3. **External test suites and images.** gVisor syscall tests (Apache-2.0),
   Linux kselftests and LTP (GPL-2.0) are built from upstream checkouts
   outside the repository (`/var/tmp/levia-suites-build`) into a disk image
   used only for testing. Stock Linux kernels and Android/LineageOS images are
   downloaded or built locally for comparison and are not redistributed.
4. **Toolchain.** Bazel modules, LLVM 20.1.0, Rust 1.90.0 and Verus are
   fetched by the build or installed by the developer. Verus `vstd` is used
   for ghost code only; the `levia_kernel/verus/erase` macro removes it from
   the kernel build.

## Open items (need the owner, not code)

- **avos lineage.** The initial import (`e85514d`) came from the author's
  `avos` tree ("Lane B"). That tree has no `LICENSE` file. Before publishing
  under Apache-2.0, the owner should confirm that they hold the rights to
  everything in that import (no contributions from others under other terms).
- **Copyright holder.** `NOTICE` uses "The Levia Authors". Replace it with the
  legal copyright holder before an external release.
