# Levia

**Levia** is a clean-room, Verus-verified pure-Rust AArch64 Linux-ABI kernel (`levia_kernel/`) paired with a NixOS + Wayland + lifecycle/power-management userland distribution (`levia_os/`), plus verification, policy, and benchmarking tools (`tools/`).

## Repository Layout

- `levia_kernel/` — Pure-Rust AArch64 kernel (`image/`, `vdso/`, `verus/`, and 16 verified subsystem crates under `crates/`) with zero C code in the kernel image.
- `levia_os/` — Declarative NixOS + Home Manager + Niri + DankMaterialShell distribution and Rust lifecycle/doze/memory daemons (`avos-lifecycled`, `avos-dozed`, `avos-memd`).
- `bazel/` — Hermetic LLVM 20.1.0 + freestanding Rust 1.90.0 Bazel toolchain configuration.
- `tools/` — Build wrappers (`bimg`, `bhost`), Verus/policy/ABI checkers (`check-*.py`), Track B/C validation suites (`verify_track_b.py`, `verify_track_c_d6.py`), LTP/smoke harnesses, and benchmark suites.

## Quickstart

```sh
# Build the standalone AArch64 Rust kernel image & pure-Rust vDSO
./tools/bimg

# Run all 18 host-side unit test suites
./tools/bhost

# Run Verus formal verification and contract coverage audit across all 18 crates
python3 tools/check-verus.py --contract-report

# Run structural & safety invariant checks
python3 tools/check-unsafe-budget.py
python3 tools/check-crate-graph.py
python3 tools/check-no-c-in-image.py --strict
python3 tools/check-abi.py

# Build the NixOS rootfs image and boot in QEMU
./levia_os/build-image.sh desktop
./levia_os/run.sh --rust

# Run Track B & Track C differential verification suites
python3 tools/verify_track_b.py --kernel rust
python3 tools/verify_track_c_d6.py --kernel rust
```

## License

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT License ([LICENSE-MIT](LICENSE-MIT))

at your option (`Apache-2.0 OR MIT`).
