"""Rust objects for Levia kernel crates."""

load("@rules_rust//rust:defs.bzl", "rust_library")

KERNEL_RUSTC_FLAGS = [
    "-Cpanic=abort",
    # ARMv8.4-A+ baseline (Apple M1+, Snapdragon 8 Elite / Qualcomm Oryon, QEMU -cpu max):
    # -neon keeps kernel general-regs-only (kernel NEON runs only inside explicit asm save/restore);
    # +lse enables single-instruction LDADDAL/CASAL/SWPAL atomics;
    # +rcpc,+rcpc2 enables weak-RCpc LDAPR/LDAPUR acquire loads;
    # +crc enables hardware CRC32/CRC32C; +dit/+flagm/+sb/+ssbs/+pan match ARMv8.4-A;
    # -strict-align leverages SCTLR_EL1.A=0 + FEAT_LSE2 so unaligned loads compile to single LDR/STR.
    "-Ctarget-feature=-neon,+lse,+rcpc,+rcpc2,+crc,+dit,+flagm,+sb,+ssbs,+pan,-strict-align",
    "-Copt-level=3",
    "-Cdebug-assertions=off",
    "-Cforce-unwind-tables=no",
    "-Zbranch-protection=bti,pac-ret",
    "-Zunstable-options",
    "-Cforce-frame-pointers=non-leaf",
]

KERNEL_RUSTC_ENV = {"RUSTC_BOOTSTRAP": "1"}

# Compatible with any host OS (macOS, Linux) while excluding bare-metal aarch64_freestanding (@platforms//os:none).
HOST_TARGET_COMPATIBLE_WITH = select({
    "@platforms//os:none": ["@platforms//:incompatible"],
    "//conditions:default": [],
})

def avos_rust_rlib(name, srcs, crate_root = None, deps = [], rustc_flags = [], **kwargs):
    """A kernel-target rlib built with the freestanding kernel flags."""
    rust_library(
        name = name,
        srcs = srcs,
        crate_root = crate_root,
        crate_name = name,
        edition = "2021",
        deps = deps,
        rustc_flags = KERNEL_RUSTC_FLAGS + rustc_flags + select({
            "//bazel:fast_build": ["-Copt-level=1", "-Ccodegen-units=4"],
            "//conditions:default": [],
        }),
        rustc_env = KERNEL_RUSTC_ENV,
        **kwargs
    )
