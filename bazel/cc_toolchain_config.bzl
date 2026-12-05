"""Freestanding aarch64 cc_toolchain for Levia."""

load("@rules_cc//cc/common:cc_common.bzl", "cc_common")
load("@rules_cc//cc:action_names.bzl", "ACTION_NAMES")
load(
    "@rules_cc//cc:cc_toolchain_config_lib.bzl",
    "feature",
    "flag_group",
    "flag_set",
    "tool_path",
)

_C_ACTIONS = [ACTION_NAMES.c_compile]

_ASM_ACTIONS = [
    ACTION_NAMES.assemble,
    ACTION_NAMES.preprocess_assemble,
]

_ASM_FLAGS = [
    "--target=aarch64-linux-gnu",
    "-nostdinc",
    "-mlittle-endian",
    "-D__ASSEMBLY__",
]

_LINK_ACTIONS = [
    ACTION_NAMES.cpp_link_executable,
    ACTION_NAMES.cpp_link_dynamic_library,
    ACTION_NAMES.cpp_link_nodeps_dynamic_library,
]

_KERNEL_REQUIRED = [
    "--target=aarch64-linux-gnu",
    "-nostdinc",
    "-std=gnu11",
    "-ffreestanding",
    "-O2",
    "-fno-PIE",
    "-fno-common",
    "-fno-strict-aliasing",
    "-fno-omit-frame-pointer",
    "-mgeneral-regs-only",
    "-mbranch-protection=pac-ret+bti",
    "-mlittle-endian",
]

def _impl(ctx):
    depth = len(ctx.label.package.split("/")) if ctx.label.package else 0
    up = "../" * depth

    clang_exec = ctx.file.clang.path
    bindir_exec = clang_exec[:clang_exec.rfind("/")]
    clang = up + clang_exec
    bindir = up + bindir_exec

    def _bin(name):
        return bindir + "/" + name

    tool_paths = [
        tool_path(name = "gcc", path = clang),
        tool_path(name = "ld", path = _bin("ld.lld")),
        tool_path(name = "ar", path = _bin("llvm-ar")),
        tool_path(name = "cpp", path = _bin("clang-cpp")),
        tool_path(name = "nm", path = _bin("llvm-nm")),
        tool_path(name = "objdump", path = _bin("llvm-objdump")),
        tool_path(name = "objcopy", path = _bin("llvm-objcopy")),
        tool_path(name = "strip", path = _bin("llvm-strip")),
    ]

    resource_include = bindir + "/../lib/clang/20/include"

    default_flags = feature(
        name = "avos_kernel_flags",
        enabled = True,
        flag_sets = [
            flag_set(
                actions = _C_ACTIONS,
                flag_groups = [flag_group(flags = _KERNEL_REQUIRED + [
                    "-isystem",
                    resource_include,
                ])],
            ),
            flag_set(
                actions = _ASM_ACTIONS,
                flag_groups = [flag_group(flags = _ASM_FLAGS)],
            ),
            flag_set(
                actions = _LINK_ACTIONS,
                flag_groups = [flag_group(flags = [
                    "--target=aarch64-linux-gnu",
                    "-nostdlib",
                    "-static",
                    "-B" + bindir,
                    "-fuse-ld=lld",
                ])],
            ),
        ],
    )

    return cc_common.create_cc_toolchain_config_info(
        ctx = ctx,
        toolchain_identifier = "avos-aarch64-freestanding",
        host_system_name = "local",
        target_system_name = "aarch64-unknown-none",
        target_cpu = "aarch64",
        target_libc = "none",
        compiler = "clang",
        abi_version = "unknown",
        abi_libc_version = "unknown",
        tool_paths = tool_paths,
        features = [default_flags],
        cxx_builtin_include_directories = [],
    )

avos_cc_toolchain_config = rule(
    implementation = _impl,
    attrs = {
        "clang": attr.label(
            allow_single_file = True,
            default = "@llvm_toolchain_llvm//:bin/clang",
        ),
    },
)
