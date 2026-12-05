"""Link the standalone Rust image and strip it to a raw arm64 Image.

The staticlib rules_rust produces is the whole kernel: the entry asm, the
vector table and every module are in it. ld.lld places it with image.ld,
llvm-objcopy drops the ELF wrapper, and what remains starts with the 64-byte
header QEMU's -kernel expects -- the same shape as arch/arm64/boot's Image,
without any of its contents."""

def _rust_image_impl(ctx):
    elf = ctx.actions.declare_file(ctx.attr.name + ".elf")
    img = ctx.actions.declare_file("Image")
    lmap = ctx.actions.declare_file(ctx.attr.name + ".map")
    syms = ctx.actions.declare_file(ctx.attr.name + ".syms")
    bindir = ctx.file._clang.dirname
    ctx.actions.run_shell(
        outputs = [elf, img, lmap, syms],
        inputs = [ctx.file.lib, ctx.file.lds],
        tools = [ctx.attr._llvm_files[DefaultInfo].files],
        command = """
        set -eu
        bin="$1"; lib="$2"; lds="$3"; elf="$4"; img="$5"; lmap="$6"; syms="$7"
        "$bin/ld.lld" -T "$lds" -nostdlib -static --gc-sections -Map "$lmap" \\
            -o "$elf" --whole-archive "$lib" --no-whole-archive
        "$bin/llvm-objcopy" -O binary "$elf" "$img"
        "$bin/llvm-nm" -n "$elf" > "$syms"
        """,
        arguments = [bindir, ctx.file.lib.path, ctx.file.lds.path,
                     elf.path, img.path, lmap.path, syms.path],
        mnemonic = "RustImage",
        progress_message = "Linking the Rust image",
    )
    return [DefaultInfo(files = depset([img, elf, lmap, syms]))]

rust_image = rule(
    implementation = _rust_image_impl,
    attrs = {
        "lib": attr.label(mandatory = True, allow_single_file = [".a"]),
        "lds": attr.label(mandatory = True, allow_single_file = [".ld"]),
        "_clang": attr.label(allow_single_file = True,
                             default = "@llvm_toolchain_llvm//:bin/clang"),
        "_llvm_files": attr.label(default = "//:llvm_all"),
    },
)

def _rust_uts_release_impl(ctx):
    out = ctx.actions.declare_file(ctx.attr.name + ".rs")
    ctx.actions.run_shell(
        outputs = [out],
        inputs = [ctx.info_file],
        command = """
        set -eu
        rel=
        while IFS=' ' read -r k v; do
            if [ "$k" = "STABLE_UTS_RELEASE" ]; then
                rel="$v"
                break
            fi
        done < "$1"
        rel=${rel:-7.2.3}
        base_rel=${rel%-rust}
        rust_rel="${base_rel}-rust"
        suffix=${base_rel#7.2.3}
        [ "$suffix" = "$base_rel" ] && suffix=""
        rel26="2.6.40${suffix}-rust"
        printf 'pub const BASE_UTS_RELEASE: &str = "%s";\\npub const UTS_RELEASE: &str = "%s";\\npub const UTS_RELEASE_26: &str = "%s";\\n' \\
            "$base_rel" "$rust_rel" "$rel26" > "$2"
        """,
        arguments = [ctx.info_file.path, out.path],
        mnemonic = "RustUtsRelease",
        progress_message = "Generating Rust UTS_RELEASE constants from workspace status",
    )
    return [DefaultInfo(files = depset([out]))]

rust_uts_release = rule(
    implementation = _rust_uts_release_impl,
    attrs = {},
)
