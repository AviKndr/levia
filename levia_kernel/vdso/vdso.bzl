"""Build the pure-Rust arm64 vDSO shared object cleanly via lld."""

def _rust_vdso_impl(ctx):
    dbg = ctx.actions.declare_file(ctx.attr.name + ".dbg")
    so = ctx.actions.declare_file("vdso.so")
    bindir = ctx.file._clang.dirname
    ctx.actions.run_shell(
        outputs = [dbg, so],
        inputs = [ctx.file.lib, ctx.file.lds],
        tools = [ctx.attr._llvm_files[DefaultInfo].files],
        command = """
        set -eu
        bin="$1"; lib="$2"; lds="$3"; dbg="$4"; so="$5"
        "$bin/ld.lld" -shared -Bsymbolic --hash-style=both --build-id=sha1 \\
            -soname=linux-vdso.so.1 --no-undefined --gc-sections \\
            -z max-page-size=4096 -z common-page-size=4096 \\
            -T "$lds" -o "$dbg" --whole-archive "$lib" --no-whole-archive
        relocs=$("$bin/llvm-readelf" -r "$dbg" 2>&1 || true)
        case "$relocs" in
          *"There are no relocations in this file."*) ;;
          "") ;;
          *) echo "rust_vdso: unexpected relocations in $dbg:" >&2; echo "$relocs" >&2; exit 1 ;;
        esac
        "$bin/llvm-objcopy" -S "$dbg" "$so"
        """,
        arguments = [bindir, ctx.file.lib.path, ctx.file.lds.path, dbg.path, so.path],
        mnemonic = "RustVdso",
        progress_message = "Linking the pure-Rust arm64 vDSO",
    )
    return [
        DefaultInfo(files = depset([so])),
        OutputGroupInfo(dbg = depset([dbg])),
    ]

rust_vdso = rule(
    implementation = _rust_vdso_impl,
    attrs = {
        "lib": attr.label(mandatory = True, allow_single_file = [".a"]),
        "lds": attr.label(mandatory = True, allow_single_file = [".ld"]),
        "_clang": attr.label(allow_single_file = True,
                             default = "@llvm_toolchain_llvm//:bin/clang"),
        "_llvm_files": attr.label(default = "//:llvm_all"),
    },
)
