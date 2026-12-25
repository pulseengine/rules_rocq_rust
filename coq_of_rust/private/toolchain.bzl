"""Toolchain rule for rocq-of-rust."""

load("//coq_of_rust/private:coq_of_rust.bzl", "RocqOfRustToolchainInfo")

# The hermetic nightly with rustc-dev, by its canonical name: a transition sets
# the flag as if typed on the command line of whichever module is the root.
_NIGHTLY_TOOLCHAIN = str(Label("@rocq_of_rust_rust_nightly//:rust_nightly"))

def _nightly_toolchain_transition_impl(settings, _attr):
    # Bazel gives the last --extra_toolchains entry the highest priority.
    others = [t for t in settings["//command_line_option:extra_toolchains"] if str(t) != _NIGHTLY_TOOLCHAIN]
    return {
        "//command_line_option:extra_toolchains": others + [_NIGHTLY_TOOLCHAIN],
        # rules_rust strips optimized proc-macro libraries, and macOS 27.3
        # refuses to load the result ("mis-aligned LINKEDIT string pool"), so
        # rustc reports "can't find crate for `thiserror_impl`" (#88).
        "//command_line_option:host_compilation_mode": "fastbuild",
    }

# rocq-of-rust is a rustc_private driver, so only the nightly toolchain with
# rustc-dev can build it. Toolchains that the root module registers come first
# in resolution; without this transition they win and the build fails with
# "can't find crate for `rustc_driver`" (#79). Everything else keeps the
# consumer's own Rust toolchain.
_nightly_toolchain_transition = transition(
    implementation = _nightly_toolchain_transition_impl,
    inputs = ["//command_line_option:extra_toolchains"],
    outputs = [
        "//command_line_option:extra_toolchains",
        "//command_line_option:host_compilation_mode",
    ],
)

def _rocq_of_rust_toolchain_impl(ctx):
    """Implementation of rocq_of_rust_toolchain rule."""
    toolchain_info = platform_common.ToolchainInfo(
        rocq_of_rust_info = RocqOfRustToolchainInfo(
            # A transition turns the attribute into a one-element list.
            rocq_of_rust_binary = ctx.attr.rocq_of_rust_binary[0],
            rocq_of_rust_lib = ctx.attr.rocq_of_rust_lib,
            lib_include_path = ctx.attr.lib_include_path,
            rust_sysroot = ctx.attr.rust_sysroot,
        ),
    )
    return [toolchain_info]

rocq_of_rust_toolchain = rule(
    implementation = _rocq_of_rust_toolchain_impl,
    attrs = {
        "rocq_of_rust_binary": attr.label(
            mandatory = True,
            cfg = _nightly_toolchain_transition,
            doc = "The rocq-of-rust executable (a rules_rust rust_binary).",
        ),
        "rocq_of_rust_lib": attr.label_list(
            doc = "RocqOfRust Rocq library sources",
        ),
        "lib_include_path": attr.string(
            default = "RocqOfRust",
            doc = "Include path for the RocqOfRust library",
        ),
        "rust_sysroot": attr.label(
            doc = "Hermetic Rust nightly sysroot filegroup. rocq-of-rust's " +
                  "`translate` shells out to `rustc --print=sysroot` " +
                  "in-process, so the nightly rustc + sysroot must be in the " +
                  "translation action sandbox and on PATH. See " +
                  "docs/rules_rust-migration.md (Stage 4).",
        ),
    },
    doc = "Defines a rocq-of-rust toolchain",
)
