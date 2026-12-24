"""Module extensions for using rules_rocq with bzlmod.

Provides Rocq/Coq toolchain setup using nixpkgs for hermetic builds.
Supports Rocq 9.0.1+ and includes required external packages for rocq-of-rust.

This extension creates its own nixpkgs repository internally for bzlmod compatibility.
"""

load("@rules_nixpkgs_core//:nixpkgs.bzl", "nixpkgs_local_repository", "nixpkgs_package")
load("//rocq/private:gappalib_repository.bzl", "gappalib_source")
load("//rocq/private:smpl_repository.bzl", "smpl_source")

# Default nixpkgs commit (nixos-unstable with Rocq 9.0.1)
_DEFAULT_NIXPKGS_COMMIT = "6201e203d09599479a3b3450ed24fa81537ebc4e"

# Tag classes for Rocq toolchain configuration
_RocqToolchainTag = tag_class(
    doc = "Tags for defining Rocq toolchains",
    attrs = {
        "version": attr.string(
            doc = "Rocq/Coq version to use (e.g., '9.0', '8.20')",
            default = "9.0",
        ),
        "strategy": attr.string(
            doc = "Tool acquisition strategy: 'nix' for hermetic nixpkgs",
            default = "nix",
            values = ["nix"],
        ),
        "with_rocq_of_rust_deps": attr.bool(
            doc = "Include dependencies for rocq-of-rust (coqutil, hammer, smpl)",
            default = True,
        ),
        "with_fp_proof_deps": attr.bool(
            doc = "Include dependencies for machine-checked floating-point error-bound proofs (Flocq, Gappa, Coq-Interval, Coquelicot -- see #37/#41/#43). Independent of with_rocq_of_rust_deps: a consumer who needs neither skips both nixpkgs_package fetches and the gappalib-coq/rocq_interval_env from-source builds entirely.",
            default = True,
        ),
    },
)

def _get_rocq_attr(version):
    """Map Rocq/Coq version to nixpkgs attribute path."""
    version_map = {
        "9.0": "coq_9_0",
        "8.20": "coq_8_20",
        "8.19": "coq_8_19",
        "8.18": "coq_8_18",
        "8.17": "coq_8_17",
        "8.16": "coq_8_16",
        "latest": "coq",
    }
    if version not in version_map:
        fail("rocq.toolchain: unknown version \"{}\". Use one of: {}.".format(version, ", ".join(version_map.keys())))
    return version_map[version]

# BUILD file content for the main Rocq toolchain package
# Note: For Rocq 9.0+, the stdlib is a separate package (@rocq_stdlib)
_ROCQ_BUILD_FILE = '''
load("@rules_rocq_rust//rocq:toolchain.bzl", "rocq_toolchain_info")

package(default_visibility = ["//visibility:public"])

# Rocq compiler - the main binary (rocq or coqc depending on version).
# allow_empty stays: Bazel applies it per pattern, and only one of the two
# names exists. An empty result fails in rocq_toolchain_info instead (#60).
filegroup(
    name = "coqc_bin",
    srcs = glob(["bin/rocqc", "bin/coqc"], allow_empty = True),
)

# All Rocq/Coq binaries
filegroup(
    name = "coq_tools",
    srcs = glob(["bin/rocq*", "bin/coq*"], allow_empty = True),
)

# Rocq corelib (compiled .vo files from rocq-core package)
# This is NOT the full Stdlib - see @rocq_stdlib for that
filegroup(
    name = "corelib",
    srcs = glob([
        "lib/rocq/**/*.vo",
        "lib/rocq/**/*.glob",
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
    ], allow_empty = True),
)

# OCaml findlib packages for plugin resolution (needed for Hammer)
# coq-core META redirects to rocq-runtime for Rocq 9.0+
filegroup(
    name = "ocaml_libs",
    srcs = glob([
        "lib/coq-core/**",
        "lib/coqide-server/**",
        "lib/ocaml/**",
    ], allow_empty = True),
)

# Toolchain info wrapper - provides the coqc executable
# stdlib comes from @rocq_stdlib package for Rocq 9.0+
# External libraries (coqutil/hammer/hammer_tactics/smpl for rocq-of-rust;
# flocq/interval/coquelicot/gappalib for FP error-bound proofs) are each only
# declared below when their own with_*_deps flag is on -- the kwargs below
# are empty for whichever group a consumer opted out of, so this never
# references a repo that was never created.
rocq_toolchain_info(
    name = "rocq_toolchain_info",
    coqc = ":coqc_bin",
    coq_tools = ":coq_tools",
    stdlib = "@rocq_stdlib//:stdlib",
{extra_toolchain_kwargs}
)

# Register as toolchain
toolchain(
    name = "rocq_toolchain",
    toolchain = ":rocq_toolchain_info",
    toolchain_type = "@rules_rocq_rust//rocq:toolchain_type",
)

# Alias for register_toolchains
alias(
    name = "all",
    actual = ":rocq_toolchain",
)
'''

# BUILD file for coqutil package
_COQUTIL_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "coqutil",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
        "lib/rocq/**/*.vo",
        "lib/rocq/**/*.glob",
    ], allow_empty = True),
)

# Include path for -Q flag: coqutil theories are typically at coqutil.*
filegroup(
    name = "sources",
    srcs = glob([
        "lib/coq/**/*.v",
        "lib/rocq/**/*.v",
    ], allow_empty = True),
)
'''

# BUILD file for coq-hammer package (Plugin only)
_HAMMER_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "hammer",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
        "lib/rocq/**/*.vo",
        "lib/rocq/**/*.glob",
    ], allow_empty = True),
)

# OCaml findlib plugin (needed for coqc to load Hammer ML plugins)
filegroup(
    name = "ocaml_plugins",
    srcs = glob(["lib/ocaml/**/site-lib/**"], allow_empty = True),
)

# Hammer external binaries
filegroup(
    name = "hammer_bins",
    srcs = glob(["bin/*"], allow_empty = True),
)
'''

# BUILD file for coq-hammer-tactics package (Tactics library)
_HAMMER_TACTICS_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "hammer_tactics",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
        "lib/rocq/**/*.vo",
        "lib/rocq/**/*.glob",
    ], allow_empty = True),
)

# OCaml findlib plugin (needed for coqc to load Hammer Tactics ML plugins)
filegroup(
    name = "ocaml_plugins",
    srcs = glob(["lib/ocaml/**/site-lib/**"], allow_empty = True),
)
'''

# BUILD file for smpl package
_SMPL_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "smpl",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
        "lib/rocq/**/*.vo",
        "lib/rocq/**/*.glob",
    ], allow_empty = True),
)
'''

# BUILD file for Flocq (floating-point formalization library)
_FLOCQ_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "flocq",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
    ], allow_empty = True),
)
'''

# BUILD file for Coq-Interval (interval arithmetic / approximation-error bounds)
# NOTE: this filegroup alone is NOT enough to `Require Import Interval.Tactic`
# -- Interval's real dependency closure (per nixpkgs
# coqPackages.interval.propagatedBuildInputs) is bignums + coquelicot + flocq +
# mathcomp-boot + mathcomp-fingroup, and mathcomp-boot transitively needs
# hierarchy-builder + the coq-elpi OCaml plugin. See @rocq_interval_env below
# (DD-003) for the environment that actually resolves the whole closure.
_INTERVAL_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "interval",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
    ], allow_empty = True),
)
'''

# BUILD file for Coquelicot (real analysis library, Coq-Interval's dependency)
_COQUELICOT_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "coquelicot",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
    ], allow_empty = True),
)
'''

# BUILD file for the Coq-Interval environment (DD-003). Interval's real
# dependency closure includes mathcomp-boot/mathcomp-fingroup (which need
# hierarchy-builder, which needs the coq-elpi OCaml plugin, which needs its
# own OCaml findlib closure) -- hand-wiring each as a separate nixpkgs_package
# doesn't scale past this point (see rules_rocq_rust#43's review). This is a
# single `coq_9_0.withPackages(...)`-composed coqc that resolves the whole
# closure the way nixpkgs is designed to. Its own subdirs are already named
# Flocq/Interval/Coquelicot/mathcomp/Bignums/HB/elpi -- exposing user-contrib
# with an empty logical root maps each to its correct name in one -Q.
_INTERVAL_ENV_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "coqc",
    srcs = ["bin/coqc"],
)

filegroup(
    name = "user_contrib",
    srcs = glob([
        "lib/coq/**/*.vo",
        "lib/coq/**/*.glob",
    ], allow_empty = True),
)
'''

# BUILD file for the standalone gappa binary (external rounding/approximation prover)
# Gappa is not a Coq plugin -- it's an external CLI whose `-Bcoq` mode emits a
# Rocq proof script (see gappa_proof in coq_of_rust:defs.bzl / rocq:defs.bzl,
# and rivet CC-002: the emitted script is always kernel-checked, never trusted
# as-is).
_GAPPA_BIN_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

filegroup(
    name = "gappa",
    srcs = ["bin/gappa"],
)
'''

# BUILD file for Rocq stdlib (separate from rocq-core in 9.0)
# Stdlib is at lib/coq/9.0/user-contrib/Stdlib
_STDLIB_BUILD_FILE = '''
package(default_visibility = ["//visibility:public"])

# Rocq stdlib compiled files (.vo)
# Path: lib/coq/9.0/user-contrib/Stdlib/**/*.vo
filegroup(
    name = "stdlib",
    srcs = glob([
        "lib/coq/*/user-contrib/**/*.vo",
        "lib/coq/*/user-contrib/**/*.glob",
    ], allow_empty = True),
)

# Root directory for -Q flag
# Usage: -Q lib/coq/9.0/user-contrib Stdlib
exports_files(["lib"])
'''

# Rocq module extension implementation
def _rocq_impl(module_ctx):
    """Implementation of Rocq toolchain extension.

    Uses nixpkgs to provide hermetic Rocq/Coq installation.
    Includes optional dependencies for rocq-of-rust (coqutil, hammer, smpl).
    Creates its own nixpkgs repository for bzlmod compatibility.
    """

    # Collect toolchain configurations from all modules
    toolchains = []
    for mod in module_ctx.modules:
        for toolchain in mod.tags.toolchain:
            toolchains.append(toolchain)

    # rocq_version/strategy: the first module's config wins (can't meaningfully
    # union two different Rocq versions -- unchanged pre-#51 behavior).
    #
    # with_deps / with_fp_deps: the UNION (logical OR) across every module that
    # declares a .toolchain(...) tag, not just the first one. These are
    # capability toggles, not conflicting settings -- if ANY module in the
    # graph needs rocq-of-rust deps or FP-proof deps, the shared toolchain
    # instance must provide them, or that module's own use_repo(...) breaks
    # (confirmed empirically: a consuming module's narrower request silently
    # broke this repo's OWN use_repo(rocq, "rocq_coquelicot", ...) before this
    # fix, since "first module wins" let the consumer's False outvote this
    # repo's own True). A module that wants to skip a group states so via
    # with_*_deps = False; it only actually skips the download if NO other
    # module in the graph needs that group either.
    if toolchains:
        config = toolchains[0]
        rocq_version = config.version
        with_deps = False
        with_fp_deps = False
        for t in toolchains:
            if t.with_rocq_of_rust_deps:
                with_deps = True
            if t.with_fp_proof_deps:
                with_fp_deps = True
    else:
        rocq_version = "9.0"
        with_deps = True
        with_fp_deps = True

    rocq_attr = _get_rocq_attr(rocq_version)

    # Create internal nixpkgs repository for bzlmod compatibility
    # Extensions can't see repositories from other modules, so we define our own
    # The nix_file_content must return a function that accepts { config, overlays, ... }
    nixpkgs_local_repository(
        name = "rocq_nixpkgs",
        nix_file_content = """
{{ config ? {{}}, overlays ? [], ... }}:
import (builtins.fetchTarball {{
  url = "https://github.com/NixOS/nixpkgs/archive/{commit}.tar.gz";
}}) {{ inherit config overlays; }}
""".format(commit = _DEFAULT_NIXPKGS_COMMIT),
    )

    nixpkgs_repo = "@rocq_nixpkgs"

    # Build the optional rocq_toolchain_info kwargs -- only reference a repo
    # that's actually declared below, so toggling either with_*_deps flag off
    # skips both the nixpkgs fetch/from-source build AND the dangling label
    # reference (the pre-#51 version of this template hardcoded every label
    # regardless of the flags, which meant with_rocq_of_rust_deps = False was
    # already broken -- nothing exercised that path until now).
    extra_kwargs = []
    if with_deps:
        extra_kwargs.extend([
            '    coqutil = "@rocq_coqutil//:coqutil",',
            '    hammer = "@rocq_hammer//:hammer",',
            '    hammer_tactics = "@rocq_hammer_tactics//:hammer_tactics",',
            '    hammer_ocaml_plugins = "@rocq_hammer//:ocaml_plugins",',
            '    hammer_tactics_ocaml_plugins = "@rocq_hammer_tactics//:ocaml_plugins",',
            '    smpl = "@rocq_smpl//:smpl",',
            '    smpl_ocaml_plugins = "@rocq_smpl//:ocaml_plugins",',
        ])
    if with_fp_deps:
        extra_kwargs.extend([
            '    flocq = "@rocq_flocq//:flocq",',
            '    interval = "@rocq_interval//:interval",',
            '    coquelicot = "@rocq_coquelicot//:coquelicot",',
            '    gappalib = "@rocq_gappalib//:gappalib",',
        ])

    # Create main Rocq toolchain using nixpkgs_package
    nixpkgs_package(
        name = "rocq_toolchains",
        repository = nixpkgs_repo,
        attribute_path = rocq_attr,
        build_file_content = _ROCQ_BUILD_FILE.format(
            extra_toolchain_kwargs = "\n".join(extra_kwargs),
        ),
    )

    # Create Rocq stdlib (needed for Rocq 9.0)
    # Rocq 9.0 has separate stdlib package
    if rocq_version == "9.0":
        nixpkgs_package(
            name = "rocq_stdlib",
            repository = nixpkgs_repo,
            attribute_path = "rocqPackages.stdlib",
            build_file_content = _STDLIB_BUILD_FILE,
        )

    # Create external dependencies for rocq-of-rust
    if with_deps:
        # coqutil - utility library from MIT PLV
        nixpkgs_package(
            name = "rocq_coqutil",
            repository = nixpkgs_repo,
            attribute_path = "coqPackages.coqutil",
            build_file_content = _COQUTIL_BUILD_FILE,
        )

        # coq-hammer - automated reasoning plugin
        nixpkgs_package(
            name = "rocq_hammer",
            repository = nixpkgs_repo,
            attribute_path = "coqPackages.coq-hammer",
            build_file_content = _HAMMER_BUILD_FILE,
        )

        # coq-hammer-tactics - Hammer.Tactics library (separate from plugin)
        nixpkgs_package(
            name = "rocq_hammer_tactics",
            repository = nixpkgs_repo,
            attribute_path = "coqPackages.coq-hammer-tactics",
            build_file_content = _HAMMER_TACTICS_BUILD_FILE,
        )

        # smpl - extensible simplification tactic (built from source for Rocq 9.0)
        # The nixpkgs version only supports up to Coq 8.15
        smpl_source(
            name = "rocq_smpl",
            # Head of the rocq-9.0 branch on 2026-12-23.
            commit = "794baf85334ed3338733444fc1cec2c6b5097914",
            sha256 = "e7997886a124d33643e0f313c7fbaff8fa8ff5350f16efdb27f31e5f4e24ac60",
        )

    # Create external dependencies for FP error-bound proofs -- independent
    # of with_deps above: a consumer who wants neither skips both groups of
    # downloads/from-source builds entirely (#51).
    if with_fp_deps:
        # Flocq - floating-point formalization library (#37)
        nixpkgs_package(
            name = "rocq_flocq",
            repository = nixpkgs_repo,
            attribute_path = "coqPackages.flocq",
            build_file_content = _FLOCQ_BUILD_FILE,
        )

        # Coq-Interval - approximation-error (minimax remainder) bounds (#37)
        nixpkgs_package(
            name = "rocq_interval",
            repository = nixpkgs_repo,
            attribute_path = "coqPackages.interval",
            build_file_content = _INTERVAL_BUILD_FILE,
        )

        # Coq-Interval environment (DD-003) -- a coq_9_0.withPackages(...)
        # composition that resolves Interval's whole transitive closure
        # (bignums, mathcomp-boot/fingroup, hierarchy-builder, coq-elpi and
        # its own OCaml deps) the way nixpkgs is designed to, instead of
        # hand-wiring each nixpkgs sub-package (see rules_rocq_rust#43).
        nixpkgs_package(
            name = "rocq_interval_env",
            repository = nixpkgs_repo,
            nix_file_content = "(import <nixpkgs> { config = {}; overlays = []; }).coq_9_0.withPackages (p: [ p.flocq p.interval p.coquelicot ])",
            build_file_content = _INTERVAL_ENV_BUILD_FILE,
        )

        # Coquelicot - real analysis library, Coq-Interval's dependency (#37)
        nixpkgs_package(
            name = "rocq_coquelicot",
            repository = nixpkgs_repo,
            attribute_path = "coqPackages.coquelicot",
            build_file_content = _COQUELICOT_BUILD_FILE,
        )

        # gappa - standalone rounding-error prover binary (#37). nixpkgs has no
        # coq-gappa/gappalib-coq package for this Rocq version, only the CLI;
        # the matching Rocq support library is built from source below.
        nixpkgs_package(
            name = "rocq_gappa_bin",
            repository = nixpkgs_repo,
            attribute_path = "gappa",
            build_file_content = _GAPPA_BIN_BUILD_FILE,
        )

        # gappalib-coq - Gappa's Rocq support library, built from source
        # against this toolchain's Flocq (see gappalib_repository.bzl for why
        # nixpkgs can't provide this directly, and CC-002 for why the emitted
        # proof term must always be kernel-checked rather than trusted as-is)
        gappalib_source(
            name = "rocq_gappalib",
            version = "1.10.0",
            sha256 = "899d2ff0631940c694073a8045e99606651dc9c337b1047f68a97787a850f95b",
            nixpkgs_commit = _DEFAULT_NIXPKGS_COMMIT,
        )

    # Return extension metadata (reproducible for caching)
    return module_ctx.extension_metadata(reproducible = True)

# Rocq module extension
rocq = module_extension(
    doc = "Rocq/Coq toolchain extension using nixpkgs.",
    implementation = _rocq_impl,
    tag_classes = {
        "toolchain": _RocqToolchainTag,
    },
)
