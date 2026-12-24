"""Core Rocq compilation rules - PRIVATE implementation.

This follows the exact pattern used in rules_rust's private implementation.
"""

load("@bazel_skylib//lib:paths.bzl", "paths")

def _unaudited_flags(label, flags):
    """The coqc flags that rocq_assumptions_test cannot vouch for.

    `-type-in-type` or `-unset "Universe Checking"` can prove False without a
    trace in the .vo file, so all but the known harmless ones count.
    `-impredicative-set` is checked by rocqchk.
    """
    found = []
    is_value = False
    for flag in flags:
        if is_value:
            is_value = False
        elif flag == "-w":
            is_value = True
        elif flag != "-impredicative-set":
            found.append("{}: {}".format(label, flag))
    if is_value:
        found.append("{}: -w without a value".format(label))
    return found

# Provider for Rocq compilation information
RocqInfo = provider(
    doc = "Information about Rocq compilation results",
    fields = {
        "sources": "depset of .v source files",
        "compiled": "depset of .vo compiled files",
        "own_compiled": "list of the .vo files of this target's own sources, in the order of `sources`",
        "include_paths": "list of (physical_path, logical_path) tuples for -Q flag",
        "output_dir": "string: directory containing compiled .vo files",
        "transitive_deps": "depset of all transitive Rocq dependencies",
        "unaudited_flags": "depset of strings: compiler flags of this target and its transitive deps that rocq_assumptions_test refuses",
        "source_scans": "depset of structs (report, source): the scan of every source compiled by this target and its transitive deps",
        "coqc": "optional File: the coqc that compiled this target when it is not the toolchain coqc (rocq_interval_proof); unset otherwise",
        "coqc_inputs": "optional list of Files that `coqc` needs as action inputs; unset otherwise",
    },
)

def _scan_arg(scan):
    return scan.report.path + ":" + scan.source.path

def _scan_source(ctx, src, vo_file):
    """Scans `src` for what rocq_assumptions_test refuses, before it is compiled.

    The compile action must take the report as an input: any later compile could
    overwrite the source. The report has the checksum of the source, which the
    audit compares again. It never fails the build by itself.
    """
    report = ctx.actions.declare_file(vo_file.basename[:-len(".vo")] + ".source_scan", sibling = vo_file)
    ctx.actions.run(
        executable = ctx.executable._checker,
        arguments = ["--scan-source", src.path, report.path],
        inputs = [src],
        outputs = [report],
        mnemonic = "RocqSourceScan",
    )
    return report

def _rocq_library_impl(ctx):
    """Compile Rocq .v files to .vo using coqc.

    Uses the Rocq toolchain from nixpkgs to compile proofs.
    """

    # Validate source files
    sources = ctx.files.srcs
    if not sources:
        fail("rocq_library requires at least one source file")

    # Validate file extensions
    for src in sources:
        if not src.path.endswith(".v"):
            fail("rocq_library only accepts .v files, got: " + src.path)

    # No toolchain or no coqc is an error, never a source-only fallback: a
    # library that compiled nothing would let rocq_proof_test pass on any
    # .v file that exists (#60).
    toolchain = ctx.toolchains["@rules_rocq_rust//rocq:toolchain_type"]
    if not toolchain or not hasattr(toolchain, "rocq_info"):
        fail("rocq_library {}: no Rocq toolchain is registered; register one (rocq.toolchain() in MODULE.bazel) -- refusing to collect sources without compiling them (#60).".format(ctx.label))

    rocq_info = toolchain.rocq_info
    coqc = rocq_info.coqc
    if not coqc:
        fail("rocq_library {}: the Rocq toolchain has no coqc -- refusing to collect sources without compiling them (#60).".format(ctx.label))

    # Process dependencies
    transitive_sources = []
    transitive_compiled = []
    transitive_flags = []
    transitive_scans = []
    include_paths = []  # List of (physical_path, logical_path) tuples

    for dep in ctx.attr.deps:
        if RocqInfo in dep:
            transitive_sources.append(dep[RocqInfo].transitive_deps)
            if dep[RocqInfo].compiled:
                transitive_compiled.append(dep[RocqInfo].compiled)
            include_paths.extend(dep[RocqInfo].include_paths)
            transitive_scans.append(getattr(dep[RocqInfo], "source_scans", depset()))
            if hasattr(dep[RocqInfo], "unaudited_flags"):
                transitive_flags.append(dep[RocqInfo].unaudited_flags)
            else:
                transitive_flags.append(depset(["{}: unknown, its rule does not report them".format(dep.label)]))

    # Determine logical path for this library
    logical_path = ctx.attr.include_path if ctx.attr.include_path else ctx.label.package.replace("/", ".")

    # Output directory will contain the compiled .vo files
    # Use the first declared output's directory as the output path
    output_dir = None
    own_logical_path = logical_path

    # Compile each .v file to .vo
    # Preserve relative path structure from source to maintain module hierarchy
    compiled_files = []
    scans = []
    for src in sources:
        # Get the relative path from the source file
        # E.g., "RocqOfRust/RocqOfRust.v" should become "RocqOfRust/RocqOfRust.vo"
        rel_path = src.short_path

        # Remove package prefix if present (for external sources)
        if rel_path.startswith("../"):
            # External source - extract relevant part after last known directory
            parts = rel_path.split("/")

            # Find the logical path component
            if logical_path in rel_path:
                idx = rel_path.find(logical_path)
                rel_path = rel_path[idx:]
            else:
                rel_path = src.basename
        elif "/" in rel_path and not rel_path.startswith(ctx.label.package):
            # Source from different location - use the path relative to logical root
            rel_path = src.basename

        vo_file = ctx.actions.declare_file(
            rel_path.replace(".v", ".vo"),
        )
        glob_file = ctx.actions.declare_file(
            rel_path.replace(".v", ".glob"),
        )

        scan = _scan_source(ctx, src, vo_file)
        scans.append(struct(report = scan, source = src))

        if output_dir == None:
            # Compute output_dir to match the logical include_path root.
            # For include_path="RocqOfRust" and vo_file at .../RocqOfRust/lib/lib.vo,
            # output_dir must be .../RocqOfRust (not .../RocqOfRust/lib),
            # so that -Q maps lib/lib.vo → RocqOfRust.lib.lib correctly.
            if ctx.attr.include_path:
                include_dir = ctx.attr.include_path.replace(".", "/")
                marker = "/" + include_dir
                if marker in vo_file.dirname:
                    idx = vo_file.dirname.find(marker)
                    output_dir = vo_file.dirname[:idx + len(marker)]
                elif vo_file.dirname.endswith(include_dir):
                    output_dir = vo_file.dirname
                else:
                    output_dir = vo_file.dirname
            else:
                output_dir = vo_file.dirname

            # If a dep already maps this directory, coqc compiles the sources
            # under the prefix of that dep (of the last one, if several do; see
            # the self `-Q` below). Dependents must use the same prefix.
            for phys_path, log_path in include_paths:
                if phys_path == output_dir:
                    own_logical_path = log_path

        # Build coqc arguments
        args = ctx.actions.args()
        args.add("-q")  # Quiet mode

        # Add extra compiler flags (e.g., -impredicative-set)
        for flag in ctx.attr.extra_flags:
            args.add(flag)

        # Add Stdlib path if available (Rocq 9.0+)
        # This allows "From Stdlib Require Import ..." to work
        if hasattr(rocq_info, "stdlib_path") and rocq_info.stdlib_path:
            args.add("-Q")
            args.add(rocq_info.stdlib_path)
            args.add("Stdlib")

        # Add extra library paths (coqutil, hammer, smpl) if available
        if hasattr(rocq_info, "extra_libs"):
            for lib_files, logical_name, lib_path in rocq_info.extra_libs:
                if lib_path:
                    args.add("-Q")
                    args.add(lib_path)
                    args.add(logical_name)

        # Add include paths from dependencies
        # coqc -Q expects: -Q <physical_path> <logical_name>
        dep_paths = {}  # Use dict as set
        for phys_path, log_path in include_paths:
            args.add("-Q")
            args.add(phys_path)
            args.add(log_path)
            dep_paths[phys_path] = True

        # Add include path using OUTPUT directory (not source directory)
        # Coq embeds the library name based on the -Q path at compile time
        # So we must use the same path that will be used when loading the .vo
        # With -Q output_dir prefix: file output_dir/Foo.vo is loaded as prefix.Foo
        # Use the include_path-aware output_dir (not vo_file.dirname) so that
        # nested files like lib/lib.vo get the correct logical path RocqOfRust.lib.lib
        out_dir = output_dir if output_dir else vo_file.dirname

        # coqc resolves overlapping `-Q dir prefix` mappings by deepest-ancestor
        # match per source file, so adding a self `-Q` whose dir is a *parent*
        # of a dep's `-Q` dir does not override the dep -- the dep's more
        # specific mapping still wins for its own files. Only skip when a dep
        # already maps this exact directory (where two `-Q`s with different
        # prefixes for the same dir would be genuinely ambiguous).
        #
        # Without adding the self `-Q`, the compiled .vo gets no logical prefix
        # (just the basename), which breaks `From <prefix> Require Import x`
        # imports of generated files in root packages -- see the residual
        # tracked in the rules_rust migration (Stage 4-fix follow-up).
        if out_dir not in dep_paths:
            args.add("-Q")
            args.add(out_dir)
            args.add(logical_path)

        # Add output directory
        args.add("-o", vo_file)

        # Add source file
        args.add(src)

        # Get dependency .vo files
        dep_vo_files = []
        for dep_depset in transitive_compiled:
            dep_vo_files.extend(dep_depset.to_list())

        # Include stdlib files if available
        stdlib_files = []
        if hasattr(rocq_info, "stdlib") and rocq_info.stdlib:
            stdlib_files = rocq_info.stdlib.to_list()

        # Include extra library files (coqutil, hammer, smpl) if available
        extra_lib_files = []
        if hasattr(rocq_info, "extra_libs"):
            for lib_files, _, _ in rocq_info.extra_libs:
                extra_lib_files.extend(lib_files)

        # Set OCAMLPATH for findlib resolution (needed for Hammer plugins)
        # Coq plugins require findlib to locate coq-core.plugins.* and
        # coq-hammer-tactics.lib across multiple nix packages
        env = {}
        if hasattr(rocq_info, "ocaml_path") and rocq_info.ocaml_path:
            env["OCAMLPATH"] = rocq_info.ocaml_path

        # Include OCaml plugin files as inputs
        ocaml_files = []
        if hasattr(rocq_info, "ocaml_plugin_files"):
            ocaml_files = rocq_info.ocaml_plugin_files

        run_kwargs = {
            "executable": coqc,
            "arguments": [args],
            "inputs": depset([src, scan] + dep_vo_files + stdlib_files + extra_lib_files + ocaml_files, transitive = transitive_sources),
            "outputs": [vo_file, glob_file],
            "mnemonic": "CoqCompile",
            "progress_message": "Compiling Coq proof %{input}",
        }
        if env:
            run_kwargs["env"] = env

        # Coq plugins (e.g., Hammer) use OCaml findlib which resolves
        # absolute nix store paths across packages. The Bazel sandbox
        # can't follow these cross-package references, so we disable
        # sandboxing when plugins are present. Hermiticity is still
        # maintained through nix's immutable store.
        if hasattr(rocq_info, "extra_libs") and rocq_info.extra_libs:
            run_kwargs["execution_requirements"] = {"no-sandbox": "1"}

        ctx.actions.run(**run_kwargs)

        compiled_files.append(vo_file)

    # Create depsets
    source_depset = depset(sources)

    # Transitive, like all_sources below -- a dependent several aliases deep
    # (e.g. point_compiled -> rocq_of_rust_lib -> rocq_of_rust_main, whose own
    # .vo depends on RecordUpdate.vo/M.vo/lib_lib.vo compiled by ITS deps)
    # needs every ancestor's .vo as a declared action input, not just its
    # direct dep's own single file -- otherwise Bazel has no edge forcing
    # those deeper compile actions to run first, and coqc intermittently
    # fails with "Cannot find library ... in loadpath" depending on action
    # scheduling order (confirmed: RocqOfRust.RecordUpdate, rules_rocq_rust#53).
    compiled_depset = depset(compiled_files, transitive = transitive_compiled)
    all_sources = depset(sources, transitive = transitive_sources)

    # Add this library's include path for dependents
    # Dependents need to find our .vo files with proper logical path mapping
    # With -Q dir prefix: file dir/Foo.vo is found as prefix.Foo
    if output_dir:
        this_include_paths = include_paths + [(output_dir, own_logical_path)]
    else:
        this_include_paths = include_paths

    return [
        DefaultInfo(
            files = compiled_depset,
            runfiles = ctx.runfiles(files = sources + compiled_files),
        ),
        RocqInfo(
            sources = source_depset,
            compiled = compiled_depset,
            own_compiled = compiled_files,
            include_paths = this_include_paths,
            output_dir = output_dir if output_dir else "",
            transitive_deps = all_sources,
            unaudited_flags = depset(_unaudited_flags(ctx.label, ctx.attr.extra_flags), transitive = transitive_flags),
            source_scans = depset(scans, transitive = transitive_scans),
        ),
    ]

def _rocq_proof_test_impl(ctx):
    """Test that Rocq proofs compiled successfully.

    The kernel check happens when the deps compile; this test fails closed if
    a dep compiled nothing or a listed source was not compiled by any dep
    (#60), then checks every compiled .vo is present.
    """
    sources = ctx.files.srcs
    dep_sources = []
    dep_compiled = []
    dep_own_sources = {}

    if not ctx.attr.deps:
        fail("rocq_proof_test {}: no deps -- nothing would be compiled or checked (#60).".format(ctx.label))

    for dep in ctx.attr.deps:
        if RocqInfo in dep:
            info = dep[RocqInfo]
            if not info.compiled or not info.compiled.to_list():
                fail("rocq_proof_test {}: dep {} provides no compiled .vo files; a proof test needs compiled deps (#60).".format(ctx.label, dep.label))
            dep_sources.extend(info.transitive_deps.to_list())
            dep_compiled.extend(info.compiled.to_list())
            for s in info.sources.to_list():
                dep_own_sources[s.path] = True

    for src in sources:
        if src.path not in dep_own_sources:
            fail("rocq_proof_test {}: {} is listed in srcs but no dep compiles it; add it to a rocq_library in deps (#60).".format(ctx.label, src.short_path))

    all_sources = sources + dep_sources

    # Create test script
    script_content = """#!/bin/bash
set -e
echo "Checking Rocq proof files..."
"""
    for src in sources:
        script_content += 'echo "  ✓ {path}"\n'.format(path = src.short_path)
        script_content += 'test -f "{path}" || {{ echo "Missing: {path}"; exit 1; }}\n'.format(path = src.short_path)

    if dep_compiled:
        script_content += 'echo "Checking compiled .vo files..."\n'
        for vo in dep_compiled:
            script_content += 'echo "  ✓ {path}"\n'.format(path = vo.short_path)
            script_content += 'test -f "{path}" || {{ echo "Missing compiled: {path}"; exit 1; }}\n'.format(path = vo.short_path)

    script_content += 'echo "All {count} proof files verified."\n'.format(count = len(sources))

    # Write test script
    script = ctx.actions.declare_file(ctx.label.name + "_test.sh")
    ctx.actions.write(
        output = script,
        content = script_content,
        is_executable = True,
    )

    return [
        DefaultInfo(
            executable = script,
            runfiles = ctx.runfiles(files = all_sources + dep_compiled),
        ),
    ]

# Rule definitions
rocq_library = rule(
    implementation = _rocq_library_impl,
    attrs = {
        "srcs": attr.label_list(
            allow_files = [".v"],
            doc = "Rocq source files (.v)",
        ),
        "deps": attr.label_list(
            providers = [[RocqInfo]],
            doc = "Dependencies on other Rocq libraries",
        ),
        "include_path": attr.string(
            doc = "Additional include path for this library",
        ),
        "extra_flags": attr.string_list(
            doc = "Extra flags to pass to coqc (e.g., [\"-impredicative-set\"])",
            default = [],
        ),
        "_checker": attr.label(
            default = Label("//rocq/private:assumptions_check.py"),
            allow_single_file = True,
            executable = True,
            cfg = "exec",
        ),
    },
    toolchains = ["@rules_rocq_rust//rocq:toolchain_type"],
    doc = "Compiles Rocq .v files into a library",
)

rocq_proof_test = rule(
    implementation = _rocq_proof_test_impl,
    attrs = {
        "srcs": attr.label_list(
            allow_files = [".v"],
            doc = "Rocq proof files to check",
        ),
        "deps": attr.label_list(
            providers = [[RocqInfo]],
            doc = "Dependencies on other Rocq libraries",
        ),
    },
    test = True,
    doc = "Verifies Rocq proof files compile successfully",
)

def _rocq_interval_proof_impl(ctx):
    """Compile a .v file against the Coq-Interval environment (DD-003).

    Coq-Interval's real dependency closure (mathcomp-boot/fingroup, bignums,
    hierarchy-builder, the coq-elpi OCaml plugin) is resolved by a dedicated
    coq_9_0.withPackages(...) environment (@rocq_interval_env) rather than by
    the primary toolchain's hand-wired extra_libs -- see rules_rocq_rust#43.
    That composed coqc already has its own default load path (Stdlib,
    Flocq, Interval, Coquelicot, mathcomp, Bignums, HB, elpi), so the only
    -Q flag is the target's own: it gives each module the logical name
    `<package dotted>.<basename>` that rocq_assumptions_test resolves (#66).
    """
    sources = ctx.files.srcs
    if not sources:
        fail("rocq_interval_proof requires at least one source file")
    for src in sources:
        if not src.path.endswith(".v"):
            fail("rocq_interval_proof only accepts .v files, got: " + src.path)

    coqc = ctx.executable._interval_coqc
    env_files = ctx.files._interval_env_files
    logical_path = ctx.label.package.replace("/", ".")

    compiled_files = []
    scans = []
    for src in sources:
        vo_file = ctx.actions.declare_file(src.basename[:-len(".v")] + ".vo")
        glob_file = ctx.actions.declare_file(src.basename[:-len(".v")] + ".glob")
        scan = _scan_source(ctx, src, vo_file)
        scans.append(struct(report = scan, source = src))

        args = ctx.actions.args()
        args.add("-q")
        for flag in ctx.attr.extra_flags:
            args.add(flag)
        args.add("-Q", vo_file.dirname)
        args.add(logical_path)
        args.add("-o", vo_file)
        args.add(src)

        ctx.actions.run(
            executable = coqc,
            arguments = [args],
            # The composed coqc's own transitive closure (mathcomp, elpi's
            # OCaml plugin, ...) lives at its own nix store paths outside
            # this action's declared inputs; same rationale as rocq_library's
            # extra_libs no-sandbox case -- hermeticity comes from nix's
            # immutable store, not the Bazel sandbox, for this action.
            inputs = [src, scan] + env_files,
            outputs = [vo_file, glob_file],
            mnemonic = "CoqCompileInterval",
            progress_message = "Compiling Coq-Interval proof %{input}",
            execution_requirements = {"no-sandbox": "1"},
        )
        compiled_files.append(vo_file)

    compiled_depset = depset(compiled_files)
    return [
        DefaultInfo(
            files = compiled_depset,
            runfiles = ctx.runfiles(files = sources + compiled_files),
        ),
        RocqInfo(
            sources = depset(sources),
            compiled = compiled_depset,
            own_compiled = compiled_files,
            include_paths = [(compiled_files[0].dirname, logical_path)],
            output_dir = compiled_files[0].dirname,
            transitive_deps = depset(sources),
            unaudited_flags = depset(_unaudited_flags(ctx.label, ctx.attr.extra_flags)),
            source_scans = depset(scans),
            coqc = coqc,
            coqc_inputs = env_files,
        ),
    ]

rocq_interval_proof = rule(
    implementation = _rocq_interval_proof_impl,
    attrs = {
        "srcs": attr.label_list(
            allow_files = [".v"],
            doc = "Rocq source files needing Coq-Interval (e.g. Require Import Interval.Tactic)",
        ),
        "extra_flags": attr.string_list(
            doc = "Extra flags to pass to coqc",
            default = [],
        ),
        "_checker": attr.label(
            default = Label("//rocq/private:assumptions_check.py"),
            allow_single_file = True,
            executable = True,
            cfg = "exec",
        ),
        "_interval_coqc": attr.label(
            default = Label("@rocq_interval_env//:coqc"),
            allow_single_file = True,
            executable = True,
            cfg = "exec",
        ),
        "_interval_env_files": attr.label(
            default = Label("@rocq_interval_env//:user_contrib"),
            allow_files = True,
        ),
    },
    doc = "Compiles a Rocq proof using Coq-Interval's composed environment (DD-003); the target fails like any other Rocq proof if the kernel rejects it.",
)

def _rocq_assumptions_test_impl(ctx):
    """Checks every declaration in `deps` for unlisted axioms (issues #45, #57).

    Enumerates declarations from the compiled modules (`Search _ inside`),
    fails on an empty enumeration, and runs `Print Assumptions` on each and fails the build if anything beyond
    `allowed_axioms` is load-bearing (REQ-003 / CC-003). A green
    rocq_proof_test only proves the kernel accepted the proof SCRIPT; it says
    nothing about whether that script quietly rests on `Admitted` or a
    project-local `Axiom` -- this is the check that closes
    that gap. It also runs rocqchk on them; see assumptions_check.py's module docstring.
    """

    # A dep compiled by its own coqc (rocq_interval_proof, #66) must be
    # audited by that coqc: its .vo files are only loadable against the
    # environment they were compiled in, which has its own Stdlib. So every
    # dep must share one coqc, and the toolchain's -Q flags are not added.
    dep_coqcs = [getattr(dep[RocqInfo], "coqc", None) for dep in ctx.attr.deps if RocqInfo in dep]
    own_coqcs = [c for c in dep_coqcs if c]
    qflags = []
    toolchain_files = []
    env = {}
    if own_coqcs:
        if len(own_coqcs) != len(dep_coqcs) or [c for c in own_coqcs if c != own_coqcs[0]]:
            fail("rocq_assumptions_test: deps were compiled by different coqc binaries (e.g. a rocq_interval_proof next to a rocq_library); check them in separate rocq_assumptions_test targets.")
        coqc = own_coqcs[0]
        for dep in ctx.attr.deps:
            toolchain_files.extend(getattr(dep[RocqInfo], "coqc_inputs", None) or [])
        toolchain_files.append(coqc)
    else:
        toolchain = ctx.toolchains["@rules_rocq_rust//rocq:toolchain_type"]
        if not toolchain or not hasattr(toolchain, "rocq_info"):
            fail("rocq_assumptions_test requires the Rocq toolchain to be registered (no fallback -- an unchecked assumptions test is worse than no test).")
        rocq_info = toolchain.rocq_info
        coqc = rocq_info.coqc
        if not coqc:
            fail("rocq_assumptions_test: toolchain has no coqc.")

        # Same as rocq_library: loading a .vo that uses an OCaml plugin (Ltac,
        # Hammer, anything importing RocqOfRust) needs findlib to locate it.
        if getattr(rocq_info, "ocaml_path", None):
            env["OCAMLPATH"] = rocq_info.ocaml_path
        toolchain_files.extend(getattr(rocq_info, "ocaml_plugin_files", None) or [])

        # A replaced coqc or coqchk must run the audit again, not reuse a pass.
        toolchain_files.append(coqc)
        if getattr(rocq_info, "coq_tools", None):
            toolchain_files.extend(rocq_info.coq_tools.to_list())
        if hasattr(rocq_info, "stdlib_path") and rocq_info.stdlib_path:
            qflags.append(rocq_info.stdlib_path + ":Stdlib")
        if hasattr(rocq_info, "extra_libs"):
            for lib_files, logical_name, lib_path in rocq_info.extra_libs:
                if lib_path:
                    qflags.append(lib_path + ":" + logical_name)
                toolchain_files.extend(lib_files)
        if hasattr(rocq_info, "stdlib") and rocq_info.stdlib:
            toolchain_files.extend(rocq_info.stdlib.to_list())

    source_scans = []
    scan_files = []
    module_specs = []
    module_targets = []
    dep_vo_files = []
    project_prefixes = {}

    for dep in ctx.attr.deps:
        if RocqInfo not in dep:
            fail("rocq_assumptions_test: dep {} does not provide RocqInfo".format(dep.label))
        info = dep[RocqInfo]
        for phys, logical in info.include_paths:
            qflags.append(phys + ":" + logical)
            project_prefixes[logical] = True
        if not hasattr(info, "unaudited_flags") or not hasattr(info, "source_scans"):
            fail("rocq_assumptions_test: the rule of {} does not report its compiler flags and source scans.".format(dep.label))
        if info.unaudited_flags.to_list():
            fail("rocq_assumptions_test: compiled with flags that can switch a kernel check off without a trace; only -impredicative-set and -w can be audited:\n  " + "\n  ".join(info.unaudited_flags.to_list()))
        source_scans.append(info.source_scans)
        for scan in info.source_scans.to_list():
            scan_files += [scan.report, scan.source]

        # By path, not by number: the scans of one target must not make up for
        # those that a custom rule left out. _scan_source puts the report next
        # to the compiled file.
        scanned = {scan.report.path: True for scan in info.source_scans.to_list()}
        for vo in info.compiled.to_list() if info.compiled else []:
            if vo.path[:-len(".vo")] + ".source_scan" not in scanned:
                fail("rocq_assumptions_test: {} behind {} has no source scan, so a kernel check could be off in it unnoticed. Compile it with rocq_library.".format(vo.path, dep.label))
        if not info.include_paths:
            fail("rocq_assumptions_test: dep {} registered no include path -- cannot resolve its module name.".format(dep.label))

        # `_rocq_library_impl` always appends the target's OWN (output_dir,
        # logical_path) LAST -- see rocq_library's `this_include_paths`. The
        # module name follows from where the .vo of a source lies below that
        # directory: sub/a.v is <logical_path>.sub.a, not <logical_path>.a.
        self_phys, self_logical = info.include_paths[-1]
        own_sources = info.sources.to_list()
        if not own_sources:
            fail("rocq_assumptions_test: {} has no sources of its own, so nothing behind it would be checked. List the targets behind it in deps.".format(dep.label))
        own_vos = getattr(info, "own_compiled", None) or []
        if len(own_vos) != len(own_sources):
            fail("rocq_assumptions_test: {} has {} sources but {} compiled files of its own; some would go unchecked.".format(dep.label, len(own_sources), len(own_vos)))
        for i, src in enumerate(own_sources):
            vo = own_vos[i]
            if vo.basename[:-len(".vo")] != src.basename[:-len(".v")] or not vo.path.startswith(self_phys + "/"):
                fail("rocq_assumptions_test: {} of {} is compiled outside {}, so it has no reliable module name and would go unchecked. Put the sources of one directory in one target, or list a source of the top directory first.".format(src.path, dep.label, self_phys))
            subdirs = vo.path[len(self_phys) + 1:].split("/")[:-1]
            for name in subdirs + [vo.basename[:-len(".vo")]]:
                if "." in name:
                    fail("rocq_assumptions_test: {} of {} has a dot in the name {}, so Rocq gives it another module name and it would go unchecked.".format(src.path, dep.label, repr(name)))

            # The checker insists on loading exactly this file.
            module_targets.append(str(dep.label))
            module_specs.append(vo.path + ":" + ".".join([p for p in [self_logical] + subdirs if p]))
        if info.compiled:
            dep_vo_files.extend(info.compiled.to_list())

    driver = ctx.actions.declare_file(ctx.label.name + "_driver.v")
    report = ctx.actions.declare_file(ctx.label.name + ".assumptions.json")
    marker = ctx.actions.declare_file(ctx.label.name + "_marker.txt")

    args = ctx.actions.args()
    args.add("--coqc", coqc)
    for q in qflags:
        args.add("--qflag", q)
    for spec in module_specs:
        args.add("--module", spec)
    for target in module_targets:
        args.add("--module-target", target)
    args.add_all(depset(transitive = source_scans), before_each = "--scan", map_each = _scan_arg)
    args.add_all(depset(dep_vo_files), before_each = "--compiled")
    for prefix in project_prefixes:
        args.add("--project-prefix=" + prefix)
    for axiom in ctx.attr.allowed_axioms:
        args.add("--allowed-axiom=" + axiom)
    args.add("--driver-out", driver)
    args.add("--report-out", report)
    args.add("--marker-out", marker)

    ctx.actions.run(
        executable = ctx.executable._checker,
        arguments = [args],
        inputs = depset(
            dep_vo_files + toolchain_files + scan_files,
        ),
        outputs = [driver, report, marker],
        mnemonic = "RocqPrintAssumptions",
        env = env,
        progress_message = "Checking Rocq proof assumptions for %{label}",
        # Same rationale as rocq_library's extra_libs case: the nix-store
        # coqc's own transitive closure lives outside what Bazel's sandbox
        # would otherwise expose; hermeticity comes from nix's immutable
        # store, not the sandbox, for this action.
        execution_requirements = {"no-sandbox": "1"},
    )

    # The check ran as a BUILD-time action above -- if it found a violation,
    # this rule already failed before reaching here. The executable below is
    # a formality to satisfy Bazel's test-rule contract (test = True requires
    # one); the real gate is the action's own exit code, same as
    # rocq_proof_test's kernel check happening at compile time, not test time.
    test_script = ctx.actions.declare_file(ctx.label.name + "_test.sh")
    ctx.actions.write(
        output = test_script,
        content = "#!/bin/bash\nset -e\necho \"assumptions check passed:\"\ncat {}\n".format(marker.short_path),
        is_executable = True,
    )

    return [
        DefaultInfo(
            executable = test_script,
            files = depset([report, marker]),
            runfiles = ctx.runfiles(files = [marker, report]),
        ),
    ]

rocq_assumptions_test = rule(
    implementation = _rocq_assumptions_test_impl,
    test = True,
    attrs = {
        "deps": attr.label_list(
            providers = [[RocqInfo]],
            mandatory = True,
            doc = "rocq_library (or gappa_proof / rocq_interval_proof) targets to check",
        ),
        "allowed_axioms": attr.string_list(
            default = [],
            doc = "Axiom/Admitted-obligation names that are permitted to appear (e.g. accepted classical axioms), a library axiom by any suffix of its full path, an axiom declared in the project as `project:<full path>`, a functor, module type or sealed module with its kind, e.g. `project:functor:<full path>` (the failure message prints the entry). `-impredicative-set` allows proofs that need that flag. Empty by default -- any axiom or Admitted proof fails the build.",
        ),
        "_checker": attr.label(
            default = Label("//rocq/private:assumptions_check.py"),
            allow_single_file = True,
            executable = True,
            cfg = "exec",
        ),
    },
    toolchains = ["@rules_rocq_rust//rocq:toolchain_type"],
    doc = "Runs `Print Assumptions` on every declaration in `deps` (enumerated from the compiled modules); fails on any axiom or Admitted obligation not in `allowed_axioms`, and on every target in `deps` that has no declarations. Emits `<name>.assumptions.json` as machine-readable trusted-base evidence.",
)
