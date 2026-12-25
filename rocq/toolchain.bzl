"""Rocq toolchain definitions."""

load("//rocq/private:rocq.bzl", "RocqInfo")

# Provider for Rocq toolchain information
RocqToolchainInfo = provider(
    doc = "Information about a Rocq/Coq toolchain",
    fields = {
        "coqc": "File: The coqc compiler binary",
        "coq_tools": "depset of File: All Coq binaries",
        "stdlib": "depset of File: Standard library .vo files",
        "stdlib_path": "String: Physical path to Stdlib for -Q flag (Rocq 9.0+)",
        "extra_libs": "list of (files, logical_name, pattern): External library packages",
    },
)

# Libraries that become -Q mappings: attribute, folder in the package, Rocq name.
_EXTRA_LIBS = [
    ("coqutil", "/coqutil/", "coqutil"),
    ("hammer", "/Hammer/", "Hammer"),
    ("hammer_tactics", "/Hammer/", "Hammer"),  # separate package in nixpkgs
    ("smpl", "/smpl/", "smpl"),
    ("flocq", "/Flocq/", "Flocq"),
    ("interval", "/Interval/", "Interval"),
    ("coquelicot", "/Coquelicot/", "Coquelicot"),
    ("gappalib", "/Gappa/", "Gappa"),
]

def _refetch_hint(label):
    """Says why a toolchain repository can be empty, and how to repair it."""
    return ("The Nix store path behind this repository is probably gone: a Nix clean-up " +
            "or a restored Bazel cache leaves dangling links. Fetch it again with " +
            "`bazel fetch --force --repo=@@{}`.").format(label.repo_name)

def _require_files(ctx, attr_name, folder):
    """Returns the files of a library attribute; fails if the library is missing.

    An attribute that is not set returns an empty list. An attribute that is set
    but has no file below `folder` would silently drop the library from the
    toolchain, and proofs would fail later with an unrelated Rocq message.
    """
    target = getattr(ctx.attr, attr_name)
    if not target:
        return []
    files = getattr(ctx.files, attr_name)
    for f in files:
        if folder in f.path:
            return files
    fail("rocq_toolchain_info {}: no {} files in {}. {}".format(ctx.label, folder.strip("/"), target.label, _refetch_hint(target.label)))

def _find_lib_path(files, folder):
    """Find the base path for a library from its .vo files."""
    for f in files:
        idx = f.path.find(folder)
        if idx >= 0:
            return f.path[:idx + len(folder)]
    return ""

def _rocq_toolchain_info_impl(ctx):
    """Create a RocqToolchainInfo provider for the toolchain."""
    coqc_files = ctx.files.coqc
    if not coqc_files:
        fail("rocq_toolchain_info {}: no coqc in {} -- the toolchain repository has no bin/coqc. {} Refusing to continue without a compiler (#60).".format(
            ctx.label,
            ctx.attr.coqc.label if ctx.attr.coqc else "the coqc attribute",
            _refetch_hint(ctx.attr.coqc.label if ctx.attr.coqc else ctx.label),
        ))
    coqc = coqc_files[0]

    # Get stdlib files and compute the path
    stdlib_files = _require_files(ctx, "stdlib", "/Stdlib/")
    stdlib_path = ""
    if stdlib_files:
        # Find the Stdlib directory path from the first .vo file
        for f in stdlib_files:
            if "/Stdlib/" in f.path:
                # Extract path up to and including Stdlib
                idx = f.path.find("/Stdlib/")
                stdlib_path = f.path[:idx + len("/Stdlib")]
                break

    # Collect external library info (files, logical_name, path)
    extra_libs = []

    for attr_name, folder, logical_name in _EXTRA_LIBS:
        files = _require_files(ctx, attr_name, folder)
        if files:
            extra_libs.append((files, logical_name, _find_lib_path(files, folder)))

    # Compute OCAMLPATH for findlib resolution (needed for Hammer plugins)
    # Includes the coq lib path and all OCaml plugin site-lib paths
    ocaml_paths = []
    ocaml_plugin_files = []

    # Add coqc lib path (has coq-core META)
    if coqc:
        bin_dir = coqc.dirname
        if bin_dir.endswith("/bin"):
            ocaml_paths.append(bin_dir[:-4] + "/lib")

    # Add OCaml plugin paths from hammer, hammer_tactics, and smpl
    for attr_name in ["hammer_ocaml_plugins", "hammer_tactics_ocaml_plugins", "smpl_ocaml_plugins"]:
        plugin_files = _require_files(ctx, attr_name, "/site-lib/")
        if plugin_files:
            ocaml_plugin_files.extend(plugin_files)

            # Find site-lib directory from the META file paths
            for f in plugin_files:
                if "/site-lib/" in f.path:
                    idx = f.path.find("/site-lib/")
                    site_lib_path = f.path[:idx + len("/site-lib")]
                    if site_lib_path not in ocaml_paths:
                        ocaml_paths.append(site_lib_path)
                    break

    ocaml_path_str = ":".join(ocaml_paths) if ocaml_paths else ""

    # Create a simpler info structure that can be passed via toolchain
    rocq_info = struct(
        coqc = coqc,
        coq_tools = depset(ctx.files.coq_tools),
        stdlib = depset(stdlib_files),
        stdlib_path = stdlib_path,
        extra_libs = extra_libs,
        ocaml_path = ocaml_path_str,
        ocaml_plugin_files = ocaml_plugin_files,
    )

    return [
        platform_common.ToolchainInfo(
            rocq_info = rocq_info,
        ),
    ]

rocq_toolchain_info = rule(
    implementation = _rocq_toolchain_info_impl,
    attrs = {
        "coqc": attr.label(
            allow_files = True,
            doc = "The coqc compiler binary",
        ),
        "coq_tools": attr.label(
            allow_files = True,
            doc = "All Coq binaries",
        ),
        "stdlib": attr.label(
            allow_files = True,
            doc = "Standard library .vo files (Rocq 9.0+ Stdlib package)",
        ),
        "coqutil": attr.label(
            allow_files = True,
            doc = "coqutil library .vo files (optional)",
        ),
        "hammer": attr.label(
            allow_files = True,
            doc = "coq-hammer plugin .vo files (optional)",
        ),
        "hammer_tactics": attr.label(
            allow_files = True,
            doc = "coq-hammer-tactics library .vo files (optional)",
        ),
        "hammer_ocaml_plugins": attr.label(
            allow_files = True,
            doc = "coq-hammer OCaml findlib plugin files (optional)",
        ),
        "hammer_tactics_ocaml_plugins": attr.label(
            allow_files = True,
            doc = "coq-hammer-tactics OCaml findlib plugin files (optional)",
        ),
        "smpl": attr.label(
            allow_files = True,
            doc = "smpl library .vo files (optional)",
        ),
        "smpl_ocaml_plugins": attr.label(
            allow_files = True,
            doc = "smpl OCaml findlib plugin files (optional)",
        ),
        "flocq": attr.label(
            allow_files = True,
            doc = "Flocq library .vo files (optional)",
        ),
        "interval": attr.label(
            allow_files = True,
            doc = "Coq-Interval library .vo files (optional)",
        ),
        "coquelicot": attr.label(
            allow_files = True,
            doc = "Coquelicot library .vo files (optional)",
        ),
        "gappalib": attr.label(
            allow_files = True,
            doc = "gappalib-coq (Gappa's Rocq support library) .vo files (optional)",
        ),
    },
    doc = "Provides Rocq toolchain information",
)
