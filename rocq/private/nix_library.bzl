"""Shared nix-build step for Rocq libraries that nixpkgs does not provide."""

def nix_build_library(repository_ctx, nix_build, nixpkgs_commit):
    """Runs nix-build on the repository's default.nix and links it as `nix-out`.

    The build keeps an out-link inside the repository. Nix registers that link
    as a garbage-collection root, so `nix-collect-garbage` cannot delete the
    library while the repository exists (#88).

    Args:
      repository_ctx: the repository context; default.nix must already exist.
      nix_build: path of the nix-build executable.
      nixpkgs_commit: nixpkgs commit to build against.

    Returns:
      The execution result. `nix-out` exists only if return_code is 0.
    """
    nix_expr = "import ./default.nix {{ pkgs = import (fetchTarball \"https://github.com/NixOS/nixpkgs/archive/{}.tar.gz\") {{}}; }}".format(nixpkgs_commit)
    result = repository_ctx.execute(
        [str(nix_build), "--out-link", "nix-out-link", "-E", nix_expr],
        timeout = 600,
    )
    if result.return_code == 0:
        repository_ctx.symlink(result.stdout.strip(), "nix-out")
    return result

def require_compiled(repository_ctx, library, relative_path):
    """Fails the fetch if the built library lacks a file every user needs.

    Args:
      repository_ctx: the repository context.
      library: library name for the message.
      relative_path: path below nix-out/lib/coq/<version>/user-contrib.
    """
    coq_dir = repository_ctx.path("nix-out/lib/coq")
    versions = coq_dir.readdir() if coq_dir.exists else []
    for version in versions:
        if version.get_child("user-contrib/" + relative_path).exists:
            return
    fail("{}: the Nix build finished but contains no {}.".format(library, relative_path))
