#!/usr/bin/env bash
# Planted control (ci-controls.toml: dangling-library).
#
# Overrides one library repository of the Rocq toolchain with a copy whose
# links into the Nix store are dangling -- the state a Nix clean-up or a
# restored Bazel cache leaves behind. The build must FAIL and name the
# repository: before, most libraries silently dropped out of the toolchain.
#
# Usage: ci-controls/dangling-library/run.sh <coqutil|smpl|stdlib|...>
# (from the repository root, after the toolchain has been fetched by a build)
set -euo pipefail

name="+rocq+rocq_$1"
repo="$(bazel info output_base)/external/$name"
[ -d "$repo" ] || { echo "dangling-library: $repo not fetched; run a build first" >&2; exit 2; }

scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
cp -RP "$repo/." "$scratch/"
planted=0
for link in lib nix-out; do
  if [ -e "$scratch/$link" ]; then
    rm -rf "${scratch:?}/$link"
    ln -s "/nonexistent/planted/$link" "$scratch/$link"
    planted=1
  fi
done
[ "$planted" = 1 ] || { echo "dangling-library: nothing to plant in $repo" >&2; exit 2; }

bazel build --nobuild //examples/assumptions_check:clean_test \
  --override_repository="$name=$scratch"
