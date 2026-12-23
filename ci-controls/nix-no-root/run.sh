#!/usr/bin/env bash
# Planted control for #88 (ci-controls.toml: nix-no-root).
#
# Links a store path the way `nix-build --no-out-link` left it: valid today,
# but without a garbage-collection root. The roots check must fail on it.
#
# Usage: ci-controls/nix-no-root/run.sh   (from the repository root)
set -euo pipefail

scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
echo "planted library without a root" > "$scratch/planted-library"
ln -s "$(nix-store --add "$scratch/planted-library")" "$scratch/nix-out"
tools/nix_roots_check.sh "$scratch/nix-out"
