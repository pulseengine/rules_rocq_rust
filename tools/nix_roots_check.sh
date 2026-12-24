#!/usr/bin/env bash
# Each given link into the Nix store must be protected from garbage collection
# by a root in the same Bazel external directory (#88).
#
# Usage: tools/nix_roots_check.sh LINK...
set -euo pipefail
[ "$#" -gt 0 ] || { echo "error: no link given, so nothing was checked"; exit 1; }
status=0
for link in "$@"; do
  store_path=$(readlink "$link") || { echo "error: $link is not a link"; exit 1; }
  [ -e "$store_path" ] || { echo "error: $link points to missing $store_path"; exit 1; }
  repo=$(cd "$(dirname "$link")" && pwd -P)
  roots=$(nix-store --query --roots "$store_path")
  if grep -qF "$repo/" <<<"$roots"; then
    echo "ok: $link has a root in its repository"
  else
    echo "error: $link has no garbage-collection root in its repository: $store_path"
    status=1
  fi
done
exit "$status"
