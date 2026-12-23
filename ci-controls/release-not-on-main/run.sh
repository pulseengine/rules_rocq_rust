#!/usr/bin/env bash
# Planted control (ci-controls.toml: release-not-on-main): a commit made on top
# of main that no branch contains, as a tag on an unmerged branch would name.
#
# Usage: ci-controls/release-not-on-main/run.sh   (from the repository root)
set -euo pipefail
main=$(git rev-parse --verify refs/remotes/origin/main)
planted=$(git -c user.name=planted -c user.email=planted@example.invalid \
  commit-tree "$main^{tree}" -p "$main" -m "planted: never merged")
tools/release_on_main.sh "$planted"
