#!/usr/bin/env bash
# Fails unless the commit is part of origin/main, so a tag on a branch cannot
# publish something that nobody merged. Needs the full history.
#
# Usage: tools/release_on_main.sh COMMIT
set -euo pipefail
commit=$(git rev-parse --verify "${1:?usage: tools/release_on_main.sh COMMIT}^{commit}")
main=$(git rev-parse --verify refs/remotes/origin/main)
if ! git merge-base --is-ancestor "$commit" "$main"; then
  echo "error: $commit is not on main ($main), so it must not be released" >&2
  exit 1
fi
echo "ok: $commit is on main"
