#!/usr/bin/env bash
# Planted controls for tools/release_tag_check.sh (ci-controls.toml:
# release-tag-*). Works on a scratch repository whose origin is a local folder,
# with a stand-in for gh, so nothing reaches GitHub. The scratch folders (a few
# KB) stay in the temporary folder.
#
# Usage: ci-controls/release-tag/run.sh CASE   (from the repository root)
#        ci-controls/release-tag/run.sh all    every case must end as required
set -euo pipefail
cases="good draft branch short suffix missing moved branch-same-name published unlisted unreadable"

if [ "${1:?usage: ci-controls/release-tag/run.sh CASE|all}" = all ]; then
  for name in $cases; do
    case "$name" in
      good|draft) want="is not published" ;;
      branch|short|suffix) want="is not an exact version tag" ;;
      missing) want="there is no tag v1.2.3 on origin" ;;
      moved|branch-same-name) want="this run builds" ;;
      published) want="is already published" ;;
      unlisted) want="cannot list the releases" ;;
      unreadable) want="cannot read the releases" ;;
    esac
    rc=0; out=$("$0" "$name" 2>&1) || rc=$?
    echo "$name (exit $rc): $out"
    case "$name" in good|draft) pass=$((rc == 0)) ;; *) pass=$((rc != 0)) ;; esac
    if [ "$pass" -ne 1 ] || ! grep -qF -- "$want" <<<"$out"; then
      echo "error: case $name did not end as required ($want)" >&2
      exit 1
    fi
  done
  exit 0
fi

check="$PWD/tools/release_tag_check.sh"
scratch=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/release-tag.XXXXXX")
mkdir "$scratch/bin"
git init -q --bare "$scratch/origin"
git init -q "$scratch/work"
cd "$scratch/work"
git remote add origin "$scratch/origin"
commit() {
  git -c user.name=planted -c user.email=planted@example.invalid commit-tree \
    "$(git hash-object -t tree -w /dev/null)" -m "$1"
}
first=$(commit first)
second=$(commit second)
ref=refs/tags/v1.2.3
build="$first"
releases='[{"tag_name":"v1.2.2","draft":false}]'
gh_exit=0
# An annotated tag, as a release has.
git -c user.name=planted -c user.email=planted@example.invalid -c tag.gpgSign=false \
  tag -a v1.2.3 "$first" -m planted
git push -q origin refs/tags/v1.2.3

case "$1" in
  good) ;;
  draft) releases='[{"tag_name":"v1.2.3","draft":true}]' ;;
  branch) ref=refs/heads/v1.2.3; git push -q origin "$first:$ref" ;;
  short) ref=refs/tags/v1.2; git push -q origin "$first:$ref" ;;
  suffix) ref=refs/tags/v1.2.3-rc1; git push -q origin "$first:$ref" ;;
  missing) git push -q origin :refs/tags/v1.2.3 ;;
  moved) git push -q -f origin "$second:refs/tags/v1.2.3" ;;
  branch-same-name) git push -q origin "$second:refs/heads/v1.2.3"; build="$second" ;;
  # The second page, as gh prints it.
  published) releases="$releases"'[{"tag_name":"v1.2.3","draft":false}]' ;;
  unlisted) releases='{"message":"Not Found"}'; gh_exit=1 ;;
  unreadable) releases='{"message":"unexpected"}' ;;
  *) echo "unknown case $1" >&2; exit 2 ;;
esac

printf '%s' "$releases" > "$scratch/releases.json"
printf '#!/bin/sh\ncat "%s"\nexit %s\n' "$scratch/releases.json" "$gh_exit" > "$scratch/bin/gh"
chmod +x "$scratch/bin/gh"
PATH="$scratch/bin:$PATH" GITHUB_REPOSITORY=planted/planted "$check" "$ref" "$build"
