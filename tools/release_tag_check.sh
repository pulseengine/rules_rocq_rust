#!/usr/bin/env bash
# Fails unless REF is an exact version tag (refs/tags/vX.Y.Z) that exists on
# origin and names COMMIT, and no published release has that tag. Drafts do not
# count. If the releases cannot be listed, it fails.
#
# Usage: GITHUB_REPOSITORY=OWNER/REPO tools/release_tag_check.sh REF COMMIT
# Needs gh (with GH_TOKEN in CI) and jq.
set -euo pipefail
ref="${1:?usage: tools/release_tag_check.sh REF COMMIT}"
commit="${2:?usage: tools/release_tag_check.sh REF COMMIT}"
repo="${GITHUB_REPOSITORY:?GITHUB_REPOSITORY is not set}"

number='(0|[1-9][0-9]*)'
if ! [[ "$ref" =~ ^refs/tags/v$number\.$number\.$number$ ]]; then
  echo "error: $ref is not an exact version tag (refs/tags/vX.Y.Z)" >&2
  exit 1
fi
tag="${ref#refs/tags/}"

# Ask origin, not the checkout: the tag may have been moved or deleted since.
# An annotated tag has a second line, ending in ^{}, with the commit it names.
remote=$(git ls-remote origin "$ref" "$ref^{}")
tagged=$(awk -v ref="$ref" '$2 == ref {t=$1} $2 == ref "^{}" {p=$1} END {print (p ? p : t)}' <<<"$remote")
if [ -z "$tagged" ]; then
  echo "error: there is no tag $tag on origin" >&2
  exit 1
fi
if [ "$tagged" != "$commit" ]; then
  echo "error: tag $tag names commit $tagged, this run builds $commit" >&2
  exit 1
fi

if ! releases=$(gh api --paginate "repos/$repo/releases?per_page=100"); then
  echo "error: cannot list the releases of $repo, so $tag may be published already" >&2
  exit 1
fi
if ! published=$(jq -rs '[.[] | if type == "array" then .[] else error("not a list") end]
    | .[] | select(.draft | not) | .tag_name' <<<"$releases"); then
  echo "error: cannot read the releases of $repo, so $tag may be published already" >&2
  exit 1
fi
if grep -qxF -- "$tag" <<<"$published"; then
  echo "error: $tag is already published; a published release is never changed" >&2
  exit 1
fi
echo "ok: $tag names $commit and is not published"
