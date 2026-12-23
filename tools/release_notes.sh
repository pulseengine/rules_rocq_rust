#!/usr/bin/env bash
# Prints the CHANGELOG section of a version. Fails if the version is not the
# one in MODULE.bazel or has no section, so neither can be released.
#
# Usage: tools/release_notes.sh VERSION
set -euo pipefail
version="${1:?usage: tools/release_notes.sh VERSION}"
module=$(sed -n 's/^    version = "\(.*\)",$/\1/p' MODULE.bazel | head -1)
if [ "$module" != "$version" ]; then
  echo "error: MODULE.bazel says version $module, the release is $version" >&2
  exit 1
fi
notes=$(awk -v heading="## $version" '$0 == heading {on=1; next} /^## / {on=0} on' CHANGELOG.md)
if ! grep -q '[^[:space:]]' <<<"$notes"; then
  echo "error: CHANGELOG.md has no section for $version" >&2
  exit 1
fi
echo "$notes"
