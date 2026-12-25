#!/usr/bin/env bash
# rocq-of-rust must be compiled by the hermetic nightly with rustc-dev, even
# when the consumer's own Rust toolchains come first in resolution (#79).
# Analysis only: reads the Rustc actions, compiles nothing.
#
# Usage: tools/rust_toolchain_check.sh [TARGET]
set -euo pipefail
target="${1:-@rocq_of_rust_toolchains//:rocq_of_rust_toolchain_impl}"

# rules_rust's stock toolchains stand in for a consumer that registered its own.
actions=$(bazel aquery "mnemonic(\"^Rustc\$\", deps($target))" \
  --extra_toolchains=@@rules_rust++rust+rust_toolchains//:all \
  --output=text)
total=$(grep -c '^action ' <<<"$actions" || true)
compilers=$(grep -oE 'external/[^ ]*/bin/rustc' <<<"$actions" | sort | uniq -c || true)
echo "$total Rustc actions for $target, by compiler path:"
echo "$compilers"
[ "$total" -gt 0 ] || { echo "error: no Rustc action found, so nothing was checked"; exit 1; }
[ -n "$compilers" ] || { echo "error: no compiler path found in the Rustc actions"; exit 1; }
if grep -v 'rocq_of_rust_rust_nightly/' <<<"$compilers"; then
  echo "error: rocq-of-rust would be compiled by a toolchain without rustc-dev"
  exit 1
fi
