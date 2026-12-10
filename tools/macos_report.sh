#!/usr/bin/env bash
# Report hosted macOS job results from .github/workflows/macos.yml.
#
# Usage: tools/macos_report.sh [--dry-run] <build-result> <verify-result>
# Each result is a GitHub `needs.<job>.result`: success, failure, cancelled
# or skipped. A red result (failure) or a runner no-show (cancelled; on
# hosted macOS that is a job that never got a runner) opens one tracking
# issue, or comments on it if it is already open, then exits 1. All-success
# exits 0. --dry-run prints the decision and touches no issue.
#
# macOS is not a merge gate (owner decision macos-off-gate, 2026-12-10):
# these jobs run on push to main, nightly and workflow_dispatch only.
set -euo pipefail

dry_run=0
if [[ "${1:-}" == "--dry-run" ]]; then
  dry_run=1
  shift
fi
if [[ $# -ne 2 ]]; then
  echo "usage: $0 [--dry-run] <build-result> <verify-result>" >&2
  exit 2
fi

title="macOS CI: hosted macOS job red or no-show on main"
lines=()
bad=0
for pair in "Build Example (macOS)=$1" "Verify Rules (macos-latest)=$2"; do
  job="${pair%%=*}"
  result="${pair#*=}"
  case "$result" in
    success) lines+=("- ${job}: success") ;;
    failure) lines+=("- ${job}: **failure**"); bad=1 ;;
    cancelled) lines+=("- ${job}: **cancelled** (runner no-show or cancelled run)"); bad=1 ;;
    skipped) lines+=("- ${job}: **skipped**"); bad=1 ;;
    *) echo "unknown result for ${job}: ${result}" >&2; exit 2 ;;
  esac
done

if [[ $bad -eq 0 ]]; then
  echo "macOS jobs green: nothing to report"
  exit 0
fi

run_url="${GITHUB_SERVER_URL:-https://github.com}/${GITHUB_REPOSITORY:-unknown}/actions/runs/${GITHUB_RUN_ID:-0}"
body="$(printf 'Run: %s\nCommit: %s\nEvent: %s\n\n%s\n' \
  "$run_url" "${GITHUB_SHA:-unknown}" "${GITHUB_EVENT_NAME:-unknown}" \
  "$(printf '%s\n' "${lines[@]}")")"

if [[ $dry_run -eq 1 ]]; then
  echo "would open or update issue: ${title}"
  printf '%s\n' "$body"
  exit 1
fi

existing="$(gh issue list --repo "$GITHUB_REPOSITORY" --state open --search "in:title \"${title}\"" \
  --json number,title --jq "map(select(.title == \"${title}\")) | .[0].number // empty")"
if [[ -n "$existing" ]]; then
  gh issue comment "$existing" --repo "$GITHUB_REPOSITORY" --body "$body"
  echo "updated issue #${existing}: ${title}"
else
  gh issue create --repo "$GITHUB_REPOSITORY" --title "$title" --body "$body"
  echo "opened issue: ${title}"
fi
exit 1
