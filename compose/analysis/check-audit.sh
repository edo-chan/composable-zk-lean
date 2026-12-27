#!/bin/bash
# Only renew this digest after checking the proofs for shortcuts and matching
# every lesson statement with its independent contract in Audit.lean.
set -euo pipefail
cd "$(dirname "$0")"
reviewed=77fa6af19549d64dad5d9afca1da178700d4f9cf54f89e0dcac037b9a469c7fa
bundle=$(mktemp "${TMPDIR:-/tmp}/lesson.XXXXXXXX")
trap 'rm -f "$bundle"' EXIT
cat SequenceLimits.lean SequenceTheory.lean SequenceCompactness.lean Audit.lean > "$bundle"
digest=$(shasum -a 256 < "$bundle")
if [[ ${digest%% *} != "$reviewed" ]]; then
  echo "Lesson or audit changed since review. Check the source before updating the digest." >&2
  exit 1
fi
cat "$bundle"
