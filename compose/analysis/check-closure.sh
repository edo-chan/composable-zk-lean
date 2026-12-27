#!/bin/bash
# Usage: ./check-closure.sh PINNED_MATHLIB_CHECKOUT (prebuilt, offline)
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ -x "$src/../../.tools/lean/bin/lean" ]]; then
  export PATH="$src/../../.tools/lean/bin:$PATH"
fi
pin=c44e0c8ee63ca166450922a373c7409c5d26b00b
checkout=$(cd "${1:-${TMPDIR:-/tmp}/lemma-mathlib-$pin}" && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/course-closure.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
bash "$src/check-audit.sh" > "$work/Sequences.lean"
cmp "$work/Sequences.lean" "$src/../site/public/analysis/Sequences.lean"
cat "$src/Consequences.lean" >> "$work/Sequences.lean"
(cd "$work" && shasum -a 256 Sequences.lean)
cat "$src/Closure.lean" >> "$work/Sequences.lean"
cd "$checkout"
if [[ $(git rev-parse HEAD) != "$pin" ]]; then
  echo "Expected Mathlib $pin." >&2
  exit 1
fi
git diff --exit-code HEAD -- Mathlib lakefile.lean lake-manifest.json lean-toolchain
cmp "$src/lean-toolchain" lean-toolchain
printf 'Mathlib v4.19.0 (%s)\n' "$pin"
lean --version | grep -F 'version 4.19.0,' | grep -F 'commit 6caaee842e94'
# Use only the existing build. Do not fetch packages or rebuild the checkout.
export LEAN_PATH="$checkout/.lake/build/lib/lean"
for lib in "$checkout"/.lake/packages/*/.lake/build/lib/lean; do
  LEAN_PATH="$LEAN_PATH:$lib"
done
LEAN_ABORT_ON_PANIC=1 lean -DwarningAsError=true -DautoImplicit=false --root="$work" "$work/Sequences.lean"
