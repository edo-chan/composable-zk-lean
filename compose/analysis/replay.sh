#!/bin/bash
# Usage: ./replay.sh NEW_OUTPUT_DIR PINNED_MATHLIB_CHECKOUT
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
if [[ -x "$src/../../.tools/lean/bin/lean" ]]; then
  export PATH="$src/../../.tools/lean/bin:$PATH"
fi
pin=c44e0c8ee63ca166450922a373c7409c5d26b00b
checkout=${2:-${TMPDIR:-/tmp}/lemma-mathlib-$pin}
out=${1:?Expected a new output directory}
if [[ ! -d "$checkout" || -e "$out" || -L "$out" ]]; then
  echo "Expected an existing Mathlib checkout and a new output directory." >&2
  exit 1
fi
checkout=$(cd "$checkout" && pwd)
work=$(mktemp -d "$(dirname "$out")/.replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/out"
export LEAN_REPLAY_OUT="$(cd "$work/out" && pwd)"
bash "$src/check-audit.sh" > "$work/Sequences.lean"
cmp "$work/Sequences.lean" "$src/../site/public/analysis/Sequences.lean"
cat "$src/Consequences.lean" "$src/Replay.lean" >> "$work/Sequences.lean"
(
  cd "$checkout"
  if [[ $(git rev-parse HEAD) != "$pin" ]]; then
    echo "Expected Mathlib $pin." >&2
    exit 1
  fi
  git diff --exit-code HEAD -- Mathlib lakefile.lean lake-manifest.json lean-toolchain
  cmp "$src/lean-toolchain" lean-toolchain
  lake env lean --version | grep -F 'version 4.19.0,' | grep -F 'commit 6caaee842e94'
  root=$(dirname "$LEAN_REPLAY_OUT")
  lake env lean -DwarningAsError=true -DautoImplicit=false --root="$root" "$root/Sequences.lean"
)
mv "$work/out" "$out"
