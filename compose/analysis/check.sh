#!/bin/bash
# Run with Lean 4.19.0 and Lake on PATH. A first run fetches the pinned Mathlib modules.
set -euo pipefail
cd "$(dirname "$0")"
src=$PWD
pin=c44e0c8ee63ca166450922a373c7409c5d26b00b
checkout="${1:-${TMPDIR:-/tmp}/lemma-mathlib-$pin}"
if [[ ! -d "$checkout" ]]; then
  git clone --depth 1 --branch v4.19.0 https://github.com/leanprover-community/mathlib4.git "$checkout" >&2
fi
cd "$checkout"
test "$(git rev-parse HEAD)" = "$pin"
git diff --exit-code HEAD -- Mathlib lakefile.lean lake-manifest.json lean-toolchain
cmp "$src/lean-toolchain" lean-toolchain
lean --version | grep 'version 4.19.0,'
printf "Mathlib v4.19.0 (%s)\n" "$pin"
if [[ ! -f .lake/build/lib/lean/Mathlib/Topology/MetricSpace/Pseudo/Defs.olean ]]; then
  lake build Cache.Main >&2
  lake env lean --run Cache/Main.lean get Mathlib/Topology/MetricSpace/Pseudo/Defs.lean >&2
fi
tmp=$(mktemp -d)
trap 'rm -f "$tmp/Sequences.lean" "$tmp/Inspect.lean"; rmdir "$tmp"' EXIT
bash "$src/check-audit.sh" > "$tmp/Sequences.lean"
(cd "$tmp" && shasum -a 256 Sequences.lean)
cat "$tmp/Sequences.lean" "$src/Citations.lean" > "$tmp/Inspect.lean"
lake env lean -DwarningAsError=true -DautoImplicit=false --root="$tmp" "$tmp/Inspect.lean"
echo "Lean check passed"
